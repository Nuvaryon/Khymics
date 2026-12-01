using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record LaneBroadcastFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 晚一拍的广播折叠：`load.compound_part(&lt;lane 一致的聚合&gt;, k)` ⇒ 那个标量。
///
/// 降层已经在两个源头（lane 兜底、宽访存按 lane 铺开）折过一次，但那一刻"事实"可能
/// **还没落地**——值在后面才被赋值、搬运、经 φ / 栈槽转回来。语义 IR 完整之后再看一次，
/// 能收掉剩下的那一批（这些读的语义还是错的：整颗当成"64 位标量的高半"读，
/// 元素类型还被标成 float）。
///
/// 判据只看语义 IR 自身，与脚本、类型名、指令形状、Unity 版本无关：
/// <list type="bullet">
/// <item><c>arm64.lane_splat(x)</c> / <c>arm64.dup</c> ⇒ x（每一条 lane 都是它）；</item>
/// <item>lane 级 intrinsic（<c>arm64.smax/fmax/add/mul/scvtf/…</c>）的实参全都拿得到广播值
/// ⇒ 同一串作用在标量上的运算；</item>
/// <item>常量、以及**语义类型已经是标量**的值，本身即自己的广播值；</item>
/// <item>局部沿**到达定义**追（同一局部号会被多次赋值，不能用全局唯一写）。</item>
/// </list>
/// </summary>
public static class LaneBroadcastFolding
{
    private static readonly ImmutableHashSet<string> BroadcastNames =
        ["arm64.lane_splat", "arm64.dup"];

    /// <summary>逐 lane 作用、且 lane 一致时等价于标量运算的 intrinsic。</summary>
    private static readonly ImmutableHashSet<string> LaneWiseNames =
        ["float_convert", "int_convert", "uint_convert",
         "arm64.smax", "arm64.smin", "arm64.umax", "arm64.umin", "arm64.max", "arm64.min",
         "arm64.fmax", "arm64.fmin", "arm64.fmaxnm", "arm64.fminnm",
         "arm64.add", "arm64.sub", "arm64.mul",
         "arm64.and", "arm64.orr", "arm64.eor",
         "arm64.abs", "arm64.neg", "arm64.sqrt", "arm64.fabs", "arm64.fneg"];

    public static LaneBroadcastFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);

        // 当**访存基址**用过的局部：它装的是地址，不是值。lanes 一致那一套判据不能拿它当广播值
        // （`load.compound(sp 开槽, off)` 折成 `sp 开槽` 会把位移整个丢掉 —— 产物里是一条
        // `f32 = <帧地址>`，后面还拿它做浮点减法）。判据只看"这个局部有没有被当基址用过"，
        // 与脚本 / 类型名 / Unity 版本无关。
        var addressLocals = MemoryBases(method);
        if (definitions.Count == 0)
        {
            return new LaneBroadcastFoldingResult(method, 0);
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = RewriteStatement(
                    statement,
                    method,
                    block,
                    index,
                    definitions,
                    addressLocals,
                    ref folded);
                statements.Add(next);
                changed |= !Equals(next, statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new LaneBroadcastFoldingResult(method, 0)
            : new LaneBroadcastFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> addressLocals,
        ref int folded)
    {
        var context = new LaneContext(method, block, statementIndex, definitions, addressLocals);
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                return assign with
                {
                    Target = Rewrite(assign.Target, context, ref folded),
                    Value = Rewrite(assign.Value, context, ref folded)
                };
            case SemanticStatement.Expression expression:
                return expression with { Value = Rewrite(expression.Value, context, ref folded) };
            case SemanticStatement.Return { Value: { } returned } ret:
                return ret with { Value = Rewrite(returned, context, ref folded) };
            case SemanticStatement.Throw { Value: { } thrown } throwing:
                return throwing with { Value = Rewrite(thrown, context, ref folded) };
            default:
                return statement;
        }
    }

    private readonly record struct LaneContext(
        SemanticMethod Method,
        SemanticBlock Block,
        int StatementIndex,
        IReadOnlyDictionary<int, SemanticExpression> Definitions,
        IReadOnlySet<int> AddressLocals);

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        LaneContext context,
        ref int folded)
    {
        var rebuilt = expression;
        switch (expression)
        {
            case SemanticExpression.Binary binary:
                rebuilt = binary with
                {
                    Left = Rewrite(binary.Left, context, ref folded),
                    Right = Rewrite(binary.Right, context, ref folded)
                };
                break;
            case SemanticExpression.Unary unary:
                rebuilt = unary with { Operand = Rewrite(unary.Operand, context, ref folded) };
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic when !intrinsic.Arguments.IsEmpty:
                var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                    intrinsic.Arguments.Length);
                foreach (var argument in intrinsic.Arguments)
                {
                    arguments.Add(Rewrite(argument, context, ref folded));
                }

                rebuilt = intrinsic with { Arguments = arguments.ToImmutable() };
                break;
            case SemanticExpression.Call call:
                var callArguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                    call.Arguments.Length);
                foreach (var argument in call.Arguments)
                {
                    callArguments.Add(Rewrite(argument, context, ref folded));
                }

                rebuilt = call with
                {
                    Receiver = call.Receiver is { } callReceiver
                        ? Rewrite(callReceiver, context, ref folded)
                        : null,
                    Arguments = callArguments.ToImmutable(),
                    StructureReturn = call.StructureReturn is { } structureReturn
                        ? Rewrite(structureReturn, context, ref folded)
                        : null
                };
                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver } field:
                rebuilt = field with
                {
                    Receiver = Rewrite(fieldReceiver, context, ref folded)
                };
                break;
            case SemanticExpression.ArrayElement element:
                rebuilt = element with
                {
                    Array = Rewrite(element.Array, context, ref folded),
                    Index = Rewrite(element.Index, context, ref folded),
                    Second = element.Second is { } second
                        ? Rewrite(second, context, ref folded)
                        : null
                };
                break;
            case SemanticExpression.NewArray array:
            {
                var count = folded;
                rebuilt = array.MapOperands(operand => Rewrite(operand, context, ref count));
                folded = count;
                break;
            }

            case SemanticExpression.NewObject created:
                var createdArguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                    created.Arguments.Length);
                foreach (var argument in created.Arguments)
                {
                    createdArguments.Add(Rewrite(argument, context, ref folded));
                }

                rebuilt = created with { Arguments = createdArguments.ToImmutable() };
                break;
        }

        // lane 读聚合是一颗**从内存读出来的**值：这一条 lane 就是"在同一个地址上按 lane 宽度再读一次"
        // （`load.compound_part(load.compound(X, off), k)` ⇒ `load.unknown(X, off + k*宽度)`）。
        // 基址与位移都还在，比"折成广播值"稳得多，也不会把地址当成值。
        if (rebuilt is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, var lane]
            } laneRead
            && SemanticConstants.TryInt64(lane, out var index)
            && index is >= 0 and < 4
            && RawLoadOf(source, context) is { Arguments: [var basis, ..] } raw
            && (raw.Arguments.Length == 1 || SemanticConstants.TryInt64(raw.Arguments[1], out _)))
        {
            var baseOffset = raw.Arguments.Length >= 2 && SemanticConstants.TryInt64(raw.Arguments[1], out var explicitOffset)
                ? explicitOffset
                : 0L;
            var offsetType = raw.Arguments.Length >= 2
                ? raw.Arguments[1].Type
                : new TypeConstraint.Integer(64, Signedness.Unknown, raw.Evidence);
            var offsetEvidence = raw.Arguments.Length >= 2 ? raw.Arguments[1].Evidence : raw.Evidence;
            var width = laneRead.AccessWidth > 0 ? laneRead.AccessWidth : LaneWidth(laneRead.Type);
            // 未知 lane 宽度（width == 0）且 index > 0 时无法确定字节偏移：不可猜测 8B（会读错结构体字段），保持原状。
            if (width == 0 && index > 0)
            {
                return rebuilt;
            }

            folded++;
            // 拆出来的这次读就是那条 lane：宽度来自指令（或已定的标量类型）时带上，下游按宽度对字段 / 元素。
            return new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [basis, new SemanticExpression.Constant(baseOffset + (index * width), offsetType, offsetEvidence)],
                laneRead.Type,
                laneRead.Evidence.Union(raw.Evidence))
            {
                AccessWidth = laneRead.AccessWidth > 0 ? laneRead.AccessWidth : ExactLaneWidth(laneRead.Type)
            };
        }

        // lane 读：聚合证明得了"每条 lane 同值"就换成那个标量。
        // `load.compound(X)` / `load.compound(X, off)` 始终是从内存地址 X (+ off) 读取，绝不是广播聚合值：
        // 把单参 `load.compound(ptr + i)` 当成标量广播会删掉解引用、把裸指针地址当成读出的值。
        if (rebuilt is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var laneIndex]
            } load
            && TryProve(aggregate, context, 0) is { } broadcast
            && FitsLane(broadcast, load)
            && (SemanticConstants.TryInt64(laneIndex, out var position) && position == 0
                || IsSplat(aggregate, context, 0)))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEFOLD") == "1"
                && IsAddressLike(broadcast, context))
            {
                Console.Error.WriteLine(
                    $"[lanefold-addr] {context.Method.Method} {load.Name} 聚合={aggregate.Type} 折成={broadcast.Type} {SemanticDump.Expression(broadcast)}");
            }

            folded++;
            return broadcast with { Evidence = broadcast.Evidence.Union(load.Evidence) };
        }

        return rebuilt;
    }

    /// <summary>
    /// 折出来的"广播值"其实是一枚**地址**：它自己就是丢失的入口 sp 开槽，或它的到达定义是。
    /// `load.compound(sp 开槽, off)` 折成 `sp 开槽` 会把位移整个丢掉。
    /// </summary>
    private static bool IsAddressLike(SemanticExpression expression, LaneContext context)
    {
        if (FramePointerAddressFolding.IsLostStackAllocation(expression))
        {
            return true;
        }

        if (expression is not SemanticExpression.Local local)
        {
            return false;
        }

        if (SemanticDefinitions.Reaching(
                local,
                context.Method,
                context.Block,
                context.StatementIndex) is { } reaching
            && !ReferenceEquals(reaching, expression)
            && (FramePointerAddressFolding.IsLostStackAllocation(reaching)
                || reaching is SemanticExpression.Local source
                && SemanticDefinitions.Deref(source, context.Definitions) is { } deref
                && FramePointerAddressFolding.IsLostStackAllocation(deref)))
        {
            return true;
        }

        return SemanticDefinitions.Deref(expression, context.Definitions) is { } direct
            && !ReferenceEquals(direct, expression)
            && FramePointerAddressFolding.IsLostStackAllocation(direct);
    }

    /// <summary>
    /// 证明"每条 lane 都是同一个标量"，给出那个标量；证不出就 <c>null</c>。
    /// 局部沿**到达定义**追（同一局部号会被多次赋值），深度封顶防环。
    /// </summary>
    /// <summary>
    /// 每条 lane 同值确实是显式广播造出来的（<c>dup</c> / <c>lane_splat</c>，或全由广播与 0 组成的逐 lane 运算）。
    /// 标量本身只占第 0 条 lane（标量运算把高位清零），第 k&gt;0 条不是它；0 在每条 lane 上都是 0。
    /// </summary>
    private static bool IsSplat(SemanticExpression expression, LaneContext context, int depth)
    {
        if (depth > 6)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Constant constant:
                return SemanticConstants.TryInt64(constant, out var bits) && bits == 0;
            case SemanticExpression.RuntimeIntrinsic { Name: var name } when BroadcastNames.Contains(name):
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when LaneWiseNames.Contains(name) && intrinsic.Arguments.Length > 0:
                return intrinsic.Arguments.All(argument => IsSplat(argument, context, depth + 1));
            case SemanticExpression.Local:
                var reaching = SemanticDefinitions.Reaching(
                    expression,
                    context.Method,
                    context.Block,
                    context.StatementIndex) is { } reached
                    && !ReferenceEquals(reached, expression)
                    ? reached
                    : SemanticDefinitions.Deref(expression, context.Definitions);
                return !ReferenceEquals(reaching, expression) && IsSplat(reaching, context, depth + 1);
            default:
                return false;
        }
    }

    private static SemanticExpression? TryProve(
        SemanticExpression expression,
        LaneContext context,
        int depth)
    {
        if (depth > 6)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Constant:
                return expression;

            case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                when BroadcastNames.Contains(name) && intrinsic.Arguments.Length >= 1:
                var source = intrinsic.Arguments[0];
                return TryProve(source, context, depth + 1) ?? AsValue(source, context);

            case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                when LaneWiseNames.Contains(name) && intrinsic.Arguments.Length > 0:
                var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                    intrinsic.Arguments.Length);
                foreach (var argument in intrinsic.Arguments)
                {
                    var scalar = TryProve(argument, context, depth + 1) ?? AsValue(argument, context);
                    if (scalar is null)
                    {
                        return null;
                    }

                    arguments.Add(scalar);
                }

                return intrinsic with
                {
                    Arguments = arguments.ToImmutable(),
                    Type = SumType(arguments.ToImmutable(), intrinsic.Evidence)
                };

            case SemanticExpression.Local:
                if (AsValue(expression, context) is { } direct)
                {
                    return direct;
                }

                var reaching = SemanticDefinitions.Reaching(
                    expression,
                    context.Method,
                    context.Block,
                    context.StatementIndex) is { } reached
                    && !ReferenceEquals(reached, expression)
                    ? reached
                    : SemanticDefinitions.Deref(expression, context.Definitions);
                if (ReferenceEquals(reaching, expression))
                {
                    return null;
                }

                return TryProve(reaching, context, depth + 1);

            default:
                // 语义类型已经是标量（宽度 ≤ 64）的值本身就是自己的广播值。
                return AsValue(expression, context);
        }
    }

    /// <summary>
    /// 这个值是不是"直接从内存读出来的"（沿到达定义 / <c>Deref</c> 各追一层）。
    /// 只认 <c>load.compound</c> / <c>load.unknown</c> 且**位移是常量**的形态。
    /// </summary>
    private static SemanticExpression.RuntimeIntrinsic? RawLoadOf(
        SemanticExpression expression,
        LaneContext context)
    {
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Local local)
            {
                break;
            }

            if (!seen.Add(local.Id))
            {
                return null;
            }

            if (SemanticDefinitions.Reaching(
                    local,
                    context.Method,
                    context.Block,
                    context.StatementIndex) is { } reached
                && !ReferenceEquals(reached, expression))
            {
                expression = reached;
                continue;
            }

            if (SemanticDefinitions.Deref(local, context.Definitions) is { } deref
                && !ReferenceEquals(deref, expression))
            {
                expression = deref;
                continue;
            }

            return null;
        }

        return expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound" or "load.unknown",
            Arguments.Length: 1 or 2
        } load
            && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _))
            ? load
            : null;
    }

    /// <summary>
    /// 广播出来的标量和 lane 一样宽：比 lane 宽的值（8 字节寄存器里的两条 4 字节 lane、两寄存器结构体的高 8 字节）
    /// 不是这条 lane 的广播，它的 lane k 是第 k 段位。全零的常量每条 lane 都是 0，不受这条限制。
    /// </summary>
    private static bool FitsLane(SemanticExpression broadcast, SemanticExpression.RuntimeIntrinsic lane)
    {
        if (broadcast is SemanticExpression.Constant constant
            && SemanticConstants.TryInt64(constant, out var bits)
            && bits == 0)
        {
            return true;
        }

        var laneWidth = lane.AccessWidth > 0 ? lane.AccessWidth : LaneWidth(lane.Type);
        var width = Analyst.ProposalVerifier.WidthOf(broadcast.Type);
        if (laneWidth == 0)
        {
            return width == 0;
        }

        return width == 0 || width <= laneWidth;
    }

    /// <summary>lane 宽度（指令没记时按类型）：float / ≤32 位整数是 4，64 位标量/引用是 8，未知类型返回 0 避免将宽值误塞进窄 lane。</summary>
    private static int ExactLaneWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
        TypeConstraint.Integer { Width: 32 or 64 } integer => integer.Width / 8,
        _ => 0
    };

    private static long LaneWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: <= 32 } => 4,
        TypeConstraint.Float { Width: 64 } => 8,
        TypeConstraint.Integer { Width: <= 32 } => 4,
        TypeConstraint.Integer { Width: 64 } => 8,
        TypeConstraint.Enum { Underlying.Width: <= 32 } => 4,
        TypeConstraint.Enum { Underlying.Width: 64 } => 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        _ => 0
    };

    /// <summary>
    /// 这个值是不是"直接从内存读出来的"（沿到达定义 / <c>Deref</c> 各追一层）。
    /// </summary>
    /// <summary>
    /// 宽度 ≤ 64 的整数 / 浮点即标量——但**当访存基址用过的局部**与**丢失的 sp 开槽**不算：
    /// 那是地址，折成"广播值"等于把整条访存的位移丢掉。
    /// </summary>
    private static SemanticExpression? AsValue(SemanticExpression expression, LaneContext context)
    {
        if (FramePointerAddressFolding.IsLostStackAllocation(expression))
        {
            return null;
        }

        if (expression is SemanticExpression.Local local
            && (SemanticDefinitions.Deref(local, context.Definitions) is { } deref
                && !ReferenceEquals(deref, expression)
                && FramePointerAddressFolding.IsLostStackAllocation(deref)))
        {
            return null;
        }

        return AsScalar(expression);
    }

    /// <summary>
    /// 方法里被当**访存基址**用过的局部号：`load.*` 的第 0 路、`store.*` 的目标路
    /// （`store.compound` 4 参取第 3 路、3 参在末路是常量时取第 2 路、其余取末路）。
    /// 只做形状识别，与类型名 / 脚本无关。
    /// </summary>
    private static HashSet<int> MemoryBases(SemanticMethod method)
    {
        var bases = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store || store.Arguments.IsEmpty)
            {
                continue;
            }

            var index = -1;
            if (store.Name.StartsWith("load.", StringComparison.Ordinal))
            {
                index = 0;
            }
            else if (store.Name.StartsWith("store.", StringComparison.Ordinal))
            {
                index = store.Arguments.Length switch
                {
                    4 when store.Name == "store.compound" => 2,
                    3 when store.Name == "store.compound"
                        && SemanticConstants.TryInt64(store.Arguments[2], out _) => 1,
                    _ => store.Arguments.Length - 1
                };
            }

            if (index >= 0 && index < store.Arguments.Length
                && store.Arguments[index] is SemanticExpression.Local basis)
            {
                bases.Add(basis.Id);
            }
        }

        return bases;
    }

    /// <summary>宽度 ≤ 64 位的整数 / 浮点即标量。</summary>
    private static SemanticExpression? AsScalar(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: <= 64 }
            or TypeConstraint.Float { Width: <= 64 }
            or TypeConstraint.Enum
            ? expression
            : null;

    /// <summary>折出来的标量类型：更宽的整数 / 浮点；整数与浮点混合取浮点。</summary>
    private static TypeConstraint SumType(
        ImmutableArray<SemanticExpression> operands,
        EvidenceSet evidence)
    {
        var width = 0;
        var isFloat = false;
        foreach (var operand in operands)
        {
            switch (operand.Type)
            {
                case TypeConstraint.Float { Width: var floatWidth }:
                    isFloat = true;
                    width = Math.Max(width, floatWidth);
                    break;
                case TypeConstraint.Integer { Width: var integerWidth }:
                    width = Math.Max(width, integerWidth);
                    break;
                case TypeConstraint.Enum { Underlying: var underlying }:
                    width = Math.Max(width, underlying.Width);
                    break;
            }
        }

        if (width == 0)
        {
            return operands.Length > 0
                ? operands[0].Type
                : new TypeConstraint.Unknown(evidence);
        }

        return isFloat
            ? new TypeConstraint.Float(width, evidence)
            : new TypeConstraint.Integer(width, Signedness.Signed, evidence);
    }
}
