using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ModfFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 C <c>modf</c>/<c>modff</c> 收成源码形状。
///
/// libm 约定（2020–6000 的 il2cpp 都直接 <c>bl modf@PLT</c>）是
/// <c>frac = modf(x, &amp;iptr)</c>：向零截断写进 <c>*iptr</c>，返回小数部分。
/// AAPCS64 先记整数寄存器，语义层常看见 <c>call.modf(iptr, x)</c>，还可能夹着
/// 隐藏 <c>MethodInfo*</c>。
///
/// <c>*iptr</c> 落在丢失的 <c>sp-N</c> 槽、结果又没人用时，这是编译器开的临时
/// 整数部分，源码里没有；整句删掉。结果有人用时改成 <c>x - Truncate(x)</c>。
/// </summary>
public static class ModfFolding
{
    private static readonly TypeKey Math = new("mscorlib.dll", "System", "Math");
    private static readonly TypeKey MathF = new("mscorlib.dll", "System", "MathF");

    public static ModfFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new SlotDefinitions(SemanticDefinitions.Collect(method));
        definitions.Slots.UnionWith(ModfOnlySlots(method, definitions));

        // `modf(x, &iptr)` 把**整数部分**写进 `*iptr`。目的槽被后文读时，那些读就是整数部分。
        // 不先记下来，整句会被当成"没用的编译器临时"删掉，后面只剩一条**没有写者**的
        // `load.unknown(sp, N)`（实测 `SeaWaterPlane::ComputeSettingsHash`：`Math.Round`
        // 的内联实现里 ±0.5 那一支读 `[sp+8]`，十条 lost-sp 残留全在这里）。
        var integrals = CollectIntegrals(method, definitions);
        // `modf` 的**返回值**是小数部分，落在 v0；调用后紧跟的那颗 clobber 就是它。
        // 读那颗 clobber 的地方写成 `x - Truncate(x)`——不这么接，`default(double)`
        // 会一路留到发射层（实测 `MeshWelder.VertexKey::.ctor` 的 ±0.5 判定）。
        var fractionals = CollectFractionals(method, definitions);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (integrals.TryGetValue((block.Id, position), out var slots))
                {
                    var replaced = ReplaceIntegralReads(statement, definitions, slots, ref folded);
                    if (!ReferenceEquals(replaced, statement))
                    {
                        statement = replaced;
                        changed = true;
                    }
                }

                if (fractionals.Count != 0)
                {
                    var replaced = ReplaceLocalReads(statement, fractionals, ref folded);
                    if (!ReferenceEquals(replaced, statement))
                    {
                        statement = replaced;
                        changed = true;
                    }
                }

                if (statement is SemanticStatement.Expression expression
                    && TrySplit(
                        expression.Value,
                        definitions,
                        out var unusedDest,
                        out var unusedValue))
                {
                    if (IsUnusedTempDestination(unusedDest, definitions))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    // 帧槽局部被复写过（不在 ModfOnlySlots 里）：modf 仍会向该浮点槽写入整数部分 `Truncate(x)`。
                    if (unusedDest is SemanticExpression.Local { Type: TypeConstraint.Float } reusedSlot)
                    {
                        statements.Add(new SemanticStatement.Assign(reusedSlot, Integral(unusedValue), statement.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
                    continue;
                }

                // 赋给结果的 modf 调用若写向已复用的浮点帧槽局部（非 ModfOnlySlots），在把调用折为 `x - Truncate(x)` 之前，
                // 必须同步发射 `slot = Truncate(x)`，否则后续对 `slot` 的读会接到复写前的过期值。
                if (ModfStatementCall(statement) is { } modfCall
                    && TrySplit(modfCall, definitions, out var modfDest, out var modfValue)
                    && modfDest is SemanticExpression.Local { Type: TypeConstraint.Float } writtenSlot
                    && !definitions.Slots.Contains(writtenSlot.Id))
                {
                    statements.Add(new SemanticStatement.Assign(writtenSlot, Integral(modfValue), statement.Evidence));
                    changed = true;
                }

                var next = Rewrite(statement, definitions, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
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
            ? new ModfFoldingResult(method, 0)
            : new ModfFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                RewriteAssign(assign, definitions, ref folded),
            SemanticStatement.Expression expression =>
                RewriteExpression(expression, definitions, ref folded),
            SemanticStatement.Return { Value: { } value } returned =>
                RewriteReturn(returned, value, definitions, ref folded),
            SemanticStatement.ConditionalBranch branch =>
                RewriteBranch(branch, definitions, ref folded),
            _ => statement
        };

    private static SemanticStatement RewriteAssign(
        SemanticStatement.Assign assign,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var value = Rewrite(assign.Value, definitions, ref folded);
        return ReferenceEquals(value, assign.Value) ? assign : assign with { Value = value };
    }

    private static SemanticStatement RewriteExpression(
        SemanticStatement.Expression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var value = Rewrite(expression.Value, definitions, ref folded);
        return ReferenceEquals(value, expression.Value)
            ? expression
            : expression with { Value = value };
    }

    private static SemanticStatement RewriteReturn(
        SemanticStatement.Return returned,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var next = Rewrite(value, definitions, ref folded);
        return ReferenceEquals(next, value) ? returned : returned with { Value = next };
    }

    private static SemanticStatement RewriteBranch(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var condition = Rewrite(branch.Condition, definitions, ref folded);
        return ReferenceEquals(condition, branch.Condition)
            ? branch
            : branch with { Condition = condition };
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (TrySplit(expression, definitions, out _, out var value))
        {
            folded++;
            return Fractional(value);
        }

        return expression switch
        {
            SemanticExpression.Binary binary => RewriteBinary(binary, definitions, ref folded),
            SemanticExpression.Unary unary => RewriteUnary(unary, definitions, ref folded),
            SemanticExpression.Call call => RewriteCall(call, definitions, ref folded),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                RewriteIntrinsic(intrinsic, definitions, ref folded),
            SemanticExpression.NewObject created =>
                RewriteNewObject(created, definitions, ref folded),
            _ => expression
        };
    }

    private static SemanticExpression RewriteBinary(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var left = Rewrite(binary.Left, definitions, ref folded);
        var right = Rewrite(binary.Right, definitions, ref folded);
        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
            ? binary
            : binary with { Left = left, Right = right };
    }

    private static SemanticExpression RewriteUnary(
        SemanticExpression.Unary unary,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var operand = Rewrite(unary.Operand, definitions, ref folded);
        return ReferenceEquals(operand, unary.Operand)
            ? unary
            : unary with { Operand = operand };
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var receiver = call.Receiver is { } value
            ? Rewrite(value, definitions, ref folded)
            : null;
        var arguments = RewriteAll(call.Arguments, definitions, ref folded);
        return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
            ? call
            : call with { Receiver = receiver, Arguments = arguments };
    }

    private static SemanticExpression RewriteNewObject(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var arguments = RewriteAll(created.Arguments, definitions, ref folded);
        return arguments == created.Arguments ? created : created with { Arguments = arguments };
    }

    private static SemanticExpression RewriteIntrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var arguments = RewriteAll(intrinsic.Arguments, definitions, ref folded);
        return arguments == intrinsic.Arguments
            ? intrinsic
            : intrinsic with { Arguments = arguments };
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var next = Rewrite(arguments[index], definitions, ref folded);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static bool TrySplit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression destination,
        out SemanticExpression value)
    {
        destination = null!;
        value = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsModfName(intrinsic.Name))
        {
            return false;
        }

        foreach (var argument in intrinsic.Arguments)
        {
            var peeled = SemanticDefinitions.Deref(argument, definitions);
            if (IsHiddenMethodInfo(peeled) || destination is not null)
            {
                continue;
            }

            if (LooksLikePointer(peeled, definitions))
            {
                destination = argument;
            }
        }

        // 帧变量恢复把 `*iptr` 那颗帧槽换成了局部，取址也换成局部本身（运行时内建的实参局部按「经地址写」算，
        // 见 SemanticDefUse）。整数寄存器那一位（AAPCS64 里排在最前）上是个从没被赋值过的浮点局部：
        // 那就是槽，代表它的地址。
        if (destination is null && SlotDestination(intrinsic, definitions) is { } slot)
        {
            destination = slot;
        }

        // libm：double modf(double x, double* iptr)（modff 是 float）。x 走 d0 / s0，iptr 走 x0。
        // 实参个数没解出来时 x1… 里的现场整数也跟着进来，排在浮点实参前面；整数不可能是 x。
        // 有定型的浮点实参就取它，否则取第一颗不是整数的。
        SemanticExpression? untyped = null;
        foreach (var argument in intrinsic.Arguments)
        {
            if (ReferenceEquals(argument, destination))
            {
                continue;
            }

            var peeled = SemanticDefinitions.Deref(argument, definitions);
            if (IsHiddenMethodInfo(peeled))
            {
                continue;
            }

            if (argument.Type is TypeConstraint.Float || peeled.Type is TypeConstraint.Float)
            {
                value = argument;
                break;
            }

            if (untyped is null
                && argument.Type is not TypeConstraint.Integer
                && peeled.Type is not TypeConstraint.Integer)
            {
                untyped = argument;
            }
        }

        value ??= untyped!;
        return value is not null && destination is not null;
    }

    private static bool IsModfName(string name)
    {
        var leaf = name.StartsWith("call.", StringComparison.Ordinal)
            ? name["call.".Length..]
            : name;
        return leaf is "modf" or "modff";
    }

    /// <summary>
    /// 实参里第一颗不是隐藏 MethodInfo 的浮点局部，且它是只经 modf 写的帧槽（见 <see cref="ModfOnlySlots"/>）。
    /// 后面还得有别的实参当 x，否则不认。
    /// </summary>
    private static SemanticExpression.Local? SlotDestination(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IptrArgument(intrinsic, definitions) is { } local
        && definitions is SlotDefinitions { Slots: var slots }
        && slots.Contains(local.Id)
            ? local
            : null;

    /// <summary>整数寄存器那一位（AAPCS64 里排在最前、跳过隐藏 MethodInfo）上的浮点局部；后面还得有别的实参当 x。</summary>
    private static SemanticExpression.Local? IptrArgument(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var arguments = intrinsic.Arguments
            .Where(argument => !IsHiddenMethodInfo(SemanticDefinitions.Deref(argument, definitions)))
            .ToArray();
        return arguments.Length >= 2 && arguments[0] is SemanticExpression.Local { Type: TypeConstraint.Float } local
            ? local
            : null;
    }

    /// <summary>
    /// 只经 modf 写的帧槽局部：从没被整颗赋值，全方法的每一次出现要么是某次 modf 的 <c>*iptr</c> 实参，要么是普通的读
    /// （不在别的运行时内建 / store 的实参里、不按引用传、不是字段写的根）。帧槽被复用时（同一个 <c>sp+8</c> 后来又装了要装箱的整数），
    /// 别处那次写在这里看不见，它就不是只装整数部分的槽，整颗不认。
    /// </summary>
    private static HashSet<int> ModfOnlySlots(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var candidates = new HashSet<int>();
        var statements = method.Blocks.SelectMany(block => block.Statements).ToArray();
        foreach (var expression in statements.SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                && IsModfName(intrinsic.Name)
                && IptrArgument(intrinsic, definitions) is { } local
                && !definitions.ContainsKey(local.Id))
            {
                candidates.Add(local.Id);
            }
        }

        if (candidates.Count == 0)
        {
            return candidates;
        }

        var rejected = new HashSet<int>();
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: var target } assign:
                    RejectWritten(target, candidates, rejected);
                    ScanSlotUses(assign.Value, candidates, rejected, definitions);
                    ScanSlotUses(target, candidates, rejected, definitions);
                    break;
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var local in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                    {
                        if (candidates.Contains(local.Id))
                        {
                            rejected.Add(local.Id);
                        }
                    }

                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        ScanSlotUses(root, candidates, rejected, definitions);
                    }

                    break;
            }
        }

        candidates.ExceptWith(rejected);
        return candidates;
    }

    private static void RejectWritten(SemanticExpression target, HashSet<int> candidates, HashSet<int> rejected)
    {
        while (target is SemanticExpression.Field { Receiver: { } receiver })
        {
            target = receiver;
        }

        if (target is SemanticExpression.Local local && candidates.Contains(local.Id))
        {
            rejected.Add(local.Id);
        }
    }

    /// <summary>出现在别的运行时内建 / 调用实参里（modf 的 iptr 位除外）的候选槽都不算只经 modf 写。</summary>
    private static void ScanSlotUses(
        SemanticExpression expression,
        HashSet<int> candidates,
        HashSet<int> rejected,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var iptr = IsModfName(intrinsic.Name) ? IptrArgument(intrinsic, definitions) : null;
                foreach (var argument in intrinsic.Arguments)
                {
                    if (argument is SemanticExpression.Local local && candidates.Contains(local.Id) && !ReferenceEquals(argument, iptr))
                    {
                        rejected.Add(local.Id);
                    }

                    ScanSlotUses(argument, candidates, rejected, definitions);
                }

                return;
            }

            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    ScanSlotUses(receiver, candidates, rejected, definitions);
                }

                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (call.Arguments[index] is SemanticExpression.Local local
                        && candidates.Contains(local.Id)
                        && !call.ParameterTypes.IsDefaultOrEmpty
                        && index < call.ParameterTypes.Length
                        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                    {
                        rejected.Add(local.Id);
                    }

                    ScanSlotUses(call.Arguments[index], candidates, rejected, definitions);
                }

                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    ScanSlotUses(child, candidates, rejected, definitions);
                }

                return;
        }
    }

    /// <summary>定义表外加一份「只经 modf 写的帧槽」，随定义表一起传给各处判据。</summary>
    private sealed class SlotDefinitions(IReadOnlyDictionary<int, SemanticExpression> inner)
        : IReadOnlyDictionary<int, SemanticExpression>
    {
        public HashSet<int> Slots { get; } = [];

        public SemanticExpression this[int key] => inner[key];

        public IEnumerable<int> Keys => inner.Keys;

        public IEnumerable<SemanticExpression> Values => inner.Values;

        public int Count => inner.Count;

        public bool ContainsKey(int key) => inner.ContainsKey(key);

        public bool TryGetValue(int key, [System.Diagnostics.CodeAnalysis.MaybeNullWhen(false)] out SemanticExpression value) =>
            inner.TryGetValue(key, out value);

        public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator() => inner.GetEnumerator();

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>槽局部当 <c>*iptr</c> 时的整数部分键：编号配一个不可能是帧位移的偏移，和按地址算的键分开。</summary>
    private const long SlotKeyOffset = long.MinValue;

    private static bool IsHiddenMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: var name
        } && (name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || name.StartsWith("metadata.method", StringComparison.Ordinal));

    private static bool LooksLikePointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
                    or "arm64.store_writeback" or "Default" or "Uninitialized"
            } => true,
            SemanticExpression.Local { Type: TypeConstraint.Integer } => true,
            SemanticExpression.Parameter { Type: TypeConstraint.Integer } => true,
            SemanticExpression.Local local
                when definitions.TryGetValue(local.Id, out var defined)
                    && IsCompilerTempDefinition(defined) => true,
            _ => FramePointerAddressFolding.IsLostStackAllocation(expression)
        };

    /// <summary>
    /// Mathf.RoundToInt / 同类助手会 <c>modf(x, &amp;tmp)</c> 再自己 <c>Round</c>。
    /// tmp 是丢失的 sp 槽、裸 Default，或 <c>t = default</c> 的编译器局部，源码里没有。
    /// </summary>
    private static bool IsUnusedTempDestination(
        SemanticExpression destination,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeled = SemanticDefinitions.Deref(destination, definitions);
        return destination is SemanticExpression.Local slot && definitions is SlotDefinitions { Slots: var slots } && slots.Contains(slot.Id)
            || FramePointerAddressFolding.TryOffsetFromLostFrame(destination, definitions, out _)
            || FramePointerAddressFolding.IsLostStackAllocation(peeled)
            || IsCompilerTempDefinition(peeled)
            || destination is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && IsCompilerTempDefinition(defined);
    }

    private static bool IsCompilerTempDefinition(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    /// <summary>
    /// `modf` 的返回值（小数部分）在那颗"调用破坏了 caller-saved 寄存器 v0"上。
    /// 记下 `clobber 局部编号 → x`，读它的地方换成 `x - Truncate(x)`。
    /// </summary>
    private static Dictionary<int, SemanticExpression> CollectFractionals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var fractionals = new Dictionary<int, SemanticExpression>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Expression { Value: var call }
                    || !TrySplit(call, definitions, out var destination, out var value)
                    || !IsUnusedTempDestination(destination, definitions))
                {
                    continue;
                }

                for (var probe = index + 1; probe < block.Statements.Length; probe++)
                {
                    if (block.Statements[probe] is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local clobber,
                            Value: SemanticExpression.Unknown { Reason: var reason }
                        }
                        && reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal))
                    {
                        fractionals[clobber.Id] = value;
                        break;
                    }

                    // 只有紧跟的同一条路径上的 clobber 才是这次 modf 的返回值。
                    if (block.Statements[probe] is not SemanticStatement.Assign
                        {
                            Value: SemanticExpression.Unknown
                        })
                    {
                        break;
                    }
                }
            }
        }

        return fractionals;
    }

    /// <summary>把读那颗 clobber 的地方换成 `x - Truncate(x)`（没改就返回原对象）。</summary>
    private static SemanticStatement ReplaceLocalReads(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> fractionals,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign
                when ReplaceLocalReads(assign.Value, fractionals, ref folded) is var value
                    && !ReferenceEquals(value, assign.Value) =>
                assign with { Value = value },
            SemanticStatement.Expression expression
                when ReplaceLocalReads(expression.Value, fractionals, ref folded) is var value
                    && !ReferenceEquals(value, expression.Value) =>
                expression with { Value = value },
            SemanticStatement.Return { Value: { } returned }
                when ReplaceLocalReads(returned, fractionals, ref folded) is var value
                    && !ReferenceEquals(value, returned) =>
                statement is SemanticStatement.Return original ? original with { Value = value } : statement,
            SemanticStatement.Throw thrown
                when ReplaceLocalReads(thrown.Value, fractionals, ref folded) is var value
                    && !ReferenceEquals(value, thrown.Value) =>
                thrown with { Value = value },
            SemanticStatement.ConditionalBranch branch
                when ReplaceLocalReads(branch.Condition, fractionals, ref folded) is var value
                    && !ReferenceEquals(value, branch.Condition) =>
                branch with { Condition = value },
            SemanticStatement.StoreIntrinsic store
                when ReplaceAllLocalReads(store.Arguments, fractionals, ref folded) is var arguments
                    && arguments != store.Arguments =>
                store with { Arguments = arguments },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> ReplaceAllLocalReads(
        ImmutableArray<SemanticExpression> arguments,
        Dictionary<int, SemanticExpression> fractionals,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var next = ReplaceLocalReads(arguments[index], fractionals, ref folded);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static SemanticExpression ReplaceLocalReads(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> fractionals,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local
            && fractionals.TryGetValue(local.Id, out var value))
        {
            folded++;
            return Fractional(value);
        }

        switch (expression)
        {
            case SemanticExpression.Binary binary:
            {
                var left = ReplaceLocalReads(binary.Left, fractionals, ref folded);
                var right = ReplaceLocalReads(binary.Right, fractionals, ref folded);
                return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
            }

            case SemanticExpression.Unary unary:
            {
                var operand = ReplaceLocalReads(unary.Operand, fractionals, ref folded);
                return ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
            }

            case SemanticExpression.Call call:
            {
                var receiver = call.Receiver is { } existing
                    ? ReplaceLocalReads(existing, fractionals, ref folded)
                    : null;
                var arguments = ReplaceAllLocalReads(call.Arguments, fractionals, ref folded);
                return call.Receiver is null
                    ? (arguments == call.Arguments ? call : call with { Arguments = arguments })
                    : (ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                        ? call
                        : call with { Receiver = receiver, Arguments = arguments });
            }

            case SemanticExpression.Field { Receiver: { } fieldReceiver } field:
            {
                var receiver = ReplaceLocalReads(fieldReceiver, fractionals, ref folded);
                return ReferenceEquals(receiver, fieldReceiver) ? field : field with { Receiver = receiver };
            }

            case SemanticExpression.NewObject created:
            {
                var arguments = ReplaceAllLocalReads(created.Arguments, fractionals, ref folded);
                return arguments == created.Arguments ? created : created with { Arguments = arguments };
            }

            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var arguments = ReplaceAllLocalReads(intrinsic.Arguments, fractionals, ref folded);
                return arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
            }

            case SemanticExpression.ArrayElement element:
            {
                var array = ReplaceLocalReads(element.Array, fractionals, ref folded);
                var index = ReplaceLocalReads(element.Index, fractionals, ref folded);
                var second = element.Second is { } trailing ? ReplaceLocalReads(trailing, fractionals, ref folded) : null;
                return ReferenceEquals(array, element.Array) && ReferenceEquals(index, element.Index) && ReferenceEquals(second, element.Second)
                    ? element
                    : element with { Array = array, Index = index, Second = second };
            }

            default:
                return expression;
        }
    }

    /// <summary>
    /// 目的指针被后文读的 modf：算出**每一处读**该接到哪个整数部分。
    /// 同一颗槽会被多次 modf 复用（实测 `SeaWaterPlane::ComputeSettingsHash`：
    /// 五次 `Math.Round` 内联共用一个 `sp+8`），所以不能按槽号"最后写的赢"，
    /// 要按**支配关系**挑最近的那次写：同块里取读之前最后一条，跨块取支配读所在块、
    /// 且被其余候选支配的那一条（支配者之间是全序，最近的唯一）。
    /// </summary>
    private static Dictionary<(int Block, int Index), Dictionary<(int Basis, long Offset), SemanticExpression>>
        CollectIntegrals(
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var writers = new List<((int Basis, long Offset) Key, int Block, int Index, SemanticExpression Value)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (ModfStatementCall(block.Statements[index]) is not { } call
                    || !TrySplit(call, definitions, out var destination, out var value)
                    || !IsUnusedTempDestination(destination, definitions))
                {
                    continue;
                }

                if (destination is SemanticExpression.Local slot && definitions is SlotDefinitions { Slots: var slots } && slots.Contains(slot.Id))
                {
                    writers.Add(((slot.Id, SlotKeyOffset), block.Id, index, value));
                }
                else if (TryAddress(destination, definitions, out var basis, out var offset))
                {
                    writers.Add(((basis, offset), block.Id, index, value));
                }
            }
        }

        if (writers.Count == 0)
        {
            return [];
        }

        var dominators = SemanticDominators.Compute(method);
        // 槽局部的读就是裸局部（帧变量恢复把 `load(sp, 8)` 换成了它）。
        var slotKeys = writers
            .Where(writer => writer.Key.Offset == SlotKeyOffset)
            .Select(writer => writer.Key.Basis)
            .ToHashSet();
        var perStatement = new Dictionary<(int, int), Dictionary<(int, long), SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // 这一句自己就是写那颗槽的 modf 时，实参位上的槽局部是地址，不是读。
                var written = ModfStatementCall(block.Statements[index]) is { } writer
                    && TrySplit(writer, definitions, out var writtenSlot, out _)
                    && writtenSlot is SemanticExpression.Local writtenLocal
                        ? writtenLocal.Id
                        : (int?)null;
                foreach (var expression in SemanticExpressionWalk.All(block.Statements[index]))
                {
                    (int, long) key;
                    if (expression is SemanticExpression.Local read && slotKeys.Contains(read.Id) && read.Id != written)
                    {
                        key = (read.Id, SlotKeyOffset);
                    }
                    else if (expression is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound" or "load.compound_part"
                        }
                        || !TryAddress(expression, definitions, out var basis, out var offset))
                    {
                        continue;
                    }
                    else
                    {
                        key = (basis, offset);
                    }

                    if (!perStatement.TryGetValue((block.Id, index), out var slots))
                    {
                        perStatement[(block.Id, index)] = slots = [];
                    }

                    if (!slots.ContainsKey(key)
                        && DominatingIntegral(writers, dominators, key, block.Id, index) is { } integral)
                    {
                        slots[key] = integral;
                    }
                }
            }
        }

        return perStatement;
    }

    /// <summary>
    /// 语句里那次 modf：表达式语句 <c>modf(&amp;ip, x)</c>，或小数部分已经落进结果局部的
    /// <c>r = modf(&amp;ip, x)</c>（libm 把小数部分放在 d0；降层认出了结果寄存器就写成赋值）。
    /// 两种写法里 <c>*ip</c> 都是 x 的整数部分。
    /// </summary>
    private static SemanticExpression? ModfStatementCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: var call } => call,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var call } => call,
            _ => null
        };

    private static SemanticExpression? DominatingIntegral(
        List<((int Basis, long Offset) Key, int Block, int Index, SemanticExpression Value)> writers,
        SemanticDominators dominators,
        (int Basis, long Offset) key,
        int block,
        int index)
    {
        SemanticExpression? sameBlock = null;
        ((int, long) Key, int Block, int Index, SemanticExpression Value)? nearest = null;
        foreach (var writer in writers)
        {
            if (writer.Key != key)
            {
                continue;
            }

            if (writer.Block == block)
            {
                if (writer.Index < index)
                {
                    sameBlock = writer.Value;
                }

                continue;
            }

            if (!dominators.Dominates(writer.Block, block))
            {
                continue;
            }

            // 支配者之间全序：被现有最近的支配 = 更深 = 更近。
            if (nearest is not { } current || dominators.Dominates(current.Block, writer.Block))
            {
                nearest = writer;
            }
        }

        return sameBlock ?? nearest?.Value;
    }

    private static SemanticStatement ReplaceIntegralReads(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int Basis, long Offset), SemanticExpression> integrals,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign
                when ReplaceIntegralReads(assign.Value, definitions, integrals, ref folded) is var value
                    && !ReferenceEquals(value, assign.Value) =>
                assign with { Value = value },
            SemanticStatement.Expression expression
                when ReplaceIntegralReads(expression.Value, definitions, integrals, ref folded) is var value
                    && !ReferenceEquals(value, expression.Value) =>
                expression with { Value = value },
            SemanticStatement.Return { Value: { } returned }
                when ReplaceIntegralReads(returned, definitions, integrals, ref folded) is var value
                    && !ReferenceEquals(value, returned) =>
                statement is SemanticStatement.Return original ? original with { Value = value } : statement,
            SemanticStatement.Throw thrown
                when ReplaceIntegralReads(thrown.Value, definitions, integrals, ref folded) is var value
                    && !ReferenceEquals(value, thrown.Value) =>
                thrown with { Value = value },
            SemanticStatement.ConditionalBranch branch
                when ReplaceIntegralReads(branch.Condition, definitions, integrals, ref folded) is var value
                    && !ReferenceEquals(value, branch.Condition) =>
                branch with { Condition = value },
            SemanticStatement.StoreIntrinsic store
                when ReplaceAllIntegralReads(store.Arguments, definitions, integrals, ref folded) is var arguments
                    && arguments != store.Arguments =>
                store with { Arguments = arguments },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> ReplaceAllIntegralReads(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int Basis, long Offset), SemanticExpression> integrals,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var next = ReplaceIntegralReads(arguments[index], definitions, integrals, ref folded);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static SemanticExpression ReplaceIntegralReads(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int Basis, long Offset), SemanticExpression> integrals,
        ref int folded)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
            }
            && TryAddress(expression, definitions, out var basis, out var offset)
            && integrals.TryGetValue((basis, offset), out var value))
        {
            // 读的宽度可能比算出来的宽（落层按寄存器宽度记），整数部分本身是拿值算的。
            folded++;
            return Integral(value);
        }

        if (expression is SemanticExpression.Local slot
            && integrals.TryGetValue((slot.Id, SlotKeyOffset), out var slotValue))
        {
            folded++;
            return Integral(slotValue);
        }

        switch (expression)
        {
            case SemanticExpression.Binary binary:
            {
                var left = ReplaceIntegralReads(binary.Left, definitions, integrals, ref folded);
                var right = ReplaceIntegralReads(binary.Right, definitions, integrals, ref folded);
                return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
            }

            case SemanticExpression.Unary unary:
            {
                var operand = ReplaceIntegralReads(unary.Operand, definitions, integrals, ref folded);
                return ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
            }

            case SemanticExpression.Call call:
            {
                var receiver = call.Receiver is { } existing
                    ? ReplaceIntegralReads(existing, definitions, integrals, ref folded)
                    : null;
                var arguments = ReplaceAllIntegralReads(call.Arguments, definitions, integrals, ref folded);
                return call.Receiver is null
                    ? (arguments == call.Arguments ? call : call with { Arguments = arguments })
                    : (ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                        ? call
                        : call with { Receiver = receiver, Arguments = arguments });
            }

            case SemanticExpression.Field { Receiver: { } fieldReceiver } field:
            {
                var receiver = ReplaceIntegralReads(fieldReceiver, definitions, integrals, ref folded);
                return ReferenceEquals(receiver, fieldReceiver) ? field : field with { Receiver = receiver };
            }

            case SemanticExpression.NewObject created:
            {
                var arguments = ReplaceAllIntegralReads(created.Arguments, definitions, integrals, ref folded);
                return arguments == created.Arguments ? created : created with { Arguments = arguments };
            }

            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var arguments = ReplaceAllIntegralReads(intrinsic.Arguments, definitions, integrals, ref folded);
                return arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
            }

            case SemanticExpression.ArrayElement element:
            {
                var array = ReplaceIntegralReads(element.Array, definitions, integrals, ref folded);
                var index = ReplaceIntegralReads(element.Index, definitions, integrals, ref folded);
                var second = element.Second is { } trailing ? ReplaceIntegralReads(trailing, definitions, integrals, ref folded) : null;
                return ReferenceEquals(array, element.Array) && ReferenceEquals(index, element.Index) && ReferenceEquals(second, element.Second)
                    ? element
                    : element with { Array = array, Index = index, Second = second };
            }

            default:
                return expression;
        }
    }

    /// <summary>
    /// 地址归一到 <c>(基址局部编号, 字节位移)</c>。<c>8 + sp</c>、<c>ptr.add(sp, 8)</c>、
    /// <c>load.unknown(sp, 8)</c>、<c>load.compound_part(load.unknown(sp, 4), 1)</c> 都落成同一个键。
    /// </summary>
    private static bool TryAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int basis,
        out long offset,
        int depth = 0)
    {
        basis = -1;
        offset = 0;
        if (depth > 6)
        {
            return false;
        }

        // 先按形状解（能看穿 `x0 = sp + 8` 这种"局部持有地址"）；
        // 形状对不上时，局部**本身就是基址**——`sp#182` 的定义是
        // `丢失的 sp - 128`，走形状一定失败，只能以它的编号当基址。
        if (TryAddressShape(expression, definitions, out basis, out offset, depth))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local)
        {
            basis = local.Id;
            return true;
        }

        return false;
    }

    private static bool TryAddressShape(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int basis,
        out long offset,
        int depth)
    {
        basis = -1;
        offset = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        switch (current)
        {
            case SemanticExpression.Local local:
                basis = local.Id;
                return true;
            case SemanticExpression.Binary { Operator: "+" } sum:
                if (TryAddress(sum.Right, definitions, out basis, out var right, depth + 1)
                    && SemanticConstants.TryInt64(sum.Left, out var left))
                {
                    offset = right + left;
                    return true;
                }

                if (TryAddress(sum.Left, definitions, out basis, out var leftBase, depth + 1)
                    && SemanticConstants.TryInt64(sum.Right, out var rightAdd))
                {
                    offset = leftBase + rightAdd;
                    return true;
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
                when TryAddress(load.Arguments[0], definitions, out basis, out var loadBase, depth + 1)
                    && SemanticConstants.TryInt64(load.Arguments[1], out var loadExtra):
                offset = loadBase + loadExtra;
                return true;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "arm64.ext",
                    Arguments.Length: 2
                } part
                when SemanticConstants.TryInt64(part.Arguments[1], out var lane)
                    && TryAddress(part.Arguments[0], definitions, out basis, out var partBase, depth + 1)
                    && lane % 4 == 0:
                offset = partBase + lane;
                return true;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: 2
                } added
                when SemanticConstants.TryInt64(added.Arguments[1], out var delta)
                    && TryAddress(added.Arguments[0], definitions, out basis, out var addedBase, depth + 1):
                offset = addedBase + delta;
                return true;
            default:
                return false;
        }
    }

    private static SemanticExpression Integral(SemanticExpression value)
    {
        var truncate = new SemanticExpression.Call(
            new MethodKey(
                value.Type is TypeConstraint.Float { Width: 32 } ? MathF : Math,
                "Truncate"),
            "Truncate",
            null,
            [value],
            CallDispatch.Direct,
            value.Type,
            value.Evidence);
        return truncate;
    }

    private static SemanticExpression Fractional(SemanticExpression value)
    {
        var truncate = new SemanticExpression.Call(
            new MethodKey(
                value.Type is TypeConstraint.Float { Width: 32 } ? MathF : Math,
                "Truncate"),
            "Truncate",
            null,
            [value],
            CallDispatch.Direct,
            value.Type,
            value.Evidence);
        return new SemanticExpression.Binary(
            "-",
            value,
            truncate,
            value.Type,
            value.Evidence);
    }
}
