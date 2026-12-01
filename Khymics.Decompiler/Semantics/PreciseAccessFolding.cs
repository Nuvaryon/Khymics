using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record PreciseAccessFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 精确访存：宽读 / 宽写按访存本身的字节语义落到字段上。
/// <list type="bullet">
/// <item><c>load.compound_part(X, i)</c>：X 是一次宽读（q 寄存器 / ldp），IR 把它记成起点上的那个字段；
/// 第 i 条 lane（宽 w，取自 lane 的类型）在内存里是 X 的地址 + i×w。容器类型在那个位移上恰好有宽 w 的字段
/// （嵌套结构体逐层下钻）时，就是那个字段。</item>
/// <item><c>store.compound(v0, v1, 基址, 位移)</c>：基址是已定型的对象时，每条 lane 按布局落到字段上，拆成逐字段赋值。</item>
/// </list>
/// 位移与宽度只来自指令和 metadata 布局；对不上（跨字段、宽度不符、类型类别不符）就不动。
/// </summary>
public static class PreciseAccessFolding
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PRECISE") == "1";

    public static PreciseAccessFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IAnalystCatalog catalog)
        {
            return new PreciseAccessFoldingResult(method, 0);
        }

        var folding = new Folding(method, catalog);
        return folding.Run();
    }

    private sealed class Folding(SemanticMethod method, IAnalystCatalog catalog)
    {
        private readonly TypeKey _context = method.Method.DeclaringType;
        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions = SemanticDefinitions.Collect(method);
        private int _folded;

        /// <summary>il2cpp 数组对象头（klass、monitor、bounds、max_length）之后才是元素：2020–6000 的 64 位都是 32 字节。</summary>
        private const long ArrayHeader = 32;

        public PreciseAccessFoldingResult Run()
        {
            var plans = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
            var statements = new Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>>(ReferenceEqualityComparer.Instance);
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } element
                    && WholeStructElement(element) is { } elementAssign)
                {
                    statements[statement] = [elementAssign];
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" } store && Split(store) is { } assigns)
                {
                    statements[statement] = assigns;
                    continue;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var packed }
                    && SplitLanes(target, packed, statement.Evidence) is { } lanes)
                {
                    statements[statement] = lanes;
                    continue;
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } lane && Lane(lane) is { } field)
                    {
                        plans[lane] = field;
                    }
                    else if (SameArms(expression) is { } chosen)
                    {
                        plans[expression] = chosen;
                    }
                }
            }

            if (plans.Count == 0 && statements.Count == 0)
            {
                return new PreciseAccessFoldingResult(method, 0);
            }

            var blocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                if (!block.Statements.Any(statements.ContainsKey))
                {
                    continue;
                }

                var builder = ImmutableArray.CreateBuilder<SemanticStatement>();
                foreach (var statement in block.Statements)
                {
                    if (statements.TryGetValue(statement, out var replacement))
                    {
                        builder.AddRange(replacement);
                    }
                    else
                    {
                        builder.Add(statement);
                    }
                }

                blocks[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }

            var rewritten = blocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, blocks);
            if (plans.Count > 0)
            {
                rewritten = SemanticReachability.ReplaceByReference(rewritten, plans);
            }

            return new PreciseAccessFoldingResult(rewritten, _folded);
        }

        /// <summary>
        /// 宽读的第 i 条 lane（宽 w，取自 lane 的类型）就是被读的值在 [i×w, (i+1)×w) 上的那几个字节：
        /// <list type="bullet">
        /// <item>X 是字段读（IR 把宽读记成起点上的字段）：容器里位移 = 字段位移 + i×w；</item>
        /// <item>X 是结构体值（局部、形参）：结构体里位移 i×w；</item>
        /// <item>X 是恰好 w 宽的标量：第 0 条 lane 就是它；常量 0 的每条 lane 都是 0。</item>
        /// </list>
        /// </summary>
        private SemanticExpression? Lane(SemanticExpression.RuntimeIntrinsic lane)
        {
            if (lane.Arguments is not [var whole, var index]
                || !SemanticConstants.TryInt64(index, out var position)
                || position < 0
                || ProposalVerifier.WidthOf(lane.Type) is not (> 0 and var typed))
            {
                return null;
            }

            // lane 的步长取自指令（降层记在 AccessWidth 上：ldp s 每条 4 字节、ldp d 每条 8 字节）；类型只说明用了低几个字节。
            // 类型比 lane 还宽（寄存器类把 4 字节 lane 定成 f64）时类型不可信，按 lane 宽。
            var stride = lane.AccessWidth > 0 ? lane.AccessWidth : typed;
            var width = Math.Min(typed, stride);

            // lane 的 lane（两寄存器传进来的结构体：第 1 条 8 字节 lane 里再取第 0 条 4 字节 lane）：位移逐层累加到根。
            // 小端寄存器右移 8k 位，低位字节就是原值从第 k 字节起的那几个（lsr x8, x1, #32; fmov s1, w8）。
            var offset = position * stride;
            for (var depth = 0; depth < 4; depth++)
            {
                if (whole is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [var inner, var innerIndex]
                    } outer
                    && SemanticConstants.TryInt64(innerIndex, out var innerPosition)
                    && innerPosition >= 0
                    && (outer.AccessWidth > 0 ? outer.AccessWidth : ProposalVerifier.WidthOf(outer.Type)) is > 0 and var innerWidth
                    && offset + width <= innerWidth)
                {
                    offset += innerPosition * innerWidth;
                    whole = inner;
                    continue;
                }

                // 两个通用寄存器装着的 9–16 字节值（AAPCS64 的 x0:x1，RegisterLanes）：第 k 个寄存器字是原值 [8k, 8k+8)。
                if (whole is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Load,
                        Arguments: [var pair, var word]
                    }
                    && SemanticConstants.TryInt64(word, out var wordIndex)
                    && wordIndex >= 0
                    && offset + width <= RegisterLanes.LaneBytes)
                {
                    offset += wordIndex * RegisterLanes.LaneBytes;
                    whole = pair;
                    continue;
                }

                if (whole is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted, Right: var amount } shift
                    && SemanticConstants.TryInt64(amount, out var bits)
                    && bits > 0
                    && bits % 8 == 0
                    && ProposalVerifier.WidthOf(shift.Type) is > 0 and var registerWidth
                    && offset + width <= registerWidth - bits / 8)
                {
                    offset += bits / 8;
                    whole = shifted;
                    continue;
                }

                // 移位结果或寄存器字先进了一个只写一次的局部（x8 = pair >>u 32 / x8 = 第 1 个寄存器字）：按它的定义看。
                if (whole is SemanticExpression.Local local
                    && _definitions.TryGetValue(local.Id, out var defined)
                    && ShiftedOrWordSource(defined) is { } source
                    && (source is SemanticExpression.Parameter
                        || source is SemanticExpression.Local sourceLocal && _definitions.ContainsKey(sourceLocal.Id)))
                {
                    whole = defined;
                    continue;
                }

                break;
            }

            // 若 whole 是单赋值局部且其类型停在陈旧的 Unknown / 裸 ManagedReference（如 ldp 产出的 load_result#1440 = t1970:val ReadOnlySpan<char>），
            // 顺着定义看到真正的值类型宿主。
            if (whole is SemanticExpression.Local staleLocal
                && staleLocal.Type is not TypeConstraint.ManagedValue
                && _definitions.TryGetValue(staleLocal.Id, out var staleDefined)
                && staleDefined is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                && staleDefined.Type is TypeConstraint.ManagedValue)
            {
                whole = staleDefined;
            }

            var nested = offset - position * stride;

            SemanticExpression? field = null;
            if (whole is SemanticExpression.Field { Receiver: { } receiver, IsStatic: false } first
                && Container(receiver) is { } container
                && FieldOffset(container, first.Key) is { } start)
            {
                field = LanePath(receiver, container, start + nested + position * stride, width);
            }
            else if (whole is SemanticExpression.Local or SemanticExpression.Parameter
                     && whole.Type is TypeConstraint.ManagedValue { Type: var structure })
            {
                field = LanePath(whole, structure, nested + position * stride, width);
            }
            else if (nested != 0)
            {
                return null;
            }
            else if (position == 0
                     && whole is SemanticExpression.Local or SemanticExpression.Parameter
                     && whole.Type is TypeConstraint.Float or TypeConstraint.Integer
                     && ProposalVerifier.WidthOf(whole.Type) == width
                     && Compatible(whole.Type, lane.Type))
            {
                _folded++;
                Report("lane", lane, whole);
                return whole;
            }
            else if (whole is SemanticExpression.Constant constant
                     && SemanticConstants.TryInt64(constant, out var bits)
                     && bits == 0)
            {
                var zero = new SemanticExpression.Constant(
                    lane.Type is TypeConstraint.Float ? 0f : 0L,
                    lane.Type,
                    lane.Evidence);
                _folded++;
                Report("lane", lane, zero);
                return zero;
            }

            if (field is null || !Compatible(field.Type, lane.Type))
            {
                return null;
            }

            _folded++;
            Report("lane", lane, field);
            return field;
        }

        private static SemanticExpression? ShiftedOrWordSource(SemanticExpression defined) =>
            defined switch
            {
                SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted } => shifted,
                SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load, Arguments: [var pair, _] } => pair,
                _ => null
            };

        /// <summary>
        /// 宽写落到对象上：每条 lane 恰好是基址类型在那个位移上的一个字段（可嵌套），值的类别与字段对得上（常量按位即可）。
        /// </summary>
        private ImmutableArray<SemanticStatement>? Split(SemanticStatement.StoreIntrinsic store)
        {
            if (store.AccessWidth <= 0 || store.Arguments.Length < 2)
            {
                return null;
            }

            var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
            var values = store.Arguments[..^addressCount];
            var basis = store.Arguments[^addressCount];
            var offset = addressCount == 2 && SemanticConstants.TryInt64(store.Arguments[^1], out var displacement) ? displacement : 0;

            // 写回 / 指针加常量之后再写（`str x19, [x22, #0x18]!; stp w23, w21, [x22, #-0x10]`）：基址是「根 + 常量」，按根和累计位移落字段。
            // 包装那一层没定型（或沿用根的类型），按它自己查位移会落空或错开。
            (basis, offset) = Displaced(basis, offset);
            if (values.Length > 0
                && store.AccessWidth % values.Length == 0
                && ManagedArrayType.TryElement(basis.Type, out var declaredElement))
            {
                return SplitIntoElements(store, values, basis, declaredElement, offset);
            }

            if (values.Length == 0
                || store.AccessWidth % values.Length != 0
                || basis.Type is not TypeConstraint.ManagedReference { Type: { } owner }
                || ManagedArrayType.IsArray(basis.Type))
            {
                return null;
            }

            // AAPCS64 用 `stp x0, x1, [obj, #off]`（AccessWidth = 16）整颗写回 9–16 字节结构体字段（如 UniTask /
            // KeyValuePair / ReadOnlySpan）：首路已是该结构体值本身，次路是同一结构体的高位字段（偏移 >= 8）或第 1 寄存器字。
            // 逐 lane 拆会把首路按 8 字节塞进首字段而因类型不符失败；整颗落到 16 字节目标字段上。
            if (values.Length == 2
                && store.AccessWidth == 16
                && values[0].Type is TypeConstraint.ManagedValue { Type: var wholeType }
                && Path(basis, owner, offset, 16) is { Type: TypeConstraint.ManagedValue { Type: var fieldType } } wholeField
                && TypeKey.SameDefinition(fieldType, wholeType)
                && IsHighRegisterWordOf(values[1], values[0], wholeType))
            {
                _folded++;
                if (Trace)
                {
                    Console.Error.WriteLine($"[precise] {method.Method.Name} 整颗写16B {SemanticDump.Statement(store)} → {SemanticDump.Expression(wholeField)}");
                }

                return [new SemanticStatement.Assign(wholeField, values[0], store.Evidence)];
            }

            var laneWidth = store.AccessWidth / values.Length;
            var assigns = ImmutableArray.CreateBuilder<SemanticStatement>();
            for (var lane = 0; lane < values.Length; lane++)
            {
                var value = LowBytes(values[lane], laneWidth);
                if (Path(basis, owner, offset + lane * laneWidth, laneWidth) is not { } path)
                {
                    // 常量 0 写满这一段、却对不上一个字段：段里每个字节要么属于一个整个落在段里的叶子字段、要么是填充时，
                    // 这就是逐字段清零（填充不可观察）。有字段只被盖住一部分就不拆。
                    if (SemanticConstants.TryInt64(value, out var bits) && bits == 0
                        && ZeroedLeaves(basis, owner, offset + lane * laneWidth, offset + (lane + 1) * laneWidth, 0) is { } leaves)
                    {
                        foreach (var leaf in leaves)
                        {
                            assigns.Add(new SemanticStatement.Assign(leaf, ZeroOf(leaf.Type, store.Evidence), store.Evidence));
                        }

                        continue;
                    }

                    return null;
                }

                if (ScalarSlot(path, value, laneWidth) is var field && !Assignable(value, field.Type))
                {
                    return null;
                }

                assigns.Add(new SemanticStatement.Assign(field, value, store.Evidence));
            }

            _folded++;
            if (Trace)
            {
                Console.Error.WriteLine($"[precise] {method.Method.Name} 写 {SemanticDump.Statement(store)} → {assigns.Count} 个字段");
            }

            return assigns.ToImmutable();
        }

        /// <summary>
        /// 地址是「根 + 常量」（写回、指针 / 整数加减常量，可经只写一次的局部）：剥到根、位移累加。
        /// 根在这一路上必须不变——只写一次的局部，或从不被赋值的形参（含 this）；剥不到这样的根就原样返回。
        /// </summary>
        private (SemanticExpression Basis, long Offset) Displaced(SemanticExpression basis, long offset)
        {
            var root = basis;
            var total = offset;
            var seen = new HashSet<int>();
            for (var depth = 0; depth < 8; depth++)
            {
                var current = root is SemanticExpression.Local local && seen.Add(local.Id) && _definitions.TryGetValue(local.Id, out var defined)
                    ? defined
                    : root;
                if (current is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "arm64.store_writeback" or "arm64.address_writeback" or "ptr.add" or "arm64.add" or "arm64.sub",
                        Arguments: [var inner, var delta]
                    } wrapper
                    && SemanticConstants.TryInt64(delta, out var extra))
                {
                    root = inner;
                    total += wrapper.Name == "arm64.sub" ? -extra : extra;
                    continue;
                }

                if (current is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } binary
                    && SemanticConstants.TryInt64(right, out var added))
                {
                    root = left;
                    total += binary.Operator == "-" ? -added : added;
                    continue;
                }

                break;
            }

            return !ReferenceEquals(root, basis) && Unchanging(root) ? (root, total) : (basis, offset);
        }

        private bool Unchanging(SemanticExpression root) => root switch
        {
            SemanticExpression.Local local => _definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter parameter => !method.Blocks.SelectMany(block => block.Statements).Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter assigned } && assigned.Index == parameter.Index),
            _ => false
        };

        /// <summary>
        /// 写到数组对象上：位移减去数组头就是「下标 × 元素体积 + 格内位移」。每条 lane 都要落在一格里：
        /// 值类型元素按它的布局落到字段（与对象上的写同一套），标量 / 引用元素要恰好是那一整格。任何一路对不上都不拆。
        /// </summary>
        private ImmutableArray<SemanticStatement>? SplitIntoElements(
            SemanticStatement.StoreIntrinsic store,
            ImmutableArray<SemanticExpression> values,
            SemanticExpression array,
            TypeConstraint declared,
            long offset)
        {
            var element = declared is TypeConstraint.ManagedReference { Type: { } key } && catalog.IsValueType(key, _context) == true
                ? new TypeConstraint.ManagedValue(key, declared.Evidence)
                : declared;
            var size = element switch
            {
                TypeConstraint.ManagedValue { Type: var type } => catalog.InstanceSize(type, _context) ?? 0,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                TypeConstraint.Integer { Width: >= 8 } integer => integer.Width / 8,
                TypeConstraint.Float floating => floating.Width / 8,
                TypeConstraint.Enum enumeration => enumeration.Underlying.Width / 8,
                _ => 0
            };
            var laneWidth = store.AccessWidth / values.Length;
            if (size <= 0)
            {
                return null;
            }

            var assigns = ImmutableArray.CreateBuilder<SemanticStatement>();
            for (var lane = 0; lane < values.Length; lane++)
            {
                var position = offset + lane * laneWidth - ArrayHeader;
                if (position < 0 || position % size + laneWidth > size)
                {
                    return null;
                }

                var cell = new SemanticExpression.ArrayElement(
                    array,
                    new SemanticExpression.Constant(position / size, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence),
                    element,
                    store.Evidence);
                var within = position % size;
                var value = LowBytes(values[lane], laneWidth);
                SemanticExpression target;
                if (element is TypeConstraint.ManagedValue { Type: var elementType })
                {
                    if (Path(cell, elementType, within, laneWidth) is not { } path)
                    {
                        if (SemanticConstants.TryInt64(value, out var bits) && bits == 0
                            && ZeroedLeaves(cell, elementType, within, within + laneWidth, 0) is { } leaves)
                        {
                            foreach (var leaf in leaves)
                            {
                                assigns.Add(new SemanticStatement.Assign(leaf, ZeroOf(leaf.Type, store.Evidence), store.Evidence));
                            }

                            continue;
                        }

                        return null;
                    }

                    target = ScalarSlot(path, value, laneWidth);
                }
                else if (within == 0 && laneWidth == size)
                {
                    target = cell;
                }
                else
                {
                    return null;
                }

                if (!Assignable(value, target.Type))
                {
                    return null;
                }

                assigns.Add(new SemanticStatement.Assign(target, value, store.Evidence));
            }

            _folded++;
            if (Trace)
            {
                Console.Error.WriteLine($"[precise] {method.Method.Name} 写数组 {SemanticDump.Statement(store)} → {assigns.Count} 格");
            }

            return assigns.ToImmutable();
        }

        /// <summary>
        /// 一颗由 lane 拼成的向量（<c>insert.compound_part</c> 链，宽度取自它的类型）整颗写到字段 f 的起点上：
        /// 写入的是 [f, f+W) 这 W 个字节。每条 lane（宽 w）按布局恰好落到一个字段时，拆成逐字段赋值；
        /// 链里没插的 lane 来自底：常量 0 就是 0，别的底不拆。
        /// </summary>
        private ImmutableArray<SemanticStatement>? SplitLanes(SemanticExpression.Field target, SemanticExpression packed, EvidenceSet evidence)
        {
            if (packed is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" }
                || target is not { Receiver: { } receiver, IsStatic: false }
                || Container(receiver) is not { } container
                || FieldOffset(container, target.Key) is not { } start
                || ProposalVerifier.WidthOf(packed.Type) is not (> 0 and var total))
            {
                return null;
            }

            // 下标的单位是那次插入自己的 lane 宽（降层记在插入上；见 LaneInserts）：没记的才按插入值的类型量——从别的寄存器取出来的 lane
            // 类型常照抄那颗寄存器整体，按它量会把 4 字节的插入当成 8 字节一格。各次插入单位不一时不拆。
            var lanes = new Dictionary<long, SemanticExpression>();
            var units = new HashSet<int>();
            var current = packed;
            while (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var basis, var index, var inserted] } insert)
            {
                if (!SemanticConstants.TryInt64(index, out var position))
                {
                    return null;
                }

                units.Add(LaneInserts.UnitBytes(insert) is > 0 and var recorded ? recorded : ProposalVerifier.WidthOf(inserted.Type));
                lanes.TryAdd(position, inserted);
                current = basis;
            }

            var zeroBase = current is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0;
            var widths = units.ToArray();
            if (widths is not [> 0 and var width] || total % width != 0 || total / width < 2)
            {
                return null;
            }

            var assigns = ImmutableArray.CreateBuilder<SemanticStatement>();
            for (var position = 0L; position < total / width; position++)
            {
                if (Path(receiver, container, start + position * width, width) is not { } field)
                {
                    return null;
                }

                SemanticExpression value;
                var slot = field;
                if (lanes.TryGetValue(position, out var inserted))
                {
                    slot = ScalarSlot(field, inserted, width);
                    if (!Assignable(inserted, slot.Type))
                    {
                        return null;
                    }

                    value = inserted;
                }
                else if (zeroBase)
                {
                    slot = ScalarSlot(field, null, width);
                    value = new SemanticExpression.Constant(
                        slot.Type is TypeConstraint.Float ? 0f : 0L,
                        slot.Type,
                        evidence);
                }
                else
                {
                    return null;
                }

                assigns.Add(new SemanticStatement.Assign(slot, value, evidence));
            }

            _folded++;
            if (Trace)
            {
                Console.Error.WriteLine($"[precise] {method.Method.Name} lane 写 {SemanticDump.Expression(target)} = {SemanticDump.Expression(packed)} → {assigns.Count} 个字段");
            }

            return assigns.ToImmutable();
        }

        /// <summary>
        /// 标量写到结构体字段上：那其实是写结构体里偏移 0、同宽的那个字段（单字段结构体 / 首字段），逐层往下钻。
        /// 值本身就是那个结构体类型时不钻。
        /// </summary>
        private SemanticExpression.Field ScalarSlot(SemanticExpression.Field field, SemanticExpression? value, int width)
        {
            var current = field;
            for (var depth = 0; depth < 6; depth++)
            {
                // 枚举的 value__ 不是源码里的字段：常量写到枚举上就是那个枚举值。
                if (current.Type is not TypeConstraint.ManagedValue { Type: var nested }
                    || value?.Type is TypeConstraint.ManagedValue { Type: var own } && TypeKey.SameDefinition(own, nested)
                    || catalog.InstanceFields(nested, _context).FirstOrDefault(item => item.Offset == 0 && item.Width == width) is not { } first
                    || first.Key.Name == "value__")
                {
                    return current;
                }

                current = new SemanticExpression.Field(first.Key, current, false, first.Type, current.Evidence);
            }

            return current;
        }

        /// <summary>
        /// 写进一条 w 字节 lane 的是一颗更宽的结构体值（整颗向量寄存器的值，只写它的低 lane）：
        /// 写下去的是它最低的 w 个字节，即偏移 0、宽 w 的那个字段。
        /// </summary>
        private SemanticExpression LowBytes(SemanticExpression value, int width)
        {
            if (value.Type is not TypeConstraint.ManagedValue { Type: var structure }
                || catalog.InstanceSize(structure, _context) is not { } size
                || size <= width
                || catalog.InstanceFields(structure, _context).FirstOrDefault(item => item.Offset == 0 && item.Width == width) is not { } first
                || first.Key.Name == "value__")
            {
                return value;
            }

            return new SemanticExpression.Field(first.Key, value, false, first.Type, value.Evidence);
        }

        /// <summary>
        /// 一次宽写的各条 lane 依次正是同一颗结构体值 S 的全部字段（位移、宽度都对得上），写到
        /// <c>数组 + (下标 &lt;&lt; k) + 32</c>，且 2^k 等于 S 的体积：就是 <c>数组[下标] = S</c>。
        /// S 必须是只赋值一次、也没有被部分改写的局部，读到的才是写的那一刻的值。
        /// </summary>
        private SemanticStatement? WholeStructElement(SemanticStatement.StoreIntrinsic store)
        {
            if (store.Arguments.Length < 3
                || !SemanticConstants.TryInt64(store.Arguments[^1], out var displacement)
                || displacement != ArrayHeader)
            {
                return null;
            }

            var values = store.Arguments[..^2];
            if (ElementAddress(store.Arguments[^2]) is not var (array, index, size))
            {
                return null;
            }

            // lane 宽度取自指令；降层之后的趟重建写时可能没带上，这时由 lane 自己推：各条依次是 S 的等宽连续字段。
            var laneWidth = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 0;
            SemanticExpression.Local? structure = null;
            for (var lane = 0; lane < values.Length; lane++)
            {
                if (Resolve(values[lane]) is not SemanticExpression.Field { Receiver: SemanticExpression.Local owner, IsStatic: false } field
                    || owner.Type is not TypeConstraint.ManagedValue { Type: var ownerType }
                    || structure is not null && structure.Id != owner.Id
                    || catalog.InstanceFields(ownerType, _context).FirstOrDefault(item => item.Key.Name == field.Key.Name) is not { Width: > 0 and var width, Offset: var fieldOffset })
                {
                    return null;
                }

                if (laneWidth == 0)
                {
                    laneWidth = width;
                }

                if (width != laneWidth || fieldOffset != lane * laneWidth)
                {
                    return null;
                }

                structure = owner;
            }

            var total = laneWidth * values.Length;
            if (structure is not { Type: TypeConstraint.ManagedValue { Type: var structureType } }
                || catalog.InstanceSize(structureType, _context) is not { } structureSize
                || structureSize != total
                || store.AccessWidth > 0 && store.AccessWidth != total
                || size != structureSize
                || !AssignedOnceWhole(structure.Id))
            {
                return null;
            }

            _folded++;
            if (Trace)
            {
                Console.Error.WriteLine($"[precise] {method.Method.Name} 整颗元素 {SemanticDump.Statement(store)} → {SemanticDump.Expression(array)}[{SemanticDump.Expression(index)}] = {SemanticDump.Expression(structure)}");
            }

            return new SemanticStatement.Assign(
                new SemanticExpression.ArrayElement(array, index, structure.Type, store.Evidence),
                structure,
                store.Evidence);
        }

        /// <summary><c>ptr.add(数组, 下标 &lt;&lt; k)</c> / <c>数组 + 下标 × c</c>：数组、下标、元素体积。</summary>
        private (SemanticExpression Array, SemanticExpression Index, long Size)? ElementAddress(SemanticExpression address)
        {
            var current = Resolve(address);
            var (array, offset) = current switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] } => (left, right),
                SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } => (left, right),
                _ => (null, null)
            };
            if (array is null || offset is null || !ManagedArrayType.IsArray(array.Type))
            {
                return null;
            }

            return Resolve(offset) switch
            {
                SemanticExpression.Binary { Operator: "<<", Left: var index, Right: var shift } when SemanticConstants.TryInt64(shift, out var bits) && bits is >= 0 and < 16
                    => (array, index, 1L << (int)bits),
                SemanticExpression.Binary { Operator: "*", Left: var index, Right: var scale } when SemanticConstants.TryInt64(scale, out var size) && size > 0
                    => (array, index, size),
                _ => null
            };
        }

        private SemanticExpression Resolve(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 4 && current is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var definition); depth++)
            {
                current = definition;
            }

            return current;
        }

        /// <summary>局部只有一次整体赋值，且没有任何对它字段的写（值类型局部的字段写会改它）。</summary>
        private bool AssignedOnceWhole(int id) =>
            _definitions.ContainsKey(id)
            && !method.Blocks.SelectMany(block => block.Statements).Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Field target } && RootedAt(target, id));

        private static bool RootedAt(SemanticExpression target, int id) => target switch
        {
            SemanticExpression.Local local => local.Id == id,
            SemanticExpression.Field { Receiver: { } receiver } => RootedAt(receiver, id),
            _ => false
        };

        /// <summary>接收者的容器类型：值类型的结构体值、对象引用（含 this）。</summary>
        private TypeKey? Container(SemanticExpression receiver) => receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } when !ManagedArrayType.IsArray(receiver.Type) => reference,
            _ => null
        };

        private long? FieldOffset(TypeKey container, FieldKey field) =>
            catalog.InstanceFields(container, _context)
                .FirstOrDefault(item => item.Key.Name == field.Name
                                        && TypeKey.SameDefinition(item.Key.DeclaringType, field.DeclaringType))
                ?.Offset;

        /// <summary>
        /// [start, end) 里的叶子字段：与范围相交的字段要么整个在里面（结构体就取它全部的叶子），要么是只被盖住一部分的结构体
        /// （往里钻）；只被盖住一部分的标量、宽度不明的字段让整段说不清，返回 null。不与任何字段相交的字节是填充。
        /// </summary>
        private List<SemanticExpression.Field>? ZeroedLeaves(SemanticExpression receiver, TypeKey container, long start, long end, int depth)
        {
            if (depth > 6)
            {
                return null;
            }

            // 布局量不到（没有字段表）时说不出哪些字节是填充。
            var fields = catalog.InstanceFields(container, _context);
            if (fields.Count == 0)
            {
                return null;
            }

            var leaves = new List<SemanticExpression.Field>();
            foreach (var field in fields)
            {
                var fieldEnd = field.Offset + field.Width;
                if (field.Width > 0 && (fieldEnd <= start || field.Offset >= end))
                {
                    continue;
                }

                if (field.Width <= 0)
                {
                    return null;
                }

                var access = new SemanticExpression.Field(field.Key, receiver, false, field.Type, receiver.Evidence);
                var inside = field.Offset >= start && fieldEnd <= end;
                if (field.Type is TypeConstraint.ManagedValue { Type: var nested })
                {
                    if (ZeroedLeaves(
                            access,
                            nested,
                            Math.Max(start, field.Offset) - field.Offset,
                            Math.Min(end, fieldEnd) - field.Offset,
                            depth + 1) is not { } inner)
                    {
                        return null;
                    }

                    leaves.AddRange(inner);
                    continue;
                }

                if (!inside)
                {
                    return null;
                }

                leaves.Add(access);
            }

            return leaves;
        }

        private static SemanticExpression ZeroOf(TypeConstraint type, EvidenceSet evidence) => type switch
        {
            TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0.0, type, evidence),
            TypeConstraint.Float => new SemanticExpression.Constant(0f, type, evidence),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef =>
                new SemanticExpression.Constant(null, type, evidence),
            _ => new SemanticExpression.Constant(0L, type, evidence)
        };

        /// <summary>
        /// 宽读 lane 专用路径查询：优先精确命中 <see cref="Path"/>；若不命中，但在小端 ARM64 下 <c>[offset, offset + width)</c>
        /// 以单个对齐字段开头且其后到 <c>offset + width</c> 全是结构体填充字节（无其他字段重叠，如 <c>ReadOnlySpan&lt;T&gt;</c>
        /// 在偏移 8 的 4 字节 <c>_length</c> 后接 4 字节尾部填充，被 8 字节 lane 整字读出），则该 lane 的有效载荷正是那个字段。
        /// </summary>
        private SemanticExpression.Field? LanePath(SemanticExpression receiver, TypeKey container, long offset, int width)
        {
            if (Path(receiver, container, offset, width) is { } exact)
            {
                return exact;
            }

            var fields = catalog.InstanceFields(container, _context);
            if (fields.Count == 0
                || catalog.InstanceSize(container, _context) is not { } containerSize
                || offset < 0
                || offset >= containerSize
                // AAPCS64 双通用寄存器值（9–16 字节结构体如 ReadOnlySpan<T>：8B _pointer + 4B _length，未对齐总长 12B）
                // 按 8 字节寄存器字对齐载入，[containerSize, paddedSize) 是 ABI 寄存器尾部填充。
                || offset + width > ((containerSize + 7) & ~7))
            {
                return null;
            }

            var covering = fields.FirstOrDefault(field => field.Width > 0 && field.Offset <= offset && offset < field.Offset + field.Width);
            if (covering is null || covering.Offset != offset || covering.Width >= width)
            {
                return null;
            }

            // [offset + covering.Width, offset + width) 必须是纯填充：不能与容器里任何其他字段相交。
            var tailStart = covering.Offset + covering.Width;
            var tailEnd = offset + width;
            foreach (var other in fields)
            {
                if (ReferenceEquals(other, covering))
                {
                    continue;
                }

                var otherEnd = other.Width > 0 ? other.Offset + other.Width : long.MaxValue;
                if (other.Offset < tailEnd && tailStart < otherEnd)
                {
                    return null;
                }
            }

            var access = new SemanticExpression.Field(covering.Key, receiver, false, covering.Type, receiver.Evidence);
            return covering.Type is TypeConstraint.ManagedValue { Type: var nested }
                ? LanePath(access, nested, 0, covering.Width) ?? access
                : access;
        }

        /// <summary>容器在 [offset, offset+width) 上的字段路径：恰好一个字段；落在结构体字段里就往里钻。</summary>
        private SemanticExpression.Field? Path(SemanticExpression receiver, TypeKey container, long offset, int width)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                var fields = catalog.InstanceFields(container, _context);
                var covering = fields.FirstOrDefault(field => field.Width > 0 && field.Offset <= offset && offset < field.Offset + field.Width);
                if (covering is null || offset + width > covering.Offset + covering.Width)
                {
                    return null;
                }

                var access = new SemanticExpression.Field(covering.Key, receiver, false, covering.Type, receiver.Evidence);
                if (covering.Offset == offset && covering.Width == width)
                {
                    return access;
                }

                if (covering.Type is not TypeConstraint.ManagedValue { Type: var nested })
                {
                    return null;
                }

                receiver = access;
                container = nested;
                offset -= covering.Offset;
            }

            return null;
        }

        /// <summary>
        /// 两臂是同一个值的选择就是那个值（条件只是比较，没有副作用）。完全共享泛型按「T 是值类型就传地址」挑实参，
        /// 两臂在栈槽命名之后都是同一个形参。
        /// </summary>
        private SemanticExpression? SameArms(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var first, var second] }
                || !SameValue(first, second)
                || SemanticExpressionWalk.All(condition).Any(item => item is SemanticExpression.Call or SemanticExpression.NewObject
                    || item is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal)))
            {
                return null;
            }

            _folded++;
            Report("同臂", expression, first);
            return first;
        }

        private bool IsHighRegisterWordOf(SemanticExpression high, SemanticExpression whole, TypeKey wholeType)
        {
            if (IsDirectHighWord(high, whole, wholeType))
            {
                return true;
            }

            if (high is SemanticExpression.Local highLocal)
            {
                var found = false;
                foreach (var block in method.Blocks)
                {
                    foreach (var stmt in block.Statements)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                            && target.Id == highLocal.Id)
                        {
                            found = true;
                            if (!IsDirectHighWord(rhs, whole, wholeType))
                            {
                                return false;
                            }
                        }
                    }
                }

                return found;
            }

            return false;
        }

        private bool IsDirectHighWord(SemanticExpression expr, SemanticExpression whole, TypeKey wholeType)
        {
            var current = expr;
            while (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var inner })
            {
                current = inner;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or RegisterLanes.Load,
                    Arguments: [var source, var lane]
                }
                && SameValue(source, whole)
                && SemanticConstants.TryInt64(lane, out var laneIndex)
                && laneIndex == 1)
            {
                return true;
            }

            if (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }
                && SameValue(receiver, whole)
                && FieldOffset(wholeType, key) is >= 8)
            {
                return true;
            }

            return false;
        }

        private static bool SameValue(SemanticExpression left, SemanticExpression right) => (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) => Equals(a.Value, b.Value) && TypeConstraintShape.Same(a.Type, b.Type),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key && a.IsStatic == b.IsStatic
                && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && SameValue(a.Receiver, b.Receiver)),
            _ => false
        };

        private static bool Compatible(TypeConstraint field, TypeConstraint lane) =>
            lane is TypeConstraint.Unknown
            || (field is TypeConstraint.Float) == (lane is TypeConstraint.Float);

        private static bool Assignable(SemanticExpression value, TypeConstraint field) =>
            value is SemanticExpression.Constant
            || value.Type is TypeConstraint.Unknown
            || (field is TypeConstraint.Float) == (value.Type is TypeConstraint.Float);

        private void Report(string action, SemanticExpression from, SemanticExpression to)
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[precise] {method.Method.Name} {action} {SemanticDump.Expression(from)} → {SemanticDump.Expression(to)}");
            }
        }
    }
}
