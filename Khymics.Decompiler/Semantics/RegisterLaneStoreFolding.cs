using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterLaneStoreFoldingResult(SemanticMethod Method, int Folded);

public sealed record RegisterLaneArgumentFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 两寄存器值类型实参：<c>ldp x0, x1, [elem]</c> 把 9–16 字节的结构体搬进 x0/x1 再调用，
/// lifting 只把 x0 记成实参，lowering 看到的是 <c>load.compound_part(v, 0)</c>——那是
/// 整颗 v 的低字，实参就是 v 本身。按被调方形参类型认，不看寄存器长什么样。
/// 不改成实参的话，随后的字段折叠会把 lane 0 当成偏移 0 的 4 字节字段。
/// </summary>
public static class RegisterLaneArgumentFolding
{
    public static RegisterLaneArgumentFoldingResult Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null)
        {
            return new RegisterLaneArgumentFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = RewriteStatement(statement, abi, definitions, ref folded);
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

        return rewritten.Count == 0
            ? new RegisterLaneArgumentFoldingResult(method, 0)
            : new RegisterLaneArgumentFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IAbiLayoutClassifier abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var value = statement switch
        {
            SemanticStatement.Assign assign => assign.Value,
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Return { Value: { } returned } => returned,
            _ => null
        };
        if (value is null)
        {
            return statement;
        }

        var next = RewriteExpression(value, abi, definitions, ref folded);
        if (ReferenceEquals(next, value))
        {
            return statement;
        }

        return statement switch
        {
            SemanticStatement.Assign assign => assign with { Value = next },
            SemanticStatement.Expression expression => expression with { Value = next },
            SemanticStatement.Return returned => returned with { Value = next },
            _ => statement
        };
    }

    private static SemanticExpression RewriteExpression(
        SemanticExpression expression,
        IAbiLayoutClassifier abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call call || call.ParameterTypes.IsDefaultOrEmpty)
        {
            return expression;
        }

        var arguments = call.Arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < arguments.Count && index < call.ParameterTypes.Length; index++)
        {
            var declared = call.ParameterTypes[index];

            // 一枚寄存器装得下的值类型（≤8 字节、非 HFA，按体积分类成 Int32 / Int64）按值传：`mov w1, w0` 把 4 字节的 Color32 零扩展进 x1，
            // 降层写成 `v & 0xFFFFFFFF`。掩码盖住整颗值的全部字节时什么也没改，实参就是 v
            // （原来写成 `(Color32)(long)((long)((Color32)effectColor) & 4294967295L)`）。
            if (ValueKey(declared) is { } single
                && abi.TryClassifyValueTypeReturn(declared) is { Kind: Aapcs64TypeKind.Integer or Aapcs64TypeKind.Aggregate, Size: > 0 and <= 8 } layout
                && !ValueTypeAbiLayout.IsTwoRegisterAggregate(layout)
                && UnmaskedWholeValue(arguments[index], single, layout.Size, definitions) is { } unmasked)
            {
                arguments[index] = unmasked;
                changed = true;
                folded++;
                continue;
            }

            if (declared is not TypeConstraint.ManagedValue managed
                || !ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(managed))
                || TryWholeValue(arguments[index], managed, definitions) is not { } whole)
            {
                continue;
            }

            arguments[index] = whole;
            changed = true;
            folded++;
        }

        return changed ? call with { Arguments = arguments.ToImmutable() } : call;
    }

    /// <summary>
    /// <c>v &amp; M</c>（任一侧）：v 就是形参类型的值、M 的低 <paramref name="size"/> 字节全是 1——零扩展 / 截位没碰到 v 的任何一位，回 v。
    /// </summary>
    private static SemanticExpression? UnmaskedWholeValue(
        SemanticExpression argument,
        TypeKey declared,
        int size,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SemanticDefinitions.Deref(argument, definitions) is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return null;
        }

        var (value, bits) = mask.Right is SemanticExpression.Constant ? (mask.Left, mask.Right) : (mask.Right, mask.Left);
        var covered = size >= 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
        return SemanticConstants.TryInt64(bits, out var raw)
            && (unchecked((ulong)raw) & covered) == covered
            && ValueKey(value.Type) is { } key
            && TypeKey.SameDefinition(key, declared)
                ? value
                : null;
    }

    /// <summary>
    /// 值类型的键：<c>ManagedValue</c>，或 il2cpp 签名把 ≤8 字节结构体写成 int32_t / int64_t 时收成的 <c>Enum</c>（同一颗值类型，
    /// 见 <c>TryClassifyValueTypeReturn</c>）。
    /// </summary>
    private static TypeKey? ValueKey(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.Enum { Type: var key } => key,
            _ => null
        };

    /// <summary>lane 0 的来源整颗值就是形参类型时，实参就是它。</summary>
    private static SemanticExpression? TryWholeValue(
        SemanticExpression argument,
        TypeConstraint.ManagedValue declared,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(argument, definitions);
        SemanticExpression? source = null;
        if (RegisterLanes.TryLoadLane(current, out var lane, out var laneIndex) && laneIndex == 0)
        {
            source = lane;
        }
        else if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var index]
            }
            && SemanticConstants.TryInt64(index, out var part)
            && part == 0)
        {
            source = aggregate;
        }

        if (source is null)
        {
            return null;
        }

        var typed = source.Type is TypeConstraint.ManagedValue
            ? source
            : SemanticDefinitions.Deref(source, definitions);
        return typed.Type is TypeConstraint.ManagedValue { Type: { } key }
            && TypeKey.SameDefinition(key, declared.Type)
                ? source
                : null;
    }
}

/// <summary>
/// 把两寄存器值类型的两次 lane 存储合成一次整颗写。
///
/// 9–16 字节的值类型经 <c>x0</c>/<c>x1</c> 回来之后，clang 把它写进内存是两条指令：
/// <c>stur x0, [p, #-8]</c> 与 <c>str w1, [p]</c>。lowering 出来就是
/// <c>store.unknown(V, base, off)</c> 加 <c>store.unknown(load.register_lane(V, 1), base, off + 8)</c>。
/// 第一条的值已经是整颗 V（类型就是那个值类型），第二条只是同一颗值的高字；
/// 两条合起来才是源码里的一次 <c>arr[i] = v</c> / <c>field = v</c>。
/// 只在同一块内、两个地址相差正好 8 字节、中间没有改写 V 或基址时删掉高字那条。
/// 与 Unity / metadata 版本无关：这是 AAPCS64 加 ARM64 后端的常规降低。
/// V 也可以是按值传进来的形参（x6:x7，或整颗在入口栈上），高字也可能写成按 8 字节步长记的 <c>load.compound_part(V, 1)</c>；
/// 整颗那条在降层时可能已按地址解成了字段赋值（<c>this.Min = min</c>），这时按字段布局核对它的地址。
/// </summary>
public static class RegisterLaneStoreFolding
{
    public static RegisterLaneStoreFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        SemanticValueStability? stability = null;
        Dictionary<int, List<int>>? predecessors = null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var drop = new HashSet<int>();
            var widened = new Dictionary<int, int>();
            var whole64 = new Dictionary<int, SemanticExpression>();
            for (var index = 0; index < statements.Length; index++)
            {
                if ((WholePairStore(statements[index], assigned, method)
                        ?? PairOfOneValueStore(statements[index], (stability ??= new SemanticValueStability(method)).DefinitionsAt(definitions, block.Id, index), lookup, context))
                    is { } wholePair)
                {
                    statements = statements.SetItem(index, wholePair);
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 高字局部可能在别的块里另有赋值（两条臂各写一次 x1），不在全方法的单定义表里：按本块里到达这一句的那次赋值认
                // （g3 TournamentManager.NewWeekEvent：`data.weeks_synced = currentWeek` 之后那条 `str x1, [x22, #88]`，x1 刚由 `load.register_lane(currentWeek, 1)` 写下）。
                if (TryHighLaneStore(statements[index], WithBlockReaching(definitions, statements, index), out var aggregate, out var highBase, out var highOffset)
                    && FindWholeStore(statements, index, aggregate, highBase, highOffset, lookup, context, definitions, assigned) is null
                    && WholeFieldAssignBefore(method, block, statements, index, aggregate, highBase, highOffset, lookup, context, ref predecessors))
                {
                    // 整颗那句字段赋值在唯一前驱里（直线代码被切成了两块）：那一句已经写满 16 字节，这条高字写多余。
                    drop.Add(index);
                    continue;
                }

                if (TryHighLaneStore(statements[index], WithBlockReaching(definitions, statements, index), out aggregate, out highBase, out highOffset)
                    && FindWholeStore(statements, index, aggregate, highBase, highOffset, lookup, context, definitions, assigned) is { } whole)
                {
                    drop.Add(index);
                    // 低字那条写的还是 `x = compound_part(V, 0)`（`ldp x27, x8, [V]; stp x27, x8, [D]` 抄一颗栈上传进来的 16 字节值）：写的是整颗 V。
                    if (statements[whole] is SemanticStatement.StoreIntrinsic { Arguments: { Length: 2 or 3 } low }
                        && !SameAggregate(low[0], aggregate))
                    {
                        whole64[whole] = aggregate;
                    }

                    // 留下的那条写的是整颗值：宽度连高字一起算（x0 的 8 字节加 w1 / x1 的那几个），
                    // 按宽度认格子、算哪几个字节被盖掉的下游（数组元素、帧上到达定义）才对得上这颗值。
                    if (statements[index] is SemanticStatement.StoreIntrinsic { AccessWidth: > 0 and var high })
                    {
                        widened[whole] = RegisterLanes.LaneBytes + high;
                    }
                }
            }

            if (drop.Count == 0)
            {
                continue;
            }

            folded += drop.Count;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements
                    .Select((statement, index) => whole64.TryGetValue(index, out var value) && statement is SemanticStatement.StoreIntrinsic low
                        ? low with { Arguments = low.Arguments.SetItem(0, value) }
                        : statement)
                    .Select((statement, index) => widened.TryGetValue(index, out var width) && statement is SemanticStatement.StoreIntrinsic store
                        ? store with { AccessWidth = width }
                        : statement)
                    .Where((_, index) => !drop.Contains(index))
                    .ToImmutableArray(),
                block.ExceptionSuccessors);
        }

        return folded == 0
            ? new RegisterLaneStoreFoldingResult(method, 0)
            : new RegisterLaneStoreFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// <c>stp x0, x1, [d]</c>，x0、x1 是汇合出来的两个局部，每条路上都是同一颗值的低字和高字（<c>ldp x0, x1, [elem]</c> 这一路，<c>x0 = v; x1 = lane(v, 1)</c> 那一路）：
    /// 写的就是 x0 定型的那颗值。按来源集合对不上时再按块配对（<see cref="PairedInEveryBlock"/>）。
    /// </summary>
    private static SemanticStatement.StoreIntrinsic? WholePairStore(SemanticStatement statement, ILookup<int, SemanticExpression> assigned, SemanticMethod method)
    {
        if (PairStore(statement) is not var (store, low, wordHigh, place)
            || wordHigh is not SemanticExpression.Local high
            || !assigned[low.Id].Any()
            || !assigned[high.Id].Any())
        {
            return null;
        }

        var lows = assigned[low.Id].Select(value => WordSource(value, 0, assigned)).ToList();
        var highs = assigned[high.Id].Select(value => WordSource(value, 1, assigned)).ToList();
        return lows.All(source => source is not null)
            && highs.All(source => source is not null)
            && lows.ToHashSet().SetEquals(highs)
            || PairedInEveryBlock(method, low, high)
                ? store with { Name = "store.unknown", Arguments = [low, .. place], AccessWidth = 2 * RegisterLanes.LaneBytes }
                : null;
    }

    /// <summary>
    /// x0（整值局部）、x1 在同样的几块里各赋值一次，每块里 x1 在 x0 之后、是那颗值的第 1 个寄存器字：<c>x1 = load.register_lane(S, 1)</c>，S 就是 x0、
    /// 或同一块里 <c>x0 = S</c> 的那颗（g3 TimeManager.NewDay：`days_ret` 一臂 `x0 = op_Increment(…); x1 = lane(x0, 1)`，一臂 `x0 = t; x1 = lane(t, 1)`，
    /// t 是 `(ObscuredInt)0`；汇合后 `stp x0, x1, [x20, #72]`）。按来源集合比时 x0 那一路解不开汇合，对不上。
    /// </summary>
    private static bool PairedInEveryBlock(SemanticMethod method, SemanticExpression.Local low, SemanticExpression.Local high)
    {
        var lows = new Dictionary<int, (int Index, SemanticExpression Value)>();
        var highs = new Dictionary<int, (int Index, SemanticExpression Value)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value })
                {
                    continue;
                }

                var sites = id == low.Id ? lows : id == high.Id ? highs : null;
                if (sites is null)
                {
                    continue;
                }

                if (!sites.TryAdd(block.Id, (index, value)))
                {
                    return false;
                }
            }
        }

        if (highs.Count < 2 || lows.Count != highs.Count)
        {
            return false;
        }

        // 低字那句所在块起的直线链（唯一后继、且它只有这一个前驱）：调用把一段直线代码切成了相邻两块，`x0 = op_Increment(…)` 与随后的
        // `x1 = lane(x0, 1)` 落在两块里，和在同一块里是一回事。
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessorCounts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                predecessorCounts[successor] = predecessorCounts.GetValueOrDefault(successor) + 1;
            }
        }

        List<int> Chain(int start)
        {
            var chain = new List<int> { start };
            var current = start;
            for (var hops = 0; hops < 4; hops++)
            {
                if (SemanticReachability.Successors(blocks[current]).Distinct().ToList() is not [var next]
                    || predecessorCounts.GetValueOrDefault(next) != 1
                    || chain.Contains(next))
                {
                    break;
                }

                chain.Add(next);
                current = next;
            }

            return chain;
        }

        var matched = new HashSet<int>();
        foreach (var (lowBlock, (lowIndex, lowValue)) in lows)
        {
            var chain = Chain(lowBlock);
            var pair = highs.Where(entry => chain.Contains(entry.Key) && (entry.Key != lowBlock || lowIndex < entry.Value.Index) && !matched.Contains(entry.Key)).ToList();
            if (pair is not [var (highBlock, (_, highValue))]
                || highValue is not SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load, Arguments: [var source, var lane] }
                || !SemanticConstants.TryInt64(lane, out var word)
                || word != 1
                || !(source is SemanticExpression.Local { Id: var sourceId } && sourceId == low.Id
                    || SemanticDefinitions.StructurallyEqual(source, lowValue)))
            {
                return false;
            }

            matched.Add(highBlock);
        }

        return matched.Count == highs.Count;
    }

    /// <summary>
    /// <c>stp x0, x1, [d]</c>，x0 是一颗值类型的值（寄存器里是它的前 8 个字节）、x1 是同一颗值的第 1 个寄存器字：写的就是那颗值。
    /// 两寄存器的调用结果在几条路上各算一次再汇到一处写出去时，x0、x1 都不止一处赋值，但每一处的 x1 都是「x0 的第 1 格」
    /// （<c>x1 = load.register_lane(x0, 1)</c>，或已经认成偏移 8 上那个字段的读）——在这条写的位置上 x1 的定义还成立（x0 之后没再变）就是。
    /// Newtonsoft ConvertUtils.DecimalTryParse 的 <c>value = d</c>（d 是两条路上各一次 decimal 运算的结果）以前留成
    /// <c>store.compound(d, d.Low64, value)</c>。
    /// </summary>
    private static SemanticStatement.StoreIntrinsic? PairOfOneValueStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (lookup is null)
        {
            return null;
        }

        if (PairStore(statement) is var (store, low, high, place)
            && low.Type is TypeConstraint.ManagedValue { Type: var type })
        {
            var word = high is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined) ? defined : high;
            if (RegisterValueConstructionFolding.WholeOfLanePair(low, word, type, lookup, context) is not null)
            {
                return store with { Name = "store.unknown", Arguments = [low, .. place], AccessWidth = 2 * RegisterLanes.LaneBytes };
            }
        }

        // 两格是在两颗值之间选出来的（`if (!got) v = w;` 逐寄存器编成两条 csel，条件相同）：每一臂的两格是同一颗值的第 0、1 格，
        // 写的就是选出来的那一颗。两格都按这条写处仍成立的定义看。
        return SelectedPairStore(statement) is var (chosenStore, chosenLow, chosenHigh, chosenPlace)
            && SelectedType(chosenLow, definitions, 0) is { } chosenType
            && RegisterValueConstructionFolding.WholeOfLanePair(chosenLow, chosenHigh, chosenType, lookup, context, definitions) is { } chosen
                ? chosenStore with { Name = "store.unknown", Arguments = [chosen, .. chosenPlace], AccessWidth = 2 * RegisterLanes.LaneBytes }
                : null;
    }

    /// <summary>一次两格各 8 字节的成对写 <c>store.compound(低字, 高字, 地址[, 位移])</c>，低字是一次选择（或装着选择的局部）。</summary>
    private static (SemanticStatement.StoreIntrinsic Store, SemanticExpression Low, SemanticExpression High, ImmutableArray<SemanticExpression> Place)? SelectedPairStore(
        SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.compound",
            AccessWidth: 0 or 2 * RegisterLanes.LaneBytes,
            Arguments: [var low, var high, var address, .. var rest]
        } store
        && (rest.Length == 1 || rest.Length == 0 && address is not SemanticExpression.Constant)
            ? (store, low, high, [address, .. rest])
            : null;

    /// <summary>选择的各臂里说得出的那颗值类型（臂是值类型的值，或装着这样一次选择的局部）；每一臂都说不出时为 null。</summary>
    private static TypeKey? SelectedType(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth)
    {
        if (depth > 4)
        {
            return null;
        }

        var defined = value is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var found) ? found : value;
        return defined is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var taken, var other] }
            ? ArmType(taken) ?? ArmType(other)
            : null;

        TypeKey? ArmType(SemanticExpression arm) =>
            arm.Type is TypeConstraint.ManagedValue { Type: var armType }
                ? armType
                : (arm is SemanticExpression.Local held && definitions.TryGetValue(held.Id, out var source) ? source : arm) switch
                {
                    { Type: TypeConstraint.ManagedValue { Type: var sourceType } } => sourceType,
                    var nested => SelectedType(nested, definitions, depth + 1)
                };
    }

    /// <summary>
    /// 一次成对写 <c>store.compound(低字, 高字, 地址[, 位移])</c>，低字是值类型的局部：给出两个字和落点（地址，带上位移）。
    /// 位移是 0 时不写出来，只有三个实参——第三个是地址，不是常量位移（那是「值, 地址, 位移」的单值写）。
    /// </summary>
    private static (SemanticStatement.StoreIntrinsic Store, SemanticExpression.Local Low, SemanticExpression High, ImmutableArray<SemanticExpression> Place)? PairStore(
        SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.compound",
            // 仅限两格各 8 字节的 16 字节成对写（`stp x0, x1` / `stp d0, d1`，AccessWidth 为 0 或 16）。
            // 32 字节的 `stp q0, q2, [sp, #16]`（AccessWidth = 32）把低操作数写进 sp+16、高操作数写进 sp+32，
            // 绝不是同一 16 字节结构体的高低两半，否则收缩成 store.unknown(..., 16) 会直接丢弃 sp+32 的写入！
            AccessWidth: 0 or 2 * RegisterLanes.LaneBytes,
            Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue } low, var high, var address, .. var rest]
        } store
        && (rest.Length == 1 || rest.Length == 0 && address is not SemanticExpression.Constant)
            ? (store, low, high, [address, .. rest])
            : null;

    /// <summary>值是某颗值（按局部算）的第 <paramref name="word"/> 个寄存器字时给出那颗值。</summary>
    private static int? WordSource(SemanticExpression value, int word, ILookup<int, SemanticExpression> assigned, int depth = 0) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load, Arguments: [SemanticExpression.Local { Id: var source }, var lane] }
                when SemanticConstants.TryInt64(lane, out var index) && index == word => source,
            SemanticExpression.Local { Id: var id, Type: TypeConstraint.ManagedValue } when word == 0 => id,
            SemanticExpression.Local { Id: var id } when depth < 4 && assigned[id].Count() == 1 => WordSource(assigned[id].Single(), word, assigned, depth + 1),
            _ => null
        };

    /// <summary>
    /// 高字写之前（本块里它前面的语句、再顺着唯一前驱往上——前驱只通向这一块，是同一段直线代码）有一句整颗的字段赋值 <c>base.f = V</c>，
    /// f 起于高字位移前 8 字节、与 V 同形，中间没有改写 V / 基址、也没有调用。
    /// </summary>
    private static bool WholeFieldAssignBefore(
        SemanticMethod method,
        SemanticBlock block,
        ImmutableArray<SemanticStatement> statements,
        int highIndex,
        SemanticExpression aggregate,
        SemanticExpression highBase,
        long highOffset,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        ref Dictionary<int, List<int>>? predecessors)
    {
        if (lookup is null)
        {
            return false;
        }

        predecessors ??= Predecessors(method);
        var current = block;
        var end = highIndex;
        for (var hops = 0; hops < 4; hops++)
        {
            for (var index = end - 1; index >= 0; index--)
            {
                if (IsWholeFieldAssign(current.Statements[index], aggregate, highBase, highOffset, lookup, context))
                {
                    return hops > 0;
                }

                if (Interferes(current.Statements[index], aggregate, highBase))
                {
                    return false;
                }
            }

            if (predecessors.GetValueOrDefault(current.Id) is not [var single]
                || method.Blocks.FirstOrDefault(candidate => candidate.Id == single) is not { } previous
                || SemanticReachability.Successors(previous).Distinct().Count() != 1)
            {
                return false;
            }

            current = previous;
            end = previous.Statements.Length;
        }

        return false;
    }

    private static Dictionary<int, List<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors;
    }

    /// <summary>
    /// 在 <paramref name="definitions"/> 之上补本块里到达第 <paramref name="index"/> 句的赋值：这一句读的局部若不在表里（多处赋值），取本块里它之前最近的一次
    /// <c>L = load.register_lane(S, k)</c>，S 是局部 / 形参且从那次赋值到这一句之间没被改写。
    /// </summary>
    private static IReadOnlyDictionary<int, SemanticExpression> WithBlockReaching(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ImmutableArray<SemanticStatement> statements,
        int index)
    {
        if (statements[index] is not SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Local { Id: var id }, ..] }
            || definitions.ContainsKey(id))
        {
            return definitions;
        }

        for (var at = index - 1; at >= 0; at--)
        {
            if (statements[at] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value })
            {
                continue;
            }

            if (assigned != id)
            {
                continue;
            }

            if (value is not SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load, Arguments: [var source and (SemanticExpression.Local or SemanticExpression.Parameter), _] }
                || source is SemanticExpression.Local { Id: var sourceId }
                    && statements.Skip(at + 1).Take(index - at - 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == sourceId))
            {
                return definitions;
            }

            var extended = new Dictionary<int, SemanticExpression>(definitions.Count + 1);
            foreach (var (key, defined) in definitions)
            {
                extended[key] = defined;
            }

            extended[id] = value;
            return extended;
        }

        return definitions;
    }

    private static bool TryHighLaneStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression aggregate,
        out SemanticExpression @base,
        out long offset)
    {
        aggregate = null!;
        @base = null!;
        offset = 0;
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: 2 or 3 } arguments
            }
            || HighWordSource(SemanticDefinitions.Deref(arguments[0], definitions)) is not { } source
            || source is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || source.Type is not TypeConstraint.ManagedValue)
        {
            return false;
        }

        if (!TryAddress(arguments, out @base, out offset))
        {
            return false;
        }

        aggregate = source;
        return true;
    }

    /// <summary>
    /// 值是 V 的第 1 个 8 字节寄存器字时给出 V：<c>load.register_lane(V, 1)</c>，或形参第二寄存器那种按 8 字节步长记的
    /// <c>load.compound_part(V, 1)</c>（AccessWidth 8，不是 HFA 的 4 字节 float lane）。
    /// </summary>
    private static SemanticExpression? HighWordSource(SemanticExpression value)
    {
        if (RegisterLanes.TryLoadLane(value, out var source, out var lane))
        {
            return lane == 1 ? source : null;
        }

        return value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var whole, var index],
                AccessWidth: RegisterLanes.LaneBytes
            }
            && SemanticConstants.TryInt64(index, out var word)
            && word == 1
                ? whole
                : null;
    }

    /// <summary>
    /// 同一块里往前、往后各找一条 <c>store.unknown(V, base, off - 8)</c>，返回它的位置。
    /// 两条之间不能有对 V 或基址局部的再赋值，也不能有别的调用改掉基址所指的内存。
    /// </summary>
    private static int? FindWholeStore(
        ImmutableArray<SemanticStatement> statements,
        int highIndex,
        SemanticExpression aggregate,
        SemanticExpression highBase,
        long highOffset,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ILookup<int, SemanticExpression> assigned)
    {
        for (var index = highIndex - 1; index >= 0; index--)
        {
            if (IsWholeStore(statements[index], aggregate, highBase, highOffset, definitions, assigned)
                || IsWholeFieldAssign(statements[index], aggregate, highBase, highOffset, lookup, context))
            {
                return index;
            }

            if (Interferes(statements[index], aggregate, highBase))
            {
                break;
            }
        }

        for (var index = highIndex + 1; index < statements.Length; index++)
        {
            if (IsWholeStore(statements[index], aggregate, highBase, highOffset, definitions, assigned)
                || IsWholeFieldAssign(statements[index], aggregate, highBase, highOffset, lookup, context))
            {
                return index;
            }

            if (Interferes(statements[index], aggregate, highBase))
            {
                break;
            }
        }

        return null;
    }

    private static bool IsWholeStore(
        SemanticStatement statement,
        SemanticExpression aggregate,
        SemanticExpression highBase,
        long highOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ILookup<int, SemanticExpression> assigned) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.unknown",
            Arguments: { Length: 2 or 3 } arguments
        }
        && (SameAggregate(arguments[0], aggregate) || IsLowWordOf(arguments[0], aggregate, definitions))
        && TryAddress(arguments, out var lowBase, out var lowOffset)
        && (SemanticDefinitions.StructurallyEqual(lowBase, highBase) && lowOffset + RegisterLanes.LaneBytes == highOffset
            || lowOffset == highOffset && IsOneLanePast(highBase, lowBase, assigned));

    /// <summary>
    /// 高字的基址局部每一路都是低字基址前移 8（<c>ldr x1, [x23, #8]!</c> 留下的 <c>x23 = x22 + 8</c>；φ 汇合时两边各拷一份）：
    /// <c>str x0, [x22]; str x1, [x23]</c> 写的是相邻两个字。
    /// </summary>
    private static bool IsOneLanePast(SemanticExpression high, SemanticExpression low, ILookup<int, SemanticExpression> assigned)
    {
        if (high is not SemanticExpression.Local { Id: var highId } || low is not SemanticExpression.Local { Id: var lowId } || !assigned[highId].Any())
        {
            return false;
        }

        return assigned[highId].All(value => value switch
        {
            SemanticExpression.Local copied => assigned[copied.Id].Any() && assigned[copied.Id].All(StepsFromLow),
            _ => StepsFromLow(value)
        });

        // 基址是低字基址本身，或汇合前的同一个值（低字基址在那条路上的拷贝 / 同一个式子）。
        bool StepsFromLow(SemanticExpression value) =>
            StepFrom(value) is { } from
            && (from == lowId
                || assigned[lowId].Any(lowValue => lowValue is SemanticExpression.Local { Id: var lowCopy } && lowCopy == from)
                || assigned[from].Any() && assigned[from].All(fromValue => assigned[lowId].Any(lowValue => SemanticDefinitions.StructurallyEqual(lowValue, fromValue))));

        static int? StepFrom(SemanticExpression value) =>
            value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.address_writeback", Arguments: [SemanticExpression.Local { Id: var from }, var step] }
            && SemanticConstants.TryInt64(step, out var bytes)
            && bytes == RegisterLanes.LaneBytes
                ? from
                : null;
    }

    /// <summary>
    /// 值是 V 的第 0 个寄存器字：成对读的第一路 <c>load.compound_part(V, 0)</c>，或者按 IR 的约定写成 V 本身的通用寄存器局部
    /// （<c>x27 = V</c>，第一个寄存器代表整颗——UnknownLoadFolding.KeepRegisterWordReads 把前一种写法收成后一种）。
    /// 只认前一种的时候，<c>ldp x27, x8, [V]; stp x27, x8, [D]</c>（抄一颗栈上传进来的 16 字节值）在读被收成后一种写法之后就配不上了：
    /// 两路各自落成字段写，<c>D.hasValue = x27; D.value.y = x8</c>（sa Vehicle.DetachFrameFromTransformDuringExplosion 的 <c>Vector3?</c> 形参）。
    /// </summary>
    private static bool IsLowWordOf(
        SemanticExpression value,
        SemanticExpression aggregate,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var source = SemanticDefinitions.Deref(value, definitions);
        return value is SemanticExpression.Local { Type: not TypeConstraint.ManagedValue } && SameAggregate(source, aggregate)
            || source is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var whole, var index],
                AccessWidth: RegisterLanes.LaneBytes
            }
            && SemanticConstants.TryInt64(index, out var word)
            && word == 0
            && SameAggregate(whole, aggregate);
    }

    /// <summary>
    /// 整颗那条在降层时已按地址解成了字段赋值（<c>stur x6, [x0, #0x1c]</c> 成了 <c>this.Min = min</c>）：
    /// 字段与 V 同类型，字段地址（接收者 + 布局位移）正好是高字地址减 8。
    /// </summary>
    private static bool IsWholeFieldAssign(
        SemanticStatement statement,
        SemanticExpression aggregate,
        SemanticExpression highBase,
        long highOffset,
        IInstanceFieldLookup? lookup,
        TypeKey context) =>
        lookup is not null
        && statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field,
            Value: var value
        }
        && SameAggregate(value, aggregate)
        && TypeConstraintShape.Same(field.Type, aggregate.Type)
        && SemanticDefinitions.StructurallyEqual(receiver, highBase)
        && FieldOffset(receiver.Type, field.Key, lookup, context) is { } at
        && at + RegisterLanes.LaneBytes == highOffset;

    /// <summary>字段在接收者里的位移：值类型（值、按引用的 this）按未装箱布局，引用类型按含对象头的位移。</summary>
    private static long? FieldOffset(TypeConstraint receiver, FieldKey key, IInstanceFieldLookup lookup, TypeKey context)
    {
        TypeKey owner;
        bool byValue;
        switch (receiver)
        {
            case TypeConstraint.ManagedValue { Type: var value }:
                owner = value;
                byValue = true;
                break;
            case TypeConstraint.ManagedByRef { Type: { } referenced }:
                owner = referenced;
                byValue = true;
                break;
            case TypeConstraint.ManagedReference { Type: { } referenced }:
                owner = referenced;
                byValue = false;
                break;
            default:
                return null;
        }

        if (lookup.IsValueType(owner, context) == true)
        {
            return lookup.ValueTypeInstanceFields(owner, context) is { } fields
                && fields.Where(field => field.Key.Name == key.Name).ToArray() is [var only]
                    ? only.Offset
                    : null;
        }

        return byValue ? null : lookup.InstanceFieldOffset(key);
    }

    private static bool SameAggregate(SemanticExpression value, SemanticExpression aggregate) => (value, aggregate) switch
    {
        (SemanticExpression.Local stored, SemanticExpression.Local local) => stored.Id == local.Id,
        (SemanticExpression.Parameter stored, SemanticExpression.Parameter parameter) => stored.Index == parameter.Index,
        _ => false
    };

    private static bool Interferes(
        SemanticStatement statement,
        SemanticExpression aggregate,
        SemanticExpression highBase)
    {
        if (statement is SemanticStatement.Assign { Target: var written }
            && (Rewrites(written, aggregate)
                || highBase is SemanticExpression.Local baseLocal && written is SemanticExpression.Local local && local.Id == baseLocal.Id))
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Call);
    }

    /// <summary>改写了 V：给它本身赋值，或给它（值类型局部 / 形参）的字段赋值。</summary>
    private static bool Rewrites(SemanticExpression target, SemanticExpression aggregate) => target switch
    {
        SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => Rewrites(receiver, aggregate),
        _ => SameAggregate(target, aggregate)
    };

    private static bool TryAddress(
        ImmutableArray<SemanticExpression> arguments,
        out SemanticExpression @base,
        out long offset)
    {
        @base = arguments[1];
        offset = 0;
        if (arguments.Length == 2)
        {
            return true;
        }

        return SemanticConstants.TryInt64(arguments[2], out offset);
    }
}
