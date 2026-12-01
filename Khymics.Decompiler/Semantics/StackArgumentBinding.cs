using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record StackArgumentBindingResult(SemanticMethod Method, int Folded);

/// <summary>出参区里的一格：调用前最后写进这一格的值和写宽。</summary>
internal readonly record struct OutgoingCell(SemanticExpression Value, int Width);

/// <summary>
/// AAPCS64 的栈传实参：通用寄存器 / v 寄存器用完之后（或 9–16 字节的结构体在剩下的寄存器里放不下时），
/// 实参从调用时的 <c>sp</c> 起按 NSAA 往上放，被调方经它自己的入口 sp 读。il2cpp 的方法序言之后不再挪 sp，
/// 调用时的 sp 就是帧上最低的那个开槽根；调用前写进 <c>[sp + k]</c> 的值就是 NSAA 偏移 k 上的实参。
///
/// 降层按签名把落在栈上的形参放成占位 <c>stack.argument(偏移, 宽度)</c>（签名里没有对应的输入寄存器），
/// 这一趟按出参区的逐格到达定义（<see cref="OutgoingArea"/>）把占位换成调用前写进那一格的值；
/// 9–16 字节的结构体占两格，按字段布局拼回去。找不到就留着占位（发成残留，不默默少一个实参）。
/// 占位还在的调用算「会读出参区」，帧上的死写删除不会先把那几次写删掉。
/// </summary>
public static class StackArgumentBinding
{
    public const string PlaceholderName = "stack.argument";

    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABIBIND") == "1";

    /// <param name="tailCall">
    /// 尾调用（<c>b</c> / <c>br</c>）：本帧已经拆掉，调用时的 sp 就是本方法的入口 sp，出参区是本方法自己的入参区
    /// （被调方把它当成自己的入参区读）。占位多带一个 1 记下这件事。
    /// </param>
    /// <param name="unread">
    /// 被调方按它自己的机器码不读这一段入参（<see cref="IEntryStackArgumentUse"/>）：链接时连调用前写这一格也删了，出参区里找不到写时
    /// 传什么都一样，按 <c>default</c> 填（见 <see cref="UnreadDefault"/>）。占位第四个实参记 1。
    /// </param>
    public static SemanticExpression Placeholder(int offset, int size, TypeConstraint type, EvidenceSet evidence, bool tailCall = false, bool unread = false)
    {
        var index = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var position = new SemanticExpression.Constant((long)offset, index, evidence);
        var width = new SemanticExpression.Constant((long)size, index, evidence);
        SemanticExpression Flag(bool value) => new SemanticExpression.Constant(value ? 1L : 0L, index, evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            PlaceholderName,
            unread ? [position, width, Flag(tailCall), Flag(true)] : tailCall ? [position, width, Flag(true)] : [position, width],
            type,
            evidence);
    }

    /// <summary>被调方不读的栈实参占位（<see cref="Placeholder"/> 的 unread）：出参区里找不到写时换成这个类型的零值。</summary>
    public static SemanticExpression? UnreadDefault(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: PlaceholderName, Arguments: [_, _, _, var unread] } placeholder
        && SemanticConstants.TryInt64(unread, out var flag)
        && flag != 0
        && placeholder.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            ? new SemanticExpression.RuntimeIntrinsic("Default", [], placeholder.Type, placeholder.Evidence)
            : null;

    public static bool IsPlaceholder(SemanticExpression expression, out int offset, out int size) =>
        IsPlaceholder(expression, out offset, out size, out _);

    public static bool IsPlaceholder(SemanticExpression expression, out int offset, out int size, out bool tailCall)
    {
        offset = 0;
        size = 0;
        tailCall = false;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: PlaceholderName, Arguments: { Length: 2 or 3 or 4 } arguments }
            || !SemanticConstants.TryInt64(arguments[0], out var found)
            || !SemanticConstants.TryInt64(arguments[1], out var bytes))
        {
            return false;
        }

        offset = (int)found;
        size = (int)bytes;
        tailCall = arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[2], out var tail) && tail != 0;
        return true;
    }

    /// <summary>调用时的 sp（相对入口 sp）：尾调用是入口 sp，帧里的调用是方法体的 sp。</summary>
    internal static long? CallStackPointer(bool tailCall, long? body) => tailCall ? 0 : body;

    /// <summary>调用里还有没填上的栈实参占位。</summary>
    public static bool HasPendingStackArguments(SemanticExpression.Call call) =>
        call.Arguments.Any(argument => IsPlaceholder(argument, out _, out _));

    /// <summary>
    /// 方法里仍会经被调方的入口 sp 读出参区的字节区间（相对本方法的入口 sp，与 <see cref="AddressForm"/> 的帧常数同一坐标）：
    /// 还等着填的栈实参占位给出确切区间（尾调用从入口 sp 起，帧里的调用从方法体的 sp 起），目标未知 / 实参没绑全的调用
    /// 从方法体 sp 起算到本方法自己读过的最低那格——clang 把出参区放在帧底（AAPCS64 NSAA 从调用时的 sp 起），本方法读的局部都在它上面；
    /// 方法根本不读帧时不设上限。以前只按最低 64 字节算：实参多的调用（cd MMF_ScaleShake.CustomStopFeedback 调 OnMMScaleShakeEvent，
    /// 四颗 Vector3 加一串 bool / float，栈实参到 +184）64 字节以上的写在虚分派绑定之前就当死写删了，绑定只能放弃。没有这样的调用时为空。
    /// </summary>
    public static IReadOnlyList<(long Start, long End)> OutgoingReads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        var ranges = new List<(long Start, long End)>();
        long? body = null;
        var bodyKnown = false;
        long? Body()
        {
            if (!bodyKnown)
            {
                body = FramePointerAddressFolding.BodyStackPointer(definitions ?? SemanticDefinitions.Collect(method));
                bodyKnown = true;
            }

            return body;
        }

        long? lowestRead = null;
        var lowestKnown = false;
        long? LowestRead()
        {
            if (!lowestKnown)
            {
                lowestRead = FrameCopyPropagation.LowestFrameRead(method, definitions);
                lowestKnown = true;
            }

            return lowestRead;
        }

        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.Call call && HasPendingStackArguments(call))
            {
                foreach (var argument in call.Arguments)
                {
                    if (IsPlaceholder(argument, out var offset, out var size, out var tailCall)
                        && CallStackPointer(tailCall, tailCall ? null : Body()) is { } sp)
                    {
                        ranges.Add((sp + offset, sp + offset + Math.Max(size, 1)));
                    }
                }
            }
            else if (FrameCopyPropagation.MayReadStackArguments(node) && Body() is { } sp)
            {
                var end = LowestRead() ?? long.MaxValue;
                if (end > sp)
                {
                    ranges.Add((sp, end));
                }
            }
        }

        return ranges;
    }

    /// <summary>
    /// 调用前把 sp 挪到运行期算出来的地址上（FGS 体开 alloca 块：<c>sub x22, x24, x9; mov sp, x22</c>；栈传实参连写带挪 <c>str s8, [sp, #-16]!</c>）：
    /// 调用时的 sp 不是相对入口 sp 的常数，出参区要按这一版 sp 量。往回走到本块里最近一次给栈指针局部的赋值，它的值（写回那条按「基址 + 位移」）
    /// 就是调用时的 sp；本块里往「调用时 sp + k」写的（离调用最近的那次为准）就是 NSAA 偏移 k 上的实参。连写带挪的那条写在写回之前，往前接着看；
    /// 别的赋值之前的写是按别的 sp 写的，到那里为止。x-racer <c>SimpleTweener.AddTween&lt;T&gt;</c>：两颗 Color 占满 v0–v7，
    /// <c>new TweenColor(…, duration)</c> 的 duration 走栈，以前留成 <c>stack.argument(0, 4)</c>。
    /// 本块里没有给 sp 的赋值、或赋的就是方法体的 sp 时返回 null，交给按帧格的到达定义。
    /// </summary>
    internal static IReadOnlyDictionary<long, OutgoingCell>? MovedStackPointerCells(
        SemanticBlock block,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? bodySp)
    {
        AddressForm? sp = null;
        var stores = new List<SemanticStatement.StoreIntrinsic>();
        var scanStart = 0;
        for (var at = index - 1; at >= 0; at--)
        {
            var earlier = block.Statements[at];
            if (earlier is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "sp" }, Value: var value })
            {
                var pushed = value is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback, Arguments: [var based, var displacement] }
                    ? AddressForm.Of(based, definitions).Plus(AddressForm.Of(displacement, definitions))
                    : null;
                if (sp is null)
                {
                    sp = pushed ?? AddressForm.Of(value, definitions);
                    if (!sp.Terms.ContainsKey(AddressForm.FrameAtom) || sp.IsFrame && sp.Constant == bodySp)
                    {
                        return null;
                    }
                }

                if (pushed is not null)
                {
                    continue;
                }

                scanStart = at + 1;
                break;
            }

            if (earlier is SemanticStatement.StoreIntrinsic store)
            {
                stores.Add(store);
                continue;
            }

            // 再往前是上一次调用的传参。
            if (CallsIn(earlier) > 0)
            {
                scanStart = at + 1;
                break;
            }
        }

        // 交给 sp 的那句赋值没人读、常常已经删了（连写带挪只剩写本身）：往运行期栈地址（alloca 块，一个减出来的地址）下面写的——
        // 位移为负，对象和帧格都不会往基址下面写——是压栈，最低的那一格就是调用时的 sp。
        if (sp is null)
        {
            foreach (var store in stores)
            {
                if (store.Arguments is [.., SemanticExpression.Local based, var displacement]
                    && SemanticConstants.TryInt64(displacement, out var below)
                    && below < 0
                    && AddressForm.Of(based, definitions) is { IsFrame: false } dynamic
                    && dynamic.Terms.ContainsKey(AddressForm.FrameAtom)
                    && dynamic.Offset(below) is var pushed
                    && (sp is null || sp.TryDistance(pushed, out var higher) && higher > 0))
                {
                    sp = pushed;
                }
            }
        }

        if (sp is null)
        {
            return null;
        }

        // 按执行顺序（从 scanStart 正向走到 index - 1）收集并传播失效：
        // 写进出参槽之后、调用之前若改写了槽值所依赖的局部/字段/内存，必须令对应出参槽失效。
        var cells = new Dictionary<long, OutgoingCell>();
        for (var at = scanStart; at < index; at++)
        {
            var stmt = block.Statements[at];
            if (stmt is SemanticStatement.StoreIntrinsic store
                && store.Name is "store.unknown" or "store.compound"
                && store.Arguments.Length >= 2)
            {
                var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
                var address = AddressForm.Zero;
                foreach (var part in store.Arguments[^addressCount..])
                {
                    address = address.Plus(AddressForm.Of(part, definitions));
                }

                var values = store.Arguments[..^addressCount];
                var lane = store.AccessWidth > 0 && values.Length > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 0;
                if (lane > 0 && address.TryDistance(sp, out var start) && start >= 0)
                {
                    var totalWidth = lane * values.Length;
                    foreach (var existingOffset in cells.Keys.ToArray())
                    {
                        if (existingOffset < start + totalWidth && start < existingOffset + cells[existingOffset].Width)
                        {
                            cells.Remove(existingOffset);
                        }
                    }

                    for (var position = 0; position < values.Length; position++)
                    {
                        cells[start + position * lane] = new OutgoingCell(values[position], lane);
                    }

                    continue;
                }

                if (cells.Count > 0)
                {
                    var isFrameStore = address.IsFrame;
                    OutgoingArea.InvalidateMutatedCells(stmt, cells, isFrameStore);
                }

                continue;
            }

            if (cells.Count > 0)
            {
                OutgoingArea.InvalidateMutatedCells(stmt, cells, isKnownFrameStore: false);
            }
        }

        return cells.Count == 0 ? null : cells;
    }

    public static StackArgumentBindingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => block.Statements.Any(HasPlaceholder)))
        {
            return new StackArgumentBindingResult(method, 0);
        }

        OutgoingArea? area = null;
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        IReadOnlyDictionary<int, SemanticBlock>? previous = null;
        Dictionary<int, List<SemanticBlock>>? allPredecessors = null;
        HashSet<int>? nonBranchTargets = null;
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? incoming = null;
        var incomingKnown = false;
        var nextLocalId = -1;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (!HasPlaceholder(statement))
                {
                    continue;
                }

                var frameCells = OutgoingArea.CellsBefore(method, block, index, ref area, out var why, IsTailCall(statement));
                // 调用前 sp 挪到了运行期地址上（alloca 之后）：出参区按挪后的 sp 量，按方法体 sp 量出来的帧格不是这次调用的。
                var moved = IsTailCall(statement) || CallsIn(statement) != 1
                    ? null
                    : MovedStackPointerCells(block, index, definitions ??= area?.Definitions ?? SemanticDefinitions.Collect(method), area?.BodySp);
                if (moved is not null)
                {
                    why = $"调用前挪过 sp，按挪后的 sp 出参区有 {moved.Count} 格";
                }

                var count = 0;
                var next = statement;
                if ((moved ?? frameCells) is { } cells)
                {
                    if (!incomingKnown && IsTailCall(statement))
                    {
                        incoming = IncomingStackArgumentFolding.StackParameters(method, lookup as IAbiLayoutClassifier);
                        incomingKnown = true;
                    }

                    var unchanged = incoming is null ? null : IncomingReads(method);
                    previous ??= UniquePredecessors(method);
                    var site = (block, index, area?.Definitions ?? (definitions ??= SemanticDefinitions.Collect(method)), previous);
                    next = SemanticExpressionRewrite.Statement(statement, expression => Fill(expression, cells, lookup, incoming, unchanged, site, ref count));
                }

                // 尾合并调用块（clang 把两条臂的同类调用并到同一块，各自压栈传参；SSA 只给寄存器建了 φ，栈实参经交集丢格）：
                // 若每个前驱均无条件跳进本块且各自出参区能解出该占位，在各前驱末尾建一颗 φ 局部（或各臂一致时直接复用）。
                if (HasPlaceholder(next)
                    && moved is null
                    && !IsTailCall(statement)
                    && CallsIn(statement) == 1
                    && area is not null
                    && block.Id != method.EntryBlockId)
                {
                    if (allPredecessors is null)
                    {
                        CollectMergedPredecessors(method, out allPredecessors, out nonBranchTargets);
                    }

                    if (nonBranchTargets is not null
                        && !nonBranchTargets.Contains(block.Id)
                        && allPredecessors.TryGetValue(block.Id, out var preds)
                        && preds.Count >= 2
                        && preds.All(pred => pred.Id != block.Id))
                    {
                        previous ??= UniquePredecessors(method);
                        var defs = area.Definitions;
                        next = FillMergedPredecessors(
                            method,
                            block,
                            index,
                            next,
                            preds,
                            area,
                            defs,
                            previous,
                            lookup,
                            rewritten,
                            ref nextLocalId,
                            ref count);
                    }
                }

                if ((moved ?? frameCells) is null && count == 0)
                {
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[stackarg] {method.Method.DeclaringType.FullName}::{method.Method.Name} 块 {block.Id} 第 {index} 条：出参区没有事实（{why}）");
                    }

                    // 被调方不读的那几个实参不靠出参区：填零值。
                    var unread = 0;
                    var defaulted = SemanticExpressionRewrite.Statement(statement, expression =>
                    {
                        if (UnreadDefault(expression) is not { } zero)
                        {
                            return expression;
                        }

                        unread++;
                        return zero;
                    });
                    if (unread > 0)
                    {
                        statements ??= rewritten.GetValueOrDefault(block.Id, block).Statements.ToBuilder();
                        statements[index] = defaulted;
                        folded += unread;
                    }

                    continue;
                }

                if (Trace && HasPlaceholder(next))
                {
                    Console.Error.WriteLine(
                        $"[stackarg] {method.Method.DeclaringType.FullName}::{method.Method.Name} 块 {block.Id} 第 {index} 条：有占位没填上"
                        + $"（{why}；出参区格：{string.Join(",", (moved ?? frameCells)!.OrderBy(pair => pair.Key).Select(pair => $"{pair.Key}/{pair.Value.Width}"))}）");
                }

                if (count == 0)
                {
                    continue;
                }

                statements ??= rewritten.GetValueOrDefault(block.Id, block).Statements.ToBuilder();
                statements[index] = next;
                folded += count;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return folded == 0
            ? new StackArgumentBindingResult(method, 0)
            : new StackArgumentBindingResult(AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))), folded);
    }

    private static void CollectMergedPredecessors(
        SemanticMethod method,
        out Dictionary<int, List<SemanticBlock>> branchPredecessors,
        out HashSet<int> disqualified)
    {
        branchPredecessors = [];
        disqualified = [];
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var handler in block.ExceptionSuccessors)
                {
                    disqualified.Add(handler);
                }
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            {
                // 有间接跳转目标不明确时，直接标记全方法无条件不走前驱 φ 补全。
                foreach (var target in method.Blocks)
                {
                    disqualified.Add(target.Id);
                }

                return;
            }

            var isUnconditional = block.Statements.Length > 0 && block.Statements[^1] is SemanticStatement.Branch;
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                if (!isUnconditional)
                {
                    disqualified.Add(successor);
                    continue;
                }

                if (!branchPredecessors.TryGetValue(successor, out var list))
                {
                    branchPredecessors[successor] = list = [];
                }

                list.Add(block);
            }
        }
    }

    private static SemanticStatement FillMergedPredecessors(
        SemanticMethod method,
        SemanticBlock block,
        int index,
        SemanticStatement statement,
        List<SemanticBlock> predecessors,
        OutgoingArea area,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticBlock> uniquePrevious,
        IInstanceFieldLookup? lookup,
        Dictionary<int, SemanticBlock> rewritten,
        ref int nextLocalId,
        ref int count)
    {
        var abi = lookup as IAbiLayoutClassifier;
        var resolvedCount = count;
        var localId = nextLocalId;
        var updated = SemanticExpressionRewrite.Statement(statement, expression =>
        {
            if (!IsPlaceholder(expression, out var offset, out var size, out var tailCall)
                || tailCall
                || expression.Type is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                return expression;
            }

            var armValues = new List<(SemanticBlock Predecessor, SemanticExpression Value)>(predecessors.Count);
            foreach (var predecessor in predecessors)
            {
                var predCells = area.CellsBeforeFromPredecessor(predecessor, block, index, tailCall: false);
                if (predCells is null)
                {
                    return expression;
                }

                var value = ValueAt(expression.Type, offset, size, predCells, lookup, abi, expression.Evidence)
                    ?? ValueAt(
                        expression.Type,
                        offset,
                        size,
                        predCells,
                        lookup,
                        abi,
                        expression.Evidence,
                        (cell, delta, element) => WideReadLane(predecessor, predecessor.Statements.Length, definitions, uniquePrevious, cell, delta, element, expression.Evidence, lookup, element == size ? expression.Type : null));
                if (value is null || !SafeToMaterializeAtBlockEnd(value, predecessor, definitions))
                {
                    return expression;
                }

                armValues.Add((predecessor, value));
            }

            // 所有前驱给出的值结构完全一致且不依赖任何前驱块内局部定义时，直接复用，无需多建 φ 局部。
            var first = armValues[0].Value;
            if (armValues.Skip(1).All(arm => SemanticDefinitions.StructurallyEqual(arm.Value, first))
                && !armValues.Any(arm => MentionsBlockAssignedLocal(first, arm.Predecessor)))
            {
                resolvedCount++;
                return first;
            }

            if (localId < 0)
            {
                localId = method.Blocks
                    .SelectMany(item => item.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .DefaultIfEmpty(0)
                    .Max() + 1;
            }

            var phi = new SemanticExpression.Local(localId++, "stackArg", expression.Type, expression.Evidence);
            foreach (var (predecessor, armValue) in armValues)
            {
                var current = rewritten.GetValueOrDefault(predecessor.Id, predecessor);
                var insertAt = current.Statements.Length - 1;
                rewritten[predecessor.Id] = current with
                {
                    Statements = current.Statements.Insert(insertAt, new SemanticStatement.Assign(phi, armValue, expression.Evidence))
                };
            }

            resolvedCount++;
            return phi;
        });

        count = resolvedCount;
        nextLocalId = localId;
        return updated;
    }

    private static bool SafeToMaterializeAtBlockEnd(
        SemanticExpression expression,
        SemanticBlock predecessor,
        IReadOnlyDictionary<int, SemanticExpression> singleDefinitions)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            switch (node)
            {
                case SemanticExpression.Constant or SemanticExpression.Parameter:
                    continue;
                case SemanticExpression.Local local:
                    // 单定义 SSA 局部永不被覆写；多定义局部在本前驱块内未被赋值时到块末值不变。
                    if (!singleDefinitions.ContainsKey(local.Id) && AssignedInBlock(predecessor, local.Id))
                    {
                        return false;
                    }

                    continue;
                case SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } }:
                    continue;
                case SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue }:
                case SemanticExpression.Unary:
                case SemanticExpression.Binary:
                case SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }:
                    continue;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool AssignedInBlock(SemanticBlock block, int localId) =>
        block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == localId);

    private static bool MentionsBlockAssignedLocal(SemanticExpression expression, SemanticBlock block) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Local>()
            .Any(local => AssignedInBlock(block, local.Id));

    /// <summary>
    /// 被调方法自己的 MethodInfo*（直接 ABI 的末个隐藏实参）在八个整型寄存器用完时走栈：调用前写进调用时 sp 起的出参区。
    /// FGS 体里那一版 sp 是运行期算出来的——连写带挪 <c>str x8, [x20, #-16]!</c>，基址是最低那块 alloca、位移为负（对象和帧格都不会往基址下面写）。
    /// 调用按签名绑好后（隐藏实参不进 <see cref="SemanticExpression.Call.Arguments"/>），这次写只是给被调方传参：值就是那个方法的 MethodInfo 用法。
    /// 按方法体 sp 写的出参区格子由帧上的死写删除收走；挪过 sp 的这种不在帧上，以前一直留着，成了
    /// <c>store.unknown(ValueTuple&lt;…&gt;._ctor, 块, -16)</c>，而且提到 alloca 块，值模型因此整块放弃
    /// （game_10 UniTask WhenAllPromise / WhenAnyPromise 七元起的 TryInvokeContinuationTk，每个三十来处残留）。
    /// 只删：本块里、这次调用之前（再往前是上一次调用的传参）、往运行期栈地址下面写的、值是这次调用的方法的 MethodInfo 用法的那一格。
    /// </summary>
    public static SemanticMethod DropHiddenMethodInfoStores(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            HashSet<int>? dropped = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (CalledMethod(block.Statements[index]) is not { } called)
                {
                    continue;
                }

                for (var at = index - 1; at >= 0; at--)
                {
                    var earlier = block.Statements[at];
                    if (CallsIn(earlier) > 0)
                    {
                        break;
                    }

                    if (earlier is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, SemanticExpression.Local based, var displacement] }
                        || !SemanticConstants.TryInt64(displacement, out var below)
                        || below >= 0)
                    {
                        continue;
                    }

                    definitions ??= SemanticDefinitions.Collect(method);
                    if (AddressForm.Of(based, definitions) is not { IsFrame: false } dynamic
                        || !dynamic.Terms.ContainsKey(AddressForm.FrameAtom)
                        || SemanticDefinitions.Deref(value, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: var name }
                        || !IsUsageOf(name, called))
                    {
                        continue;
                    }

                    (dropped ??= []).Add(at);
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[stackarg] {method.Method.DeclaringType.FullName}::{method.Method.Name} 块 {block.Id} 第 {at} 条：调用 {called.Name} 的隐藏 MethodInfo* 走栈，删掉这次写");
                    }
                }
            }

            if (dropped is not null)
            {
                rewritten[block.Id] = block with { Statements = [.. block.Statements.Where((_, position) => !dropped.Contains(position))] };
            }
        }

        return rewritten.Count == 0
            ? method
            : AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>
    /// 按字节区间不动点删除写往栈指针下方（<c>offset &lt; 0</c>）且全方法已无重叠读/取址/未解调用的死帧存储。
    /// AAPCS64 无 red zone，invoker 调用折回常规托管调用后，原先为 <c>void* args[]</c> 准备的
    /// <c>store.compound(arg0, arg1, sp, -24)</c> 若其区间 <c>[-24, -8)</c> 与所有活跃负偏移读/取址
    /// 以及动态 alloca 区间 <c>(-∞, -K)</c> 严格不相交，则必为死写；在 <see cref="FullySharedValueFolding"/>
    /// 之前清掉它可避免泄漏误判（不再阻止 alloca 槽提升为 T 局部）。
    /// </summary>
    public static SemanticMethod DropDeadNegativeOffsetFrameStores(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);

        var candidateBases = new HashSet<int>();
        var candidateSites = new Dictionary<(int BlockId, int Index), (int BaseId, long Start, long End)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && TryNegativeOffsetFrameStore(store, definitions, out var baseId, out var offset, out var width))
                {
                    candidateBases.Add(baseId);
                    candidateSites[(block.Id, index)] = (baseId, offset, unchecked(offset + width));
                }
            }
        }

        if (candidateBases.Count == 0)
        {
            return method;
        }

        var baseAliases = new Dictionary<int, HashSet<int>>();
        foreach (var baseId in candidateBases)
        {
            var group = new HashSet<int> { baseId };
            var added = true;
            while (added)
            {
                added = false;
                foreach (var (id, rhs) in definitions)
                {
                    if (!group.Contains(id) && rhs is SemanticExpression.Local src && group.Contains(src.Id))
                    {
                        group.Add(id);
                        added = true;
                    }
                }
            }

            baseAliases[baseId] = group;
        }

        var deadSites = new HashSet<(int BlockId, int Index)>();
        for (var round = 0; round < 6; round++)
        {
            var liveByBase = candidateBases.ToDictionary(id => id, _ => new List<(long Start, long End)>());
            var poisonedBases = new HashSet<int>();

            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (deadSites.Contains((block.Id, index)))
                    {
                        continue;
                    }

                    var statement = block.Statements[index];
                    var isCandidate = candidateSites.ContainsKey((block.Id, index));

                    // 候选 store 的源操作数仍参与活跃区间统计（死写自身被删后，下一轮它的源操作数不再保活更低槽）。
                    IEnumerable<SemanticExpression> rootsToInspect = isCandidate && statement is SemanticStatement.StoreIntrinsic candStore
                        ? candStore.Arguments[..^2]
                        : SemanticExpressionWalk.Roots(statement);

                    foreach (var root in rootsToInspect)
                    {
                        foreach (var expr in SemanticExpressionWalk.All(root))
                        {
                            foreach (var (baseId, group) in baseAliases)
                            {
                                if (poisonedBases.Contains(baseId))
                                {
                                    continue;
                                }

                                if (!RecordBelowBaseUses(expr, group, liveByBase[baseId]))
                                {
                                    poisonedBases.Add(baseId);
                                }
                            }
                        }
                    }
                }
            }

            var addedDead = 0;
            foreach (var (site, (baseId, start, end)) in candidateSites)
            {
                if (deadSites.Contains(site) || poisonedBases.Contains(baseId))
                {
                    continue;
                }

                var overlapped = false;
                foreach (var (liveStart, liveEnd) in liveByBase[baseId])
                {
                    if (start < liveEnd && liveStart < end)
                    {
                        overlapped = true;
                        break;
                    }
                }

                if (!overlapped && deadSites.Add(site))
                {
                    addedDead++;
                }
            }

            if (addedDead == 0)
            {
                break;
            }
        }

        if (deadSites.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var group in deadSites.GroupBy(site => site.BlockId))
        {
            var block = method.Blocks.First(b => b.Id == group.Key);
            var dropped = group.Select(site => site.Index).ToHashSet();
            rewritten[block.Id] = block with { Statements = [.. block.Statements.Where((_, pos) => !dropped.Contains(pos))] };
        }

        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    private static bool TryNegativeOffsetFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int baseLocalId,
        out long offset,
        out long width)
    {
        baseLocalId = 0;
        offset = 0;
        width = 0;
        if (store.Arguments.Length < 3
            || store.Arguments[^2] is not SemanticExpression.Local baseLocal
            || !SemanticConstants.TryInt64(store.Arguments[^1], out offset)
            || offset >= 0)
        {
            return false;
        }

        var isStackPointer = string.Equals(baseLocal.PreferredName, "sp", StringComparison.Ordinal)
            || AddressForm.Of(baseLocal, definitions).Terms.ContainsKey(AddressForm.FrameAtom);
        if (!isStackPointer)
        {
            return false;
        }

        baseLocalId = baseLocal.Id;
        width = FrameByteIntervals.ConservativeStoreWidth(store);
        return true;
    }

    /// <summary>
    /// 统计 <paramref name="expr"/> 对 <paramref name="baseGroup"/> 下方（<c>offset &lt; 0</c>）的活跃字节区间。
    /// 返回 <c>false</c> 表示存在无法界定的下方访问（需保守放弃该基址的全部删除）。
    /// </summary>
    private static bool RecordBelowBaseUses(
        SemanticExpression expr,
        HashSet<int> baseGroup,
        List<(long Start, long End)> liveRanges)
    {
        bool IsBase(SemanticExpression node) => node is SemanticExpression.Local loc && baseGroup.Contains(loc.Id);

        switch (expr)
        {
            // 动态 alloca：`(sp - K) - dynamicSize` 或 `sp - K`（常数 K > 0）。
            // 对 `sp - K` 记区间 `[-K, -K + 8)`（若外层再减 dynamicSize 则动态区严格落在 `(-∞, -K)`，同样与 `[-K + 8, 0)` 不相交）。
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right } when IsBase(left):
                if (SemanticConstants.TryInt64(right, out var subConst) && subConst > 0)
                {
                    // 保守记 `[-subConst, 0)`：指向 `base - subConst` 的指针可能承载 >16B 的结构体/数组缓冲，不可硬编码 16B 上限。
                    liveRanges.Add((-subConst, 0));
                    return true;
                }

                // `sp - dynamicSize`：动态区在 `(-∞, 0)`，覆盖全部负偏移。
                return false;

            // 外层动态 alloca：`(sp - K) - dynamicSize` 占据 `(-∞, -K)`，严格位于 `-K` 下方！
            case SemanticExpression.Binary
                {
                    Operator: "-" or "sub",
                    Left: SemanticExpression.Binary { Operator: "-" or "sub", Left: var innerBase, Right: var innerK },
                    Right: _
                } when IsBase(innerBase):
                if (SemanticConstants.TryInt64(innerK, out var k) && k > 0)
                {
                    liveRanges.Add((long.MinValue, -k));
                    return true;
                }

                return false;

            case SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } when IsBase(left):
                if (!SemanticConstants.TryInt64(right, out var rOff))
                {
                    return false;
                }

                if (rOff < 0)
                {
                    liveRanges.Add((rOff, 0));
                }

                return true;

            case SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } when IsBase(right):
                if (!SemanticConstants.TryInt64(left, out var lOff))
                {
                    return false;
                }

                if (lOff < 0)
                {
                    liveRanges.Add((lOff, 0));
                }

                return true;

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var subLeft, var subRight, ..] } when IsBase(subLeft):
                if (SemanticConstants.TryInt64(subRight, out var ptrSub) && ptrSub > 0)
                {
                    liveRanges.Add((-ptrSub, 0));
                    return true;
                }

                return false;

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var addLeft, var addRight, ..] } when IsBase(addLeft):
                if (!SemanticConstants.TryInt64(addRight, out var addOff))
                {
                    return false;
                }

                if (addOff < 0)
                {
                    liveRanges.Add((addOff, 0));
                }

                return true;

            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var loadBase, var loadDisp, ..] } load when IsBase(loadBase):
                if (!SemanticConstants.TryInt64(loadDisp, out var loadOff))
                {
                    return false;
                }

                if (loadOff < 0)
                {
                    var loadWidth = FrameByteIntervals.ConservativeLoadWidth(load);
                    liveRanges.Add((loadOff, unchecked(loadOff + loadWidth)));
                }

                return true;

            // 仍有待绑定栈实参的调用或未知/间接调用可能消费 pre-index 压栈参数（[sp - N]），必须保守保活。
            case SemanticExpression.Call call when HasPendingStackArguments(call):
                return false;

            case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" }:
                return false;

            default:
                return true;
        }
    }

    /// <summary><c>IL2CPP_NO_STACK_PASSED_METHOD_INSTANCE=1</c>：经栈传的隐藏 MethodInfo* 不再记成调用的实例（开关验证用）。</summary>
    internal static readonly bool DisabledStackPassedInstance =
        Environment.GetEnvironmentVariable("IL2CPP_NO_STACK_PASSED_METHOD_INSTANCE") == "1";

    /// <summary>
    /// 隐藏的 <c>MethodInfo*</c>（直接 ABI 的末个实参）说的是这次调用的是哪个实例；它落在寄存器里还是栈上只是 AAPCS64 按签名排出来的位置。
    /// 落在寄存器里的降层时就认了（输入寄存器里同一个方法定义的 usage）；八个整型寄存器被 this 和形参占满时它在出参区里，降层看不到出参区，
    /// 这种调用以前一直按共享代码的方法键写（<c>ValueTuple&lt;__Il2CppFullySharedGenericType, …&gt;..ctor</c>），
    /// 接收者的帧变量、并出来的 <c>new</c> 都丢了类型实参（game_10 UniTask WhenAllPromise 八元的 <c>TrySetResult(new ValueTuple&lt;…&gt;(…))</c>）。
    ///
    /// 降层按被调方的签名算出了它在出参区的位移（<see cref="SemanticExpression.Call.RuntimeMethodStackOffset"/>）。这里取那一格的值，
    /// 判据与降层认寄存器里那枚时相同（<see cref="PassedUsage"/>）：
    /// <list type="bullet">
    /// <item>写在落实参时已经收走（<see cref="OriginOutgoingArgumentLanding"/>）：挂在调用上的那颗值
    /// （<see cref="SemanticExpression.Call.HiddenMethodInfo"/>）。</item>
    /// <item>出参区的写还在：调用前出参区里那一格（调用前挪过 sp 的按挪后的 sp，<see cref="MovedStackPointerCells"/>；否则按帧格的到达定义，
    /// <see cref="OutgoingArea"/>）。语句里不止一次调用时说不清哪片出参区是谁的，不取。</item>
    /// </list>
    /// 认出来就记成 <see cref="SemanticExpression.Call.UsageInstance"/>，位移和挂着的值去掉。那颗值常常要等运行时结构把 RGCTX 里读出来的指针
    /// 认成方法 usage 才认得出（klass 指针溢出到帧上再读回的，降层时链子还没有根），所以可以做不止一次；
    /// <paramref name="last"/>：到这里还认不出来的不等了，位移和挂着的值一并去掉（挂着的值不去掉，那次读 RGCTX 就一直被调用拽着，成了残留）。
    /// </summary>
    public static StackArgumentBindingResult BindStackPassedInstances(SemanticMethod method, bool last = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => block.Statements.Any(PassesMethodOnStack)))
        {
            return new StackArgumentBindingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var bodySp = FramePointerAddressFolding.BodyStackPointer(definitions);
        OutgoingArea? area = null;
        var bound = 0;
        var settled = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (!PassesMethodOnStack(statement))
                {
                    continue;
                }

                // 出参区用到时才解，一句只解一次；语句里不止一次调用时不解。
                IReadOnlyDictionary<long, OutgoingCell>? cells = null;
                var solved = CallsIn(statement) != 1;
                var at = index;
                var next = SemanticExpressionRewrite.Statement(statement, node =>
                {
                    if (node is not SemanticExpression.Call { RuntimeMethodStackOffset: { } offset } call)
                    {
                        return node;
                    }

                    if (!DisabledStackPassedInstance && call is { Method: { } called, UsageInstance: null })
                    {
                        var passed = call.HiddenMethodInfo;
                        if (passed is null)
                        {
                            if (!solved)
                            {
                                cells = MovedStackPointerCells(block, at, definitions, bodySp)
                                    ?? OutgoingArea.CellsBefore(method, block, at, ref area, out _);
                                solved = true;
                            }

                            passed = cells is not null && cells.TryGetValue(offset, out var cell) && cell.Width == 8 ? cell.Value : null;
                        }

                        if (passed is not null && PassedUsage(passed, call, called, definitions) is { } found)
                        {
                            if (Trace)
                            {
                                Console.Error.WriteLine($"[stackarg] {method.Method.DeclaringType.FullName}::{method.Method.Name} 块 {block.Id} 第 {at} 条：调用 {called.Name} 的隐藏 MethodInfo* 在出参区 +{offset}，实例 {found.DeclaringType.FullName}::{found.Name}");
                            }

                            bound++;
                            return call with { UsageInstance = found, HiddenMethodInfo = null, RuntimeMethodStackOffset = null };
                        }
                    }

                    if (!last && call is { Method: not null, UsageInstance: null })
                    {
                        return node;
                    }

                    settled++;
                    return call with { HiddenMethodInfo = null, RuntimeMethodStackOffset = null };
                });
                if (!ReferenceEquals(next, statement))
                {
                    (statements ??= block.Statements.ToBuilder())[index] = next;
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return bound + settled == 0
            ? new StackArgumentBindingResult(method, 0)
            : new StackArgumentBindingResult(AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))), bound);
    }

    /// <summary>语句里有隐藏 <c>MethodInfo*</c> 排在出参区、还没取的调用。</summary>
    private static bool PassesMethodOnStack(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call { RuntimeMethodStackOffset: not null });

    /// <summary>
    /// 值（顺着单定义局部）说的这次调用的实例，判据与降层认寄存器里那枚时相同（<c>SemanticLoweringSession.ProvenInstance</c>）：是被调方法那个定义的
    /// 方法 usage、带着实例（MethodSpec：声明类型的实参或方法实参）；实参全是 <c>object</c> 的是按引用共享的那份代码本身，说明不了实例；
    /// 与接收者已经闭合的静态类型矛盾的不认。
    /// </summary>
    private static MethodKey? PassedUsage(
        SemanticExpression value,
        SemanticExpression.Call call,
        MethodKey called,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(value, definitions) is SemanticExpression.RuntimeIntrinsic { UsageMethod: { } spec }
        && (spec.IsConstructed || spec.DeclaringType.IsConstructed)
        && !SemanticLoweringSession.SharedCanonical(spec)
        && SharedGenericUseFolding.MethodDefinitionName(spec.Name) == SharedGenericUseFolding.MethodDefinitionName(called.Name)
        && TypeKey.SameDefinition(spec.DeclaringType, called.DeclaringType)
        && (call.Receiver?.Type is not TypeConstraint.ManagedReference { Type: { } receiverType } receiverStatic
            || !TypeKey.SameDefinition(receiverType, spec.DeclaringType)
            || receiverType.Arguments.IsEmpty
            || SharedGenericUseFolding.IsOpenType(receiverStatic)
            || receiverType.Arguments.SequenceEqual(spec.DeclaringType.Arguments))
            ? spec
            : null;

    /// <summary>语句里唯一一次具名调用（带方法键）的方法；没有、或不止一次调用时为空。</summary>
    private static MethodKey? CalledMethod(SemanticStatement statement)
    {
        if (CallsIn(statement) != 1)
        {
            return null;
        }

        return SemanticExpressionWalk.Roots(statement)
            .SelectMany(SemanticExpressionWalk.Evaluated)
            .OfType<SemanticExpression.Call>()
            .Select(call => call.Method)
            .FirstOrDefault(key => key is not null);
    }

    /// <summary>
    /// 方法 usage（<c>metadata.method:程序集:命名空间.类型`n::方法`m[记号]</c>）说的是不是这个方法：方法名相同、声明类型是同一个定义。
    /// usage 写定义形（<c>ValueTuple`7</c>），调用的方法键可以是打印出的实例形（<c>ValueTuple&lt;__Il2CppFullySharedGenericType, …&gt;</c>），按定义比。
    /// </summary>
    private static bool IsUsageOf(string name, MethodKey called)
    {
        const string prefix = "metadata.method:";
        if (!name.StartsWith(prefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = name[prefix.Length..];
        var colon = rest.IndexOf(':');
        var member = colon > 0 ? rest[(colon + 1)..] : string.Empty;
        var separator = member.IndexOf("::", StringComparison.Ordinal);
        if (colon <= 0 || separator <= 0)
        {
            return false;
        }

        var methodPart = member[(separator + 2)..];
        var end = methodPart.IndexOfAny(['`', '(', '[']);
        if (!string.Equals(end < 0 ? methodPart : methodPart[..end], called.Name, StringComparison.Ordinal))
        {
            return false;
        }

        var typeName = member[..separator];
        var dot = typeName.LastIndexOf('.');
        var declared = new TypeKey(rest[..colon], dot < 0 ? string.Empty : typeName[..dot], dot < 0 ? typeName : typeName[(dot + 1)..]);
        return TypeKey.SameDefinition(declared, called.DeclaringType);
    }

    private static bool HasPlaceholder(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(node => IsPlaceholder(node, out _, out _));

    private static bool IsTailCall(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(node => IsPlaceholder(node, out _, out _, out var tailCall) && tailCall);

    private static SemanticExpression Fill(
        SemanticExpression expression,
        IReadOnlyDictionary<long, OutgoingCell> cells,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? incoming,
        Func<OutgoingCell, long, bool>? unchanged,
        (SemanticBlock Block, int Index, IReadOnlyDictionary<int, SemanticExpression> Definitions, IReadOnlyDictionary<int, SemanticBlock> Previous) site,
        ref int folded)
    {
        if (!IsPlaceholder(expression, out var offset, out var size, out var tailCall)
            || (ValueAt(expression.Type, offset, size, cells, lookup, lookup as IAbiLayoutClassifier, expression.Evidence)
                ?? (tailCall ? PassedThrough(expression.Type, offset, size, cells, incoming, unchanged) : null)
                ?? ValueAt(
                    expression.Type,
                    offset,
                    size,
                    cells,
                    lookup,
                    lookup as IAbiLayoutClassifier,
                    expression.Evidence,
                    (cell, delta, element) => WideReadLane(site.Block, site.Index, site.Definitions, site.Previous, cell, delta, element, expression.Evidence, lookup, element == size ? expression.Type : null))
                // 出参区里找不到写：被调方不读这一段时传什么都一样（链接时把调用前那次写一起删了）。
                ?? UnreadDefault(expression)) is not { } value)
        {
            return expression;
        }

        folded++;
        return value;
    }

    /// <summary>
    /// 「这一格写回去的是本方法入参区同一位置原来的值」：值（顺着单定义局部）是一次读入口 sp + 同一位移、同样宽的读，读在入口块里，
    /// 读之前入口块里没有往入口 sp 以上写过（转发方法先把栈传实参读进寄存器、再原样写回，PedSync.SendInput）。
    /// </summary>
    private static Func<OutgoingCell, long, bool> IncomingReads(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var entry = method.Blocks.FirstOrDefault(block => block.Id == method.EntryBlockId);
        var reads = new Dictionary<int, (long Offset, int Width)>();
        if (entry is not null)
        {
            for (var index = 0; index < entry.Statements.Length; index++)
            {
                var statement = entry.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic store
                    && FrameStart(store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? store.Arguments[^2..] : store.Arguments[^1..], definitions) is >= 0)
                {
                    break;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: > 0 and var width } load
                    }
                    && FrameStart(load.Arguments, definitions) is >= 0 and var at)
                {
                    reads[local.Id] = (at, width);
                }
            }
        }

        return (cell, offset) => cell.Value is SemanticExpression.Local { Id: var id }
            && reads.TryGetValue(id, out var read)
            && read.Offset == offset
            && read.Width == cell.Width;
    }

    /// <summary>访存地址落在栈帧上时相对入口 sp 的位移。</summary>
    private static long? FrameStart(IEnumerable<SemanticExpression> parts, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var address = AddressForm.Zero;
        foreach (var part in parts)
        {
            address = address.Plus(AddressForm.Of(part, definitions));
        }

        return address.IsFrame ? address.Constant : null;
    }

    /// <summary>
    /// 尾调用把本方法自己经栈收到的实参原样转交（sanandreas PedSync.SendInput → CmdSendingInput，签名相同）：出参区就是本方法的入参区，
    /// 那一段没被写过、本方法在同一位移上有同类型的栈传形参时，实参就是那个形参。
    /// </summary>
    private static SemanticExpression? PassedThrough(
        TypeConstraint declared,
        int offset,
        int size,
        IReadOnlyDictionary<long, OutgoingCell> cells,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? incoming,
        Func<OutgoingCell, long, bool>? unchanged)
    {
        if (incoming is null
            || !incoming.TryGetValue(offset, out var parameter)
            || cells.Any(cell => cell.Key < offset + Math.Max(size, 1)
                && offset < cell.Key + cell.Value.Width
                && !(unchanged is not null && cell.Key >= offset && cell.Key + cell.Value.Width <= offset + size && unchanged(cell.Value, cell.Key))))
        {
            return null;
        }

        return (parameter.Type, declared) switch
        {
            (TypeConstraint.ManagedValue { Type: var have }, TypeConstraint.ManagedValue { Type: var want }) when TypeKey.SameDefinition(have, want) => parameter,
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => parameter,
            (TypeConstraint.Integer { Width: var have }, TypeConstraint.Integer { Width: var want }) when have == want => parameter,
            (TypeConstraint.Float { Width: var have }, TypeConstraint.Float { Width: var want }) when have == want => parameter,
            _ => null
        };
    }

    /// <summary>
    /// 出参区偏移 <paramref name="offset"/> 上的实参：≤ 8 字节的形参占一格（写宽要盖住形参）；
    /// 寄存器放不下的 HFA（Vector3 / Quaternion…）整颗落在栈上，按元素宽逐格是各分量；
    /// 9–16 字节的结构体连续占两格，已经是整颗值就直接用，否则按字段布局把两格拼回去。
    /// </summary>
    internal static SemanticExpression? ValueAt(
        TypeConstraint declared,
        int offset,
        int size,
        IReadOnlyDictionary<long, OutgoingCell> cells,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        Func<OutgoingCell, long, int, SemanticExpression?>? wideLane = null)
    {
        if (declared is TypeConstraint.ManagedValue { Type: var aggregateType }
            && abi?.Classify(declared) is { IsHomogeneousFloatingAggregate: true } hfa)
        {
            // 整颗被全零的写盖住（<c>movi v16.2d, #0; stp q16, q16, [sp]</c>，MMSpringVector4Event.Trigger 的几个默认 Vector4）：
            // 不管怎么分 lane 都是 default。
            if (CoveredByZeros(cells, offset, size))
            {
                return new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence);
            }

            var element = hfa.HomogeneousElementKind switch
            {
                Disassembly.Aapcs64TypeKind.Float16 => 2,
                Disassembly.Aapcs64TypeKind.Float32 => 4,
                Disassembly.Aapcs64TypeKind.Float64 or Disassembly.Aapcs64TypeKind.Vector64 => 8,
                Disassembly.Aapcs64TypeKind.Vector128 => 16,
                _ => 4
            };
            // 第一格是整颗值类型的局部，后面几格还各写了各的（`str s0, [sp]; stp s1, s2, [sp, #4]`，s0 的一路是整颗 HFA 的首 lane）：那是分量，不是整颗。
            if (cells.TryGetValue(offset, out var whole)
                && whole.Value.Type is TypeConstraint.ManagedValue { Type: var wholeType }
                && TypeKey.SameDefinition(wholeType, aggregateType)
                && !(whole.Width == element && cells.ContainsKey(offset + element)))
            {
                return whole.Value;
            }

            var lanes = new SemanticExpression[hfa.HomogeneousElementCount];
            for (var lane = 0; lane < lanes.Length; lane++)
            {
                if (cells.TryGetValue(offset + lane * element, out var part) && part.Width == element)
                {
                    lanes[lane] = part.Value;
                    continue;
                }

                if ((ConstantLane(cells, offset + lane * element, element, evidence)
                    ?? (wideLane is null ? null : InsideWiderCell(cells, offset + lane * element, element, wideLane))) is not { } inside)
                {
                    return null;
                }

                lanes[lane] = inside;
            }

            return HfaValuePacking.Create(declared, lanes, evidence);
        }

        if (!cells.TryGetValue(offset, out var cell))
        {
            // 落在一次更宽的写中间（一条 stur q0 / stp q0, q1 写两格）：那次写的是常量 0 时，这一格也是 0；
            // 写的是更宽的字段读 / 向量读（`ldr q0, [statics, #off]; stp q0, q1, [sp]` 一次搬两个相邻引用）时，按位移切出对应子格。
            foreach (var (start, wide) in cells)
            {
                if (start < offset
                    && offset + Math.Max(size, 1) <= start + wide.Width
                    && wide.Value is SemanticExpression.Constant zero
                    && SemanticConstants.TryInt64(zero, out var bits)
                    && bits == 0)
                {
                    return Typed(zero, declared);
                }
            }

            if (size <= 8)
            {
                var element = Math.Min(size, ValueBytes(declared, lookup) ?? size);
                if (element > 0
                    && (WideFieldLane(offset, element, cells, lookup, evidence)
                        ?? (wideLane is null ? null : InsideWiderCell(cells, offset, element, wideLane))) is { } inside)
                {
                    return Typed(inside, declared);
                }
            }

            return null;
        }

        // 不足 8 字节的整数 / 浮点实参只占 8 字节栈槽的低位（AAPCS64 C.16），clang 只写值本身那几个字节（`strb wzr, [sp, #0x48]` 是一个 bool），
        // 被调方也只按声明的宽度读：要盖住的是值的宽度，不是槽宽（cd MMF_ScaleShake 调 OnMMScaleShakeEvent 的 useRangeFalloff 等十来个栈上 bool）。
        if (size <= 8)
        {
            var element = Math.Min(size, ValueBytes(declared, lookup) ?? size);
            // 16 字节宽写（`ldr q; stp q, q, [sp]`）同时覆盖两个 8 字节实参槽：起点槽取低半 lane（已折叠成宽字段的就是该字段本身；
            // 还是局部时交给带定义的 wideLane 解出首字段或带宽度标注的 lane 0，不直接交出整颗 16 字节向量）。
            if (cell.Width > 8 && !IsZero(cell.Value))
            {
                if (WideFieldAt(cell.Value, 0, element, lookup, evidence) is { } directLow)
                {
                    return Typed(directLow, declared);
                }

                if (wideLane is not null)
                {
                    return wideLane(cell, 0, element) is { } low ? Typed(low, declared) : null;
                }

                if (cell.Value is SemanticExpression.Local { PreferredName: ['v', >= '0' and <= '9', ..] })
                {
                    return null;
                }
            }

            return cell.Width >= element ? Typed(cell.Value, declared) : null;
        }

        if (declared is not TypeConstraint.ManagedValue { Type: var valueType } managed || size > 16)
        {
            return null;
        }

        if (cell.Value.Type is TypeConstraint.ManagedValue { Type: var carried } && TypeKey.SameDefinition(carried, valueType))
        {
            return cell.Value;
        }

        // 全零的格子（`stp xzr, xzr, [sp]`）：不管字段怎么跨字，都是 default。
        if (IsZero(cell.Value)
            && (cell.Width >= size || cell.Width == 8 && cells.TryGetValue(offset + 8, out var upper) && upper.Width >= size - 8 && IsZero(upper.Value)))
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence);
        }

        // 1) 单条 16 字节 SIMD 写（`str q0, [sp, #off]` 搬 Decimal/Guid/ReadOnlySpan<T>/RectInt）：按 2×8B 寄存器字切出高低字再打包。
        if (cell.Width == 16)
        {
            var lowWord = wideLane?.Invoke(cell, 0, 8)
                ?? new SemanticExpression.RuntimeIntrinsic("load.compound_part", [cell.Value, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)], new TypeConstraint.Integer(64, Signedness.Unsigned, evidence), evidence) { AccessWidth = 8 };
            var highWord = wideLane?.Invoke(cell, 8, 8)
                ?? new SemanticExpression.RuntimeIntrinsic("load.compound_part", [cell.Value, new SemanticExpression.Constant(1L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)], new TypeConstraint.Integer(64, Signedness.Unsigned, evidence), evidence) { AccessWidth = 8 };
            return (lookup is null ? null : IntegerAggregateArgumentPacking.TryPack(managed, size, lowWord, highWord, lookup, evidence))
                ?? RegisterLanes.InsertLane(
                    RegisterLanes.InsertLane(new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence), 0, lowWord, evidence),
                    1,
                    highWord,
                    evidence);
        }

        // 2) 组合低 8B 与高 4..8B（支持 8B+8B、8B+4B 如 Vector3Int/Nullable<Vector2>、以及 4B+4B+4B(/+4B) 如 stp w + str w）：
        var lowExpr = cell.Width == 8
            ? cell.Value
            : cell.Width == 4 && cells.TryGetValue(offset + 4, out var lowHigh4) && lowHigh4.Width == 4
                ? PackTwoWords(cell.Value, lowHigh4.Value, evidence)
                : null;
        SemanticExpression? highExpr = null;
        if (cells.TryGetValue(offset + 8, out var highCell))
        {
            if (highCell.Width == 8)
            {
                highExpr = highCell.Value;
            }
            else if (highCell.Width == 4)
            {
                highExpr = size <= 12
                    ? highCell.Value
                    : cells.TryGetValue(offset + 12, out var highHigh4) && highHigh4.Width == 4
                        ? PackTwoWords(highCell.Value, highHigh4.Value, evidence)
                        : null;
            }
        }

        if (lowExpr is null || highExpr is null)
        {
            return null;
        }

        // 拼不成字段的（`Nullable<Vector3>` 的两颗寄存器字）和走 x6:x7 的同一颗值一样记成两条 lane，字段折叠按偏移拆回去。
        return (lookup is null ? null : IntegerAggregateArgumentPacking.TryPack(managed, size, lowExpr, highExpr, lookup, evidence))
            ?? RegisterLanes.InsertLane(
                RegisterLanes.InsertLane(new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence), 0, lowExpr, evidence),
                1,
                highExpr,
                evidence);
    }

    private static SemanticExpression PackTwoWords(SemanticExpression low32, SemanticExpression high32, EvidenceSet evidence)
    {
        var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        var u64 = new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
        var lo = new SemanticExpression.Unary("zero_extend", new SemanticExpression.Unary("cast", low32, u32, evidence), u64, evidence);
        var hi = new SemanticExpression.Unary("zero_extend", new SemanticExpression.Unary("cast", high32, u32, evidence), u64, evidence);
        var shifted = new SemanticExpression.Binary("<<", hi, new SemanticExpression.Constant(32L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence), u64, evidence);
        return new SemanticExpression.Binary("|", lo, shifted, u64, evidence);
    }

    private static bool IsZero(SemanticExpression value) => SemanticConstants.TryInt64(value, out var bits) && bits == 0;

    /// <summary>实参的值宽：整数 / 枚举按位宽（bool 一个字节），浮点按位宽，引用 / 指针 8 字节，值类型（常建成值类型的枚举、小结构体）按未装箱体积；量不出为空。</summary>
    private static int? ValueBytes(TypeConstraint declared, IInstanceFieldLookup? lookup) =>
        declared switch
        {
            TypeConstraint.ManagedValue { Type: var valueType } => lookup?.UnboxedInstanceSize(valueType),
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            _ => null
        };

    /// <summary>[offset, offset + size) 一路都落在写常量 0 的格子里（一格或相接的几格）。</summary>
    private static bool CoveredByZeros(IReadOnlyDictionary<long, OutgoingCell> cells, long offset, int size)
    {
        var at = offset;
        while (at < offset + size)
        {
            var reached = at;
            foreach (var (start, cell) in cells)
            {
                if (start <= at && at < start + cell.Width && IsZero(cell.Value))
                {
                    reached = Math.Max(reached, start + cell.Width);
                }
            }

            if (reached == at)
            {
                return false;
            }

            at = reached;
        }

        return size > 0;
    }

    private static SemanticExpression? InsideWiderCell(
        IReadOnlyDictionary<long, OutgoingCell> cells,
        long lane,
        int element,
        Func<OutgoingCell, long, int, SemanticExpression?> wideLane)
    {
        foreach (var (start, cell) in cells)
        {
            if (start <= lane && lane + element <= start + cell.Width && cell.Width > element)
            {
                return wideLane(cell, lane - start, element);
            }
        }

        return null;
    }

    /// <summary>
    /// HFA 的一个分量落在一次更宽的写里，写的是一次更宽的读（<c>ldr x9, [x8, #4]; stur x9, [sp, #4]</c>：clang 把 y、z 两个 float 当 8 字节一起抄）：
    /// 这个分量就是那次读的同位移处。读在这次调用的同一块里，之间只有局部赋值和帧上的写时，直接读那一格；其余情况（读和调用之间可能改过内存）留占位。
    /// </summary>
    private static SemanticExpression? WideFieldLane(
        long offset,
        int element,
        IReadOnlyDictionary<long, OutgoingCell> cells,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence)
    {
        foreach (var (start, cell) in cells)
        {
            if (start <= offset
                && offset + element <= start + cell.Width
                && cell.Width > element
                && WideFieldAt(cell.Value, offset - start, element, lookup, evidence) is { } member)
            {
                return member;
            }
        }

        return null;
    }

    /// <summary>
    /// 宽写（`ldr q` 一次读两个相邻静态/实例字段再 `str q`/`stp q, q` 进出参区）的偏移 <paramref name="delta"/> 处：
    /// 依据 <see cref="WideAccessEvidence"/> 直接按元数据布局解析出对应静态或实例字段。
    /// </summary>
    private static SemanticExpression? WideFieldAt(
        SemanticExpression source,
        long delta,
        int element,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence)
    {
        if (source is not SemanticExpression.Field wideField
            || WideAccessEvidence.Read(wideField.Evidence) is not { } wideRead
            || delta < 0
            || delta + element > wideRead.Width)
        {
            return null;
        }

        if (delta == 0)
        {
            return wideField;
        }

        if (wideField.IsStatic)
        {
            return lookup is IStaticFieldLookup statics
                && statics.FindStaticField(wideField.Key.DeclaringType, wideRead.Offset + delta) is { } staticMember
                    ? new SemanticExpression.Field(staticMember.Key, null, true, staticMember.Type, evidence)
                    : null;
        }

        return wideField.Receiver is { } receiver
            && lookup?.FindInstanceField(wideField.Key.DeclaringType, wideRead.Offset + delta) is { } instanceMember
                ? new SemanticExpression.Field(instanceMember.Key, receiver, false, instanceMember.Type, evidence)
                : null;
    }

    internal static SemanticExpression? WideReadLane(
        SemanticBlock block,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticBlock> previous,
        OutgoingCell cell,
        long delta,
        int element,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null,
        TypeConstraint? declared = null)
    {
        var source = SemanticDefinitions.Deref(cell.Value, definitions);
        if (IsZero(source))
        {
            return declared is not null ? Typed(source, declared) : source;
        }

        if (WideFieldAt(source, delta, element, lookup, evidence) is { } wideField)
        {
            return wideField;
        }

        if (cell.Value is not SemanticExpression.Local wide)
        {
            return null;
        }

        var laneType = declared ?? new TypeConstraint.Float(element * 8, evidence);
        // 这个分量就是寄存器的那条 lane，与它怎么读来的无关：写的是 v 寄存器（`str d7, [sp]`，一颗 Vector2 连着写进 Vector3 的 x、y；
        // 或 `ldr q0, [statics, #off]; stp q0, q1, [sp]` 连着写两个相邻引用），或者通用寄存器里读来的两个 float
        // （`ldr x20, [x19, #k]` 早早读进来、隔着几次调用 `stur x20, [sp, #4]` 写成 Color 的 g、b）。
        // 通用寄存器先找同块里那次读、中间没写过内存时直接读那一格（字段写得出名字）；找不到才按 lane 取，
        // 由后面按定义处快照解 lane 读认回字段——不能在调用点重读那块内存，中间的调用可能改过它。
        SemanticExpression? Lane() =>
            delta % element == 0
                ? new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [wide, new SemanticExpression.Constant(delta / element, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
                    laneType,
                    evidence)
                {
                    AccessWidth = element
                }
                : null;
        if (wide.PreferredName is ['v', >= '0' and <= '9', ..])
        {
            return Lane();
        }

        return ReadAgain() ?? (cell.Width == 8 && element == 4 ? Lane() : null);

        SemanticExpression? ReadAgain()
        {
        // 调用常被异常区边界切到下一块，读在上一块：顺着唯一前驱接着往上看。
        var seen = new HashSet<int>();
        for (SemanticBlock? current = block; current is not null && seen.Add(current.Id); current = previous.GetValueOrDefault(current.Id))
        {
            for (var at = (ReferenceEquals(current, block) ? index : current.Statements.Length) - 1; at >= 0; at--)
            {
                switch (current.Statements[at])
                {
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis, .. var rest] }
                    } when target.Id == wide.Id:
                        var position = rest is [var offset] && SemanticConstants.TryInt64(offset, out var known) ? known : rest.Length == 0 ? 0 : (long?)null;
                        return position is { } start
                            ? new SemanticExpression.RuntimeIntrinsic(
                                "load.unknown",
                                [basis, new SemanticExpression.Constant(start + delta, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence)],
                                laneType,
                                evidence)
                            {
                                AccessWidth = element
                            }
                            : null;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target } when target.Id == wide.Id:
                        return null;
                    case SemanticStatement.Branch:
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } when AsyncStateMachineGraph.IsSideEffectFree(value):
                    case SemanticStatement.StoreIntrinsic { Arguments: var arguments } store
                        when AsyncAwaitPlan.StoreDestinationIndex(store) is { } destination && FrameStart([arguments[destination]], definitions) is not null:
                        continue;
                    default:
                        return null;
                }
            }
        }

        return null;
        }
    }

    /// <summary>只有一个前驱、前驱以无条件跳转进来的块 → 那个前驱。</summary>
    internal static Dictionary<int, SemanticBlock> UniquePredecessors(SemanticMethod method)
    {
        var incoming = new Dictionary<int, List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!incoming.TryGetValue(successor, out var list))
                {
                    incoming[successor] = list = [];
                }

                list.Add(block);
            }
        }

        return incoming
            .Where(pair => pair.Value is [{ Statements: [.., SemanticStatement.Branch] }])
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
    }

    /// <summary>
    /// HFA 的一个分量落在一次更宽的常量写里（<c>Color.white</c>：<c>mov x8, #0x3f8000003f800000; stp x8, x8, [sp]</c>，
    /// 一格 8 字节装两个 1f）：按小端取出那几个字节，当浮点位型读。写的不是常量时为空。
    /// </summary>
    private static SemanticExpression? ConstantLane(IReadOnlyDictionary<long, OutgoingCell> cells, long lane, int element, EvidenceSet evidence)
    {
        foreach (var (start, cell) in cells)
        {
            // 宽于 8 字节的常量只记得低 64 位，高半怎么来的说不清；值是 0 时（<c>movi v.2d, #0</c>）哪一段都是 0。
            if (start > lane
                || lane + element > start + cell.Width
                || cell.Value is not SemanticExpression.Constant constant
                || !SemanticConstants.TryInt64(constant, out var bits)
                || cell.Width > 8 && bits != 0)
            {
                continue;
            }

            var shifted = (ulong)bits >> (int)((lane - start) * 8);
            return element == 8
                ? new SemanticExpression.Constant(BitConverter.UInt64BitsToDouble(shifted), new TypeConstraint.Float(64, evidence), evidence)
                : new SemanticExpression.Constant(BitConverter.UInt32BitsToSingle((uint)shifted), new TypeConstraint.Float(32, evidence), evidence);
        }

        return null;
    }

    /// <summary>
    /// 写进出参区的整数常量按形参的声明类型落：引用类型的 0 是 <c>null</c>、bool / 枚举 / 字符按各自写（与寄存器实参一致）。
    /// 浮点形参、值类型形参的位模式不在这里改。
    /// </summary>
    private static SemanticExpression Typed(SemanticExpression value, TypeConstraint declared) =>
        value is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown } constant
        && declared is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer
        && (declared is not TypeConstraint.ManagedReference || SemanticConstants.TryInt64(constant, out var bits) && bits == 0)
            ? constant with { Type = declared }
            : value;

    /// <summary>语句里的调用次数（不算 lambda 体里的：那是另一个方法的调用）。</summary>
    internal static int CallsIn(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement).Sum(CallsIn);

    private static int CallsIn(SemanticExpression expression) =>
        expression is SemanticExpression.Lambda
            ? 0
            : (IsCall(expression) ? 1 : 0) + SemanticExpressionWalk.Children(expression).Sum(CallsIn);

    private static bool IsCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        || expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal);
}

/// <summary>
/// 出参区的逐格到达定义。坐标是相对入口 sp 的帧偏移（<see cref="AddressForm"/> 的常数）；每格按写的起点记
/// 最后写进去的那颗值和写宽，新的写盖住旧格的任何一个字节，旧格就作废。
/// 可能带栈传实参的调用之后整片作废（AAPCS64 允许被调方改写自己的入参区）；地址不是「入口 sp + 常数」的帧上写、
/// 往帧上的 memcpy / memset 也让整片作废。汇合处各前驱写的是同一颗值才留下（必经分析：取交）；
/// 没有已知前驱的块（异常落地点、跳表目标）入口没有事实。
/// </summary>
internal sealed class OutgoingArea
{
    private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
    private readonly Dictionary<int, Dictionary<long, OutgoingCell>> _entry = [];

    /// <summary>不动点在预算内没求出来（整片事实作废）。</summary>
    private bool _diverged;

    public OutgoingArea(SemanticMethod method)
    {
        Method = method;
        _definitions = SemanticDefinitions.Collect(method);
        BodySp = FramePointerAddressFolding.BodyStackPointer(_definitions);
        Solve();
    }

    public SemanticMethod Method { get; }

    internal IReadOnlyDictionary<int, SemanticExpression> Definitions => _definitions;

    /// <summary>帧里调用时的 sp（相对入口 sp）：方法体的 sp。尾调用时是入口 sp（0）。</summary>
    public long? BodySp { get; }

    /// <summary>
    /// <paramref name="block"/> 第 <paramref name="index"/> 条（恰好一次调用）执行前出参区里的值，键是相对调用时 sp 的偏移。
    /// 语句里不止一次调用时说不清哪片出参区属于哪次调用，不给。<paramref name="cache"/> 按方法实例复用分析。
    /// </summary>
    public static IReadOnlyDictionary<long, OutgoingCell>? CellsBefore(
        SemanticMethod method,
        SemanticBlock block,
        int index,
        ref OutgoingArea? cache,
        out string why,
        bool tailCall = false)
    {
        if (index < 0 || index >= block.Statements.Length || StackArgumentBinding.CallsIn(block.Statements[index]) != 1)
        {
            why = $"块 {block.Id} 第 {index} 条不是恰好一次调用";
            return null;
        }

        if (!ReferenceEquals(cache?.Method, method))
        {
            cache = new OutgoingArea(method);
        }

        if (StackArgumentBinding.CallStackPointer(tailCall, cache!.BodySp) is not { } sp)
        {
            why = "方法里没有认出开槽根";
            return null;
        }

        var cells = cache.Before(block, index);
        var relative = new Dictionary<long, OutgoingCell>();
        foreach (var (offset, cell) in cells)
        {
            if (offset >= sp)
            {
                relative[offset - sp] = cell;
            }
        }

        why = $"sp={sp}{(tailCall ? "（尾调用）" : string.Empty)}，调用前出参区有 {relative.Count} 格"
            + (cache._entry.ContainsKey(block.Id)
                ? string.Empty
                : cache._diverged
                    ? $"（分析在预算内不收敛（{cache.Method.Blocks.Count} 块），只算本块里的写）"
                    : $"（块 {block.Id} 入口没有事实（没有已知前驱 / 异常落地点），只算本块里的写）");
        return relative.Count == 0 ? null : relative;
    }

    /// <summary>
    /// 经指定前驱 <paramref name="predecessor"/> 进入 <paramref name="block"/> 第 <paramref name="index"/> 条调用时的出参区状态：
    /// 供尾合并调用块按每条前驱分别解析栈实参并物化 φ 局部。
    /// </summary>
    public IReadOnlyDictionary<long, OutgoingCell>? CellsBeforeFromPredecessor(
        SemanticBlock predecessor,
        SemanticBlock block,
        int index,
        bool tailCall = false)
    {
        if (!_entry.TryGetValue(predecessor.Id, out var predEntry)
            || StackArgumentBinding.CallStackPointer(tailCall, BodySp) is not { } sp)
        {
            return null;
        }

        var state = new Dictionary<long, OutgoingCell>(predEntry);
        foreach (var statement in predecessor.Statements)
        {
            Transfer(statement, state);
        }

        for (var position = 0; position < index && position < block.Statements.Length; position++)
        {
            Transfer(block.Statements[position], state);
        }

        var relative = new Dictionary<long, OutgoingCell>();
        foreach (var (offset, cell) in state)
        {
            if (offset >= sp)
            {
                relative[offset - sp] = cell;
            }
        }

        return relative.Count == 0 ? null : relative;
    }

    private Dictionary<long, OutgoingCell> Before(SemanticBlock block, int index)
    {
        // 入口没有事实（落地点、不收敛、走不到）只说明前驱写的那些不可信；本块里调用之前的写照样是确定的
        // （StartAnimation：接口派发的慢路径块里 `stp easingCurve, mi, [sp]` 紧挨着 blr）。
        var state = _entry.TryGetValue(block.Id, out var entry)
            ? new Dictionary<long, OutgoingCell>(entry)
            : [];
        for (var position = 0; position < index && position < block.Statements.Length; position++)
        {
            Transfer(block.Statements[position], state);
        }

        return state;
    }

    private void Solve()
    {
        var blocks = Method.Blocks.ToDictionary(block => block.Id);
        if (!blocks.ContainsKey(Method.EntryBlockId))
        {
            return;
        }

        var cfg = SemanticCfg.Build(Method);
        _entry[Method.EntryBlockId] = [];
        var pending = new Queue<int>([Method.EntryBlockId]);
        var queued = new HashSet<int> { Method.EntryBlockId };
        var budget = blocks.Count * 32 + 32;
        while (pending.Count > 0)
        {
            if (--budget < 0)
            {
                // 不收敛：没有事实比错事实好。
                _entry.Clear();
                _diverged = true;
                return;
            }

            var id = pending.Dequeue();
            queued.Remove(id);
            var state = new Dictionary<long, OutgoingCell>(_entry[id]);
            foreach (var statement in blocks[id].Statements)
            {
                Transfer(statement, state);
            }

            foreach (var successor in cfg.SuccessorsOf(id, includeExceptions: false).Distinct())
            {
                if (!blocks.ContainsKey(successor))
                {
                    continue;
                }

                if (_entry.TryGetValue(successor, out var existing))
                {
                    if (!Meet(existing, state))
                    {
                        continue;
                    }
                }
                else
                {
                    _entry[successor] = new Dictionary<long, OutgoingCell>(state);
                }

                if (queued.Add(successor))
                {
                    pending.Enqueue(successor);
                }
            }

            // 异常边可在块内任意语句处抛入，出参区在异常处理器入口不可信，必须以空集做交汇。
            foreach (var exSuccessor in blocks[id].ExceptionSuccessors.Distinct())
            {
                if (!blocks.ContainsKey(exSuccessor))
                {
                    continue;
                }

                if (_entry.TryGetValue(exSuccessor, out var existing))
                {
                    if (existing.Count == 0)
                    {
                        continue;
                    }

                    existing.Clear();
                }
                else
                {
                    _entry[exSuccessor] = [];
                }

                if (queued.Add(exSuccessor))
                {
                    pending.Enqueue(exSuccessor);
                }
            }
        }
    }

    /// <summary><paramref name="existing"/> ∩= <paramref name="incoming"/>；变了返回真。</summary>
    private static bool Meet(Dictionary<long, OutgoingCell> existing, Dictionary<long, OutgoingCell> incoming)
    {
        var changed = false;
        foreach (var (offset, cell) in existing.ToArray())
        {
            if (!incoming.TryGetValue(offset, out var other)
                || other.Width != cell.Width
                || !ReferenceEquals(other.Value, cell.Value) && !SemanticDefinitions.StructurallyEqual(other.Value, cell.Value))
            {
                existing.Remove(offset);
                changed = true;
            }
        }

        return changed;
    }

    private void Transfer(SemanticStatement statement, Dictionary<long, OutgoingCell> state)
    {
        if (state.Count > 0 && SemanticExpressionWalk.Roots(statement).Any(ClobbersOutgoingArea))
        {
            state.Clear();
        }
        else if (state.Count > 0)
        {
            var isFrameStore = statement is SemanticStatement.StoreIntrinsic s
                && s.Arguments.Length >= 2
                && TryFrameStoreAddress(s, out _);
            InvalidateMutatedCells(statement, state, isFrameStore);
        }

        if (statement is not SemanticStatement.StoreIntrinsic store || store.Arguments.Length < 2)
        {
            return;
        }

        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var address = AddressForm.Zero;
        foreach (var part in store.Arguments[^addressCount..])
        {
            address = address.Plus(AddressForm.Of(part, _definitions));
        }

        if (!address.IsFrame)
        {
            if (address.Terms.ContainsKey(AddressForm.FrameAtom))
            {
                state.Clear();
            }

            return;
        }

        var values = store.Arguments[..^addressCount];
        var lane = store.Name is "store.unknown" or "store.compound"
            && store.AccessWidth > 0
            && values.Length > 0
            && store.AccessWidth % values.Length == 0
                ? store.AccessWidth / values.Length
                : 0;
        if (lane == 0)
        {
            state.Clear();
            return;
        }

        var start = address.Constant;
        foreach (var offset in state.Keys.ToArray())
        {
            if (offset < start + store.AccessWidth && start < offset + state[offset].Width)
            {
                state.Remove(offset);
            }
        }

        for (var position = 0; position < values.Length; position++)
        {
            state[start + position * lane] = new OutgoingCell(values[position], lane);
        }
    }

    private bool TryFrameStoreAddress(SemanticStatement.StoreIntrinsic store, out long start)
    {
        start = 0;
        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var address = AddressForm.Zero;
        foreach (var part in store.Arguments[^addressCount..])
        {
            address = address.Plus(AddressForm.Of(part, _definitions));
        }

        if (!address.IsFrame)
        {
            return false;
        }

        start = address.Constant;
        return true;
    }

    /// <summary>
    /// 写入出参槽后若语句改写了槽值所依赖的局部、形参或内存（如 <c>str w20, [sp]; add w20, w20, #1; bl Foo</c>），
    /// 必须令对应出参槽缓存失效，防止后续调用绑定到自增后的新值。
    /// 向出参区其他常量偏移写入的兄弟 <c>StoreIntrinsic</c> 不会改写堆内存，由上方区间重叠逻辑精确失效。
    /// </summary>
    internal static void InvalidateMutatedCells(
        SemanticStatement statement,
        Dictionary<long, OutgoingCell> state,
        bool isKnownFrameStore)
    {
        var mutatesMemory = statement is SemanticStatement.MemoryFence
            || (statement is SemanticStatement.StoreIntrinsic && !isKnownFrameStore)
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter }
            || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
            || statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } }
            || SemanticExpressionWalk.All(statement).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });
        var writtenLocal = statement is SemanticStatement.Assign { Target: SemanticExpression.Local l } ? (int?)l.Id : null;
        var writtenParam = statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter p } ? (int?)p.Index : null;
        HashSet<int>? byRefLocals = null;
        HashSet<int>? byRefParams = null;

        void MarkValueRoot(SemanticExpression? expr)
        {
            while (expr is SemanticExpression.Field { Receiver: { } inner })
            {
                expr = inner;
            }

            if (expr is SemanticExpression.Local { Type: TypeConstraint.ManagedValue or TypeConstraint.Unknown } rootLocal)
            {
                (byRefLocals ??= []).Add(rootLocal.Id);
            }
            else if (expr is SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } rootParam)
            {
                (byRefParams ??= []).Add(rootParam.Index);
            }
        }

        // 结构体字段就地写（`v.x = 99`）会改写值类型根变量 `v`。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field targetField })
        {
            MarkValueRoot(targetField.Receiver);
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.AddressOf { Target: var addrTarget })
            {
                if (addrTarget is SemanticExpression.Local addrLocal)
                {
                    (byRefLocals ??= []).Add(addrLocal.Id);
                }
                else if (addrTarget is SemanticExpression.Parameter addrParam)
                {
                    (byRefParams ??= []).Add(addrParam.Index);
                }
                else if (addrTarget is SemanticExpression.Field addrField)
                {
                    MarkValueRoot(addrField.Receiver);
                }
            }
            else if (node is SemanticExpression.Call call)
            {
                if (call.Receiver is { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef })
                {
                    MarkValueRoot(call.Receiver);
                }

                if (!call.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is not TypeConstraint.ManagedByRef)
                        {
                            continue;
                        }

                        if (call.Arguments[i] is SemanticExpression.Local refLocal)
                        {
                            (byRefLocals ??= []).Add(refLocal.Id);
                        }
                        else if (call.Arguments[i] is SemanticExpression.Parameter refParam)
                        {
                            (byRefParams ??= []).Add(refParam.Index);
                        }
                        else if (call.Arguments[i] is SemanticExpression.Field refField)
                        {
                            MarkValueRoot(refField.Receiver);
                        }
                    }
                }
            }
            else if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
            {
                for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                {
                    if (created.ParameterTypes[i] is not TypeConstraint.ManagedByRef)
                    {
                        continue;
                    }

                    if (created.Arguments[i] is SemanticExpression.Local refLocal)
                    {
                        (byRefLocals ??= []).Add(refLocal.Id);
                    }
                    else if (created.Arguments[i] is SemanticExpression.Parameter refParam)
                    {
                        (byRefParams ??= []).Add(refParam.Index);
                    }
                    else if (created.Arguments[i] is SemanticExpression.Field refField)
                    {
                        MarkValueRoot(refField.Receiver);
                    }
                }
            }
        }

        if (!mutatesMemory && writtenLocal is null && writtenParam is null && byRefLocals is null && byRefParams is null)
        {
            return;
        }

        foreach (var offset in state.Keys.ToArray())
        {
            var value = state[offset].Value;
            foreach (var node in SemanticExpressionWalk.All(value))
            {
                var invalidated = node switch
                {
                    SemanticExpression.Local local =>
                        local.Id == writtenLocal || (byRefLocals is not null && byRefLocals.Contains(local.Id)),
                    SemanticExpression.Parameter param =>
                        param.Index == writtenParam || (byRefParams is not null && byRefParams.Contains(param.Index)),
                    SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference => mutatesMemory,
                    SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] } => mutatesMemory,
                    _ => false
                };
                if (invalidated)
                {
                    state.Remove(offset);
                    break;
                }
            }
        }
    }

    /// <summary>
    /// 调用之后出参区不再可信：可能带栈传实参的调用（被调方可以改写自己的入参区），形参或 HFA/结构体寄存器占用溢出到栈的具名调用，
    /// 以及往帧上 memcpy / memset 的 C 调用（目的地址在帧上就可能盖到出参区）。lambda 体不算（另一个方法）。
    /// </summary>
    private bool ClobbersOutgoingArea(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Lambda)
        {
            return false;
        }

        var clobbers = expression switch
        {
            SemanticExpression.Call call => FrameCopyPropagation.MayReadStackArguments(call)
                || CallMaySpillArgsToStack(call),
            SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset", Arguments: [var destination, ..] } =>
                AddressForm.Of(destination, _definitions).Terms.ContainsKey(AddressForm.FrameAtom),
            _ => FrameCopyPropagation.MayReadStackArguments(expression)
        };
        return clobbers || SemanticExpressionWalk.Children(expression).Any(ClobbersOutgoingArea);
    }

    private static bool CallMaySpillArgsToStack(SemanticExpression.Call call)
    {
        var gp = (call.Receiver is not null ? 1 : 0) + 1; // +1 for hidden MethodInfo*
        var fp = 0;
        var count = !call.ParameterTypes.IsDefault ? call.ParameterTypes.Length : call.Arguments.Length;
        for (var i = 0; i < count; i++)
        {
            var type = !call.ParameterTypes.IsDefault && i < call.ParameterTypes.Length
                ? call.ParameterTypes[i]
                : (i < call.Arguments.Length ? call.Arguments[i].Type : null);
            switch (type)
            {
                case TypeConstraint.Float:
                    fp++;
                    break;
                case TypeConstraint.ManagedValue:
                    // 保守计入 AAPCS64 HFA（最多 4 个浮点寄存器）或 16B 聚合（最多 2 个通用寄存器）溢出。
                    gp += 2;
                    fp += 4;
                    break;
                default:
                    gp++;
                    break;
            }
        }

        return gp > 8 || fp > 8;
    }
}
