using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record CxxLandingPadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// Itanium personality 落地点在没有 LSDA 异常边时也会留下调用：
/// <c>x = __cxa_begin_catch; y = *x; store(y, fp, off); call.unknown(fp+off)</c>。
///
/// <see cref="FinallyHandlerFolding"/> 只走 <c>ExceptionSuccessors</c>，Outline /
/// 大方法里 clang 常把 personality 编成普通调用。这一趟不依赖异常边，只认
/// 2020–6000 各版本同一套 <c>__cxa_*</c> ABI：wrapper 在偏移 0，异常对象溢出
/// 到帧槽，随后的 <c>call.unknown(帧槽)</c> 是 resume / 再抛，不是用户代码。
///
/// 另外三件跨版本确定的事：
/// <list type="bullet">
/// <item>落地点选择子 <c>if (sel != 1)</c>：<c>== 1</c> 那臂以 <c>begin_catch</c> 开头，
/// 另一臂是外来 C++ 异常，托管代码走不到；</item>
/// <item>参数全是破坏寄存器 / Default 的 <c>call.unknown</c> 是 <c>_Unwind_Resume</c>；</item>
/// <item><c>x = load(fp, off); if (x == null) 续流 else throw x</c> 是
/// <c>RETHROW_IF_UNHANDLED</c>。正常路槽里是 0，异常路再抛。混汇时克隆 F。</item>
/// </list>
///
/// 不改写 <c>begin_catch</c> 本身——结构化还靠它认 catch 入口。只删帧溢出和
/// 对着那些槽的 personality 调用。落地点只剩 personality 残渣时，把指过去的
/// 异常边摘掉，归约才不会被每条 invoke 上的 <c>exc B*</c> 拖成 Goto。
/// </summary>
public static class CxxLandingPadFolding
{
    public static CxxLandingPadFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var landings = LandingBlocks(method);
        var slots = PersonalitySlots(method, definitions, landings);
        var hasBegin = HasBeginCatch(method);
        var activeStacks = FoldActiveExceptionStacks(method);
        if (activeStacks.Folded > 0)
        {
            method = activeStacks.Method;
            definitions = SemanticDefinitions.Collect(method);
            landings = LandingBlocks(method);
            slots = PersonalitySlots(method, definitions, landings);
            hasBegin = HasBeginCatch(method);
        }

        if (slots.Count == 0
            && !hasBegin
            && !HasRethrowShape(method, definitions)
            && !HasPersonalityExceptionEdges(method))
        {
            return activeStacks;
        }

        var current = method;
        var folded = activeStacks.Folded;

        var spills = DropSpillsAndSlotCalls(current, definitions, slots, landings);
        folded += spills.Folded;
        current = spills.Method;

        var selectors = FoldSelectorChecks(current);
        folded += selectors.Folded;
        current = selectors.Method;

        definitions = SemanticDefinitions.Collect(current);
        var calls = DropPersonalityOnlyCalls(current, definitions, hasBegin || HasBeginCatch(current));
        folded += calls.Folded;
        current = calls.Method;

        var rethrows = FoldRethrowIfUnhandled(current);
        folded += rethrows.Folded;
        current = rethrows.Method;

        var edges = StripPersonalityExceptionEdges(current);
        folded += edges.Folded;
        current = edges.Method;

        return new CxxLandingPadFoldingResult(current, folded);
    }

    private readonly record struct FrameSlot(int FrameId, long Offset);

    private enum PathKind
    {
        Unknown,
        Normal,
        Landing,
        Mixed
    }

    private static CxxLandingPadFoldingResult DropSpillsAndSlotCalls(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<FrameSlot> slots,
        IReadOnlySet<int> landings)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (IsPersonalitySpillStore(statement, definitions, slots, landings.Contains(block.Id))
                    || IsPersonalitySlotCall(statement, definitions, slots))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    kept.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, folded)
            : new CxxLandingPadFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<FrameSlot> PersonalitySlots(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> landings)
    {
        var slots = new HashSet<FrameSlot>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments.Length: >= 2
                    } store
                    || !(IsCaughtValue(store.Arguments[0], definitions)
                        || landings.Contains(block.Id) && IsUnwinderRegister(store.Arguments[0]))
                    || !TryFrameDestination(store, definitions, out var slot))
                {
                    continue;
                }

                slots.Add(slot);
            }
        }

        return slots;
    }

    /// <summary>
    /// 展开器把控制交到的块：某个块的异常后继，以及只从这些块走得到的块（几个落地点先各自 goto 到一处汇合，再存异常指针、调 begin_catch）。
    /// </summary>
    private static HashSet<int> LandingBlocks(SemanticMethod method)
    {
        var landings = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var predecessors = SemanticFlow.Predecessors(method);
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (!landings.Contains(block.Id)
                    && predecessors.TryGetValue(block.Id, out var from)
                    && from.Count > 0
                    && from.All(landings.Contains))
                {
                    landings.Add(block.Id);
                    changed = true;
                }
            }
        }

        return landings;
    }

    /// <summary>
    /// 展开器交给落地点的两个寄存器（Itanium ABI 的 <c>__builtin_eh_return_data_regno(0/1)</c>，AArch64 上是 x0 / x1：异常对象指针、类型选择子）。
    /// clang 一进落地点就把它们存进帧上的 exn / selector 格（在 <c>__cxa_begin_catch</c> 之前），那是个性例程的账，不是用户代码
    /// （AnyRPG TradeServiceServer.CompleteTrade 的嵌套 foreach，十一处落地点各留一句 <c>store.unknown(default, sp)</c>）。
    /// </summary>
    private static bool IsUnwinderRegister(SemanticExpression value) =>
        value is SemanticExpression.Unknown { Reason: var reason }
        && (reason.StartsWith("未绑定的 SSA live-in x0#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in x1#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in w1#", StringComparison.Ordinal));

    private static bool HasBeginCatch(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .Any(StructuredCxxPersonality.ContainsBeginCatch);

    private static bool HasPersonalityExceptionEdges(SemanticMethod method) =>
        method.Blocks.Any(block =>
            !block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.ExceptionSuccessors.Any(target => IsPersonalityLanding(method, target)));

    private static bool HasRethrowShape(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var assigned = Assignments(method);
        return method.Blocks.Any(block => TryRecognizeRethrow(block, blocks, definitions, assigned, out _));
    }

    private static ILookup<int, SemanticExpression> Assignments(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);

    private static bool IsPersonalitySpillStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<FrameSlot> slots,
        bool landing) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.unknown" or "store.compound",
            Arguments.Length: >= 2
        } store
        && (IsCaughtValue(store.Arguments[0], definitions) || landing && IsUnwinderRegister(store.Arguments[0]))
        && TryFrameDestination(store, definitions, out var slot)
        && (slots.Count == 0 || slots.Contains(slot));

    private static bool IsPersonalitySlotCall(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<FrameSlot> slots)
    {
        if (slots.Count == 0
            || statement is not SemanticStatement.Expression { Value: var value }
            || !IsUnknownCall(value))
        {
            return false;
        }

        foreach (var argument in CallArguments(value))
        {
            if (TryFrameAddress(argument, definitions, out var slot) && slots.Contains(slot))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>if (sel != 1) 清理 else begin_catch</c>：<c>== 1</c> 是托管落地点，
    /// 另一臂是外来 C++ 异常。认臂，不认寄存器名——φ 之后选择子常常不叫 x1。
    /// </summary>
    private static CxxLandingPadFoldingResult FoldSelectorChecks(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var provenOneSelectors = new HashSet<int>();

        // 预先收集所有只接收落地点选择子（未绑定的 SSA live-in x1#...）并直接流向 __cxa_begin_catch 的局部：
        // 外层选择子检查可能在更早一趟已被折叠，嵌套 catch 中 Clang 常拿内层 x1 与外层已证 == 1 的选择子比较。
        var writesByLocal = new Dictionary<int, List<(int BlockId, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!writesByLocal.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        writesByLocal[target.Id] = list;
                    }

                    list.Add((block.Id, assign.Value));
                }
            }
        }

        foreach (var (localId, writes) in writesByLocal)
        {
            if (writes.Count > 0
                && writes.All(w => IsSelectorLiveIn(w.Value) && BlockReachesBeginCatchDirectly(w.BlockId, blocks)))
            {
                provenOneSelectors.Add(localId);
            }
        }

        // 第 1 趟：显式 `sel == 1` / `sel != 1` 的托管捕获检查，记录已证 == 1 的选择子局部。
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || ManagedCatchArm(branch, blocks) is not { } catchPath)
            {
                continue;
            }

            if (TryComparedSelectorLocal(branch.Condition) is { } selLocal)
            {
                provenOneSelectors.Add(selLocal);
            }

            rewritten[block.Id] = ReplaceTerminator(
                block,
                new SemanticStatement.Branch(catchPath, branch.Evidence));
            folded++;
        }

        // 第 2 趟（不动点）：嵌套 catch 的 `innerSel == outerProvenOneSel` / `innerSel != outerProvenOneSel`。
        var progress = true;
        while (progress && provenOneSelectors.Count > 0)
        {
            progress = false;
            foreach (var block in method.Blocks)
            {
                if (rewritten.ContainsKey(block.Id)
                    || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                    || TryCompareToProvenOne(branch.Condition, provenOneSelectors, out var notEqual, out var otherSelector) is false)
                {
                    continue;
                }

                var arm = notEqual ? branch.FalseBlock : branch.TrueBlock;
                if (!BlockStartsWithBeginCatch(arm, blocks))
                {
                    continue;
                }

                if (otherSelector is { } innerLocal)
                {
                    provenOneSelectors.Add(innerLocal);
                }

                rewritten[block.Id] = ReplaceTerminator(
                    block,
                    new SemanticStatement.Branch(arm, branch.Evidence));
                folded++;
                progress = true;
            }
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, folded)
            : new CxxLandingPadFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool IsSelectorLiveIn(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown { Reason: { } reason }
        && reason.Contains("live-in x1#", StringComparison.Ordinal);

    private static bool BlockReachesBeginCatchDirectly(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (!blocks.TryGetValue(blockId, out var block)
            || block.Statements.LastOrDefault() is not SemanticStatement.Branch branch)
        {
            return false;
        }

        return BlockStartsWithBeginCatch(branch.TargetBlock, blocks);
    }

    private static int? TryComparedSelectorLocal(SemanticExpression condition)
    {
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right })
        {
            return null;
        }

        if (SemanticConstants.TryInt64(right, out var r) && r == 1 && PeelSelectorLocal(left) is { } ll)
        {
            return ll;
        }

        if (SemanticConstants.TryInt64(left, out var l) && l == 1 && PeelSelectorLocal(right) is { } rl)
        {
            return rl;
        }

        return null;
    }

    private static bool TryCompareToProvenOne(
        SemanticExpression condition,
        HashSet<int> provenOneSelectors,
        out bool notEqual,
        out int? otherSelector)
    {
        notEqual = false;
        otherSelector = null;
        if (condition is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var left, Right: var right })
        {
            return false;
        }

        var leftLocal = PeelSelectorLocal(left);
        var rightLocal = PeelSelectorLocal(right);
        if (leftLocal is { } l && rightLocal is { } r)
        {
            if (provenOneSelectors.Contains(l) && !provenOneSelectors.Contains(r))
            {
                notEqual = op == "!=";
                otherSelector = r;
                return true;
            }

            if (provenOneSelectors.Contains(r) && !provenOneSelectors.Contains(l))
            {
                notEqual = op == "!=";
                otherSelector = l;
                return true;
            }
        }

        return false;
    }

    private static int? PeelSelectorLocal(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                return local.Id;
            }

            if (current is SemanticExpression.Unary { Operator: "truncate" or "zext" or "sext" or "cast", Operand: var inner })
            {
                current = inner;
                continue;
            }

            break;
        }

        return null;
    }

    /// <summary>
    /// 落地点里的 <c>call.unknown(破坏的 v0 / Default)</c> 是 resume，不是用户调用。
    /// 帧地址实参不在这里删——那可能是还没对上槽的 personality，也可能是别的协议。
    /// </summary>
    private static CxxLandingPadFoldingResult DropPersonalityOnlyCalls(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool hasBeginCatch)
    {
        if (!hasBeginCatch)
        {
            return new CxxLandingPadFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression { Value: var value }
                    && IsUnknownCall(value)
                    && CallArguments(value).All(argument =>
                        IsPersonalityOnlyArgument(argument, definitions)))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    kept.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, folded)
            : new CxxLandingPadFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// il2cpp 的 <c>RETHROW_IF_UNHANDLED</c>：从帧上读待抛字，空则续流，非空再抛。
    /// 正常路与异常路共用 F 时克隆一份：异常路直接再抛，正常路直接续流。
    /// </summary>
    private static CxxLandingPadFoldingResult FoldRethrowIfUnhandled(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var assigned = Assignments(method);
        var shapes = method.Blocks
            .Select(block => TryRecognizeRethrow(block, blocks, definitions, assigned, out var shape) ? shape : null)
            .OfType<RethrowShape>()
            .ToArray();
        if (shapes.Length == 0)
        {
            return new CxxLandingPadFoldingResult(method, 0);
        }

        var predecessors = AllPredecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        var nextBlockId = blocks.Keys.Max() + 1;
        var folded = 0;
        var consumed = new HashSet<int>();
        foreach (var shape in shapes)
        {
            if (!consumed.Add(shape.Check))
            {
                continue;
            }

            // 针对当前 RETHROW_IF_UNHANDLED 检查独立计算相对该 try/finally 的正常路与异常路：
            // 当 try/finally（using/foreach/lock）嵌套在外层 catch 内部时，内层 try 块不在入口正常可达集中，
            // 必须以「方法入口 ∪ 内层受保护 try 块」为正常种子、以本 finally 的直接落地点为异常种子，绝不把正常出口误改写成 `throw null;`。
            var kinds = ClassifyPathsForCheck(method, blocks, shape);
            var checkKind = kinds.GetValueOrDefault(shape.Check);
            if (checkKind == PathKind.Normal)
            {
                RewriteCheck(shape, blocks, rewritten, resume: true);
                folded++;
                continue;
            }

            if (checkKind == PathKind.Landing)
            {
                RewriteCheck(shape, blocks, rewritten, resume: false);
                folded++;
                continue;
            }

            if (checkKind != PathKind.Mixed)
            {
                continue;
            }

            if (!TryJoin(shape.Check, method.EntryBlockId, predecessors, kinds, out var join))
            {
                // 多入口或不可约混合区：保守保留运行时 `if (ex != null) throw ex;`，绝不误改写成 resume: true 吞掉异常。
                continue;
            }

            var landing = Immediate(join, predecessors, kinds, PathKind.Landing);
            var normal = Immediate(join, predecessors, kinds, PathKind.Normal);
            var mixedPreds = Immediate(join, predecessors, kinds, PathKind.Mixed);
            // 仅当 join 处明确区分纯异常前驱与纯正常前驱且无外部混合前驱时才克隆拆分；
            // 方法入口块自带一条正常路的入边。
            if (landing.Count > 0 && (normal.Count > 0 || join == method.EntryBlockId) && mixedPreds.Count == 0)
            {
                folded += CloneRethrowRegion(
                    shape,
                    join,
                    landing,
                    blocks,
                    rewritten,
                    added,
                    ref nextBlockId);
            }
        }

        if (rewritten.Count == 0 && added.Count == 0)
        {
            return new CxxLandingPadFoldingResult(method, folded);
        }

        return new CxxLandingPadFoldingResult(
            SemanticReachability.KeepReachable(WithBlocks(method, added), rewritten),
            folded);
    }

    /// <summary>
    /// 落地点只剩 personality 残渣：接住异常、托管上看得见的事一件不做、再原样抛出（finally 体是空的 using / foreach——
    /// 结构体枚举器的 Dispose 内联成空；catch 体里再抛时只做一句 end_catch 的清理垫）。抛到它那里，等于直接抛给它再抛时所在的
    /// 那一层处理器：异常边改指到再抛块自己的异常后继（<see cref="ForwardedHandlers"/>）；再抛之后本方法里没有处理器
    /// （异常离开方法）才摘掉。原先一律摘掉，内层受保护的块就像不在外层 try 里——外层收段时把它们当缝隙块甚至出口，
    /// 内层 catch 体抛给外层的边也跟着没了，嵌套关系认不出来，整个方法退回显式控制流。
    /// </summary>
    private static CxxLandingPadFoldingResult StripPersonalityExceptionEdges(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        HashSet<int>? normal = null;
        var forwarded = new Dictionary<int, ImmutableArray<int>?>();
        foreach (var block in method.Blocks)
        {
            if (block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            var next = ImmutableArray.CreateBuilder<int>(block.ExceptionSuccessors.Length);
            var changed = false;
            foreach (var target in block.ExceptionSuccessors)
            {
                if (Forwarded(target, []) is not { } outer)
                {
                    next.Add(target);
                    continue;
                }

                changed = true;
                folded++;
                foreach (var handler in outer)
                {
                    if (!next.Contains(handler))
                    {
                        next.Add(handler);
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { ExceptionSuccessors = next.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, folded)
            : new CxxLandingPadFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);

        // 落地点是残渣时交出它转给谁（可能一个也没有）；不是残渣、或转不得（见 ForwardedHandlers）时为 null，边原样留着。
        ImmutableArray<int>? Forwarded(int landing, HashSet<int> resolving)
        {
            if (forwarded.TryGetValue(landing, out var known))
            {
                return known;
            }

            // 再抛一路绕回自己：不转。
            if (resolving.Contains(landing))
            {
                return null;
            }

            if (!IsPersonalityLanding(method, landing))
            {
                forwarded[landing] = null;
                return null;
            }

            resolving.Add(landing);
            var result = ForwardedHandlers(
                landing,
                blocks,
                normal ??= SemanticReachability.StatementReachable(method),
                outer => Forwarded(outer, resolving));
            resolving.Remove(landing);
            forwarded[landing] = result;
            if (TraceLanding)
            {
                Console.Error.WriteLine(
                    $"[landing] {method.Method} B{landing} "
                    + (result is not { } outer
                        ? "留着：转给的处理器还读这里赋的值"
                        : outer.IsEmpty ? "摘掉：再抛之后方法里没有处理器" : "转给 " + string.Join("、", outer.Select(id => $"B{id}"))));
            }

            return result;
        }
    }

    /// <summary>IL2CPP_TRACE_LANDING=1：每个残渣落地点打一行，它的异常边是摘掉、转给外层还是留着。</summary>
    private static readonly bool TraceLanding = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANDING") == "1";

    /// <summary>
    /// 残渣落地点 <paramref name="landing"/> 把异常转给谁：从它出发、只走处理器这一侧的块（入口沿正常流到不了的），
    /// 每个以 throw 收尾的块的异常后继——那就是再抛出去的异常下一站落地的地方；后继自己也是残渣落地点的接着转。
    /// 这一段里赋过值的局部在转给的处理器那边还有人读（外层落地点入口上的 φ 拷贝取的是再抛点上的值）时不转：
    /// 改了边，那些读就绕过了赋值。那种边原样留着（null）。
    /// </summary>
    private static ImmutableArray<int>? ForwardedHandlers(
        int landing,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> normal,
        Func<int, ImmutableArray<int>?> forwarded)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(landing);
        var handlers = ImmutableArray.CreateBuilder<int>();
        var sawThrowOrUnwind = false;
        while (pending.TryPop(out var id))
        {
            if (normal.Contains(id) || !blocks.TryGetValue(id, out var block) || !region.Add(id))
            {
                continue;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.Throw)
            {
                sawThrowOrUnwind = true;
                if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var outer in block.ExceptionSuccessors)
                    {
                        foreach (var handler in forwarded(outer) ?? [outer])
                        {
                            if (!handlers.Contains(handler))
                            {
                                handlers.Add(handler);
                            }
                        }
                    }
                }
            }
            else if (block.Statements.Any(s =>
                StructuredCxxPersonality.IsPersonalityResidue(s) && s is SemanticStatement.Expression { Value: var ev } && !StructuredCxxPersonality.IsEndCatch(ev)
                || s is SemanticStatement.Expression { Value: var unk } && IsUnknownCall(unk)
                || IsDisposeStatement(s)))
            {
                sawThrowOrUnwind = true;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        if (handlers.Count == 0)
        {
            return sawThrowOrUnwind ? [] : null;
        }

        var assigned = region
            .SelectMany(id => blocks[id].Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Distinct();
        return assigned.Any(local => IsReadFrom(handlers, local, region, blocks)) ? null : handlers.ToImmutable();
    }

    /// <summary>
    /// 从 <paramref name="entries"/> 往下（不进 <paramref name="excluded"/>）有没有一条路在重新赋值之前读到 <paramref name="local"/>。
    /// 块里先赋值的那条路到此为止——只算它的正常后继；异常后继照走（抛出的那次调用可能就是这句赋值的右边，落地点上值还是旧的）。
    /// </summary>
    private static bool IsReadFrom(
        IEnumerable<int> entries,
        int local,
        IReadOnlySet<int> excluded,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>(entries);
        while (pending.TryPop(out var id))
        {
            if (excluded.Contains(id) || !seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var written = false;
            foreach (var statement in block.Statements)
            {
                var target = statement is SemanticStatement.Assign assign ? assign.Target : null;
                if (SemanticExpressionWalk.All(statement).Any(expression =>
                        expression is SemanticExpression.Local read && read.Id == local && !ReferenceEquals(expression, target)))
                {
                    return true;
                }

                if (target is SemanticExpression.Local assigned && assigned.Id == local)
                {
                    written = true;
                    break;
                }
            }

            IEnumerable<int> onward = !written
                ? SemanticReachability.Successors(block)
                : block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors;
            foreach (var successor in onward)
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    private sealed record RethrowShape(
        int Check,
        int Resume,
        int Throw,
        int LoadedLocal,
        EvidenceSet Evidence);

    private static bool TryRecognizeRethrow(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ILookup<int, SemanticExpression> assigned,
        out RethrowShape shape)
    {
        shape = null!;
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || !TryNullTest(branch.Condition, out var local, out var nullWhenTrue))
        {
            return false;
        }

        var loaded = LoadedFrameLocal(block, local, definitions, assigned);
        if (loaded is null)
        {
            return false;
        }

        var resume = nullWhenTrue ? branch.TrueBlock : branch.FalseBlock;
        var thrown = nullWhenTrue ? branch.FalseBlock : branch.TrueBlock;
        if (!ThrowsLocal(thrown, local, blocks))
        {
            return false;
        }

        shape = new RethrowShape(block.Id, resume, thrown, local, branch.Evidence);
        return true;
    }

    private static int? LoadedFrameLocal(
        SemanticBlock block,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ILookup<int, SemanticExpression> assigned)
    {
        // m_Exception 那一格恢复成帧局部之后：落地点写的是刚接住的异常，正常路读出来的是那个局部的拷贝（`x20 = t`）。
        if (assigned[localId].Any(value => IsCaughtValue(value, definitions))
            && assigned[localId].Any(value => value is SemanticExpression.Local { PreferredName: null })
            && assigned[localId].All(value => IsCaughtValue(value, definitions) || value is SemanticExpression.Local { PreferredName: null }))
        {
            return localId;
        }

        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                && target.Id == localId
                && IsFrameLoad(value, definitions))
            {
                return localId;
            }
        }

        return definitions.TryGetValue(localId, out var defined) && IsFrameLoad(defined, definitions)
            ? localId
            : null;
    }

    private static bool IsFrameLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        return TryFrameAddress(load.Arguments[0], definitions, out _)
            || load.Arguments.Length >= 2
                && TryFrameAddress(load.Arguments[0], definitions, out _)
                && SemanticConstants.TryInt64(load.Arguments[1], out _);
    }

    private static bool TryJoin(
        int check,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        IReadOnlyDictionary<int, PathKind> kinds,
        out int join)
    {
        join = check;
        if (kinds.GetValueOrDefault(check) != PathKind.Mixed)
        {
            return true;
        }

        // 沿混合块反向搜索整片共享 Mixed 区域，找出所有从外部（Landing / Normal / 方法入口）进入该区域的入口边界：
        // 若共享 finally 内部带条件分叉/菱形汇合，旧版只走 mixed[0] 且限 16 跳会漏掉另一臂或误把 Mixed 当成 Normal。
        // 仅当整个 Mixed 区域的外部入口唯一时才返回该唯一入口；多入口/不可约区域返回 false（保守保留运行时检查）。
        var mixedClosure = new HashSet<int>();
        var queue = new Queue<int>();
        mixedClosure.Add(check);
        queue.Enqueue(check);
        var maxMixed = Math.Max(64, predecessors.Count + 1);
        while (queue.Count > 0)
        {
            if (mixedClosure.Count > maxMixed)
            {
                return false;
            }

            var current = queue.Dequeue();
            if (!predecessors.TryGetValue(current, out var incoming))
            {
                continue;
            }

            foreach (var pred in incoming)
            {
                if (kinds.GetValueOrDefault(pred) == PathKind.Mixed && mixedClosure.Add(pred))
                {
                    queue.Enqueue(pred);
                }
            }
        }

        var frontier = new List<int>();
        foreach (var node in mixedClosure)
        {
            var hasNonMixedPred = node == entry
                || (predecessors.TryGetValue(node, out var incoming)
                    && incoming.Any(pred => !mixedClosure.Contains(pred)));
            if (hasNonMixedPred)
            {
                frontier.Add(node);
            }
        }

        if (frontier.Count != 1)
        {
            return false;
        }

        var candidate = frontier[0];
        // 若外部前驱中还有其它 Mixed 块或无法分清纯 Landing 与纯 Normal，放弃拆分。
        if (predecessors.TryGetValue(candidate, out var candidatePreds)
            && candidatePreds.Any(pred => !mixedClosure.Contains(pred) && kinds.GetValueOrDefault(pred) == PathKind.Mixed))
        {
            return false;
        }

        join = candidate;
        return true;
    }

    private static List<int> Immediate(
        int join,
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        IReadOnlyDictionary<int, PathKind> kinds,
        PathKind wanted)
    {
        if (!predecessors.TryGetValue(join, out var incoming))
        {
            return [];
        }

        return incoming
            .Where(id => kinds.GetValueOrDefault(id) == wanted)
            .ToList();
    }

    /// <summary>
    /// 相对单个 <see cref="RethrowShape"/> 分类正常路与异常路：
    /// 找出所有能沿正常语句边到达 <c>shape.Check</c> 的落地点；若某落地点 <c>L_outer</c> 内部包含受另一落地点 <c>L_inner</c>
    /// 保护的 <c>try</c> 块（且 <c>L_inner</c> 也能到达 <c>shape.Check</c>），则 <c>L_outer</c> 是外层 catch 而非本 finally 的落地点。
    /// 本 finally 的正常路径从「方法入口 ∪ 受本 finally 落地点保护的 try 块」出发且不跨进本 finally 落地点，
    /// 从而让嵌套在外层 catch 里的 try/finally（using/foreach/lock）同样精准区分正常退出与异常退出。
    /// </summary>
    private static Dictionary<int, PathKind> ClassifyPathsForCheck(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        RethrowShape shape)
    {
        // 所有落地点候选：含 __cxa_begin_catch 的块，以及异常边的目标块。
        var allLandingEntries = new HashSet<int>();
        var protectedByLanding = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Any(StructuredCxxPersonality.ContainsBeginCatch))
            {
                allLandingEntries.Add(block.Id);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var target in block.ExceptionSuccessors)
                {
                    allLandingEntries.Add(target);
                    if (!protectedByLanding.TryGetValue(target, out var list))
                    {
                        protectedByLanding[target] = list = [];
                    }

                    list.Add(block.Id);
                }
            }
        }

        // 仅保留沿正常语句边能到达 shape.Check 的落地点。
        var reachingCheck = new HashSet<int>();
        var reachableFrom = new Dictionary<int, HashSet<int>>();
        foreach (var lp in allLandingEntries)
        {
            var reach = StatementReachableFrom([lp], blocks, stopAt: null);
            if (reach.Contains(shape.Check))
            {
                reachingCheck.Add(lp);
                reachableFrom[lp] = reach;
            }
        }

        // 剥离外层嵌套处理器：若 L1 能走到 L2 所保护的 try 块（且 L2 != L1 且 L2 也能到达 shape.Check），
        // 则 L1 是外层 catch/finally，L2 才是本 finally 的直接落地点。
        var ownLandingEntries = new HashSet<int>();
        foreach (var lp in reachingCheck)
        {
            var reach = reachableFrom[lp];
            var enclosesInner = reachingCheck.Any(inner =>
                inner != lp
                && protectedByLanding.TryGetValue(inner, out var innerProtected)
                && innerProtected.Any(p => p != lp && reach.Contains(p)));
            if (!enclosesInner)
            {
                ownLandingEntries.Add(lp);
            }
        }

        // 若因异常边已被剥离等情况没有区分出直接落地点，则退回到所有含 __cxa_begin_catch 且可达 shape.Check 的块。
        if (ownLandingEntries.Count == 0)
        {
            foreach (var block in method.Blocks)
            {
                if (block.Statements.Any(StructuredCxxPersonality.ContainsBeginCatch))
                {
                    ownLandingEntries.Add(block.Id);
                }
            }
        }

        var normalSeeds = new HashSet<int> { method.EntryBlockId };
        foreach (var lp in ownLandingEntries)
        {
            if (protectedByLanding.TryGetValue(lp, out var protectedBlocks))
            {
                foreach (var p in protectedBlocks)
                {
                    if (!ownLandingEntries.Contains(p))
                    {
                        normalSeeds.Add(p);
                    }
                }
            }
        }

        normalSeeds.ExceptWith(ownLandingEntries);
        var normal = StatementReachableFrom(normalSeeds, blocks, stopAt: ownLandingEntries);
        var landing = StatementReachableFrom(ownLandingEntries, blocks, stopAt: null);

        var kinds = new Dictionary<int, PathKind>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var fromLanding = landing.Contains(block.Id);
            var fromNormal = normal.Contains(block.Id);
            kinds[block.Id] = (fromLanding, fromNormal) switch
            {
                (true, true) => PathKind.Mixed,
                (true, false) => PathKind.Landing,
                (false, true) => PathKind.Normal,
                _ => PathKind.Unknown
            };
        }

        return kinds;
    }

    private static HashSet<int> StatementReachableFrom(
        IEnumerable<int> seeds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int>? stopAt)
    {
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        foreach (var seed in seeds)
        {
            if (stopAt is null || !stopAt.Contains(seed))
            {
                pending.Push(seed);
            }
        }

        while (pending.TryPop(out var id))
        {
            if ((stopAt is not null && stopAt.Contains(id)) || !visited.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (stopAt is null || !stopAt.Contains(successor))
                {
                    pending.Push(successor);
                }
            }
        }

        return visited;
    }

    private static int CloneRethrowRegion(
        RethrowShape shape,
        int join,
        List<int> landingPreds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Dictionary<int, SemanticBlock> rewritten,
        List<SemanticBlock> added,
        ref int nextBlockId)
    {
        var region = CollectRegion(join, shape, blocks);
        // 绝不在超限或空区域时退化成 `resume: true`（那会静默吞掉异常！）：保守放弃拆分，留住原运行时检查即可保证语义 100% 准确。
        if (region.Count == 0 || region.Count > 256 || !region.Contains(shape.Check))
        {
            return 0;
        }

        // 若区域内部含环或被其它未重定向的异常前驱直接从中间切入，同样放弃拆分而非破坏异常流。
        var map = new Dictionary<int, int>();
        foreach (var id in region.Order())
        {
            map[id] = nextBlockId++;
        }
        foreach (var id in region)
        {
            var block = rewritten.TryGetValue(id, out var already) ? already : blocks[id];
            var statements = block.Statements
                .Select(statement => Remap(statement, map))
                .ToImmutableArray();
            if (id == shape.Check)
            {
                statements = statements.SetItem(
                    statements.Length - 1,
                    new SemanticStatement.Branch(shape.Throw, shape.Evidence));
                RewriteCheck(shape, blocks, rewritten, resume: true);
            }

            added.Add(new SemanticBlock(map[id], statements, block.ExceptionSuccessors));
        }

        foreach (var pred in landingPreds)
        {
            var source = rewritten.TryGetValue(pred, out var already) ? already : blocks[pred];
            rewritten[pred] = RemapTerminator(source, join, map[join]);
        }

        return region.Count + landingPreds.Count;
    }

    private static HashSet<int> CollectRegion(
        int join,
        RethrowShape shape,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(join);
        while (pending.TryPop(out var id))
        {
            if (id == shape.Resume || id == shape.Throw || !region.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (id == shape.Check)
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        return region;
    }

    private static void RewriteCheck(
        RethrowShape shape,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Dictionary<int, SemanticBlock> rewritten,
        bool resume)
    {
        if (!blocks.TryGetValue(shape.Check, out var block))
        {
            return;
        }

        var current = rewritten.TryGetValue(shape.Check, out var already) ? already : block;
        var target = resume ? shape.Resume : shape.Throw;
        var statements = current.Statements;
        rewritten[shape.Check] = current with
        {
            Statements = resume
                ? DropLoadThen(statements, shape.LoadedLocal, new SemanticStatement.Branch(target, shape.Evidence))
                : statements.SetItem(
                    statements.Length - 1,
                    new SemanticStatement.Branch(target, shape.Evidence))
        };
    }

    private static ImmutableArray<SemanticStatement> DropLoadThen(
        ImmutableArray<SemanticStatement> statements,
        int loadedLocal,
        SemanticStatement terminator)
    {
        var kept = statements
            .Take(statements.Length - 1)
            .Where(statement => statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target
            } || target.Id != loadedLocal)
            .ToImmutableArray();
        return kept.Add(terminator);
    }

    private static SemanticBlock RemapTerminator(SemanticBlock block, int from, int to)
    {
        var terminator = block.Statements.LastOrDefault();
        var replaced = terminator switch
        {
            SemanticStatement.Branch branch when branch.TargetBlock == from =>
                branch with { TargetBlock = to },
            SemanticStatement.ConditionalBranch conditional => conditional with
            {
                TrueBlock = conditional.TrueBlock == from ? to : conditional.TrueBlock,
                FalseBlock = conditional.FalseBlock == from ? to : conditional.FalseBlock
            },
            _ => terminator
        };
        return replaced is null || ReferenceEquals(replaced, terminator)
            ? block
            : ReplaceTerminator(block, replaced);
    }

    private static SemanticStatement Remap(
        SemanticStatement statement,
        IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch =>
                branch with { TargetBlock = map.GetValueOrDefault(branch.TargetBlock, branch.TargetBlock) },
            SemanticStatement.ConditionalBranch conditional => conditional with
            {
                TrueBlock = map.GetValueOrDefault(conditional.TrueBlock, conditional.TrueBlock),
                FalseBlock = map.GetValueOrDefault(conditional.FalseBlock, conditional.FalseBlock)
            },
            _ => statement with { }
        };

    private static SemanticMethod WithBlocks(SemanticMethod method, List<SemanticBlock> added)
    {
        if (added.Count == 0)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block);
        }

        foreach (var block in added)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        result.CopyMetadataFrom(method);
        return result;
    }

    private static bool IsPersonalityLanding(SemanticMethod method, int target)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (!blocks.ContainsKey(target))
        {
            return false;
        }

        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(target);
        var sawPersonality = false;
        var sawDispose = false;
        var sawBeginCatch = false;
        var sawTerminalThrowOrUnwind = false;
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            // 超过遍历上限说明落地点后继图复杂（多为嵌套 finally/catch 处理器），无法证明全是 personality 残渣，必须保守返回 false。
            if (seen.Count > 24)
            {
                return false;
            }
            if (!blocks.TryGetValue(id, out var block))
            {
                return false;
            }

            foreach (var statement in block.Statements)
            {
                if (IsDisposeStatement(statement))
                {
                    // 进了托管 catch（begin_catch）再 Dispose 的是 using / foreach 的 finally 处理器，
                    // 不是 personality 残渣；只有 end_catch 自己的 cleanup 落地点里那份 Dispose 才是。
                    if (sawBeginCatch)
                    {
                        return false;
                    }

                    sawDispose = true;
                    continue;
                }

                sawBeginCatch |= StructuredCxxPersonality.ContainsBeginCatch(statement);
                if (statement is SemanticStatement.Throw
                    || (StructuredCxxPersonality.IsPersonalityResidue(statement)
                        && !StructuredCxxPersonality.ContainsBeginCatch(statement)
                        && !StructuredCxxPersonality.IsEndCatch(StatementValue(statement)))
                    || (statement is SemanticStatement.Expression { Value: var callVal } && IsUnknownCall(callVal)))
                {
                    sawTerminalThrowOrUnwind = true;
                }

                if (IsPersonalityResidueStatement(statement) || IsExceptionPhiCopy(statement))
                {
                    sawPersonality |= StructuredCxxPersonality.ContainsBeginCatch(statement)
                        || StructuredCxxPersonality.IsEndCatch(StatementValue(statement))
                        || statement is SemanticStatement.Expression { Value: var value }
                            && IsUnknownCall(value)
                        || IsSelectorStatement(statement);
                    continue;
                }

                if (statement is SemanticStatement.Return && sawDispose)
                {
                    continue;
                }

                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    continue;
                }

                return false;
            }

            var terminator = block.Statements.LastOrDefault();
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!blocks.TryGetValue(successor, out var next))
                {
                    continue;
                }

                // 入口也能走到的后继是正常续流块：
                // 若落地点已进入 __cxa_begin_catch 且经无条件 Branch 回到正常续流（如空 `catch { }` 或 `catch { x = -1; }`），
                // 说明它在吞掉异常，绝不是纯再抛的 personality 残渣——必须返回 false 保留整条 catch 边！
                if (sawPersonality
                    && !IsCleanupBlock(next)
                    && ReachableFromEntryAvoiding(method, successor, target))
                {
                    if (sawBeginCatch && terminator is SemanticStatement.Branch)
                    {
                        return false;
                    }

                    continue;
                }

                pending.Push(successor);
            }
        }

        // 真正只做清理/再抛的 personality 残渣必须以 throw / _Unwind_Resume / 非 catch cleanup Dispose 收尾；
        // 进了 __cxa_begin_catch 却从未再抛的落地点（空 catch {} / 仅赋值 catch）绝不能删！
        if (sawBeginCatch && !sawTerminalThrowOrUnwind)
        {
            return false;
        }

        var isLsdaCleanup = method.LandingPads.TryGetValue(target, out var meta) && meta.IsCleanupOnly;
        return sawPersonality && (sawTerminalThrowOrUnwind || sawDispose || isLsdaCleanup);
    }

    /// <summary>
    /// 异常边上的 φ 拷贝：只搬局部 / 字段 / 常量，没有用户调用。
    /// clang 在落地点前用它保住 SIMD 累加器，2020–6000 都这样。
    /// </summary>
    private static bool IsExceptionPhiCopy(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: var value
        }
        && value is SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.Constant
            or SemanticExpression.Parameter
            or SemanticExpression.Unknown
            or SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            };

    /// <summary>
    /// foreach finally 在 RETHROW 折成续流之后：Dispose、空检查、return / throw。
    /// </summary>
    private static bool IsCleanupBlock(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            if (IsPersonalityResidueStatement(statement)
                || IsExceptionPhiCopy(statement)
                || IsDisposeStatement(statement)
                || statement is SemanticStatement.Return
                    or SemanticStatement.Throw
                    or SemanticStatement.Branch
                    or SemanticStatement.ConditionalBranch)
            {
                continue;
            }

            return false;
        }

        return true;
    }

    private static bool ReachableFromEntryAvoiding(SemanticMethod method, int node, int avoid)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || seen.Count > 256)
            {
                continue;
            }

            if (id == avoid)
            {
                continue;
            }

            if (id == node)
            {
                return true;
            }

            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    private static bool IsDisposeStatement(SemanticStatement statement) =>
        statement is SemanticStatement.Expression { Value: var value } && IsDisposeCall(value)
        || statement is SemanticStatement.Assign { Value: var assigned } && IsDisposeCall(assigned);

    private static bool IsPersonalityResidueStatement(SemanticStatement statement)
    {
        if (StructuredCxxPersonality.IsPersonalityResidue(statement)
            || StructuredCxxPersonality.ContainsBeginCatch(statement)
            || SemanticAbi.IsPlaceholderStatement(statement)
            || IsSelectorStatement(statement)
            || IsDisposeStatement(statement))
        {
            return true;
        }

        return statement switch
        {
            SemanticStatement.Assign { Value: var value } =>
                IsPersonalityOnlyArgument(value, EmptyDefinitions)
                || IsFrameLoad(value, EmptyDefinitions)
                || IsCaughtValue(value, EmptyDefinitions)
                || IsDisposeCall(value),
            SemanticStatement.Expression { Value: var value } =>
                IsUnknownCall(value)
                || StructuredCxxPersonality.IsEndCatch(value)
                || IsDisposeCall(value),
            SemanticStatement.Throw => true,
            _ => false
        };
    }

    private static readonly Dictionary<int, SemanticExpression> EmptyDefinitions = [];

    private static SemanticExpression? StatementValue(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: var value } => value,
            SemanticStatement.Assign { Value: var value } => value,
            _ => null
        };

    private static bool IsDisposeCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call { DisplayName: { } display }
        && (display.Equals("Dispose", StringComparison.Ordinal)
            || display.EndsWith(".Dispose", StringComparison.Ordinal));

    private static bool IsSelectorStatement(SemanticStatement statement) =>
        statement is SemanticStatement.ConditionalBranch branch
        && TryCompareToOne(branch.Condition, out _);

    /// <summary>
    /// 落地点入口的选择子检查（<c>if (sel != 1) 清理 else begin_catch</c>）：与 1 比、等于 1 的那一臂以 <c>__cxa_begin_catch</c> 起头——
    /// 那是托管异常的处理器，另一臂是外来 C++ 异常的清理路。给出托管那一臂；不是这种检查为空。
    /// 认臂，不认寄存器名：选择子是展开器放在 x1 里交来的，但编译器常常一进落地点就把它挪进别的寄存器（<c>mov w22, w1</c>，几个落地点汇合后是 φ），
    /// 按名字认 x1 的话这些落地点整个不被当成落地点（AnyRPG 的 async 方法里 try / finally 的落地点因此被算成编译器那层兜底，异常边被摘光）。
    /// </summary>
    internal static int? ManagedCatchArm(SemanticStatement.ConditionalBranch branch, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        TryCompareToOne(branch.Condition, out var notEqual)
        && (notEqual ? branch.FalseBlock : branch.TrueBlock) is var arm
        && BlockStartsWithBeginCatch(arm, blocks)
            ? arm
            : null;

    private static bool BlockStartsWithBeginCatch(
        int start,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var current = start;
        for (var hop = 0; hop < 8 && seen.Add(current) && blocks.TryGetValue(current, out var block); hop++)
        {
            foreach (var statement in block.Statements)
            {
                if (StructuredCxxPersonality.ContainsBeginCatch(statement))
                {
                    return true;
                }

                if (SemanticAbi.IsPlaceholderStatement(statement)
                    || statement is SemanticStatement.Assign
                    {
                        Value: SemanticExpression.Local
                    })
                {
                    continue;
                }

                if (statement is SemanticStatement.Branch branch)
                {
                    current = branch.TargetBlock;
                    break;
                }

                return false;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.Branch next
                && !StructuredCxxPersonality.ContainsBeginCatch(block.Statements[^1]))
            {
                current = next.TargetBlock;
                continue;
            }

            return block.Statements.Any(StructuredCxxPersonality.ContainsBeginCatch);
        }

        return false;
    }

    private static bool TryCompareToOne(SemanticExpression condition, out bool notEqual)
    {
        notEqual = false;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return false;
        }

        // 外层落地点做完 `cmp w1, #1; b.ne cleanup` 后，在 catch 分支里 clang 已知外层选择子寄存器恒为 1，
        // 嵌套落地点常直接写 `cmp w1_inner, w1_outer`（复用外层寄存器当作常量 1）而非 `cmp w1_inner, #1`。
        var constantOne = SemanticConstants.TryInt64(binary.Right, out var right) && right == 1
            || SemanticConstants.TryInt64(binary.Left, out var left) && left == 1;
        var selectorReuse = !constantOne
            && (IsSelectorRegisterOperand(binary.Left) && IsNonConstantSelectorCandidate(binary.Right)
                || IsSelectorRegisterOperand(binary.Right) && IsNonConstantSelectorCandidate(binary.Left));
        if (!constantOne && !selectorReuse)
        {
            return false;
        }

        notEqual = binary.Operator == "!=";
        return true;
    }

    private static SemanticExpression PeelSelectorConversions(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "sign_extend" } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsSelectorRegisterOperand(SemanticExpression expression) =>
        PeelSelectorConversions(expression) is SemanticExpression.Unknown { Reason: var reason }
        && (reason.StartsWith("未绑定的 SSA live-in x1#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in w1#", StringComparison.Ordinal));

    private static bool IsNonConstantSelectorCandidate(SemanticExpression expression) =>
        PeelSelectorConversions(expression) is SemanticExpression.Local or SemanticExpression.Unknown
            && !SemanticConstants.TryInt64(expression, out _);

    private static bool TryNullTest(
        SemanticExpression condition,
        out int localId,
        out bool nullWhenTrue)
    {
        localId = 0;
        nullWhenTrue = false;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return false;
        }

        var (subject, other) = IsZero(binary.Right)
            ? (binary.Left, binary.Right)
            : (binary.Right, binary.Left);
        if (!IsZero(other) || subject is not SemanticExpression.Local local)
        {
            return false;
        }

        localId = local.Id;
        nullWhenTrue = binary.Operator == "==";
        return true;
    }

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0L or 0UL or 0 or 0U or null };

    private static bool ThrowsLocal(
        int blockId,
        int exceptionLocal,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var copies = new HashSet<int> { exceptionLocal };
        for (var hop = 0; hop < 4 && blocks.TryGetValue(blockId, out var block); hop++)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Throw { Value: SemanticExpression.Local thrown }
                        when copies.Contains(thrown.Id):
                        return true;
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local source
                    } when copies.Contains(source.Id):
                        copies.Add(target.Id);
                        break;
                }
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.Branch next)
            {
                blockId = next.TargetBlock;
                continue;
            }

            return false;
        }

        return false;
    }

    private static Dictionary<int, HashSet<int>> AllPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var set))
                {
                    set = [];
                    predecessors[successor] = set;
                }

                set.Add(block.Id);
            }
        }

        return predecessors;
    }

    private static bool IsUnknownCall(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Operation: RuntimeOperation.UnwindResume or RuntimeOperation.Terminate
        }
        || expression is SemanticExpression.Call
        {
            DisplayName: { } display
        } && (display.StartsWith("call.unknown", StringComparison.Ordinal)
            || display is "_Unwind_Resume" or "call._Unwind_Resume"
                or "__clang_call_terminate" or "call.__clang_call_terminate"
                or "_ZSt9terminatev" or "call._ZSt9terminatev")
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: { } name
        } && (name.StartsWith("call.unknown", StringComparison.Ordinal)
            || name is "call._Unwind_Resume" or "call.__clang_call_terminate" or "call._ZSt9terminatev");

    private static IEnumerable<SemanticExpression> CallArguments(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call call => call.Arguments,
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            _ => []
        };

    private static bool IsPersonalityOnlyArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            if (SemanticAbi.IsPlaceholder(current)
                || current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized"
                }
                || current is SemanticExpression.Unknown)
            {
                return true;
            }

            if (current is SemanticExpression.Local local)
            {
                if (!visited.Add(local.Id) || !definitions.TryGetValue(local.Id, out current))
                {
                    return local.Type is TypeConstraint.Float;
                }

                continue;
            }

            return false;
        }

        return false;
    }

    private static bool IsCaughtValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            if (StructuredCxxPersonality.IsBeginCatch(current)
                || StructuredCxxPersonality.IsCaughtWrapper(current)
                || StructuredCxxPersonality.IsCaughtException(current))
            {
                return true;
            }

            if (StructuredCxxPersonality.TryOffsetZeroLoad(current, out var source)
                && (StructuredCxxPersonality.IsBeginCatch(source)
                    || StructuredCxxPersonality.IsCaughtWrapper(source)
                    || StructuredCxxPersonality.IsCaughtException(source)
                    || source is SemanticExpression.Local loaded
                        && definitions.TryGetValue(loaded.Id, out var defined)
                        && IsCaughtValue(defined, definitions)))
            {
                return true;
            }

            if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
            {
                return false;
            }

            if (!definitions.TryGetValue(local.Id, out current))
            {
                return false;
            }
        }

        return false;
    }

    private static bool TryFrameDestination(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot)
    {
        slot = default;
        SemanticExpression destination;
        long extra = 0;
        switch (store.Arguments.Length)
        {
            case 2:
                destination = store.Arguments[1];
                break;
            case 3 when SemanticConstants.TryInt64(store.Arguments[2], out extra):
                destination = store.Arguments[1];
                break;
            case 4 when SemanticConstants.TryInt64(store.Arguments[3], out extra):
                destination = store.Arguments[2];
                break;
            default:
                return false;
        }

        if (!TryFrameAddress(destination, definitions, out var basis))
        {
            return false;
        }

        slot = basis with { Offset = basis.Offset + extra };
        return true;
    }

    private static bool TryFrameAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        if (pointerTable is { Count: > 0 } && TryResolveViaPointerTable(expression, definitions, pointerTable, out slot))
        {
            return true;
        }

        if (!FrameAddresses.TryFlatten(
                expression,
                definitions,
                null,
                chaseLoads: false,
                out var root,
                out var offset))
        {
            return false;
        }

        // 统一将 `sp_local = (sp#0 - N)` 与内联展开的 `(Unknown("未绑定的 SSA live-in sp#0") - N)` / `(Default - N)`
        // 规范化到同一个帧根 FrameId = -1（相对于入口 sp 的字节位移），防止同一栈槽裂成两个互不别名的键。
        if (root is SemanticExpression.Local local)
        {
            if (definitions.TryGetValue(local.Id, out var defined)
                && FramePointerAddressFolding.StackAllocationOffset(defined, definitions) is { } allocOffset)
            {
                slot = new FrameSlot(-1, offset + allocOffset);
                return true;
            }

            if (IsFrameRoot(root, definitions))
            {
                slot = new FrameSlot(CanonicalFrame(local.Id, definitions), offset);
                return true;
            }

            return false;
        }

        if (FramePointerAddressFolding.IsStackPointerLiveIn(root)
            || FramePointerAddressFolding.IsLostStackAllocation(root)
            || FramePointerAddressFolding.IsFrameAddress(root)
            || (root is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } && offset < 0))
        {
            if (FramePointerAddressFolding.StackAllocationOffset(root, definitions) is { } rootAlloc)
            {
                offset += rootAlloc;
            }

            slot = new FrameSlot(-1, offset);
            return true;
        }

        return false;
    }

    /// <summary>解引用只读帧指针表（如 <c>store(S, sp+24); ...; p = load(sp+24); load(p, idx &lt;&lt; 3)</c>）。</summary>
    private static bool TryResolveViaPointerTable(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable,
        out FrameSlot slot)
    {
        slot = default;
        var current = expression;
        var extra = 0L;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add", Left: var addL, Right: var addR })
            {
                if (SemanticConstants.TryInt64(addR, out var rConst))
                {
                    extra += rConst;
                    current = addL;
                    continue;
                }

                if (SemanticConstants.TryInt64(addL, out var lConst))
                {
                    extra += lConst;
                    current = addR;
                    continue;
                }
            }
            else if (current is SemanticExpression.Binary { Operator: "-" or "sub", Left: var subL, Right: var subR }
                && SemanticConstants.TryInt64(subR, out var subConst))
            {
                extra -= subConst;
                current = subL;
                continue;
            }

            break;
        }

        if (TryDirectFrameLoad(current, definitions, out var ptrSlot)
            && pointerTable.TryGetValue(ptrSlot, out var targetSlot))
        {
            slot = new FrameSlot(targetSlot.FrameId, targetSlot.Offset + extra);
            return true;
        }

        return false;
    }

    private static bool IsFrameRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsNamedFrame(expression)
            || FramePointerAddressFolding.IsLostStackAllocation(expression)
            || FramePointerAddressFolding.IsStackPointerLiveIn(expression)
            || FramePointerAddressFolding.IsFrameAddress(expression))
        {
            return true;
        }

        return expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && (IsNamedFrame(defined)
                || FramePointerAddressFolding.IsLostStackAllocation(defined)
                || FramePointerAddressFolding.IsStackPointerLiveIn(defined)
                || FramePointerAddressFolding.IsFrameAddress(defined));
    }

    private static bool IsNamedFrame(SemanticExpression expression) =>
        expression is SemanticExpression.Local { PreferredName: { } name }
        && (name.Equals("sp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("fp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("x29", StringComparison.OrdinalIgnoreCase));

    private static int CanonicalFrame(
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = localId;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && definitions.TryGetValue(current, out var defined)
            && defined is SemanticExpression.Local copy)
        {
            current = copy.Id;
        }

        return current;
    }

    private static SemanticBlock ReplaceTerminator(SemanticBlock block, SemanticStatement terminator) =>
        block with { Statements = block.Statements.SetItem(block.Statements.Length - 1, terminator) };

    /// <summary>
    /// IL2CPP 的嵌套 catch 活动异常栈（<c>ExceptionSupportStack&lt;Exception*, N&gt; __active_exceptions</c>，
    /// 见 <c>libil2cpp/utils/ExceptionSupportStack.h</c>）：
    /// <list type="bullet">
    /// <item>栈上连续数组 <c>m_Storage[N]</c>（8 字节指针元素，起始帧槽 <c>S</c>）与计数变量 <c>m_count</c>（局部 <c>C</c>）；</item>
    /// <item>进入 catch 时 <c>IL2CPP_PUSH_ACTIVE_EXCEPTION(ex)</c>：<c>store.unknown(ex, S, C &lt;&lt; 3); C = C + 1;</c>；</item>
    /// <item>catch 内 <c>IL2CPP_GET_ACTIVE_EXCEPTION</c>：<c>load.unknown(S, (C - 1) &lt;&lt; 3)</c>；</item>
    /// <item>离开 catch 时 <c>IL2CPP_POP_ACTIVE_EXCEPTION()</c>：<c>C = C - 1</c>。</item>
    /// </list>
    /// 按控制流（含异常边）做相对 <c>C</c> 的符号栈前向数据流：跟踪栈顶若干个压入的异常值（多处赋值的局部在压栈处落一次快照局部）。
    /// 当 <c>S</c> 从未逃逸且每一次 <c>load.unknown(S, idx &lt;&lt; 3)</c> 都唯一解到确定的异常值时，全部读换成该值、删除压栈写，
    /// 计数变量 <c>C</c> 随之由死局部消除自动清空。支持任意嵌套层数与循环内 catch。
    /// </summary>
    internal static CxxLandingPadFoldingResult FoldActiveExceptionStacks(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var assignCounts = new Dictionary<int, int>();
        var maxLocal = -1;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
            }

            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (local.Id > maxLocal)
                {
                    maxLocal = local.Id;
                }
            }
        }

        // 0. 收集只读栈指针表（同一帧槽仅写入唯一帧地址且未逃逸：如 CustomConsentClient 把异常栈基址存到 sp+24/40/56）。
        var pointerTable = CollectReadOnlyFramePointerTable(method, definitions);

        // 1. 收集所有按 `idx << 3`（8 字节 __active_exceptions）或 `idx << 2`（4 字节 __leave_targets）索引的帧写。
        var storesBySlot = new Dictionary<(FrameSlot Slot, int Stride), List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryIndexedFrameStore(store, definitions, out var slot, out var stride, out var value, out var indexExpr, pointerTable))
                {
                    var key = (slot, stride);
                    if (!storesBySlot.TryGetValue(key, out var list))
                    {
                        storesBySlot[key] = list = [];
                    }

                    list.Add((block.Id, index, store, value, indexExpr));
                }
            }
        }

        // 同时补收被 clang 常量折叠掉下标 0 的压栈写（`store.unknown(caught, S, 0)`），只要同槽存在读栈或常量异常写。
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && !TryIndexedFrameStore(store, definitions, out _, out _, out _, out _, pointerTable)
                    && TryDirectFrameStore(store, definitions, out var directSlot, out var directVal, pointerTable))
                {
                    if (storesBySlot.TryGetValue((directSlot, 8), out var excList)
                        && (IsCaughtValue(directVal, definitions) || IsExceptionTyped(directVal)))
                    {
                        excList.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                    else if (storesBySlot.TryGetValue((directSlot, 4), out var leaveList)
                        && SemanticConstants.TryInt64(directVal, out _))
                    {
                        leaveList.Add((block.Id, index, store, directVal, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence)));
                    }
                }
            }
        }

        if (storesBySlot.Count == 0)
        {
            return new CxxLandingPadFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var nextLocal = maxLocal + 1;
        var expressionReplacements = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var statementReplacements = new Dictionary<SemanticStatement, SemanticStatement?>(ReferenceEqualityComparer.Instance);
        var folded = 0;

        foreach (var ((slot, stride), pushes) in storesBySlot)
        {
            if (stride == 8)
            {
                // 8 字节栈：至少有一次压入的是捕到的异常值（排除普通帧数组）。
                if (!pushes.Any(item => IsCaughtValue(item.Value, definitions) || IsExceptionTyped(item.Value)))
                {
                    continue;
                }
            }
            else if (stride == 4)
            {
                // 4 字节栈（IL2CPP __leave_targets）：所有压入值均为整型常量目标编号（排除普通 int 帧数组）。
                if (!pushes.All(item => SemanticConstants.TryInt64(item.Value, out _)))
                {
                    continue;
                }
            }
            else
            {
                continue;
            }

            // 先收集该槽位上的读栈，再识别计数器（含栈上 m_count 槽位）以便确定精确的 m_Storage 字节范围，
            // 避免按经验上限误把紧随 m_Storage 之后的 m_count 或相邻局部槽判成重叠别名。
            var loadsOnSlot = CollectLoadsOnSlot(method, slot, stride, definitions, pointerTable);

            // 4 字节 __leave_targets 必须有对应读栈（避免误删用户只写的临时 int[] 栈槽）。
            if (stride == 4 && loadsOnSlot.Count == 0)
            {
                continue;
            }

            // 识别计数局部 C：同块里 `idx = C` 且紧接 `C = idx + 1`（或直接用 `C` 作下标）；
            // 若叶子 catch 块无嵌套 try，clang 会把 `(c + 1) - 1` 化简成 `c` 并消掉 `c = c`，此时压栈和读栈同用局部 `C`；
            // 若计数 m_count 尚未提成局部、仍留在帧槽上（因同帧有变址写挡住了 FrameSlotPromotion），
            // 在确认该计数槽从未逃逸后，临时将其提升为局部再复用同一套符号栈求解。
            var indexedPushes = pushes.Where(p => p.IndexExpr is not SemanticExpression.Constant).ToList();
            var counterLocal = FindCounterLocal(indexedPushes.Count > 0 ? indexedPushes : pushes, blocks, loadsOnSlot, definitions, stride, pointerTable);
            FrameSlot? promotedCounterSlot = null;
            var workingMethod = method;
            var workingBlocks = blocks;
            var workingDefinitions = definitions;
            if (counterLocal is null)
            {
                if (FindCounterFrameSlot(indexedPushes.Count > 0 ? indexedPushes : pushes, method, blocks, definitions) is not { } counterSlot
                    || !VerifyCounterSlotUnescaped(method, counterSlot, definitions))
                {
                    continue;
                }

                promotedCounterSlot = counterSlot;
                var syntheticCounter = new SemanticExpression.Local(
                    nextLocal++,
                    null,
                    new TypeConstraint.Integer(32, Signedness.Signed, pushes[0].Store.Evidence),
                    pushes[0].Store.Evidence);
                counterLocal = syntheticCounter.Id;
                workingMethod = PromoteCounterSlot(method, counterSlot, syntheticCounter, definitions);
                workingBlocks = workingMethod.Blocks.ToDictionary(block => block.Id);
                workingDefinitions = SemanticDefinitions.Collect(workingMethod);
            }

            // 精确计算 m_Storage 区间：在 IL2CPP ExceptionSupportStack<T, N> 中 m_count 紧跟 m_Storage[N] 之后，
            // 故若计数槽已知且位于 slot 之后，区间恰好为 [slot, counterSlot)；否则先核验槽 0（并结合实际压栈深度复核）。
            var stackSpanBytes = promotedCounterSlot is { } cs
                && cs.FrameId == slot.FrameId
                && cs.Offset > slot.Offset
                && cs.Offset - slot.Offset <= stride * 32L
                    ? cs.Offset - slot.Offset
                    : Math.Max(1, Math.Min(pushes.Count, 8)) * (long)stride;
            if (!VerifySlotUnescaped(method, slot, stride, stackSpanBytes, definitions, pointerTable, loadsOnSlot))
            {
                continue;
            }

            // 仅写不读（catch 内没有 rethrow，IL2CPP_GET_ACTIVE_EXCEPTION 未出现）：整张异常栈纯属死记账，直接删压栈写即可。
            if (loadsOnSlot.Count == 0)
            {
                if (promotedCounterSlot is { } deadCounterSlot)
                {
                    var deadCounterLocal = new SemanticExpression.Local(
                        counterLocal.Value,
                        null,
                        new TypeConstraint.Integer(32, Signedness.Signed, pushes[0].Store.Evidence),
                        pushes[0].Store.Evidence);
                    RecordCounterSlotPromotion(method, deadCounterSlot, deadCounterLocal, definitions, statementReplacements, expressionReplacements, ref folded);
                }

                foreach (var push in pushes)
                {
                    statementReplacements[push.Store] = null;
                    folded++;
                }

                continue;
            }

            // 如果某些压入的值不是单赋值局部（或是非局部表达式），在压栈处创建只赋值一次的快照局部（整数常量直接透传，无需快照）。
            var pushValues = new Dictionary<SemanticStatement, (SemanticExpression Value, SemanticStatement? Replacement)>(ReferenceEqualityComparer.Instance);
            foreach (var push in pushes)
            {
                if (push.Value is SemanticExpression.Constant
                    || (push.Value is SemanticExpression.Local local && assignCounts.GetValueOrDefault(local.Id) == 1))
                {
                    pushValues[push.Store] = (push.Value, null);
                }
                else
                {
                    var snap = new SemanticExpression.Local(nextLocal++, null, push.Value.Type, push.Store.Evidence);
                    pushValues[push.Store] = (snap, new SemanticStatement.Assign(snap, push.Value, push.Store.Evidence));
                }
            }

            // 2. 在 CFG（含异常边）上运行相对 counterLocal 的符号栈前向数据流。
            // 若该槽上所有读都唯一解出，整张栈（读 + 压栈写 + 计数槽）一并消除；
            // 若仅部分读唯一解出（例如外层异步状态机 SetException 支路暂未解出，而内层 catch 的 rethrow 已唯一确定），
            // 则仍替换已唯一解出的读，同时保留压栈写与计数槽，留待后续状态机/死槽清理收尾。
            var allResolved = SolveActiveExceptionStack(workingMethod, workingBlocks, slot, stride, counterLocal.Value, workingDefinitions, pointerTable, pushValues, loadsOnSlot, out var resolvedLoads);
            if (resolvedLoads.Count == 0)
            {
                continue;
            }

            if (allResolved)
            {
                if (promotedCounterSlot is { } liveCounterSlot)
                {
                    var liveCounterLocal = new SemanticExpression.Local(
                        counterLocal.Value,
                        null,
                        new TypeConstraint.Integer(32, Signedness.Signed, pushes[0].Store.Evidence),
                        pushes[0].Store.Evidence);
                    RecordCounterSlotPromotion(method, liveCounterSlot, liveCounterLocal, definitions, statementReplacements, expressionReplacements, ref folded);
                }

                foreach (var (load, replacement) in resolvedLoads)
                {
                    expressionReplacements[load] = replacement;
                    folded++;
                }

                foreach (var push in pushes)
                {
                    statementReplacements[push.Store] = pushValues[push.Store].Replacement;
                    folded++;
                }
            }
            else
            {
                // 部分替换时压栈写必须保留，只替换解析结果直接引用现成单赋值局部（无需新插快照语句）的读。
                var syntheticSnaps = pushValues.Values
                    .Where(item => item.Replacement is not null)
                    .Select(item => item.Value)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var (load, replacement) in resolvedLoads)
                {
                    if (replacement is SemanticExpression.Local resolvedLocal && syntheticSnaps.Contains(resolvedLocal.Id))
                    {
                        continue;
                    }

                    expressionReplacements[load] = replacement;
                    folded++;
                }
            }
        }

        if (folded == 0)
        {
            return new CxxLandingPadFoldingResult(method, 0);
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statementReplacements.TryGetValue(statement, out var replacement))
                {
                    changed = true;
                    if (replacement is not null)
                    {
                        statements.Add(replacement);
                    }

                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
                    expressionReplacements.TryGetValue(expression, out var target) ? target : expression);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return new CxxLandingPadFoldingResult(
            SemanticReachability.KeepReachable(method, rewrittenBlocks),
            folded);
    }

    private static bool IsExceptionTyped(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference { Type: { } key }
        && (key.Name.EndsWith("Exception", StringComparison.Ordinal) || key.Name == "Exception");

    /// <summary>收集只读栈指针表：同一帧槽仅写入唯一帧地址且自身从未被取地址交出给调用或间接写。</summary>
    private static Dictionary<FrameSlot, FrameSlot> CollectReadOnlyFramePointerTable(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var table = new Dictionary<FrameSlot, FrameSlot?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryDirectFrameStore(store, definitions, out var ptrSlot, out var storedVal))
            {
                if (TryFrameAddress(storedVal, definitions, out var targetSlot))
                {
                    if (!table.TryGetValue(ptrSlot, out var existing))
                    {
                        table[ptrSlot] = targetSlot;
                    }
                    else if (existing != targetSlot)
                    {
                        table[ptrSlot] = null;
                    }
                }
                else if (table.ContainsKey(ptrSlot))
                {
                    table[ptrSlot] = null;
                }
            }
        }

        if (table.Count == 0)
        {
            return [];
        }

        // 若某指针槽本身被传给调用或写入其它地方，不作为只读指针表。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Call call)
                {
                    foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                    {
                        if (TryFrameAddress(arg, definitions, out var passed) && table.ContainsKey(passed))
                        {
                            table[passed] = null;
                        }
                    }
                }
                else if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                    && name.StartsWith("call.", StringComparison.Ordinal))
                {
                    foreach (var arg in callIntrinsic.Arguments)
                    {
                        if (TryFrameAddress(arg, definitions, out var passed) && table.ContainsKey(passed))
                        {
                            table[passed] = null;
                        }
                    }
                }
            }
        }

        var result = new Dictionary<FrameSlot, FrameSlot>();
        foreach (var (k, v) in table)
        {
            if (v is { } target)
            {
                result[k] = target;
            }
        }

        return result;
    }

    /// <summary>识别 <c>store.unknown(val, frameBase, idx &lt;&lt; 2|3)</c> 或 <c>store.unknown(val, frameBase + (idx &lt;&lt; 2|3))</c>。</summary>
    private static bool TryIndexedFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out int stride,
        out SemanticExpression value,
        out SemanticExpression indexExpr,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        stride = 0;
        value = null!;
        indexExpr = null!;
        if (store.Arguments.Length == 3
            && TryFrameAddress(store.Arguments[1], definitions, out slot, pointerTable)
            && TryScaledIndex(store.Arguments[2], definitions, out indexExpr, out stride))
        {
            value = store.Arguments[0];
            return true;
        }

        if (store.Arguments.Length == 2
            && TryFramePlusScaledIndex(store.Arguments[1], definitions, out slot, out indexExpr, out stride, pointerTable))
        {
            value = store.Arguments[0];
            return true;
        }

        return false;
    }

    private static bool TryIndexedFrameLoad(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out int stride,
        out SemanticExpression indexExpr,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        stride = 0;
        indexExpr = null!;
        if (load.Name != "load.unknown")
        {
            return false;
        }

        if (load.Arguments.Length == 2
            && TryFrameAddress(load.Arguments[0], definitions, out slot, pointerTable)
            && TryScaledIndex(load.Arguments[1], definitions, out indexExpr, out stride))
        {
            return true;
        }

        if (load.Arguments.Length == 1
            && TryFramePlusScaledIndex(load.Arguments[0], definitions, out slot, out indexExpr, out stride, pointerTable))
        {
            return true;
        }

        return false;
    }

    private static bool TryFramePlusScaledIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out SemanticExpression indexExpr,
        out int stride,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        indexExpr = null!;
        stride = 0;
        var current = PeelSingleDef(expression, definitions);
        if ((current is SemanticExpression.Binary { Operator: "+" or "add", Left: var addLeft, Right: var addRight }
                ? (addLeft, addRight)
                : current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var ptrLeft, var ptrRight] }
                    ? (ptrLeft, ptrRight)
                    : ((SemanticExpression?)null, (SemanticExpression?)null)) is ({ } left, { } right))
        {
            if (TryFrameAddress(left, definitions, out slot, pointerTable) && TryScaledIndex(right, definitions, out indexExpr, out stride))
            {
                return true;
            }

            if (TryFrameAddress(right, definitions, out slot, pointerTable) && TryScaledIndex(left, definitions, out indexExpr, out stride))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryScaledIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression indexExpr,
        out int stride)
    {
        indexExpr = null!;
        stride = 0;
        var current = PeelSingleDef(expression, definitions);
        while (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } cast)
        {
            current = PeelSingleDef(cast.Operand, definitions);
        }

        if (current is SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount }
            && SemanticConstants.TryInt64(amount, out var shift)
            && shift is 2 or 3)
        {
            indexExpr = StripIndexCast(shifted);
            stride = 1 << (int)shift;
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "*", Left: var mulLeft, Right: var mulRight })
        {
            if (SemanticConstants.TryInt64(mulRight, out var rightScale) && rightScale is 4 or 8)
            {
                indexExpr = StripIndexCast(mulLeft);
                stride = (int)rightScale;
                return true;
            }

            if (SemanticConstants.TryInt64(mulLeft, out var leftScale) && leftScale is 4 or 8)
            {
                indexExpr = StripIndexCast(mulRight);
                stride = (int)leftScale;
                return true;
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz" or "arm64.ubfiz", Arguments: [var inner, var lsbArg, var widthArg] }
            && SemanticConstants.TryInt64(lsbArg, out var lsb) && lsb is 2 or 3
            && SemanticConstants.TryInt64(widthArg, out var width) && width == 32)
        {
            indexExpr = StripIndexCast(inner);
            stride = 1 << (int)lsb;
            return true;
        }

        return false;
    }

    private static SemanticExpression StripIndexCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } cast)
        {
            current = cast.Operand;
        }

        return current;
    }

    private static SemanticExpression PeelSingleDef(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined); depth++)
        {
            current = defined;
        }

        return current;
    }

    private static int? FindCounterLocal(
        List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)> pushes,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<SemanticExpression.RuntimeIntrinsic> loadsOnSlot,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int stride,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable)
    {
        int? common = null;
        int? commonIndexSource = null;
        var allSameIndexSource = true;
        foreach (var push in pushes)
        {
            if (!blocks.TryGetValue(push.BlockId, out var block))
            {
                return null;
            }

            int? counter = null;
            if (push.IndexExpr is SemanticExpression.Local indexLocal)
            {
                // 回溯同块里 `indexLocal = C` 的定义。
                var sourceId = indexLocal.Id;
                for (var i = push.Index - 1; i >= 0; i--)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: SemanticExpression.Local rhs }
                        && assigned.Id == sourceId)
                    {
                        sourceId = rhs.Id;
                        break;
                    }
                }

                if (commonIndexSource is null)
                {
                    commonIndexSource = sourceId;
                }
                else if (commonIndexSource.Value != sourceId)
                {
                    allSameIndexSource = false;
                }

                // 在整块内查找 `C = indexLocal + 1` 或 `tmp = indexLocal + 1; C = tmp`（不限于硬编码的 ±6 行窗口；遇到 C 的无关覆写停止）。
                var plusOneLocals = new HashSet<int>();
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs })
                    {
                        continue;
                    }

                    if (TryAddConstant(rhs, indexLocal.Id, out var delta) && delta == 1
                        || TryAddConstant(rhs, sourceId, out delta) && delta == 1)
                    {
                        if (assigned.Id == sourceId)
                        {
                            counter = sourceId;
                            break;
                        }

                        plusOneLocals.Add(assigned.Id);
                    }
                    else if (rhs is SemanticExpression.Local rhsLocal && plusOneLocals.Contains(rhsLocal.Id) && assigned.Id == sourceId)
                    {
                        counter = sourceId;
                        break;
                    }
                }
            }
            else
            {
                allSameIndexSource = false;
            }

            if (counter is not null)
            {
                if (common is null)
                {
                    common = counter;
                }
                else if (common.Value != counter.Value)
                {
                    common = -1;
                }
            }
            else
            {
                common = -1;
            }
        }

        // localId == 0 是完全合法的局部编号（旧版 `common is > 0` 漏掉 0 号局部）。
        if (common is >= 0)
        {
            return common;
        }

        // 叶子 catch 无嵌套 try 时，clang 把 `c_next = c + 1; load(S, (c_next - 1) << k); c = c_next - 1`
        // 代数化简为 `store(ex, S, c << k); ...; load(S, c << k)`（消掉 `c = c`）：
        // 若所有压栈与读栈均以同一局部 C（或 C ± 常数）作下标，仍交由 SolveActiveExceptionStack 做精确符号数据流验证。
        if (allSameIndexSource
            && commonIndexSource is { } candidate
            && loadsOnSlot.Count > 0
            && loadsOnSlot.All(load =>
                (TryIndexedFrameLoad(load, definitions, out _, out var loadStride, out var loadIdx, pointerTable)
                    && loadStride == stride
                    && IsLocalPlusConst(loadIdx, candidate, definitions, 0))
                || TryDirectFrameLoad(load, definitions, out _, pointerTable)))
        {
            return candidate;
        }

        return null;
    }

    private static bool IsLocalPlusConst(
        SemanticExpression expression,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 8)
        {
            return false;
        }

        var current = StripIndexCast(expression);
        switch (current)
        {
            case SemanticExpression.Local local:
                return local.Id == localId
                    || (definitions.TryGetValue(local.Id, out var defined)
                        && IsLocalPlusConst(defined, localId, definitions, depth + 1));
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r }:
                return (IsLocalPlusConst(l, localId, definitions, depth + 1) && SemanticConstants.TryInt64(r, out _))
                    || (IsLocalPlusConst(r, localId, definitions, depth + 1) && SemanticConstants.TryInt64(l, out _));
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var l, Right: var r }:
                return IsLocalPlusConst(l, localId, definitions, depth + 1) && SemanticConstants.TryInt64(r, out _);
            default:
                return false;
        }
    }

    private static bool TryDirectFrameLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var args }
            || args.Length is < 1 or > 2)
        {
            return false;
        }

        if (args.Length == 1)
        {
            return TryFrameAddress(args[0], definitions, out slot, pointerTable);
        }

        if (TryFrameAddress(args[0], definitions, out var basis, pointerTable)
            && SemanticConstants.TryInt64(args[1], out var offset))
        {
            slot = new FrameSlot(basis.FrameId, basis.Offset + offset);
            return true;
        }

        return false;
    }

    private static bool TryDirectFrameStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot,
        out SemanticExpression value,
        IReadOnlyDictionary<FrameSlot, FrameSlot>? pointerTable = null)
    {
        slot = default;
        value = null!;
        if (store.Name != "store.unknown" || store.Arguments.Length is < 2 or > 3)
        {
            return false;
        }

        value = store.Arguments[0];
        if (store.Arguments.Length == 2)
        {
            return TryFrameAddress(store.Arguments[1], definitions, out slot, pointerTable);
        }

        if (TryFrameAddress(store.Arguments[1], definitions, out var basis, pointerTable)
            && SemanticConstants.TryInt64(store.Arguments[2], out var offset))
        {
            slot = new FrameSlot(basis.FrameId, basis.Offset + offset);
            return true;
        }

        return false;
    }

    /// <summary>识别仍留在帧槽上的 <c>m_count</c>：所有压栈下标均可溯源至同一帧槽 <c>C</c> 的读，且方法内存在对应的 <c>C = c + 1</c> 写回。</summary>
    private static FrameSlot? FindCounterFrameSlot(
        List<(int BlockId, int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression IndexExpr)> pushes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (!allAssigns.TryGetValue(target.Id, out var list))
                {
                    allAssigns[target.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        FrameSlot? common = null;
        foreach (var push in pushes)
        {
            if (!blocks.TryGetValue(push.BlockId, out var block))
            {
                return null;
            }

            if (!TryResolveCounterSlot(push.IndexExpr, block, push.Index, allAssigns, definitions, [], out var candidate))
            {
                return null;
            }

            if (common is null)
            {
                common = candidate;
            }
            else if (common.Value != candidate)
            {
                return null;
            }
        }

        if (common is not { } counterSlot)
        {
            return null;
        }

        // 验证方法内确实存在将 counterSlot 加 1 写回的压栈计数更新（排除只读帧槽的巧合）。
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.StoreIntrinsic store
                    && TryDirectFrameStore(store, definitions, out var storeSlot, out var storedValue)
                    && storeSlot == counterSlot
                    && IsCounterIncrement(storedValue, counterSlot, block, i, allAssigns, definitions, []))
                {
                    return counterSlot;
                }
            }
        }

        return null;
    }

    private static SemanticExpression PeelCounterCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
               {
                   Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast" or "truncate",
                   Operand: var inner
               })
        {
            current = inner;
        }

        return current;
    }

    private static bool TryResolveCounterSlot(
        SemanticExpression expression,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited,
        out FrameSlot slot)
    {
        slot = default;
        var current = PeelCounterCast(expression);
        if (TryDirectFrameLoad(current, definitions, out slot))
        {
            return true;
        }

        if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
        {
            return false;
        }

        if (block is not null)
        {
            for (var i = beforeIndex - 1; i >= 0; i--)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs }
                    && assigned.Id == local.Id)
                {
                    return TryResolveCounterSlot(rhs, block, i, allAssigns, definitions, visited, out slot);
                }
            }
        }

        if (!allAssigns.TryGetValue(local.Id, out var assigns) || assigns.Count == 0)
        {
            return false;
        }

        FrameSlot? found = null;
        foreach (var rhs in assigns)
        {
            if (!TryResolveCounterSlot(rhs, null, 0, allAssigns, definitions, [.. visited], out var branchSlot))
            {
                return false;
            }

            if (found is null)
            {
                found = branchSlot;
            }
            else if (found.Value != branchSlot)
            {
                return false;
            }
        }

        if (found is { } resolved)
        {
            slot = resolved;
            return true;
        }

        return false;
    }

    private static bool IsCounterIncrement(
        SemanticExpression expression,
        FrameSlot counterSlot,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited)
    {
        var current = PeelCounterCast(expression);
        if (current is SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(right, out var rd) && rd == 1
                && TryResolveCounterSlot(left, block, beforeIndex, allAssigns, definitions, [], out var ls)
                && ls == counterSlot)
            {
                return true;
            }

            if (SemanticConstants.TryInt64(left, out var ld) && ld == 1
                && TryResolveCounterSlot(right, block, beforeIndex, allAssigns, definitions, [], out var rs)
                && rs == counterSlot)
            {
                return true;
            }
        }

        if (current is SemanticExpression.Local local && visited.Add(local.Id))
        {
            if (block is not null)
            {
                for (var i = beforeIndex - 1; i >= 0; i--)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs }
                        && assigned.Id == local.Id)
                    {
                        return IsCounterIncrement(rhs, counterSlot, block, i, allAssigns, definitions, visited);
                    }
                }
            }

            if (allAssigns.TryGetValue(local.Id, out var assigns))
            {
                foreach (var rhs in assigns)
                {
                    if (IsCounterIncrement(rhs, counterSlot, null, 0, allAssigns, definitions, [.. visited]))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool VerifyCounterSlotUnescaped(
        SemanticMethod method,
        FrameSlot counterSlot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                if (TryDirectFrameStore(store, definitions, out var storeSlot, out _) && storeSlot == counterSlot)
                {
                    continue;
                }

                foreach (var arg in store.Arguments)
                {
                    if (TryFrameAddress(arg, definitions, out var other) && other == counterSlot)
                    {
                        return false;
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed) && passed == counterSlot)
                            {
                                return false;
                            }
                        }

                        if (call.StructureReturn is { } sret && TryFrameAddress(sret, definitions, out var sretSlot) && sretSlot == counterSlot)
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                        when name.StartsWith("call.", StringComparison.Ordinal):
                        foreach (var arg in callIntrinsic.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed) && passed == counterSlot)
                            {
                                return false;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } compoundLoad:
                        if (compoundLoad.Arguments.Length >= 1
                            && TryFrameAddress(compoundLoad.Arguments[0], definitions, out var cBase)
                            && cBase == counterSlot)
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        when !TryDirectFrameLoad(load, definitions, out var ls) || ls != counterSlot:
                        if (load.Arguments.Length >= 1
                            && TryFrameAddress(load.Arguments[0], definitions, out var otherBase)
                            && otherBase == counterSlot)
                        {
                            return false;
                        }

                        break;
                }
            }
        }

        return true;
    }

    private static SemanticMethod PromoteCounterSlot(
        SemanticMethod method,
        FrameSlot counterSlot,
        SemanticExpression.Local counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryDirectFrameStore(store, definitions, out var storeSlot, out var value)
                    && storeSlot == counterSlot)
                {
                    var mappedValue = SemanticExpressionRewrite.Expression(value, expr =>
                        TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                    statements.Add(new SemanticStatement.Assign(counterLocal, mappedValue, store.Evidence));
                    changed = true;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expr =>
                    TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static void RecordCounterSlotPromotion(
        SemanticMethod method,
        FrameSlot counterSlot,
        SemanticExpression.Local counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<SemanticStatement, SemanticStatement?> statementReplacements,
        Dictionary<SemanticExpression, SemanticExpression> expressionReplacements,
        ref int folded)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryDirectFrameStore(store, definitions, out var storeSlot, out var value)
                && storeSlot == counterSlot)
            {
                var mappedValue = SemanticExpressionRewrite.Expression(value, expr =>
                    TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot ? counterLocal : expr);
                statementReplacements[store] = new SemanticStatement.Assign(counterLocal, mappedValue, store.Evidence);
                folded++;
                continue;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (TryDirectFrameLoad(expr, definitions, out var ls) && ls == counterSlot)
                {
                    expressionReplacements[expr] = counterLocal;
                    folded++;
                }
            }
        }
    }

    private static bool TryAddConstant(SemanticExpression expression, int localId, out long delta)
    {
        delta = 0;
        if (expression is SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right })
        {
            if (StripIndexCast(left) is SemanticExpression.Local l && l.Id == localId && SemanticConstants.TryInt64(right, out delta))
            {
                return true;
            }

            if (StripIndexCast(right) is SemanticExpression.Local r && r.Id == localId && SemanticConstants.TryInt64(left, out delta))
            {
                return true;
            }
        }
        else if (expression is SemanticExpression.Binary { Operator: "-" or "sub", Left: var subLeft, Right: var subRight }
            && StripIndexCast(subLeft) is SemanticExpression.Local sl && sl.Id == localId
            && SemanticConstants.TryInt64(subRight, out var sub))
        {
            delta = -sub;
            return true;
        }

        return false;
    }

    private static bool OverlapsStackRange(FrameSlot candidate, FrameSlot stackBase, long spanBytes, int stride, int accessBytes = 8)
    {
        if (candidate.FrameId != stackBase.FrameId)
        {
            return false;
        }

        var width = accessBytes > 0 ? accessBytes : stride;
        return candidate.Offset < stackBase.Offset + spanBytes
            && candidate.Offset + width > stackBase.Offset;
    }

    private static bool IsValidStackValue(SemanticExpression value, int stride, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        stride == 8
            ? IsCaughtValue(value, definitions) || IsExceptionTyped(value)
            : SemanticConstants.TryInt64(value, out _);

    private static List<SemanticExpression.RuntimeIntrinsic> CollectLoadsOnSlot(
        SemanticMethod method,
        FrameSlot slot,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable)
    {
        var loads = new List<SemanticExpression.RuntimeIntrinsic>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
                {
                    if (TryIndexedFrameLoad(load, definitions, out var loadSlot, out var loadStride, out _, pointerTable)
                        && loadSlot == slot
                        && loadStride == stride)
                    {
                        loads.Add(load);
                    }
                    else if (TryDirectFrameLoad(load, definitions, out var directLoadSlot, pointerTable)
                        && directLoadSlot == slot)
                    {
                        // 常量折叠的 0 号槽直接读 `load.unknown(S, 0)`：作为栈读纳入符号求解，而非拒绝。
                        loads.Add(load);
                    }
                }
            }
        }

        return loads;
    }

    private static bool VerifySlotUnescaped(
        SemanticMethod method,
        FrameSlot slot,
        int stride,
        long spanBytes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable,
        IReadOnlyList<SemanticExpression.RuntimeIntrinsic> loads)
    {
        var trackedLoads = new HashSet<SemanticExpression>(loads, ReferenceEqualityComparer.Instance);

        // 检查是否有任何调用、存储或非索引/重叠偏移访存把槽区间 [S, S + spanBytes) 交了出去或与常量偏移槽别名。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                if (TryIndexedFrameStore(store, definitions, out var storeSlot, out var storeStride, out _, out _, pointerTable)
                    && storeSlot == slot
                    && storeStride == stride)
                {
                    continue;
                }

                // clang 把 0 号下标 `0 << k` 常量折叠成 `store.unknown(val, S, 0)`：这是本栈的 0 号压栈，不是逃逸。
                if (TryDirectFrameStore(store, definitions, out var directSlot, out var directVal, pointerTable)
                    && directSlot == slot
                    && IsValidStackValue(directVal, stride, definitions))
                {
                    continue;
                }

                // 只读帧指针表把 S 写入 ptrSlot（ptrSlot 自身未逃逸且只用于间接定位 S）：允许。
                if (TryDirectFrameStore(store, definitions, out var ptrDest, out var ptrVal)
                    && pointerTable.TryGetValue(ptrDest, out var mappedTarget)
                    && mappedTarget == slot
                    && TryFrameAddress(ptrVal, definitions, out var srcSlot)
                    && srcSlot == slot)
                {
                    continue;
                }

                // 任意其它写到槽区间 [S, S + span)（或把 S 区间内地址当值存走）均视作逃逸/重叠别名。
                if (TryDirectFrameStore(store, definitions, out var otherDest, out _, pointerTable)
                    && OverlapsStackRange(otherDest, slot, spanBytes, stride, store.AccessWidth))
                {
                    return false;
                }

                foreach (var arg in store.Arguments)
                {
                    if (TryFrameAddress(arg, definitions, out var other, pointerTable)
                        && OverlapsStackRange(other, slot, spanBytes, stride, stride))
                    {
                        return false;
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed, pointerTable)
                                && OverlapsStackRange(passed, slot, spanBytes, stride, stride))
                            {
                                return false;
                            }
                        }

                        if (call.StructureReturn is { } sret
                            && TryFrameAddress(sret, definitions, out var sretSlot, pointerTable)
                            && OverlapsStackRange(sretSlot, slot, spanBytes, stride, stride))
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name } callIntrinsic
                        when name.StartsWith("call.", StringComparison.Ordinal):
                        foreach (var arg in callIntrinsic.Arguments)
                        {
                            if (TryFrameAddress(arg, definitions, out var passed, pointerTable)
                                && OverlapsStackRange(passed, slot, spanBytes, stride, stride))
                            {
                                return false;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } otherLoad
                        when !trackedLoads.Contains(otherLoad):
                        if (TryDirectFrameLoad(otherLoad, definitions, out var otherLoadSlot, pointerTable)
                            && OverlapsStackRange(otherLoadSlot, slot, spanBytes, stride, otherLoad.AccessWidth))
                        {
                            return false;
                        }

                        if (otherLoad.Arguments.Length >= 1
                            && TryFrameAddress(otherLoad.Arguments[0], definitions, out var loadBase, pointerTable)
                            && OverlapsStackRange(loadBase, slot, spanBytes, stride, otherLoad.AccessWidth))
                        {
                            return false;
                        }

                        break;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 符号异常栈状态：
    /// <c>Slots[rel]</c> 表示相对于当前 <c>counterLocal</c> 偏移 <c>rel</c> 的槽位里存的值（<c>rel = -1</c> 即栈顶 <c>m_Storage[m_count - 1]</c>，<c>null</c> 表示冲突）；
    /// <c>LocalRel[id]</c> 表示局部 <c>id</c> 当前等于 <c>counterLocal + rel</c>；
    /// <c>CounterValue</c> 在计数为精确常量（如入口 0）时跟踪绝对深度，使常量折叠的下标 0 压栈/读栈能精确换算成 <c>rel = 0 - CounterValue</c>。
    /// </summary>
    private sealed class ActiveStackState
    {
        public Dictionary<int, SemanticExpression?> Slots { get; } = [];
        public Dictionary<int, int> LocalRel { get; } = [];
        public int? CounterValue { get; set; }

        public ActiveStackState Clone()
        {
            var copy = new ActiveStackState { CounterValue = CounterValue };
            foreach (var (k, v) in Slots)
            {
                copy.Slots[k] = v;
            }

            foreach (var (k, v) in LocalRel)
            {
                copy.LocalRel[k] = v;
            }

            return copy;
        }

        public bool MergeFrom(ActiveStackState incoming)
        {
            var changed = false;
            if (CounterValue != incoming.CounterValue && CounterValue is not null)
            {
                CounterValue = null;
                changed = true;
            }

            foreach (var key in Slots.Keys.ToList())
            {
                if (!incoming.Slots.TryGetValue(key, out var other))
                {
                    Slots.Remove(key);
                    changed = true;
                }
                else if (Slots[key] is { } current && (other is null || !SemanticDefinitions.StructurallyEqual(current, other)))
                {
                    Slots[key] = null;
                    changed = true;
                }
            }

            foreach (var key in LocalRel.Keys.ToList())
            {
                if (!incoming.LocalRel.TryGetValue(key, out var other) || other != LocalRel[key])
                {
                    LocalRel.Remove(key);
                    changed = true;
                }
            }

            return changed;
        }

        public void ShiftCounter(int delta)
        {
            if (delta == 0)
            {
                return;
            }

            if (CounterValue is { } cv)
            {
                CounterValue = cv + delta;
            }

            var nextSlots = new Dictionary<int, SemanticExpression?>(Slots.Count);
            foreach (var (k, v) in Slots)
            {
                var shifted = k - delta;
                if (shifted is >= -32 and <= 16)
                {
                    nextSlots[shifted] = v;
                }
            }

            Slots.Clear();
            foreach (var (k, v) in nextSlots)
            {
                Slots[k] = v;
            }

            var nextLocals = new Dictionary<int, int>(LocalRel.Count);
            foreach (var (k, v) in LocalRel)
            {
                nextLocals[k] = v - delta;
            }

            LocalRel.Clear();
            foreach (var (k, v) in nextLocals)
            {
                LocalRel[k] = v;
            }
        }
    }

    private static bool SolveActiveExceptionStack(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        FrameSlot slot,
        int stride,
        int counterLocal,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<FrameSlot, FrameSlot> pointerTable,
        Dictionary<SemanticStatement, (SemanticExpression Value, SemanticStatement? Replacement)> pushValues,
        List<SemanticExpression.RuntimeIntrinsic> loadsOnSlot,
        out Dictionary<SemanticExpression, SemanticExpression> resolvedLoads)
    {
        resolvedLoads = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var entryStates = new Dictionary<int, ActiveStackState>();
        var entry = new ActiveStackState { CounterValue = 0 };
        entry.LocalRel[counterLocal] = 0;
        entryStates[method.EntryBlockId] = entry;

        var worklist = new Queue<int>();
        var queued = new HashSet<int> { method.EntryBlockId };
        worklist.Enqueue(method.EntryBlockId);

        var loadResults = new Dictionary<SemanticExpression, (bool Conflict, SemanticExpression? Value)>(ReferenceEqualityComparer.Instance);
        var iterations = 0;
        var limit = Math.Max(256, method.Blocks.Count * 16);

        while (worklist.Count > 0 && iterations++ < limit)
        {
            var blockId = worklist.Dequeue();
            queued.Remove(blockId);
            if (!blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            var state = entryStates[blockId].Clone();
            state.LocalRel[counterLocal] = 0;

            foreach (var statement in block.Statements)
            {
                // 异常边可能在语句执行过程中触发：将当前状态传播给异常后继。
                if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var exc in block.ExceptionSuccessors)
                    {
                        Propagate(exc, state);
                    }
                }

                // 先求值语句里的读（包括变址栈顶读与常量折叠的下标 0 读）。
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
                    {
                        if (TryIndexedFrameLoad(load, definitions, out var loadSlot, out var loadStride, out var loadIndex, pointerTable)
                            && loadSlot == slot
                            && loadStride == stride)
                        {
                            RecordLoad(load, TryEvalRelative(loadIndex, state, out var rel) ? rel : (int?)null);
                        }
                        else if (TryDirectFrameLoad(load, definitions, out var directLoadSlot, pointerTable)
                            && directLoadSlot == slot)
                        {
                            RecordLoad(load, state.CounterValue is { } cv ? -cv : (int?)null);
                        }
                    }
                }

                // 再应用语句对栈或计数器的更新。
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && pushValues.TryGetValue(store, out var pushed))
                {
                    if (TryIndexedFrameStore(store, definitions, out var storeSlot, out var storeStride, out _, out var storeIndex, pointerTable)
                        && storeSlot == slot
                        && storeStride == stride)
                    {
                        if (TryEvalRelative(storeIndex, state, out var rel))
                        {
                            state.Slots[rel] = pushed.Value;
                        }
                        else
                        {
                            state.Slots.Clear();
                        }
                    }
                    else if (TryDirectFrameStore(store, definitions, out var directSlot, out _, pointerTable)
                        && directSlot == slot)
                    {
                        // 常量折叠的下标 0 压栈：计数已知时精确写入 rel = 0 - CounterValue，否则保守清空。
                        if (state.CounterValue is { } cv)
                        {
                            state.Slots[-cv] = pushed.Value;
                        }
                        else
                        {
                            state.Slots.Clear();
                        }
                    }
                }
                else if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } directStore
                    && TryDirectFrameStore(directStore, definitions, out var otherDirectSlot, out _, pointerTable)
                    && OverlapsStackRange(otherDirectSlot, slot, stride, directStore.AccessWidth))
                {
                    state.Slots.Clear();
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (target.Id == counterLocal)
                    {
                        if (TryEvalRelative(value, state, out var delta))
                        {
                            state.ShiftCounter(delta);
                            state.LocalRel[counterLocal] = 0;
                        }
                        else if (SemanticConstants.TryInt64(value, out var constCounter)
                            && constCounter is >= int.MinValue and <= int.MaxValue)
                        {
                            var nextCv = (int)constCounter;
                            if (state.CounterValue is { } prevCv && SafeNumerics.TrySubInt32(nextCv, prevCv, out var shiftDelta))
                            {
                                state.ShiftCounter(shiftDelta);
                            }
                            else
                            {
                                state.Slots.Clear();
                                state.LocalRel.Clear();
                            }

                            state.CounterValue = nextCv;
                            state.LocalRel[counterLocal] = 0;
                        }
                        else
                        {
                            state.Slots.Clear();
                            state.LocalRel.Clear();
                            state.CounterValue = null;
                            state.LocalRel[counterLocal] = 0;
                        }
                    }
                    else
                    {
                        if (TryEvalRelative(value, state, out var rel))
                        {
                            state.LocalRel[target.Id] = rel;
                        }
                        else
                        {
                            state.LocalRel.Remove(target.Id);
                        }
                    }
                }

                void RecordLoad(SemanticExpression loadExpr, int? rel)
                {
                    SemanticExpression? found = null;
                    if (rel is { } r && state.Slots.TryGetValue(r, out var held) && held is not null)
                    {
                        found = held;
                    }

                    if (!loadResults.TryGetValue(loadExpr, out var previous))
                    {
                        loadResults[loadExpr] = (found is null, found);
                    }
                    else if (found is null || previous.Conflict || previous.Value is null || !SemanticDefinitions.StructurallyEqual(previous.Value, found))
                    {
                        loadResults[loadExpr] = (true, null);
                    }
                }
            }

            foreach (var succ in SemanticReachability.StatementSuccessors(block))
            {
                Propagate(succ, state);
            }
        }

        if (iterations >= limit)
        {
            return false;
        }

        foreach (var load in loadsOnSlot)
        {
            if (loadResults.TryGetValue(load, out var result) && !result.Conflict && result.Value is not null)
            {
                resolvedLoads[load] = result.Value;
            }
        }

        return resolvedLoads.Count == loadsOnSlot.Count;

        void Propagate(int targetBlock, ActiveStackState outgoing)
        {
            if (!entryStates.TryGetValue(targetBlock, out var existing))
            {
                entryStates[targetBlock] = outgoing.Clone();
                if (queued.Add(targetBlock))
                {
                    worklist.Enqueue(targetBlock);
                }
            }
            else if (existing.MergeFrom(outgoing) && queued.Add(targetBlock))
            {
                worklist.Enqueue(targetBlock);
            }
        }
    }

    private static bool TryEvalRelative(SemanticExpression expression, ActiveStackState state, out int rel, int depth = 0)
    {
        rel = 0;
        if (depth >= 32)
        {
            return false;
        }

        var current = StripIndexCast(expression);
        switch (current)
        {
            case SemanticExpression.Local local:
                return state.LocalRel.TryGetValue(local.Id, out rel);
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right }:
                if (TryEvalRelative(left, state, out var leftRel, depth + 1)
                    && SemanticConstants.TryInt64(right, out var rightConst)
                    && rightConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TryAddInt32(leftRel, (int)rightConst, out rel))
                {
                    return true;
                }

                if (TryEvalRelative(right, state, out var rightRel, depth + 1)
                    && SemanticConstants.TryInt64(left, out var leftConst)
                    && leftConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TryAddInt32(rightRel, (int)leftConst, out rel))
                {
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var subLeft, Right: var subRight }
                when TryEvalRelative(subLeft, state, out var subRel, depth + 1)
                    && SemanticConstants.TryInt64(subRight, out var subConst)
                    && subConst is >= int.MinValue and <= int.MaxValue
                    && SafeNumerics.TrySubInt32(subRel, (int)subConst, out rel):
                return true;
            default:
                return false;
        }
    }
}
