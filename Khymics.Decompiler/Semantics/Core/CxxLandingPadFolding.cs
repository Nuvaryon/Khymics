using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record CxxLandingPadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// Itanium personality 落地点在没有 LSDA 异常边时也会留下调用：
/// <c>x = __cxa_begin_catch; y = *x; store(y, fp, off); _Unwind_Resume(fp+off)</c>。
///
/// <see cref="FinallyHandlerFolding"/> 只走 <c>ExceptionSuccessors</c>，Outline /
/// 大方法里 clang 常把 personality 编成普通调用。这一趟不依赖异常边，只认
/// 2020–6000 各版本同一套 <c>__cxa_*</c> ABI：wrapper 在偏移 0，异常对象溢出
/// 到帧槽。帧槽地址也可能传给用户调用，只有已确认的展开调用可以删除。
///
/// 另外三件跨版本确定的事：
/// <list type="bullet">
/// <item>落地点选择子 <c>if (sel != 1)</c>：<c>== 1</c> 那臂以 <c>begin_catch</c> 开头，
/// 另一臂是外来 C++ 异常，托管代码走不到；</item>
/// <item>仅在已绑定展开目标时移除参数全是破坏寄存器 / Default 的调用；</item>
/// <item><c>x = load(fp, off); if (x == null) 续流 else throw x</c> 是
/// <c>RETHROW_IF_UNHANDLED</c>。正常路槽里是 0，异常路再抛。混汇时克隆 F。</item>
/// </list>
///
/// 不改写 <c>begin_catch</c> 本身——结构化还靠它认 catch 入口。只删帧溢出和
/// 对着那些槽的 personality 调用。落地点只剩 personality 残渣时，把指过去的
/// 异常边摘掉，归约才不会被每条 invoke 上的 <c>exc B*</c> 拖成 Goto。
/// </summary>
public static partial class CxxLandingPadFolding
{
    public static CxxLandingPadFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var activeStacks = FoldActiveExceptionStacks(method);
        method = activeStacks.Method;
        var foreignArms = FoldForeignExceptionRethrowArms(method);
        method = foreignArms.Method;
        var unwrappedThrows = UnwrapPointerCastThrows(method);
        method = unwrappedThrows.Method;
        var baseFolded = activeStacks.Folded + foreignArms.Folded + unwrappedThrows.Folded;

        var definitions = SemanticDefinitions.Collect(method);
        var landings = LandingBlocks(method);
        var spills = PersonalitySpills(method, definitions, landings);
        var hasBegin = HasBeginCatch(method);

        if (spills.Count == 0
            && !hasBegin
            && !HasRethrowShape(method, definitions)
            && !HasPersonalityExceptionEdges(method))
        {
            return new CxxLandingPadFoldingResult(method, baseFolded);
        }

        var current = method;
        var folded = baseFolded;

        if (spills.Count > 0)
        {
            var trimmed = DropSpillsAndSlotCalls(current, definitions, spills);
            folded += trimmed.Folded;
            current = trimmed.Method;
        }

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
        Dictionary<SemanticStatement, FrameSlot> spills)
    {
        var slots = spills.Values.ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (spills.ContainsKey(statement)
                    || !ReferenceEquals(statement, block.Statements[^1])
                        && statement is SemanticStatement.Expression { Value: var value }
                        && ExceptionSpillReads.TryUnwindSlot(value, definitions, out var slot)
                        && slots.Contains(slot))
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

    private static Dictionary<SemanticStatement, FrameSlot> PersonalitySpills(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> landings)
    {
        var spills = new Dictionary<SemanticStatement, FrameSlot>(ReferenceEqualityComparer.Instance);
        ExceptionSpillReads? reads = null;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
                    && (IsCaughtValue(store.Arguments[0], definitions)
                        || landings.Contains(block.Id) && IsUnwinderRegister(store.Arguments[0]))
                    && ExceptionSpillReads.TrySpillSlot(store, definitions, out var slot)
                    && (reads ??= new ExceptionSpillReads(method, definitions)).CanDrop(slot, store))
                {
                    spills[store] = slot;
                }
            }
        }

        return spills;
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
    /// 参数丢失和同一方法里出现 begin_catch 都不能证明未知调用是 resume。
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
                // 末尾的 _Unwind_Resume 是这条异常路径的终结符。先删它会留下一个无出口的空块，
                // 后续异常边分析也就无法证明该清理路径继续传播异常。
                if (!ReferenceEquals(statement, block.Statements[^1])
                    && statement is SemanticStatement.Expression { Value: var value }
                    && StructuredCxxPersonality.IsBoundUnwind(value)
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
                RewriteCheck(method, shape, blocks, rewritten, resume: true);
                folded++;
                continue;
            }

            if (checkKind == PathKind.Landing)
            {
                RewriteCheck(method, shape, blocks, rewritten, resume: false);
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
                    method,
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
                || s is SemanticStatement.Expression { Value: var unk } && StructuredCxxPersonality.IsBoundUnwind(unk)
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
        if (assigned[localId].Any(value => IsCaughtValue(PeelExceptionCast(value), definitions))
            && assigned[localId].Any(value => PeelExceptionCast(value) is SemanticExpression.Local { PreferredName: null })
            && assigned[localId].All(value => IsCaughtValue(PeelExceptionCast(value), definitions) || PeelExceptionCast(value) is SemanticExpression.Local { PreferredName: null }))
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
        SemanticMethod method,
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
                RewriteCheck(method, shape, blocks, rewritten, resume: true);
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
        SemanticMethod method,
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
        var loadedLocalStillRead = resume && IsLoadedLocalReadAfterResume(shape.Resume, blocks, rewritten, shape.LoadedLocal);
        rewritten[shape.Check] = current with
        {
            Statements = resume && !loadedLocalStillRead
                ? DropLoadThen(statements, shape.LoadedLocal, new SemanticStatement.Branch(target, shape.Evidence))
                : statements.SetItem(
                    statements.Length - 1,
                    new SemanticStatement.Branch(target, shape.Evidence))
        };
    }

    private static bool IsLoadedLocalReadAfterResume(
        int resumeBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticBlock> rewritten,
        int loadedLocal)
    {
        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        if (blocks.ContainsKey(resumeBlockId))
        {
            visited.Add(resumeBlockId);
            queue.Enqueue(resumeBlockId);
        }

        while (queue.TryDequeue(out var blockId))
        {
            var effective = rewritten.TryGetValue(blockId, out var updated) ? updated : blocks[blockId];
            var overwritten = false;
            foreach (var stmt in effective.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local { Id: var id } && id == loadedLocal)
                    {
                        if (stmt is SemanticStatement.Assign { Target: var target } && ReferenceEquals(expr, target))
                        {
                            continue;
                        }

                        return true;
                    }
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defId } } && defId == loadedLocal)
                {
                    overwritten = true;
                    break;
                }
            }

            if (overwritten)
            {
                continue;
            }

            foreach (var succ in SemanticReachability.StatementSuccessors(effective).Concat(effective.ExceptionSuccessors))
            {
                if (blocks.ContainsKey(succ) && visited.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }
        }

        return false;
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
            SemanticStatement.IndirectBranch indirect => indirect with
            {
                Target = SemanticExpressionMap.Map(indirect.Target, node =>
                    node is SemanticExpression.Constant { Value: int blockId } constant && map.TryGetValue(blockId, out var remapped)
                        ? constant with { Value = remapped }
                        : node)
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
                        && !(StatementValue(statement) is { } endCatchExpr && StructuredCxxPersonality.IsEndCatch(endCatchExpr)))
                    || (statement is SemanticStatement.Expression { Value: var callVal } && StructuredCxxPersonality.IsBoundUnwind(callVal)))
                {
                    sawTerminalThrowOrUnwind = true;
                }

                if (IsPersonalityResidueStatement(statement) || IsExceptionPhiCopy(statement))
                {
                    sawPersonality |= StructuredCxxPersonality.ContainsBeginCatch(statement)
                        || (StatementValue(statement) is { } personalityExpr && StructuredCxxPersonality.IsEndCatch(personalityExpr))
                        || statement is SemanticStatement.Expression { Value: var value }
                            && StructuredCxxPersonality.IsBoundUnwind(value)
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
                StructuredCxxPersonality.IsBoundUnwind(value)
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
            || reason.StartsWith("未绑定的 SSA live-in w1#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in r1#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in rdx#", StringComparison.Ordinal)
            || reason.StartsWith("未绑定的 SSA live-in edx#", StringComparison.Ordinal));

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
        if (!IsZero(other) || PeelExceptionCast(subject) is not SemanticExpression.Local local)
        {
            return false;
        }

        localId = local.Id;
        nullWhenTrue = binary.Operator == "==";
        return true;
    }

    private static SemanticExpression PeelExceptionCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer" or "from_pointer" or "bit_cast",
                Operand: var inner
            })
        {
            expression = inner;
        }

        return expression;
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
                    case SemanticStatement.Throw { Value: var rawThrown }
                        when PeelExceptionCast(rawThrown) is SemanticExpression.Local thrown && copies.Contains(thrown.Id):
                        return true;
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rawSource
                    } when PeelExceptionCast(rawSource) is SemanticExpression.Local source && copies.Contains(source.Id):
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
        // wrapper 只有一层指针解引用。异常对象偏移 0 处再读取的值是对象头。
        var current = SemanticDefinitions.Deref(expression, definitions);
        return StructuredCxxPersonality.IsWrapperBinding(current)
            || StructuredCxxPersonality.IsCaughtException(current)
            || StructuredCxxPersonality.TryOffsetZeroLoad(current, out var source)
                && StructuredCxxPersonality.IsWrapperBinding(SemanticDefinitions.Deref(source, definitions));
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

        return FrameSlot.TryResolve(expression, definitions, out slot);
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

    private static CxxLandingPadFoldingResult UnwrapPointerCastThrows(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Throw
                {
                    IsRethrow: false,
                    Value: SemanticExpression.Unary
                    {
                        Operator: "cast" or "to_pointer" or "from_pointer" or "bit_cast",
                        Type: TypeConstraint.Integer or TypeConstraint.NativePointer,
                        Operand: { Type: TypeConstraint.ManagedReference } innerEx
                    }
                } thr)
            {
                rewritten[block.Id] = ReplaceTerminator(block, thr with { Value = innerEx });
                folded++;
            }
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, 0)
            : new CxxLandingPadFoldingResult(SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), folded);
    }

    private static SemanticBlock ReplaceTerminator(SemanticBlock block, SemanticStatement terminator) =>
        block with { Statements = block.Statements.SetItem(block.Statements.Length - 1, terminator) };

    /// <summary>
    /// IL2CPP 为 <c>catch (Exception)</c> / <c>catch (object)</c> 生成的 C++ <c>Il2CppExceptionWrapper</c> 类型过滤兜底臂折叠：
    /// 当条件判断捕获异常是否为普适基类 <c>System.Exception</c> / <c>System.Object</c>，且失败分支是纯 C++ 外来异常重抛块
    /// （<c>obj = __cxa_allocate_exception(8); store.unknown(ex, obj); __cxa_throw(obj, ...) / throw obj;</c>）时，
    /// 托管异常在运行时恒满足该基类检查，直接折叠到托管处理分支并剪除不可达的 <c>__cxa_allocate_exception</c> 兜底臂。
    /// </summary>
    private static CxxLandingPadFoldingResult FoldForeignExceptionRethrowArms(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock)
            {
                continue;
            }

            if (!TryMatchUniversalManagedExceptionCheck(block, branch.Condition, definitions, out var managedWhenTrue, out var asAssignIdx))
            {
                continue;
            }

            var managedBlockId = managedWhenTrue ? branch.TrueBlock : branch.FalseBlock;
            var foreignBlockId = managedWhenTrue ? branch.FalseBlock : branch.TrueBlock;
            if (!IsForeignWrapperRethrowArm(foreignBlockId, blocks))
            {
                continue;
            }

            var nextStmts = block.Statements.SetItem(
                block.Statements.Length - 1,
                new SemanticStatement.Branch(managedBlockId, branch.Evidence));
            if (asAssignIdx is { } idx
                && idx >= 0
                && idx < nextStmts.Length - 1
                && nextStmts[idx] is SemanticStatement.Assign
                {
                    Value: SemanticExpression.Unary { Operator: "as", Operand: var asOperand, Type: var asType } asUnary
                } asAssign)
            {
                nextStmts = nextStmts.SetItem(
                    idx,
                    asAssign with { Value = new SemanticExpression.Unary("cast", asOperand, asType, asUnary.Evidence) });
            }

            rewritten[block.Id] = block with { Statements = nextStmts };
            folded++;
        }

        return rewritten.Count == 0
            ? new CxxLandingPadFoldingResult(method, 0)
            : new CxxLandingPadFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool TryMatchUniversalManagedExceptionCheck(
        SemanticBlock block,
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out bool managedWhenTrue,
        out int? asAssignIndex)
    {
        managedWhenTrue = false;
        asAssignIndex = null;

        var cur = condition;
        var inverted = false;
        while (cur is SemanticExpression.Unary { Operator: "!" or "not" or "logical_not", Operand: var neg })
        {
            inverted = !inverted;
            cur = neg;
        }

        SemanticExpression ResolveExpr(SemanticExpression expr, out int? foundStmtIdx)
        {
            foundStmtIdx = null;
            var e = expr;
            for (var depth = 0; depth < 4; depth++)
            {
                while (e is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var u })
                {
                    e = u;
                }

                if (e is SemanticExpression.Local loc)
                {
                    var matchedInBlk = false;
                    for (var i = block.Statements.Length - 2; i >= 0; i--)
                    {
                        if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs }
                            && tl.Id == loc.Id)
                        {
                            foundStmtIdx = i;
                            e = rhs;
                            matchedInBlk = true;
                            break;
                        }
                    }

                    if (matchedInBlk)
                    {
                        continue;
                    }

                    if (definitions.TryGetValue(loc.Id, out var def))
                    {
                        e = def;
                        continue;
                    }
                }

                break;
            }

            return e;
        }

        static bool IsUniversalExceptionType(TypeConstraint type) =>
            type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Exception" or "Object" } };

        static bool IsUniversalExceptionTypeInfoArg(SemanticExpression arg, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var curArg = arg;
            if (curArg is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d))
            {
                curArg = d;
            }

            return curArg.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Exception" or "Object" } }
                || (curArg is SemanticExpression.RuntimeIntrinsic { Arguments: var rArgs }
                    && rArgs.Any(a => a.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Exception" or "Object" } }));
        }

        if (cur is SemanticExpression.Binary { Operator: ("==" or "!=") and var eqOp, Left: var eqL, Right: var eqR })
        {
            var zeroRight = IsZero(eqR);
            var zeroLeft = IsZero(eqL);
            if (zeroRight ^ zeroLeft)
            {
                var subject = zeroRight ? eqL : eqR;
                var resolved = ResolveExpr(subject, out var stmtIdx);
                if (resolved is SemanticExpression.Unary { Operator: "as" or "is" or "isinst", Type: var uType }
                    && IsUniversalExceptionType(uType))
                {
                    asAssignIndex = resolved is SemanticExpression.Unary { Operator: "as" } ? stmtIdx : null;
                    managedWhenTrue = eqOp == "!=";
                    if (inverted)
                    {
                        managedWhenTrue = !managedWhenTrue;
                    }

                    return true;
                }

                if (resolved is SemanticExpression.RuntimeIntrinsic
                    {
                        Operation: RuntimeOperation.IsAssignableFrom,
                        Arguments: [var tiArg, ..]
                    }
                    && IsUniversalExceptionTypeInfoArg(tiArg, definitions))
                {
                    managedWhenTrue = eqOp == "!=";
                    if (inverted)
                    {
                        managedWhenTrue = !managedWhenTrue;
                    }

                    return true;
                }
            }
        }

        var direct = ResolveExpr(cur, out var directIdx);
        if (direct is SemanticExpression.Unary { Operator: "is" or "isinst", Type: var isType }
            && IsUniversalExceptionType(isType))
        {
            asAssignIndex = null;
            managedWhenTrue = !inverted;
            return true;
        }

        if (direct is SemanticExpression.Unary { Operator: "as", Type: var asDirectType }
            && IsUniversalExceptionType(asDirectType))
        {
            asAssignIndex = directIdx;
            managedWhenTrue = !inverted;
            return true;
        }

        if (direct is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.IsAssignableFrom,
                Arguments: [var tiDirect, ..]
            }
            && IsUniversalExceptionTypeInfoArg(tiDirect, definitions))
        {
            managedWhenTrue = !inverted;
            return true;
        }

        return false;
    }

    private static bool IsForeignWrapperRethrowArm(int startBlockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var curId = startBlockId;
        var seen = new HashSet<int>();
        int? allocLocalId = null;

        for (var hop = 0; hop < 4 && seen.Add(curId) && blocks.TryGetValue(curId, out var blk); hop++)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local alloc, Value: var allocVal }
                    && StructuredCxxPersonality.IsCxa(allocVal, "allocate_exception"))
                {
                    allocLocalId = alloc.Id;
                    continue;
                }

                if (allocLocalId is { } aid)
                {
                    if (StructuredCxxPersonality.TryMatchAllocStore(stmt, out _, out var dst) && dst.Id == aid)
                    {
                        continue;
                    }

                    if (stmt is SemanticStatement.Throw { Value: var thr }
                        && PeelExceptionCast(thr) is SemanticExpression.Local tl
                        && tl.Id == aid)
                    {
                        return true;
                    }

                    if (stmt is SemanticStatement.Expression { Value: var cxaThr }
                        && StructuredCxxPersonality.IsCxa(cxaThr, "throw"))
                    {
                        return true;
                    }

                    if (stmt is SemanticStatement.Throw && SyntheticNoreturn.IsTerminator(stmt))
                    {
                        return true;
                    }
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Local
                            or SemanticExpression.Constant
                            or SemanticExpression.RuntimeIntrinsic { Name: "caught.exception" or "load.unknown" }
                    }
                    || SemanticAbi.IsPlaceholderStatement(stmt))
                {
                    continue;
                }

                if (stmt is SemanticStatement.Branch)
                {
                    break;
                }

                return false;
            }

            if (blk.Statements.LastOrDefault() is SemanticStatement.Branch nextBr)
            {
                curId = nextBr.TargetBlock;
                continue;
            }

            break;
        }

        return false;
    }
}
