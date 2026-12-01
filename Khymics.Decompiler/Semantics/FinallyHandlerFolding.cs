using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record FinallyHandlerFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// il2cpp 把 C# 的 <c>try { … } finally { F }</c> 编成（各版本一致，见 il2cpp.exe 的 C++ 写法）：
/// <code>
/// try { … } catch (Il2CppExceptionWrapper&amp; e) { __last_unhandled_exception = e.ex; goto FINALLY; }
/// FINALLY: F;
/// if (__last_unhandled_exception) il2cpp_codegen_raise_exception(__last_unhandled_exception);   // RETHROW_IF_UNHANDLED
/// </code>
/// clang 编出来的落地点是：<c>if (selector != 1) goto C++ 清理; x0 = __cxa_begin_catch(exc); ex = *x0;
/// [ex 溢出到帧]; __cxa_end_catch(); F; if (ex == null) goto 续流副本 else throw ex;</c>。
///
/// 这一趟只做机器层面确定的事，不碰结构：
/// <list type="bullet">
/// <item>selector 检查：<c>!= 1</c> 那条是"不是托管异常"（外来 C++ 异常）的清理路，托管代码里到不了，落地点直接走 catch 路；</item>
/// <item>异常路上 <c>ex</c> 不可能为 null（它就是刚捕到的异常），<c>if (ex == null)</c> 改成直接再抛；被它守住的续流副本随之不可达；</item>
/// <item>没人再读的 <c>__last_unhandled_exception</c> 溢出写删掉；</item>
/// <item>F 被正常路与异常路共用（clang 没把 finally 体复制到正常路）时，给异常路克隆一份 F：
/// 克隆里的检查直接再抛，原件里的检查直接续流（正常路上 <c>__last_unhandled_exception</c> 恒为 null）。</item>
/// </list>
/// 带类型过滤（<c>class_is_assignable_from</c>）的落地点是 C# <c>catch (T)</c>，不在此处理。
/// 处理之后处理器就是"F；throw ex"，结构化后由 <see cref="TryFinallyPass"/> 对着正常路上的 F 收成 <c>finally</c>。
/// </summary>
public static class FinallyHandlerFolding
{
    /// <summary>共享 finally 体最多允许的块数：F 是 Dispose / 几次赋值加一个检查，再大就不像 finally。</summary>
    private const int MaximumSharedRegionBlocks = 32;

    public static FinallyHandlerFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var handlers = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .Distinct()
            .ToArray();
        if (handlers.Length == 0)
        {
            return new FinallyHandlerFoldingResult(method, 0);
        }

        var predecessors = NormalPredecessors(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        var nextBlockId = blocks.Keys.Max() + 1;
        var folded = 0;
        foreach (var handler in handlers)
        {
            // 按当前落地点计算「非本落地点路径」可达块（从方法入口及本落地点保护的 try 块沿正常边出发，不经本落地点）：
            // 外层 catch 内嵌套 try/finally（using/foreach/lock）时，内层 try 块不在入口正常可达集中，
            // 但从内层受保护 try 块沿正常边走到的 finally 出口正是正常路径，绝不能误判成纯异常路径而改成 `throw null;`。
            var normalReachable = ReachableWithoutHandler(method, blocks, handler);
            if (!blocks.TryGetValue(handler, out var entry) || Recognize(entry, blocks, predecessors, normalReachable) is not { } shape)
            {
                continue;
            }

            // selector 检查 → 直接走 catch 路。
            if (shape.SelectorBlock is { } selector && shape.CatchPathBlock is { } catchPath)
            {
                rewritten[selector.Id] = ReplaceTerminator(selector, new SemanticStatement.Branch(catchPath, selector.Statements[^1].Evidence));
                folded++;
            }

            // `if (ex == null) 续流副本 else throw ex` → 直接 throw ex。
            if (shape.CheckBlock is { } check)
            {
                rewritten[check.Id] = ReplaceTerminator(check, new SemanticStatement.Branch(shape.RethrowBlock, check.Statements[^1].Evidence));
                folded++;
            }

            if (shape.Shared is { } shared)
            {
                // 同一段 F 被两个落地点共用时只克隆一次就够：第二个落地点看到的原件检查已经改成续流，认不出来。
                if (shared.Region.Any(id => rewritten.ContainsKey(id)))
                {
                    continue;
                }

                folded += CloneSharedFinally(shared, blocks, rewritten, added, ref nextBlockId);
            }

            // 溢出写：没有任何块再读那一格才删。
            foreach (var (block, statement) in shape.SpillStores)
            {
                if (SpillIsRead(method, statement, definitions))
                {
                    continue;
                }

                var current = rewritten.TryGetValue(block.Id, out var already) ? already : block;
                rewritten[block.Id] = current with { Statements = current.Statements.Remove(statement) };
                folded++;
            }
        }

        if (rewritten.Count == 0 && added.Count == 0)
        {
            return new FinallyHandlerFoldingResult(method, 0);
        }

        return new FinallyHandlerFoldingResult(
            SemanticReachability.KeepReachable(WithBlocks(method, added), rewritten),
            folded);
    }

    private sealed record HandlerShape(
        SemanticBlock? SelectorBlock,
        int? CatchPathBlock,
        SemanticBlock? CheckBlock,
        int RethrowBlock,
        List<(SemanticBlock Block, SemanticStatement Statement)> SpillStores,
        SharedFinally? Shared);

    /// <summary>
    /// 正常路与异常路共用的 finally 体：链上最后一块 <paramref name="Handoff"/> 跳进 <paramref name="Entry"/>，
    /// 区域 <paramref name="Region"/> 以检查块 <paramref name="Check"/> 收尾。
    /// </summary>
    private sealed record SharedFinally(
        int Handoff,
        int Entry,
        HashSet<int> Region,
        int Check,
        int ThrowSide,
        int ContinueSide);

    /// <summary>
    /// 从落地点入口顺着单出口链往下走，认出 begin_catch / ex / end_catch / F / 再抛检查。
    /// 链上出现类型过滤或别的分叉就不是 finally 落地点。
    /// </summary>
    private static HandlerShape? Recognize(
        SemanticBlock entry,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> predecessors,
        HashSet<int> normalReachable)
    {
        SemanticBlock? selectorBlock = null;
        int? catchPath = null;
        var current = entry;
        var visited = new HashSet<int>();

        // selector 检查（可选，落地点入口可能先经过几个空的 goto 块才到它）→ begin_catch → ex → end_catch → F → 再抛检查。
        int? beginResult = null;
        int? exceptionLocal = null;
        var exceptionCopies = new HashSet<int>();
        var spills = new List<(SemanticBlock, SemanticStatement)>();
        var sawEndCatch = false;
        SemanticBlock? checkBlock = null;
        int? rethrowBlock = null;
        SharedFinally? shared = null;
        int? previousHop = null;
        for (var hop = 0; hop < 64 && current is not null && visited.Add(current.Id); hop++)
        {
            foreach (var statement in current.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } when StructuredCxxPersonality.IsBeginCatch(value):
                        beginResult = target.Id;
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local basis, ..] } }
                        when beginResult is { } wrapper && basis.Id == wrapper:
                        // `ex = wrapper->ex`；SSA 常把 φ 拷贝下沉成对 wrapper 的再一次读，同样是 ex。
                        exceptionLocal ??= target.Id;
                        exceptionCopies.Add(target.Id);
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source }
                        when exceptionCopies.Contains(source.Id):
                        // φ 拷贝：`__last_unhandled_exception = ex`。
                        exceptionCopies.Add(target.Id);
                        break;
                    case SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [SemanticExpression.Local stored, ..] } store
                        when exceptionLocal is { } ex && stored.Id == ex && IsFrameStore(store):
                        spills.Add((current, store));
                        break;
                    case SemanticStatement.Expression { Value: var value } when StructuredCxxPersonality.IsEndCatch(value):
                    case SemanticStatement.Assign { Value: var value2 } when StructuredCxxPersonality.IsEndCatch(value2):
                        sawEndCatch = true;
                        break;
                    case SemanticStatement.Throw { Value: SemanticExpression.Local thrown } when exceptionCopies.Contains(thrown.Id):
                        // 直接再抛：没有检查可删，但 selector / 溢出照旧处理。
                        rethrowBlock = current.Id;
                        break;
                    case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.IsAssignableFrom } }:
                    case SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.IsAssignableFrom } }:
                        // 有类型过滤：这是 catch (T)。
                        return null;
                }
            }

            if (rethrowBlock is not null)
            {
                break;
            }

            var terminator = current.Statements.LastOrDefault();
            if (terminator is SemanticStatement.ConditionalBranch selector
                && beginResult is null
                && selectorBlock is null
                && CxxLandingPadFolding.ManagedCatchArm(selector, blocks) is { } managed)
            {
                selectorBlock = current;
                // `sel != 1` 为真走清理；`sel == 1` 为真走 catch。
                catchPath = managed;
                if (!blocks.TryGetValue(catchPath.Value, out current!))
                {
                    return null;
                }

                continue;
            }

            if (terminator is SemanticStatement.ConditionalBranch check && exceptionLocal is not null)
            {
                if (TryNullTest(check.Condition, exceptionCopies, out var exId, out var nullWhenTrue))
                {
                    var rethrow = nullWhenTrue ? check.FalseBlock : check.TrueBlock;
                    if (!ThrowsLocal(rethrow, exId, blocks))
                    {
                        return null;
                    }

                    checkBlock = current;
                    rethrowBlock = rethrow;
                    break;
                }

                // F 自己带分叉（`if (d != null) d.Dispose()`）：按区域收到再抛检查为止；
                // 这一份 F 只在异常路上，直接把检查改成再抛即可，不用克隆。
                if (!sawEndCatch
                    || TrySharedFinally(current.Id, current.Id, exceptionCopies, blocks) is not { } branched
                    || !blocks.TryGetValue(branched.Check, out var branchedCheck))
                {
                    return null;
                }

                // 这段 F 走到后面并进了正常路也走的块（异常路自己的 `if (reader != null) reader.Close();` 接到共用的尾巴上）：检查不能就地改成再抛，
                // 正常路上异常局部是 null，改了就是 `throw null`（FileUtil.LoadLocalFile）。按共用的 F 克隆一份给异常路。
                if (branched.Region.Any(id => predecessors.TryGetValue(id, out var entering)
                        && entering.Any(source => normalReachable.Contains(source) && !branched.Region.Contains(source))))
                {
                    if (previousHop is not { } handoff
                        || TrySharedFinally(handoff, current.Id, exceptionCopies, blocks) is not { } joined)
                    {
                        return null;
                    }

                    shared = joined;
                    rethrowBlock = joined.ThrowSide;
                    break;
                }

                checkBlock = branchedCheck;
                rethrowBlock = branched.ThrowSide;
                break;
            }

            if (terminator is SemanticStatement.Branch next && blocks.TryGetValue(next.TargetBlock, out var following))
            {
                // end_catch 之后跳进一块正常路也会走的块：F 没有被复制，两条路共用它。
                // 只与别的落地点共用（两段受保护区间汇到同一条尾巴）不算：那些路上 ex 同样非空，照旧直接再抛。
                if (sawEndCatch
                    && exceptionLocal is not null
                    && predecessors.TryGetValue(following.Id, out var incoming)
                    && incoming.Any(id => id != current.Id && normalReachable.Contains(id)))
                {
                    shared = TrySharedFinally(current.Id, following.Id, exceptionCopies, blocks);
                    if (shared is null)
                    {
                        return null;
                    }

                    rethrowBlock = shared.ThrowSide;
                    break;
                }

                previousHop = current.Id;
                current = following;
                continue;
            }

            return null;
        }

        if (beginResult is null || exceptionLocal is null || rethrowBlock is null || !sawEndCatch)
        {
            return null;
        }

        return new HandlerShape(selectorBlock, catchPath, checkBlock, rethrowBlock.Value, spills, shared);
    }

    /// <summary>
    /// 从共享入口出发沿语句后继收 F：一直收到 <c>if (ex == null)</c> 检查块为止；区域封闭、无环、
    /// 不含 return / 间接跳转。检查块的两个后继不算在区域里。
    /// </summary>
    private static SharedFinally? TrySharedFinally(
        int handoff,
        int entry,
        HashSet<int> exceptionCopies,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        int? check = null;
        int throwSide = 0;
        int continueSide = 0;
        while (pending.TryPop(out var id))
        {
            if (!region.Add(id))
            {
                continue;
            }

            if (region.Count > MaximumSharedRegionBlocks || !blocks.TryGetValue(id, out var block))
            {
                return null;
            }

            var terminator = block.Statements.LastOrDefault();
            switch (terminator)
            {
                case SemanticStatement.ConditionalBranch conditional
                    when TryNullTest(conditional.Condition, WithCopiesIn(block, exceptionCopies), out var exId, out var nullWhenTrue):
                {
                    var rethrow = nullWhenTrue ? conditional.FalseBlock : conditional.TrueBlock;
                    var resume = nullWhenTrue ? conditional.TrueBlock : conditional.FalseBlock;
                    if (!ThrowsLocal(rethrow, exId, blocks) || (check is { } other && other != id))
                    {
                        return null;
                    }

                    check = id;
                    throwSide = rethrow;
                    continueSide = resume;
                    break;
                }

                case SemanticStatement.Branch or SemanticStatement.ConditionalBranch:
                    foreach (var successor in SemanticReachability.StatementSuccessors(block))
                    {
                        pending.Push(successor);
                    }

                    break;
                case SemanticStatement.Throw:
                    break;
                default:
                    return null;
            }
        }

        if (check is not { } checkId || HasCycle(region, checkId, blocks))
        {
            return null;
        }

        return new SharedFinally(handoff, entry, region, checkId, throwSide, continueSide);
    }

    /// <summary>
    /// 异常局部的拷贝再加上这一块里从它们拷出来的（按语句先后，拷完又被别的值覆盖的不算）：检查块常先 <c>x0 = ex</c> 再判空。
    /// m_Exception 那一格恢复成局部之后（FinallyHelper 的帧记录与 List.Enumerator 共用栈，按网拆开），F 的末尾就是这一形
    /// （Newtonsoft JsonSerializerInternalReader.CreateObjectUsingCreatorWithParameters）。
    /// </summary>
    private static HashSet<int> WithCopiesIn(SemanticBlock block, HashSet<int> exceptionCopies)
    {
        HashSet<int>? extended = null;
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            var current = extended ?? exceptionCopies;
            if (value is SemanticExpression.Local source && current.Contains(source.Id))
            {
                (extended ??= [.. exceptionCopies]).Add(target.Id);
            }
            else if (current.Contains(target.Id))
            {
                (extended ??= [.. exceptionCopies]).Remove(target.Id);
            }
        }

        return extended ?? exceptionCopies;
    }

    private static bool HasCycle(HashSet<int> region, int check, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var state = new Dictionary<int, int>();
        bool Visit(int id)
        {
            if (state.TryGetValue(id, out var seen))
            {
                return seen == 1;
            }

            state[id] = 1;
            if (id != check)
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(blocks[id]))
                {
                    if (region.Contains(successor) && Visit(successor))
                    {
                        return true;
                    }
                }
            }

            state[id] = 2;
            return false;
        }

        return region.Any(Visit);
    }

    /// <summary>
    /// 给异常路克隆一份 F：链尾改跳克隆入口；克隆里的检查直接再抛，原件里的检查直接续流。
    /// 克隆块保留原来的异常后继（C++ 清理落地点两边共用）。
    /// </summary>
    private static int CloneSharedFinally(
        SharedFinally shared,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Dictionary<int, SemanticBlock> rewritten,
        List<SemanticBlock> added,
        ref int nextBlockId)
    {
        var map = new Dictionary<int, int>();
        foreach (var id in shared.Region.Order())
        {
            map[id] = nextBlockId++;
        }

        foreach (var id in shared.Region)
        {
            var block = blocks[id];
            var statements = block.Statements
                .Select(statement => Remap(statement, map))
                .ToImmutableArray();
            if (id == shared.Check)
            {
                var evidence = block.Statements[^1].Evidence;
                statements = statements.SetItem(statements.Length - 1, new SemanticStatement.Branch(shared.ThrowSide, evidence));
                rewritten[id] = ReplaceTerminator(block, new SemanticStatement.Branch(shared.ContinueSide, evidence));
            }

            added.Add(new SemanticBlock(map[id], statements, block.ExceptionSuccessors));
        }

        var handoff = rewritten.TryGetValue(shared.Handoff, out var already) ? already : blocks[shared.Handoff];
        rewritten[shared.Handoff] = ReplaceTerminator(handoff, new SemanticStatement.Branch(map[shared.Entry], handoff.Statements[^1].Evidence));
        return shared.Region.Count + 1;
    }

    /// <summary>跳转目标落在区域内的改指克隆；其余语句复制一份新实例（后面的趟按引用记账）。</summary>
    private static SemanticStatement Remap(SemanticStatement statement, IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch => branch with { TargetBlock = map.GetValueOrDefault(branch.TargetBlock, branch.TargetBlock) },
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

    /// <summary>
    /// 计算「不经过当前落地点 <paramref name="handler"/>」能沿正常语句边到达的块集合：
    /// 种子包含方法入口以及所有把异常边指向 <paramref name="handler"/> 的受保护 <c>try</c> 块。
    /// 外层 <c>catch</c> 块内部嵌套的 <c>try/finally</c>（<c>using</c>/<c>foreach</c>/<c>lock</c>）由此同样把内层
    /// <c>try</c> 的正常出口识别为正常路径，避免被误折叠成无条件 <c>throw null;</c>。
    /// </summary>
    private static HashSet<int> ReachableWithoutHandler(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int handler)
    {
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        if (method.EntryBlockId != handler)
        {
            pending.Push(method.EntryBlockId);
        }

        // 所有由 handler 保护的 try 块（以及不经 handler 的同层非异常入口）作为本 try 的正常路径种子。
        foreach (var block in method.Blocks)
        {
            if (block.Id != handler && !block.ExceptionSuccessors.IsDefaultOrEmpty && block.ExceptionSuccessors.Contains(handler))
            {
                pending.Push(block.Id);
            }
        }

        while (pending.TryPop(out var id))
        {
            if (id == handler || !reachable.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (successor != handler)
                {
                    pending.Push(successor);
                }
            }
        }

        return reachable;
    }

    private static Dictionary<int, HashSet<int>> NormalPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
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

    /// <summary>目标块（可经 φ 拷贝块）以 <c>throw ex</c> 收尾。</summary>
    private static bool ThrowsLocal(int blockId, int exceptionLocal, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var copies = new HashSet<int> { exceptionLocal };
        for (var hop = 0; hop < 4 && blocks.TryGetValue(blockId, out var block); hop++)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Throw { Value: SemanticExpression.Local thrown } when copies.Contains(thrown.Id):
                        return true;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source } when copies.Contains(source.Id):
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

    /// <summary><c>ex == null</c> / <c>ex != null</c>，ex 是异常局部或它的某个拷贝。</summary>
    private static bool TryNullTest(SemanticExpression condition, HashSet<int> exceptionCopies, out int exceptionLocal, out bool nullWhenTrue)
    {
        exceptionLocal = 0;
        nullWhenTrue = false;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return false;
        }

        var (subject, other) = IsZero(binary.Right) ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
        if (!IsZero(other) || subject is not SemanticExpression.Local { Id: var id } || !exceptionCopies.Contains(id))
        {
            return false;
        }

        exceptionLocal = id;
        nullWhenTrue = binary.Operator == "==";
        return true;
    }

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0L or 0UL or 0 or null };

    private static bool IsFrameStore(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length >= 2
        && (store.Arguments.Length == 2 || SemanticConstants.TryInt64(store.Arguments[^1], out _))
        && IsFramePointer(store.Arguments[store.Arguments.Length == 2 ? 1 : ^2]);

    /// <summary>
    /// 帧指针在 SSA 里经常已经不叫 <c>sp</c>：lost-sp 是 <c>default - N</c> 或未绑定 live-in <c>sp#0 - N</c>，
    /// ARM64 序言留下的是 <c>fp</c> / <c>x29</c>。2020–6000 都是这一套。
    /// </summary>
    private static bool IsFramePointer(SemanticExpression expression) =>
        expression is SemanticExpression.Local { PreferredName: { } name }
            && (name.Equals("sp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("fp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("x29", StringComparison.OrdinalIgnoreCase))
        || FramePointerAddressFolding.IsLostStackAllocation(expression)
        || FramePointerAddressFolding.IsStackPointerLiveIn(expression)
        || FramePointerAddressFolding.IsFrameAddress(expression);

    private static bool TryCanonicalFrameSlot(
        SemanticExpression baseExpression,
        long extraOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int FrameId, long Offset) slot)
    {
        slot = default;
        if (!FrameAddresses.TryFlatten(baseExpression, definitions, null, chaseLoads: false, out var root, out var baseOffset))
        {
            return false;
        }

        var offset = baseOffset + extraOffset;
        if (root is SemanticExpression.Local local)
        {
            if (definitions.TryGetValue(local.Id, out var defined)
                && FramePointerAddressFolding.StackAllocationOffset(defined, definitions) is { } allocOffset)
            {
                slot = (-1, offset + allocOffset);
                return true;
            }

            if (IsFramePointer(local)
                || (definitions.TryGetValue(local.Id, out var def) && IsFramePointer(def)))
            {
                slot = (local.Id, offset);
                return true;
            }

            return false;
        }

        if (FramePointerAddressFolding.IsStackPointerLiveIn(root)
            || FramePointerAddressFolding.IsLostStackAllocation(root)
            || (root is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } && offset < 0))
        {
            if (FramePointerAddressFolding.StackAllocationOffset(root, definitions) is { } rootAlloc)
            {
                offset += rootAlloc;
            }

            slot = (-1, offset);
            return true;
        }

        return false;
    }

    /// <summary>那一格帧还有人读（正常路 / 别的落地点也在用 <c>__last_unhandled_exception</c>）就不能删；兼容 sp/fp/x29/FrameAddress/lost-sp。</summary>
    private static bool SpillIsRead(
        SemanticMethod method,
        SemanticStatement store,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (store is not SemanticStatement.StoreIntrinsic { Arguments: var arguments, AccessWidth: var storeWidth } || arguments.Length < 2)
        {
            return true;
        }

        var storeBase = arguments[arguments.Length == 2 ? 1 : ^2];
        var storeExtra = arguments.Length == 2 ? 0L : SemanticConstants.TryInt64(arguments[^1], out var value) ? value : long.MinValue;
        if (storeExtra == long.MinValue || !TryCanonicalFrameSlot(storeBase, storeExtra, definitions, out var storeSlot))
        {
            // 无法解析成规范帧槽时保守视作仍被读取，绝不误删活的异常溢出。
            return true;
        }

        var writeBytes = storeWidth > 0 ? storeWidth : 8L;
        var writeEnd = storeSlot.Offset + writeBytes;
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load)
            {
                var loadExtra = load.Arguments.Length == 1
                    ? 0L
                    : SemanticConstants.TryInt64(load.Arguments[1], out var readOffset) ? readOffset : long.MinValue;
                if (loadExtra == long.MinValue)
                {
                    // 同一帧基址上的非常数变址读可能读到该槽，保守保留。
                    if (TryCanonicalFrameSlot(load.Arguments[0], 0, definitions, out var indexedBase)
                        && indexedBase.FrameId == storeSlot.FrameId)
                    {
                        return true;
                    }

                    continue;
                }

                if (TryCanonicalFrameSlot(load.Arguments[0], loadExtra, definitions, out var loadSlot)
                    && loadSlot.FrameId == storeSlot.FrameId)
                {
                    var loadBytes = load.AccessWidth > 0 ? load.AccessWidth : 8L;
                    if (loadSlot.Offset < writeEnd && loadSlot.Offset + loadBytes > storeSlot.Offset)
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static SemanticBlock ReplaceTerminator(SemanticBlock block, SemanticStatement terminator) =>
        block with { Statements = block.Statements.SetItem(block.Statements.Length - 1, terminator) };
}
