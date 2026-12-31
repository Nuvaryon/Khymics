using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record CollectionAddFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把内联的 <c>List&lt;T&gt;.Add</c> 收成一次调用。
///
/// 64 位 il2cpp 的布局与 <see cref="CollectionCountFolding"/> 相同：
/// <c>_items</c>@16、<c>_size</c>@24、<c>_version</c>@28。codegen 把
/// <c>list.Add(x)</c> 展开成 <c>_version++</c>、容量判断、
/// <c>_items[_size] = x</c>、<c>_size++</c>。最后一次 Add 的 <c>_version++</c>
/// 有时落不到 <c>list+28</c>，只剩写槽 / <c>AddWithResize</c> 那对臂——源码不会
/// 写出 <c>AddWithResize</c>，同样收成 <c>Add</c>。偏移必须配上「接收者是 List」，
/// 不能只凭 24/28 去猜。
/// </summary>
public static class CollectionAddFolding
{
    public const long ListItemsOffset = 16;
    public const long ListSizeOffset = CollectionCountFolding.ListSizeOffset;
    public const long ListVersionOffset = CollectionCountFolding.ListVersionOffset;
    public const long ArrayDataOffset = 32;

    private readonly record struct ListLayout(long Items, long Size, long Version, long ArrayData, string CoreLib)
    {
        public static readonly ListLayout Default64 = new(ListItemsOffset, ListSizeOffset, ListVersionOffset, ArrayDataOffset, "mscorlib.dll");

        public static ListLayout Resolve(SemanticMethod method, IInstanceFieldLookup? lookup, IAbiLayoutClassifier? abi)
        {
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
            var offsets = CollectionCountFolding.ResolveListOffsets(lookup, pointerSize);
            return new ListLayout(
                offsets.Items,
                offsets.Size,
                offsets.Version,
                ManagedArrayType.LayoutFor(pointerSize).VectorOffset,
                SemanticLayoutHelper.CoreLibAssembly(method, lookup));
        }
    }

    /// <summary>
    /// 值类型 Add 的元素若走隐藏指针，写槽拷贝和 <c>AddWithResize(&amp;item)</c>
    /// 会落在同一栈对象的不同字节。窗口按「一次 memcpy 的 T」估，不钉某个结构体。
    /// </summary>
    private const long MaxValueTypeAddSpan = 128;

    /// <summary>
    /// 被调方法自己的体正好是这里认的形状（反内联提升模板时就会分析它）：折成对自身的调用
    /// 是无限递归，不收。
    /// </summary>
    private static readonly bool TracePhases = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";

    /// <summary>IL2CPP_TRACE_ADDFOLD=1：容量两臂收不成 Add 时打一行（哪一臂、哪一句、为什么）。</summary>
    private static readonly bool TraceFold = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ADDFOLD") == "1";

    private static void Lap(System.Diagnostics.Stopwatch clock, string name)
    {
        if (TracePhases)
        {
            Console.Error.WriteLine($"[add {name}] {clock.ElapsedMilliseconds}ms");
        }

        clock.Restart();
    }

    public static CollectionAddFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null)
    {
        var clock = System.Diagnostics.Stopwatch.StartNew();
        var result = ApplyCore(method, lookup, abi);
        Lap(clock, "core");
        if (result.Folded == 0 || SelfCallGuard.Introduced(method, result.Method))
        {
            return result.Folded == 0 ? result : new CollectionAddFoldingResult(method, 0);
        }

        // 折叠不许弄丢后面还在读的定义（内联 Add 的出口上挂着给后续代码的 φ 拷贝）：
        // 若被吸收块中仅顺带消除了无副作用的纯单赋值预取（如 metadata.type 常量句柄），前置保留到入口块；否则整趟不收。
        var lost = SemanticDefUse.LostDefinitions(method, result.Method);
        if (lost.Count > 0 && TryRescuePureSingleDefinitions(method, result.Method, lost) is { } rescued)
        {
            result = result with { Method = rescued };
            lost = SemanticDefUse.LostDefinitions(method, result.Method);
        }

        if (lost.Count > 0 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEFUSE") == "1")
        {
            Console.Error.WriteLine($"[add-defuse] {method.Method} 折叠会丢定义 [{string.Join(",", lost.Order())}]，不收");
        }

        if (lost.Count > 0)
        {
            return new CollectionAddFoldingResult(method, 0);
        }

        return result;
    }

    private static CollectionAddFoldingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier? abi)
    {
        ArgumentNullException.ThrowIfNull(method);
        var lists = ListLocals(method, lookup);
        if (lists.Count == 0 && !HasListField(method, lookup) && !HasListParameter(method, lookup))
        {
            return new CollectionAddFoldingResult(method, 0);
        }

        var layout = ListLayout.Resolve(method, lookup, abi);
        var clock = System.Diagnostics.Stopwatch.StartNew();
        var direct = FoldAll(method, lists, lookup, layout);
        Lap(clock, "foldAll");
        // 抄回并着的快路径尾巴只为让 Add 认得出来：多折出 Add 才用抄过的那份。
        return UnmergeAddTails(method, lists) is { } unmerged
            && FoldAll(unmerged, lists, lookup, layout) is { } retried
            && retried.Folded > direct.Folded
                ? retried
                : direct;
    }

    /// <summary>
    /// clang 把几次内联 <c>Add</c> 的快路径尾巴（<c>_size = n + 1; _items[n] = item</c>）并成一块，各个调用点
    /// 只剩 φ 拷贝跳板（<c>v = item; goto 尾巴</c>）。并着的尾巴哪次 Add 都对不上（元素是多处定义的拷贝，尾块又被
    /// 几次 Add 共用），按前驱抄回去才能逐个折。只抄「写某个 List 局部的 <c>_size</c> 与一个数组元素、不含调用」
    /// 的直线尾块，且它的每个前驱都只是纯拷贝跳板；抄进去时把跳板上的拷贝代进尾块。
    /// </summary>
    private static SemanticMethod? UnmergeAddTails(SemanticMethod method, IReadOnlyDictionary<int, TypeKey> lists)
    {
        var predecessors = new Dictionary<int, List<SemanticBlock>>();
        var conditionalTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch branch:
                    if (!predecessors.TryGetValue(branch.TargetBlock, out var list))
                    {
                        predecessors[branch.TargetBlock] = list = [];
                    }

                    list.Add(block);
                    break;
                case SemanticStatement.ConditionalBranch conditional:
                    conditionalTargets.Add(conditional.TrueBlock);
                    conditionalTargets.Add(conditional.FalseBlock);
                    break;
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var dropped = new HashSet<int>();
        foreach (var tail in method.Blocks)
        {
            if (tail.Id == method.EntryBlockId
                || !tail.ExceptionSuccessors.IsDefaultOrEmpty
                || conditionalTargets.Contains(tail.Id)
                || !predecessors.TryGetValue(tail.Id, out var hops)
                || hops.Count < 2
                || hops.Any(hop => hop.Id == tail.Id || rewritten.ContainsKey(hop.Id) || !IsCopyHop(hop))
                || !IsAddTail(tail, lists) && !IsResizeTail(tail))
            {
                continue;
            }

            foreach (var hop in hops)
            {
                var copies = new Dictionary<int, SemanticExpression>();
                foreach (var statement in hop.Statements[..^1])
                {
                    var copy = (SemanticStatement.Assign)statement;
                    copies[((SemanticExpression.Local)copy.Target).Id] = SemanticExpressionMap.Map(copy.Value, Substitute);
                }

                SemanticExpression Substitute(SemanticExpression expression) =>
                    expression is SemanticExpression.Local local && copies.TryGetValue(local.Id, out var value)
                        ? value
                        : expression;

                var mergedStatements = ImmutableArray.CreateBuilder<SemanticStatement>(hop.Statements.Length - 1 + tail.Statements.Length);
                mergedStatements.AddRange(hop.Statements[..^1]);
                foreach (var tailStmt in tail.Statements)
                {
                    // 仅替换读位置，绝不改写赋值左值；若尾巴中对某局部重新赋值，后续语句必须停止沿用跳板里的旧拷贝。
                    mergedStatements.Add(SemanticExpressionMap.MapReads(tailStmt, Substitute));
                    if (tailStmt is SemanticStatement.Assign { Target: SemanticExpression.Local overwritten })
                    {
                        copies.Remove(overwritten.Id);
                    }
                }

                rewritten[hop.Id] = new SemanticBlock(
                    hop.Id,
                    mergedStatements.ToImmutable(),
                    hop.ExceptionSuccessors);
            }

            dropped.Add(tail.Id);
        }

        if (rewritten.Count == 0)
        {
            return null;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId,
            Abi = method.Abi
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks.Where(block => !dropped.Contains(block.Id)))
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        return result;
    }

    /// <summary>跳板：只有给局部的纯拷贝（局部 / 形参 / 常量），以直跳收尾。</summary>
    private static bool IsCopyHop(SemanticBlock block) =>
        block.ExceptionSuccessors.IsDefaultOrEmpty
        && block.Statements.Length >= 2
        && block.Statements[^1] is SemanticStatement.Branch
        && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
        });

    /// <summary>
    /// 慢路径尾巴：几次内联 Add 共用的一块 <c>AddWithResize(φ)</c>（之后可有给局部的赋值），以直跳或 return 收尾
    /// （RayfireActivator.AddPosition 两次 Add 的慢路径并成 <c>AddWithResize(v); return</c>，各自只剩 <c>v = item; goto</c>）。
    /// </summary>
    private static bool IsResizeTail(SemanticBlock block) =>
        block.Statements.Length >= 2
        && block.Statements[^1] is SemanticStatement.Branch or SemanticStatement.Return
        && block.Statements[0] is SemanticStatement.Expression { Value: SemanticExpression.Call { DisplayName: "AddWithResize" } }
        && block.Statements[1..^1].All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local });

    /// <summary>快路径尾巴：至多四句，写某个 List 局部的 <c>_size</c> 和一个数组元素，没有调用，以直跳收尾。</summary>
    private static bool IsAddTail(SemanticBlock block, IReadOnlyDictionary<int, TypeKey> lists) =>
        block.Statements.Length is >= 3 and <= 5
        && block.Statements[^1] is SemanticStatement.Branch
        && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign)
        && !block.Statements.SelectMany(SemanticExpressionWalk.All).Any(expression =>
            expression is SemanticExpression.Call
            || expression is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
        && block.Statements.Any(statement => statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { Key.Name: "_size", Receiver: SemanticExpression.Local owner }
        } && lists.ContainsKey(owner.Id))
        && block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement });

    private const string UnversionedAddRuleId = "list.add.unversioned";
    private const string VersionedAddRuleId = "list.add.versioned";
    private static readonly EvidenceRef UnversionedAddMarker = new(
        EvidenceSourceKind.Derived,
        EvidenceConfidence.Fact,
        UnversionedAddRuleId,
        "TryFoldCapacity 未消费自身 _version++，待前驱版本增量守恒吸收");
    private static readonly EvidenceRef VersionedAddMarker = new(
        EvidenceSourceKind.Derived,
        EvidenceConfidence.Fact,
        VersionedAddRuleId,
        "Add 已消费对应 _version++，后续轮次不再重复扣减");

    private static CollectionAddFoldingResult FoldAll(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        var totalProgress = 0;
        var current = method;
        for (var round = 0; round < 8; round++)
        {
            var activeLists = round == 0 ? lists : ListLocals(current, lookup);
            var roundResult = FoldSingleRound(current, activeLists, lookup, layout);
            if (roundResult.Folded == 0)
            {
                break;
            }

            current = roundResult.Method;
            totalProgress += roundResult.Folded;
        }

        return new CollectionAddFoldingResult(current, totalProgress);
    }

    private static CollectionAddFoldingResult FoldSingleRound(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        var clock = System.Diagnostics.Stopwatch.StartNew();
        var definitions = ListDefinitions(method);
        WritebackFolding.RememberFieldAddresses(method, definitions);
        Lap(clock, "definitions");
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var consumed = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            if (TryFoldSameBlock(block, lists, definitions, consumed, lookup, layout) is { } same)
            {
                rewritten[block.Id] = same.Block;
                folded += same.Folded;
            }
        }

        Lap(clock, "sameBlock");
        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id))
            {
                continue;
            }

            if (TryFoldSplit(method, block, lists, definitions, consumed, lookup, layout) is { } split)
            {
                foreach (var (id, next) in split.Blocks)
                {
                    rewritten[id] = next;
                }

                folded += split.Folded;
            }
        }

        Lap(clock, "split");
        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id))
            {
                continue;
            }

            if (TryFoldCapacity(method, block, lists, definitions, consumed, lookup, layout) is { } capacity)
            {
                foreach (var (id, next) in capacity.Blocks)
                {
                    rewritten[id] = next;
                }

                folded += capacity.Folded;
            }
        }

        Lap(clock, "capacity");
        var foldedMethod = folded == 0
            ? method
            : RefineAddedItems(SemanticReachability.KeepReachable(method, rewritten), lookup);
        Lap(clock, "refine");
        var nullAbsorbed = AbsorbItemsNullChecksBeforeAdd(foldedMethod);
        var cleaned = DropVersionBeforeAdd(nullAbsorbed.Method, layout);
        Lap(clock, "version");
        var copied = DropAbsorbedValueTypeMemcpy(cleaned.Method, lookup, layout);
        Lap(clock, "memcpy");
        var pruned = (folded + nullAbsorbed.Dropped + cleaned.Dropped + copied.Dropped) > 0
            ? PruneDeadListScratchLocals(copied.Method)
            : new VersionDrop(copied.Method, 0);
        return new CollectionAddFoldingResult(
            pruned.Method,
            folded + nullAbsorbed.Dropped + cleaned.Dropped + copied.Dropped + pruned.Dropped);
    }

    private readonly record struct VersionDrop(SemanticMethod Method, int Dropped);

    /// <summary>
    /// 吸收 Clang PRE 留在 <c>R.Add(...)</c> 前的冗余 <c>if (R._items == null) throw new NullReferenceException();</c> 守卫：
    /// <c>List&lt;T&gt;.Add</c> 内部必解引用 <c>_items</c>（且正常构造的 <c>List&lt;T&gt;._items</c> 非空，若 <c>R == null</c> 读取 <c>R._items</c> 已抛相同 NRE）。
    /// 只要非空分支沿纯非故障路径在全分支上必然先到达同一接收者的 <c>Add</c> 且异常保护区一致，即可折叠为无条件跳转，打通连续 <c>Add</c> 的慢路径汇合。
    /// </summary>
    private static VersionDrop AbsorbItemsNullChecksBeforeAdd(SemanticMethod method)
    {
        var globalDefs = ListDefinitions(method);
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return new VersionDrop(method, 0);
        }

        var reachable = CollectReachableBlocks(method, blocks);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var absorbed = 0;
        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !JointSolver.NullTestFacts.TryRead(branch.Condition, out var tested, out var nullTrue))
            {
                continue;
            }

            var failure = nullTrue ? branch.TrueBlock : branch.FalseBlock;
            var nonNullTarget = nullTrue ? branch.FalseBlock : branch.TrueBlock;
            if (!JointSolver.ExceptionPathFacts.TryProtectedThrow(failure, blocks, "NullReferenceException", out var throwRegion, out _, allowObservableWrites: true)
                || !HasOnlyPrivateThrowWrites(failure, nonNullTarget, throwRegion, blocks, cfg, out var hoistedPhiCopies))
            {
                continue;
            }

            var overlay = BuildBlockOverlay(block, block.Statements.Length - 1, globalDefs);
            var inheritedBlocks = new Dictionary<int, SemanticBlock>();
            if (!TryExtractItemsOwner(tested, overlay, out var itemsOwner)
                || !MustReachFoldedAdd(nonNullTarget, itemsOwner, throwRegion, blocks, cfg, globalDefs, inheritedBlocks)
                || inheritedBlocks.Keys.Any(rewritten.ContainsKey))
            {
                continue;
            }

            foreach (var (inhId, inhBlock) in inheritedBlocks)
            {
                rewritten[inhId] = inhBlock;
            }

            var updatedStmts = block.Statements.ToBuilder();
            updatedStmts.RemoveAt(updatedStmts.Count - 1);
            foreach (var phiCopy in hoistedPhiCopies)
            {
                updatedStmts.Add(phiCopy);
            }

            updatedStmts.Add(new SemanticStatement.Branch(nonNullTarget, branch.Evidence));
            rewritten[block.Id] = block with
            {
                Statements = updatedStmts.ToImmutable()
            };
            absorbed++;
        }

        return absorbed == 0
            ? new VersionDrop(method, 0)
            : new VersionDrop(SemanticReachability.KeepReachable(method, rewritten), absorbed);
    }

    private static HashSet<int> CollectReachableBlocks(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var reachable = new HashSet<int>();
        if (method.Blocks.Count == 0)
        {
            return reachable;
        }

        var queue = new Queue<int>();
        var entryId = method.Blocks[0].Id;
        if (reachable.Add(entryId))
        {
            queue.Enqueue(entryId);
        }

        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var succ in Successors(block))
            {
                if (reachable.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var eh in block.ExceptionSuccessors)
                {
                    if (reachable.Add(eh))
                    {
                        queue.Enqueue(eh);
                    }
                }
            }
        }

        return reachable;
    }

    private static IEnumerable<int> ReadLocalsOf(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
        {
            return SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>().Select(l => l.Id);
        }

        return SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(l => l.Id);
    }

    private static DefinitionOverlay BuildBlockOverlay(
        SemanticBlock block,
        int exclusiveEnd,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs)
    {
        var reaching = new Dictionary<int, SemanticExpression>();
        for (var i = 0; i < exclusiveEnd && i < block.Statements.Length; i++)
        {
            if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                reaching[local.Id] = assign.Value;
            }
        }

        return new DefinitionOverlay(reaching, globalDefs);
    }

    private static bool TryExtractItemsOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        out SemanticExpression owner)
    {
        owner = null!;
        var current = PeelConversions(expression);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && defs.TryGetValue(local.Id, out var defined))
        {
            current = PeelConversions(defined);
        }

        if (current is SemanticExpression.Field { IsStatic: false, Key.Name: "_items", Receiver: { } recv })
        {
            owner = recv;
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var rawRecv, var offExpr]
            }
            && SemanticConstants.TryInt64(offExpr, out var rawOff)
            && rawOff == ListItemsOffset
            && rawRecv.Type is TypeConstraint.ManagedReference)
        {
            owner = rawRecv;
            return true;
        }

        return false;
    }

    private static bool HasOnlyPrivateThrowWrites(
        int failureEntry,
        int nonNullTarget,
        SemanticBlock throwRegion,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        out List<SemanticStatement.Assign> hoistedPhiCopies)
    {
        hoistedPhiCopies = [];
        var path = new HashSet<int>();
        var writes = new Dictionary<int, (SemanticStatement.Assign Assign, SemanticExpression Rhs)>();
        var multiWritten = new HashSet<int>();
        var current = failureEntry;
        while (path.Add(current) && blocks.TryGetValue(current, out var block))
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var rhs } assign)
                {
                    if (!writes.TryAdd(local.Id, (assign, rhs)))
                    {
                        multiWritten.Add(local.Id);
                    }
                }
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch next)
            {
                break;
            }

            current = next.TargetBlock;
        }

        if (writes.Count == 0 || throwRegion.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            return true;
        }

        foreach (var (writtenId, (assignStmt, rhs)) in writes)
        {
            if (!IsLocalLiveInThrowHandlers(writtenId, throwRegion, blocks, cfg))
            {
                continue;
            }

            // Clang 常把循环/try 内的异常槽镜像拷贝（如 `num2 = num`）下沉到抛异常分支：
            // 1) 若前驱或正常分支在 Add 前已赋相同值，直接消除；
            // 2) 若该局部在正常路径（不走异常边）上完全不活跃（在任何正常读取前必先被覆写或根本不读），
            //    则将其安全提升到分支前，既保证 Add 抛异常进入 catch 时看到精确的 `num2 = num`，又对正常路径零影响。
            if (!multiWritten.Contains(writtenId)
                && rhs is SemanticExpression.Local or SemanticExpression.Constant)
            {
                if (MirrorAssignedBeforeNextThrow(failureEntry, writtenId, rhs, blocks, cfg))
                {
                    continue;
                }

                if (!IsLocalLiveOnNormalPath(writtenId, nonNullTarget, blocks))
                {
                    hoistedPhiCopies.Add(assignStmt);
                    continue;
                }
            }

            hoistedPhiCopies.Clear();
            return false;
        }

        return true;
    }

    private static bool IsLocalLiveOnNormalPath(
        int localId,
        int startBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var worklist = new Queue<int>();
        var visited = new HashSet<int>();
        if (visited.Add(startBlockId))
        {
            worklist.Enqueue(startBlockId);
        }

        while (worklist.Count > 0)
        {
            var curId = worklist.Dequeue();
            if (!blocks.TryGetValue(curId, out var blk))
            {
                continue;
            }

            var killed = false;
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tv })
                {
                    if (SemanticExpressionWalk.All(tv).Any(n => n is SemanticExpression.Local l && l.Id == localId))
                    {
                        return true;
                    }

                    if (tl.Id == localId)
                    {
                        killed = true;
                        break;
                    }

                    continue;
                }

                if (SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && l.Id == localId))
                {
                    return true;
                }
            }

            if (killed)
            {
                continue;
            }

            foreach (var succ in Successors(blk))
            {
                if (visited.Add(succ))
                {
                    worklist.Enqueue(succ);
                }
            }
        }

        return false;
    }

    private static bool MirrorAssignedBeforeNextThrow(
        int failureEntry,
        int writtenId,
        SemanticExpression expectedRhs,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg)
    {
        foreach (var predId in cfg.PredecessorsOf(failureEntry))
        {
            if (!blocks.TryGetValue(predId, out var pred)
                || pred.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch cond)
            {
                return false;
            }

            // 检查前驱块自身已经在分支前赋了相同值，或者非失败侧在触发内联 Add 前赋了相同值。
            var assignedInPred = false;
            foreach (var s in pred.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tv } && tl.Id == writtenId)
                {
                    assignedInPred = SameSimpleValue(tv, expectedRhs);
                }
            }

            if (assignedInPred)
            {
                continue;
            }

            var normalSide = cond.TrueBlock == failureEntry ? cond.FalseBlock : cond.TrueBlock;
            if (!blocks.TryGetValue(normalSide, out var normalBlk))
            {
                return false;
            }

            var assignedInNormal = false;
            foreach (var s in normalBlk.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tv } && tl.Id == writtenId)
                {
                    assignedInNormal = SameSimpleValue(tv, expectedRhs);
                    break;
                }

                if (TryAddReceiver(s, out _))
                {
                    break;
                }
            }

            if (!assignedInNormal)
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameSimpleValue(SemanticExpression a, SemanticExpression b) =>
        (PeelConversions(a), PeelConversions(b)) switch
        {
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Constant ca, SemanticExpression.Constant cb) => Equals(ca.Value, cb.Value),
            _ => false
        };

    private static bool IsLocalLiveInThrowHandlers(
        int localId,
        SemanticBlock throwRegion,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg)
    {
        if (throwRegion.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            return false;
        }

        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        foreach (var eh in throwRegion.ExceptionSuccessors)
        {
            if (visited.Add(eh))
            {
                queue.Enqueue(eh);
            }
        }

        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var killed = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (SemanticExpressionWalk.All(assign.Value).Any(n => n is SemanticExpression.Local l && l.Id == localId))
                    {
                        return true;
                    }

                    if (target.Id == localId)
                    {
                        killed = true;
                        break;
                    }

                    continue;
                }

                if (SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && l.Id == localId))
                {
                    return true;
                }
            }

            if (killed)
            {
                continue;
            }

            foreach (var succ in cfg.SuccessorsOf(id))
            {
                if (visited.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }

            foreach (var eh in block.ExceptionSuccessors)
            {
                if (visited.Add(eh))
                {
                    queue.Enqueue(eh);
                }
            }
        }

        return false;
    }

    private static bool MustReachFoldedAdd(
        int startBlockId,
        SemanticExpression expectedReceiver,
        SemanticBlock throwRegion,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs,
        Dictionary<int, SemanticBlock> inheritedBlocks)
    {
        var receiverLocals = ReceiverRootLocals(expectedReceiver, globalDefs);
        var visiting = new HashSet<int>();
        var memo = new Dictionary<int, bool>();
        return Dfs(startBlockId, 0);

        bool Dfs(int blockId, int depth)
        {
            if (depth > 16 || !blocks.TryGetValue(blockId, out var block))
            {
                return false;
            }

            if (memo.TryGetValue(blockId, out var cached))
            {
                return cached;
            }

            if (!visiting.Add(blockId))
            {
                return false;
            }

            var sameHandlers = JointSolver.ExceptionPathFacts.SameHandlers(throwRegion, block, blocks);
            if (!sameHandlers && !block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                visiting.Remove(blockId);
                memo[blockId] = false;
                return false;
            }

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (TryAddReceiver(stmt, out var addReceiver)
                    && SameListReceiver(addReceiver, expectedReceiver, globalDefs))
                {
                    visiting.Remove(blockId);
                    var ok = sameHandlers;
                    if (!ok
                        && block.ExceptionSuccessors.IsDefaultOrEmpty
                        && i == block.Statements.Length - 2
                        && block.Statements[^1] is SemanticStatement.Branch or SemanticStatement.Return { Value: null }
                        && cfg.PredecessorsOf(blockId).All(p => blocks.TryGetValue(p, out var pb)
                            && (pb.ExceptionSuccessors.IsDefaultOrEmpty || JointSolver.ExceptionPathFacts.SameHandlers(throwRegion, pb, blocks))))
                    {
                        inheritedBlocks[blockId] = block with { ExceptionSuccessors = throwRegion.ExceptionSuccessors };
                        ok = true;
                    }

                    memo[blockId] = ok;
                    return ok;
                }

                if (i == block.Statements.Length - 1)
                {
                    if (stmt is SemanticStatement.Branch jump)
                    {
                        var ok = Dfs(jump.TargetBlock, depth + 1);
                        visiting.Remove(blockId);
                        memo[blockId] = ok;
                        return ok;
                    }

                    if (stmt is SemanticStatement.ConditionalBranch cond
                        && IsPureTransparentExpression(cond.Condition, expectedReceiver, globalDefs, allowListHeaderFields: false))
                    {
                        var ok = Dfs(cond.TrueBlock, depth + 1) && Dfs(cond.FalseBlock, depth + 1);
                        visiting.Remove(blockId);
                        memo[blockId] = ok;
                        return ok;
                    }
                }

                if (!IsPureTransparentLocalAssign(stmt, expectedReceiver, receiverLocals, globalDefs, allowVersionFieldRead: true))
                {
                    visiting.Remove(blockId);
                    memo[blockId] = false;
                    return false;
                }
            }

            visiting.Remove(blockId);
            memo[blockId] = false;
            return false;
        }
    }

    private readonly record struct VersionCandidate(
        int BlockId,
        int Index,
        SemanticExpression Receiver,
        long Delta,
        SemanticStatement? DecrementedReplacement);

    /// <summary>
    /// 统一代数版本增量守恒与双向图割（前向必达 Anticipation + 后向必覆 Availability）吸收求解器：
    /// <list type="number">
    /// <item>仅针对自身尚未消费 <c>_version++</c> 的折叠 <c>Add</c>（带 <see cref="UnversionedAddRuleId"/> 标记），绝不误删真实孤立增量或重复吞并；</item>
    /// <item>支持代数合并常量 <c>R._version += K</c>（<c>K &gt;= 1</c>）：当 <c>K == 1</c> 时整句消去，当 <c>K &gt;= 2</c>（如 <c>Clear() + Add()</c> 合并为 <c>+= 2</c>）时精确原地降为 <c>+= (K - 1)</c>，使后续 <c>CollectionCountFolding</c> 立即折叠出 <c>Clear()</c>；</item>
    /// <item>支持跨基本块单前驱、容量双臂汇合及循环头前置（如 <c>while (cond) { list.Add(a); ... list._version++; } list.Add(b);</c>）的闭合二分图组件一次性守恒消解。</item>
    /// </list>
    /// </summary>
    private static VersionDrop DropVersionBeforeAdd(SemanticMethod method, ListLayout layout)
    {
        var globalDefs = ListDefinitions(method);
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return new VersionDrop(method, 0);
        }

        var reachable = CollectReachableBlocks(method, blocks);
        var versionCandidates = new Dictionary<(int Block, int Index), VersionCandidate>();
        var unversionedAdds = new Dictionary<(int Block, int Index), SemanticExpression>();

        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id))
            {
                continue;
            }

            var reaching = new Dictionary<int, SemanticExpression>();
            var view = new DefinitionOverlay(reaching, globalDefs);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (IsUnversionedAddStatement(stmt, out var addRecv))
                {
                    unversionedAdds[(block.Id, i)] = addRecv;
                }
                else if (TryMatchVersionDeltaWrite(stmt, view, layout, out var verRecv, out var delta, out var decremented))
                {
                    versionCandidates[(block.Id, i)] = new VersionCandidate(block.Id, i, verRecv, delta, decremented);
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    reaching[target.Id] = assign.Value;
                }
            }
        }

        if (versionCandidates.Count == 0 || unversionedAdds.Count == 0)
        {
            return new VersionDrop(method, 0);
        }

        var forwardEdges = new Dictionary<(int Block, int Index), HashSet<(int Block, int Index)>>();
        var forwardNullGuards = new Dictionary<(int Block, int Index), Dictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)>>();
        foreach (var (wPos, cand) in versionCandidates)
        {
            if (TryTraceForwardToUnversionedAdds(wPos, cand.Receiver, blocks, cfg, unversionedAdds, globalDefs, out var reachedAdds, out var guards)
                && reachedAdds.Count > 0)
            {
                forwardEdges[wPos] = reachedAdds;
                if (guards.Count > 0)
                {
                    forwardNullGuards[wPos] = guards;
                }
            }
        }

        if (forwardEdges.Count == 0)
        {
            return new VersionDrop(method, 0);
        }

        var backwardEdges = new Dictionary<(int Block, int Index), HashSet<(int Block, int Index)>>();
        foreach (var (aPos, addRecv) in unversionedAdds)
        {
            if (TryTraceBackwardToVersionWrites(aPos, addRecv, blocks, cfg, versionCandidates, globalDefs, out var reachingWrites)
                && reachingWrites.Count > 0
                && reachingWrites.All(forwardEdges.ContainsKey))
            {
                backwardEdges[aPos] = reachingWrites;
            }
        }

        if (backwardEdges.Count == 0)
        {
            return new VersionDrop(method, 0);
        }

        // 求闭合二分图组件 (W_c, A_c)：W_c 的所有前向边全部落入有效 backwardEdges 的 A_c，且 A_c 的所有后向边全部来自有效 forwardEdges 的 W_c。
        var validW = new HashSet<(int Block, int Index)>(forwardEdges.Keys);
        var validA = new HashSet<(int Block, int Index)>(backwardEdges.Keys);
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var w in validW.ToArray())
            {
                if (!forwardEdges[w].All(validA.Contains))
                {
                    validW.Remove(w);
                    changed = true;
                }
            }

            foreach (var a in validA.ToArray())
            {
                if (!backwardEdges[a].All(validW.Contains))
                {
                    validA.Remove(a);
                    changed = true;
                }
            }
        }

        if (validW.Count == 0 || validA.Count == 0)
        {
            return new VersionDrop(method, 0);
        }

        var collapsedGuards = new Dictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)>();
        foreach (var w in validW)
        {
            if (forwardNullGuards.TryGetValue(w, out var gmap))
            {
                foreach (var (gBlock, guardCollapse) in gmap)
                {
                    collapsedGuards[gBlock] = guardCollapse;
                }
            }
        }

        SemanticMethod BuildVersionDropped(IReadOnlyDictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)> activeGuards)
        {
            var affected = validW.Select(p => p.Block)
                .Concat(validA.Select(p => p.Block))
                .Concat(activeGuards.Keys)
                .Distinct()
                .ToArray();
            var map = new Dictionary<int, SemanticBlock>();
            foreach (var blockId in affected)
            {
                var block = blocks[blockId];
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var hasGuardCollapse = activeGuards.TryGetValue(blockId, out var guardCollapse);
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    var pos = (blockId, i);
                    if (validW.Contains(pos))
                    {
                        var cand = versionCandidates[pos];
                        if (cand.DecrementedReplacement is not null)
                        {
                            builder.Add(cand.DecrementedReplacement);
                        }

                        continue;
                    }

                    if (validA.Contains(pos))
                    {
                        builder.Add(StripUnversionedAddMarker(block.Statements[i]));
                        continue;
                    }

                    if (hasGuardCollapse && i == block.Statements.Length - 1 && block.Statements[i] is SemanticStatement.ConditionalBranch condStmt)
                    {
                        foreach (var phiCopy in guardCollapse.HoistedCopies)
                        {
                            builder.Add(phiCopy);
                        }

                        builder.Add(new SemanticStatement.Branch(guardCollapse.Target, condStmt.Evidence));
                        continue;
                    }

                    builder.Add(block.Statements[i]);
                }

                map[blockId] = block with { Statements = builder.ToImmutable() };
            }

            return SemanticReachability.KeepReachable(method, map);
        }

        var droppedMethod = BuildVersionDropped(collapsedGuards);
        if (collapsedGuards.Count > 0 && SemanticDefUse.LostDefinitions(method, droppedMethod).Count > 0)
        {
            droppedMethod = BuildVersionDropped(new Dictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)>());
        }

        return new VersionDrop(droppedMethod, validW.Count);
    }

    private static bool IsUnversionedAddStatement(SemanticStatement statement, out SemanticExpression receiver)
    {
        receiver = null!;
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { DisplayName: "Add", Receiver: { } recv } call
            }
            && !call.Evidence.Items.Any(item => item.RuleId == VersionedAddRuleId)
            && !statement.Evidence.Items.Any(item => item.RuleId == VersionedAddRuleId)
            && (call.Evidence.Items.Any(item => item.RuleId == UnversionedAddRuleId)
                || statement.Evidence.Items.Any(item => item.RuleId == UnversionedAddRuleId)
                || (call.Arguments.Length == 1
                    && call.Method is { Name: "Add", DeclaringType: var declType }
                    && IsList(declType))))
        {
            receiver = recv;
            return true;
        }

        return false;
    }

    private static SemanticStatement StripUnversionedAddMarker(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Expression { Value: SemanticExpression.Call call } exprStmt)
        {
            return statement;
        }

        var cleanCallEvidence = new EvidenceSet(call.Evidence.Items.Where(item => item.RuleId != UnversionedAddRuleId)).Add(VersionedAddMarker);
        var cleanStmtEvidence = new EvidenceSet(exprStmt.Evidence.Items.Where(item => item.RuleId != UnversionedAddRuleId)).Add(VersionedAddMarker);
        return exprStmt with
        {
            Value = call with { Evidence = cleanCallEvidence },
            Evidence = cleanStmtEvidence
        };
    }

    private static bool TryMatchVersionDeltaWrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        ListLayout layout,
        out SemanticExpression receiver,
        out long delta,
        out SemanticStatement? decrementedReplacement)
    {
        receiver = null!;
        delta = 0;
        decrementedReplacement = null;

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } fieldRecv } targetField,
                Value: var assignedValue
            } assignStmt
            && TryExtractVersionBaseAndPositiveDelta(assignedValue, fieldRecv, defs, layout, out var baseExpr, out delta))
        {
            receiver = fieldRecv;
            if (delta >= 2)
            {
                var newDeltaConst = new SemanticExpression.Constant((int)(delta - 1), targetField.Type, assignStmt.Evidence);
                var newRhs = new SemanticExpression.Binary("+", baseExpr, newDeltaConst, targetField.Type, assignStmt.Evidence);
                decrementedReplacement = assignStmt with { Value = newRhs };
            }

            return true;
        }

        if (statement is SemanticStatement.StoreIntrinsic store
            && TryParseStore(store, defs, out var storedVal, out var leftover, out var dest, out var offset, layout)
            && leftover is null
            && offset == layout.Version
            && TryExtractVersionBaseAndPositiveDelta(storedVal, dest, defs, layout, out var rawBase, out delta))
        {
            receiver = dest;
            if (delta >= 2)
            {
                var intType = storedVal.Type;
                var newDeltaConst = new SemanticExpression.Constant((int)(delta - 1), intType, store.Evidence);
                var newVal = new SemanticExpression.Binary("+", rawBase, newDeltaConst, intType, store.Evidence);
                var newArgs = store.Arguments.SetItem(store.Arguments.Length - 1, newVal);
                decrementedReplacement = store with { Arguments = newArgs };
            }

            return true;
        }

        return false;
    }

    private static bool TryExtractVersionBaseAndPositiveDelta(
        SemanticExpression expression,
        SemanticExpression expectedReceiver,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        ListLayout layout,
        out SemanticExpression versionReadExpr,
        out long delta)
    {
        versionReadExpr = null!;
        delta = 0;
        var current = PeelConversions(expression);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && defs.TryGetValue(local.Id, out var defined))
        {
            current = PeelConversions(defined);
        }

        if (current is not SemanticExpression.Binary { Operator: "+" or "add" } bin)
        {
            return false;
        }

        SemanticExpression candidateBase;
        long k;
        if (TryConstant(PeelConversions(SemanticDefinitions.Deref(bin.Right, defs)), out k) && k >= 1 && k <= 64)
        {
            candidateBase = bin.Left;
        }
        else if (TryConstant(PeelConversions(SemanticDefinitions.Deref(bin.Left, defs)), out k) && k >= 1 && k <= 64)
        {
            candidateBase = bin.Right;
        }
        else
        {
            return false;
        }

        var resolvedBase = PeelConversions(candidateBase);
        var baseSeen = new HashSet<int>();
        while (resolvedBase is SemanticExpression.Local baseLocal
               && baseSeen.Add(baseLocal.Id)
               && defs.TryGetValue(baseLocal.Id, out var baseDef))
        {
            resolvedBase = PeelConversions(baseDef);
        }

        var isMatchingVersionRead =
            resolvedBase is SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } readRecv }
                && SameListReceiver(readRecv, expectedReceiver, defs)
            || resolvedBase is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 2 } load
                && TryConstant(load.Arguments[1], out var loadOff) && loadOff == layout.Version
                && SameListReceiver(load.Arguments[0], expectedReceiver, defs);
        if (!isMatchingVersionRead)
        {
            return false;
        }

        versionReadExpr = candidateBase;
        delta = k;
        return true;
    }

    private static bool TryTraceForwardToUnversionedAdds(
        (int Block, int Index) startWrite,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        IReadOnlyDictionary<(int Block, int Index), SemanticExpression> unversionedAdds,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs,
        out HashSet<(int Block, int Index)> reachedAdds,
        out Dictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)> matchedNullGuards)
    {
        var result = new HashSet<(int Block, int Index)>();
        var guards = new Dictionary<int, (int Target, ImmutableArray<SemanticStatement.Assign> HoistedCopies)>();
        var receiverLocals = ReceiverRootLocals(receiver, globalDefs);
        var startBlock = blocks[startWrite.Block];
        var visiting = new HashSet<(int Block, int Index)>();
        var ok = Step(startWrite.Block, startWrite.Index + 1, 0);
        reachedAdds = result;
        matchedNullGuards = guards;
        return ok;

        bool Step(int blockId, int startIndex, int depth)
        {
            if (depth > 16 || !blocks.TryGetValue(blockId, out var block))
            {
                return false;
            }

            var key = (blockId, startIndex);
            if (!visiting.Add(key))
            {
                return false;
            }

            if (!startBlock.ExceptionSuccessors.IsDefaultOrEmpty
                && !block.ExceptionSuccessors.IsDefaultOrEmpty
                && !JointSolver.ExceptionPathFacts.SameHandlers(startBlock, block, blocks))
            {
                visiting.Remove(key);
                return false;
            }

            for (var i = startIndex; i < block.Statements.Length; i++)
            {
                if (unversionedAdds.TryGetValue((blockId, i), out var addRecv))
                {
                    visiting.Remove(key);
                    if (!SameListReceiver(addRecv, receiver, globalDefs)
                        || (!startBlock.ExceptionSuccessors.IsDefaultOrEmpty
                            && !block.ExceptionSuccessors.IsDefaultOrEmpty
                            && !JointSolver.ExceptionPathFacts.SameHandlers(startBlock, block, blocks)))
                    {
                        return false;
                    }

                    result.Add((blockId, i));
                    return true;
                }

                var stmt = block.Statements[i];
                if (i == block.Statements.Length - 1)
                {
                    if (stmt is SemanticStatement.Branch jump)
                    {
                        var branchOk = Step(jump.TargetBlock, 0, depth + 1);
                        visiting.Remove(key);
                        return branchOk;
                    }

                    if (stmt is SemanticStatement.ConditionalBranch cond)
                    {
                        if (TryMatchItemsNullGuard(cond, receiver, blocks, cfg, globalDefs, out var nonNullNext, out var hoistedCopies))
                        {
                            var guardOk = Step(nonNullNext, 0, depth + 1);
                            if (guardOk)
                            {
                                guards[blockId] = (nonNullNext, hoistedCopies);
                            }

                            visiting.Remove(key);
                            return guardOk;
                        }

                        if (IsPureTransparentExpression(cond.Condition, receiver, globalDefs, allowListHeaderFields: false))
                        {
                            var condOk = Step(cond.TrueBlock, 0, depth + 1) && Step(cond.FalseBlock, 0, depth + 1);
                            visiting.Remove(key);
                            return condOk;
                        }
                    }
                }

                if (!IsPureTransparentLocalAssign(stmt, receiver, receiverLocals, globalDefs, allowVersionFieldRead: false))
                {
                    visiting.Remove(key);
                    return false;
                }
            }

            visiting.Remove(key);
            return false;
        }
    }

    private static bool TryTraceBackwardToVersionWrites(
        (int Block, int Index) targetAdd,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        IReadOnlyDictionary<(int Block, int Index), VersionCandidate> versionCandidates,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs,
        out HashSet<(int Block, int Index)> reachingWrites)
    {
        var result = new HashSet<(int Block, int Index)>();
        var receiverLocals = ReceiverRootLocals(receiver, globalDefs);
        var addBlock = blocks[targetAdd.Block];
        var visiting = new HashSet<(int Block, int Index)>();
        var ok = StepBack(targetAdd.Block, targetAdd.Index - 1, 0);
        reachingWrites = result;
        return ok;

        bool StepBack(int blockId, int fromIndex, int depth)
        {
            if (depth > 16 || !blocks.TryGetValue(blockId, out var block))
            {
                return false;
            }

            var key = (blockId, fromIndex);
            if (!visiting.Add(key))
            {
                return false;
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty
                && !JointSolver.ExceptionPathFacts.SameHandlers(addBlock, block, blocks))
            {
                visiting.Remove(key);
                return false;
            }

            for (var i = fromIndex; i >= 0; i--)
            {
                if (versionCandidates.TryGetValue((blockId, i), out var cand))
                {
                    visiting.Remove(key);
                    if (!SameListReceiver(cand.Receiver, receiver, globalDefs))
                    {
                        return false;
                    }

                    result.Add((blockId, i));
                    return true;
                }

                var stmt = block.Statements[i];
                if (i == block.Statements.Length - 1 && stmt is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    continue;
                }

                if (!IsPureTransparentLocalAssign(stmt, receiver, receiverLocals, globalDefs, allowVersionFieldRead: false))
                {
                    visiting.Remove(key);
                    return false;
                }
            }

            var preds = cfg.PredecessorsOf(blockId);
            if (preds.IsDefaultOrEmpty)
            {
                visiting.Remove(key);
                return false;
            }

            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var predBlock))
                {
                    visiting.Remove(key);
                    return false;
                }

                var term = predBlock.Statements.LastOrDefault();
                if (term is SemanticStatement.ConditionalBranch cond)
                {
                    if (TryMatchItemsNullGuard(cond, receiver, blocks, cfg, globalDefs, out var nonNullNext, out _))
                    {
                        if (nonNullNext != blockId)
                        {
                            visiting.Remove(key);
                            return false;
                        }
                    }
                    else if (!IsPureTransparentExpression(cond.Condition, receiver, globalDefs, allowListHeaderFields: false))
                    {
                        visiting.Remove(key);
                        return false;
                    }
                }
                else if (term is not SemanticStatement.Branch)
                {
                    visiting.Remove(key);
                    return false;
                }

                if (!StepBack(predId, predBlock.Statements.Length - 2, depth + 1))
                {
                    visiting.Remove(key);
                    return false;
                }
            }

            visiting.Remove(key);
            return true;
        }
    }

    private static bool TryMatchItemsNullGuard(
        SemanticStatement.ConditionalBranch cond,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        out int nonNullTarget,
        out ImmutableArray<SemanticStatement.Assign> hoistedPhiCopies)
    {
        nonNullTarget = -1;
        hoistedPhiCopies = ImmutableArray<SemanticStatement.Assign>.Empty;
        if (cond.TrueBlock == cond.FalseBlock
            || !JointSolver.NullTestFacts.TryRead(cond.Condition, out var tested, out var nullWhenTrue))
        {
            return false;
        }

        var peeled = PeelConversions(tested);
        var isItemsOfReceiver =
            (peeled is SemanticExpression.Field { IsStatic: false, Key.Name: "_items", Receiver: { } itemsRecv }
                && SameListReceiver(itemsRecv, receiver, defs))
            || (TryExtractItemsOwner(peeled, defs, out var arrOwner)
                && SameListReceiver(arrOwner, receiver, defs));
        if (!isItemsOfReceiver)
        {
            return false;
        }

        var throwTarget = nullWhenTrue ? cond.TrueBlock : cond.FalseBlock;
        var candidateNext = nullWhenTrue ? cond.FalseBlock : cond.TrueBlock;
        if (!JointSolver.ExceptionPathFacts.TryProtectedThrow(throwTarget, blocks, "NullReferenceException", out var throwRegion, out _, allowObservableWrites: true)
            || !HasOnlyPrivateThrowWrites(throwTarget, candidateNext, throwRegion, blocks, cfg, out var hoistedList))
        {
            return false;
        }

        hoistedPhiCopies = [.. hoistedList];
        nonNullTarget = candidateNext;
        return true;
    }

    private static SemanticMethod? TryRescuePureSingleDefinitions(
        SemanticMethod before,
        SemanticMethod after,
        IReadOnlyCollection<int> lostIds)
    {
        var assignCounts = new Dictionary<int, int>();
        var assignStmts = new Dictionary<int, SemanticStatement.Assign>();
        foreach (var stmt in before.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc } assign)
            {
                assignCounts[loc.Id] = assignCounts.GetValueOrDefault(loc.Id) + 1;
                assignStmts[loc.Id] = assign;
            }
        }

        var survivingDefs = new HashSet<int>(
            after.Blocks.SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Assign>()
                .Select(a => a.Target)
                .OfType<SemanticExpression.Local>()
                .Select(l => l.Id));

        static bool IsPureMetadataOrConst(SemanticExpression expr, HashSet<int> availableLocals) =>
            expr switch
            {
                SemanticExpression.Constant or SemanticExpression.Parameter => true,
                SemanticExpression.Local loc => availableLocals.Contains(loc.Id),
                SemanticExpression.RuntimeIntrinsic { Name: var name } intr
                    when name.StartsWith("metadata.", StringComparison.Ordinal) =>
                    intr.Arguments.All(arg => IsPureMetadataOrConst(arg, availableLocals)),
                _ => false
            };

        var toPrepend = new List<SemanticStatement>();
        foreach (var id in lostIds.Order())
        {
            if (assignCounts.GetValueOrDefault(id) != 1
                || !assignStmts.TryGetValue(id, out var assign)
                || !IsPureMetadataOrConst(assign.Value, survivingDefs))
            {
                return null;
            }

            toPrepend.Add(assign);
            survivingDefs.Add(id);
        }

        var entry = after.Blocks.FirstOrDefault(b => b.Id == after.EntryBlockId);
        if (entry is null)
        {
            return null;
        }

        var updatedEntry = entry with { Statements = [.. toPrepend, .. entry.Statements] };
        var map = new Dictionary<int, SemanticBlock> { [entry.Id] = updatedEntry };
        return SemanticReachability.KeepReachable(after, map);
    }

    private static HashSet<int> ReceiverRootLocals(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> defs)
    {
        var ids = new HashSet<int>();
        foreach (var local in SemanticExpressionWalk.All(receiver).OfType<SemanticExpression.Local>())
        {
            ids.Add(local.Id);
        }

        var alias = StableAlias(receiver, defs);
        foreach (var local in SemanticExpressionWalk.All(alias).OfType<SemanticExpression.Local>())
        {
            ids.Add(local.Id);
        }

        return ids;
    }

    private static bool IsPureTransparentLocalAssign(
        SemanticStatement statement,
        SemanticExpression receiver,
        HashSet<int> receiverLocals,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        bool allowVersionFieldRead)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
        {
            if (receiverLocals.Contains(target.Id))
            {
                return false;
            }

            return IsPureTransparentExpression(rhs, receiver, defs, allowListHeaderFields: true, allowVersionFieldRead: allowVersionFieldRead);
        }

        // 对刚分配的不相交非 List 新对象或独立值类型局部写入实例字段（必不与引用类型 List<T> 别名）：
        // 如 `var item = new Entry(...); item.id = x; list.Add(item);` 或 `NodeLink s; s.AreaID = ...; list.Add(s);`。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fieldOwner },
                Value: var fieldRhs
            }
            && !receiverLocals.Contains(fieldOwner.Id)
            && (fieldOwner.Type is TypeConstraint.ManagedValue
                || (defs.TryGetValue(fieldOwner.Id, out var ownerDef)
                    && IsDisjointFreshNonListAllocation(ownerDef))))
        {
            return IsPureTransparentExpression(fieldRhs, receiver, defs, allowListHeaderFields: true, allowVersionFieldRead: allowVersionFieldRead);
        }

        return false;
    }

    private static bool IsDisjointFreshNonListAllocation(SemanticExpression expression)
    {
        var peeled = PeelConversions(expression);
        return peeled switch
        {
            SemanticExpression.NewObject { ObjectType.Name: not ("List" or "List`1") } => true,
            SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew, Type: TypeConstraint.ManagedReference { Type: { Name: not ("List" or "List`1") } } } => true,
            SemanticExpression.NewArray => true,
            _ => false
        };
    }

    private static bool IsPureTransparentExpression(
        SemanticExpression expression,
        SemanticExpression listReceiver,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        bool allowListHeaderFields,
        bool allowVersionFieldRead = false)
    {
        switch (expression)
        {
            case SemanticExpression.Local:
            case SemanticExpression.Parameter:
            case SemanticExpression.Constant:
                return true;
            case SemanticExpression.Unary { Operator: not ("deref" or "addr" or "throw") } unary:
                return IsPureTransparentExpression(unary.Operand, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead);
            case SemanticExpression.Binary { Operator: not ("/" or "%") } binary:
                return IsPureTransparentExpression(binary.Left, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead)
                    && IsPureTransparentExpression(binary.Right, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead);
            case SemanticExpression.NewObject { ObjectType.Name: not ("List" or "List`1"), Arguments.IsEmpty: true }:
                return true;
            case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew } alloc:
                return alloc.Arguments.All(arg => IsPureTransparentExpression(arg, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead));
            case SemanticExpression.NewArray newArr:
                return newArr.Lengths.All(len => SemanticConstants.TryInt64(len, out var n) && n >= 0)
                    && (newArr.Elements.IsDefaultOrEmpty
                        || newArr.Elements.All(el => IsPureTransparentExpression(el, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead)));
            case SemanticExpression.RuntimeIntrinsic { Operation: null } intr
                when JointSolver.BoxingFacts.IsToken(intr)
                    || (intr.Arguments.IsEmpty
                        && (intr.Name.StartsWith("metadata.", StringComparison.Ordinal)
                            || intr.Name.StartsWith("typeof", StringComparison.Ordinal))):
                return true;
            case SemanticExpression.Field { IsStatic: false, Key.Name: var fieldName, Receiver: { } fieldRecv }:
                if (fieldName == "_version" && !allowVersionFieldRead)
                {
                    return false;
                }

                if (allowListHeaderFields
                    && fieldName is "_items" or "_size" or "Count" or "_version"
                    && SameListReceiver(fieldRecv, listReceiver, defs))
                {
                    return true;
                }

                if (allowListHeaderFields
                    && fieldName == "Length"
                    && TryExtractItemsOwner(fieldRecv, defs, out var arrOwner)
                    && SameListReceiver(arrOwner, listReceiver, defs))
                {
                    return true;
                }

                // 已证明非空或为值类型/this/刚分配新对象的安全字段读取
                return PeelConversions(fieldRecv) is SemanticExpression.Parameter { Index: 0 }
                    || (PeelConversions(fieldRecv) is SemanticExpression.Local recvLoc
                        && defs.TryGetValue(recvLoc.Id, out var recvDef)
                        && IsDisjointFreshNonListAllocation(recvDef))
                    || fieldRecv.Type is TypeConstraint.ManagedValue
                        && IsPureTransparentExpression(fieldRecv, listReceiver, defs, allowListHeaderFields, allowVersionFieldRead);
            default:
                return false;
        }
    }

    /// <summary>
    /// 清理内联 <c>List&lt;T&gt;.Add</c> 折叠与 <c>_version</c> / <c>_items == null</c> 吸收后遗留的无读取列表头临时局部
    /// （例如 <c>int[] items = list._items;</c>、<c>int version = list._version;</c>、<c>int v = version + 1;</c>）。
    /// </summary>
    private static VersionDrop PruneDeadListScratchLocals(SemanticMethod method)
    {
        var totalDropped = 0;
        var current = method;
        for (var pass = 0; pass < 4; pass++)
        {
            var readLocals = new HashSet<int>();
            foreach (var block in current.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    foreach (var id in ReadLocalsOf(stmt))
                    {
                        readLocals.Add(id);
                    }
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            var passDropped = 0;
            foreach (var block in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var rhs }
                        && !readLocals.Contains(local.Id)
                        && IsDeadListScratchRhs(rhs))
                    {
                        changed = true;
                        passDropped++;
                        continue;
                    }

                    builder.Add(stmt);
                }

                if (changed)
                {
                    rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
                }
            }

            if (passDropped == 0)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, rewritten);
            totalDropped += passDropped;
        }

        return new VersionDrop(current, totalDropped);
    }

    private static bool IsDeadListScratchRhs(SemanticExpression rhs)
    {
        var peeled = PeelConversions(rhs);
        return peeled switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: false, Key.Name: "_items" or "_size" or "_version" or "_array" or "Count" or "Length", Receiver: { } recv }
                => IsPureScratchReceiver(recv),
            SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } bin
                => IsDeadListScratchRhs(bin.Left) && IsDeadListScratchRhs(bin.Right),
            _ => false
        };
    }

    private static bool IsPureScratchReceiver(SemanticExpression expr)
    {
        var peeled = PeelConversions(expr);
        return peeled is SemanticExpression.Local or SemanticExpression.Parameter
            || peeled is SemanticExpression.Field { Receiver: var inner } && (inner is null || IsPureScratchReceiver(inner));
    }

    /// <summary>
    /// 宽值类型的 <c>list.Add(x)</c> 折完之后，写槽那次
    /// <c>memcpy(_items[i], &amp;x, sizeof(T))</c> 或把 out 槽再搬到 Add 实参的
    /// <c>memcpy(&amp;item, &amp;entry, sizeof(T))</c> 还在。源码只有一次 Add。
    /// 体积必须对上 List&lt;T&gt; 的 T，不能只凭 memcpy 三个实参去删。
    /// </summary>
    private static VersionDrop DropAbsorbedValueTypeMemcpy(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        if (lookup is null)
        {
            return new VersionDrop(method, 0);
        }

        var lists = ListLocals(method, lookup);
        if (lists.Count == 0)
        {
            return new VersionDrop(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var dropped = 0;
        foreach (var block in method.Blocks)
        {
            var replacements = new Dictionary<int, SemanticStatement>();
            var skip = new HashSet<int>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (!TryMemcpyOperands(statement, definitions, out var dest, out var src, out var size)
                    || !TryNearbyAdd(block.Statements, index, definitions, out var add, out var addIndex)
                    || !TryListElementOfAdd(add, lists, out var element)
                    || lookup.UnboxedInstanceSize(element) is not { } stride
                    || !SizesMatch(stride, size))
                {
                    continue;
                }

                var item = add.Arguments[0];
                if (SameAddItem(src, item, definitions))
                {
                    skip.Add(index);
                    continue;
                }

                if (!SameAddItem(dest, item, definitions)
                    || !IsRecoveredValue(src, definitions))
                {
                    continue;
                }

                replacements[addIndex] = ReplaceAddItem(block.Statements[addIndex], src);
                skip.Add(index);
            }

            if (skip.Count == 0 && replacements.Count == 0)
            {
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(
                block.Statements.Length - skip.Count);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (skip.Contains(index))
                {
                    dropped++;
                    continue;
                }

                statements.Add(
                    replacements.TryGetValue(index, out var replaced)
                        ? replaced
                        : block.Statements[index]);
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? new VersionDrop(method, 0)
            : new VersionDrop(
                SemanticReachability.KeepReachable(method, rewritten),
                dropped);
    }

    private static bool TryNearbyAdd(
        ImmutableArray<SemanticStatement> statements,
        int memcpyIndex,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Call add,
        out int addIndex)
    {
        add = null!;
        addIndex = -1;
        // memcpy 只能在 Add 之前准备槽/实参，不允许越过别的调用、写存储或破坏操作去匹配 Add 之后发生的 memcpy。
        for (var index = memcpyIndex + 1; index < statements.Length && index <= memcpyIndex + 4; index++)
        {
            if (TryAddCall(statements[index], out add))
            {
                addIndex = index;
                return true;
            }

            if (statements[index] is SemanticStatement.StoreIntrinsic
                or SemanticStatement.Return
                or SemanticStatement.ConditionalBranch
                or SemanticStatement.Branch
                || statements[index] is SemanticStatement.Expression { Value: SemanticExpression.Call }
                || statements[index] is SemanticStatement.Assign { Target: not SemanticExpression.Local }
                || statements[index] is SemanticStatement.Assign { Value: SemanticExpression.Call })
            {
                return false;
            }
        }

        _ = definitions;
        return false;
    }

    private static bool TryAddCall(SemanticStatement statement, out SemanticExpression.Call add)
    {
        add = null!;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { DisplayName: "Add", Arguments.Length: 1 } call
            })
        {
            return false;
        }

        add = call;
        return true;
    }

    private static bool TryListElementOfAdd(
        SemanticExpression.Call add,
        IReadOnlyDictionary<int, TypeKey> lists,
        out TypeKey element,
        IInstanceFieldLookup? lookup = null)
    {
        element = default;
        if (add.Receiver is SemanticExpression.Local receiver
            && lists.TryGetValue(receiver.Id, out var listType)
            && listType.Arguments.Length == 1)
        {
            element = listType.Arguments[0];
            return true;
        }

        if (add.Method is { DeclaringType: var declaring }
            && TryAsListType(declaring, lookup, out var resolvedDeclaring)
            && resolvedDeclaring.Arguments.Length == 1)
        {
            element = resolvedDeclaring.Arguments[0];
            return true;
        }

        return false;
    }

    private static bool SizesMatch(int stride, long size) =>
        stride == size
        || stride > 0 && size > stride && size - stride < 8 && size % 8 == 0;

    private static bool TryMemcpyOperands(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long size)
    {
        dest = default!;
        src = default!;
        size = 0;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic call
            }
            || call.Name is not ("call.memcpy" or "memcpy" or "call.memmove" or "memmove"
                or "call.unknown" or "call.indirect"))
        {
            return false;
        }

        var arguments = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call.Arguments);
        return arguments.Length >= 3
            && SemanticConstants.TryInt64(
                SemanticDefinitions.Deref(arguments[2], definitions),
                out size)
            && size is >= 16 and <= 4096
            && (dest = arguments[0]) is not null
            && (src = arguments[1]) is not null;
    }

    private static bool IsRecoveredValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        return current is SemanticExpression.Local
            {
                Type: TypeConstraint.ManagedValue
            }
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.Call
            or SemanticExpression.ArrayElement
            or SemanticExpression.NewObject;
    }

    private static SemanticStatement ReplaceAddItem(SemanticStatement statement, SemanticExpression item)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call add
            } expression)
        {
            return statement;
        }

        return expression with { Value = add with { Arguments = [item] } };
    }

    private static bool TryAddAfter(
        ImmutableArray<SemanticStatement> statements,
        int versionIndex,
        out SemanticExpression receiver)
    {
        receiver = null!;
        for (var index = versionIndex + 1; index < statements.Length; index++)
        {
            if (TryAddReceiver(statements[index], out receiver))
            {
                return true;
            }

            if (statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local
                })
            {
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryFirstAction(SemanticBlock block, out SemanticStatement statement)
    {
        foreach (var candidate in block.Statements)
        {
            if (candidate is SemanticStatement.Assign { Target: SemanticExpression.Local })
            {
                continue;
            }

            statement = candidate;
            return true;
        }

        statement = null!;
        return false;
    }

    private static int? LastActionIndex(SemanticBlock block)
    {
        var end = block.Statements.Length;
        if (end > 0 && block.Statements[end - 1] is SemanticStatement.Branch)
        {
            end--;
        }

        for (var index = end - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local
                })
            {
                continue;
            }

            return index;
        }

        return null;
    }

    private static bool TryAddReceiver(SemanticStatement statement, out SemanticExpression receiver)
    {
        receiver = null!;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { DisplayName: "Add", Receiver: { } callReceiver }
            })
        {
            return false;
        }

        receiver = callReceiver;
        return true;
    }

    private readonly record struct SameBlockFold(SemanticBlock Block, int Folded);

    private readonly record struct SplitFold(
        IReadOnlyDictionary<int, SemanticBlock> Blocks,
        int Folded);

    /// <summary>
    /// 容量臂里写进 <c>_items[i]</c> 的一截。offset 已经是相对元素起点的字节。
    /// <see cref="Field"/> 是 UnknownStore 先收成的 <c>items[i].f</c>。
    /// </summary>
    private readonly record struct SlotWrite(
        long Offset,
        SemanticExpression Value,
        SemanticExpression? Leftover,
        SemanticExpression.Field? Field = null,
        int LaneWidth = 0);

    /// <summary>成对写（<c>stp</c>）每一路的字节宽：指令总宽的一半（<c>stp x, x</c> 16 → 8，<c>stp w, w</c> 8 → 4）；不知道时为 0。</summary>
    private static int PairLaneWidth(SemanticStatement.StoreIntrinsic store, SemanticExpression? leftover) =>
        leftover is not null && store.AccessWidth > 0 && store.AccessWidth % 2 == 0 ? store.AccessWidth / 2 : 0;

    private static SameBlockFold? TryFoldSameBlock(
        SemanticBlock block,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Block, int Index)> consumed,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        var version = (int?)null;
        var size = (int?)null;
        var item = (int?)null;
        SemanticExpression? added = null;
        SemanticExpression? itemDestination = null;
        TypeKey? listType = null;
        SemanticExpression? receiver = null;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.StoreIntrinsic store
                || !TryParseStore(store, definitions, out var value, out var leftover, out var destination, out var offset, layout))
            {
                continue;
            }

            if (destination is SemanticExpression.Local local
                && lists.TryGetValue(local.Id, out var type))
            {
                if (offset == layout.Version && IsIncrement(value, definitions))
                {
                    if (receiver is not null && !SameListReceiver(local, receiver, definitions))
                    {
                        continue;
                    }

                    version = index;
                    listType = type;
                    receiver = local;
                }
                else if (offset == layout.Size && IsIncrement(value, definitions))
                {
                    if (receiver is not null && !SameListReceiver(local, receiver, definitions))
                    {
                        continue;
                    }

                    size = index;
                    receiver ??= local;
                    listType ??= type;
                }

                continue;
            }

            if (IsArrayDataStore(offset, destination, lists, definitions, layout)
                && TryItemValue(value, leftover, definitions, out var reconstructed))
            {
                item = index;
                added = reconstructed;
                itemDestination = destination;
            }
        }

        if (version is not { } versionIndex
            || size is not { } sizeIndex
            || item is not { } itemIndex
            || added is null
            || itemDestination is null
            || listType is not { } knownList
            || receiver is null)
        {
            return null;
        }

        // 若 _items 拥有者能解析到具体的 List，必须和 _version/_size 的接收者一致；
        // 且三步之间不得跨越可能改写 List 或元素的调用/存储。
        if ((TryItemsOwner(itemDestination, out var directOwner, layout)
                || (TryArrayRoot(itemDestination, lists, definitions, out var root, layout)
                    && TryItemsOwner(root, out directOwner, layout)))
            && !SameListReceiver(directOwner, receiver, definitions))
        {
            return null;
        }

        var receiverLocals = SemanticExpressionWalk.All(receiver)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var addedLocals = SemanticExpressionWalk.All(added)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();

        var firstIndex = Math.Min(versionIndex, Math.Min(sizeIndex, itemIndex));
        var lastIndex = Math.Max(versionIndex, Math.Max(sizeIndex, itemIndex));
        var placeIndex = itemIndex;
        var minVersionPlace = Math.Min(versionIndex, placeIndex);
        var maxVersionPlace = Math.Max(versionIndex, placeIndex);
        var minSizePlace = Math.Min(sizeIndex, placeIndex);
        var maxSizePlace = Math.Max(sizeIndex, placeIndex);
        var minItemPlace = Math.Min(itemIndex, placeIndex);
        var maxItemPlace = Math.Max(itemIndex, placeIndex);

        for (var between = firstIndex + 1; between < lastIndex; between++)
        {
            if (between == versionIndex || between == sizeIndex || between == itemIndex)
            {
                continue;
            }

            var mid = block.Statements[between];
            if (mid is SemanticStatement.Expression { Value: SemanticExpression.Call }
                or SemanticStatement.Assign { Value: SemanticExpression.Call }
                or SemanticStatement.StoreIntrinsic
                or SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                return null;
            }

            if (mid is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal }
                && (receiverLocals.Contains(assignedLocal.Id)
                    || (between > minItemPlace && between < maxItemPlace && addedLocals.Contains(assignedLocal.Id))))
            {
                return null;
            }

            if (between > minVersionPlace && between < maxVersionPlace
                && ReadsAliasingListMemory(mid, "_version"))
            {
                return null;
            }

            if (between > minSizePlace && between < maxSizePlace
                && ReadsAliasingListMemory(mid, "_size", "Count"))
            {
                return null;
            }

            if (between > minItemPlace && between < maxItemPlace
                && ReadsAliasingArrayElement(mid))
            {
                return null;
            }
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (index == placeIndex)
            {
                var sameCallEv = block.Statements[index].Evidence.Add(VersionedAddMarker);
                statements.Add(new SemanticStatement.Expression(
                    AddCall(knownList, receiver, added, sameCallEv, lookup, layout.CoreLib),
                    sameCallEv));
                consumed.Add((block.Id, index));
                continue;
            }

            if (index == versionIndex || index == sizeIndex || index == itemIndex)
            {
                consumed.Add((block.Id, index));
                continue;
            }

            statements.Add(block.Statements[index]);
        }

        return new SameBlockFold(
            new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors),
            1);
    }

    private static SplitFold? TryFoldSplit(
        SemanticMethod method,
        SemanticBlock block,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Block, int Index)> consumed,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        var versionIndex = -1;
        TypeKey? listType = null;
        SemanticExpression? receiver = null;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (consumed.Contains((block.Id, index))
                || block.Statements[index] is not SemanticStatement.StoreIntrinsic store
                || !TryParseStore(store, definitions, out var value, out _, out var destination, out var offset, layout)
                || offset != layout.Version
                || !IsIncrement(value, definitions)
                || destination is not SemanticExpression.Local local
                || !lists.TryGetValue(local.Id, out var type))
            {
                continue;
            }

            versionIndex = index;
            listType = type;
            receiver = local;
            break;
        }

        if (versionIndex < 0 || listType is not { } knownList || receiver is null)
        {
            return null;
        }

        if (!TryFindAddParts(
                method,
                block.Id,
                receiver,
                lists,
                out var added,
                out var join,
                out var removed,
                definitions,
                layout))
        {
            return null;
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        var blocksById = BlocksOf(method);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (index == versionIndex)
            {
                // 实参若是被跳过的臂里的纯拷贝，那条拷贝随臂一起变得不可达：提到 Add 之前。
                statements.AddRange(ArmCopiesOf(added, blocksById, SkippedRegion(block, join, blocksById)));
                statements.AddRange(ResizeArgumentStores(added, removed, blocksById, receiver, definitions, layout));
                var splitCallEv = block.Statements[index].Evidence.Add(VersionedAddMarker);
                statements.Add(new SemanticStatement.Expression(
                    AddCall(knownList, receiver, added, splitCallEv, lookup, layout.CoreLib),
                    splitCallEv));
                continue;
            }

            if (index == block.Statements.Length - 1)
            {
                switch (block.Statements[index])
                {
                    case SemanticStatement.ConditionalBranch branch:
                        statements.Add(new SemanticStatement.Branch(join, branch.Evidence));
                        continue;
                    case SemanticStatement.Branch jump:
                        statements.Add(jump with { TargetBlock = join });
                        continue;
                }
            }

            statements.Add(block.Statements[index]);
        }

        var rewritten = new Dictionary<int, SemanticBlock>
        {
            [block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                CoveringHandlers(method, block, removed.Select(item => item.Item1)))
        };
        foreach (var (id, index) in removed)
        {
            if (id == block.Id || consumed.Contains((id, index)))
            {
                continue;
            }

            consumed.Add((id, index));
            rewritten[id] = WithoutConsumed(method, id, consumed);
        }

        return new SplitFold(rewritten, 1);
    }

    /// <summary>实参是抄进去的那段帧（`copy = item; AddWithResize(&amp;copy)`）时，Add 读的还是它：慢路径里调用之前写帧的那几句要跟到 Add 前面。</summary>
    private static IEnumerable<SemanticStatement> ResizeArgumentStores(
        SemanticExpression added,
        HashSet<(int Block, int Index)> removed,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null)
    {
        if (!IsFrameAddress(added, definitions))
        {
            yield break;
        }

        foreach (var (id, index) in removed)
        {
            var statements = blocks[id].Statements;
            if (!IsResize(statements[index], receiver, out _, definitions))
            {
                continue;
            }

            for (var before = 0; before < index; before++)
            {
                if (statements[before] is SemanticStatement.StoreIntrinsic store
                    && TryParseStore(store, definitions, out _, out _, out var destination, out _, layout)
                    && IsFrameAddress(destination, definitions))
                {
                    yield return store;
                }
            }
        }
    }

    /// <summary>
    /// 一次折叠里会删掉同一块的多条语句。下标必须对着原始块，
    /// 不能对着已经删短的列表，否则元素写后面的 <c>goto</c> 会被当成下一条写删掉。
    /// </summary>
    private static SemanticBlock WithoutConsumed(
        SemanticMethod method,
        int blockId,
        HashSet<(int Block, int Index)> consumed)
    {
        var original = method.Blocks.First(block => block.Id == blockId);
        var kept = original.Statements
            .Where((statement, index) => !consumed.Contains((blockId, index)))
            .ToImmutableArray();
        return new SemanticBlock(blockId, kept, original.ExceptionSuccessors);
    }

    /// <summary>
    /// 折成的 Add 落在判容量的块上：LSDA 只登记调用点，写屏障和 <c>AddWithResize</c> 所在的块才带异常边，判容量的块没有。
    /// 收走那些块时异常边要跟过来，不然这次 Add 就落到了 try 外面，后面那份 finally 也认不出来了（DictionaryList.Add 的 <c>lock</c>）。
    /// </summary>
    private static ImmutableArray<int> CoveringHandlers(SemanticMethod method, SemanticBlock block, IEnumerable<int> removedFrom)
    {
        if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            return block.ExceptionSuccessors;
        }

        var ids = removedFrom.ToHashSet();
        return method.Blocks.FirstOrDefault(other => ids.Contains(other.Id) && !other.ExceptionSuccessors.IsDefaultOrEmpty)?.ExceptionSuccessors
            ?? block.ExceptionSuccessors;
    }

    /// <summary>
    /// 没有落到 <c>list+28</c> 的 <c>_version++</c> 时，内联 Add 仍是「容量判断 +
    /// 写槽 / AddWithResize」。只看这个条件的两臂，不往下扫别的 Add，免得把
    /// 不相干的 <c>if</c> 收掉。源码不会写出 <c>AddWithResize</c>，看见它就该收成
    /// <c>Add</c>。
    /// </summary>
    private static SplitFold? TryFoldCapacity(
        SemanticMethod method,
        SemanticBlock block,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Block, int Index)> consumed,
        IInstanceFieldLookup? lookup,
        ListLayout layout)
    {
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
        {
            return null;
        }

        var blocks = BlocksOf(method);
        if (!TrySkipEmptyGotos(blocks, branch.TrueBlock, out var trueArm)
            || !TrySkipEmptyGotos(blocks, branch.FalseBlock, out var falseArm)
            || trueArm == falseArm)
        {
            return null;
        }

        foreach (var (receiver, type) in ListReceivers(lists, method, branch.Evidence, lookup))
        {
            SemanticExpression? falseItem = null;
            HashSet<(int Block, int Index)> falseRemoved = [];
            var falseJoin = -1;
            var falseResize = false;
            var falseInits = ImmutableArray<SemanticStatement>.Empty;
            SemanticStatement? falseExit = null;
            var falsePreVersionBumps = 0;
            List<SemanticStatement> falsePostVersionWrites = [];
            var trueScanned = TryCapacityArm(
                method,
                blocks[trueArm],
                blocks,
                receiver,
                type,
                lists,
                definitions,
                lookup,
                layout,
                out var trueItem,
                out var trueRemoved,
                out var trueJoin,
                out var trueResize,
                out var trueInits,
                out var trueExit,
                out var truePreVersionBumps,
                out var truePostVersionWrites);
            var falseScanned = trueScanned && TryCapacityArm(
                method,
                blocks[falseArm],
                blocks,
                receiver,
                type,
                lists,
                definitions,
                lookup,
                layout,
                out falseItem,
                out falseRemoved,
                out falseJoin,
                out falseResize,
                out falseInits,
                out falseExit,
                out falsePreVersionBumps,
                out falsePostVersionWrites);
            var trueTotalBumps = truePreVersionBumps + truePostVersionWrites.Count;
            var falseTotalBumps = falsePreVersionBumps + falsePostVersionWrites.Count;
            if (!trueScanned
                || !falseScanned
                || trueItem is null
                || falseItem is null
                || !SameAddItem(trueItem, falseItem, definitions)
                    && !HasValueTypeInits(trueInits, falseInits)
                || trueResize == falseResize
                || trueTotalBumps != falseTotalBumps
                || !SameArmExit(trueExit, trueJoin, falseExit, falseJoin, blocks))
            {
                if (TraceFold && trueScanned && falseScanned)
                {
                    Console.Error.WriteLine(
                        $"[addfold] {method.Method} B{block.Id} {SemanticDump.Expression(receiver)}: 两臂对不上 "
                        + $"true=({(trueItem is null ? "-" : SemanticDump.Expression(trueItem))}, resize={trueResize}, join={trueJoin}, v={trueTotalBumps}) "
                        + $"false=({(falseItem is null ? "-" : SemanticDump.Expression(falseItem))}, resize={falseResize}, join={falseJoin}, v={falseTotalBumps})");
                }

                continue;
            }

            var removed = trueRemoved.Concat(falseRemoved).ToHashSet();
            if (removed.Any(item => consumed.Contains(item)))
            {
                continue;
            }

            // 折成的 Add 之后接慢路径（真的调过 AddWithResize 的那一臂）的续接：那一臂调用之后的代码本来就假设
            // 调用破坏了全部易失寄存器，需要的值都重新装过，接在一次不透明的 Add 调用之后同样成立。它的中转块
            // 里是给后续代码的 φ 拷贝（`len = arr.Length` 之类），不是这次 Add 的结果，不能越过去直接汇到公共后继。
            var (resizeArm, join) = trueResize ? (trueArm, trueJoin) : (falseArm, falseJoin);
            var resizePreBumps = trueResize ? truePreVersionBumps : falsePreVersionBumps;
            var resizePostVersionWrites = trueResize ? truePostVersionWrites : falsePostVersionWrites;
            var afterResize = AfterResizeAssignments(blocks, resizeArm, join, receiver, definitions);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(
                block.Statements.Length);
            var headReaching = new Dictionary<int, SemanticExpression>();
            var headView = new DefinitionOverlay(headReaching, definitions);
            var headConsumedVersion = false;
            for (var index = 0; index < block.Statements.Length - 1; index++)
            {
                var statement = block.Statements[index];
                if (!headConsumedVersion && IsVersionBump(statement, receiver, headView, layout))
                {
                    headConsumedVersion = true;
                    consumed.Add((block.Id, index));
                    continue;
                }

                statements.Add(statement);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local headTarget } headAssign)
                {
                    headReaching[headTarget.Id] = headAssign.Value;
                }
            }

            // 实参和给它拼值的那几句要出自同一臂：容量臂拼回的 item 优先（逐字段写进元素的那几句最干净），
            // 否则用慢路径在临时量上拼出来的那个实参。
            // 慢路径 AddWithResize 的实参本身已经是一颗完整的元素值（`new KeyValuePair(k, v)`、元素类型的局部 / 字段）时用它：
            // 那就是 Add 的实参，比照快路径的几次写拼回来可靠。
            var (capacityItem, capacityInits) = trueResize ? (falseItem, falseInits) : (trueItem, trueInits);
            var (resizeItem, resizeInits) = trueResize ? (trueItem, trueInits) : (falseItem, falseInits);
            // 慢路径的实参是一颗局部、而这颗局部就是在这一臂里拼出来的（`stp xzr, x20, [sp, #8]; str xzr, [sp, #0x18]; AddWithResize(&t)`：
            // 往它里面写的那几句随这一臂一起消掉）时，它在折成的 Add 那里没有值——不是「现成的一颗元素值」，实参按容量臂拼回的那颗算
            // （spine EventQueue.Start：`eventQueueEntries.Add(new EventQueueEntry(EventType.Start, entry))` 成了 Add(一颗没人写过的局部)，
            // 以前靠声明处补的 default 掩着，entry 丢了）。
            var builtInResizeArm = resizeItem is not null
                && PeelConversions(resizeItem) is SemanticExpression.Local { Id: var builtId }
                && (trueResize ? trueRemoved : falseRemoved).Any(position =>
                    blocks.TryGetValue(position.Item1, out var armBlock)
                    && position.Item2 < armBlock.Statements.Length
                    && WritesInto(armBlock.Statements[position.Item2], builtId));
            var (addedItem, inits) = resizeInits.Length == 0 && !builtInResizeArm && IsWholeElementValue(resizeItem, type, receiver, lookup)
                ? (resizeItem, ImmutableArray<SemanticStatement>.Empty)
                : capacityInits.Length > 0
                    ? (capacityItem, capacityInits)
                    : resizeInits.Length > 0
                        ? (resizeItem, resizeInits)
                        : (PreferValueItem(trueItem, falseItem, definitions, ElementByValue(type, lookup)), ImmutableArray<SemanticStatement>.Empty);
            // 选出来的还是那颗在慢路径里拼的局部、拼它的那几句又没跟过来：折成的 Add 读的是一颗没有值的局部，这一处不收。
            if (builtInResizeArm
                && ReferenceEquals(addedItem, resizeItem)
                && !inits.Any(init => PeelConversions(resizeItem!) is SemanticExpression.Local { Id: var carried } && WritesInto(init, carried)))
            {
                if (TraceFold)
                {
                    Console.Error.WriteLine($"[addfold] {method.Method} B{block.Id} 不收：实参 {SemanticDump.Expression(addedItem)} 是慢路径里拼的，拼它的写没有跟到 Add 前面");
                }

                continue;
            }

            if (TraceFold)
            {
                Console.Error.WriteLine(
                    $"[addfold] {method.Method} B{block.Id} 收成 Add({SemanticDump.Expression(addedItem)})："
                    + $"容量臂 item={(capacityItem is null ? "-" : SemanticDump.Expression(capacityItem))} inits={capacityInits.Length}，"
                    + $"慢路径 item={(resizeItem is null ? "-" : SemanticDump.Expression(resizeItem))} inits={resizeInits.Length}，带上 {inits.Length} 句");
            }

            // 实参若是臂里的纯拷贝（快路径 `v = item; 写槽(v)`），那条拷贝随臂一起变得不可达：提到 Add 之前。
            // 要在拼值的那几句前面：慢路径先抄一份再逐字段改（`t = a.bound; t.f = v`）时，拷贝在先。
            statements.AddRange(ArmCopiesOf(addedItem, blocks, [(trueArm, trueJoin), (falseArm, falseJoin)]));
            foreach (var init in inits)
            {
                statements.Add(init);
            }

            // 版本守恒：仅当头块或 AddWithResize 之前消费了 _version++ 时本次 Add 已自带版本递增；
            // 若未消费则打上 UnversionedAddMarker 供前驱守恒吸收；任何 AddWithResize 之后提入两臂的下一操作 _version++ 原样保留在 Add 之后。
            var ownVersionConsumed = headConsumedVersion || resizePreBumps > 0;
            var callEvidence = ownVersionConsumed
                ? branch.Evidence.Add(VersionedAddMarker)
                : branch.Evidence.Add(UnversionedAddMarker);
            // 候选接收者可能只是同一个字段的另一份拷贝（按 SameListReceiver 认作同一个 List），未必在这里有定义：
            // Add 打在慢路径 AddWithResize 自己的接收者上，它就在这一处求值。
            var resolvedReceiver = ResizeReceiver(blocks, resizeArm, join, receiver, definitions) ?? receiver;
            statements.Add(new SemanticStatement.Expression(
                AddCall(
                    type,
                    resolvedReceiver,
                    addedItem,
                    callEvidence,
                    lookup,
                    layout.CoreLib),
                callEvidence));
            statements.AddRange(afterResize);
            foreach (var postVerStmt in resizePostVersionWrites)
            {
                statements.Add(postVerStmt);
            }

            statements.Add(trueExit ?? falseExit ?? new SemanticStatement.Branch(join, branch.Evidence));

            var rewritten = new Dictionary<int, SemanticBlock>
            {
                [block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    CoveringHandlers(method, block, removed.Select(item => item.Item1)))
            };
            foreach (var (removedId, index) in removed)
            {
                if (removedId == block.Id || consumed.Contains((removedId, index)))
                {
                    continue;
                }

                consumed.Add((removedId, index));
                rewritten[removedId] = WithoutConsumed(method, removedId, consumed);
            }

            return new SplitFold(rewritten, 1);
        }

        return null;
    }

    /// <summary>
    /// <paramref name="item"/> 里的局部若只在两臂里被定义、而且定义是纯拷贝 / 纯取值（<c>v = w</c>），按依赖顺序返回这些定义。
    /// 折成的 Add 跳过了两臂，这些定义不提前就丢了。定义不止一处或带效果就不提（随后的定义-使用核对会拒掉这次折叠）。
    /// </summary>
    private static List<SemanticStatement> ArmCopiesOf(
        SemanticExpression item,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<(int Arm, int Join)> arms)
    {
        var armBlocks = new List<int>();
        foreach (var (arm, join) in arms)
        {
            var current = arm;
            for (var step = 0; step < 8 && current != join && blocks.TryGetValue(current, out var block); step++)
            {
                armBlocks.Add(current);
                if (TerminatorTarget(block) is not { } next)
                {
                    break;
                }

                current = next;
            }
        }

        return ArmCopiesOf(item, blocks, armBlocks);
    }

    private static List<SemanticStatement> ArmCopiesOf(
        SemanticExpression item,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IEnumerable<int> armBlocks)
    {
        var armStatements = armBlocks.Distinct()
            .Where(blocks.ContainsKey)
            .SelectMany(id => blocks[id].Statements)
            .ToList();
        var result = new List<SemanticStatement>();
        var visiting = new HashSet<int>();
        Visit(item);
        return result;

        void Visit(SemanticExpression expression)
        {
            foreach (var local in SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>())
            {
                if (!visiting.Add(local.Id))
                {
                    continue;
                }

                var definitions = armStatements
                    .OfType<SemanticStatement.Assign>()
                    .Where(assign => assign.Target is SemanticExpression.Local target && target.Id == local.Id)
                    .ToArray();
                if (definitions is not [var definition] || !IsPureValue(definition.Value))
                {
                    continue;
                }

                Visit(definition.Value);
                result.Add(definition);
            }
        }
    }

    /// <summary>
    /// 无副作用的取值：局部 / 形参 / 常量、算术与转换（不含除法）、纯接收者上的字段读、<c>load.*</c> 内存读。
    /// 实参在 C# 里本来就先于 Add 求值，提前读元素的各个分量不改变语义。
    /// </summary>
    private static bool IsPureValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => IsPureValue(unary.Operand),
            SemanticExpression.Binary { Operator: not ("/" or "%") } binary => IsPureValue(binary.Left) && IsPureValue(binary.Right),
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPureValue(receiver),
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("load.", StringComparison.Ordinal) =>
                intrinsic.Arguments.All(IsPureValue),
            _ => false
        };

    /// <summary>折叠块原来的后继起、到 <paramref name="join"/> 为止被跳过的块（有界）。</summary>
    private static List<int> SkippedRegion(SemanticBlock block, int join, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new List<int>();
        var seen = new HashSet<int> { join, block.Id };

        // 两臂各有一块跳板才到真正的汇合（B70、B71 → B34）：join 是其中一块时不能从另一块越过汇合，走到后面循环回边上的 φ 拷贝（把它提到 Add 之前就是错码）。
        if (TrySkipEmptyGotos(blocks, join, out var beyond))
        {
            seen.Add(beyond);
        }

        var pending = new Stack<int>(Successors(block));
        while (pending.TryPop(out var id) && region.Count < 16)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var next))
            {
                continue;
            }

            region.Add(id);
            foreach (var successor in Successors(next))
            {
                pending.Push(successor);
            }
        }

        return region;
    }

    /// <summary>
    /// 慢路径那一臂里 <c>AddWithResize</c> 之后写局部的语句（按块链顺序）。它们是调用之后的续接，折成 Add 后照样要执行。
    /// 认 AddWithResize 的接收者要带上定义（同 <see cref="ResizeReceiver"/>）：折叠认的接收者常是字段读，调用打在装它的那个局部上
    /// （RFParticles.SetParticleComponents：认不出就丢了循环上界的重读 <c>len = arr.Length</c>，快路径那份拷贝也一起丢了，上界成了 0）。
    /// </summary>
    private static List<SemanticStatement> AfterResizeAssignments(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int arm,
        int join,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var result = new List<SemanticStatement>();
        var called = false;
        var current = arm;
        for (var step = 0; step < 8 && current != join && blocks.TryGetValue(current, out var block); step++)
        {
            foreach (var statement in block.Statements)
            {
                if (IsResize(statement, receiver, out _, definitions))
                {
                    called = true;
                    continue;
                }

                if (called && statement is SemanticStatement.Assign { Target: SemanticExpression.Local })
                {
                    result.Add(statement);
                }
            }

            if (TerminatorTarget(block) is not { } next)
            {
                break;
            }

            current = next;
        }

        return result;
    }

    private static bool TrySkipEmptyGotos(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id,
        out int arm)
    {
        arm = id;
        var seen = new HashSet<int>();
        while (seen.Add(arm)
            && blocks.TryGetValue(arm, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump)
        {
            arm = jump.TargetBlock;
        }

        return blocks.ContainsKey(arm);
    }

    private static bool TryCapacityArm(
        SemanticMethod method,
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression receiver,
        TypeKey listType,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        ListLayout layout,
        out SemanticExpression? item,
        out HashSet<(int Block, int Index)> removed,
        out int join,
        out bool resize,
        out ImmutableArray<SemanticStatement> inits,
        out SemanticStatement? exit,
        out int preResizeVersionBumps,
        out List<SemanticStatement> postResizeVersionWrites)
    {
        item = null;
        removed = [];
        resize = false;
        inits = [];
        exit = null;
        preResizeVersionBumps = 0;
        postResizeVersionWrites = [];
        // 容量臂经常被拆成「_size++」和「写元素」两块，中间只有一条直线。
        // 汇合块有两条前驱，不能跟进去。
        var chain = new List<SemanticBlock> { block };
        for (var step = 0; step < 6; step++)
        {
            if (TerminatorTarget(chain[^1]) is not { } next
                || !blocks.TryGetValue(next, out var follower)
                || !IsPrivateContinuation(chain[^1].Id, next, blocks))
            {
                break;
            }

            chain.Add(follower);
        }

        join = TerminatorTarget(chain[^1]) ?? -1;
        if (join < 0)
        {
            // clang 把 Add 之后的那段并进了两臂（`Add(x); if (n == 0) …` 两臂各带一份判断，或两臂都直接 return）：
            // 臂以同一个出口结束也行，出口不许读臂里才算出来的局部（TryFoldCapacity 再比两臂的出口）。
            exit = chain[^1].Statements.LastOrDefault() as SemanticStatement;
            if (exit is not (SemanticStatement.ConditionalBranch or SemanticStatement.Return)
                || ReadsArmLocal(exit, chain))
            {
                return ArmRejected(method, block, receiver, "臂不落到一个汇合块");
            }
        }

        var extras = new List<SlotWrite>();
        var temporaryWrites = new List<SemanticStatement.Assign>();
        var argumentCopies = new List<SemanticExpression>();
        var argumentStores = new List<SemanticStatement>();
        SemanticExpression? resizedArgument = null;
        foreach (var part in chain)
        {
            if (!ScanCapacityBlock(
                    method,
                    part,
                    receiver,
                    listType,
                    lists,
                    definitions,
                    lookup,
                    layout,
                    ref item,
                    removed,
                    ref resize,
                    extras,
                    temporaryWrites,
                    argumentCopies,
                    argumentStores,
                    ref resizedArgument,
                    ref preResizeVersionBumps,
                    postResizeVersionWrites))
            {
                return false;
            }
        }

        var copiedItem = item;
        if (argumentCopies.Count > 0
            && (!resize
                || copiedItem is null
                || argumentCopies.Any(source => !SameAddItem(source, copiedItem, definitions))))
        {
            return ArmRejected(method, block, receiver, "帧上的写抄的不是这一臂的 item");
        }

        if (item is null)
        {
            if (resize || temporaryWrites.Count > 0 || extras.Count == 0)
            {
                return ArmRejected(method, block, receiver, $"没有 item（{extras.Count} 处元素写）");
            }

            // 每一段都是同一颗值 R 的字段（填充上的 0 不算）：这是整颗抄 R（`items[n] = caster` 摊开成几段）。
            if (PiecewiseSource(extras, listType, receiver, lookup, definitions) is { } source)
            {
                item = source;
                return true;
            }

            // 元素是逐字段写的（中间可夹着按位移的裸写）：按这些写拼回 item。
            return TryReconstructAddedItem(method, chain[0], listType, receiver, extras, lookup, definitions, out item, out inits)
                || ArmRejected(method, block, receiver, $"没有 item，{extras.Count} 处元素写拼不齐");
        }

        // 臂里给临时量的逐字段赋值只能是在拼这一臂的 item（`t.f = v; …; AddWithResize(t)` / `items[n] = t`）。
        // 临时量先抄了一份别的值再改（`t = a.bound; t.m_Extents.y = y; AddWithResize(t)`）时，实参是 t 本身，
        // 不是剥掉拷贝之后的 `a.bound`（那样会丢掉这几次改写）；t 的那句拷贝由 ArmCopiesOf 提到这几句前面。
        if (temporaryWrites.Count > 0)
        {
            var temporary = (resizedArgument is not null ? PeelConversions(resizedArgument) : null) as SemanticExpression.Local
                ?? PeelConversions(item) as SemanticExpression.Local;
            if (temporary is null
                || temporaryWrites.Any(write => RootOf(write.Target) is not SemanticExpression.Local { Id: var root } || root != temporary.Id))
            {
                return ArmRejected(method, block, receiver, $"临时量的字段写不是在拼 item {SemanticDump.Expression(item)}");
            }

            item = temporary;
        }

        // 元素按分量写的（`items[n].x = a; .y = b; .z = c`）要拼回整颗：Add 的实参是拼好的那个 item 局部，
        // 不是首个分量（TrackTerrainLine.BuildWallQuad 里收成过 `_vertices.Add(s2.point.x)`）。
        if (!TryFinishAddedItem(
                method,
                chain[0],
                listType,
                receiver,
                item,
                extras,
                lookup,
                definitions,
                out var finished,
                out inits))
        {
            return ArmRejected(method, block, receiver, $"item {SemanticDump.Expression(item)} 拼不齐（{extras.Count} 处元素写）");
        }

        item = finished;
        if (temporaryWrites.Count > 0)
        {
            inits = [.. temporaryWrites, .. inits];
        }

        // 实参就是抄进去的那段帧（`copy = item; AddWithResize(&copy)`）时，Add 读的还是它：这几句要跟到 Add 前面，不然读的是别的值留下的字节。
        if (argumentStores.Count > 0 && IsFrameAddress(item, definitions))
        {
            inits = [.. argumentStores, .. inits];
        }

        return true;
    }

    /// <summary>
    /// 元素的每一段写都读同一颗值类型的值 R 的字段（局部 / 形参，类型就是元素类型）时返回 R。落在哪个字段都对不上的 0
    /// 是结构体填充（clang 整块搬运时连填充一起写），不算。有一段不是 R 的字段就不是整颗抄。
    /// </summary>
    private static SemanticExpression? PiecewiseSource(
        List<SlotWrite> extras,
        TypeKey listType,
        SemanticExpression receiver,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (lookup is null || AddedElementType(listType, receiver, lookup) is not { } element)
        {
            return null;
        }

        SemanticExpression? source = null;
        foreach (var write in extras)
        {
            if (write.Field is null
                && TryConstant(write.Value, out var bits)
                && bits == 0
                && write.Leftover is null
                && lookup.FindInstanceField(element, write.Offset, element) is null)
            {
                continue;
            }

            foreach (var piece in write.Leftover is { } leftover ? new[] { write.Value, leftover } : [write.Value])
            {
                var read = PeelConversions(SemanticDefinitions.Deref(piece, definitions));
                if (read is not SemanticExpression.Field
                    || RootOf(read) is not ({ Type: TypeConstraint.ManagedValue { Type: { } rootType } } root
                        and (SemanticExpression.Local or SemanticExpression.Parameter))
                    || !TypeKey.SameDefinition(rootType, element)
                    || source is not null && !FloatToIntSentinel.SameValue(source, root))
                {
                    return null;
                }

                source ??= root;
            }
        }

        return source;
    }

    /// <summary>
    /// 帧上的地址：顺着单次赋值的局部和「加减常数」一路走到帧指针局部（降层命名 <c>sp</c> / <c>x29</c>）。
    /// 帧指针局部自己的定义（入口 sp 减帧大小）不再往下看。
    /// </summary>
    private static bool IsFrameAddress(SemanticExpression address, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(address);
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local { PreferredName: "sp" or "x29" }:
                    return true;
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                    current = PeelConversions(defined);
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                    when TryConstant(binary.Right, out _) || TryConstant(binary.Left, out _):
                    current = PeelConversions(TryConstant(binary.Right, out _) ? binary.Left : binary.Right);
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>写进去的一路（或两路）都是同一颗值类型局部 / 形参的字段时返回那颗值。</summary>
    private static SemanticExpression? CopiedValueRoot(
        SemanticExpression value,
        SemanticExpression? leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? root = null;
        foreach (var piece in leftover is null ? new[] { value } : [value, leftover])
        {
            if (PeelConversions(SemanticDefinitions.Deref(piece, definitions)) is not SemanticExpression.Field read
                || RootOf(read) is not ({ Type: TypeConstraint.ManagedValue } candidate and (SemanticExpression.Local or SemanticExpression.Parameter))
                || root is not null && !FloatToIntSentinel.SameValue(root, candidate))
            {
                return null;
            }

            root = candidate;
        }

        return root;
    }

    /// <summary>
    /// 两臂的出口一样：都跳到同一个汇合块（跳板也算），或都以同一句结束——同一个条件跳同样两处（或条件取反、两处对调：
    /// 快路径 `if (n == 0) goto A else B`、慢路径 `if (n != 0) goto B else A`），或返回同一个值。
    /// </summary>
    private static bool SameArmExit(
        SemanticStatement? left,
        int leftJoin,
        SemanticStatement? right,
        int rightJoin,
        IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        (left ?? ReturnOnlyJoin(leftJoin, right, blocks), right ?? ReturnOnlyJoin(rightJoin, left, blocks)) switch
        {
            (null, null) => StraightJoin(blocks, leftJoin) == StraightJoin(blocks, rightJoin),
            (SemanticStatement.Return { Value: null }, SemanticStatement.Return { Value: null }) => true,
            (SemanticStatement.Return { Value: { } first }, SemanticStatement.Return { Value: { } second }) =>
                SemanticDefinitions.StructurallyEqual(first, second),
            (SemanticStatement.ConditionalBranch first, SemanticStatement.ConditionalBranch second) =>
                SemanticDefinitions.StructurallyEqual(first.Condition, second.Condition)
                    && first.TrueBlock == second.TrueBlock
                    && first.FalseBlock == second.FalseBlock
                || SemanticDefinitions.StructurallyEqual(Structuring.StructuredStatementFactory.Negate(first.Condition), second.Condition)
                    && first.TrueBlock == second.FalseBlock
                    && first.FalseBlock == second.TrueBlock,
            _ => false
        };

    /// <summary>慢路径那一臂里 AddWithResize 调用自己的接收者（按块链往下找）。</summary>
    private static SemanticExpression? ResizeReceiver(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int arm,
        int join,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = arm;
        for (var step = 0; step < 8 && current != join && blocks.TryGetValue(current, out var block); step++)
        {
            foreach (var statement in block.Statements)
            {
                if (IsResize(statement, receiver, out _, definitions)
                    && statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Receiver: { } called } })
                {
                    return called;
                }
            }

            if (TerminatorTarget(block) is not { } next)
            {
                break;
            }

            current = next;
        }

        return null;
    }

    /// <summary>另一臂以 return 结束、这一臂跳到的汇合块（跳板也算）只有一句 return 时，这一臂的出口就是那句 return。</summary>
    private static SemanticStatement? ReturnOnlyJoin(int join, SemanticStatement? other, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        other is SemanticStatement.Return
        && join >= 0
        && blocks.TryGetValue(StraightJoin(blocks, join), out var target)
        && target.Statements is [SemanticStatement.Return only]
            ? only
            : null;

    /// <summary>出口读到臂里赋过值的局部：搬到 Add 之后就读不到那个值了。</summary>
    private static bool ReadsArmLocal(SemanticStatement exit, IReadOnlyList<SemanticBlock> chain)
    {
        var assigned = chain
            .SelectMany(part => part.Statements)
            .Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } ? local.Id : (int?)null)
            .OfType<int>()
            .ToHashSet();
        return SemanticExpressionWalk.Roots(exit)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(item => item is SemanticExpression.Local { Id: var id } && assigned.Contains(id));
    }

    /// <summary>字段链最里面的接收者（<c>t.Velocity.x</c> → <c>t</c>）。</summary>
    /// <summary>这句往局部 <paramref name="localId"/> 里写：整值赋值、写它的字段（可多层）、按位移写进它这块存储（store 内建的目的）。</summary>
    private static bool WritesInto(SemanticStatement statement, int localId) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } => id == localId,
            SemanticStatement.Assign { Target: SemanticExpression.Field field } => RootOf(field) is SemanticExpression.Local { Id: var id } && id == localId,
            SemanticStatement.StoreIntrinsic { Arguments: { Length: >= 2 } arguments } =>
                (arguments.Length >= 3 ? arguments[^2] : arguments[^1]) is var destination
                && (destination is SemanticExpression.Field stored ? RootOf(stored) : destination) is SemanticExpression.Local { Id: var id }
                && id == localId,
            _ => false
        };

    private static SemanticExpression? RootOf(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Field ? null : current;
    }

    /// <summary>
    /// <c>items[i].f</c>（可再往下几层字段）里的 <c>items</c>：要是接收者自己的 <c>_items</c>（直接读字段，或单次赋值成它的局部）。
    /// </summary>
    private static SemanticExpression? ItemsElementArray(
        SemanticExpression.Field field,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (RootOf(field) is not SemanticExpression.ArrayElement element)
        {
            return null;
        }

        return PeelConversions(SemanticDefinitions.Deref(element.Array, definitions)) is SemanticExpression.Field
            {
                Key.Name: "_items",
                Receiver: { } owner
            }
            && SameListReceiver(owner, receiver, definitions)
                ? element.Array
                : null;
    }

    /// <summary>
    /// 穿过「只给局部赋值再跳转」的块。异常边不算分叉：try 里的 Add 两臂
    /// 常常各挂一条落地点，语句上仍然汇合。
    /// </summary>
    private static int StraightJoin(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry)
    {
        var current = entry;
        var seen = new HashSet<int>();
        while (seen.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.Statements.LastOrDefault() is SemanticStatement.Branch jump
            && block.Statements[..^1].All(IsRelayLocalCopy))
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    /// <summary>
    /// <c>tmp = other</c> 是调用破坏的寄存器。 <c>i = i + 1</c> 读了自己，是循环步进，不能跳过。
    /// </summary>
    private static bool IsRelayLocalCopy(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: var value
            })
        {
            return false;
        }

        return !SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>()
            .Any(local => local.Id == target.Id);
    }

    private static bool IsPrivateContinuation(
        int from,
        int to,
        IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        IncomingEdges(blocks).GetValueOrDefault(to) == 1 && from != to;

    private sealed class IncomingCache
    {
        public readonly Lock Gate = new();
        public int Count;
        public Dictionary<int, int>? Incoming;
    }

    private sealed class MethodCache
    {
        public readonly Lock Gate = new();
        public int BlocksCount = -1;
        public Dictionary<int, SemanticBlock>? Blocks;
        public SemanticExpression.Parameter[]? Parameters;
        public (SemanticExpression.Field Field, TypeKey Type)[]? ListFields;
        public int NextLocal = -1;
        public int ListsCount = -1;
        public Dictionary<int, TypeKey>? Lists;
    }

    /// <summary>每块的入边数（同一块两条边都到也算两条）。按块表弱引用缓存，避免线程静态字段攥住 IR 内存。</summary>
    private static readonly ConditionalWeakTable<IReadOnlyDictionary<int, SemanticBlock>, IncomingCache> s_incomingCache = new();
    private static readonly ConditionalWeakTable<SemanticMethod, MethodCache> s_methodCache = new();

    private static Dictionary<int, int> IncomingEdges(IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var entry = s_incomingCache.GetOrCreateValue(blocks);
        lock (entry.Gate)
        {
            if (entry.Incoming is null || entry.Count != blocks.Count)
            {
                var incoming = new Dictionary<int, int>();
                foreach (var block in blocks.Values)
                {
                    foreach (var next in Successors(block))
                    {
                        incoming[next] = incoming.GetValueOrDefault(next) + 1;
                    }
                }

                entry.Incoming = incoming;
                entry.Count = blocks.Count;
            }

            return entry.Incoming;
        }
    }

    private static bool ScanCapacityBlock(
        SemanticMethod method,
        SemanticBlock block,
        SemanticExpression receiver,
        TypeKey listType,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        ListLayout layout,
        ref SemanticExpression? item,
        HashSet<(int Block, int Index)> removed,
        ref bool resize,
        List<SlotWrite> extras,
        List<SemanticStatement.Assign> temporaryWrites,
        List<SemanticExpression> argumentCopies,
        List<SemanticStatement> argumentStores,
        ref SemanticExpression? resizedArgument,
        ref int preResizeVersionBumps,
        List<SemanticStatement> postResizeVersionWrites)
    {
        SemanticExpression? arrayDestination = null;
        var seen = new Dictionary<int, SemanticExpression>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } copy)
            {
                seen[local.Id] = copy.Value;
            }

            var defs = OverlayDefinitions(definitions, seen);
            if (IsResize(statement, receiver, out var resized, defs))
            {
                if (item is not null && !SameAddItem(item, resized, defs))
                {
                    return Reject(method, block, index, receiver, "1");
                }

                item = PeelArmCopies(resized, seen);
                resizedArgument = resized;
                resize = true;
                removed.Add((block.Id, index));
                continue;
            }

            if (statement is SemanticStatement.StoreIntrinsic store
                && TryParseStore(store, defs, out var value, out var leftover, out var destination, out var offset, layout))
            {
                if (SameListReceiver(destination, receiver, defs) && offset == layout.Size && IsSizeUpdate(value, defs))
                {
                    removed.Add((block.Id, index));
                    continue;
                }

                if (SameListReceiver(destination, receiver, defs) && leftover is null && offset == layout.Version && IsIncrement(value, defs))
                {
                    if (resize)
                    {
                        postResizeVersionWrites.Add(statement);
                    }
                    else
                    {
                        preResizeVersionBumps++;
                    }

                    removed.Add((block.Id, index));
                    continue;
                }

                if (IsArrayDataStore(offset, destination, lists, defs, layout)
                    && (!IsIncrement(value, defs) || !SameListReceiver(destination, receiver, defs))
                    && TryItemValue(value, leftover, defs, out var reconstructed))
                {
                    if (item is not null && !SameAddItem(item, reconstructed, defs))
                    {
                        return Reject(method, block, index, receiver, "2");
                    }

                    item = PeelArmCopies(reconstructed, seen);
                    arrayDestination = destination;
                    extras.Add(new SlotWrite(ElementRelativeOffset(offset, destination, lists, defs, layout), value, leftover, LaneWidth: PairLaneWidth(store, leftover)));
                    removed.Add((block.Id, index));
                    continue;
                }

                // 元素是逐段抄进来的（结构体拷贝的 memcpy 摊开：`stp x9, x10, [e, #32]` 写前两个字段，后面再写几段），
                // 首段两路不是同一颗值：先记成元素写，item 之后按这些段认（TryCapacityArm）。
                if (item is null
                    && arrayDestination is null
                    && leftover is not null
                    && IsArrayDataStore(offset, destination, lists, defs, layout)
                    && !IsIncrement(value, defs))
                {
                    arrayDestination = destination;
                    extras.Add(new SlotWrite(ElementRelativeOffset(offset, destination, lists, defs, layout), value, leftover, LaneWidth: PairLaneWidth(store, leftover)));
                    removed.Add((block.Id, index));
                    continue;
                }

                // 值类型大于 8/16 字节时，codegen 按元素宽 memcpy：同一次写槽还会
                // stp 到 _items[i]+8、+16。那些不是另一次 Add。
                // dest 常常是先算好的 `items + (count<<k)` 局部，字段 imm 仍 < sizeof(T)。
                // 元素逐字段写时（item 还没有）也一样：字段写已经认出了元素，夹在中间的裸写（填充上的 0）是同一个元素。
                if ((item is not null || arrayDestination is not null)
                    && IsExtraElementStore(offset, destination, arrayDestination, lists, defs, layout))
                {
                    extras.Add(new SlotWrite(ElementRelativeOffset(offset, destination, lists, defs, layout), value, leftover, LaneWidth: PairLaneWidth(store, leftover)));
                    removed.Add((block.Id, index));
                    continue;
                }

                // 往帧上写某颗值类型值的字段：慢路径把 item 抄进按引用传的实参槽（40 字节的结构体 `AddWithResize(&copy)`），
                // 其余几段已经被前递掉了，剩下这一段。只在它抄的正是这一臂的 item 时收（TryCapacityArm），收成 Add(item) 后就是死写。
                if (IsFrameAddress(destination, defs)
                    && CopiedValueRoot(value, leftover, defs) is { } copiedRoot)
                {
                    argumentCopies.Add(copiedRoot);
                    argumentStores.Add(statement);
                    removed.Add((block.Id, index));
                    continue;
                }

                return Reject(method, block, index, receiver, "3");
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.ArrayElement element,
                    Value: var written
                }
                && TryItemValue(written, null, defs, out var indexed))
            {
                if (item is not null && !SameAddItem(item, indexed, defs))
                {
                    return Reject(method, block, index, receiver, "4");
                }

                item = PeelArmCopies(indexed, seen);
                arrayDestination ??= element.Array;
                extras.Add(new SlotWrite(0, indexed, null));
                removed.Add((block.Id, index));
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field field,
                    Value: var fieldValue
                } fieldWrite)
            {
                // 元素逐字段写、前面没有整颗写（`items[n].Collider = col; items[n].Point = point; …`）：
                // 元素是接收者自己的 `_items[…]` 就认，item 之后按这些字段拼回。
                if (item is null && arrayDestination is null && ItemsElementArray(field, receiver, defs) is { } elementArray)
                {
                    arrayDestination = elementArray;
                }

                if (IsElementFieldWrite(field, arrayDestination, lists, defs))
                {
                    extras.Add(new SlotWrite(0, fieldValue, null, field));
                    removed.Add((block.Id, index));
                    continue;
                }

                // 给值类型临时量按字段赋值：整条字段接收者链必须全部在帧上值类型内（不可跨过引用字段如 structHolder.listField._size）。
                static bool IsPureFrameValueChain(SemanticExpression.Field targetField)
                {
                    SemanticExpression? cur = targetField.Receiver;
                    while (cur is SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue, Receiver: var inner })
                    {
                        cur = inner;
                    }

                    return cur is SemanticExpression.Local { Type: TypeConstraint.ManagedValue };
                }

                if (IsPureFrameValueChain(field))
                {
                    temporaryWrites.Add(fieldWrite);
                    removed.Add((block.Id, index));
                    continue;
                }
            }

            if (TryFoldedListMutation(
                    statement,
                    receiver,
                    defs,
                    out var foldedValue,
                    out var foldedOffset,
                    out var foldedDestination,
                    layout))
            {
                if (foldedOffset == layout.Size && IsSizeUpdate(foldedValue, defs))
                {
                    removed.Add((block.Id, index));
                    continue;
                }

                if (foldedOffset == layout.Version && IsIncrement(foldedValue, defs))
                {
                    if (resize)
                    {
                        postResizeVersionWrites.Add(statement);
                    }
                    else
                    {
                        preResizeVersionBumps++;
                    }

                    removed.Add((block.Id, index));
                    continue;
                }

                if (foldedOffset == layout.ArrayData
                    && TryItemValue(foldedValue, null, defs, out var foldedItem))
                {
                    if (item is not null && !SameAddItem(item, foldedItem, defs))
                    {
                        return Reject(method, block, index, receiver, "5");
                    }

                    item = PeelArmCopies(foldedItem, seen);
                    arrayDestination = foldedDestination;
                    extras.Add(new SlotWrite(0, foldedItem, null));
                    removed.Add((block.Id, index));
                    continue;
                }

                return Reject(method, block, index, receiver, "6");
            }

            if (TryValueTypeSlotCopy(statement, receiver, lists, defs, out var copied, layout))
            {
                if (item is not null && !SameAddItem(item, copied, defs))
                {
                    return Reject(method, block, index, receiver, "7");
                }

                item = PeelArmCopies(copied, seen);
                removed.Add((block.Id, index));
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local })
            {
                continue;
            }

            if (IsLikelyWriteBarrier(statement))
            {
                continue;
            }

            if (statement is SemanticStatement.Branch
                || index == block.Statements.Length - 1 && statement is SemanticStatement.ConditionalBranch or SemanticStatement.Return)
            {
                continue;
            }

            if (TraceFold)
            {
                Console.Error.WriteLine($"[addfold] {method.Method} B{block.Id}#{index} {SemanticDump.Expression(receiver)} 认不出：{SemanticDump.Statement(statement)}");
            }

            return Reject(method, block, index, receiver, "8");
        }

        return true;
    }

    /// <summary>
    /// 这一臂里刚抄出来的局部。全局定义表只留写一次的值，栈槽被复用后
    /// <c>copy = item</c> 不在表里，两臂就对不上同一次 Add。
    /// </summary>
    private static bool ArmRejected(SemanticMethod method, SemanticBlock block, SemanticExpression receiver, string why)
    {
        if (TraceFold)
        {
            Console.Error.WriteLine($"[addfold] {method.Method} B{block.Id} {SemanticDump.Expression(receiver)}：{why}");
        }

        return false;
    }

    private static bool Reject(SemanticMethod method, SemanticBlock block, int index, SemanticExpression receiver, string where)
    {
        if (TraceFold)
        {
            Console.Error.WriteLine(
                $"[addfold] {method.Method} B{block.Id}#{index} {SemanticDump.Expression(receiver)} 第 {where} 处不收：{(index < block.Statements.Length ? SemanticDump.Statement(block.Statements[index]) : "-")}");
        }

        return false;
    }

    private static SemanticExpression PeelArmCopies(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> seen)
    {
        var visited = new HashSet<int>();
        while (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && seen.TryGetValue(local.Id, out var definition))
        {
            expression = definition;
        }

        return expression;
    }

    private static bool TryFindAddParts(
        SemanticMethod method,
        int start,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, TypeKey> lists,
        out SemanticExpression added,
        out int join,
        out HashSet<(int Block, int Index)> removed,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout layout)
    {
        added = null!;
        join = -1;
        removed = [];
        var blocks = BlocksOf(method);
        var seen = new HashSet<int>();
        var queue = new Queue<int>();
        queue.Enqueue(start);
        SemanticExpression? item = null;
        var joins = new HashSet<int>();
        while (queue.Count > 0 && seen.Count < 24)
        {
            var id = queue.Dequeue();
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            SemanticExpression? arrayDestination = null;
            var others = new List<(long Offset, SemanticExpression Destination, SlotWrite Write)>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic store
                    || !TryParseStore(store, definitions, out var value, out var leftover, out var destination, out var offset, layout))
                {
                    continue;
                }

                if (SameListReceiver(destination, receiver, definitions) && offset == layout.Size && IsIncrement(value, definitions))
                {
                    removed.Add((id, index));
                    if (TerminatorTarget(block) is { } target)
                    {
                        joins.Add(target);
                    }

                    continue;
                }

                if (IsArrayDataStore(offset, destination, lists, definitions, layout)
                    && !IsIncrement(value, definitions)
                    && TryItemValue(value, leftover, definitions, out var reconstructed))
                {
                    if (item is not null && !FloatToIntSentinel.SameValue(item, reconstructed))
                    {
                        return false;
                    }

                    item = reconstructed;
                    arrayDestination = destination;
                    removed.Add((id, index));
                    if (TerminatorTarget(block) is { } storedAt)
                    {
                        joins.Add(storedAt);
                    }

                    continue;
                }

                others.Add((offset, destination, new SlotWrite(offset, value, leftover)));
            }

            // 同一颗元素上还有别的写（`items[n].y = y; .z = z`）：只有它们都是 item 自己的尾巴时 item 才是整颗。
            // 三路各来自不同的值时，首个分量不是 Add 的实参；留给容量那一趟按分量拼回。
            if (item is not null
                && others.Any(other =>
                    IsExtraElementStore(other.Offset, other.Destination, arrayDestination, lists, definitions, layout)
                    && !IsTailOfItem(other.Write, item, definitions)))
            {
                return false;
            }

            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!IsResize(block.Statements[index], receiver, out var resized, definitions))
                {
                    continue;
                }

                if (item is not null && !FloatToIntSentinel.SameValue(item, resized))
                {
                    return false;
                }

                item = resized;
                removed.Add((id, index));
            }

            // 同一次 Add 的汇合块后面常常紧接着下一次 Add。
            // 再往下走会看见另一个元素，被误判成「一次 Add 写了两个值」。
            foreach (var next in Successors(block))
            {
            if (item is not null
                && joins.Count == 1
                && next == joins.First())
            {
                continue;
            }

            queue.Enqueue(next);
        }

        if (item is not null && joins.Count == 1 && removed.Count >= 2)
        {
            break;
        }
    }

        if (item is null || joins.Count != 1 || removed.Count < 2)
        {
            return false;
        }

        added = item;
        join = joins.First();
        return true;
    }

    private static IEnumerable<int> Successors(SemanticBlock block)
    {
        if (block.Statements.IsDefaultOrEmpty)
        {
            yield break;
        }

        switch (block.Statements[^1])
        {
            case SemanticStatement.Branch branch:
                yield return branch.TargetBlock;
                break;
            case SemanticStatement.ConditionalBranch branch:
                yield return branch.TrueBlock;
                yield return branch.FalseBlock;
                break;
        }
    }

    private static int? TerminatorTarget(SemanticBlock block) =>
        block.Statements.IsDefaultOrEmpty
            ? null
            : block.Statements[^1] switch
            {
                SemanticStatement.Branch branch => branch.TargetBlock,
                _ => null
            };

    internal static SemanticExpression AddCall(
        TypeKey listType,
        SemanticExpression receiver,
        SemanticExpression item,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null,
        string coreLib = "mscorlib.dll")
    {
        var added = TypedItem(listType, item, lookup);
        // Add(T item) 按值收：元素类型不知道（共享泛型的 List`1）时也按实参自己的类型写明，否则签名不明的实参会被
        // 定义-使用核对当成可能的 out 写入，看不出实参的定义被折叠弄丢了。
        var parameters = listType.Arguments.Length == 1
            ? ImmutableArray.Create(BindElement(listType.Arguments[0], added.Type, evidence, lookup))
            : ImmutableArray.Create(added.Type);
        return new SemanticExpression.Call(
            new MethodKey(listType, "Add"),
            "Add",
            receiver,
            [added],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(
                new TypeKey(coreLib, "System", "Void"),
                evidence),
            evidence,
            parameters);
    }

    /// <summary>
    /// il2cpp 把容量不够那一臂收成 <c>AddWithResize</c>。这是 List 内部方法，源码
    /// 写的是 <c>Add</c>。
    /// </summary>
    private static bool IsResize(
        SemanticStatement statement,
        SemanticExpression receiver,
        out SemanticExpression item,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        item = null!;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    DisplayName: "AddWithResize",
                    Receiver: { } callReceiver,
                    Arguments: [var argument]
                }
            }
            || !SameListReceiver(callReceiver, receiver, definitions))
        {
            return false;
        }

        item = argument;
        return true;
    }

    /// <summary>
    /// <c>List&lt;T&gt;.Add</c> 的元素类型就是 T。栈上 <c>ValueTuple`2</c> 的构造常常
    /// 收不齐泛型实参（枚举落成整数），用接收者已经实例化好的 T 补上。
    /// </summary>
    private static SemanticExpression TypedItem(TypeKey listType, SemanticExpression item, IInstanceFieldLookup? lookup)
    {
        if (listType.Arguments.Length != 1 || KeepsScalarType(item, listType.Arguments[0], lookup))
        {
            return item;
        }

        return RetypeTo(item, listType.Arguments[0], lookup);
    }

    /// <summary>
    /// 寄存器上的整数局部加进枚举元素的 List：按它自己的运算定型，T 只落在 Add 的形参上、实参位上转换——
    /// <c>for (int i = 0; i &lt; n; i++) list.Add((BombType)i)</c> 的 i 不改成元素类型（UpgradesManager.GetRandomDesignType）。
    /// 改了也只改得到定义、实参这几处出现，运算、比较里的读还是整数，同一个局部类型不一，汇合时枚举盖过整数，
    /// 就成了 <c>for (BombType i = 0; (int)i &lt; n; i += 1L)</c>。枚举按 metadata 认：枚举类型都有实例字段 <c>value__</c>。
    /// 别的元素照旧取 T：结构体（寄存器里是那个值的地址：<c>_vertices.Add(s2.point)</c>）、基元（<c>val Int32</c> 与 i32 写出来都是 int，
    /// 改成元素类型后 RFFace 的 <c>tris.Add(…)</c> 实参才代得进去、外层 foreach 才收得回）。
    /// </summary>
    private static bool KeepsScalarType(SemanticExpression item, TypeKey element, IInstanceFieldLookup? lookup) =>
        (item is SemanticExpression.Local { Type: TypeConstraint.Integer }
            && lookup?.FindInstanceFieldByName(element, "value__") is not null)
        || (item is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: <= 32 } }
            && lookup?.IsValueType(element) == true
            && lookup.UnboxedInstanceSize(element) is > 4)
        || (item is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } }
            && !TypeKey.SameDefinition(held, element));

    private static SemanticExpression RetypeTo(SemanticExpression item, TypeKey element, IInstanceFieldLookup? lookup)
    {
        var type = BindElement(element, item.Type, item.Evidence, lookup);
        return item switch
        {
            SemanticExpression.NewObject created
                when TypeKey.SameDefinition(created.ObjectType, element) =>
                created with { ObjectType = element, Type = type },
            SemanticExpression.Local local => local with { Type = type },
            _ => item
        };
    }

    /// <summary>
    /// 实参还没类型（寄存器上读出来的 <c>x23</c>）时，T 是类就得是引用：落成 <c>val RFShard</c>，
    /// 之后 <c>x23 + 128</c> 会按无对象头的值布局解成偏 16 字节的字段（<c>tm</c> 成了 <c>nSt</c>）。
    /// metadata 说不清时照旧看实参自己。
    /// </summary>
    private static TypeConstraint BindElement(
        TypeKey element,
        TypeConstraint current,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup) =>
        current is TypeConstraint.ManagedReference || IsReferenceType(element, lookup)
            ? new TypeConstraint.ManagedReference(element, evidence)
            : new TypeConstraint.ManagedValue(element, evidence);

    /// <summary>
    /// Add 实参若是局部，它的 <c>new T</c> 定义点也要带上 List&lt;T&gt; 的 T，
    /// 否则声明仍是 <c>ValueTuple&lt;object, object&gt;</c>。
    /// </summary>
    private static SemanticMethod RefineAddedItems(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var lists = ListLocals(method, lookup);
        var elements = new Dictionary<int, TypeKey>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Call
                {
                    DisplayName: "Add",
                    Receiver: SemanticExpression.Local receiver,
                    Arguments: [SemanticExpression.Local item]
                }
                && lists.TryGetValue(receiver.Id, out var listType)
                && listType.Arguments.Length == 1
                && !KeepsScalarType(item, listType.Arguments[0], lookup))
            {
                elements[item.Id] = listType.Arguments[0];
            }
        }

        if (elements.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = RefineStatement(statement, elements, lookup);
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
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 同一个局部不会是同一个泛型定义的两个实例。定义、Add 的实参换成 <c>List&lt;T&gt;</c> 的 T 之后，别处的出现（分支条件、运算、访存里的读）
    /// 还停在共享形上的一起换。只换那几处的话，类型统一见到两种硬类型就不动，按调用返回重定型又见定义已经是实例、不再管它，
    /// 读那一处一直按共享形解成员（LanguageList.Refresh：<c>curLanguage != supportLanguage.Key</c> 的 Key 成了 <c>Int32Enum</c>，两边各转一次 int）。
    /// </summary>
    private static SemanticStatement CloseSharedOccurrences(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> elements,
        IInstanceFieldLookup? lookup)
    {
        bool Stale(SemanticExpression expression) =>
            expression is SemanticExpression.Local local
            && elements.TryGetValue(local.Id, out var element)
            && TypeKeyOf(local.Type) is { } current
            && TypeKey.SameDefinition(current, element)
            && !AccessPathFacts.SameType(current, element);

        return SemanticExpressionWalk.All(statement).Any(Stale)
            ? SemanticExpressionMap.Map(statement, expression =>
                Stale(expression) ? RetypeTo(expression, elements[((SemanticExpression.Local)expression).Id], lookup) : expression)
            : statement;
    }

    private static SemanticStatement RefineStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> elements,
        IInstanceFieldLookup? lookup)
    {
        statement = CloseSharedOccurrences(statement, elements, lookup);
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var target = RefineExpression(assign.Target, elements, lookup);
                var value = RefineExpression(assign.Value, elements, lookup);
                if (target is SemanticExpression.Local local
                    && elements.TryGetValue(local.Id, out var element)
                    && value is SemanticExpression.NewObject)
                {
                    value = RetypeTo(value, element, lookup);
                }

                return assign with { Target = target, Value = value };
            case SemanticStatement.Expression expression:
                return expression with { Value = RefineExpression(expression.Value, elements, lookup) };
            case SemanticStatement.Return { Value: { } returned } ret:
                return ret with { Value = RefineExpression(returned, elements, lookup) };
            default:
                return statement;
        }
    }

    private static SemanticExpression RefineExpression(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> elements,
        IInstanceFieldLookup? lookup)
    {
        if (expression is SemanticExpression.Local local
            && elements.TryGetValue(local.Id, out var localElement))
        {
            return RetypeTo(local, localElement, lookup);
        }

        var next = expression switch
        {
            SemanticExpression.NewObject createdObject => createdObject with
            {
                Arguments = RefineAll(createdObject.Arguments, elements, lookup)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RefineExpression(receiver, elements, lookup)
                    : null,
                Arguments = RefineAll(call.Arguments, elements, lookup)
            },
            SemanticExpression.Field field => field.Receiver is { } receiver
                ? field with { Receiver = RefineExpression(receiver, elements, lookup) }
                : field,
            _ => expression
        };

        if (next is SemanticExpression.NewObject constructed
            && TypeKeyOf(constructed.Type) is { } current
            && HasErasedGenericArgument(current))
        {
            TypeKey? uniqueMatch = null;
            var ambiguous = false;
            foreach (var candidate in elements.Values)
            {
                if (!TypeKey.SameDefinition(current, candidate) || AccessPathFacts.SameType(current, candidate))
                {
                    continue;
                }

                if (uniqueMatch is { } existing && !AccessPathFacts.SameType(existing, candidate))
                {
                    ambiguous = true;
                    break;
                }

                uniqueMatch = candidate;
            }

            if (!ambiguous && uniqueMatch is { } element)
            {
                return RetypeTo(constructed, element, lookup);
            }
        }

        return next;
    }

    private static bool HasErasedGenericArgument(TypeKey type)
    {
        if (type.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var arg in type.Arguments)
        {
            if (arg.Name is "Object" or "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" or "Int32Enum"
                || FactDbSemanticAdapters.IsBareTypeParameter(arg)
                || HasErasedGenericArgument(arg))
            {
                return true;
            }
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> RefineAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, TypeKey> elements,
        IInstanceFieldLookup? lookup)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RefineExpression(builder[index], elements, lookup);
        }

        return builder.ToImmutable();
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

    private static bool TryParseStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out SemanticExpression? leftover,
        out SemanticExpression destination,
        out long offset,
        ListLayout? layout = null)
    {
        value = null!;
        leftover = null;
        destination = null!;
        offset = 0;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", 3) when TryConstant(store.Arguments[2], out offset):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                break;
            case ("store.unknown", 2):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                break;
            case ("store.compound", 4) when TryConstant(store.Arguments[3], out offset):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                break;
            // str Xt, [Xn, #imm] 常是 3 实参 (value, dest, offset)。
            // stp 两路不带位移才是 (value, leftover, dest)。
            case ("store.compound", 3) when TryConstant(store.Arguments[2], out offset):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                break;
            case ("store.compound", 3):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                break;
            default:
                return false;
        }

        var resolvedLayout = layout ?? ListLayout.Default64;
        if (TryPeelListFieldAddress(
                destination,
                definitions,
                resolvedLayout,
                out var owner,
                out var extra))
        {
            destination = owner;
            offset += extra;
        }
        else if (TryKnownListCollectionField(destination, definitions, resolvedLayout, out var field, out extra)
            && field.Receiver is { } receiver
            && !(field.Key.Name is "_items" or "_array" && offset >= resolvedLayout.ArrayData)
            && (offset + extra == resolvedLayout.Items
                || offset + extra == resolvedLayout.Size
                || offset + extra == resolvedLayout.Version))
        {
            destination = receiver;
            offset += extra;
        }

        return true;
    }

    private static bool ReadsAliasingListMemory(SemanticStatement statement, string fieldNameA, string? fieldNameB = null) =>
        SemanticExpressionWalk.All(statement).Any(expr => expr switch
        {
            SemanticExpression.Field { Key.Name: var name } =>
                string.Equals(name, fieldNameA, StringComparison.Ordinal)
                || (fieldNameB is not null && string.Equals(name, fieldNameB, StringComparison.Ordinal)),
            SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] } => true,
            SemanticExpression.Call => true,
            _ => false
        });

    private static bool ReadsAliasingArrayElement(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(expr => expr switch
        {
            SemanticExpression.ArrayElement => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] } => true,
            SemanticExpression.Call => true,
            _ => false
        });

    private static bool TryKnownListFieldOffset(FieldKey field, ListLayout layout, out long offset)
    {
        if (field.DeclaringType is not { Namespace: "System.Collections.Generic" or "", Name: "List" or "List`1" or "Stack" or "Stack`1" })
        {
            offset = -1;
            return false;
        }

        offset = field.Name switch
        {
            "_items" or "_array" => layout.Items,
            "_size" or "_count" => layout.Size,
            "_version" => layout.Version,
            _ => -1
        };
        return offset >= 0;
    }

    private static bool IsKnownListSlotOffset(long offset, ListLayout layout) =>
        offset == layout.Items || offset == layout.Size || offset == layout.Version;

    private static SemanticExpression PeelListCollectionIncrement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout layout)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return expression;
        }

        SemanticExpression inner;
        if (TryConstant(binary.Left, out var leftConst) && leftConst == 1)
        {
            inner = binary.Right;
        }
        else if (TryConstant(binary.Right, out var rightConst) && rightConst == 1)
        {
            inner = binary.Left;
        }
        else
        {
            return expression;
        }

        inner = SemanticDefinitions.Deref(inner, definitions);
        return inner is SemanticExpression.Field { Receiver: { }, IsStatic: false } field
            && TryKnownListFieldOffset(field.Key, layout, out _)
            ? field
            : expression;
    }

    private static bool TryKnownListCollectionField(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout layout,
        out SemanticExpression.Field field,
        out long offset)
    {
        field = default!;
        offset = 0;
        var bound = PeelListCollectionIncrement(
            SemanticDefinitions.Deref(expression, definitions),
            definitions,
            layout);
        if (bound is SemanticExpression.Field { Receiver: { }, IsStatic: false } candidate
            && TryKnownListFieldOffset(candidate.Key, layout, out offset))
        {
            field = candidate;
            return true;
        }

        return false;
    }

    private static bool TryListCollectionFieldBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout layout,
        out SemanticExpression owner,
        out long offset)
    {
        owner = null!;
        offset = 0;
        if (TryKnownListCollectionField(expression, definitions, layout, out var field, out offset))
        {
            owner = field.Receiver!;
            return true;
        }

        var bound = PeelListCollectionIncrement(
            SemanticDefinitions.Deref(expression, definitions),
            definitions,
            layout);
        if (bound is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments.Length: >= 2
            } add
            && TryConstant(add.Arguments[1], out offset)
            && IsKnownListSlotOffset(offset, layout))
        {
            owner = SemanticDefinitions.Deref(add.Arguments[0], definitions);
            return owner is SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field;
        }

        if (bound is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (TryConstant(binary.Right, out offset) && IsKnownListSlotOffset(offset, layout))
            {
                owner = SemanticDefinitions.Deref(binary.Left, definitions);
                return owner is SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field;
            }

            if (TryConstant(binary.Left, out offset) && IsKnownListSlotOffset(offset, layout))
            {
                owner = SemanticDefinitions.Deref(binary.Right, definitions);
                return owner is SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field;
            }
        }

        return false;
    }

    private static bool TryPeelListFieldAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout layout,
        out SemanticExpression owner,
        out long offset)
    {
        owner = null!;
        offset = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback or "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add
            || !TryConstant(add.Arguments[1], out offset))
        {
            return false;
        }

        if (!TryListCollectionFieldBase(add.Arguments[0], definitions, layout, out owner, out var fieldOffset))
        {
            return false;
        }

        offset += fieldOffset;
        return IsKnownListSlotOffset(offset, layout);
    }

    /// <summary>
    /// 值类型元素的 <c>Add</c> 常是 <c>stp</c> 两个寄存器。两半若来自同一次
    /// <c>load.compound</c> / 元组，整段就是那个元素，不是第一个字段。
    /// </summary>
    private static bool TryItemValue(
        SemanticExpression value,
        SemanticExpression? leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression item)
    {
        if (leftover is null)
        {
            item = value;
            return true;
        }

        if (TryCompoundParent(value, leftover, definitions, out item))
        {
            return true;
        }

        item = null!;
        return false;
    }

    private static bool IsCompoundPartOf(
        SemanticExpression part,
        SemanticExpression whole,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryCompoundPart(part, definitions, out var parent, out _))
        {
            return false;
        }

        var owner = parent is SemanticExpression.Local
            ? parent
            : SemanticDefinitions.Deref(parent, definitions);
        return FloatToIntSentinel.SameValue(
            PeelConversions(SemanticDefinitions.Deref(owner, definitions)),
            PeelConversions(SemanticDefinitions.Deref(whole, definitions)));
    }

    private static SemanticExpression? WholeCompound(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsCompoundPartOf(left, right, definitions))
        {
            return right;
        }

        if (IsCompoundPartOf(right, left, definitions))
        {
            return left;
        }

        return null;
    }

    private static bool TryCompoundParent(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression parent)
    {
        parent = null!;
        if (!TryCompoundPart(left, definitions, out var first, out var firstIndex)
            || !TryCompoundPart(right, definitions, out var second, out var secondIndex)
            || firstIndex == secondIndex
            || !FloatToIntSentinel.SameValue(
                SemanticDefinitions.Deref(first, definitions),
                SemanticDefinitions.Deref(second, definitions)))
        {
            return false;
        }

        parent = first is SemanticExpression.Local ? first : SemanticDefinitions.Deref(first, definitions);
        return true;
    }

    private static bool TryCompoundPart(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression parent,
        out long index)
    {
        parent = null!;
        index = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, var part]
            }
            || !TryConstant(part, out index))
        {
            return false;
        }

        parent = source;
        return true;
    }

    private static bool TryFoldedListMutation(
        SemanticStatement statement,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out long offset,
        out SemanticExpression destination,
        ListLayout? layout = null)
    {
        var resolvedLayout = layout ?? ListLayout.Default64;
        value = null!;
        destination = null!;
        offset = 0;
        if (statement is not SemanticStatement.Assign assign)
        {
            return false;
        }

        switch (assign.Target)
        {
            case SemanticExpression.Field field
                when field.Receiver is { } fieldReceiver
                    && SameListReceiver(fieldReceiver, receiver, definitions)
                    && field.Key.Name is "_size" or "_version" or "Count":
                value = assign.Value;
                destination = receiver;
                offset = field.Key.Name is "_size" or "Count" ? resolvedLayout.Size : resolvedLayout.Version;
                return true;
            case SemanticExpression.ArrayElement element
                when IsItemsArray(element.Array, receiver, definitions):
                value = assign.Value;
                destination = element.Array;
                offset = resolvedLayout.ArrayData;
                return true;
            default:
                return false;
        }
    }

    private static bool IsItemsArray(
        SemanticExpression array,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = array;
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && definitions.TryGetValue(local.Id, out var next))
        {
            current = next;
        }

        return current is SemanticExpression.Field field
            && field.Key.Name == "_items"
            && field.Receiver is { } fieldReceiver
            && SameListReceiver(fieldReceiver, receiver, definitions);
    }

    private static bool IsVersionBump(
        SemanticStatement statement,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null)
    {
        var resolvedLayout = layout ?? ListLayout.Default64;
        if (statement is SemanticStatement.StoreIntrinsic store
            && TryParseStore(store, definitions, out var value, out _, out var destination, out var offset, resolvedLayout)
            && offset == resolvedLayout.Version
            && IsIncrement(value, definitions)
            && SameListReceiver(destination, receiver, definitions))
        {
            return true;
        }

        return TryFoldedListMutation(
                statement,
                receiver,
                definitions,
                out var foldedValue,
                out var foldedOffset,
                out _,
                resolvedLayout)
            && foldedOffset == resolvedLayout.Version
            && IsIncrement(foldedValue, definitions);
    }

    private static bool IsArrayDataStore(
        long offset,
        SemanticExpression destination,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        ListLayout? layout = null)
    {
        var resolvedLayout = layout ?? ListLayout.Default64;
        return offset == resolvedLayout.ArrayData
            || offset == 0
                && (destination is SemanticExpression.Binary { Operator: "+" or "add" } binary
                    && (IsArrayBase(binary.Left, lists, resolvedLayout) || IsArrayBase(binary.Right, lists, resolvedLayout))
                    || definitions is not null
                        && TryArrayElementPointer(destination, lists, definitions, resolvedLayout));
    }

    /// <summary>
    /// 已经指向第 i 个元素的指针上，再按字段 imm 写。dest 可能是局部，
    /// 定义是 <c>ptr.add(items, count&lt;&lt;k)</c>。
    /// </summary>
    private static bool IsExtraElementStore(
        long offset,
        SemanticExpression destination,
        SemanticExpression? arrayDestination,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null) =>
        arrayDestination is not null
        && offset < MaxValueTypeAddSpan
        && (SameArraySlot(destination, arrayDestination)
            || SameElementRoot(destination, arrayDestination, lists, definitions, layout));

    private static bool SameElementRoot(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null) =>
        TryArrayRoot(left, lists, definitions, out var leftRoot, layout)
        && TryArrayRoot(right, lists, definitions, out var rightRoot, layout)
        && SameArraySlot(leftRoot, rightRoot);

    /// <summary>
    /// 大于寄存器的 <c>List&lt;T&gt;.Add</c> 把元素 <c>memmove</c> 进
    /// <c>_items + i * sizeof(T) + kIl2CppSizeOfArray</c>。体积和寻址里的步长
    /// 必须一致，才是整颗 T，不是元素里的一块。2020–6000 都走这个 helper。
    /// </summary>
    private static bool TryValueTypeSlotCopy(
        SemanticStatement statement,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression item,
        ListLayout? layout = null)
    {
        item = null!;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.memcpy" or "memcpy" or "call.memmove" or "memmove",
                    Arguments: { Length: >= 3 } arguments
                }
            }
            || !TryConstant(SemanticDefinitions.Deref(arguments[2], definitions), out var size)
            || size is < 16 or > 4096
            || !MentionsElementScale(arguments[0], size, definitions)
            || !TryArrayRoot(arguments[0], lists, definitions, out var root, layout)
            || !TryItemsOwner(root, out var owner, layout)
            || !SameListReceiver(owner, receiver, definitions))
        {
            return false;
        }

        item = arguments[1];
        return true;
    }

    private static bool MentionsElementScale(
        SemanticExpression expression,
        long size,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "*" or "mul" } binary
                when MatchesScale(binary.Left, size) || MatchesScale(binary.Right, size):
                return true;
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } binary
                when SemanticConstants.TryInt64(binary.Right, out var bits)
                    && bits is >= 1 and <= 12
                    && 1L << (int)bits == size:
                return true;
            case SemanticExpression.Binary binary:
                return MentionsElementScale(binary.Left, size, definitions, depth + 1)
                    || MentionsElementScale(binary.Right, size, definitions, depth + 1);
            case SemanticExpression.Unary unary:
                return MentionsElementScale(unary.Operand, size, definitions, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                return intrinsic.Arguments.Any(argument =>
                    MentionsElementScale(argument, size, definitions, depth + 1));
            case SemanticExpression.Call call:
                return call.Arguments.Any(argument =>
                    MentionsElementScale(argument, size, definitions, depth + 1));
            default:
                return false;
        }
    }

    private static bool MatchesScale(SemanticExpression expression, long size) =>
        TryConstant(expression, out var scale) && scale == size;

    private static bool TryArrayElementPointer(
        SemanticExpression destination,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null) =>
        TryArrayRoot(destination, lists, definitions, out _, layout);

    private static SemanticExpression PreferArraySide(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeledRight = PeelConversions(SemanticDefinitions.Deref(right, definitions));
        var peeledLeft = PeelConversions(SemanticDefinitions.Deref(left, definitions));
        if (IsScaledIndex(peeledRight) || TryConstant(peeledRight, out _))
        {
            return left;
        }

        if (IsScaledIndex(peeledLeft) || TryConstant(peeledLeft, out _))
        {
            return right;
        }

        return left;
    }

    private static bool IsScaledIndex(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "<<" or "*" or "mul" or "lsl"
        };

    private static bool TryArrayRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression root,
        ListLayout? layout = null)
    {
        root = null!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var definition)
                && !ReferenceEquals(definition, current))
            {
                current = PeelConversions(SemanticDefinitions.Deref(definition, definitions));
                continue;
            }

            if (IsArrayBase(current, lists, layout))
            {
                root = current;
                return true;
            }

            switch (current)
            {
                case SemanticExpression.ArrayElement element:
                    current = PeelConversions(SemanticDefinitions.Deref(element.Array, definitions));
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary:
                    current = PeelConversions(SemanticDefinitions.Deref(
                        PreferArraySide(binary.Left, binary.Right, definitions),
                        definitions));
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "ptr.sub" or "arm64.sub" or "ToPointer" or "to.pointer",
                    Arguments.Length: >= 1
                } add:
                    current = PeelConversions(SemanticDefinitions.Deref(add.Arguments[0], definitions));
                    continue;
                case SemanticExpression.Call
                {
                    DisplayName: "ToPointer" or "to.pointer",
                    Arguments.Length: >= 1
                } call:
                    current = PeelConversions(SemanticDefinitions.Deref(call.Arguments[0], definitions));
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool SameArraySlot(SemanticExpression left, SemanticExpression right) =>
        FloatToIntSentinel.SameValue(left, right);

    /// <summary>
    /// 宽值类型的写槽是 memcpy，<c>AddWithResize</c> 一侧常是同一栈对象的地址。
    /// 两边只要锚在同一个基址、位移落在一个 T 的跨度里，就是同一个元素。
    /// </summary>
    private static bool SameAddItem(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeledLeft = PeelConversions(SemanticDefinitions.Deref(left, definitions));
        var peeledRight = PeelConversions(SemanticDefinitions.Deref(right, definitions));
        if (FloatToIntSentinel.SameValue(peeledLeft, peeledRight))
        {
            return true;
        }

        // 快路径 `str #imm` 和慢路径 `mov w1, #imm` 是两次物化的同一个元素。
        // 证据不同，记录相等对不上。2020–6000 的内联 Add 都这样。
        if (TryConstant(peeledLeft, out var leftBits)
            && TryConstant(peeledRight, out var rightBits)
            && leftBits == rightBits)
        {
            return true;
        }

        // 两臂都是 default(T)。顺着拷贝剥到 Default 之后记录不相等，
        // 但源码就是同一次 Add(default)。
        if (peeledLeft is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            && peeledRight is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            && TypeConstraintShape.Same(peeledLeft.Type, peeledRight.Type))
        {
            return true;
        }

        // 快路径 stp 两半，慢路径 AddWithResize 只传 lane 0。两半来自同一颗值时就是同一个元素。
        if (IsCompoundPartOf(left, right, definitions) || IsCompoundPartOf(right, left, definitions))
        {
            return true;
        }

        // 同一颗寄存器值在一臂里被代成了它的定义（`v = sqrt(…)` 后来认成 `Distance(a, b)`，快路径写槽处又认了一份）：
        // 顺着定义结构相同就是同一个元素。
        if (SameItemShape(peeledLeft, peeledRight))
        {
            return true;
        }

        return TryStackAnchor(left, definitions, out var leftBase, out var leftOffset)
            && TryStackAnchor(right, definitions, out var rightBase, out var rightOffset)
            && FloatToIntSentinel.SameValue(leftBase, rightBase)
            && leftOffset - rightOffset is >= -MaxValueTypeAddSpan and <= MaxValueTypeAddSpan;
    }

    /// <summary>
    /// 两臂的 item 结构相同（忽略证据）：通用的结构相等不比调用（两次调用未必同值），这里两臂表示的是同一次 Add 的同一颗值，
    /// 同一个方法、同样的接收者与实参的调用就是那一颗值被重算了一份。
    /// </summary>
    private static bool SameItemShape(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                Equals(first.Method, second.Method)
                && first.DisplayName == second.DisplayName
                && (first.Receiver is null
                    ? second.Receiver is null
                    : second.Receiver is not null && SameItemShape(first.Receiver, second.Receiver))
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments.Zip(second.Arguments, SameItemShape).All(same => same),
            _ => SemanticDefinitions.StructurallyEqual(left, right)
        };

    private static SemanticExpression PreferValueItem(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool elementByValue = false)
    {
        if (WholeCompound(left, right, definitions) is { } whole)
        {
            return whole;
        }

        // 宽值类型两臂是「栈槽 memcpy / AddWithResize(&slot)」。load.compound
        // 那路常被收成另一个局部，随后定义被删，Add 就变成 default(T)。
        // 同一基址时把帧分配出来的那个局部交给 StackByRefFolding 收成 T。
        // 元素按值整颗进寄存器（引用、基元、枚举）时两臂加的就是那个值：从帧上读出来的引用（foreach 枚举器的 _current）、
        // out 形参写回帧上的 float 也在帧基址上「有锚」，换成帧局部就成了 `list.Add(sp)`（RayfireCluster.ClusterizeClusterByAmount、
        // SplineParser.ParseFloatArray 的 `float.TryParse(…, out num); list.Add(num)`、RFFace.GetFaces 的 `tris.Add(triangle.id)`）。
        // 按地址搬的协议至少有一臂交的是帧地址本身（`AddWithResize(&slot)`）：两臂都只是从帧上读出来的值时，加进去的就是那个值。
        // 元素类型认不出来时（共享实现的接收者 `List`1` 丢了实参）也一样：AnyRPG SystemAbilityController 的 foreach 元素
        // `x = load(sp, 96)` 曾被换成帧基址，写成 `list.Add(item)`、`item = null`（静默错码）。
        if (!elementByValue
            && (IsFrameAddressItem(left, definitions) || IsFrameAddressItem(right, definitions))
            && TryStackAnchor(left, definitions, out var leftBase, out _)
            && TryStackAnchor(right, definitions, out var rightBase, out _)
            && FloatToIntSentinel.SameValue(leftBase, rightBase)
            && (TryOwningFrameLocal(left, definitions, out var slot)
                || TryOwningFrameLocal(right, definitions, out slot)))
        {
            return slot;
        }

        if (IsStackAddress(left) && !IsStackAddress(right))
        {
            return right;
        }

        if (IsStackAddress(right) && !IsStackAddress(left))
        {
            return left;
        }

        if (TryStackAnchor(left, definitions, out leftBase, out var leftOffset)
            && leftOffset == 0
            && FloatToIntSentinel.SameValue(leftBase, right))
        {
            return right;
        }

        if (TryStackAnchor(right, definitions, out rightBase, out var rightOffset)
            && rightOffset == 0
            && FloatToIntSentinel.SameValue(rightBase, left))
        {
            return left;
        }

        // 一臂是局部、另一臂是它的定义重算出来的同一个式子：用局部，调用不再多算一遍。
        if (PeelConversions(right) is SemanticExpression.Local
            && PeelConversions(left) is not SemanticExpression.Local
            && SameItemShape(
                PeelConversions(SemanticDefinitions.Deref(left, definitions)),
                PeelConversions(SemanticDefinitions.Deref(right, definitions))))
        {
            return right;
        }

        return left;
    }

    /// <summary>List&lt;T&gt; 的 T 按值整颗进寄存器：引用类型（那枚引用）、基元与枚举（那个数），不是按地址搬运的结构体。</summary>
    private static bool ElementByValue(TypeKey listType, IInstanceFieldLookup? lookup) =>
        ReferenceElement(listType, lookup)
        || listType.Arguments.Length == 1
            && (FactDbSemanticAdapters.IsPrimitiveValueType(listType.Arguments[0])
                || lookup?.FindInstanceFieldByName(listType.Arguments[0], "value__") is not null
                // 一个寄存器放得下的结构体（Vector2Int）同样整颗进寄存器：foreach 的 Current 从帧上读回来也只是那个值。
                || lookup?.UnboxedInstanceSize(listType.Arguments[0]) is > 0 and <= 8);

    /// <summary>List&lt;T&gt; 的 T 按 metadata 是引用类型（类、接口、数组、字符串）。</summary>
    private static bool ReferenceElement(TypeKey listType, IInstanceFieldLookup? lookup) =>
        listType.Arguments.Length == 1 && IsReferenceType(listType.Arguments[0], lookup);

    private static bool IsReferenceType(TypeKey type, IInstanceFieldLookup? lookup) =>
        ManagedArrayType.IsArray(type) || lookup?.IsValueType(type) == false;

    /// <summary>这一臂交的是一个地址（基址加常量），不是读出来的值。</summary>
    private static bool IsFrameAddressItem(SemanticExpression item, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        PeelConversions(SemanticDefinitions.Deref(item, definitions)) is SemanticExpression.Binary { Operator: "+" or "add" } binary
        && (TryConstant(binary.Right, out _) || TryConstant(binary.Left, out _));

    private static bool IsStackAddress(SemanticExpression expression) =>
        PeelConversions(expression) is SemanticExpression.Binary
        {
            Operator: "+" or "add" or "-" or "sub"
        };

    private static bool TryStackAnchor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression basis,
        out long offset)
    {
        basis = null!;
        offset = 0;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (TryConstant(binary.Right, out offset))
            {
                basis = PeelConversions(SemanticDefinitions.Deref(binary.Left, definitions));
                return true;
            }

            if (TryConstant(binary.Left, out offset))
            {
                basis = PeelConversions(SemanticDefinitions.Deref(binary.Right, definitions));
                return true;
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load)
        {
            var inner = load.Arguments[0];
            if (load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var part))
            {
                if (load.Name == "load.compound_part")
                {
                    return TryStackAnchor(inner, definitions, out basis, out offset);
                }

                basis = PeelConversions(SemanticDefinitions.Deref(inner, definitions));
                offset = part;
                return true;
            }

            return TryStackAnchor(inner, definitions, out basis, out offset);
        }

        if (current is SemanticExpression.Local)
        {
            basis = current;
            offset = 0;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 帧分配局部的定义是 <c>live-in - N</c>。Add 实参要的是这个局部，
    /// 不是 Deref 之后那棵减法树。
    /// </summary>
    private static bool TryOwningFrameLocal(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local slot)
    {
        slot = null!;
        var current = PeelConversions(expression);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (definitions.TryGetValue(local.Id, out var definition)
                    && FramePointerAddressFolding.IsLostStackAllocation(definition))
                {
                    slot = local;
                    return true;
                }

                current = PeelConversions(SemanticDefinitions.Deref(current, definitions));
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                && (TryConstant(binary.Right, out _) || TryConstant(binary.Left, out _)))
            {
                current = TryConstant(binary.Right, out _) ? binary.Left : binary.Right;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part" or "ptr.add" or "arm64.add" or "ptr.subtract" or "ptr.sub" or "arm64.sub",
                    Arguments.Length: >= 1
                } load)
            {
                current = load.Arguments[0];
                continue;
            }

            foreach (var (id, definition) in definitions)
            {
                if (!FramePointerAddressFolding.IsLostStackAllocation(definition)
                    || !FloatToIntSentinel.SameValue(definition, current))
                {
                    continue;
                }

                slot = new SemanticExpression.Local(
                    id,
                    $"x{id}",
                    current.Type,
                    current.Evidence);
                return true;
            }

            return false;
        }

        return false;
    }

    /// <summary>
    /// <c>_items</c> 有时已经是字段，有时还是 <c>load.unknown(list, 16)</c>。
    /// 两种都是数组槽的起点。16 是 List 的 _items 位移，2020–6000 一致。
    /// </summary>
    private static bool TryItemsOwner(SemanticExpression root, out SemanticExpression owner, ListLayout? layout = null)
    {
        var itemsOffset = (layout ?? ListLayout.Default64).Items;
        owner = null!;
        switch (root)
        {
            case SemanticExpression.Field { Key.Name: "_items" or "_array", Receiver: { } fieldOwner }:
                owner = fieldOwner;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var loaded, var displacement]
            } when TryConstant(displacement, out var offset) && offset == itemsOffset:
                owner = loaded;
                return true;
            default:
                return false;
        }
    }

    private static bool IsArrayBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        ListLayout? layout = null)
    {
        var itemsOffset = (layout ?? ListLayout.Default64).Items;
        return expression is SemanticExpression.Field { Key.Name: "_items" or "_array" }
            || expression is SemanticExpression.Local local && !lists.ContainsKey(local.Id)
            || expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 2
            } load
            && TryConstant(load.Arguments[1], out var offset)
            && offset == itemsOffset;
    }

    private static IReadOnlyDictionary<int, SemanticExpression> OverlayDefinitions(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> seen)
    {
        if (seen.Count == 0)
        {
            return definitions;
        }

        var merged = new Dictionary<int, SemanticExpression>(definitions.Count + seen.Count);
        foreach (var (id, value) in definitions)
        {
            merged[id] = value;
        }

        foreach (var (id, value) in seen)
        {
            merged[id] = value;
        }

        return merged;
    }

    /// <summary>
    /// 容量臂里的 <c>_size</c> 更新：<c>n + 1</c>；或者条件已经证明了 n 是多少时 clang 直接写的常数（<c>Count == 0</c> 的那一路
    /// 写 <c>_size = 1; items[0] = x</c>）。<c>_version</c> 只认加一。
    /// </summary>
    private static bool IsSizeUpdate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsIncrement(expression, definitions)
        || TryConstant(PeelConversions(SemanticDefinitions.Deref(expression, definitions)), out var size) && size >= 1;

    private static bool IsIncrement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        return current is SemanticExpression.Binary { Operator: "+" or "add" } binary
            && (IsOne(binary.Left) || IsOne(binary.Right));
    }

    /// <summary>
    /// il2cpp 把 <c>_size + 1</c> 收成 64 位加再截回 32 位。剥掉转换才认得出递推。
    /// </summary>
    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (expression is SemanticExpression.Call
                {
                    DisplayName: "FromPointer" or "ToPointer" or "from.pointer" or "to.pointer",
                    Arguments.Length: >= 1
                } call)
            {
                expression = call.Arguments[0];
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "FromPointer" or "ToPointer" or "from.pointer" or "to.pointer",
                    Arguments.Length: >= 1
                } intrinsic)
            {
                expression = intrinsic.Arguments[0];
                continue;
            }

            if (expression is not SemanticExpression.Unary unary
                || unary.Operator is not ("truncate" or "zero_extend" or "sign_extend"
                    or "float_convert" or "int_convert" or "uint_convert"
                    or "cast" or "as" or "conv"))
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// 定义表（<see cref="SemanticDefinitions.Collect(SemanticMethod)"/>），再补上 φ 汇合出来的局部：每处赋值顺着表看过去
    /// 都是同一个只经形参 / 静态往下读的字段（快慢两条路各读一次 <c>this._list</c>，汇合进一个寄存器）。前面的接收者规范化
    /// 把这种局部在调用上写成了那个字段（<c>this._list.AddWithResize(x)</c>），字段读写却还用着局部（<c>x._size = n + 1</c>）——
    /// 同一次内联 Add 的几处之间不写那个字段，得认成同一个 List。按地址交出去的局部之后的值由被调方定，不补。
    /// 字段是不是 List 不用看：只有 List 的局部 / 字段才会被认成内联 Add 的接收者，别的局部多一条定义也用不上。
    /// </summary>
    private static Dictionary<int, SemanticExpression> ListDefinitions(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var merged = new Dictionary<int, List<SemanticExpression>>();
        var handedOut = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign && !definitions.ContainsKey(local.Id))
            {
                if (!merged.TryGetValue(local.Id, out var values))
                {
                    merged[local.Id] = values = [];
                }

                values.Add(assign.Value);
            }

            foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Call>())
            {
                for (var slot = 0; slot < call.Arguments.Length; slot++)
                {
                    if (call.Arguments[slot] is SemanticExpression.Local passed
                        && !call.ParameterTypes.IsDefault && slot < call.ParameterTypes.Length
                        && call.ParameterTypes[slot] is TypeConstraint.ManagedByRef)
                    {
                        handedOut.Add(passed.Id);
                    }
                }
            }
        }

        // 汇合的局部可能又来自另一次汇合：定下一个再看一遍，直到不动。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (id, values) in merged.Where(pair => !handedOut.Contains(pair.Key)).ToList())
            {
                var roots = values.Select(value => StableAlias(value, definitions)).ToList();
                if (roots[0] is SemanticExpression.Field root
                    && ReadFromStableListRoot(root, definitions, merged, handedOut)
                    && roots.All(other => SameReceiver(other, root)))
                {
                    definitions[id] = root;
                    merged.Remove(id);
                    changed = true;
                }
            }
        }

        return definitions;
    }

    private static bool ReadFromStableListRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> merged,
        IReadOnlySet<int> handedOut) =>
        expression switch
        {
            SemanticExpression.Parameter => true,
            SemanticExpression.Local loc => definitions.ContainsKey(loc.Id) && !merged.ContainsKey(loc.Id) && !handedOut.Contains(loc.Id),
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => ReadFromStableListRoot(receiver, definitions, merged, handedOut),
            _ => false
        };

    private static bool IsOne(SemanticExpression expression) =>
        TryConstant(expression, out var value) && value == 1;

    /// <summary>
    /// 同一个 List：<see cref="SameReceiver"/>，或顺着只赋值一次、存的是字段 / 形参 / 另一个局部的局部看过去之后相同
    /// （内联 Add 里 `_size` 写在 `x = this._list` 这份拷贝上，`AddWithResize` 却直接读字段）。
    /// </summary>
    private static bool SameListReceiver(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        SameReceiver(left, right)
        || definitions is not null && SameReceiver(StableAlias(left, definitions), StableAlias(right, definitions));

    private static SemanticExpression StableAlias(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(expression);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && definitions.TryGetValue(local.Id, out var defined)
               && PeelConversions(defined) is SemanticExpression.Field or SemanticExpression.Local or SemanticExpression.Parameter)
        {
            current = PeelConversions(defined);
        }

        return current;
    }

    private static bool SameReceiver(SemanticExpression left, SemanticExpression right)
    {
        left = PeelConversions(left);
        right = PeelConversions(right);
        if (left is SemanticExpression.Local first
            && right is SemanticExpression.Local second)
        {
            return first.Id == second.Id;
        }

        // 实例方法的接收者链停在 this。两次字段访问各带一份 Parameter，
        // 只比局部号会对不上，_size++ / AddWithResize 就收不成 Add。
        if (left is SemanticExpression.Parameter leftParameter
            && right is SemanticExpression.Parameter rightParameter)
        {
            return leftParameter.Index == rightParameter.Index;
        }

        return left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && leftField.Key.Name == rightField.Key.Name
            && TypeKey.SameDefinition(leftField.Key.DeclaringType, rightField.Key.DeclaringType)
            && (leftField.Receiver is null
                ? rightField.Receiver is null
                : rightField.Receiver is not null
                    && SameReceiver(leftField.Receiver, rightField.Receiver));
    }

    /// <summary>
    /// 引用元素写进 <c>_items</c> 之后常跟一次 <c>Il2CppCodeGenWriteBarrier</c>。
    /// dest 对不上时只剩 <c>call.unknown(value)</c>，源码里没有这句。
    /// </summary>
    private static bool IsLikelyWriteBarrier(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect" or "il2cpp.write_barrier"
            }
        };

    // 每块都要问一次的整方法表（块号 → 块、语句里出现的形参节点）：按方法弱引用缓存，随方法自然回收。
    private static Dictionary<int, SemanticBlock> BlocksOf(SemanticMethod method)
    {
        var entry = s_methodCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            if (entry.Blocks is null || entry.BlocksCount != method.Blocks.Count)
            {
                entry.Blocks = method.Blocks.ToDictionary(block => block.Id);
                entry.BlocksCount = method.Blocks.Count;
            }

            return entry.Blocks;
        }
    }

    private static SemanticExpression.Parameter[] ParametersOf(SemanticMethod method)
    {
        var entry = s_methodCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            if (entry.Parameters is null)
            {
                var found = new List<SemanticExpression.Parameter>();
                var seen = new HashSet<(int, string)>();
                foreach (var parameter in method.Blocks
                             .SelectMany(block => block.Statements)
                             .SelectMany(SemanticExpressionWalk.All)
                             .OfType<SemanticExpression.Parameter>())
                {
                    // 同一形参的节点类型可能不同（有的已定成 List），每种类型留一个。
                    if (seen.Add((parameter.Index, parameter.Type.ToString())))
                    {
                        found.Add(parameter);
                    }
                }

                entry.Parameters = [.. found];
            }

            return entry.Parameters;
        }
    }

    private static IEnumerable<(SemanticExpression Receiver, TypeKey Type)> ListReceivers(
        IReadOnlyDictionary<int, TypeKey> lists,
        SemanticMethod method,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null)
    {
        foreach (var (id, type) in lists)
        {
            yield return (
                new SemanticExpression.Local(
                    id,
                    $"x{id}",
                    new TypeConstraint.ManagedReference(type, evidence),
                    evidence),
                type);
        }

        // 列表是形参时没有局部编号。方法签名上的类型和语句里的形参节点
        // 可能只有一边已经定成 List，两边都要认。
        var seenParameters = new HashSet<int>();
        foreach (var parameter in method.Parameters.Concat(ParametersOf(method)))
        {
            if (parameter.Type is TypeConstraint.ManagedReference { Type: { } type }
                && TryAsListType(type, lookup, out var closedList)
                && seenParameters.Add(parameter.Index))
            {
                yield return (parameter, closedList);
            }
        }

        // 列表放在字段里（`this._pending.Add(c)`：每次用都重新读 `this._pending`，没有局部）也没有局部编号：
        // 方法里出现过的每个 List 字段各认一次。
        foreach (var (field, type) in ListFieldsOf(method, lookup))
        {
            yield return (field, type);
        }
    }

    /// <summary>
    /// 方法里读到的 List 类型字段，按 <see cref="SameReceiver"/> 去重。接收者链只许是局部 / 形参 / 静态（经字段一层层下去也行）：
    /// 那才是每次都读同一个字段；链上有调用、数组元素的不算。同一个方法问好几次，按方法弱引用记住。
    /// </summary>
    private static (SemanticExpression.Field Field, TypeKey Type)[] ListFieldsOf(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        var entry = s_methodCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            if (entry.ListFields is null)
            {
                var found = new List<(SemanticExpression.Field, TypeKey)>();
                foreach (var field in method.Blocks
                             .SelectMany(block => block.Statements)
                             .SelectMany(SemanticExpressionWalk.All)
                             .OfType<SemanticExpression.Field>())
                {
                    if (TypeKeyOf(field.Type) is { } type
                        && TryAsListType(type, lookup, out var closedList)
                        && HasStableReceiver(field)
                        && !found.Any(seen => SameReceiver(seen.Item1, field)))
                    {
                        found.Add((field, closedList));
                    }
                }

                entry.ListFields = [.. found];
            }

            return entry.ListFields;
        }

        static bool HasStableReceiver(SemanticExpression.Field field) =>
            field.Receiver switch
            {
                null => field.IsStatic,
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field inner => HasStableReceiver(inner),
                _ => false
            };
    }

    private static bool HasListField(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Field field
                && TypeKeyOf(field.Type) is { } type
                && TryAsListType(type, lookup, out _))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasValueTypeInits(
        ImmutableArray<SemanticStatement> left,
        ImmutableArray<SemanticStatement> right) =>
        left.Length > 0 || right.Length > 0;

    private static bool HasListParameter(SemanticMethod method, IInstanceFieldLookup? lookup = null) =>
        method.Parameters.Concat(
                method.Blocks
                    .SelectMany(block => block.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Parameter>())
            .Any(parameter =>
                parameter.Type is TypeConstraint.ManagedReference { Type: { } type } && TryAsListType(type, lookup, out _));

    private static bool TryFinishAddedItem(
        SemanticMethod method,
        SemanticBlock block,
        TypeKey listType,
        SemanticExpression receiver,
        SemanticExpression item,
        List<SlotWrite> extras,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression finished,
        out ImmutableArray<SemanticStatement> inits)
    {
        finished = item;
        inits = [];
        if (extras.Count <= 1
            || extras.All(write => IsTailOfItem(write, item, definitions))
            || IsWholeAddedValue(item) && !ModifiedAfterWholeWrite(extras, item, definitions))
        {
            return true;
        }

        if (TryReconstructAddedItem(
                method,
                block,
                listType,
                receiver,
                extras,
                lookup,
                definitions,
                out finished,
                out inits))
        {
            return true;
        }

        finished = item;
        inits = [];
        return false;
    }

    /// <summary>
    /// 一颗完整的值类型元素值：类型就是元素类型的构造 / 局部 / 形参 / 字段 / 调用结果（不是帧地址、不是首个分量）。
    /// 元素是引用类型或量不出元素类型时不认（交给原来的选法）。
    /// </summary>
    private static bool IsWholeElementValue(
        SemanticExpression? item,
        TypeKey listType,
        SemanticExpression receiver,
        IInstanceFieldLookup? lookup)
    {
        if (item is null
            || lookup is null
            || AddedElementType(listType, receiver, lookup) is not { } element
            || lookup.IsValueType(element) is not true)
        {
            return false;
        }

        var current = PeelConversions(item);
        if (current is SemanticExpression.NewObject created)
        {
            return TypeKey.SameDefinition(created.ObjectType, element);
        }

        return current is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Field
                or SemanticExpression.Call
            && current.Type is TypeConstraint.ManagedValue { Type: { } typed }
            && TypeKey.SameDefinition(typed, element);
    }

    /// <summary>
    /// 整颗写进元素之后又有字段写改了它（`items[n] = a; items[n].f = v`，v 不是 a 自己的 f）：元素不再是 a，要按这些写拼。
    /// 整颗写之前的字段写被盖掉了，不算；按位移的裸写说不清改没改（memcpy 的几段），照旧不挡。
    /// </summary>
    private static bool ModifiedAfterWholeWrite(
        List<SlotWrite> extras,
        SemanticExpression item,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var whole = extras.FindLastIndex(write => write.Field is null && write.Leftover is null && SameAddItem(write.Value, item, definitions));
        return whole >= 0
            && extras.Skip(whole + 1).Any(write => write.Field is not null && !IsTailOfItem(write, item, definitions));
    }

    /// <summary>
    /// 元素被写了不止一处时，首次写的值是不是整颗元素。标量（f32 / 整数 / 枚举）的局部、调用只是首个分量：
    /// 盖不住后面那几处写（<c>items[n].x = x; .y = y; .z = z</c> 的 <c>x</c>）。
    /// </summary>
    private static bool IsWholeAddedValue(SemanticExpression item)
    {
        var current = PeelConversions(item);
        if (current.Type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum)
        {
            return false;
        }

        return current is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.NewObject
            or SemanticExpression.Call
            || current is SemanticExpression.Field
            {
                Type: TypeConstraint.ManagedValue,
                Key.Name: not ("x" or "y" or "z" or "w" or "X" or "Y" or "Z" or "W")
            };
    }

    private static bool IsTailOfItem(
        SlotWrite write,
        SemanticExpression item,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (write.Field is { } field
            && (SameAddItem(field, item, definitions)
                || IsFieldOf(field, item, definitions)))
        {
            return true;
        }

        // item 自己的 lane（`stp s0, s1` 写 .x/.y 之后 `str s2` 写 `compound_part(v, 2)`）也是它的尾巴。
        return SameAddItem(write.Value, item, definitions)
            || IsFieldOf(write.Value, item, definitions)
            || IsCompoundPartOf(write.Value, item, definitions)
            || write.Leftover is { } leftover
                && (SameAddItem(leftover, item, definitions)
                    || IsFieldOf(leftover, item, definitions)
                    || IsCompoundPartOf(leftover, item, definitions));
    }

    private static bool IsFieldOf(
        SemanticExpression expression,
        SemanticExpression owner,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        for (var depth = 0; depth < 4; depth++)
        {
            if (SameAddItem(current, owner, definitions))
            {
                return true;
            }

            if (current is not SemanticExpression.Field { Receiver: { } receiver })
            {
                return false;
            }

            current = PeelConversions(SemanticDefinitions.Deref(receiver, definitions));
        }

        return false;
    }

    private static long ElementRelativeOffset(
        long offset,
        SemanticExpression destination,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null)
    {
        var arrayData = (layout ?? ListLayout.Default64).ArrayData;
        if (offset < arrayData
            || !TryArrayRoot(destination, lists, definitions, out var root, layout)
            || HasArrayDataHeader(destination, definitions, layout))
        {
            return offset;
        }

        // dest 是数组对象 + (i<<k)，没有先加 kIl2CppSizeOfArray。
        // 访存 imm 仍从对象头起算，减 VectorOffset 才是元素内位移。
        return root is SemanticExpression.Field { Key.Name: "_items" or "_array" }
            || IsArrayBase(root, lists, layout)
            ? offset - arrayData
            : offset;
    }

    private static bool HasArrayDataHeader(
        SemanticExpression destination,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ListLayout? layout = null)
    {
        var arrayData = (layout ?? ListLayout.Default64).ArrayData;
        var current = PeelConversions(SemanticDefinitions.Deref(destination, definitions));
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var definition)
                && !ReferenceEquals(definition, current))
            {
                current = PeelConversions(SemanticDefinitions.Deref(definition, definitions));
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary
                && (TryConstant(binary.Right, out var baked) || TryConstant(binary.Left, out baked))
                && baked == arrayData)
            {
                return true;
            }

            if (current is SemanticExpression.Call { DisplayName: "ToPointer" or "to.pointer" }
                || current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ToPointer" or "to.pointer"
                })
            {
                return true;
            }

            return false;
        }

        return false;
    }

    private static bool IsElementFieldWrite(
        SemanticExpression.Field field,
        SemanticExpression? arrayDestination,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (arrayDestination is null)
        {
            return false;
        }

        var current = field.Receiver;
        for (var depth = 0; depth < 4 && current is not null; depth++)
        {
            if (current is SemanticExpression.ArrayElement element
                && (SameArraySlot(element.Array, arrayDestination)
                    || SameElementRoot(element.Array, arrayDestination, lists, definitions)))
            {
                return true;
            }

            if (current is SemanticExpression.Field { Receiver: { } nested })
            {
                current = nested;
                continue;
            }

            return SameElementRoot(current, arrayDestination, lists, definitions);
        }

        return false;
    }

    private static TypeKey? AddedElementType(
        TypeKey listType,
        SemanticExpression receiver,
        IInstanceFieldLookup lookup)
    {
        if (WellKnownBclMembers.ItemsElement(listType) is { } element)
        {
            return element;
        }

        if (receiver is SemanticExpression.Field field
            && lookup.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name) is { Type: { } typed }
            && TypeKeyOf(typed) is { } constructed
            && WellKnownBclMembers.ItemsElement(constructed) is { } recovered)
        {
            return recovered;
        }

        return null;
    }

    private static bool TryReconstructAddedItem(
        SemanticMethod method,
        SemanticBlock block,
        TypeKey listType,
        SemanticExpression receiver,
        List<SlotWrite> extras,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression item,
        out ImmutableArray<SemanticStatement> inits)
    {
        item = null!;
        inits = [];
        if (lookup is null
            || AddedElementType(listType, receiver, lookup) is not { } element
            || extras.Count == 0)
        {
            return false;
        }

        var evidence = block.Statements[0].Evidence;
        var dummy = new SemanticExpression.Local(
            -1,
            "item",
            new TypeConstraint.ManagedValue(element, evidence),
            evidence);
        // 按写的顺序：元素里的字段路径（落在 dummy 上）和写进去的值。整颗写进元素（`items[n] = a`）是底值：之前的写都被盖掉，
        // item 从 a 抄起（`item = a; item.f = v`）。
        var pieces = new List<(SemanticExpression.Field Written, SemanticExpression Value)>();
        var nextLocal = AllocateLocalId(method);
        var snapshots = new Dictionary<int, List<SemanticStatement>>();
        SemanticExpression? basis = null;
        foreach (var write in extras)
        {
            if (write.Field is { } already)
            {
                pieces.Add((Reroot(already, dummy), write.Value));
                continue;
            }

            if (write.Offset == 0
                && write.Leftover is null
                && PeelConversions(SemanticDefinitions.Deref(write.Value, definitions)).Type is TypeConstraint.ManagedValue { Type: { } wholeType }
                && TypeKey.SameDefinition(wholeType, element))
            {
                basis = write.Value;
                pieces.Clear();
                continue;
            }

            if (InstanceOffsetFields.Resolve(
                    element,
                    write.Offset,
                    dummy,
                    lookup,
                    element,
                    evidence) is not { } resolved)
            {
                continue;
            }

            bool TrySliceWideLane(long laneOffset, int laneWidth, SemanticExpression laneValue, SemanticExpression.Field laneResolved)
            {
                if (laneWidth <= 0
                    || laneValue.Type is TypeConstraint.ManagedValue
                    || (SemanticConstants.TryInt64(laneValue, out var zeroVal) && zeroVal == 0))
                {
                    return false;
                }

                var spansMultipleOrPartial =
                    (laneResolved.Type is TypeConstraint.ManagedValue { Type: var nestedKey }
                        && lookup.UnboxedInstanceSize(nestedKey, element) is { } nestedSize
                        && nestedSize != laneWidth)
                    || (FieldLaneBytes(laneResolved.Type) is { } coveredBytes && coveredBytes < laneWidth);
                if (!spansMultipleOrPartial)
                {
                    return false;
                }

                if (JointSolver.UnifiedMemoryFacts.TrySliceValueToFields(
                        element,
                        dummy,
                        laneOffset,
                        laneWidth,
                        laneValue,
                        lookup,
                        definitions,
                        element,
                        evidence,
                        nextLocal,
                        snapshots) is not { Count: > 0 } sliced)
                {
                    return false;
                }

                nextLocal += snapshots.Values.Sum(list => list.Count);
                pieces.AddRange(sliced);
                return true;
            }

            if (!TrySliceWideLane(write.Offset, write.LaneWidth, write.Value, resolved))
            {
                pieces.Add((resolved, write.Value));
                var laneParts = WiderLaneParts(element, write, resolved, dummy, lookup, definitions, evidence, out var unexpressible);
                if (unexpressible)
                {
                    return false;
                }

                pieces.AddRange(laneParts);
            }

            // 成对写的第二路紧接在第一路之后：一路多宽是写指令自己说的（`stp x1, x2` 每路 8 字节，`stp w, w` / `stp s, s` 每路 4）。
            // 第一路落在的字段可以比一路窄：TournamentPlayer {int id; int score; string name} 的 `stp x1, x21` 里 x1 是 id 和 score
            // 两个 int 拼成的 8 字节，name 在 +8；按 id 的 4 字节推，name 就写进了 score。指令宽不知道时才看第一路的字段（引用 8 字节）、再看值。
            var nextOffset = write.Offset + (write.LaneWidth > 0 ? write.LaneWidth : FieldLaneBytes(resolved.Type) ?? LaneBytes(write.Value));
            if (write.Leftover is { } leftover
                && InstanceOffsetFields.Resolve(
                    element,
                    nextOffset,
                    dummy,
                    lookup,
                    element,
                    evidence) is { } next)
            {
                if (!TrySliceWideLane(nextOffset, write.LaneWidth, leftover, next))
                {
                    pieces.Add((next, leftover));
                }
            }
        }

        // 写进嵌套分量（`items[n].Point.x = p.x`）收成整颗外层字段（`item.Point = p`）：只有这个外层字段下的每次分量写
        // 都认回同一颗 p 时才成立；各分量来自不同的值就照原路径写（`item.Point.x = a`），不能拿最后一颗盖掉前面的。
        var promoted = new Dictionary<string, SemanticExpression?>(StringComparer.Ordinal);
        foreach (var (written, value) in pieces)
        {
            if (written.Receiver is not SemanticExpression.Field)
            {
                continue;
            }

            var top = TopInstanceField(written).Key.Name;
            var repaired = PreferMatchingVector(value, written, definitions);
            var parent = ReferenceEquals(repaired, value) ? null : repaired;
            promoted[top] = !promoted.TryGetValue(top, out var seen)
                ? parent
                : seen is not null && parent is not null && FloatToIntSentinel.SameValue(seen, parent) ? seen : null;
        }

        // 后面的写盖住前面的（同一路径，或前面那次写在它里面：`t.Velocity.x = …` 之后 `t.Velocity = v`），前面那次作废。
        var writes = new List<(SemanticExpression.Field Target, SemanticExpression Value)>();
        foreach (var (written, value) in pieces)
        {
            SemanticExpression.Field target;
            SemanticExpression stored;
            if (written.Receiver is not SemanticExpression.Field)
            {
                target = written;
                stored = PreferMatchingVector(value, written, definitions);
            }
            else if (promoted.GetValueOrDefault(TopInstanceField(written).Key.Name) is { } parent)
            {
                target = TopInstanceField(written);
                stored = parent;
            }
            else
            {
                target = written;
                stored = value;
            }

            var path = PathOf(target);
            writes.RemoveAll(earlier => PathOf(earlier.Target) is var inner
                && inner.Count >= path.Count
                && inner.Take(path.Count).SequenceEqual(path, StringComparer.Ordinal));
            writes.Add((target, stored));
        }

        if (writes.Count == 0 && basis is null)
        {
            return false;
        }

        var snapshotStatements = snapshots.OrderBy(pair => pair.Key).SelectMany(pair => pair.Value).ToList();
        var usedIds = new HashSet<int>();
        foreach (var stmt in snapshotStatements)
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local snapLocal })
            {
                usedIds.Add(snapLocal.Id);
            }
        }

        var id = nextLocal;
        while (usedIds.Contains(id))
        {
            id++;
        }

        item = new SemanticExpression.Local(
            id,
            "item",
            new TypeConstraint.ManagedValue(element, evidence),
            evidence);
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(snapshotStatements.Count + writes.Count + 1);
        statements.AddRange(snapshotStatements);
        statements.Add(
            new SemanticStatement.Assign(
                item,
                basis ?? new SemanticExpression.NewObject(
                    element,
                    [],
                    new TypeConstraint.ManagedValue(element, evidence),
                    evidence),
                evidence));
        foreach (var (target, value) in writes)
        {
            statements.Add(new SemanticStatement.Assign(Reroot(target, item), value, evidence));
        }

        inits = statements.ToImmutable();
        return true;
    }

    /// <summary>
    /// 一路写比它落在的字段宽、值又是一次同宽的读（<c>ldr x1, [sp]; stp x1, x21, [e]</c>：TournamentPlayer {int id; int score; string name}
    /// 的 id 和 score 都在 x1 里）：这一路里排在首字段之后的各个叶字段是这次读的后几条 lane（<c>load.compound_part</c>，序号按那个字段的宽度算），
    /// 帧槽恢复和精确访存再把 lane 落到帧上那颗结构体的字段。不是这种形状时给空表，照旧只记首字段（值若是零扩展出来的，高位本来就是 0）。
    /// 是这种形状、却有一段说不清（宽度不明、不对齐）时 <paramref name="unexpressible"/> 为真：拼出来会丢字段，整颗不拼。
    /// </summary>
    private static List<(SemanticExpression.Field Written, SemanticExpression Value)> WiderLaneParts(
        TypeKey element,
        SlotWrite write,
        SemanticExpression.Field resolved,
        SemanticExpression.Local dummy,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence,
        out bool unexpressible)
    {
        unexpressible = false;
        if (write.LaneWidth <= 0
            || FieldLaneBytes(resolved.Type) is not { } covered
            || covered >= write.LaneWidth
            || write.Value.Type is TypeConstraint.ManagedValue
            || SemanticDefinitions.Deref(write.Value, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.AccessWidth != write.LaneWidth)
        {
            return [];
        }

        var leaves = new List<(SemanticExpression.Field Path, long Offset, TypeConstraint Type)>();
        CollectLeafFields(element, dummy, 0, lookup, evidence, leaves, depth: 0);
        if (!leaves.Any(leaf => leaf.Offset == write.Offset && FieldLaneBytes(leaf.Type) == covered))
        {
            return [];
        }

        var parts = new List<(SemanticExpression.Field Written, SemanticExpression Value)>();
        foreach (var (path, offset, type) in leaves)
        {
            var relative = offset - write.Offset;
            if (relative < covered || relative >= write.LaneWidth)
            {
                continue;
            }

            if (FieldLaneBytes(type) is not { } width || relative % width != 0 || relative + width > write.LaneWidth)
            {
                unexpressible = true;
                return [];
            }

            parts.Add((path, new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [write.Value, new SemanticExpression.Constant(relative / width, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
                type,
                evidence)
            {
                AccessWidth = width
            }));
        }

        return parts;
    }

    /// <summary>值类型 <paramref name="owner"/> 按布局展开到叶字段（嵌套的值类型字段逐层下钻），位移相对 <paramref name="receiver"/> 的起点。</summary>
    private static void CollectLeafFields(
        TypeKey owner,
        SemanticExpression receiver,
        long start,
        IInstanceFieldLookup lookup,
        EvidenceSet evidence,
        List<(SemanticExpression.Field Path, long Offset, TypeConstraint Type)> leaves,
        int depth)
    {
        if (depth > 3 || lookup.ValueTypeInstanceFields(owner, owner) is not { } fields)
        {
            return;
        }

        foreach (var field in fields.OrderBy(field => field.Offset))
        {
            var path = new SemanticExpression.Field(field.Key, receiver, false, field.Type, evidence);
            if (field.Type is TypeConstraint.ManagedValue { Type: var nested }
                && lookup.ValueTypeInstanceFields(nested, owner) is not null)
            {
                CollectLeafFields(nested, path, start + field.Offset, lookup, evidence, leaves, depth + 1);
                continue;
            }

            leaves.Add((path, start + field.Offset, field.Type));
        }
    }

    private static int? FieldLaneBytes(TypeConstraint field) =>
        field switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 } => 4,
            _ => null
        };

    private static int LaneBytes(SemanticExpression value) =>
        value.Type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 } => 8,
            _ => 4
        };

    /// <summary>字段链换一个最里面的接收者（<c>items[n].Point.x</c> → <c>item.Point.x</c>），类型照旧。</summary>
    private static SemanticExpression.Field Reroot(SemanticExpression.Field field, SemanticExpression root) =>
        field with
        {
            Receiver = field.Receiver is SemanticExpression.Field inner ? Reroot(inner, root) : root
        };

    /// <summary>从最里面往外的字段名（<c>item.Point.x</c> → [Point, x]）。</summary>
    private static List<string> PathOf(SemanticExpression.Field field)
    {
        var names = new List<string>();
        for (SemanticExpression? current = field; current is SemanticExpression.Field part; current = part.Receiver)
        {
            names.Add(part.Key.Name);
        }

        names.Reverse();
        return names;
    }

    private static SemanticExpression.Field TopInstanceField(SemanticExpression.Field field)
    {
        var current = field;
        while (current.Receiver is SemanticExpression.Field parent)
        {
            current = parent;
        }

        return current;
    }

    private static SemanticExpression PreferMatchingVector(
        SemanticExpression value,
        SemanticExpression.Field destination,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeled = PeelConversions(SemanticDefinitions.Deref(value, definitions));
        if (peeled is not SemanticExpression.Field
            {
                Receiver: { } parent,
                Key.Name: "x" or "y" or "z" or "w" or "X" or "Y" or "Z" or "W"
            } component)
        {
            return value;
        }

        if (destination.Key.Name == component.Key.Name
            && destination.Receiver is SemanticExpression.Field)
        {
            return parent;
        }

        if (destination.Type is TypeConstraint.ManagedValue
            && component.Key.Name is "x" or "X")
        {
            return parent;
        }

        return value;
    }

    /// <summary>
    /// 一趟里给拼回的 item 发新局部号。同一个方法上每次都按原方法算 NextLocalId 会发出同一个号：几次 Add 的 item 并成一颗局部，
    /// 类型再被统一成其中一种（TrackTerrainLine.BuildWallQuad 的 Vector3 与 Vector2 两组 Add 都成了 `Vector2 item = new Vector3()`）。
    /// </summary>
    private static int AllocateLocalId(SemanticMethod method)
    {
        var entry = s_methodCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            var next = entry.NextLocal >= 0 ? entry.NextLocal : NextLocalId(method);
            entry.NextLocal = next + 1;
            return next;
        }
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local && local.Id > max)
            {
                max = local.Id;
            }
        }

        return max + 1;
    }

    /// <summary>同一个方法上一趟里要问好几次（每次都得先跑一遍 Count 折叠）：按方法弱引用记住。</summary>
    private static Dictionary<int, TypeKey> ListLocals(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        var entry = s_methodCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            if (entry.Lists is null || entry.ListsCount != method.Blocks.Count)
            {
                entry.Lists = CollectListLocals(method, lookup);
                entry.ListsCount = method.Blocks.Count;
            }

            return new Dictionary<int, TypeKey>(entry.Lists);
        }
    }

    private static Dictionary<int, TypeKey> CollectListLocals(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var lists = new Dictionary<int, TypeKey>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: SemanticExpression.NewObject created
                } && TryAsListType(created.ObjectType, lookup, out var createdList))
            {
                lists.TryAdd(assigned.Id, createdList);
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local fieldLocal,
                    Value: SemanticExpression.Field field
                }
                && field.Type is TypeConstraint.ManagedReference { Type: { } fieldType }
                && TryAsListType(fieldType, lookup, out var fieldList))
            {
                lists.TryAdd(fieldLocal.Id, fieldList);
            }
        }

        var counted = CollectionCountFolding.Apply(method);
        foreach (var statement in counted.Method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Call call
                    && call.Receiver is SemanticExpression.Local local
                    && call.Method is { } key
                    && TryAsListType(key.DeclaringType, lookup, out var callList))
                {
                    lists.TryAdd(local.Id, callList);
                }

                if (expression is SemanticExpression.NewObject created
                    && TryAsListType(created.ObjectType, lookup, out var createdList2)
                    && statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assigned
                    })
                {
                    lists.TryAdd(assigned.Id, createdList2);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Field field
                }
                && field.Type is TypeConstraint.ManagedReference { Type: { } type }
                && TryAsListType(type, lookup, out var fieldList2))
            {
                lists.TryAdd(local.Id, fieldList2);
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: SemanticExpression.Local source
                }
                && lists.TryGetValue(source.Id, out var copied))
            {
                lists.TryAdd(assigned.Id, copied);
            }
        }

        return lists;
    }

    private static readonly TypeKey OpenBclListDefinition = new("mscorlib.dll", "System.Collections.Generic", "List`1");

    private static bool TryAsListType(TypeKey type, IInstanceFieldLookup? lookup, out TypeKey closedListType)
    {
        if (IsList(type))
        {
            closedListType = type;
            return true;
        }

        if (lookup is IMethodReturnTypeLookup methodLookup
            && methodLookup.ClosedSupertype(type, OpenBclListDefinition) is { } superList
            && IsList(superList))
        {
            closedListType = superList;
            return true;
        }

        closedListType = default;
        return false;
    }

    internal static bool IsList(TypeKey type)
    {
        if (!WellKnownBclMembers.IsBclCollection(type))
        {
            return false;
        }

        var name = type.Name;
        var plus = name.LastIndexOf('+');
        if (plus >= 0)
        {
            name = name[(plus + 1)..];
        }

        var tick = name.IndexOf('`');
        if (tick > 0)
        {
            name = name[..tick];
        }

        var open = name.IndexOf('<');
        if (open > 0)
        {
            name = name[..open];
        }

        return name == "List";
    }

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);
}
