using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record IdentityCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「局部 = 形参/另一个局部」这种纯拷贝收回去。
///
/// 装箱、调用约定、状态机抄写都会留下 <c>T x = param;</c>，使用点却在另一个块，
/// 前向代入要求紧邻所以收不掉。汇合点两侧各抄一份同一个源时，语义 IR 里那个局部
/// 会被赋两次，仍是同一份值——按 SSA 的 φ(s,s)=s 整方法替换，源码里根本没有那次改名。
///
/// 被 lambda 捕获的局部是变量本身（lambda 晚些时候才读，读的是那一刻的值，循环里每轮一份），
/// 不能换成另一个名字；lambda 体（直线或块图）里对外层局部的赋值也算一次赋值。
///
/// 收掉的拷贝目标带着源码里的名字（状态机提升字段 <c>&lt;totalCoins&gt;5__2</c> 折出的 <c>totalCoins</c>）、源只有降层按寄存器起的名时，
/// 名字转给源：两者是同一个值，源码里的变量就叫那个名字（FlagPole 协程以前写成 <c>int count = activeCoins.Count</c>）。
/// 同一个源被抄成几个不同名字的局部时说不清是哪个，不转。
/// </summary>
public static class IdentityCopyFolding
{
    /// <summary>IL2CPP_TRACE_IDCOPY=局部号[,局部号…]：这些局部作拷贝目标时收不收、卡在哪一条。</summary>
    private static readonly HashSet<int>? s_traceCopy = Environment.GetEnvironmentVariable("IL2CPP_TRACE_IDCOPY") is { Length: > 0 } traced
        ? traced.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries).Select(int.Parse).ToHashSet()
        : null;

    public static IdentityCopyFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = DropRedundantSelfNarrowings(method, out var droppedNarrowings);
        var copies = CollectCopies(method, out var names);
        if (copies.Count == 0)
        {
            return new IdentityCopyFoldingResult(method, droppedNarrowings);
        }

        var renames = Renamed(copies, names);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = droppedNarrowings;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } && copies.ContainsKey(local.Id))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                var next = Rewrite(statement, copies, renames);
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

        return folded == 0 && rewritten.Count == 0
            ? new IdentityCopyFoldingResult(method, 0)
            : new IdentityCopyFoldingResult(
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, SemanticExpression> CollectCopies(SemanticMethod method, out Dictionary<int, string?> names)
    {
        names = [];
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        var destinations = new Dictionary<int, TypeConstraint>();
        var captured = new HashSet<int>();
        var assignedInLambdas = new HashSet<int>();
        var assignedParameters = new HashSet<int>();
        var mutation = new Mutations();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                NoteLambdaLocals(statement, captured, assignedInLambdas, assignedParameters);
                mutation.Note(statement);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter assignedParameter })
                {
                    assignedParameters.Add(assignedParameter.Index);
                }

                // 调用把结果写进 sret / invoker 的 ret 缓冲，帧变量恢复把缓冲换成了那颗局部：这次写也是它的一次定义，值是调用的结果，不是拷贝。
                foreach (var call in SemanticExpressionWalk.All(statement))
                {
                    if (StructureReturnLocal(call) is { } written)
                    {
                        if (!assignments.TryGetValue(written.Id, out var writes))
                        {
                            writes = [];
                            assignments[written.Id] = writes;
                            destinations[written.Id] = written.Type;
                            names[written.Id] = written.PreferredName;
                        }

                        writes.Add(call);
                    }
                }
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    continue;
                }

                if (!assignments.TryGetValue(local.Id, out var values))
                {
                    values = [];
                    assignments[local.Id] = values;
                    destinations[local.Id] = local.Type;
                    names[local.Id] = local.PreferredName;
                }

                values.Add(assign.Value);
            }
        }

        var copies = new Dictionary<int, SemanticExpression>();
        SemanticValueStability? stability = null;
        Dictionary<int, SemanticExpression>? definitions = null;
        SemanticDominators? lazyDoms = null;
        HashSet<int>? lazyReachableBlocks = null;
        Dictionary<int, List<(int BlockId, int StmtIdx)>>? lazyDefSites = null;
        Dictionary<int, List<(int BlockId, int StmtIdx)>>? lazyReadSites = null;

        void EnsureDefReadIndex()
        {
            if (lazyDefSites is not null)
            {
                return;
            }

            lazyDefSites = [];
            lazyReadSites = [];
            foreach (var blk in method.Blocks)
            {
                for (var si = 0; si < blk.Statements.Length; si++)
                {
                    var st = blk.Statements[si];
                    SemanticExpression.Local? excludedTarget = null;
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl })
                    {
                        excludedTarget = tl;
                        (lazyDefSites.TryGetValue(tl.Id, out var dList) ? dList : lazyDefSites[tl.Id] = []).Add((blk.Id, si));
                    }

                    foreach (var expr in SemanticExpressionWalk.All(st))
                    {
                        if (StructureReturnLocal(expr) is { } sret)
                        {
                            (lazyDefSites.TryGetValue(sret.Id, out var dList) ? dList : lazyDefSites[sret.Id] = []).Add((blk.Id, si));
                        }

                        if (expr is SemanticExpression.Local loc && !ReferenceEquals(loc, excludedTarget))
                        {
                            (lazyReadSites.TryGetValue(loc.Id, out var rList) ? rList : lazyReadSites[loc.Id] = []).Add((blk.Id, si));
                        }
                        else if (expr is SemanticExpression.Lambda lam)
                        {
                            foreach (var lSt in lam.BodyStatements)
                            {
                                foreach (var lEx in SemanticExpressionWalk.All(lSt))
                                {
                                    if (lEx is SemanticExpression.Local cLoc)
                                    {
                                        (lazyReadSites.TryGetValue(cLoc.Id, out var rList) ? rList : lazyReadSites[cLoc.Id] = []).Add((blk.Id, si));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        Dictionary<int, SemanticBlock>? blockById = null;
        foreach (var (id, values) in assignments)
        {
            // 被捕获的变量只在源是「整个方法里谁都不改的形参 / 引用类型的 this」时才换：它们是方法级变量，
            // 捕获它与捕获一份从不变的拷贝等价；换成别的局部会牵涉那个局部的作用域（循环里每轮一份与否）。
            if (values.Count == 0
                || values[0] is SemanticExpression.Parameter assignedParam && assignedParameters.Contains(assignedParam.Index)
                || captured.Contains(id)
                    && !(values[0] is SemanticExpression.Parameter parameter
                        && (parameter.Index >= 0 || parameter.Type is TypeConstraint.ManagedReference))
                || values[0] is not (SemanticExpression.Parameter or SemanticExpression.Local)
                || values[0] is SemanticExpression.Local self && self.Id == id
                || values.Any(value => !SameIdentity(value, values[0]))
                || IsNarrowingIdentity(destinations[id], values[0].Type))
            {
                continue;
            }

            // 源本身被多次赋值时，拷贝点看到的不一定是同一个值。从未赋值（形参式 live-in）
            // 或只赋一次都可以整方法替换。
            if (values[0] is SemanticExpression.Local source
                && (assignments.GetValueOrDefault(source.Id)?.Count > 1 || assignedInLambdas.Contains(source.Id)))
            {
                continue;
            }

            if (IsSeparateStorage(id, values[0]))
            {
                continue;
            }

            EnsureDefReadIndex();
            if (!AssignmentsJointlyDominateEveryRead(
                    method,
                    id,
                    lazyDefSites!,
                    lazyReadSites!,
                    ref blockById,
                    ref lazyDoms,
                    ref lazyReachableBlocks))
            {
                continue;
            }

            // ref/out/in 形参或 ref 局部（即使底层类型是基元 int/float 等）可能被别名写（另一 ref 形参、*ptr、或调用）改写；
            // 若从拷贝到使用之间源可能被间接改写，绝不能折回直接读源！
            if (IsExternallyAliasedByRef(values[0])
                && !SourceUnchangedAtEveryUse(method, id, values[0], stability ??= new SemanticValueStability(method)))
            {
                continue;
            }

            copies[id] = values[0];
        }

        if (s_traceCopy is { } tracedCopy)
        {
            foreach (var (id, values) in assignments.Where(pair => tracedCopy.Contains(pair.Key)))
            {
                Console.Error.WriteLine(
                    $"[idcopy] {id}: 赋值 {values.Count} 次 首值 {(values.Count > 0 ? SemanticDump.Expression(values[0]) : "-")} 收={copies.ContainsKey(id)}"
                    + (values.Count > 0 && values[0] is SemanticExpression.Local tracedSource
                        ? $" 源赋值 {assignments.GetValueOrDefault(tracedSource.Id)?.Count ?? 0} 次 分开存储={IsSeparateStorage(id, values[0])}"
                        : string.Empty));
            }
        }

        // 拷贝链 `b = a; c = b`：每一环各自成立不等于首尾成立。a 在 c 的使用点之前被就地改写过（a 是调用的返回临时，循环里它那格帧
        // 被复用成别的溢出——AnyRPG CharacterSaveManager.LoadSlotData 的 `List<long>.Enumerator`），c 换成 a 读到的就是改写之后的：
        // 枚举器的 `_list` 成了循环变量，foreach 也认不出来。按落到的根再查一遍，首尾不成立的那颗拷贝留着（它的定义照常换成根）。
        while (copies.Count > 0)
        {
            var resolved = Resolve(copies, out var cyclic);
            if (cyclic.Count > 0)
            {
                foreach (var id in cyclic)
                {
                    copies.Remove(id);
                }

                continue;
            }

            var broken = resolved
                .Where(pair => !SameIdentity(pair.Value, copies[pair.Key]) && IsSeparateStorage(pair.Key, pair.Value))
                .Select(pair => pair.Key)
                .ToList();
            if (broken.Count == 0)
            {
                return resolved;
            }

            foreach (var id in broken)
            {
                copies.Remove(id);
            }
        }

        return copies;

        // 值类型的拷贝是另一块存储：`t = v; t.z = …` 之后 v 仍是旧值。
        // 基元/引用类型被直接取地址、按 ref/out 传参或作 sret 目标时（`int b = x; TryParse(s, out b);`、`Interlocked.Exchange(ref b, null)`），
        // 拷贝同样是独立存储，绝不能与源合并以免篡改源变量。
        bool IsSeparateStorage(int id, SemanticExpression source)
        {
            var isValue = destinations[id] is TypeConstraint.ManagedValue || source.Type is TypeConstraint.ManagedValue;
            var copyMutated = mutation.DirectLocals.Contains(id) || (isValue && mutation.Locals.Contains(id));
            var sourceMutated = mutation.IsDirectlyMutated(source) || (isValue && mutation.IsMutated(source));
            if (!copyMutated && !sourceMutated)
            {
                return false;
            }

            // 拷贝被就地改写且源是外部可见存储（结构体 this、ref/out/in 形参、ref 局部）：
            // 即使源在本方法里只出现过这一次（copy = this; copy.x = 1; return copy;），也绝不能合并，否则会篡改调用方变量！
            if (copyMutated && (IsExternallyVisibleStorage(source)
                || destinations[id] is TypeConstraint.NativePointer { Pointee: not null } pointer
                    && !TypeConstraintShape.Same(pointer, source.Type)))
            {
                return true;
            }

            // A single textual read of the source may execute again after
            // a write through the copy on a loop back edge.
            return (copyMutated || mutation.Occurrences(source) != 1)
                && (captured.Contains(id)
                    || (copyMutated
                        // 改写的是拷贝、源没被改写：从拷贝第一次被改写起源再没出现过，合成一个变量也不改语义。
                        ? sourceMutated
                            || !SourceIsDeadOnceTheCopyIsWritten(method, id, source, isValue, definitions ??= SemanticDefinitions.Collect(method))
                        : !SourceUnchangedAtEveryUse(method, id, source, stability ??= new SemanticValueStability(method))));
        }

        static bool IsExternallyVisibleStorage(SemanticExpression source) =>
            source is SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedValue }
            || IsExternallyAliasedByRef(source);

        static bool IsExternallyAliasedByRef(SemanticExpression source) =>
            source is SemanticExpression.Parameter parameter && ByRefParameterAccessFolding.IsByRef(parameter)
            || source is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef };
    }

    private static bool AssignmentsJointlyDominateEveryRead(
        SemanticMethod method,
        int targetLocalId,
        Dictionary<int, List<(int BlockId, int StmtIdx)>> defSitesByLocal,
        Dictionary<int, List<(int BlockId, int StmtIdx)>> readSitesByLocal,
        ref Dictionary<int, SemanticBlock>? blockById,
        ref SemanticDominators? lazyDoms,
        ref HashSet<int>? lazyReachableBlocks)
    {
        if (method.Blocks.Count == 0 || !readSitesByLocal.TryGetValue(targetLocalId, out var reads) || reads.Count == 0)
        {
            return true;
        }

        if (!defSitesByLocal.TryGetValue(targetLocalId, out var defs) || defs.Count == 0)
        {
            return false;
        }

        if (method.Blocks.Count == 1)
        {
            var firstDefIdx = defs[0].StmtIdx;
            for (var r = 0; r < reads.Count; r++)
            {
                if (reads[r].StmtIdx <= firstDefIdx)
                {
                    return false;
                }
            }

            return true;
        }

        blockById ??= method.Blocks.ToDictionary(b => b.Id);
        if (lazyReachableBlocks is null)
        {
            lazyReachableBlocks = [];
            var entry = blockById.ContainsKey(method.EntryBlockId) ? method.EntryBlockId : method.Blocks[0].Id;
            var q = new Queue<int>();
            if (lazyReachableBlocks.Add(entry))
            {
                q.Enqueue(entry);
            }

            while (q.Count > 0)
            {
                var bid = q.Dequeue();
                if (!blockById.TryGetValue(bid, out var b))
                {
                    continue;
                }

                foreach (var succ in SemanticReachability.Successors(b))
                {
                    if (lazyReachableBlocks.Add(succ))
                    {
                        q.Enqueue(succ);
                    }
                }
            }
        }

        // Fast O(|reads(id)|) path for single-assignment locals (>99% of candidates):
        if (defs.Count == 1)
        {
            var (defBlock, defIdx) = defs[0];
            if (!lazyReachableBlocks.Contains(defBlock))
            {
                var reachableSet = lazyReachableBlocks;
                return reads.All(r => !reachableSet.Contains(r.BlockId));
            }

            lazyDoms ??= SemanticDominators.Compute(method);
            for (var r = 0; r < reads.Count; r++)
            {
                var (readBlock, readIdx) = reads[r];
                if (!lazyReachableBlocks.Contains(readBlock))
                {
                    continue;
                }

                if (readBlock == defBlock)
                {
                    if (readIdx <= defIdx)
                    {
                        return false;
                    }
                }
                else if (!lazyDoms.Dominates(defBlock, readBlock))
                {
                    return false;
                }
            }

            return true;
        }

        // Multi-assignment φ(s, s) = s path using pre-indexed O(1) per-block first-def / first-read tables:
        var firstDefInBlock = new Dictionary<int, int>(defs.Count);
        foreach (var (bId, sIdx) in defs)
        {
            if (!firstDefInBlock.TryGetValue(bId, out var prev) || sIdx < prev)
            {
                firstDefInBlock[bId] = sIdx;
            }
        }

        var firstReadInBlock = new Dictionary<int, int>(reads.Count);
        foreach (var (bId, sIdx) in reads)
        {
            if (!firstReadInBlock.TryGetValue(bId, out var prev) || sIdx < prev)
            {
                firstReadInBlock[bId] = sIdx;
            }
        }

        var entryId = blockById.ContainsKey(method.EntryBlockId) ? method.EntryBlockId : method.Blocks[0].Id;
        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        if (visited.Add(entryId))
        {
            queue.Enqueue(entryId);
        }

        while (queue.Count > 0)
        {
            var curId = queue.Dequeue();
            if (!blockById.TryGetValue(curId, out var blk))
            {
                continue;
            }

            var hasDef = firstDefInBlock.TryGetValue(curId, out var dIdx);
            var hasRead = firstReadInBlock.TryGetValue(curId, out var rIdx);
            if (hasRead && (!hasDef || rIdx <= dIdx))
            {
                return false;
            }

            if (hasDef)
            {
                continue;
            }

            foreach (var succ in SemanticReachability.Successors(blk))
            {
                if (visited.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }
        }

        return true;
    }

    private static SemanticExpression.Local? StructureReturnLocal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call { StructureReturn: SemanticExpression.Local local } => local,
            SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local local } => local,
            _ => null
        };

    /// <summary>
    /// 拷贝 <paramref name="copy"/> 的每个使用点上，源 <paramref name="source"/> 都还是到达这里的那次拷贝时的值：
    /// 从拷贝到使用（连使用的那一句在内——同一句里先把源交出去再读拷贝，换成源就读到了改写之后的）源没有被赋值、就地改写或按引用交出。
    /// </summary>
    private static bool SourceUnchangedAtEveryUse(SemanticMethod method, int copy, SemanticExpression source, SemanticValueStability stability)
    {
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var target = statement is SemanticStatement.Assign assign ? assign.Target : null;
                if (SemanticExpressionWalk.All(statement).Any(expression =>
                        expression is SemanticExpression.Local local && local.Id == copy && !ReferenceEquals(expression, target))
                    && !stability.IsUnchangedSinceAssigned(copy, source, block.Id, index + 1))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 拷贝 <paramref name="copy"/> 被就地改写、源 <paramref name="source"/> 没有：从拷贝第一次被改写起，源再没出现过（改写点之后可达的
    /// 语句里没有源）。两块存储从那以后只剩拷贝有人用，合成一个变量不改语义——按值进来的形参落进帧里的那一份就是这样
    /// （g4 DOSpiral：<c>Vector3? axis</c> 的帧拷贝上打 <c>.ctor</c>，之前读的是形参、之后用的都是拷贝，源码就是 <c>axis = Vector3.forward</c>）。
    /// 改写那一句自己读源不算（实参先求值）；方法里有 lambda 时不认（它什么时候读说不清）。
    /// 写进拷贝的值是先前从源上取下来的一截、搁在别的局部里带过来的，也不认：寄存器里一颗打包的值分几截落进帧槽
    /// （<c>t = v; t.y = v &gt;&gt; 16; t.z = v &gt;&gt; 32</c>，sa AreaChangeDetector.CheckArea 装箱前的那份 AreaIndex），后面几截就是源自己的分量，
    /// 是同一次拷贝的尾巴，等分量认出来自然被当成多余的删掉、拷贝也就没被改写过；现在就合成一个变量，
    /// 它们成了「源的字段 = 早先从源上取的值」，认不回去，输出里多出 <c>areaIndex.z = (short)z</c> 和逐分量的 <c>new AreaIndex(…)</c>。
    /// </summary>
    private static bool SourceIsDeadOnceTheCopyIsWritten(
        SemanticMethod method,
        int copy,
        SemanticExpression source,
        bool isValue,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var writes = new List<(int Block, int Index)>();
        var reads = new List<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                // 只有 lambda 体确实引用（捕获/读取/改写）了 copy 或 source 时，才无法确定它何时读 source；
                // 与 copy/source 无关的 lambda 不应阻止拷贝折叠（如 SanAndreas WorldSystem<T>.GetNewAreas）。
                if (SemanticExpressionWalk.All(statement)
                    .OfType<SemanticExpression.Lambda>()
                    .Any(lambda => LambdaTouches(lambda, copy, source)))
                {
                    return false;
                }

                var noted = new Mutations();
                noted.Note(statement);
                if (noted.DirectLocals.Contains(copy) || (isValue && noted.Locals.Contains(copy)))
                {
                    if (isValue && CarriesSourceValue(statement, copy, source, definitions))
                    {
                        return false;
                    }

                    writes.Add((block.Id, index));
                }

                if (noted.Occurrences(source) > 0)
                {
                    reads.Add((block.Id, index));
                }
            }
        }

        var reachable = new HashSet<int>();
        var pending = new Stack<int>(writes.SelectMany(write => SemanticReachability.Successors(blocks[write.Block])));
        while (pending.TryPop(out var id))
        {
            if (reachable.Add(id) && blocks.TryGetValue(id, out var next))
            {
                foreach (var successor in SemanticReachability.Successors(next))
                {
                    pending.Push(successor);
                }
            }
        }

        return !reads.Any(read =>
            reachable.Contains(read.Block)
            || writes.Any(write => write.Block == read.Block && read.Index > write.Index));
    }

    /// <summary>
    /// 这一句是同一次拷贝的尾巴：往拷贝里写（字段写 / store）的值是 <paramref name="source"/> 自己的一截，早先取下来搁在局部里带到这里——
    /// 一颗打包的值分几截落进帧槽时后面几截就是这样。一截是源的字段（写的是拷贝的字段时要是同一个字段），或对源移位 / 掩码 / 改宽取出来的那几位，
    /// 中间再隔着局部也算。别的都不是尾巴：从源上经调用或算术算出来的值是新值（<c>t = p; …; t.x = Lerp(p, q, a).z / m</c>——
    /// g2 Slingshot.OnEarlyFixedUpdate 里那是别的变量借了这一格，当成尾巴的话拷贝并不回源，按分量拼起来的 <c>.normalized</c> 也就认不出来）；
    /// 带过来的一截只是拷贝上一次调用的实参（<c>pos = p.position; t = p; t.type = Broken; t.SetTangent2Position(pos)</c>，
    /// g3 SplineParser.CreateBroken——源码里就是一个变量）；写到别的字段上（<c>t.x = y</c>）是真的改写。
    /// </summary>
    private static bool CarriesSourceValue(
        SemanticStatement statement,
        int copy,
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var (written, into) = statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var owner } } field, Value: var value }
                when owner == copy => (value, field.Key),
            SemanticStatement.Assign { Target: SemanticExpression.Field, Value: var value } => (value, null),
            SemanticStatement.StoreIntrinsic { Arguments: [var value, ..] } => (value, null),
            _ => ((SemanticExpression?)null, (FieldKey?)null)
        };
        return written is not null && IsPieceOf(written, source, into, definitions, [copy], carried: false);
    }

    /// <summary>
    /// <paramref name="value"/> 是 <paramref name="source"/> 的一截；<paramref name="carried"/> 表示走到这里已经隔过局部（直接读源的不算带过来的）。
    /// <paramref name="into"/> 是写进去的那个字段：直接取源的字段时要是它。
    /// </summary>
    private static bool IsPieceOf(
        SemanticExpression value,
        SemanticExpression source,
        FieldKey? into,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> seen,
        bool carried) =>
        SameIdentity(value, source)
            ? carried
            : value switch
            {
                SemanticExpression.Local local =>
                    seen.Add(local.Id)
                    && definitions.TryGetValue(local.Id, out var defined)
                    && IsPieceOf(defined, source, into, definitions, seen, carried: true),
                SemanticExpression.Field { Receiver: { } receiver } field =>
                    (into is null || FieldKey.TokenCompatibleEquals(field.Key, into.Value) || !SameIdentity(receiver, source))
                    && IsPieceOf(receiver, source, into, definitions, seen, carried),
                SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "truncate" or "cast" or "int_convert" or "uint_convert" or "copy", Operand: var operand } =>
                    IsPieceOf(operand, source, into, definitions, seen, carried),
                SemanticExpression.Binary { Operator: ">>" or ">>u" or "&", Left: var left, Right: SemanticExpression.Constant } =>
                    IsPieceOf(left, source, into, definitions, seen, carried),
                _ => false
            };

    /// <summary>
    /// 就地改写过的局部 / 形参（字段写、store 的宿主、签名写明按引用交给调用的局部、作接收者调实例方法的值类型），
    /// 以及各自在赋值目标之外出现的次数。
    /// </summary>
    private sealed class Mutations
    {
        public HashSet<int> Locals { get; } = [];

        public HashSet<int> Parameters { get; } = [];

        /// <summary>局部/形参自身的存储被直接取地址、按 ref/out 传入或作 sret 目标（适用于所有类型，含基元与引用类型）。</summary>
        public HashSet<int> DirectLocals { get; } = [];

        public HashSet<int> DirectParameters { get; } = [];

        public Dictionary<int, int> LocalOccurrences { get; } = [];

        public Dictionary<int, int> ParameterOccurrences { get; } = [];

        public bool IsMutated(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => Locals.Contains(local.Id),
            SemanticExpression.Parameter parameter => Parameters.Contains(parameter.Index),
            _ => false
        };

        public bool IsDirectlyMutated(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => DirectLocals.Contains(local.Id),
            SemanticExpression.Parameter parameter => DirectParameters.Contains(parameter.Index),
            _ => false
        };

        public int Occurrences(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => LocalOccurrences.GetValueOrDefault(local.Id),
            SemanticExpression.Parameter parameter => ParameterOccurrences.GetValueOrDefault(parameter.Index),
            _ => 0
        };

        private static bool IsKnownReadOnlyValueQuery(SemanticExpression.Call call)
        {
            var name = call.Method?.Name ?? call.DisplayName;
            return name.StartsWith("get_", StringComparison.Ordinal)
                || name is "GetValueOrDefault" or "Equals" or "GetHashCode" or "ToString" or "CompareTo" or "GetType" or "GetTypeCode";
        }

        public void Note(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Field field }:
                    Mark(Root(field));
                    break;
                case SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store:
                    // store.unknown(v, base, off) 基址在 [1]；双值 stp store.compound(v1, v2, base, off) 基址在 [2]。
                    Mark(Root(store.Arguments[1]));
                    if (store.Name == "store.compound" && store.Arguments.Length >= 3)
                    {
                        Mark(Root(store.Arguments[2]));
                    }

                    break;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is SemanticExpression.Local or SemanticExpression.Parameter)
                        {
                            MarkDirect(call.StructureReturn);
                        }

                        // 按引用交出去的局部（`Foo(ref v)`）或字段（`Foo(ref v.x)`）由被调方就地改写。
                        for (var index = 0; !call.ParameterTypes.IsDefault && index < call.Arguments.Length && index < call.ParameterTypes.Length; index++)
                        {
                            if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                            {
                                var argument = call.Arguments[index];
                                if (argument is SemanticExpression.Local or SemanticExpression.Parameter)
                                {
                                    MarkDirect(argument);
                                }

                                Mark(Root(argument));
                            }
                        }

                        // 值类型作接收者的实例调用拿走的是它的地址，被调方可以就地改它（含返回值的 `e.MoveNext()` / `Try*` / `Next()`）；
                        // 仅排除明确只读查询（InlinedAccessor.Getter / get_* / GetValueOrDefault / HasValue / Equals / GetHashCode / ToString / CompareTo）。
                        if (call is { InlinedAccessor: not InlinedAccessorKind.Getter, Receiver: { Type: TypeConstraint.ManagedValue } receiver })
                        {
                            var isStandalone = statement is SemanticStatement.Expression { Value: var discarded } && ReferenceEquals(discarded, call);
                            if (isStandalone || !IsKnownReadOnlyValueQuery(call))
                            {
                                Mark(Root(receiver));
                            }
                        }

                        break;
                    case SemanticExpression.NewObject newObj:
                        for (var index = 0; !newObj.ParameterTypes.IsDefault && index < newObj.Arguments.Length && index < newObj.ParameterTypes.Length; index++)
                        {
                            if (newObj.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                            {
                                var argument = newObj.Arguments[index];
                                if (argument is SemanticExpression.Local or SemanticExpression.Parameter)
                                {
                                    MarkDirect(argument);
                                }

                                Mark(Root(argument));
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local or SemanticExpression.Parameter } intrinsic:
                        MarkDirect(intrinsic.StructureReturn);
                        break;
                    case SemanticExpression.AddressOf addressOf:
                        if (addressOf.Target is SemanticExpression.Local or SemanticExpression.Parameter)
                        {
                            MarkDirect(addressOf.Target);
                        }

                        Mark(Root(addressOf.Target));
                        break;
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: var operand }:
                        if (operand is SemanticExpression.Local or SemanticExpression.Parameter)
                        {
                            MarkDirect(operand);
                        }

                        Mark(Root(operand));
                        break;
                }
            }

            var target = statement is SemanticStatement.Assign assign ? assign.Target : null;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (ReferenceEquals(expression, target))
                {
                    continue;
                }

                switch (expression)
                {
                    case SemanticExpression.Local local:
                        LocalOccurrences[local.Id] = LocalOccurrences.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.Parameter parameter:
                        ParameterOccurrences[parameter.Index] = ParameterOccurrences.GetValueOrDefault(parameter.Index) + 1;
                        break;
                }
            }
        }

        private void MarkDirect(SemanticExpression? root)
        {
            switch (root)
            {
                case SemanticExpression.Local local:
                    DirectLocals.Add(local.Id);
                    Locals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter parameter:
                    DirectParameters.Add(parameter.Index);
                    Parameters.Add(parameter.Index);
                    break;
            }
        }

        private void Mark(SemanticExpression? root)
        {
            switch (root)
            {
                case SemanticExpression.Local local:
                    Locals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter parameter:
                    Parameters.Add(parameter.Index);
                    break;
            }
        }

        private static SemanticExpression? Root(SemanticExpression expression)
        {
            var current = expression;
            while (current is SemanticExpression.Field { Receiver: { } receiver })
            {
                current = receiver;
            }

            return current;
        }
    }

    /// <summary>
    /// 源是只有寄存器名的局部、收掉的拷贝目标里恰有一个源码名时，源（它的定义、别的读、换进来的那些位置）改叫那个名字：
    /// 源局部编号 → 新名字。
    /// </summary>
    private static Dictionary<int, string> Renamed(
        IReadOnlyDictionary<int, SemanticExpression> copies,
        IReadOnlyDictionary<int, string?> names) =>
        copies
            .Where(pair => pair.Value is SemanticExpression.Local source && IsRegisterName(source.PreferredName)
                && !IsRegisterName(names.GetValueOrDefault(pair.Key)))
            .GroupBy(pair => ((SemanticExpression.Local)pair.Value).Id)
            .Select(group => (Source: group.Key, Names: group.Select(pair => names[pair.Key]!).Distinct(StringComparer.Ordinal).ToList()))
            .Where(item => item.Names.Count == 1)
            .ToDictionary(item => item.Source, item => item.Names[0]);

    /// <summary>寄存器名，或降层起的名（<c>x1</c>、<c>w8</c>、<c>v0</c>、<c>sp</c> 或目标 ABI 寄存器），或者没有名字：不是源码里的名字。</summary>
    internal static bool IsRegisterName(string? name, TargetAbiDescriptor? abi = null) =>
        string.IsNullOrEmpty(name)
        || (abi is not null && abi.TryClassifyRegister(name, out _))
        || name is "sp" or "wsp" or "fp" or "lr" or "xzr" or "wzr"
        || name.Length >= 2 && name[0] is 'x' or 'w' or 'v' or 'd' or 's' or 'q' or 'h' or 'b' && name.Skip(1).All(char.IsDigit);

    /// <summary>
    /// 寄存器名，或降层 / 结构化自己起的占位名：φ 边拷贝的临时量（<c>phi_tmp_N</c>）、宽读的令牌（<c>load_result</c>）、
    /// 栈槽（<c>stack:sp:-96:8</c>）、回退结构化的分派变量（<c>__switch_N</c>）。都说明不了值是什么，不当名字用。
    /// </summary>
    internal static bool IsPlaceholderName(string? name) =>
        IsRegisterName(name)
        || name!.StartsWith("phi_tmp_", StringComparison.Ordinal)
        || name.StartsWith("load_result", StringComparison.Ordinal)
        || name.StartsWith("stack:", StringComparison.Ordinal)
        || name.StartsWith("__switch_", StringComparison.Ordinal)
        || name.Contains("Il2CppFullySharedGeneric", StringComparison.OrdinalIgnoreCase)
        || name.Equals("__Canon", StringComparison.OrdinalIgnoreCase);

    /// <summary>语句里各个 lambda 体（含嵌套）读写到的局部，以及其中被赋值的局部 / 形参。</summary>
    private static bool LambdaTouches(
        SemanticExpression.Lambda lambda,
        int copy,
        SemanticExpression source)
    {
        foreach (var inner in lambda.BodyStatements)
        {
            foreach (var expr in SemanticExpressionWalk.Evaluated(inner))
            {
                if (expr is SemanticExpression.Lambda nested)
                {
                    if (LambdaTouches(nested, copy, source))
                    {
                        return true;
                    }

                    continue;
                }

                if (expr is SemanticExpression.Local local
                    && (local.Id == copy || (source is SemanticExpression.Local srcLocal && local.Id == srcLocal.Id)))
                {
                    return true;
                }

                if (source is SemanticExpression.Parameter srcParam
                    && expr is SemanticExpression.Parameter p
                    && p.Index == srcParam.Index
                    && string.Equals(p.Name, srcParam.Name, StringComparison.Ordinal)
                    && !lambda.Parameters.Any(own => own.Index == p.Index && string.Equals(own.Name, p.Name, StringComparison.Ordinal)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static void NoteLambdaLocals(
        SemanticStatement statement,
        HashSet<int> captured,
        HashSet<int> assigned,
        HashSet<int> assignedParameters)
    {
        foreach (var lambda in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
        {
            foreach (var inner in lambda.BodyStatements)
            {
                if (inner is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    assigned.Add(target.Id);
                }

                // lambda 自己的形参在外层没有意义（编号另起），只记外层形参被 lambda 改写的情形不可分辨，一律当被改过。
                if (inner is SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter })
                {
                    assignedParameters.Add(parameter.Index);
                }

                foreach (var local in SemanticExpressionWalk.All(inner).OfType<SemanticExpression.Local>())
                {
                    captured.Add(local.Id);
                }
            }
        }
    }

    /// <summary>
    /// <c>ViewBase x = object</c> 经常是毁掉 x0 之后没抬上来的虚调用，不是源码里的改名；
    /// 值类型与引用类型（如状态机 <c>this</c> 寄存器局部被复用存放 <c>DateTime</c> 标量）值域不相交，绝不能跨种类做恒等拷贝合并。
    /// </summary>
    private static bool IsNarrowingIdentity(TypeConstraint destination, TypeConstraint source)
    {
        if ((destination is TypeConstraint.ManagedValue && source is TypeConstraint.ManagedReference)
            || (destination is TypeConstraint.ManagedReference && source is TypeConstraint.ManagedValue))
        {
            return true;
        }

        var dest = TypeKeyOf(destination);
        var src = TypeKeyOf(source);
        return dest is { } left
            && src is { } right
            && !TypeKey.SameDefinition(left, right)
            && IsSystemObject(right)
            && !IsSystemObject(left);
    }

    private static bool IsSystemObject(TypeKey type) =>
        type.Name is "Object" && type.Namespace is "System";

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        _ => null
    };

    private static bool SameIdentity(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            _ => false
        };

    private static Dictionary<int, SemanticExpression> Resolve(
        Dictionary<int, SemanticExpression> copies,
        out HashSet<int> cyclic)
    {
        var resolved = new Dictionary<int, SemanticExpression>();
        cyclic = [];
        foreach (var id in copies.Keys)
        {
            var current = copies[id];
            var path = new List<int> { id };
            var seen = new HashSet<int> { id };
            while (current is SemanticExpression.Local local
                && copies.TryGetValue(local.Id, out var next))
            {
                if (!seen.Add(local.Id))
                {
                    // 互抄环（a = b; b = a）：环上所有局部都没有环外根，删掉定义会把它们全部变成未定义局部。
                    var cycleStart = path.IndexOf(local.Id);
                    for (var index = cycleStart; index < path.Count; index++)
                    {
                        cyclic.Add(path[index]);
                    }

                    break;
                }

                path.Add(local.Id);
                current = next;
            }

            resolved[id] = current;
        }

        return resolved;
    }

    /// <summary>
    /// 把被收掉的拷贝目标换成源。拷贝源只会是形参或局部，换进赋值目标后仍是左值；
    /// 子表达式种类（sret、数组第二下标、间接跳转目标、lambda 块图……）交给通用改写，不漏。
    /// </summary>
    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> copies,
        IReadOnlyDictionary<int, string> renames) =>
        SemanticExpressionWalk.All(statement).Any(expression =>
            expression is SemanticExpression.Local local && (copies.ContainsKey(local.Id) || renames.ContainsKey(local.Id)))
            ? SemanticExpressionMap.Map(
                statement,
                expression => Renamed(
                    expression is SemanticExpression.Local local && copies.TryGetValue(local.Id, out var replacement)
                        ? replacement
                        : expression,
                    renames))
            : statement;

    private static SemanticExpression Renamed(SemanticExpression expression, IReadOnlyDictionary<int, string> renames) =>
        expression is SemanticExpression.Local local && renames.TryGetValue(local.Id, out var name)
            ? local with { PreferredName = name }
            : expression;

    /// <summary>
    /// 需求位等价的冗余自窄化消除（Demanded-Bits Congruence）：
    /// 当局部 <c>L</c> 除了真实定义外还存在纯自窄化赋值（<c>L = truncate(L)</c> 或 <c>L = L &amp; mask</c>，保留掩码 <c>M</c>），
    /// 且全方法内对 <c>L</c> 的每一次读取都在需求位掩码 <c>D</c>（<c>(D &amp; ~M) == 0</c>）下进行时，
    /// 该自窄化赋值是位等价空操作；删除它后可使单定义局部（如栈槽转发拆出的 <c>Nullable&lt;T&gt;</c> 标志位）恢复 SSA 身份。
    /// </summary>
    private static SemanticMethod DropRedundantSelfNarrowings(SemanticMethod method, out int dropped)
    {
        dropped = 0;
        var selfMask = new Dictionary<int, ulong>();
        var selfDefs = new HashSet<(int BlockId, int Index)>();
        var hasNonSelfDef = new HashSet<int>();
        var disqualified = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                foreach (var lambda in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
                {
                    foreach (var inner in lambda.BodyStatements)
                    {
                        foreach (var loc in SemanticExpressionWalk.All(inner).OfType<SemanticExpression.Local>())
                        {
                            disqualified.Add(loc.Id);
                        }
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(statement))
                {
                    if (StructureReturnLocal(expr) is { } sret)
                    {
                        disqualified.Add(sret.Id);
                    }
                    else if (expr is SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: SemanticExpression.Local byrefLoc })
                    {
                        disqualified.Add(byrefLoc.Id);
                    }
                    else if (expr is SemanticExpression.AddressOf { Target: var addrTarget })
                    {
                        foreach (var loc in SemanticExpressionWalk.All(addrTarget).OfType<SemanticExpression.Local>())
                        {
                            disqualified.Add(loc.Id);
                        }
                    }
                    else if (expr is SemanticExpression.Call call && !call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && call.Arguments[i] is SemanticExpression.Local byRefArg)
                            {
                                disqualified.Add(byRefArg.Id);
                            }
                        }
                    }
                    else if (expr is SemanticExpression.NewObject newObj && !newObj.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < newObj.Arguments.Length && i < newObj.ParameterTypes.Length; i++)
                        {
                            if (newObj.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && newObj.Arguments[i] is SemanticExpression.Local byRefArg)
                            {
                                disqualified.Add(byRefArg.Id);
                            }
                        }
                    }
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (TrySelfNarrowMask(assign.Value, target.Id, out var mask))
                    {
                        selfDefs.Add((block.Id, index));
                        selfMask[target.Id] = selfMask.TryGetValue(target.Id, out var existing)
                            ? existing & mask
                            : mask;
                    }
                    else
                    {
                        hasNonSelfDef.Add(target.Id);
                    }
                }
                else if (statement is SemanticStatement.Assign { Target: var otherTarget })
                {
                    foreach (var loc in SemanticExpressionWalk.All(otherTarget).OfType<SemanticExpression.Local>())
                    {
                        disqualified.Add(loc.Id);
                    }
                }
            }
        }

        var candidates = new Dictionary<int, ulong>();
        foreach (var (id, mask) in selfMask)
        {
            if (mask != 0 && hasNonSelfDef.Contains(id) && !disqualified.Contains(id))
            {
                candidates[id] = mask;
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        void CheckExpr(SemanticExpression expression, ulong demanded)
        {
            if (candidates.Count == 0)
            {
                return;
            }

            switch (expression)
            {
                case SemanticExpression.Local loc:
                    if (candidates.TryGetValue(loc.Id, out var allowed) && (demanded & ~allowed) != 0)
                    {
                        candidates.Remove(loc.Id);
                    }

                    return;

                case SemanticExpression.Unary { Operator: "truncate" or "zero_extend", Operand: var op } narrow
                    when narrow.Type is TypeConstraint.Integer { Width: >= 1 and <= 63 } intType:
                {
                    var widthMask = intType.Width == 64 ? ulong.MaxValue : (1UL << intType.Width) - 1UL;
                    CheckExpr(op, demanded & widthMask);
                    return;
                }

                case SemanticExpression.Unary { Operator: "truncate", Operand: var op }:
                    // 未标注宽度的 truncate 仍可能被外层 & mask 限位（如 `truncate(x) & 255`），透传外层 demanded。
                    CheckExpr(op, demanded);
                    return;

                case SemanticExpression.Binary { Operator: "&" } andExpr:
                {
                    if (SemanticConstants.TryInt64(andExpr.Right, out var rightMask))
                    {
                        CheckExpr(andExpr.Left, demanded & unchecked((ulong)rightMask));
                        CheckExpr(andExpr.Right, ulong.MaxValue);
                        return;
                    }

                    if (SemanticConstants.TryInt64(andExpr.Left, out var leftMask))
                    {
                        CheckExpr(andExpr.Left, ulong.MaxValue);
                        CheckExpr(andExpr.Right, demanded & unchecked((ulong)leftMask));
                        return;
                    }

                    CheckExpr(andExpr.Left, ulong.MaxValue);
                    CheckExpr(andExpr.Right, ulong.MaxValue);
                    return;
                }

                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        CheckExpr(child, ulong.MaxValue);
                    }

                    return;
            }
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (candidates.Count == 0)
                {
                    return method;
                }

                var statement = block.Statements[index];
                if (selfDefs.Contains((block.Id, index))
                    && statement is SemanticStatement.Assign { Target: SemanticExpression.Local selfLoc }
                    && candidates.ContainsKey(selfLoc.Id))
                {
                    continue;
                }

                if (statement is SemanticStatement.Assign assign)
                {
                    if (assign.Target is not SemanticExpression.Local)
                    {
                        CheckExpr(assign.Target, ulong.MaxValue);
                    }

                    CheckExpr(assign.Value, ulong.MaxValue);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    CheckExpr(root, ulong.MaxValue);
                }
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (selfDefs.Contains((block.Id, index))
                    && statement is SemanticStatement.Assign { Target: SemanticExpression.Local selfLoc }
                    && candidates.ContainsKey(selfLoc.Id))
                {
                    if (builder is null)
                    {
                        builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                        for (var prev = 0; prev < index; prev++)
                        {
                            builder.Add(block.Statements[prev]);
                        }
                    }

                    dropped++;
                    continue;
                }

                builder?.Add(statement);
            }

            if (builder is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TrySelfNarrowMask(SemanticExpression value, int localId, out ulong mask)
    {
        mask = 0;
        switch (value)
        {
            case SemanticExpression.Unary { Operator: "truncate", Operand: SemanticExpression.Local loc } trunc
                when loc.Id == localId
                    && trunc.Type is TypeConstraint.Integer { Width: >= 1 and <= 32 } intType:
                mask = (1UL << intType.Width) - 1UL;
                return true;

            case SemanticExpression.Binary { Operator: "&", Left: SemanticExpression.Local loc, Right: var r }
                when loc.Id == localId && SemanticConstants.TryInt64(r, out var rBits) && rBits > 0:
                mask = unchecked((ulong)rBits);
                return true;

            case SemanticExpression.Binary { Operator: "&", Right: SemanticExpression.Local loc, Left: var l }
                when loc.Id == localId && SemanticConstants.TryInt64(l, out var lBits) && lBits > 0:
                mask = unchecked((ulong)lBits);
                return true;

            case SemanticExpression.Binary { Operator: "&", Left: SemanticExpression.Unary { Operator: "truncate", Operand: SemanticExpression.Local loc } trunc, Right: var r }
                when loc.Id == localId && SemanticConstants.TryInt64(r, out var rBits) && rBits > 0:
            {
                var tMask = trunc.Type is TypeConstraint.Integer { Width: >= 1 and <= 63 } it ? (1UL << it.Width) - 1UL : ulong.MaxValue;
                mask = tMask & unchecked((ulong)rBits);
                return mask != 0;
            }

            default:
                return false;
        }
    }
}
