using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AllocationCtorFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 IL2CPP 的 <c>newobj</c> 展开折回一次 <c>new T(args)</c>。
///
/// codegen 把 <c>new List&lt;T&gt;(items)</c> 拆成：<c>il2cpp_codegen_object_new(klass)</c>
/// 再对这块内存调 <c>.ctor</c>。helper 地址经常对不上（没有 runtime-facts 时整张
/// helper 表是空的），于是产物里是 <c>call.unknown(metadata.type::T)</c> 加一句被丢掉
/// 或写成占位的 <c>.ctor</c>——读者完全看不出这是一次构造。
///
/// 折叠只靠已经落地的 usage 名：分配的唯一实参是 <c>metadata.type::T</c>，随后对
/// 同一个局部调 <c>metadata.method::T::.ctor</c>（或已经定名的 <c>.ctor</c>）。
/// 对不上就原样保留。
/// </summary>
public static class AllocationCtorFolding
{
    private const string MetadataTypePrefix = "metadata.type:";
    private const string MetadataMethodPrefix = "metadata.method:";

    public static AllocationCtorFoldingResult Apply(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = DistributeTableAllocations(method);
        var merged = SinkMergedAllocations(method, resolver, fields);
        if (merged.Folded > 0)
        {
            var rest = Apply(merged.Method, resolver, fields);
            return rest with { Folded = rest.Folded + merged.Folded };
        }

        var assignments = SingleAssignments(method);
        AddAgreedTypeLiterals(method, assignments);
        var rewritten = method.Blocks.ToDictionary(block => block.Id);
        var folded = 0;
        var removedCtors = new HashSet<(int BlockId, int StatementIndex)>();
        // .ctor 在别的块、且分配结果中途没人碰：把 `new` 下沉到 .ctor 那一句，分配语句删掉。
        // 两处分配汇合到同一个 .ctor（clang 把相同的构造尾巴合并成一段）时，两处都删、
        // 汇合点只留一句 `x = new T(args)`，实参在它真正被算出来的位置读。
        var sunkCtors = new Dictionary<(int BlockId, int StatementIndex), SemanticStatement>();
        var sunkLocals = new Dictionary<int, (int BlockId, int StatementIndex)>();
        var removedAllocations = new HashSet<(int BlockId, int StatementIndex)>();
        // 下沉的 `new` 之前对分配结果的寄存器拷贝：挪到 `new` 后面（按 .ctor 的位置记，原位置删掉）。
        var trailingCopies = new Dictionary<(int BlockId, int StatementIndex), List<SemanticStatement>>();
        var removedCopies = new HashSet<(int BlockId, int StatementIndex)>();
        var successors = method.Blocks.ToDictionary(
            block => block.Id,
            block => SemanticReachability.Successors(block).ToArray());
        // 只在"同一个结果局部有多处分配"时下沉：单处分配仍把 `new` 留在分配点——接口方法组
        // （`instance.OnMove`）的派发钻石夹在分配和 .ctor 之间，方法组折叠认的是分配点上的 NewObject。
        var allocationSites = new Dictionary<int, int>();
        // 各条臂各自分配、再拷进几个局部汇合到同一个 .ctor：整组在 SinkMergedAllocations 里改写。没改成的那种（某条臂的分配还有别的用处……）
        // 不能在这里只折一条臂——那样会删掉共用的 .ctor，别的臂就再没被构造（以前 SVG.ParsePathSegment 就是这样错的）。
        var copiedAllocationSites = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local allocated } candidate
                && TypeOfUnknownNew(candidate.Value, assignments, followLocals: false) is not null)
            {
                allocationSites[allocated.Id] = allocationSites.GetValueOrDefault(allocated.Id) + 1;
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: SemanticExpression.Local } copy
                && TypeOfUnknownNew(copy.Value, assignments, followLocals: true) is not null)
            {
                copiedAllocationSites[copied.Id] = copiedAllocationSites.GetValueOrDefault(copied.Id) + 1;
            }
        }

        foreach (var block in method.Blocks)
        {
            var statements = rewritten[block.Id].Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (TryFoldInlined(statements[index], assignments, resolver, fields) is { } inlined)
                {
                    statements[index] = inlined;
                    changed = true;
                    folded++;
                    continue;
                }

                if (TryFindAllocation(statements[index], method, assignments, resolver) is not { } allocation)
                {
                    continue;
                }

                if (statements[index] is SemanticStatement.Assign { Value: SemanticExpression.Local }
                    && copiedAllocationSites.GetValueOrDefault(allocation.LocalId) > 1)
                {
                    continue;
                }

                if (IsNotConstructible(allocation.Type))
                {
                    continue;
                }

                if (sunkLocals.TryGetValue(allocation.LocalId, out var sunkSite)
                    && !LocalUsedBetween(method, successors, block.Id, index, sunkSite.BlockId, sunkSite.StatementIndex, allocation.LocalId))
                {
                    // 第二处分配，同一个结果局部、同一个 .ctor：`new` 已经在汇合点了。
                    removedAllocations.Add((block.Id, index));
                    folded++;
                    continue;
                }

                if (FindCtor(
                        method,
                        allocation.LocalId,
                        allocation.Type,
                        resolver,
                        assignments,
                        removedCtors,
                        block.Id,
                        index) is { } ctor)
                {
                    // 一次分配、几条路各调一次 .ctor（clang 把 object_new 提到分叉之前：g2 UniversesScreen 的
                    // `yield return new WaitForSeconds(0.25f)` / `(0.5f)` 两路各构造同一块内存）：每一处各写成 `x = new T(args)`，分配删掉。
                    // 以前只折了先找到的那一处，另一处留成 `CallUnknown(".ctor", x, 0.5f)`。
                    if (ctor.BlockId != block.Id
                        && ForkedCtors(method, successors, allocation, ctor, resolver, assignments, removedCtors, block.Id, index) is { } forks)
                    {
                        foreach (var fork in forks)
                        {
                            sunkCtors[(fork.BlockId, fork.StatementIndex)] = Constructed(allocation, fork, assignments, fields);
                            removedCtors.Add((fork.BlockId, fork.StatementIndex));
                        }

                        removedAllocations.Add((block.Id, index));
                        folded += forks.Count;
                        continue;
                    }

                    var constructed = Refine(allocation.Type, ctor.Arguments, assignments);
                    var arguments = ctor.Arguments
                        .Select(argument => UsageOnly(argument, assignments))
                        .ToImmutableArray();
                    var created = new SemanticStatement.Assign(
                        allocation.Target,
                        new SemanticExpression.NewObject(
                            constructed,
                            arguments,
                            CreatedType(constructed, allocation.Evidence, fields),
                            allocation.Evidence,
                            ctor.ParameterTypes),
                        allocation.Evidence);
                    // 实参在分配之后才算出来（委托的方法在分叉里选：`x = object_new; x2 = c ? M1 : 虚表槽; x..ctor(this, x2)`）：`new` 留在分配点就读到定义之前了，
                    // 那几条定义随后被当成死的删掉，实参只剩默认值。这种也要下沉。
                    var assignedBetween = AssignedBetween(method, successors, block.Id, index, ctor.BlockId, ctor.StatementIndex, arguments, assignments);
                    var usedBefore = UsedBeforeCtor(method, successors, block.Id, index, ctor.BlockId, ctor.StatementIndex, allocation.LocalId);
                    if ((ctor.BlockId != block.Id && allocationSites.GetValueOrDefault(allocation.LocalId) > 1 || assignedBetween) && !usedBefore)
                    {
                        sunkCtors[(ctor.BlockId, ctor.StatementIndex)] = created;
                        sunkLocals[allocation.LocalId] = (ctor.BlockId, ctor.StatementIndex);
                        removedAllocations.Add((block.Id, index));
                    }
                    else if (assignedBetween
                        && CopiesBeforeCtor(method, successors, block.Id, index, ctor.BlockId, ctor.StatementIndex, allocation.LocalId) is { } copies)
                    {
                        // 构造前对分配结果只有几句寄存器拷贝（clang 并构造尾巴时 `L = a; R = a` 先于 .ctor，构造拆回各臂后它们仍在 .ctor 前）：
                        // `new` 下沉到 .ctor 处，拷贝挪到它后面——拷的只是那个引用，构造不改它。
                        sunkCtors[(ctor.BlockId, ctor.StatementIndex)] = created;
                        sunkLocals[allocation.LocalId] = (ctor.BlockId, ctor.StatementIndex);
                        removedAllocations.Add((block.Id, index));
                        trailingCopies[(ctor.BlockId, ctor.StatementIndex)] = [.. copies.Select(copy => copy.Statement)];
                        foreach (var copy in copies)
                        {
                            removedCopies.Add((ctor.BlockId, copy.Index));
                        }
                    }
                    else if (assignedBetween)
                    {
                        // 实参在分配之后才算出来、分配结果在 .ctor 之前又有别的用处：`new` 放在分配点就读到了实参的旧值（错码），不折。
                        continue;
                    }
                    else
                    {
                        statements[index] = created;
                        changed = true;
                    }

                    folded++;
                    removedCtors.Add((ctor.BlockId, ctor.StatementIndex));
                    continue;
                }

                // 这次分配出的对象在被读之前就在每条路上被重新赋值了（多次赋值的寄存器局部：别处那次定义的用处不算这一次的）——
                // 没有构造、没有人用的一次分配不是源码里的什么，删掉。写成 `new T()` 是说无参构造跑过（Newtonsoft JValue.Compare：
                // 抛异常的几条臂把 object_new 留在前面一块、构造在后面一块各收成了 `x = new ArgumentException(msg)`，前面那句成了
                // `(ArgumentOutOfRangeException)new ArgumentException()`，运行时转型失败）。
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local deadTarget } deadAssign
                    && TypeOfUnknownNew(deadAssign.Value, assignments, followLocals: false) is not null
                    && OverwrittenBeforeRead(rewritten, successors, block.Id, index, deadTarget.Id))
                {
                    removedAllocations.Add((block.Id, index));
                    folded++;
                    continue;
                }

                if (statements[index] is not SemanticStatement.Assign assign
                    || assign.Value is SemanticExpression.NewObject
                    || TypeOfUnknownNew(assign.Value, assignments, followLocals: false) is null
                    || HasUnresolvedCtorUsage(
                        method,
                        allocation.LocalId,
                        assignments,
                        removedCtors)
                    || allocation.Arguments.Length > 0
                        && LocalUsedAsFloat(method, allocation.LocalId)
                    || !UsedAsObject(method, allocation.LocalId)
                    // T 没有无参实例构造（类不写构造时编译器会补一个无参的；这里没有，说明只有带参的）：这次分配一定经过某个
                    // 带参构造，只是被 clang 内联了。留给反内联按构造体比对（CalleeOutlining.Constructors），不写成编不过的 new T()。
                    || allocation.Arguments.Length == 0
                        && (fields as IConstructorSignatureLookup)?.HasInstanceConstructor(allocation.Type, 0) == false)
                {
                    continue;
                }

                // object_new(klass) 本身就是 new T()。空 .ctor 经常没有独立调用
                // （随后只有字段写），不能因为找不到 .ctor 就把分配留成 call.unknown。
                // 拷贝（x20 = x0）跟过去会变成第二次 new；旁边已有对不上 arity 的
                // MethodInfo .ctor 时也不发明无参构造。
                //
                // 带用户实参却找不到独立 .ctor：可能是内联构造（WaitForSeconds(0.25f)），
                // 也可能是静态方法（Math.Log10(x)）——后者的返回值在 v0 里紧接着做
                // 浮点运算。对象分配的结果是引用，不会拿去 /f。

                var extras = Refine(allocation.Type, allocation.Arguments, assignments);
                statements[index] = new SemanticStatement.Assign(
                    allocation.Target,
                    new SemanticExpression.NewObject(
                        extras,
                        allocation.Arguments,
                        CreatedType(extras, allocation.Evidence, fields),
                        allocation.Evidence),
                    allocation.Evidence);
                changed = true;
                folded++;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (folded != 0)
        {
            var edits = removedCtors
                .Concat(removedAllocations)
                .Concat(removedCopies)
                .Concat(sunkCtors.Keys)
                .Distinct()
                .GroupBy(site => site.BlockId);
            foreach (var group in edits)
            {
                var block = rewritten[group.Key];
                var statements = block.Statements.ToBuilder();
                foreach (var statementIndex in group
                    .Select(site => site.StatementIndex)
                    .Distinct()
                    .OrderByDescending(index => index))
                {
                    if (statementIndex < 0 || statementIndex >= statements.Count)
                    {
                        continue;
                    }

                    if (sunkCtors.TryGetValue((group.Key, statementIndex), out var sunk))
                    {
                        statements[statementIndex] = sunk;
                        if (trailingCopies.TryGetValue((group.Key, statementIndex), out var moved))
                        {
                            statements.InsertRange(statementIndex + 1, moved);
                        }
                    }
                    else
                    {
                        statements.RemoveAt(statementIndex);
                    }
                }

                rewritten[group.Key] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        var stripped = StripMethodInfoChildren(current);
        var stale = DropStaleObjectNewWrites(stripped, fields);
        var leftovers = ReplaceLeftoverObjectNewUses(stale.Method);
        return new AllocationCtorFoldingResult(leftovers.Method, folded + stale.Folded + leftovers.Folded);
    }

    /// <summary>
    /// 各条臂各自分配、再拷进几个局部汇合到一个 .ctor（clang 把相同的构造尾巴并成一段）：SVG.ParsePathSegment 每个 case
    /// <c>a_k = object_new(T); L = a_k; R = a_k</c>，汇合块 <c>L..ctor(实参的 φ); arr[i] = R</c>——R 是留在 callee-saved 寄存器里、
    /// 构造之后还要用的那一份。只折一条臂、或只把 L 换成新对象，R 都还指着没构造过的那块内存（以前就是这样：数组里存的是没构造的对象，
    /// 构造落到了另一个 <c>new</c> 上）。整组改写：各臂的分配和拷贝都删掉，汇合处写 <c>L = new T(args); R = L</c>。
    /// 要求每条臂的分配只被拷进同一组局部、这组局部的每次赋值都是这种拷贝、拷贝之后到 .ctor 之间没人碰它们；对不上就原样留着。
    /// </summary>
    private static (SemanticMethod Method, int Folded) SinkMergedAllocations(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields)
    {
        var assignments = SingleAssignments(method);
        var assignedAt = new Dictionary<int, List<(int Block, int Index, SemanticExpression.Local Target, SemanticExpression Value)>>();
        var readers = new Dictionary<int, List<(int Block, int Index)>>();
        var statementsById = method.Blocks.ToDictionary(block => block.Id, block => block.Statements);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assignedAt.TryGetValue(target.Id, out var assigned))
                    {
                        assignedAt[target.Id] = assigned = [];
                    }

                    assigned.Add((block.Id, index, target, value));
                }

                var counted = new Dictionary<int, int>();
                SemanticSubstitution.CountUses(statement, counted);
                foreach (var (id, count) in counted)
                {
                    if (!readers.TryGetValue(id, out var read))
                    {
                        readers[id] = read = [];
                    }

                    read.AddRange(Enumerable.Repeat((block.Id, index), count));
                }
            }
        }

        var successors = method.Blocks.ToDictionary(block => block.Id, block => SemanticReachability.Successors(block).ToArray());
        var removed = new HashSet<(int Block, int Index)>();
        var replaced = new Dictionary<(int Block, int Index), SemanticStatement[]>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Expression { Value: var value } ctorStatement
                    || !TryMatchCtor(value, assignments, resolver, out var receiver, out var arguments, out var parameterTypes)
                    || receiver is not SemanticExpression.Local constructed
                    || !assignedAt.TryGetValue(constructed.Id, out var arms)
                    || arms.Count < 2
                    || ArmAllocations(arms) is not { } armAllocations
                    || IsNotConstructible(armAllocations.Type)
                    || CtorOwner(value) is { } owner && !TypeKey.SameDefinition(owner, armAllocations.Type)
                    || CopyGroup(armAllocations.Sources) is not { } group
                    || !group.Contains(constructed.Id)
                    || GroupCopies(group, armAllocations.Sources, block.Id, index) is not { } copies)
                {
                    continue;
                }

                foreach (var source in armAllocations.Sources)
                {
                    var (allocationBlock, allocationIndex, _, _) = assignedAt[source][0];
                    removed.Add((allocationBlock, allocationIndex));
                }

                foreach (var copy in copies)
                {
                    removed.Add(copy);
                }

                var refined = Refine(armAllocations.Type, arguments, assignments);
                var created = new SemanticStatement.Assign(
                    constructed,
                    new SemanticExpression.NewObject(
                        refined,
                        [.. arguments.Select(argument => UsageOnly(argument, assignments))],
                        CreatedType(refined, value.Evidence, fields),
                        value.Evidence,
                        parameterTypes),
                    ctorStatement.Evidence);
                replaced[(block.Id, index)] =
                [
                    created,
                    .. group
                        .Where(member => member != constructed.Id)
                        .OrderBy(member => member)
                        .Select(member => new SemanticStatement.Assign(assignedAt[member][0].Target, constructed, ctorStatement.Evidence))
                ];
            }
        }

        if (replaced.Count == 0)
        {
            return (method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!replaced.Keys.Concat(removed).Any(site => site.Block == block.Id))
            {
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (replaced.TryGetValue((block.Id, index), out var with))
                {
                    statements.AddRange(with);
                }
                else if (!removed.Contains((block.Id, index)))
                {
                    statements.Add(block.Statements[index]);
                }
            }

            rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        return (SemanticReachability.KeepReachable(method, rewritten), replaced.Count);

        // 每条臂都是 `L = a_k`，a_k 只赋值一次、赋的是同一种类型的新分配。
        (TypeKey Type, List<int> Sources)? ArmAllocations(List<(int Block, int Index, SemanticExpression.Local Target, SemanticExpression Value)> arms)
        {
            TypeKey? type = null;
            var sources = new List<int>();
            foreach (var arm in arms)
            {
                if (arm.Value is not SemanticExpression.Local { Id: var source }
                    || !assignments.TryGetValue(source, out var allocated)
                    || TypeOfUnknownNew(allocated, assignments, followLocals: false) is not { } allocatedType
                    || type is { } seen && !TypeKey.SameDefinition(seen, allocatedType)
                    || sources.Contains(source))
                {
                    return null;
                }

                type ??= allocatedType;
                sources.Add(source);
            }

            return type is { } found ? (found, sources) : null;
        }

        // 各条臂的分配只被读去拷贝，拷进的是同一组局部。
        HashSet<int>? CopyGroup(List<int> sources)
        {
            HashSet<int>? group = null;
            foreach (var source in sources)
            {
                var targets = new HashSet<int>();
                foreach (var (readBlock, readIndex) in readers.GetValueOrDefault(source, []))
                {
                    if (statementsById[readBlock][readIndex] is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local { Id: var target },
                            Value: SemanticExpression.Local { Id: var copied }
                        }
                        || copied != source)
                    {
                        return null;
                    }

                    targets.Add(target);
                }

                if (group is null)
                {
                    group = targets;
                }
                else if (!group.SetEquals(targets))
                {
                    return null;
                }
            }

            return group;
        }

        // 这组局部的每次赋值都是这些分配的拷贝、一条臂一次，拷贝之后到 .ctor 之间没人碰它们：返回各次拷贝的位置。
        List<(int Block, int Index)>? GroupCopies(HashSet<int> group, List<int> sources, int ctorBlock, int ctorIndex)
        {
            var copies = new List<(int Block, int Index)>();
            foreach (var member in group)
            {
                var memberArms = assignedAt.GetValueOrDefault(member, []);
                if (memberArms.Count != sources.Count
                    || memberArms.Exists(arm => arm.Value is not SemanticExpression.Local { Id: var from } || !sources.Contains(from)))
                {
                    return null;
                }

                foreach (var (armBlock, armIndex, _, _) in memberArms)
                {
                    if (LocalUsedBetween(method, successors, armBlock, armIndex, ctorBlock, ctorIndex, member))
                    {
                        return null;
                    }

                    copies.Add((armBlock, armIndex));
                }
            }

            return copies;
        }
    }

    private static SemanticStatement.Assign Constructed(
        Allocation allocation,
        CtorSite ctor,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? fields)
    {
        var constructed = Refine(allocation.Type, ctor.Arguments, assignments);
        return new SemanticStatement.Assign(
            allocation.Target,
            new SemanticExpression.NewObject(
                constructed,
                ctor.Arguments.Select(argument => UsageOnly(argument, assignments)).ToImmutableArray(),
                CreatedType(constructed, allocation.Evidence, fields),
                allocation.Evidence,
                ctor.ParameterTypes),
            allocation.Evidence);
    }

    /// <summary>
    /// 同一次分配在几条路上各被构造一次：除 <paramref name="first"/> 外还有 .ctor、都不在分配块里、互相走不到（一条路上只构造一次），
    /// 从分配出发不经过任何一处 .ctor 能走到的地方（含 .ctor 块里 .ctor 之前）都没人碰这个对象——每条用到它的路都先经过某一处构造。
    /// </summary>
    private static List<CtorSite>? ForkedCtors(
        SemanticMethod method,
        IReadOnlyDictionary<int, int[]> successors,
        Allocation allocation,
        CtorSite first,
        INamedMethodResolver? resolver,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<(int BlockId, int StatementIndex)> removed,
        int allocationBlockId,
        int allocationIndex)
    {
        var taken = new HashSet<(int BlockId, int StatementIndex)>(removed) { (first.BlockId, first.StatementIndex) };
        var sites = new List<CtorSite> { first };
        while (FindCtor(method, allocation.LocalId, allocation.Type, resolver, assignments, taken, allocationBlockId, allocationIndex) is { } next)
        {
            sites.Add(next);
            taken.Add((next.BlockId, next.StatementIndex));
        }

        if (sites.Count < 2
            || sites.Any(site => site.BlockId == allocationBlockId)
            || sites.Select(site => site.BlockId).Distinct().Count() != sites.Count)
        {
            return null;
        }

        var siteBlocks = sites.ToDictionary(site => site.BlockId, site => site.StatementIndex);
        foreach (var site in sites)
        {
            var reached = new HashSet<int>();
            var pending = new Stack<int>(successors.GetValueOrDefault(site.BlockId) ?? []);
            while (pending.Count > 0)
            {
                var current = pending.Pop();
                if (!reached.Add(current))
                {
                    continue;
                }

                // 经循环回边重新进入分配块开启的是下一次迭代的新对象生命期，不构成同一次分配的双重构造。
                if (current == allocationBlockId)
                {
                    continue;
                }

                if (current != site.BlockId && siteBlocks.ContainsKey(current))
                {
                    return null;
                }

                foreach (var next in successors.GetValueOrDefault(current) ?? [])
                {
                    pending.Push(next);
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var allocationBlock = blocks[allocationBlockId];
        for (var index = allocationIndex + 1; index < allocationBlock.Statements.Length; index++)
        {
            if (Mentions(allocationBlock.Statements[index], allocation.LocalId))
            {
                return null;
            }
        }

        var visited = new HashSet<int> { allocationBlockId };
        var waiting = new Stack<int>(successors.GetValueOrDefault(allocationBlockId) ?? []);
        while (waiting.Count > 0)
        {
            var current = waiting.Pop();
            if (!visited.Add(current) || !blocks.TryGetValue(current, out var visiting))
            {
                continue;
            }

            var stop = siteBlocks.TryGetValue(current, out var siteIndex) ? siteIndex : visiting.Statements.Length;
            for (var index = 0; index < stop; index++)
            {
                if (Mentions(visiting.Statements[index], allocation.LocalId))
                {
                    return null;
                }
            }

            if (!siteBlocks.ContainsKey(current))
            {
                foreach (var next in successors.GetValueOrDefault(current) ?? [])
                {
                    waiting.Push(next);
                }
            }
        }

        return sites;
    }

    private sealed record Allocation(
        int LocalId,
        SemanticExpression Target,
        TypeKey Type,
        ImmutableArray<SemanticExpression> Arguments,
        EvidenceSet Evidence);

    private sealed record CtorSite(
        int BlockId,
        int StatementIndex,
        ImmutableArray<SemanticExpression> Arguments,
        EvidenceSet Evidence,
        ImmutableArray<TypeConstraint> ParameterTypes = default);

    /// <summary>
    /// 分配点之后、.ctor 之前，这块内存有没有被别的语句碰过：分配块里分配之后的语句、
    /// .ctor 块里 .ctor 之前的语句、以及从分配块出发不经过 .ctor 块能到的所有块。
    /// 碰过就不能把 <c>new</c> 挪到 .ctor 那儿。
    /// </summary>
    private static bool LocalUsedBetween(
        SemanticMethod method,
        IReadOnlyDictionary<int, int[]> successors,
        int allocationBlockId,
        int allocationIndex,
        int ctorBlockId,
        int ctorIndex,
        int localId)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        if (!blocks.TryGetValue(allocationBlockId, out var allocationBlock)
            || !blocks.TryGetValue(ctorBlockId, out var ctorBlock))
        {
            return true;
        }

        for (var index = allocationIndex + 1; index < allocationBlock.Statements.Length; index++)
        {
            if (Mentions(allocationBlock.Statements[index], localId))
            {
                return true;
            }
        }

        for (var index = 0; index < ctorIndex && index < ctorBlock.Statements.Length; index++)
        {
            if (Mentions(ctorBlock.Statements[index], localId))
            {
                return true;
            }
        }

        var visited = new HashSet<int> { allocationBlockId, ctorBlockId };
        var pending = new Stack<int>(successors.GetValueOrDefault(allocationBlockId) ?? []);
        while (pending.Count > 0)
        {
            var current = pending.Pop();
            if (!visited.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (block.Statements.Any(statement => Mentions(statement, localId)))
            {
                return true;
            }

            foreach (var next in successors.GetValueOrDefault(current) ?? [])
            {
                pending.Push(next);
            }
        }

        return false;
    }

    private static bool Mentions(SemanticStatement statement, int localId) =>
        SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == localId);

    /// <summary>
    /// 分配点到 .ctor 之间对分配结果的用处只是 .ctor 那一块里、.ctor 之前的几句寄存器拷贝（<c>t = a</c>），拷贝出来的局部到 .ctor 之前也没人用：给出这几句。
    /// 分配和 .ctor 不在同一块时才认（同块的整段搬动交给别处）。
    /// </summary>
    private static List<(int Index, SemanticStatement Statement)>? CopiesBeforeCtor(
        SemanticMethod method,
        IReadOnlyDictionary<int, int[]> successors,
        int allocationBlockId,
        int allocationIndex,
        int ctorBlockId,
        int ctorIndex,
        int localId)
    {
        if (allocationBlockId == ctorBlockId
            || LocalUsedBetween(method, successors, allocationBlockId, allocationIndex, ctorBlockId, 0, localId))
        {
            return null;
        }

        var ctorBlock = method.Blocks.First(block => block.Id == ctorBlockId);
        var copies = new List<(int Index, SemanticStatement Statement)>();
        var targets = new HashSet<int>();
        for (var index = 0; index < ctorIndex && index < ctorBlock.Statements.Length; index++)
        {
            var statement = ctorBlock.Statements[index];
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local { Id: var from } }
                && from == localId
                && target.Id != localId)
            {
                copies.Add((index, statement));
                targets.Add(target.Id);
                continue;
            }

            if (Mentions(statement, localId) || targets.Any(target => Mentions(statement, target)))
            {
                return null;
            }
        }

        return copies.Count > 0 ? copies : null;
    }

    private static bool UsedBeforeCtor(
        SemanticMethod method,
        IReadOnlyDictionary<int, int[]> successors,
        int allocationBlockId,
        int allocationIndex,
        int ctorBlockId,
        int ctorIndex,
        int localId) =>
        allocationBlockId == ctorBlockId && ctorIndex > allocationIndex
            ? method.Blocks.First(block => block.Id == ctorBlockId).Statements[(allocationIndex + 1)..ctorIndex].Any(statement => Mentions(statement, localId))
            : LocalUsedBetween(method, successors, allocationBlockId, allocationIndex, ctorBlockId, ctorIndex, localId);

    /// <summary>实参读的局部或所指栈/内存缓冲在分配点到 .ctor 之间（任一条路上）被赋过值或写入过。</summary>
    private static bool AssignedBetween(
        SemanticMethod method,
        IReadOnlyDictionary<int, int[]> successors,
        int allocationBlockId,
        int allocationIndex,
        int ctorBlockId,
        int ctorIndex,
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var read = new HashSet<int>();
        foreach (var argument in arguments)
        {
            foreach (var local in SemanticExpressionWalk.All(argument).OfType<SemanticExpression.Local>())
            {
                read.Add(local.Id);
                if (assignments.TryGetValue(local.Id, out var def))
                {
                    foreach (var baseLocal in SemanticExpressionWalk.All(def).OfType<SemanticExpression.Local>())
                    {
                        read.Add(baseLocal.Id);
                    }
                }
            }
        }

        if (read.Count == 0)
        {
            return false;
        }

        bool MentionsRead(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).OfType<SemanticExpression.Local>().Any(local => read.Contains(local.Id));

        bool Assigns(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local target } => read.Contains(target.Id),
                SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } assign => MentionsRead(assign.Target),
                SemanticStatement.StoreIntrinsic store => StoreDestinationMentions(store, read),
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memset", Arguments: [var dst, ..] } } => MentionsRead(dst),
                SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memset", Arguments: [var dst, ..] } } => MentionsRead(dst),
                _ => false
            };

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var allocationBlock = blocks[allocationBlockId];
        var ctorBlock = blocks[ctorBlockId];
        if (allocationBlockId == ctorBlockId && ctorIndex > allocationIndex)
        {
            return allocationBlock.Statements[(allocationIndex + 1)..ctorIndex].Any(Assigns);
        }

        if (allocationBlock.Statements[(allocationIndex + 1)..].Any(Assigns) || ctorBlock.Statements[..ctorIndex].Any(Assigns))
        {
            return true;
        }

        var visited = new HashSet<int> { allocationBlockId, ctorBlockId };
        var pending = new Stack<int>(successors.GetValueOrDefault(allocationBlockId) ?? []);
        while (pending.TryPop(out var current))
        {
            if (!visited.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (block.Statements.Any(Assigns))
            {
                return true;
            }

            foreach (var next in successors.GetValueOrDefault(current) ?? [])
            {
                pending.Push(next);
            }
        }

        return false;
    }

    private static bool StoreDestinationMentions(SemanticStatement.StoreIntrinsic store, HashSet<int> read)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        var destIndex = store.Name == "store.compound" && store.Arguments.Length >= 3 ? 2 : 1;
        return destIndex < store.Arguments.Length
            && SemanticExpressionWalk.All(store.Arguments[destIndex]).OfType<SemanticExpression.Local>().Any(local => read.Contains(local.Id));
    }

    private static Allocation? TryFindAllocation(
        SemanticStatement statement,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign)
        {
            return null;
        }

        if (assign.Value is SemanticExpression.NewObject { Arguments.Length: 0 } created)
        {
            return new Allocation(local.Id, assign.Target, created.ObjectType, [], assign.Evidence);
        }

        if (TypeOfUnknownNew(assign.Value, assignments, followLocals: true) is { } type)
        {
            return new Allocation(
                local.Id,
                assign.Target,
                type,
                InlineArguments(assign.Value, assignments),
                assign.Evidence);
        }

        // helper 地址对不上时 object_new 经常是空调用；类型从随后的 .ctor 收。
        if (IsBareObjectNew(assign.Value)
            && InferAllocatedType(method, local.Id, assignments, resolver) is { } inferred)
        {
            return new Allocation(local.Id, assign.Target, inferred, [], assign.Evidence);
        }

        return null;
    }

    /// <summary>
    /// klass 局部在几条路上各赋过一次，都是同一个类（慢路径做完类初始化又把 TypeInfo 读了一遍，<c>x0 = lit</c> / <c>x0 = x20</c>）：
    /// 它就是这个类，object_new 吃的还是它。
    /// </summary>
    private static void AddAgreedTypeLiterals(SemanticMethod method, Dictionary<int, SemanticExpression> assignments)
    {
        var values = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() > 1 && !assignments.ContainsKey(group.Key))
            .ToList();
        foreach (var group in values)
        {
            var literals = group.Select(assign => Unwrap(assign.Value, assignments)).ToList();
            if (literals[0] is SemanticExpression.RuntimeIntrinsic { Name: var name } first
                && name.StartsWith("metadata.type:", StringComparison.Ordinal)
                && literals.All(literal => literal is SemanticExpression.RuntimeIntrinsic { Name: var other } && other == name))
            {
                assignments[group.Key] = first;
            }
        }
    }

    private static bool IsBareObjectNew(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "object_new",
            Arguments.Length: 0
        };

    /// <summary>
    /// 基元和数组都不是用构造函数造出来的。
    ///
    /// 类型槽认得越准，撞进这条路的形状就越多：<c>il2cpp_array_new(T[] 的 TypeInfo, n)</c>
    /// 会折成 <c>new T[](n)</c>，某个解析成 <c>long</c> 的槽会折成 <c>new long(x)</c>——
    /// 两个都不是合法 C#。数组分配自有 ArrayNew 一路。
    /// </summary>
    private static bool IsNotConstructible(TypeKey type) =>
        ManagedArrayType.RankOf(type.Name) >= 1
        || (string.Equals(type.Namespace, "System", StringComparison.Ordinal)
            && Primitives.Contains(type.Name));

    private static readonly HashSet<string> Primitives = new(StringComparer.Ordinal)
    {
        "Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32",
        "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr", "Void"
    };

    /// <summary>
    /// 没有 klass 名字时，从随后那次构造推类型。
    /// <c>x.ctor(T[])</c> 且后面 GetEnumerator 的是 <c>new List&lt;T&gt;(items)</c>；
    /// <c>x.ctor(target, metadata.method)</c> 是委托，类型看使用点上的委托形参。
    /// </summary>
    private static TypeKey? InferAllocatedType(
        SemanticMethod method,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                var value = statement switch
                {
                    SemanticStatement.Assign assign => assign.Value,
                    SemanticStatement.Expression expression => expression.Value,
                    _ => null
                };
                if (value is null
                    || !TryMatchCtor(
                        value,
                        assignments,
                        resolver,
                        out var receiver,
                        out var arguments,
                        out _)
                    || !IsLocal(receiver, localId, assignments))
                {
                    continue;
                }

                if (IsDelegateCtorArguments(arguments, assignments)
                    && InferDelegateType(method, localId, assignments, resolver) is { } delegateType)
                {
                    return delegateType;
                }

                if (arguments.Length == 1
                    && TrySzArrayElement(arguments[0].Type, out var element)
                    && HasEnumeratorUse(method, localId, assignments))
                {
                    return new TypeKey(
                        "mscorlib.dll",
                        "System.Collections.Generic",
                        "List`1",
                        [element]);
                }
            }
        }

        return null;
    }

    private static bool IsDelegateCtorArguments(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        arguments.Length >= 2
        && (TryFindMethodInfo(arguments, assignments, out _, out _)
            || TryFindDelegateMethodGroup(arguments, assignments, out _, out _));

    private static TypeKey? InferDelegateType(
        SemanticMethod method,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver)
    {
        TypeKey? found = null;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Call call
                || call.Arguments.IsDefaultOrEmpty)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (!IsLocal(call.Arguments[index], localId, assignments)
                    || DelegateParameterType(call, index, resolver) is not { } type)
                {
                    continue;
                }

                if (found is { } existing && !TypeKey.SameDefinition(existing, type))
                {
                    return null;
                }

                found = type;
            }
        }

        return found;
    }

    private static TypeKey? DelegateParameterType(
        SemanticExpression.Call call,
        int index,
        INamedMethodResolver? resolver)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && DelegateTypeKey(call.ParameterTypes[index]) is { } declared)
        {
            return declared;
        }

        if (call.Method is not { } method || resolver is null)
        {
            return null;
        }

        var usage = string.IsNullOrEmpty(method.DeclaringType.Assembly)
            ? $"metadata.method::{FormatTypeFullName(method.DeclaringType)}::{method.Name}"
            : $"metadata.method:{method.DeclaringType.Assembly}:{FormatTypeFullName(method.DeclaringType)}::{method.Name}";
        foreach (var candidate in resolver.ResolveNamedMethods(usage))
        {
            if (candidate.ParameterTypes.IsDefaultOrEmpty
                || index >= candidate.ParameterTypes.Length
                || DelegateTypeKey(candidate.ParameterTypes[index]) is not { } type)
            {
                continue;
            }

            return type;
        }

        return null;
    }

    private static TypeKey? DelegateTypeKey(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
            && DelegateTypes.IsDelegate(key)
                ? key
                : null;

    private static string FormatTypeFullName(TypeKey type) =>
        string.IsNullOrEmpty(type.Namespace) ? type.Name : type.Namespace + "." + type.Name;

    private static bool TrySzArrayElement(TypeConstraint type, out TypeKey element)
    {
        element = default;
        if (type is not TypeConstraint.ManagedReference { Type: { } array }
            || !array.Name.EndsWith("[]", StringComparison.Ordinal)
            || array.Name.Length <= 2)
        {
            return false;
        }

        element = array with { Name = array.Name[..^2] };
        return true;
    }

    private static bool HasEnumeratorUse(
        SemanticMethod method,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Call call
                && string.Equals(
                    call.Method?.Name ?? call.DisplayName,
                    "GetEnumerator",
                    StringComparison.Ordinal)
                && call.Receiver is { } receiver
                && IsLocal(receiver, localId, assignments))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 构造出来的值的类型：metadata 说是值类型时是 <c>ManagedValue</c>（栈上临时的 <c>Nullable&lt;double&gt;..ctor(&amp;t, v)</c> 收成的
    /// <c>t = new double?(v)</c>）；定成引用的话，后面按宽度判断的趟会把整颗赋值当成 8 字节的写去钻首字段（<c>Cpm.hasValue = …</c>）。
    /// </summary>
    private static TypeConstraint CreatedType(TypeKey type, EvidenceSet evidence, IInstanceFieldLookup? fields) =>
        fields?.IsValueType(type) == true
            ? new TypeConstraint.ManagedValue(type, evidence)
            : new TypeConstraint.ManagedReference(type, evidence);

    private static SemanticStatement? TryFoldInlined(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields)
    {
        var value = statement switch
        {
            SemanticStatement.Assign assign => assign.Value,
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Return returnStatement => returnStatement.Value,
            _ => null
        };
        if (value is null
            || !TryMatchCtor(
                value,
                assignments,
                resolver,
                out var receiver,
                out var arguments,
                out var parameterTypes)
            || TypeOfUnknownNew(receiver, assignments, followLocals: false) is not { } type)
        {
            return null;
        }

        type = Refine(type, arguments, assignments);

        var created = new SemanticExpression.NewObject(
            type,
            arguments,
            CreatedType(type, value.Evidence, fields),
            value.Evidence,
            parameterTypes);
        return statement switch
        {
            SemanticStatement.Assign assign => new SemanticStatement.Assign(
                assign.Target,
                created,
                assign.Evidence),
            SemanticStatement.Return => new SemanticStatement.Return(created, statement.Evidence),
            _ => new SemanticStatement.Expression(created, statement.Evidence)
        };
    }

    private static CtorSite? FindCtor(
        SemanticMethod method,
        int allocatedId,
        TypeKey allocatedType,
        INamedMethodResolver? resolver,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<(int BlockId, int StatementIndex)> taken,
        int allocationBlockId,
        int allocationIndex)
    {
        CtorSite? laterInBlock = null;
        CtorSite? anywhere = null;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (taken.Contains((block.Id, index)))
                {
                    continue;
                }

                var value = block.Statements[index] switch
                {
                    SemanticStatement.Assign assign => assign.Value,
                    SemanticStatement.Expression expression => expression.Value,
                    _ => null
                };
                if (value is null
                    || !TryMatchCtor(
                        value,
                        assignments,
                        resolver,
                        out var receiver,
                        out var arguments,
                        out var parameterTypes)
                    || !IsLocal(receiver, allocatedId, assignments))
                {
                    continue;
                }

                // 调到的是基类的构造：分配类型自己的构造被内联了，只剩它体里那次 base(...)（MoveSequence 的
                // `base(entity, onStarted, onFinished, startDelay, finishDelay)` 之后还有 `_targetPos = targetPos`）。
                // 写成 `new MoveSequence(基类的实参)` 是另一个构造（CS7036）；留给反内联按派生构造体整段比对。
                if (CtorOwner(value) is { } owner
                    && !string.IsNullOrEmpty(allocatedType.Name)
                    && !TypeKey.SameDefinition(owner, allocatedType))
                {
                    continue;
                }

                // .ctor 不返回值。没有 `metadata.method::.ctor` 名字、结果却被后面读走的 call.unknown
                // 不是构造：`x = helper(typeof(T)); flag = call(x, klass); if (flag & 1)` 是 catch 过滤的
                // class_is_assignable_from，把它当 .ctor 删掉会连 flag 的定义一起删。
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local result }
                    && !NamesConstructor(value, assignments)
                    && LocalReadElsewhere(method, result.Id, block.Id, index))
                {
                    continue;
                }

                var site = new CtorSite(
                    block.Id,
                    index,
                    arguments,
                    value.Evidence,
                    parameterTypes);
                anywhere ??= site;
                if (block.Id == allocationBlockId && index > allocationIndex)
                {
                    laterInBlock ??= site;
                }
            }
        }

        return laterInBlock ?? anywhere;
    }

    /// <summary>
    /// 分配的 T 和调到的构造不是一个类，调用点上的实参是基类构造的：内联掉的是 <c>T() : base(常量)</c>（<c>BulletNormal() : base()</c>、<c>BulletBase() : base(UnitType.Bullet)</c>）。
    /// T 自己没有这么多形参的构造、只有无参的时，源码就是 <c>new T()</c>。写成 <c>new T(基类的实参)</c> 是另一个构造（CS1729）。
    /// </summary>
    internal static bool InlinedParameterlessConstructor(TypeKey created, TypeKey? owner, int argumentCount, IConstructorSignatureLookup? constructors) =>
        owner is { } declared
        && argumentCount > 0
        && !TypeKey.SameDefinition(declared, created)
        && constructors?.HasInstanceConstructor(created, argumentCount) == false
        && constructors.HasInstanceConstructor(created, 0) == true;

    /// <summary>有名字的构造调用的声明类型（<c>Call</c> 的方法键）；名字说不清时为空。</summary>
    private static TypeKey? CtorOwner(SemanticExpression value) =>
        value is SemanticExpression.Call { Method: { Name: ".ctor" } method }
            ? method.DeclaringType
            : null;

    /// <summary>
    /// 没找到 .ctor 就把 <c>call.unknown(typeof(T))</c> 当成 <c>new T()</c>，前提是结果确实被当对象用：
    /// 当接收者、存进字段 / 数组、返回、传给有名字的调用、拿去建委托。结果只出现在别的 <c>call.unknown</c>
    /// 实参里或被按偏移读（<c>klass-&gt;cctor_finished</c>），那是"取 klass"的 helper——catch 过滤的
    /// <c>class_is_assignable_from(helper(typeof(T)), ex-&gt;klass)</c>、静态构造检查都长这样。
    /// 一次使用都没有的也不发明 new。
    /// </summary>
    /// <summary>
    /// 第 <paramref name="index"/> 句赋给 <paramref name="localId"/> 的值在每条路上都没被读、就被再次赋值盖掉了。
    /// 有一条路先读到、或一直走到方法出口都没被盖掉（源码里单独一句 <c>new T();</c>，空构造被删掉只剩分配）都不算。
    /// 异常边当作走得到（处理块里可能读）；走不完（块太多）也不算。
    /// </summary>
    private static bool OverwrittenBeforeRead(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int[]> successors,
        int block,
        int index,
        int localId)
    {
        var pending = new Stack<(int Block, int From)>();
        var seen = new HashSet<int>();
        pending.Push((block, index + 1));
        var budget = 4096;
        while (pending.TryPop(out var item))
        {
            if (--budget < 0 || !blocks.TryGetValue(item.Block, out var current))
            {
                return false;
            }

            var killed = false;
            for (var position = item.From; position < current.Statements.Length && !killed; position++)
            {
                var statement = current.Statements[position];
                var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    ? SemanticExpressionWalk.All(assign.Value).Concat(target.Id == localId ? [] : SemanticExpressionWalk.All(assign.Target).Skip(1))
                    : SemanticExpressionWalk.All(statement);
                if (reads.Any(node => node is SemanticExpression.Local { Id: var id } && id == localId))
                {
                    return false;
                }

                killed = statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == localId;
            }

            // 块里的语句可能抛：处理块不管这块走到哪儿都可能读到这一次的值。
            foreach (var handler in current.ExceptionSuccessors)
            {
                if (seen.Add(handler))
                {
                    pending.Push((handler, 0));
                }
            }

            if (killed)
            {
                continue;
            }

            // 走到出口（return / throw，没有后继）还没被盖掉：这次的值活到了最后。
            if ((successors.GetValueOrDefault(item.Block) ?? []).Length == 0)
            {
                return false;
            }

            foreach (var next in successors.GetValueOrDefault(item.Block) ?? [])
            {
                if (seen.Add(next))
                {
                    pending.Push((next, 0));
                }
            }
        }

        return true;
    }

    private static bool UsedAsObject(SemanticMethod method, int localId)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Return { Value: { } returned } when RefersToLocal(returned, localId):
                        return true;
                    case SemanticStatement.StoreIntrinsic store
                        when store.Arguments.Length > 0 && RefersToLocal(store.Arguments[0], localId):
                        return true;
                    case SemanticStatement.Assign { Target: not SemanticExpression.Local } assign
                        when RefersToLocal(assign.Value, localId):
                        return true;
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.Call call
                            when call.Receiver is { } receiver && RefersToLocal(receiver, localId)
                                || call.Arguments.Any(argument => RefersToLocal(argument, localId)):
                            return true;
                        case SemanticExpression.NewObject created
                            when created.Arguments.Any(argument => RefersToLocal(argument, localId)):
                            return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool RefersToLocal(SemanticExpression expression, int localId) =>
        expression is SemanticExpression.Local local && local.Id == localId
        || expression is SemanticExpression.Unary { Operand: SemanticExpression.Local inner } && inner.Id == localId;

    private static bool NamesConstructor(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        value switch
        {
            SemanticExpression.Call call => IsCtorName(call.Method?.Name ?? call.DisplayName),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                TryFindMethodInfo(intrinsic.Arguments, assignments, out _, out var usage)
                    && usage.Contains("::.ctor", StringComparison.Ordinal)
                || HasCtorFunctionPointer(intrinsic.Arguments, assignments),
            _ => false
        };

    private static bool HasCtorFunctionPointer(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var argument in arguments)
        {
            if (IsCtorFunctionPointer(argument, assignments))
            {
                return true;
            }
        }

        return false;
    }

    private static bool LocalReadElsewhere(SemanticMethod method, int localId, int blockId, int statementIndex)
    {
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Id == blockId && index == statementIndex)
                {
                    continue;
                }

                var statement = block.Statements[index];
                var reads = statement is SemanticStatement.Assign assign
                    ? SemanticExpressionWalk.All(assign.Value)
                        .Concat(assign.Target is SemanticExpression.Local ? [] : SemanticExpressionWalk.All(assign.Target))
                    : SemanticExpressionWalk.All(statement);
                if (reads.OfType<SemanticExpression.Local>().Any(local => local.Id == localId))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 已经看见对着这块内存的 <c>metadata.method::T::.ctor</c>，只是 arity 对不上。
    /// 这时发明 <c>new T()</c> 会留下一句错的构造调用，两边都不像源码。
    /// </summary>
    private static bool HasUnresolvedCtorUsage(
        SemanticMethod method,
        int allocatedId,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<(int BlockId, int StatementIndex)> taken)
    {
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (taken.Contains((block.Id, index)))
                {
                    continue;
                }

                var value = block.Statements[index] switch
                {
                    SemanticStatement.Assign assign => assign.Value,
                    SemanticStatement.Expression expression => expression.Value,
                    _ => null
                };
                if (value is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.unknown" or "call.indirect"
                    } intrinsic
                    || !TryFindMethodInfo(
                        intrinsic.Arguments,
                        assignments,
                        out var methodIndex,
                        out var usage)
                    || !usage.Contains("::.ctor", StringComparison.Ordinal)
                    || methodIndex == 0
                    || !IsLocal(intrinsic.Arguments[0], allocatedId, assignments))
                {
                    continue;
                }

                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 分配的结果是对象引用。局部随后出现在 <c>+f</c>/<c>/f</c> 里，说明这次
    /// <c>call.unknown(typeof(T), x)</c> 是静态浮点方法（<c>Math.Log10</c>），不是
    /// <c>new T(x)</c>。
    /// </summary>
    private static bool LocalUsedAsFloat(SemanticMethod method, int localId)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (StatementUsesLocalAsFloat(statement, localId))
            {
                return true;
            }
        }

        return false;
    }

    private static bool StatementUsesLocalAsFloat(SemanticStatement statement, int localId) =>
        statement switch
        {
            SemanticStatement.Assign { Target: var target, Value: var value } =>
                UsesLocalAsFloat(target, localId) || UsesLocalAsFloat(value, localId),
            SemanticStatement.Expression { Value: var value } => UsesLocalAsFloat(value, localId),
            SemanticStatement.Return { Value: { } value } => UsesLocalAsFloat(value, localId),
            SemanticStatement.Throw { Value: var value } => UsesLocalAsFloat(value, localId),
            SemanticStatement.ConditionalBranch { Condition: var condition } =>
                UsesLocalAsFloat(condition, localId),
            SemanticStatement.StoreIntrinsic { Arguments: var arguments } =>
                arguments.Any(argument => UsesLocalAsFloat(argument, localId)),
            _ => false
        };

    private static bool UsesLocalAsFloat(SemanticExpression expression, int localId)
    {
        if (expression is SemanticExpression.Binary
            {
                Operator: "+f" or "-f" or "*f" or "/f"
            } binary)
        {
            if (IsLocal(binary.Left, localId) || IsLocal(binary.Right, localId))
            {
                return true;
            }
        }

        if (expression is SemanticExpression.Unary { Operator: "float_convert" } unary
            && IsLocal(unary.Operand, localId))
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Call call =>
                (call.Receiver is { } receiver && UsesLocalAsFloat(receiver, localId))
                || call.Arguments.Any(argument => UsesLocalAsFloat(argument, localId)),
            SemanticExpression.Field { Receiver: { } fieldReceiver } =>
                UsesLocalAsFloat(fieldReceiver, localId),
            SemanticExpression.Binary nested =>
                UsesLocalAsFloat(nested.Left, localId) || UsesLocalAsFloat(nested.Right, localId),
            SemanticExpression.Unary nestedUnary => UsesLocalAsFloat(nestedUnary.Operand, localId),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(argument => UsesLocalAsFloat(argument, localId)),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => UsesLocalAsFloat(argument, localId)),
            SemanticExpression.ArrayElement element =>
                UsesLocalAsFloat(element.Array, localId) || UsesLocalAsFloat(element.Index, localId) || element.Second is { } trailing && UsesLocalAsFloat(trailing, localId),
            _ => false
        };
    }

    private static bool IsLocal(SemanticExpression expression, int localId) =>
        expression is SemanticExpression.Local local && local.Id == localId;

    private static bool TryMatchCtor(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        out SemanticExpression receiver,
        out ImmutableArray<SemanticExpression> arguments,
        out ImmutableArray<TypeConstraint> parameterTypes)
    {
        receiver = default!;
        arguments = [];
        parameterTypes = default;
        switch (value)
        {
            case SemanticExpression.Call call
                when IsCtorName(call.Method?.Name ?? call.DisplayName)
                    && call.Receiver is { } callReceiver:
                receiver = callReceiver;
                arguments = call.Arguments;
                parameterTypes = call.ParameterTypes;
                return true;
            // 已经绑到运行时帮手（IsInst、Box、写屏障……）的调用就是那个帮手，不是用户的构造：
            // 引用数组写入前的协变检查 `isinst(新对象, arr->klass->element_class)` 也以新对象为第一实参。
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Operation: null
            } intrinsic:
                // 直接 bl 到 List.ctor 时往往没有 metadata.method：地址在 mscorlib，
                // FactDb 对不上就只剩 call.unknown(this, args)。object_new 之后对
                // 同一块内存的那一次调用就是构造，不能因为缺 usage 名就放弃。
                var hasMethodInfo = TryFindMethodInfo(
                    intrinsic.Arguments,
                    assignments,
                    out var methodIndex,
                    out var usage);
                // 委托构造的 MethodInfo 是目标方法，不是 .ctor。
                // call.unknown(new Action(), this, metadata.method:Type::OnFoo)
                // 和闭包形态 call.unknown(new Predicate(), <>c.__9, metadata.method:<>c::b__0)
                // 都按 new Action(target, method) 收；否则全库 Awake/OnEnable 停在 call.unknown。
                //
                // helper 地址对不上时是 blr .ctor：
                // call.indirect(obj, display, Type._Foo_b__0, Func._ctor, load(ctor))。
                // 方法组经常已经是字段，没有 metadata.method:；尾巴是 .ctor 函数指针，不是用户实参。
                var hasMethodGroup = TryFindDelegateMethodGroup(
                    intrinsic.Arguments,
                    assignments,
                    out var groupIndex,
                    out var groupUsage);
                if (hasMethodInfo
                    && !usage.Contains("::.ctor", StringComparison.Ordinal)
                    && IsDelegateConstruction(
                        intrinsic.Arguments,
                        methodIndex,
                        assignments,
                        usage))
                {
                    return BindDelegateCtor(
                        intrinsic,
                        methodIndex,
                        assignments,
                        out receiver,
                        out arguments,
                        out parameterTypes);
                }

                if (hasMethodGroup
                    && IsDelegateConstruction(
                        intrinsic.Arguments,
                        groupIndex,
                        assignments,
                        groupUsage))
                {
                    return BindDelegateCtor(
                        intrinsic,
                        groupIndex,
                        assignments,
                        out receiver,
                        out arguments,
                        out parameterTypes);
                }

                if (TryMatchIndirectDelegateCtor(
                    intrinsic.Arguments,
                    assignments,
                    out receiver,
                    out arguments))
                {
                    return true;
                }

                if (hasMethodInfo && !usage.Contains("::.ctor", StringComparison.Ordinal))
                {
                    return false;
                }

                // 目标从寄存器里来的调用（blr，虚分派还没解出）不是构造：构造是直接调用。曾把循环里的 `hashtable[k] = v` 收进了 `new Hashtable(k, slot, slot)`，那句就没了。
                if (intrinsic.Name == "call.indirect" && !hasMethodInfo)
                {
                    return false;
                }

                var prefix = hasMethodInfo
                    ? intrinsic.Arguments[..methodIndex]
                    : intrinsic.Arguments;
                if (prefix.Length == 0)
                {
                    return false;
                }

                // new T(args) 不依赖具体重载：List(int) 和 List(IEnumerable) 都是
                // 一个实参。对得上任意一个同 arity 的 .ctor 即可；一个都对不上才放弃。
                if (hasMethodInfo
                    && resolver is not null
                    && resolver.ResolveNamedMethods(usage)
                        .Where(candidate => candidate.Name == ".ctor")
                        .ToArray() is { Length: > 0 } ctors
                    && ctors.All(candidate => prefix.Length != candidate.ParameterCount + 1))
                {
                    return false;
                }

                receiver = prefix[0];
                arguments = prefix.RemoveAt(0);
                return arguments.All(argument => !IsMetadataUsage(argument));
            default:
                return false;
        }
    }

    private static bool IsCtorName(string? name) =>
        name is ".ctor"
        || name is { Length: > 5 }
            && name.EndsWith(".ctor", StringComparison.Ordinal);

    /// <summary>
    /// LLVM 把 <c>case k: return new Tk(a, b)</c> 的 switch 并成查表（switch-to-lookup）：类从只读表里取、分配一次、调一次 .ctor。各 Tk 的构造只转发基类时
    /// 这个 .ctor 是同一个基类构造，说明不了具体类型；表里每一项才是：<c>x = i switch { 0 => new T0(a, b), … }</c>（bdg BuffFactory 曾全写成表里第一项，错码）。
    /// </summary>
    private static SemanticMethod DistributeTableAllocations(SemanticMethod method)
    {
        Dictionary<int, SemanticBlock>? rewritten = null;
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        var entered = method.Blocks.SelectMany(SemanticReachability.Successors).GroupBy(id => id).ToDictionary(group => group.Key, group => group.Count());
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local allocated,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.unknown" or "object_new",
                            Operation: null or RuntimeOperation.ObjectNew,
                            Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "const.lookup", Arguments: [var selector, _, ..] } table, ..]
                        }
                    } allocation)
                {
                    continue;
                }

                // 紧跟着的那句，或调用结束基本块之后唯一后继的第一句。
                var ctorBlock = block;
                var ctorIndex = index + 1;
                if (ctorIndex < block.Statements.Length
                    && block.Statements[ctorIndex] is SemanticStatement.Branch { TargetBlock: var next }
                    && entered.GetValueOrDefault(next) == 1)
                {
                    ctorBlock = blocks[next];
                    ctorIndex = 0;
                }

                if (ctorIndex >= ctorBlock.Statements.Length
                    || ctorBlock.Statements[ctorIndex] is not SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method: { Name: ".ctor", DeclaringType: var constructing },
                            Receiver: SemanticExpression.Local constructed
                        } ctor
                    }
                    || constructed.Id != allocated.Id)
                {
                    continue;
                }

                var arms = new List<SemanticExpression> { selector };
                foreach (var entry in table.Arguments.Skip(1))
                {
                    if (TypeLiteral(entry) is not { } type)
                    {
                        break;
                    }

                    arms.Add(new SemanticExpression.NewObject(type, ctor.Arguments, new TypeConstraint.ManagedReference(type, ctor.Evidence), ctor.Evidence, ctor.ParameterTypes));
                }

                if (arms.Count != table.Arguments.Length)
                {
                    continue;
                }

                var statements = block.Statements.ToBuilder();
                statements[index] = allocation with { Value = table with { Arguments = [.. arms], Type = new TypeConstraint.ManagedReference(constructing, ctor.Evidence) } };
                if (ReferenceEquals(ctorBlock, block))
                {
                    statements.RemoveAt(ctorIndex);
                }
                else
                {
                    (rewritten ??= [])[ctorBlock.Id] = new SemanticBlock(ctorBlock.Id, ctorBlock.Statements.RemoveAt(ctorIndex), ctorBlock.ExceptionSuccessors);
                }

                (rewritten ??= [])[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                break;
            }
        }

        return rewritten is null ? method : SemanticReachability.KeepReachable(method, rewritten);

        static TypeKey? TypeLiteral(SemanticExpression entry) =>
            entry is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && name.StartsWith(MetadataTypePrefix, StringComparison.Ordinal)
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(name, out var assembly, out var fullName)
                ? FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
                : null;
    }

    internal static TypeKey? TypeOfUnknownNew(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        bool followLocals)
    {
        var current = followLocals ? Unwrap(expression, assignments) : expression;
        if (current is SemanticExpression.NewObject { Arguments.Length: 0 } created)
        {
            return created.ObjectType;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "object_new",
                Arguments.Length: >= 1
            } call
            // 已经绑到别的运行时帮手的调用（`Box(klass, &value)`、IsInst、CastClass……）第一实参同样是 klass，
            // 但它不是分配：把装箱载荷当成构造实参就成了 `new Nullable<float>(x)`。
            || call.Operation is not (null or RuntimeOperation.ObjectNew))
        {
            return null;
        }

        // object_new 只吃 klass。后面多出来的实参是 caller-saved 残留，不是第二个类型。
        if (ConstructedTypeOf(call.Arguments[0], assignments) is { } constructed)
        {
            return constructed;
        }

        if (TypeNameOf(call.Arguments[0], assignments) is not { } typeName
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                typeName,
                out var assembly,
                out var fullName))
        {
            return null;
        }

        return FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName);
    }

    /// <summary>
    /// object_new 只吃 klass；同一句里多出来的非占位实参是内联进来的构造参数
    /// （<c>new WaitForSeconds(5f)</c>），不是第二个类型。
    /// </summary>
    private static ImmutableArray<SemanticExpression> InlineArguments(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: > 1
            } call)
        {
            return [];
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = 1; index < call.Arguments.Length; index++)
        {
            var argument = call.Arguments[index];
            if (IsMetadataUsage(argument)
                || Unwrap(argument, assignments) is SemanticExpression.Unknown)
            {
                continue;
            }

            builder.Add(argument);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 拷贝构造 <c>new List&lt;T&gt;(existing)</c>：定义名只有 <c>List`1</c>，
    /// 实参已经是实例化后的 <c>List&lt;T&gt;</c> 时，用实参上的类型补齐。
    /// </summary>
    private static TypeKey Refine(
        TypeKey type,
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (type.IsConstructed || arguments.IsDefaultOrEmpty)
        {
            return type;
        }

        foreach (var argument in arguments)
        {
            var current = Unwrap(argument, assignments);
            if (current.Type is TypeConstraint.ManagedReference { Type: { } source }
                && source.IsConstructed
                && TypeKey.SameDefinition(source, type))
            {
                return source;
            }
        }

        return type;
    }

    private static TypeKey? ConstructedTypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        // 只有 klass 字面量才说明「这是在分配那个类」。一个类型恰好是封闭泛型的对象（`call.unknown(新对象, 字段, 值)`
        // 是完全共享写字段的 write_instance_field_data）不是 klass：当成分配，字段写就成了一句 `new T()`。
        return TypeNameOf(current, assignments) is not null
            && current.Type is TypeConstraint.ManagedReference { Type: { } key } && key.IsConstructed
            ? key
            : null;
    }

    private static string? TypeNameOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return null;
        }

        if (intrinsic.Name.StartsWith(MetadataTypePrefix, StringComparison.Ordinal))
        {
            return intrinsic.Name;
        }

        // TypeHandle 末趟会把 TypeInfo 收成 `typeof:T`。object_new 仍吃 klass，
        // 不认这个前缀就会把 `new Func(...)` 留成 call.unknown(typeof(Func))。
        const string typeofPrefix = "typeof:";
        return intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal)
            ? MetadataTypePrefix + intrinsic.Name[typeofPrefix.Length..]
            : null;
    }

    private static bool TryFindMethodInfo(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int index,
        out string usageName)
    {
        index = -1;
        usageName = "";
        for (var i = arguments.Length - 1; i >= 0; i--)
        {
            var current = Unwrap(arguments[i], assignments);
            if (current is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal))
            {
                index = i;
                usageName = intrinsic.Name;
                // 共享泛型经 rgctx 槽调 .ctor 是 `blr [MethodInfo->methodPointer]`：MethodInfo* 与随后剥出来的
                // methodPointer 同名相邻，隐藏实参从前面那个起。
                while (index > 0
                    && Unwrap(arguments[index - 1], assignments) is SemanticExpression.RuntimeIntrinsic previous
                    && string.Equals(previous.Name, usageName, StringComparison.Ordinal))
                {
                    index--;
                }

                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 委托目标已经是方法组字段 / 具名调用，没有 <c>metadata.method:</c>。
    /// 从尾巴往前跳过 <c>.ctor</c> 函数指针，剩下带 <c>b__</c> 的就是闭包方法。
    /// </summary>
    private static bool TryFindDelegateMethodGroup(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int index,
        out string usageName)
    {
        index = -1;
        usageName = "";
        for (var i = arguments.Length - 1; i >= 0; i--)
        {
            if (IsCtorFunctionPointer(arguments[i], assignments))
            {
                continue;
            }

            if (!TryClosureMethodName(arguments[i], assignments, out var name))
            {
                continue;
            }

            index = i;
            usageName = name;
            return true;
        }

        return false;
    }

    private static bool TryClosureMethodName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string name)
    {
        name = "";
        var current = Unwrap(expression, assignments);
        switch (current)
        {
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                    && IsCompilerGeneratedMethod(intrinsic.Name):
                name = intrinsic.Name;
                return true;
            case SemanticExpression.Field field
                when CompilerGeneratedNames.IsClosureMethodName(field.Key.Name):
                name = field.Key.Name;
                return true;
            case SemanticExpression.Call call
                when CompilerGeneratedNames.IsClosureMethodName(call.Method?.Name ?? call.DisplayName):
                name = call.Method?.Name ?? call.DisplayName ?? "";
                return true;
            default:
                return false;
        }
    }

    private static bool BindDelegateCtor(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        int methodIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out ImmutableArray<SemanticExpression> arguments,
        out ImmutableArray<TypeConstraint> parameterTypes)
    {
        receiver = default!;
        arguments = [];
        parameterTypes = default;
        var allocated = intrinsic.Arguments[..methodIndex];
        if (allocated.Length == 0)
        {
            return false;
        }

        receiver = allocated[0];
        var target = allocated.Length >= 2 ? allocated[1] : allocated[0];
        arguments =
        [
            target,
            UsageOnly(intrinsic.Arguments[methodIndex], assignments)
        ];
        return true;
    }

    /// <summary>
    /// <c>call.indirect(obj, target, method, Delegate._ctor, load(ctor))</c>：
    /// 分配类型已经是委托，尾巴是 .ctor 函数指针。方法组可以是具名实例方法，
    /// 不一定带 <c>b__</c>。
    /// </summary>
    private static bool TryMatchIndirectDelegateCtor(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out ImmutableArray<SemanticExpression> userArguments)
    {
        receiver = default!;
        userArguments = [];
        if (arguments.Length < 3
            || TypeOfUnknownNew(arguments[0], assignments, followLocals: true) is not { } type
            || !DelegateTypes.IsDelegate(type))
        {
            return false;
        }

        var end = arguments.Length;
        while (end > 2 && IsCtorFunctionPointer(arguments[end - 1], assignments))
        {
            end--;
        }

        if (end == arguments.Length || end < 2)
        {
            return false;
        }

        receiver = arguments[0];
        var users = arguments[1..end];
        if (users.Length == 0)
        {
            return false;
        }

        userArguments = users.Length >= 2
            ?
            [
                UsageOnly(users[0], assignments),
                UsageOnly(users[1], assignments)
            ]
            : [UsageOnly(users[0], assignments)];
        return true;
    }

    private static bool IsCtorFunctionPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 1
                } load)
            {
                current = Unwrap(load.Arguments[0], assignments);
                continue;
            }

            break;
        }

        return current switch
        {
            SemanticExpression.Field field => IsCtorFieldName(field.Key.Name),
            SemanticExpression.Call call => IsCtorName(call.Method?.Name ?? call.DisplayName),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name.Contains("::.ctor", StringComparison.Ordinal)
                || IsCtorFieldName(intrinsic.Name),
            _ => false
        };
    }

    private static bool IsCtorFieldName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = name;
        var dot = simple.LastIndexOf('.');
        if (dot >= 0)
        {
            simple = simple[(dot + 1)..];
        }

        return simple is ".ctor" or "_ctor" or "ctor"
            || name.EndsWith(".ctor", StringComparison.Ordinal)
            || name.EndsWith("._ctor", StringComparison.Ordinal);
    }

    private static bool IsLocal(
        SemanticExpression expression,
        int id,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.Local local)
            {
                return false;
            }

            if (local.Id == id)
            {
                return true;
            }

            // 只穿过 `x20 = x0` 这种改名，不能把 x0 再解成 object_new——
            // 否则接收者对不上「刚分配的那个局部」。
            if (!assignments.TryGetValue(local.Id, out var definition)
                || definition is not SemanticExpression.Local copy)
            {
                return false;
            }

            current = copy;
        }

        return false;
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    /// <summary>
    /// 委托 NewObject 里的 MethodInfo 槽只留 usage 名。后续代入有时会把指针局部
    /// 再塞回来（<c>metadata.method:OnFoo(x24)</c>），死局部删不掉。
    /// </summary>
    private static SemanticMethod StripMethodInfoChildren(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (RewriteMethodInfoChildren(statements[index]) is { } next
                    && !ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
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

    private static SemanticStatement? RewriteMethodInfoChildren(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign
                when RewriteMethodInfoChildren(assign.Value) is { } value
                    && !ReferenceEquals(value, assign.Value) =>
                assign with { Value = value },
            SemanticStatement.Expression expression
                when RewriteMethodInfoChildren(expression.Value) is { } value
                    && !ReferenceEquals(value, expression.Value) =>
                expression with { Value = value },
            SemanticStatement.Return { Value: { } returned } ret
                when RewriteMethodInfoChildren(returned) is { } value
                    && !ReferenceEquals(value, returned) =>
                ret with { Value = value },
            _ => statement
        };

    private static SemanticExpression RewriteMethodInfoChildren(SemanticExpression expression)
    {
        if (expression is SemanticExpression.NewObject created)
        {
            var arguments = created.Arguments.ToBuilder();
            var changed = false;
            for (var index = 0; index < arguments.Count; index++)
            {
                var next = UsageOnly(arguments[index], ImmutableDictionary<int, SemanticExpression>.Empty);
                if (ReferenceEquals(next, arguments[index]))
                {
                    continue;
                }

                arguments[index] = next;
                changed = true;
            }

            if (changed)
            {
                return created with { Arguments = arguments.ToImmutable() };
            }
        }

        return expression;
    }

    /// <summary>
    /// MethodInfo 槽的语义是 usage 名。指针子树（页、位移、已经 load 出来的局部）
    /// 是运行期怎么取到它，折进 <c>new Action(this.OnFoo)</c> 之后没人再读，
    /// 留着只会挡住死局部删除。
    /// </summary>
    private static SemanticExpression UsageOnly(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
            && !intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return intrinsic with { Arguments = [] };
        }

        // 顺着局部代入进来的必须是纯表达式。实参若是另一次分配 / 调用的结果（闭包对象传给委托 .ctor），
        // 把那次调用抄进实参会让原来的局部失去使用者、连同它的 `new` 和字段写一起被当死代码删掉。
        return IsPureInlinable(current) ? current : expression;
    }

    private static bool IsPureInlinable(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Unknown or SemanticExpression.Await or SemanticExpression.Lambda => false,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("metadata.", StringComparison.Ordinal)
                || name.StartsWith("got.", StringComparison.Ordinal)
                || name.StartsWith("load.", StringComparison.Ordinal)
                || name.StartsWith("ptr.", StringComparison.Ordinal)
                || name.StartsWith("arm64.", StringComparison.Ordinal)
                || name.StartsWith("runtime.", StringComparison.Ordinal)
                || name.StartsWith("typeof", StringComparison.Ordinal),
            _ => true
        });

    private static bool IsDelegateConstruction(
        ImmutableArray<SemanticExpression> arguments,
        int methodIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        string usage)
    {
        if (IsCompilerGeneratedMethod(usage))
        {
            return true;
        }

        return methodIndex >= 1
            && TypeOfUnknownNew(arguments[0], assignments, followLocals: true) is { } type
            && DelegateTypes.IsDelegate(type);
    }

    private static bool IsCompilerGeneratedMethod(string usage) =>
        usage.Contains("b__", StringComparison.Ordinal)
        || usage.Contains("<>c", StringComparison.Ordinal);

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));

    /// <summary>
    /// 字段上的 <c>il2cpp_codegen_object_new</c>。主循环只认局部目标，寄存器复用
    /// 会留下 <c>field = call.unknown(typeof(List))</c>，随后又被同一个 SSA 局部
    /// （常常是别的 <c>List&lt;U&gt;</c>）覆盖。
    ///
    /// 后面那次写入已经是字段类型时，丢掉 object_new。类型同定义但泛型实参不同时，
    /// 按字段的封闭类型重写，不要发明第二个集合。extras 多于 1 个是 caller-saved
    /// 残留，不能当成 <c>new List(2f, v1, 0.05f)</c>。
    /// </summary>
    private static AllocationCtorFoldingResult DropStaleObjectNewWrites(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        var assignments = SingleAssignments(method);
        var rewritten = method.Blocks.ToDictionary(block => block.Id);
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var i = 0; i < statements.Count; i++)
            {
                if (statements[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field field
                    } assign
                    || !IsObjectNewLike(
                        assign.Value,
                        assignments,
                        DeclaredType(field, fields),
                        out var allocatedType))
                {
                    continue;
                }

                var later = FindLaterFieldAssign(statements, i, field);
                var laterCreated = later >= 0
                    && statements[later] is SemanticStatement.Assign laterAssign
                        ? AsNewObject(laterAssign.Value, assignments)
                        : null;
                var fieldType = DeclaredType(field, fields);

                if (laterCreated is { } matching
                    && (fieldType is null || SameClosedType(matching.ObjectType, fieldType.Value)))
                {
                    statements.RemoveAt(i);
                    i--;
                    folded++;
                    changed = true;
                    continue;
                }

                if (laterCreated is { } sibling
                    && fieldType is { } same
                    && same.IsConstructed
                    && TypeKey.SameDefinition(sibling.ObjectType, same)
                    && !SameClosedType(sibling.ObjectType, same))
                {
                    statements[i] = assign with
                    {
                        Value = Constructed(same, sibling.Arguments, assign.Evidence),
                    };
                    statements.RemoveAt(later);
                    folded++;
                    changed = true;
                    continue;
                }

                if (fieldType is not { } constructed
                    || !constructed.IsConstructed
                    || later < 0
                        && !TypeKey.SameDefinition(allocatedType, constructed)
                        && assign.Value is not SemanticExpression.RuntimeIntrinsic
                        {
                            Arguments.Length: 0
                        })
                {
                    continue;
                }

                var arguments = laterCreated is { } reuse
                    && TypeKey.SameDefinition(reuse.ObjectType, constructed)
                    ? reuse.Arguments
                    : InventedFieldCtorArguments(assign.Value, assignments);
                statements[i] = assign with
                {
                    Value = Constructed(constructed, arguments, assign.Evidence),
                };
                if (later >= 0)
                {
                    statements.RemoveAt(later);
                }

                folded++;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        var closed = RewriteClosedCollectionWrites(current, fields);
        var pruned = DropUnreadConstructedAllocations(closed.Method);
        return new AllocationCtorFoldingResult(
            pruned.Method,
            folded + closed.Folded + pruned.Folded);
    }

    /// <summary>
    /// 字段已经是 <c>new T</c> 之后，寄存器复用还会写出同定义但封闭类型不同的
    /// 覆盖，或叠一句无参 <c>new T()</c> 再被 <c>new T(n)</c> 盖住。
    /// </summary>
    private static AllocationCtorFoldingResult RewriteClosedCollectionWrites(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        var assignments = SingleAssignments(method);
        var mentions = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());

        // 值经局部抄过来时（`x = new T(…); f = x;`），局部一定只有定义和这一次读：局部还有别的读就是同一颗值，这里再 new 一遍就多分配了一次
        // （g2 DeformMesh 只构造了三个 NativeArray，`job.vertices = array` 写成了第四次 new）。
        bool OnlyReadHere(SemanticExpression value)
        {
            for (var depth = 0; depth < 8 && value is SemanticExpression.Local local; depth++)
            {
                if (mentions.GetValueOrDefault(local.Id) != 2 || !assignments.TryGetValue(local.Id, out var next))
                {
                    return false;
                }

                value = next;
            }

            return true;
        }

        var rewritten = method.Blocks.ToDictionary(block => block.Id);
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var i = 0; i < statements.Count; i++)
            {
                if (statements[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field field
                    } assign
                    || AsNewObject(assign.Value, assignments) is not { } created
                    || DeclaredType(field, fields) is not { } fieldType
                    || !fieldType.IsConstructed
                    || !TypeKey.SameDefinition(created.ObjectType, fieldType))
                {
                    continue;
                }

                if (!SameClosedType(created.ObjectType, fieldType) && OnlyReadHere(assign.Value))
                {
                    statements[i] = assign with
                    {
                        Value = Constructed(fieldType, created.Arguments, assign.Evidence) with { ParameterTypes = created.ParameterTypes },
                    };
                    created = (SemanticExpression.NewObject)((SemanticStatement.Assign)statements[i]).Value;
                    folded++;
                    changed = true;
                }

                var later = FindLaterFieldAssign(statements, i, field);
                if (later < 0
                    || statements[later] is not SemanticStatement.Assign laterAssign
                    || AsNewObject(laterAssign.Value, assignments) is not { } laterCreated
                    || !TypeKey.SameDefinition(laterCreated.ObjectType, fieldType))
                {
                    continue;
                }

                if (!SameClosedType(laterCreated.ObjectType, fieldType))
                {
                    statements.RemoveAt(later);
                    folded++;
                    changed = true;
                    continue;
                }

                if (laterCreated.Arguments.Length > created.Arguments.Length)
                {
                    statements.RemoveAt(i);
                    i--;
                    folded++;
                    changed = true;
                    continue;
                }

                statements.RemoveAt(later);
                folded++;
                changed = true;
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
            ? new AllocationCtorFoldingResult(method, 0)
            : new AllocationCtorFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// <c>object_new</c> + <c>.ctor</c> 折到一个局部之后，调用点常还留着同一份
    /// <c>call.unknown(typeof(T))</c>：lambda 已经是 <c>() => …</c>，Enqueue 仍吃
    /// 裸分配。AAPCS64 / il2cpp 里这不是第二次 <c>new</c>，只是分配寄存器的残渣。
    /// 同一条到达链上已有 <c>new T</c> / lambda 就用那个局部；普通引用类型再收成
    /// 无参 <c>new T()</c>。委托没有无参构造，对不上局部就不动。
    /// </summary>
    private static AllocationCtorFoldingResult ReplaceLeftoverObjectNewUses(SemanticMethod method)
    {
        var assignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var reaching = new List<(TypeKey Type, SemanticExpression Value)>();
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteLeftoverObjectNew(statement, reaching, assignments, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
                RememberConstructed(next, reaching);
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
            ? new AllocationCtorFoldingResult(method, 0)
            : new AllocationCtorFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement RewriteLeftoverObjectNew(
        SemanticStatement statement,
        IReadOnlyList<(TypeKey Type, SemanticExpression Value)> reaching,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign { Value: var allocated } assign
            && IsBareObjectNew(allocated, assignments, out _))
        {
            return assign;
        }

        var added = 0;
        var next = SemanticExpressionMap.Map(statement, expression =>
        {
            var replaced = ReplaceBareObjectNew(expression, reaching, assignments);
            if (!ReferenceEquals(replaced, expression))
            {
                added++;
            }

            return replaced;
        });
        folded += added;
        return next;
    }

    private static SemanticExpression ReplaceBareObjectNew(
        SemanticExpression expression,
        IReadOnlyList<(TypeKey Type, SemanticExpression Value)> reaching,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!IsBareObjectNew(expression, assignments, out var type))
        {
            return expression;
        }

        if (TryReachingConstructed(type, reaching) is { } constructed)
        {
            return constructed;
        }

        if (IsNotConstructible(type)
            || DelegateTypes.IsDelegate(type))
        {
            return expression;
        }

        return new SemanticExpression.NewObject(
            type,
            [],
            new TypeConstraint.ManagedReference(type, expression.Evidence),
            expression.Evidence);
    }

    private static bool IsBareObjectNew(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out TypeKey type)
    {
        type = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "object_new"
            } call
            || TryFindMethodInfo(call.Arguments, assignments, out _, out _))
        {
            return false;
        }

        if (TypeOfUnknownNew(expression, assignments, followLocals: false) is not { } allocated)
        {
            return false;
        }

        type = allocated;
        return true;
    }

    private static SemanticExpression? TryReachingConstructed(
        TypeKey type,
        IReadOnlyList<(TypeKey Type, SemanticExpression Value)> reaching)
    {
        for (var index = reaching.Count - 1; index >= 0; index--)
        {
            var candidate = reaching[index];
            if (TypeKey.SameDefinition(candidate.Type, type)
                || candidate.Type == type)
            {
                return candidate.Value;
            }
        }

        return null;
    }

    private static void RememberConstructed(
        SemanticStatement statement,
        List<(TypeKey Type, SemanticExpression Value)> reaching)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: var value
            })
        {
            return;
        }

        switch (value)
        {
            case SemanticExpression.NewObject created:
                reaching.Add((created.ObjectType, local));
                break;
            case SemanticExpression.Lambda lambda:
                if (lambda.DelegateType is { } delegateType)
                {
                    reaching.Add((delegateType, local));
                }
                else if (lambda.Type is TypeConstraint.ManagedReference { Type: { } named })
                {
                    reaching.Add((named, local));
                }

                break;
        }
    }

    /// <summary>
    /// 字段改写成独立的 <c>new List&lt;T&gt;()</c> 之后，原来那个 SSA 临时还留着一次
    /// <c>object_new</c>。没人读的封闭泛型分配是寄存器复用的残渣，不是源码里多出来的
    /// <c>new GameObject()</c>。
    /// </summary>
    private static AllocationCtorFoldingResult DropUnreadConstructedAllocations(
        SemanticMethod method)
    {
        var read = ReadLocals(method);
        var rewritten = method.Blocks.ToDictionary(block => block.Id);
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                    && !read.Contains(local.Id)
                    && IsDroppableConstructedAllocation(assign.Value))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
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
            ? new AllocationCtorFoldingResult(method, 0)
            : new AllocationCtorFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<int> ReadLocals(SemanticMethod method)
    {
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var expressions = statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local
            } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement);
            foreach (var local in expressions.OfType<SemanticExpression.Local>())
            {
                read.Add(local.Id);
            }
        }

        return read;
    }

    private static bool IsDroppableConstructedAllocation(SemanticExpression value) =>
        value is SemanticExpression.NewObject created
        && created.ObjectType.IsConstructed
        && created.Arguments.All(argument => argument is SemanticExpression.Constant);

    private static bool IsObjectNewLike(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        TypeKey? fieldType,
        out TypeKey allocatedType)
    {
        allocatedType = default;
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown"
            } call
            || TryFindMethodInfo(call.Arguments, assignments, out _, out _))
        {
            return false;
        }

        if (call.Arguments.Length == 0)
        {
            if (fieldType is not { } constructed || !constructed.IsConstructed)
            {
                return false;
            }

            allocatedType = constructed;
            return true;
        }

        if (TypeOfUnknownNew(value, assignments, followLocals: true) is not { } type)
        {
            return false;
        }

        for (var i = 1; i < call.Arguments.Length; i++)
        {
            if (TypeOfUnknownNew(call.Arguments[i], assignments, followLocals: true) is not null)
            {
                return false;
            }
        }

        allocatedType = type;
        return true;
    }

    private static TypeKey? DeclaredType(
        SemanticExpression.Field field,
        IInstanceFieldLookup? fields)
    {
        // 寄存器复用会把 List<Material> 写到 List<Color> 字段上，表达式类型跟着
        // SSA 走。字段自己的封闭类型只在 metadata 里。
        if (fields?.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name)
            is { Type: var looked }
            && TypeKeyOf(looked) is { } metadata
            && metadata.IsConstructed)
        {
            return metadata;
        }

        if (TypeKeyOf(field.Type) is { } declared && declared.IsConstructed)
        {
            return declared;
        }

        return null;
    }

    private static TypeKey? TypeKeyOf(TypeConstraint constraint) =>
        constraint switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            _ => null
        };

    /// <summary>
    /// <see cref="TypeKey"/> 的 record 相等会把 <c>default</c> 泛型实参和空数组当成不同。
    /// 封闭类型只比较定义名和实参链。
    /// </summary>
    private static bool SameClosedType(TypeKey left, TypeKey right)
    {
        if (!TypeKey.SameDefinition(left, right)
            || left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameClosedType(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static int FindLaterFieldAssign(
        ImmutableArray<SemanticStatement>.Builder statements,
        int objectNewIndex,
        SemanticExpression.Field field)
    {
        for (var i = objectNewIndex + 1; i < statements.Count; i++)
        {
            if (statements[i] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field other
                }
                && SameFieldTarget(field, other))
            {
                return i;
            }
        }

        return -1;
    }

    private static bool SameFieldTarget(
        SemanticExpression.Field left,
        SemanticExpression.Field right) =>
        left.IsStatic == right.IsStatic
        && string.Equals(left.Key.Name, right.Key.Name, StringComparison.Ordinal)
        && TypeKey.SameDefinition(left.Key.DeclaringType, right.Key.DeclaringType)
        && SameReceiver(left.Receiver, right.Receiver);

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            _ => IsThisLike(left) && IsThisLike(right)
        };

    private static bool IsThisLike(SemanticExpression? expression) =>
        expression is SemanticExpression.Parameter { Name: "this" }
        || expression is SemanticExpression.Parameter { Index: -1 }
        || expression is SemanticExpression.Local { PreferredName: "this" };

    private static SemanticExpression.NewObject? AsNewObject(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(value, assignments) as SemanticExpression.NewObject;

    private static ImmutableArray<SemanticExpression> InventedFieldCtorArguments(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var extras = InlineArguments(value, assignments);
        return extras.Length == 1 ? extras : [];
    }

    private static SemanticExpression.NewObject Constructed(
        TypeKey type,
        ImmutableArray<SemanticExpression> arguments,
        EvidenceSet evidence) =>
        new(
            type,
            arguments,
            new TypeConstraint.ManagedReference(type, evidence),
            evidence);

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }
}
