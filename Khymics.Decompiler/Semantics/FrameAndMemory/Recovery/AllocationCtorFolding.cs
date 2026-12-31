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
    internal const string UninitializedName = "GetUninitializedObject";
    private const string MetadataTypePrefix = "metadata.type:";
    private const string MetadataMethodPrefix = "metadata.method:";

    public static AllocationCtorFoldingResult Apply(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = DistributeTableAllocations(method, out var distributed);
        var assignments = SingleAssignments(method);
        JointSolver.ConstructionFacts.BindClassLocals(method, fields, assignments);
        var merged = SinkMergedAllocations(method, resolver, fields, assignments);
        if (merged.Folded > 0)
        {
            var rest = Apply(merged.Method, resolver, fields);
            return rest with { Folded = rest.Folded + merged.Folded + distributed };
        }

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

                if (TryFindAllocation(statements[index], method, assignments, resolver, fields) is not { } allocation)
                {
                    continue;
                }

                if (statements[index] is SemanticStatement.Assign { Value: SemanticExpression.Local }
                    && copiedAllocationSites.GetValueOrDefault(allocation.LocalId) > 1)
                {
                    continue;
                }

                if (IsNotConstructible(allocation.Type, fields))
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
                    && deadAssign.Value is SemanticExpression.RuntimeIntrinsic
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
        var bound = JointSolver.ConstructionFacts.Bind(stripped, fields, SingleAssignments(stripped));
        var withStrings = FoldStringConstructors(bound.Method, out var stringFolded);
        return new AllocationCtorFoldingResult(withStrings, distributed + folded + bound.Folded + stringFolded);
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
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var prunedNullChecks = PruneFreshAllocationNullChecks(method, assignments);
        var foldedNullChecks = 0;
        if (!ReferenceEquals(prunedNullChecks, method))
        {
            method = prunedNullChecks;
            assignments = SemanticDefinitions.Collect(method);
            foldedNullChecks = 1;
        }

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
                    || IsNotConstructible(armAllocations.Type, fields)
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
            return (method, foldedNullChecks);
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

        return (SemanticReachability.KeepReachable(method, rewritten), replaced.Count + foldedNullChecks);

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

    /// <summary>
    /// IL2CPP 中 <c>Object::New</c> / <c>GetUninitializedObject</c> 返回的对象引用恒非空（内存不足在运行时内抛异常）；
    /// 若单次新分配局部紧接着被生成的隐式判空分支（<c>x == 0</c> / <c>x != 0</c>）阻断，将该条件跳转直接折叠到非空后继，
    /// 使其不再伪装成额外读取者阻断跨分支 <c>SinkMergedAllocations</c>。
    /// </summary>
    private static SemanticMethod PruneFreshAllocationNullChecks(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var freshNonNull = new HashSet<int>();
        foreach (var (localId, rhs) in assignments)
        {
            if (TypeOfUnknownNew(rhs, assignments, followLocals: false) is not null)
            {
                freshNonNull.Add(localId);
            }
        }

        if (freshNonNull.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.IsDefaultOrEmpty
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || TryEvaluateFreshNonNullCondition(branch.Condition, freshNonNull) is not { } truth)
            {
                continue;
            }

            var taken = truth ? branch.TrueBlock : branch.FalseBlock;
            var stmts = block.Statements.SetItem(
                block.Statements.Length - 1,
                new SemanticStatement.Branch(taken, branch.Evidence));
            rewritten[block.Id] = block with { Statements = stmts };
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool? TryEvaluateFreshNonNullCondition(SemanticExpression condition, HashSet<int> freshNonNull)
    {
        static bool IsZeroOrNull(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: null }
            || SemanticConstants.TryInt64(expr, out var v) && v == 0;

        static bool IsFreshLocal(SemanticExpression expr, HashSet<int> fresh) =>
            expr is SemanticExpression.Local loc && fresh.Contains(loc.Id)
            || expr is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local innerLoc } && fresh.Contains(innerLoc.Id);

        return condition switch
        {
            SemanticExpression.Unary { Operator: "!", Operand: var inner } =>
                TryEvaluateFreshNonNullCondition(inner, freshNonNull) is { } b ? !b : null,
            SemanticExpression.Binary { Operator: "==" or "eq", Left: var l, Right: var r }
                when (IsFreshLocal(l, freshNonNull) && IsZeroOrNull(r)) || (IsFreshLocal(r, freshNonNull) && IsZeroOrNull(l)) => false,
            SemanticExpression.Binary { Operator: "!=" or "ne", Left: var l, Right: var r }
                when (IsFreshLocal(l, freshNonNull) && IsZeroOrNull(r)) || (IsFreshLocal(r, freshNonNull) && IsZeroOrNull(l)) => true,
            _ => null
        };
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

        bool MentionsRead(SemanticExpression expr)
        {
            var visitedExprLocals = new HashSet<int>();
            var stack = new Stack<SemanticExpression>();
            stack.Push(expr);
            while (stack.TryPop(out var cur))
            {
                foreach (var local in SemanticExpressionWalk.All(cur).OfType<SemanticExpression.Local>())
                {
                    if (read.Contains(local.Id))
                    {
                        return true;
                    }

                    if (visitedExprLocals.Add(local.Id)
                        && visitedExprLocals.Count <= 16
                        && assignments.TryGetValue(local.Id, out var def))
                    {
                        stack.Push(def);
                    }
                }
            }

            return false;
        }

        static bool IsMemoryWriteCall(SemanticExpression callExpr, out SemanticExpression dst)
        {
            if (callExpr is SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memset", Arguments.IsDefault: false, Arguments.Length: >= 1 } ri)
            {
                dst = ri.Arguments[0];
                return true;
            }

            if (callExpr is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" }, Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlockUnaligned" or "InitBlock" },
                    Arguments.IsDefault: false,
                    Arguments.Length: >= 1
                } unsafeCall)
            {
                dst = unsafeCall.Arguments[0];
                return true;
            }

            dst = null!;
            return false;
        }

        bool Assigns(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local target } => read.Contains(target.Id),
                SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference } assign => MentionsRead(assign.Target),
                SemanticStatement.StoreIntrinsic store => StoreDestinationMentions(store, MentionsRead),
                SemanticStatement.Expression { Value: var exprVal } when IsMemoryWriteCall(exprVal, out var dst) => MentionsRead(dst),
                SemanticStatement.Assign { Value: var assignVal } when IsMemoryWriteCall(assignVal, out var dst) => MentionsRead(dst),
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

    private static bool StoreDestinationMentions(SemanticStatement.StoreIntrinsic store, Func<SemanticExpression, bool> mentionsRead)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        var destIndex = store.Name == "store.compound" && store.Arguments.Length >= 3 ? 2 : 1;
        return destIndex < store.Arguments.Length && mentionsRead(store.Arguments[destIndex]);
    }

    private static Allocation? TryFindAllocation(
        SemanticStatement statement,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields)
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

        // helper 地址对不上、或 TypeInfo* 槽未解开（如剥离 / 运行时数据段保护下退化为 GetUninitializedObject(load.unknown) 或 object_new(load.unknown)）时，
        // 从分配点外层强转类型、局部类型、下游使用点与随后的具名 .ctor 联合推断具体分配类型。
        if (IsUnresolvedObjectAllocation(assign.Value, assignments, out var castHint)
            && InferAllocatedType(method, local, castHint, assignments, resolver, fields) is { } inferred)
        {
            return new Allocation(local.Id, assign.Target, inferred, [], assign.Evidence);
        }

        return null;
    }

    private static bool IsUnresolvedObjectAllocation(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out TypeKey? castHint)
    {
        castHint = null;
        var current = value;
        while (current is SemanticExpression.Unary { Operator: "cast" or "as" } unary)
        {
            if (castHint is null && unary.Type is TypeConstraint.ManagedReference { Type: { } hinted })
            {
                castHint = hinted;
            }
            current = unary.Operand;
        }

        current = Unwrap(current, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "object_new",
                Arguments.Length: 0
            })
        {
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "object_new",
                Operation: null or RuntimeOperation.ObjectNew,
                Arguments: [var arg]
            }
            && IsOpaqueMetadataLoad(arg, assignments))
        {
            return true;
        }

        if (current is SemanticExpression.Call
            {
                Receiver: null,
                Method: { Name: "GetUninitializedObject" },
                Arguments: [var typeArg]
            }
            && IsOpaqueTypeArgument(typeArg, assignments))
        {
            return true;
        }

        return false;
    }

    private static bool IsOpaqueTypeArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "cast" or "as" } unary)
        {
            current = unary.Operand;
        }
        if (current is SemanticExpression.Call { Receiver: null, Method: { Name: "GetTypeFromHandle" }, Arguments: [var handle] })
        {
            current = handle;
        }
        return IsOpaqueMetadataLoad(current, assignments);
    }

    private static bool IsOpaqueMetadataLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Kind: SemanticIntrinsicKind.LoadUnknown,
            MarksReference: false
        };

    /// <summary>
    /// 基元和数组都不是用构造函数造出来的。
    ///
    /// 类型槽认得越准，撞进这条路的形状就越多：<c>il2cpp_array_new(T[] 的 TypeInfo, n)</c>
    /// 会折成 <c>new T[](n)</c>，某个解析成 <c>long</c> 的槽会折成 <c>new long(x)</c>——
    /// 两个都不是合法 C#。数组分配自有 ArrayNew 一路。
    /// </summary>
    private static bool IsNotConstructible(TypeKey type, IInstanceFieldLookup? fields = null) =>
        ManagedArrayType.RankOf(type.Name) >= 1
        || (string.Equals(type.Namespace, "System", StringComparison.Ordinal)
            && Primitives.Contains(type.Name))
        || fields?.IsAbstractType(type) == true
        || fields?.IsInterface(type) == true;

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
        SemanticExpression.Local allocatedLocal,
        TypeKey? castHint,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IInstanceFieldLookup? fields)
    {
        var localId = allocatedLocal.Id;
        var localHint = castHint
            ?? (allocatedLocal.Type is TypeConstraint.ManagedReference { Type: { } lt } ? lt : (TypeKey?)null);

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

                if (IsDelegateCtorArguments(arguments, assignments))
                {
                    if (localHint is { } hintedDelegate && IsConcreteDelegate(hintedDelegate))
                    {
                        return hintedDelegate;
                    }
                    if (InferDelegateType(method, localId, assignments, resolver) is { } delegateType)
                    {
                        return delegateType;
                    }
                }

                if (CtorOwner(value) is { } owner
                    && !(owner is { Namespace: "System", Name: "Object" or "Delegate" or "MulticastDelegate" })
                    && !IsNotConstructible(owner, fields)
                    && (owner.Arity == 0 || owner.IsConstructed))
                {
                    if (localHint is { } hinted && !(hinted is { Namespace: "System", Name: "Object" }))
                    {
                        if (JointSolver.BoxingFacts.Reconcile(owner, hinted) is { } reconciled
                            && !IsNotConstructible(reconciled, fields))
                        {
                            return reconciled;
                        }
                    }
                    else
                    {
                        return owner;
                    }
                }

                if (arguments.Length == 1
                    && TrySzArrayElement(arguments[0].Type, out var element)
                    && HasEnumeratorUse(method, localId, assignments))
                {
                    return new TypeKey(
                        SemanticLayoutHelper.CoreLibAssembly(method),
                        "System.Collections.Generic",
                        "List`1",
                        [element]);
                }
            }
        }

        return null;
    }

    private static bool IsConcreteDelegate(TypeKey type) =>
        DelegateTypes.IsDelegate(type)
        && !(type is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" })
        && (type.Arity == 0 || type.IsConstructed);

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
        bool Observe(TypeKey candidate)
        {
            if (!IsConcreteDelegate(candidate))
            {
                return true;
            }
            if (found is { } existing && !TypeKey.SameDefinition(existing, candidate))
            {
                found = null;
                return false;
            }
            found = candidate;
            return true;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var rhs }
                && IsLocal(rhs, localId, assignments)
                && DelegateTypeKey(target.Type) is { } storedType
                && !Observe(storedType))
            {
                return null;
            }
            if (statement is SemanticStatement.Return { Value: { } returned }
                && IsLocal(returned, localId, assignments)
                && DelegateTypeKey(method.ReturnType) is { } returnType
                && !Observe(returnType))
            {
                return null;
            }
        }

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

                if (!Observe(type))
                {
                    return null;
                }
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
                    && !SameTypeOrNestedDefinition(owner, allocatedType))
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
    /// 兼容嵌套类型分隔符与 IL2CPP 元数据空命名空间差异：
    /// <c>metadata.type:Asm:Ns.Outer.&lt;Foo&gt;d__32</c> 拆出的 <see cref="TypeKey"/> 把 <c>Ns.Outer</c> 留在命名空间段，
    /// 而 metadata 方法表里的嵌套 <c>DeclaringType</c> 常为 <c>Ns.Outer/Inner</c>、<c>Ns.Outer+Inner</c> 或空命名空间下的 <c>&lt;Foo&gt;d__32</c>。
    /// 注意尖括号位于类型名开头（编译器生成状态机/闭包名）时不是泛型实参列表，不可截断。
    /// </summary>
    private static bool SameTypeOrNestedDefinition(TypeKey left, TypeKey right)
    {
        if (TypeKey.SameDefinition(left, right))
        {
            return true;
        }

        if (!string.IsNullOrEmpty(left.Assembly)
            && !string.IsNullOrEmpty(right.Assembly)
            && !string.Equals(left.Assembly, right.Assembly, StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        static string StripGenericTail(string value)
        {
            if (value.EndsWith('>') && value.LastIndexOf('<') is > 0 and var open)
            {
                var prev = value[open - 1];
                if (prev != '.' && prev != '/' && prev != '+')
                {
                    return value[..open];
                }
            }

            return value;
        }

        var leftNorm = StripGenericTail(left.FullName.Replace('/', '.').Replace('+', '.'));
        var rightNorm = StripGenericTail(right.FullName.Replace('/', '.').Replace('+', '.'));
        if (string.Equals(leftNorm, rightNorm, StringComparison.Ordinal))
        {
            return true;
        }

        // IL2CPP 嵌套类型在方法表 DeclaringType 中常省略外围类名（Namespace 为空或仅为顶层命名空间，Name 为嵌套短名，
        // 如 owner=(OrbCreationExtensions, <Foo>d__32) vs allocatedType=(OrbCreationExtensions.Outer, <Foo>d__32)），
        // 或一侧将编译器生成的尖括号清洗为下划线（_Foo_d__32）。
        static string NormalizeCompilerLeaf(string leaf) =>
            StripGenericTail(leaf.Replace('/', '.').Replace('+', '.')).Replace('<', '_').Replace('>', '_');

        var leftLeaf = NormalizeCompilerLeaf(left.Name);
        var rightLeaf = NormalizeCompilerLeaf(right.Name);
        var leftNormSanitized = leftNorm.Replace('<', '_').Replace('>', '_');
        var rightNormSanitized = rightNorm.Replace('<', '_').Replace('>', '_');
        if (string.Equals(leftNormSanitized, rightNormSanitized, StringComparison.Ordinal))
        {
            return true;
        }

        if (rightNormSanitized.EndsWith("." + leftLeaf, StringComparison.Ordinal)
            && (string.IsNullOrEmpty(left.Namespace)
                || rightNormSanitized.StartsWith(left.Namespace.Replace('/', '.').Replace('+', '.') + ".", StringComparison.Ordinal)))
        {
            return true;
        }

        if (leftNormSanitized.EndsWith("." + rightLeaf, StringComparison.Ordinal)
            && (string.IsNullOrEmpty(right.Namespace)
                || leftNormSanitized.StartsWith(right.Namespace.Replace('/', '.').Replace('+', '.') + ".", StringComparison.Ordinal)))
        {
            return true;
        }

        return false;
    }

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
    private static SemanticMethod DistributeTableAllocations(SemanticMethod method, out int distributed)
    {
        distributed = 0;
        Dictionary<int, SemanticBlock>? rewritten = null;
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        var entered = method.Blocks.SelectMany(SemanticReachability.Successors).GroupBy(id => id).ToDictionary(group => group.Key, group => group.Count());
        foreach (var original in method.Blocks)
        {
            var block = rewritten?.GetValueOrDefault(original.Id) ?? original;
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
                    && next != block.Id && entered.GetValueOrDefault(next) == 1)
                {
                    ctorBlock = rewritten?.GetValueOrDefault(next) ?? blocks[next];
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
                    if (JointSolver.ConstructionFacts.ClassLiteral(entry) is not { } type)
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
                distributed++;
                break;
            }
        }

        return rewritten is null ? method : SemanticReachability.KeepReachable(method, rewritten);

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

        // 反内联（CalleeOutliningFolding）晚趟才把状态机等 `.ctor` 折成具名调用时，先前的 `LeftoverAllocationFolding`
        // 已将裸分配收成 `(T)RuntimeHelpers.GetUninitializedObject(typeof(T))`：此处同样识别其分配类型以便合成为 `new T(...)`。
        return current is SemanticExpression.RuntimeIntrinsic { Arguments.Length: > 0 } call
            ? JointSolver.ConstructionFacts.AllocationType(call,
                JointSolver.ConstructionFacts.ClassOperand(call.Arguments[0], assignments))
            : JointSolver.ConstructionFacts.UninitializedType(current, assignments);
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

    /// <summary>
    /// 把 IL2CPP <c>String::RedirectToCreateString</c> 重定向的 <c>String.CreateString</c> / 空接收者 <c>String..ctor</c>
    /// 统一还原为 <c>new string(...)</c>（兼容 DAE 省略 <c>mov x0, xzr</c> 的非空残留接收者与 <c>Il2CppChar</c> 16 位字符形参）。
    /// </summary>
    public static SemanticMethod FoldStringConstructors(SemanticMethod method) =>
        FoldStringConstructors(method, out _);

    private static SemanticMethod FoldStringConstructors(SemanticMethod method, out int folded)
    {
        ArgumentNullException.ThrowIfNull(method);
        var count = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.Call call && TryCreateStringObject(call) is { } created)
            {
                count++;
                return created;
            }

            return expression;
        });
        folded = count;
        return count == 0 ? method : rewritten;
    }

    private static SemanticExpression? TryCreateStringObject(SemanticExpression.Call call)
    {
        var isCreateString = (call.Method?.Name ?? call.DisplayName) == "CreateString";
        if (!IsStringConstructorCall(call) || (!isCreateString && !IsNullStringReceiver(call.Receiver)))
        {
            return null;
        }

        var arguments = StripTrailingMethodInfo(call.Arguments);
        var parameters = call.ParameterTypes;
        if (!parameters.IsDefaultOrEmpty
            && parameters.Length > 0
            && parameters.Length < arguments.Length)
        {
            arguments = arguments[..parameters.Length];
        }

        if (IsStringCharCountOverload(arguments, parameters))
        {
            arguments = arguments.SetItem(0, CoerceToChar(arguments[0]));
        }

        var type = call.Method?.DeclaringType is { Name: "String", Namespace: "System" } declared
            ? declared
            : new TypeKey("mscorlib.dll", "System", "String");
        return new SemanticExpression.NewObject(type, arguments, call.Type, call.Evidence);
    }

    private static bool IsStringConstructorCall(SemanticExpression.Call call) =>
        call.Method is { } method
            ? method.Name is "CreateString" or ".ctor"
              && method.DeclaringType.Name == "String"
              && method.DeclaringType.Namespace == "System"
            : call.DisplayName is "CreateString" or ".ctor"
              && call.Type is TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } };

    private static bool IsNullStringReceiver(SemanticExpression? receiver) =>
        receiver is SemanticExpression.Constant { Value: null }
        || (receiver is not null
            && SemanticConstants.TryInt64(receiver, out var value)
            && value == 0);

    private static bool IsStringCharCountOverload(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters)
    {
        if (arguments.Length < 2 || arguments[0].Type is TypeConstraint.NativePointer)
        {
            return false;
        }

        if (!parameters.IsDefaultOrEmpty && parameters.Length >= 2)
        {
            return IsSixteenBitCharSlot(parameters[0]) && IsInt32CountSlot(parameters[1]);
        }

        return IsInt32CountSlot(arguments[1].Type)
            || (arguments[1] is SemanticExpression.Constant && SemanticConstants.TryInt64(arguments[1], out _));
    }

    private static SemanticExpression CoerceToChar(SemanticExpression value) =>
        value.Type is TypeConstraint.Integer { IsCharacter: true }
        || value.Type is TypeConstraint.ManagedValue { Type.Name: "Char", Type.Namespace: "System" }
            ? value
            : new SemanticExpression.Unary(
                "cast",
                value,
                new TypeConstraint.Integer(16, Signedness.Unsigned, value.Evidence, IsCharacter: true),
                value.Evidence);

    private static ImmutableArray<SemanticExpression> StripTrailingMethodInfo(ImmutableArray<SemanticExpression> arguments) =>
        !arguments.IsDefaultOrEmpty && arguments[^1] is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" }
            ? arguments[..^1]
            : arguments;

    private static bool IsSixteenBitCharSlot(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 16 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Char" or "UInt16", Type.Namespace: "System" };

    private static bool IsInt32CountSlot(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 32 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Int32", Type.Namespace: "System" };

    /// <summary>
    /// 统一吸收终态未闭合的对象分配（原 <c>LeftoverAllocationFolding</c>）：
    /// 1) 多分支类选择汇合构造下沉为各臂 <c>new T(args)</c>；
    /// 2) <c>object_new(c ? A : B)</c> 折叠为 <c>c ? new A() : new B()</c> 并吸收紧随的无参基类 <c>.ctor()</c>；
    /// 3) 构造已内联且无无参构造的对象分配统一降为 <c>(T)RuntimeHelpers.GetUninitializedObject(typeof(T))</c>。
    /// </summary>
    public static SemanticMethod ApplyLeftoverAllocations(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = SinkClassChoices(method, lookup);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var definitions = SemanticDefinitions.Collect(method);
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => RewriteLeftoverAllocation(expression, definitions, lookup as IConstructorSignatureLookup, coreLib));
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;

                    if (next is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local { Id: var allocLocalId },
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "ssa.select",
                                Arguments:
                                [
                                    _,
                                    SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference { Type: { } trueType } },
                                    SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference { Type: { } falseType } }
                                ]
                            }
                        }
                        && index + 1 < statements.Count
                        && statements[index + 1] is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.Call
                            {
                                Method: { Name: ".ctor", DeclaringType: var ctorOwner },
                                Arguments.IsEmpty: true,
                                Receiver: var ctorReceiver
                            }
                        }
                        && (ctorReceiver is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local castLocal } ? castLocal : ctorReceiver as SemanticExpression.Local) is { Id: var ctorTargetId }
                        && ctorTargetId == allocLocalId
                        && (ctorOwner is { Namespace: "System", Name: "Object" }
                            || (lookup?.IsAssignableTo(trueType, ctorOwner, method.Method.DeclaringType) != false
                                && lookup?.IsAssignableTo(falseType, ctorOwner, method.Method.DeclaringType) != false)))
                    {
                        statements.RemoveAt(index + 1);
                    }
                }
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        var mergedMethod = changed ? SemanticReachability.WithBlocks(method, blocks) : method;
        return MergeJoinedUninitializedObjectCtors(mergedMethod, lookup);
    }

    private static SemanticMethod MergeJoinedUninitializedObjectCtors(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        if (method.Blocks.Count < 3)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var preds = new Dictionary<int, List<int>>();
        foreach (var b in method.Blocks)
        {
            foreach (var succ in SemanticReachability.StatementSuccessors(b))
            {
                if (!preds.TryGetValue(succ, out var list))
                {
                    preds[succ] = list = [];
                }

                if (!list.Contains(b.Id))
                {
                    list.Add(b.Id);
                }
            }
        }

        var changed = false;
        foreach (var join in method.Blocks)
        {
            if (!preds.TryGetValue(join.Id, out var incoming) || incoming.Count < 2)
            {
                continue;
            }

            var jBlk = blocks[join.Id];
            var ctorIdx = -1;
            SemanticExpression.Local? recvLoc = null;
            SemanticExpression.Call? ctorCall = null;
            for (var i = 0; i < jBlk.Statements.Length; i++)
            {
                var st = jBlk.Statements[i];
                if (st is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            DisplayName: ".ctor",
                            Receiver: SemanticExpression.Local rl
                        } call
                    })
                {
                    ctorIdx = i;
                    recvLoc = rl;
                    ctorCall = call;
                    break;
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var preVal }
                    && !EvaluationEffects.AnyObservable(preVal))
                {
                    _ = tl;
                    continue;
                }

                break;
            }

            if (ctorIdx < 0 || recvLoc is null || ctorCall is null)
            {
                continue;
            }

            // Ensure recvLoc is not read before ctorIdx in join block, nor in ctorCall.Arguments.
            if (jBlk.Statements.Take(ctorIdx).Any(s => Mentions(s, recvLoc.Id))
                || ctorCall.Arguments.SelectMany(SemanticExpressionWalk.All).Any(e => e is SemanticExpression.Local l && l.Id == recvLoc.Id))
            {
                continue;
            }

            // Walk each predecessor backwards to find `recvLoc = (T)GetUninitializedObject(typeof(T))` (following single-use local copies & tracking alias copies `alias = recvLoc`).
            TypeKey? commonType = null;
            var predAllocSites = new List<(int BlockId, int StmtIdx)>();
            var aliasLocalsPerPred = new List<List<SemanticExpression.Local>>(incoming.Count);
            var allPredsMatch = true;
            foreach (var pId in incoming)
            {
                var curId = pId;
                var curTargetId = recvLoc.Id;
                var copySites = new List<(int BlockId, int StmtIdx)>();
                var predAliases = new List<SemanticExpression.Local>();
                var visited = new HashSet<int>();
                var foundInChain = false;
                while (visited.Add(curId) && blocks.TryGetValue(curId, out var pBlk))
                {
                    var limit = pBlk.Statements.Length - 1;
                    for (var pi = limit; pi >= 0; pi--)
                    {
                        var pst = pBlk.Statements[pi];
                        if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local pt, Value: var pval } && pt.Id == curTargetId)
                        {
                            if (TryExtractUninitializedObjectType(pval, out var allocType)
                                && (commonType is null || TypeKey.SameDefinition(commonType.Value, allocType)))
                            {
                                commonType ??= allocType;
                                predAllocSites.AddRange(copySites);
                                predAllocSites.Add((curId, pi));
                                aliasLocalsPerPred.Add(predAliases);
                                foundInChain = true;
                                goto DonePred;
                            }

                            if (JointSolver.JointAnalysisState.PeelAddressCasts(pval) is SemanticExpression.Local srcLoc
                                && srcLoc.Id != curTargetId
                                && CountLocalMentions(method, srcLoc.Id) == 2)
                            {
                                copySites.Add((curId, pi));
                                curTargetId = srcLoc.Id;
                                continue;
                            }

                            goto DonePred;
                        }

                        if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local aliasTgt, Value: var aliasRhs }
                            && aliasTgt.Id != curTargetId
                            && JointSolver.JointAnalysisState.PeelAddressCasts(aliasRhs) is SemanticExpression.Local aliasSrc
                            && aliasSrc.Id == curTargetId)
                        {
                            copySites.Add((curId, pi));
                            predAliases.Add(aliasTgt);
                            continue;
                        }

                        if (pi < limit && Mentions(pst, curTargetId))
                        {
                            goto DonePred;
                        }
                    }

                    if (preds.TryGetValue(curId, out var upPreds) && upPreds.Count == 1)
                    {
                        curId = upPreds[0];
                        continue;
                    }

                    break;
                }

            DonePred:
                if (!foundInChain)
                {
                    allPredsMatch = false;
                    break;
                }
            }

            if (!allPredsMatch || commonType is not { } targetType)
            {
                continue;
            }

            if (ctorCall.Method is { DeclaringType: var owner }
                && owner is not { Namespace: "System", Name: "Object" }
                && !TypeKey.SameDefinition(owner, targetType)
                && lookup?.IsAssignableTo(targetType, owner, method.Method.DeclaringType) != true)
            {
                continue;
            }

            // If any predecessor recorded `alias = recvLoc`, require all predecessors to assign the exact same set of alias local IDs.
            var firstAliasIds = aliasLocalsPerPred[0].Select(a => a.Id).OrderBy(x => x).ToArray();
            if (aliasLocalsPerPred.Skip(1).Any(al => !al.Select(a => a.Id).OrderBy(x => x).SequenceEqual(firstAliasIds)))
            {
                continue;
            }

            foreach (var (aBlkId, aIdx) in predAllocSites.Distinct().OrderByDescending(x => x.StmtIdx))
            {
                var ab = blocks[aBlkId];
                blocks[aBlkId] = ab with { Statements = ab.Statements.RemoveAt(aIdx) };
            }

            var newObj = new SemanticExpression.NewObject(
                targetType,
                ctorCall.Arguments,
                CreatedType(targetType, ctorCall.Evidence, lookup),
                ctorCall.Evidence,
                ctorCall.ParameterTypes);
            var jbNow = blocks[join.Id];
            var jbStmts = jbNow.Statements.SetItem(ctorIdx, new SemanticStatement.Assign(recvLoc, newObj, ctorCall.Evidence));
            var insertAt = ctorIdx + 1;
            foreach (var aliasLoc in aliasLocalsPerPred[0].DistinctBy(a => a.Id))
            {
                jbStmts = jbStmts.Insert(insertAt++, new SemanticStatement.Assign(aliasLoc, recvLoc, ctorCall.Evidence));
            }

            blocks[join.Id] = jbNow with
            {
                Statements = jbStmts
            };
            changed = true;
        }

        return changed ? SemanticReachability.WithBlocks(method, method.Blocks.Select(b => blocks[b.Id])) : method;

        static bool TryExtractUninitializedObjectType(SemanticExpression expr, out TypeKey type)
        {
            type = default;
            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "cast", Operand: var inner } u)
            {
                if (u.Type is TypeConstraint.ManagedReference { Type: { } castType })
                {
                    type = castType;
                }

                cur = inner;
            }

            if (cur is SemanticExpression.Call { DisplayName: UninitializedName }
                && !string.IsNullOrEmpty(type.Name))
            {
                return true;
            }

            if (cur is SemanticExpression.NewObject { Arguments.IsEmpty: true, ObjectType: var nt }
                && !string.IsNullOrEmpty(nt.Name))
            {
                type = nt;
                return true;
            }

            return false;
        }
    }

    private static SemanticMethod SinkClassChoices(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var reads = new Dictionary<int, int>();
        foreach (var local in method.Blocks.SelectMany(block => block.Statements).SelectMany(ReadLocals))
        {
            reads[local] = reads.GetValueOrDefault(local) + 1;
        }

        var exceptionalTargets = method.Blocks
            .Where(b => !b.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(b => b.ExceptionSuccessors)
            .ToHashSet();
        var changed = false;
        foreach (var join in method.Blocks.ToList())
        {
            if (ChoiceAllocation(blocks[join.Id]) is not var (result, chooser, constructor, arguments, at, constructed)
                || reads.GetValueOrDefault(chooser.Id) != 1
                || !predecessors.TryGetValue(join.Id, out var arms)
                || arms.Count < 2
                || !blocks[join.Id].ExceptionSuccessors.IsDefaultOrEmpty
                || !blocks[constructed].ExceptionSuccessors.IsDefaultOrEmpty
                || exceptionalTargets.Contains(join.Id)
                || exceptionalTargets.Contains(constructed)
                || arms.Any(exceptionalTargets.Contains)
                || !arguments.All(ConditionEvaluation.CanDiscard))
            {
                continue;
            }

            if (blocks[join.Id].Statements.Take(at).Any(stmt =>
                    stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var joinVal }
                    || !ConditionEvaluation.CanDiscard(joinVal)))
            {
                continue;
            }

            var localInJoin = blocks[join.Id].Statements.Take(at)
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            if (arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>()
                .Any(local => local.Id == result.Id || localInJoin.Contains(local.Id)))
            {
                continue;
            }

            var plans = new List<(int Arm, int Index, TypeKey Type)>();
            foreach (var arm in arms)
            {
                var statements = blocks[arm].Statements;
                var index = statements.Length - 1;
                while (index >= 0
                    && !(statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == chooser.Id))
                {
                    index--;
                }

                if (index < 0
                    || SemanticReachability.StatementSuccessors(blocks[arm]).Distinct().Count() != 1
                    || statements[index] is not SemanticStatement.Assign { Value: var klass }
                    || TypeOfUnknownNew(
                        new SemanticExpression.RuntimeIntrinsic("object_new", [klass], klass.Type, klass.Evidence),
                        new Dictionary<int, SemanticExpression>(),
                        followLocals: false) is not { } type
                    || IsNotConstructible(type, lookup)
                    || constructor.Method is { DeclaringType: var owner }
                        && owner is not { Namespace: "System", Name: "Object" }
                        && !TypeKey.SameDefinition(type, owner)
                        && lookup?.IsAssignableTo(type, owner, method.Method.DeclaringType) != true)
                {
                    plans.Clear();
                    break;
                }

                plans.Add((arm, index, type));
            }

            if (plans.Count != arms.Count)
            {
                continue;
            }

            foreach (var (arm, index, type) in plans)
            {
                var statements = blocks[arm].Statements;
                var own = InlinedParameterlessConstructor(type, constructor.Method?.DeclaringType, arguments.Length, lookup as IConstructorSignatureLookup);
                var created = new SemanticExpression.NewObject(
                    type,
                    own ? [] : arguments,
                    new TypeConstraint.ManagedReference(type, constructor.Evidence),
                    constructor.Evidence,
                    own ? default : constructor.ParameterTypes);
                var kept = statements.RemoveAt(index);
                blocks[arm] = blocks[arm] with
                {
                    Statements = kept.Insert(kept.Length - 1, new SemanticStatement.Assign(result, created, constructor.Evidence))
                };
            }

            blocks[join.Id] = blocks[join.Id] with { Statements = blocks[join.Id].Statements.RemoveAt(at) };
            var constructedAt = constructed == join.Id ? at : 0;
            blocks[constructed] = blocks[constructed] with { Statements = blocks[constructed].Statements.RemoveAt(constructedAt) };
            changed = true;
        }

        return changed ? SemanticReachability.WithBlocks(method, method.Blocks.Select(block => blocks[block.Id])) : method;

        static IEnumerable<int> ReadLocals(SemanticStatement statement)
        {
            var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
            return SemanticExpressionWalk.All(statement)
                .OfType<SemanticExpression.Local>()
                .Where(local => !ReferenceEquals(local, target))
                .Select(local => local.Id);
        }

        (SemanticExpression.Local Result, SemanticExpression.Local Chooser, SemanticExpression.Call Constructor, ImmutableArray<SemanticExpression> Arguments, int At, int Constructed)? ChoiceAllocation(
            SemanticBlock block)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local result,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ObjectNew,
                            Arguments: [SemanticExpression.Local chooser]
                        } objectNew
                    }
                    || (!objectNew.ArgumentRegisters.IsDefaultOrEmpty && objectNew.ArgumentRegisters is not ["x0"]))
                {
                    continue;
                }

                var (next, owner) = index + 1 < statements.Length && statements[index + 1] is not SemanticStatement.Branch
                    ? (statements[index + 1], block.Id)
                    : index + 1 < statements.Length
                        && statements[index + 1] is SemanticStatement.Branch { TargetBlock: var target }
                        && predecessors.TryGetValue(target, out var from)
                        && from.Count == 1
                        && blocks[target].Statements.Length > 0
                            ? (blocks[target].Statements[0], target)
                            : (null, -1);
                if (next is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method.Name: ".ctor",
                            Receiver: SemanticExpression.Local receiver,
                            HiddenMethodInfo: null,
                            StructureReturn: null,
                            Dispatch: CallDispatch.Direct
                        } constructor
                    }
                    && receiver.Id == result.Id)
                {
                    return (result, chooser, constructor, constructor.Arguments, index, owner);
                }
            }

            return null;
        }
    }

    private static SemanticExpression RewriteLeftoverAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstructorSignatureLookup? constructors,
        string coreLib)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew, Arguments: [var klass] } allocation
            || (!allocation.ArgumentRegisters.IsDefaultOrEmpty && allocation.ArgumentRegisters is not ["x0"]))
        {
            return expression;
        }

        var evidence = allocation.Evidence;
        var resolvedKlass = SemanticDefinitions.Deref(klass, definitions);
        if (resolvedKlass is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } choice
            && ConditionEvaluation.CanDiscard(condition)
            && NewOfClass(whenTrue, definitions, constructors) is { } yes
            && NewOfClass(whenFalse, definitions, constructors) is { } no)
        {
            return choice with { Arguments = [condition, yes, no], Type = new TypeConstraint.Unknown(evidence) };
        }

        var objectType = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Object"), evidence);
        var typeArgument = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Type"), evidence);
        var uninitialized = new MethodKey(
            new TypeKey(coreLib, "System.Runtime.CompilerServices", "RuntimeHelpers"),
            UninitializedName);
        var uninitArg = ConditionEvaluation.CanDiscard(resolvedKlass) ? resolvedKlass : klass;
        SemanticExpression created = new SemanticExpression.Call(
            uninitialized,
            UninitializedName,
            null,
            [uninitArg],
            CallDispatch.Direct,
            objectType,
            evidence,
            [typeArgument]);
        var allocatedType = TypeOfUnknownNew(
                new SemanticExpression.RuntimeIntrinsic("object_new", [resolvedKlass], klass.Type, klass.Evidence),
                new Dictionary<int, SemanticExpression>(),
                followLocals: false);
        if (allocatedType is { IsConstructed: false } definition
            && allocation.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true } actual }
            && TypeKey.SameAssemblyOrCoreLib(definition.Assembly, actual.Assembly)
            && TypeKey.SameDefinition(definition, actual))
        {
            allocatedType = actual;
        }

        return allocatedType is { } allocated
            ? new SemanticExpression.Unary("cast", created, new TypeConstraint.ManagedReference(allocated, evidence), evidence)
            : allocation.Type is TypeConstraint.ManagedReference { Type: not { Namespace: "System", Name: "Type" } }
                ? new SemanticExpression.Unary("cast", created, allocation.Type, evidence)
                : created;
    }

    private static SemanticExpression.NewObject? NewOfClass(
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstructorSignatureLookup? constructors) =>
        TypeOfUnknownNew(
            new SemanticExpression.RuntimeIntrinsic("object_new", [SemanticDefinitions.Deref(klass, definitions)], klass.Type, klass.Evidence),
            new Dictionary<int, SemanticExpression>(),
            followLocals: false) is { } type
        && constructors?.HasInstanceConstructor(type, 0) == true
            ? new SemanticExpression.NewObject(type, [], new TypeConstraint.ManagedReference(type, klass.Evidence), klass.Evidence)
            : null;

    private static int CountLocalMentions(SemanticMethod method, int localId)
    {
        var count = 0;
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local l && l.Id == localId)
                {
                    count++;
                }
            }
        }

        return count;
    }
}
