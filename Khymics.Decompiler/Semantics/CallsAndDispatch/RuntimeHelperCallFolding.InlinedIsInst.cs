using System.Buffers.Binary;
using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class RuntimeHelperCallFolding
{
    /// <summary>
    /// 内联 <c>IsInstClass</c> 的 select 形：<c>obj as T</c> 的结果直接当值用（传参、赋字段）而不是紧接着判空时，
    /// 编译器把第二步比对编成 <c>csel</c>：
    /// <code>
    /// if (klass-&gt;typeHierarchyDepth &gt;= T-&gt;typeHierarchyDepth) r = (klass-&gt;typeHierarchy[T.depth-1] == T) ? obj : null;
    /// else r = null;
    /// </code>
    /// 深度不够那条边赋的 null 与 <c>as</c> 语义一致，整个钻石就是 <c>r = obj as T</c>。前面常还有一层
    /// <c>if (obj == null) r = null</c>——<c>null as T</c> 也是 null，同样并掉。偏移来自画像。
    /// </summary>
    private static readonly bool s_traceIsInst = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ISINST") == "1";

    private static readonly IReadOnlyDictionary<int, SemanticExpression> s_emptyDefinitions =
        new Dictionary<int, SemanticExpression>();

    private static SemanticMethod FoldInlinedIsInstSelect(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, TypeKey> methodTypeLocals,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        for (var round = 0; round < 2; round++)
        {
            var methodDefinitions = SemanticDefinitions.Collect(method);
            var (klassPointerLocals, klassPointerOwners) = CollectKlassPointerInfo(method);
            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var predecessors = new Dictionary<int, int>();
            foreach (var block in method.Blocks)
            {
                foreach (var successor in SemanticReachability.Successors(block))
                {
                    predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            var reaching = ReachingTypeLocals(method);
            foreach (var block in method.Blocks)
            {
                if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
                {
                    continue;
                }

                var typeLocals = ScopedTypeLocals(block, methodTypeLocals, reaching.GetValueOrDefault(block.Id));
                var definitions = BlockDefinitions(methodDefinitions, block);
                // 第一步：深度比较 + select。
                if (s_traceIsInst
                    && TryDepthTest(branch, definitions, typeLocals, depth, out var traceObj, out var traceType, out var traceDeep, out var traceShallow))
                {
                    var traceBlock = blocks.GetValueOrDefault(traceDeep);
                    Console.Error.WriteLine(
                        $"[isinst] B{block.Id} depth-test obj={traceObj} type={traceType} deep=B{traceDeep} shallow=B{traceShallow} "
                        + $"deepPreds={predecessors.GetValueOrDefault(traceDeep)} deepTail={traceBlock?.Statements.LastOrDefault()} "
                        + $"select={(traceBlock is not null && TrySelectArm(traceBlock, definitions, typeLocals, hierarchy, pointerSize, out _, out var so, out var st, out var sj, out _) ? $"ok obj={so} type={st} join=B{sj}" : "no")}");
                }

                // select 臂赋的可能是另一个 SSA 局部（`r' = select(…)`），随后经 φ 拷贝块 `r = r'; goto J` 汇合，
                // 空臂直接 `r = 0; goto J`。看穿那一层拷贝，最终写的是汇合局部 r。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var obj, out var typeName, out var deepBlock, out var shallowBlock)
                    && TryResolveKlassPointerObject(ref obj, klassPointerLocals, klassPointerOwners)
                    && deepBlock != shallowBlock
                    && predecessors.GetValueOrDefault(deepBlock) == 1
                    && blocks.TryGetValue(deepBlock, out var selectBlock)
                    && JointSolver.ExceptionPathFacts.SameHandlers(block, selectBlock, blocks)
                    && TrySelectArm(selectBlock, BlockDefinitions(definitions, selectBlock), typeLocals, hierarchy, pointerSize, out var target, out var selectObj, out var selectType, out var join, out var nullFallback)
                    && IsZeroConstant(nullFallback)
                    && string.Equals(typeName, selectType, StringComparison.Ordinal)
                    && SameObject(obj, selectObj, BlockDefinitions(definitions, selectBlock))
                    && TryJoinThroughCopy(join, blocks, target, predecessors, out var joinLocal, out var realJoin)
                    && TryNullArm(shallowBlock, blocks, joinLocal, out var nullJoin)
                    && nullJoin == realJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, typeName, out var type)
                    && !IsPrimitive(type))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(type, evidence);
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. selectBlock.Statements[..^2],
                            new SemanticStatement.Assign(
                                joinLocal with { Type = asType },
                                new SemanticExpression.Unary("as", obj, asType, evidence),
                                evidence),
                            new SemanticStatement.Branch(realJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    // 空臂的 `r = 0` 是寄存器宽整数；r 现在是引用，两处定型不一致会被后面按类型拆成两个局部。
                    // 别的路径上给 r 赋的 0（对象为空那条、根本没走到 as 那条）同样是 null。
                    RetypeNullArm(shallowBlock, blocks, joinLocal, asType, rewritten);
                    RetypeZeroAssignments(method, joinLocal, asType, rewritten);
                    folded++;
                    continue;
                }

                // 失败臂不是 null，而是同一个后备值：`r = (obj as T) ?? fallback`。
                // `value as List<T> ?? defaultValue` 就是这个菱形，2020–6000 的 IsInstClass 都这样。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var fallObj, out var fallTypeName, out var fallDeep, out var fallShallow)
                    && TryResolveKlassPointerObject(ref fallObj, klassPointerLocals, klassPointerOwners)
                    && fallDeep != fallShallow
                    && predecessors.GetValueOrDefault(fallDeep) == 1
                    && blocks.TryGetValue(fallDeep, out var fallSelect)
                    && fallSelect.ExceptionSuccessors.IsEmpty
                    && TrySelectArm(fallSelect, BlockDefinitions(definitions, fallSelect), typeLocals, hierarchy, pointerSize, out var fallTarget, out var fallSelectObj, out var fallSelectType, out var fallJoin, out var fallback)
                    && !IsZeroConstant(fallback)
                    && string.Equals(fallTypeName, fallSelectType, StringComparison.Ordinal)
                    && SameObject(fallObj, fallSelectObj, BlockDefinitions(definitions, fallSelect))
                    && TryJoinThroughCopy(fallJoin, blocks, fallTarget, predecessors, out var fallJoinLocal, out var fallRealJoin)
                    && TryFallbackArm(fallShallow, blocks, fallJoinLocal, fallback, out var fallNullJoin)
                    && fallNullJoin == fallRealJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, fallTypeName, out var fallType)
                    && !IsPrimitive(fallType))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(fallType, evidence);
                    var coalesced = new SemanticExpression.Binary(
                        "??",
                        new SemanticExpression.Unary("as", fallObj, asType, evidence),
                        fallback,
                        asType,
                        evidence);
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. fallSelect.Statements[..^2],
                            new SemanticStatement.Assign(
                                fallJoinLocal with { Type = asType },
                                coalesced,
                                evidence),
                            new SemanticStatement.Branch(fallRealJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 布尔形：深度够 → r = (槽 == T) ? 1 : 0（或直接 r = 槽 == T），深度不够 → r = 0。
                // 源码是 `obj is T`，不是 `obj as T`。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var boolObj, out var boolTypeName, out var boolDeep, out var boolShallow)
                    && TryResolveKlassPointerObject(ref boolObj, klassPointerLocals, klassPointerOwners)
                    && boolDeep != boolShallow
                    && predecessors.GetValueOrDefault(boolDeep) == 1
                    && blocks.TryGetValue(boolDeep, out var boolBlock)
                    && boolBlock.ExceptionSuccessors.IsEmpty
                    && TryBooleanSelectArm(boolBlock, BlockDefinitions(definitions, boolBlock), typeLocals, hierarchy, pointerSize, out var boolTarget, out var boolSelectObj, out var boolSelectType, out var boolJoin)
                    && string.Equals(boolTypeName, boolSelectType, StringComparison.Ordinal)
                    && SameObject(boolObj, boolSelectObj, BlockDefinitions(definitions, boolBlock))
                    && TryJoinThroughCopy(boolJoin, blocks, boolTarget, predecessors, out var boolJoinLocal, out var boolRealJoin)
                    && TryNullArm(boolShallow, blocks, boolJoinLocal, out var boolNullJoin)
                    && boolNullJoin == boolRealJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, boolTypeName, out var boolType)
                    && !IsPrimitive(boolType))
                {
                    var evidence = branch.Evidence;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. KeepPureAssignsExcept(boolBlock, boolTarget),
                            new SemanticStatement.Assign(
                                boolJoinLocal,
                                TypeIsTest(boolObj, boolType, evidence),
                                evidence),
                            new SemanticStatement.Branch(boolRealJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 布尔结果插进了后续用户分支：深度够的块先写
                // dest = (slot == T)，结尾却是 `if (b == null)`，深度不够那侧
                // 是同一条件（可取反）再给 dest 赋 0。libil2cpp 把下一个
                // 比较排进了 HasParentUnsafe 菱形。dest 已经是 `obj is T`，
                // 始终走深边的用户尾即可，浅边只是 dest=0 的副本。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var interObj, out var interTypeName, out var interDeep, out var interShallow)
                    && TryResolveKlassPointerObject(ref interObj, klassPointerLocals, klassPointerOwners)
                    && interDeep != interShallow
                    && predecessors.GetValueOrDefault(interDeep) == 1
                    && blocks.TryGetValue(interDeep, out var interBlock)
                    && interBlock.ExceptionSuccessors.IsEmpty
                    && interBlock.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch interTail
                    && TryBooleanHierarchyAssign(
                        interBlock,
                        BlockDefinitions(definitions, interBlock),
                        typeLocals,
                        hierarchy,
                        pointerSize,
                        out var interTarget,
                        out var interSelectObj,
                        out var interSelectType)
                    && string.Equals(interTypeName, interSelectType, StringComparison.Ordinal)
                    && SameObject(interObj, interSelectObj, BlockDefinitions(definitions, interBlock))
                    && ShallowRegionIsInterleaved(
                        interShallow,
                        interDeep,
                        interTail,
                        blocks,
                        BlockDefinitions(definitions, interBlock))
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, interTypeName, out var interType)
                    && !IsPrimitive(interType))
                {
                    var evidence = branch.Evidence;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            new SemanticStatement.Assign(
                                interTarget,
                                TypeIsTest(interObj, interType, evidence),
                                evidence),
                            interTail
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 引用结果插进了后续用户分支：深度够的块写 r = select(槽 == T, obj, null)，结尾却是下一个用户比较
                // （`Text text = texts[0]` 内联的 as 之后紧跟 `if (alertButton != null)`）；深度不够那侧是同一比较（可取反），
                // 那条路上 r 是 null（φ 拷贝赋 0）。r 已经是 `obj as T`，始终走深边的用户尾即可。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var refObj, out var refTypeName, out var refDeep, out var refShallow)
                    && TryResolveKlassPointerObject(ref refObj, klassPointerLocals, klassPointerOwners)
                    && refDeep != refShallow
                    && predecessors.GetValueOrDefault(refDeep) == 1
                    && blocks.TryGetValue(refDeep, out var refBlock)
                    && refBlock.ExceptionSuccessors.IsEmpty
                    && refBlock.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch refTail
                    && TryInterleavedSelect(
                        refBlock,
                        BlockDefinitions(definitions, refBlock),
                        typeLocals,
                        hierarchy,
                        pointerSize,
                        out var refSelect,
                        out var refSelectObj,
                        out var refSelectType)
                    && string.Equals(refTypeName, refSelectType, StringComparison.Ordinal)
                    && SameObject(refObj, refSelectObj, BlockDefinitions(definitions, refBlock))
                    && ShallowRegionIsInterleaved(
                        refShallow,
                        refDeep,
                        refTail,
                        blocks,
                        BlockDefinitions(definitions, refBlock))
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, refTypeName, out var refType)
                    && !IsPrimitive(refType))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(refType, evidence);
                    var refTarget = (SemanticExpression.Local)((SemanticStatement.Assign)refBlock.Statements[refSelect]).Target;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. refBlock.Statements[..^1].Select((statement, index) => index == refSelect
                                ? new SemanticStatement.Assign(
                                    refTarget with { Type = asType },
                                    new SemanticExpression.Unary("as", refObj, asType, evidence),
                                    evidence)
                                : statement),
                            refTail
                        ],
                        block.ExceptionSuccessors);
                    RetypeZeroAssignments(method, refTarget, asType, rewritten);
                    folded++;
                    continue;
                }

                // 第二步：`if (obj == null) r = null else r = obj as T` → `r = obj as T`。
                if (TryNullTest(branch, definitions, out var tested, out var nullBlock, out var nonNullBlock)
                    && predecessors.GetValueOrDefault(nonNullBlock) == 1
                    && blocks.TryGetValue(nonNullBlock, out var asBlock)
                    && asBlock.ExceptionSuccessors.IsEmpty
                    && asBlock.Statements.Length >= 2
                    && asBlock.Statements[^1] is SemanticStatement.Branch asJump
                    && asBlock.Statements[^2] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local asTarget,
                        Value: SemanticExpression.Unary { Operator: "as", Operand: var asOperand }
                    }
                    && SameObject(tested, asOperand, definitions)
                    && asBlock.Statements[..^2].All(IsPureAssignment)
                    && TryJoinThroughCopy(asJump.TargetBlock, blocks, asTarget, predecessors, out var asJoinLocal, out var asRealJoin)
                    && TryNullArm(nullBlock, blocks, asJoinLocal, out var asNullJoin)
                    && asNullJoin == asRealJoin)
                {
                    var asAssign = (SemanticStatement.Assign)asBlock.Statements[^2];
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. asBlock.Statements[..^2],
                            asAssign with { Target = asJoinLocal with { Type = asAssign.Value.Type } },
                            new SemanticStatement.Branch(asRealJoin, asJump.Evidence)
                        ],
                        block.ExceptionSuccessors);
                    if (asJoinLocal.Id != asTarget.Id)
                    {
                        RetypeZeroAssignments(method, asJoinLocal, asAssign.Value.Type, rewritten);
                    }

                    folded++;
                }
            }

            if (rewritten.Count == 0)
            {
                break;
            }

            method = SemanticReachability.KeepReachable(method, rewritten);
        }

        return method;
    }

    /// <summary>块形如 <c>[纯赋值…] r = select(hierarchy[T.depth-1] == T, obj, 0); goto J</c>。</summary>
    private static bool TrySelectArm(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName,
        out int join,
        out SemanticExpression fallback)
    {
        target = default!;
        obj = default!;
        typeName = "";
        join = 0;
        fallback = default!;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || block.Statements[^2] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local assigned,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                }
            }
            || !block.Statements[..^2].All(IsPureAssignment)
            || !TryHierarchyCondition(condition, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierarchyObj, out typeName, out var equalIsTrue))
        {
            return false;
        }

        var picked = equalIsTrue ? whenTrue : whenFalse;
        var other = equalIsTrue ? whenFalse : whenTrue;
        if (!SameObjectValue(hierarchyObj, picked, definitions))
        {
            return false;
        }

        target = assigned;
        obj = hierarchyObj;
        fallback = other;
        join = jump.TargetBlock;
        return true;
    }

    /// <summary>
    /// 以下一个用户比较收尾的块里那句 <c>r = select(hierarchy[T.depth-1] == T, obj, 0)</c>（下标在 <paramref name="index"/>）；
    /// 块里别的语句都是纯赋值，且只有这一句 select。
    /// </summary>
    private static bool TryInterleavedSelect(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out int index,
        out SemanticExpression obj,
        out string typeName)
    {
        index = -1;
        obj = default!;
        typeName = "";
        for (var position = 0; position < block.Statements.Length - 1; position++)
        {
            var statement = block.Statements[position];
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select",
                        Arguments: [var condition, var whenTrue, var whenFalse]
                    }
                })
            {
                if (index >= 0
                    || !TryHierarchyCondition(condition, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierarchyObj, out typeName, out var equalIsTrue)
                    || !SameObjectValue(hierarchyObj, equalIsTrue ? whenTrue : whenFalse, definitions)
                    || !IsZeroConstant(equalIsTrue ? whenFalse : whenTrue))
                {
                    return false;
                }

                index = position;
                obj = hierarchyObj;
                continue;
            }

            if (!IsPureAssignment(statement))
            {
                return false;
            }
        }

        return index >= 0;
    }

    /// <summary>
    /// 布尔形：<c>r = select(hierarchy[T.depth-1] == T, 1, 0)</c> 或 <c>r = (hierarchy[T.depth-1] == T)</c>。
    /// 与 <see cref="TrySelectArm"/> 的差别只在真值是 0/1，不是对象指针。
    /// 块里还可以夹着别的纯赋值（φ 拷贝 <c>aIs = saved</c>），dest 不必卡在倒数第二句。
    /// </summary>
    private static bool TryBooleanSelectArm(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName,
        out int join)
    {
        target = default!;
        obj = default!;
        typeName = "";
        join = 0;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !TryBooleanHierarchyAssign(
                block,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out target,
                out obj,
                out typeName))
        {
            return false;
        }

        join = jump.TargetBlock;
        return true;
    }

    /// <summary>块里有一处 <c>dest = (hierarchy[T.depth-1] == T)</c> / 0/1 select。</summary>
    private static bool TryBooleanHierarchyAssign(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName)
    {
        target = default!;
        obj = default!;
        typeName = "";
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && TryBooleanHierarchyValue(
                    value,
                    definitions,
                    typeLocals,
                    hierarchyOffset,
                    pointerSize,
                    out obj,
                    out typeName))
            {
                target = assigned;
                return true;
            }
        }

        return false;
    }

    private static bool TryBooleanHierarchyValue(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName)
    {
        obj = default!;
        typeName = "";
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            && TryHierarchyCondition(
                condition,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out obj,
                out typeName,
                out var equalIsTrue))
        {
            var picked = equalIsTrue ? whenTrue : whenFalse;
            var other = equalIsTrue ? whenFalse : whenTrue;
            return IsIntegerOne(picked) && IsZeroConstant(other);
        }

        return TryHierarchyCondition(
                value,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out obj,
                out typeName,
                out var isEqual)
            && isEqual;
    }

    private static IEnumerable<SemanticStatement> KeepPureAssignsExcept(
        SemanticBlock block,
        SemanticExpression.Local dest)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
            {
                yield break;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                && assigned.Id == dest.Id)
            {
                continue;
            }

            if (IsPureAssignment(statement))
            {
                yield return statement;
            }
        }
    }

    /// <summary>
    /// 浅边只是同一条用户比较（可取反）加上 dest=0 / 拷贝：
    /// 编译器把下一个 <c>if (b == null)</c> 插进了 isinst 菱形。
    /// </summary>
    private static bool ShallowRegionIsInterleaved(
        int shallowId,
        int deepId,
        SemanticStatement.ConditionalBranch deepTail,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!blocks.TryGetValue(shallowId, out var shallow)
            || shallow.ExceptionSuccessors.IsEmpty is false
            || shallow.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch shallowTail
            || !shallow.Statements[..^1].All(IsPureAssignment)
            || !TrySameOrInvertedCompare(deepTail.Condition, shallowTail.Condition, definitions))
        {
            return false;
        }

        var deepReachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(deepId);
        while (pending.Count > 0)
        {
            var id = pending.Pop();
            if (!deepReachable.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push(successor);
            }
        }

        var exclusive = new Stack<int>();
        var seen = new HashSet<int>();
        exclusive.Push(shallowId);
        while (exclusive.Count > 0)
        {
            var id = exclusive.Pop();
            if (deepReachable.Contains(id) || !seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (!block.ExceptionSuccessors.IsEmpty)
            {
                return false;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    continue;
                }

                if (!IsPureAssignment(statement))
                {
                    return false;
                }
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!deepReachable.Contains(successor))
                {
                    exclusive.Push(successor);
                }
            }
        }

        return true;
    }

    private static bool TrySameOrInvertedCompare(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelConditionCode(PeelConversions(left), definitions);
        right = PeelConditionCode(PeelConversions(right), definitions);
        if (left is not SemanticExpression.Binary leftCompare
            || right is not SemanticExpression.Binary rightCompare
            || !IsEqualityOperator(leftCompare.Operator)
            || !IsEqualityOperator(rightCompare.Operator))
        {
            return false;
        }

        return SameCompareOperand(leftCompare.Left, rightCompare.Left, definitions)
                && SameCompareOperand(leftCompare.Right, rightCompare.Right, definitions)
            || SameCompareOperand(leftCompare.Left, rightCompare.Right, definitions)
                && SameCompareOperand(leftCompare.Right, rightCompare.Left, definitions);
    }

    private static bool IsEqualityOperator(string op) =>
        op is "==" or "!=" or "eq" or "ne";

    private static bool SameCompareOperand(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SameObject(left, right, definitions)
        || IsZeroConstant(left) && IsZeroConstant(right)
        || Structuring.StructuredEquality.Same(
            PeelConversions(left),
            PeelConversions(right));

    /// <summary>
    /// <c>HasParentUnsafe</c> 编成一条布尔：<c>depth(obj) &gt;= depth(T) &amp;&amp; hierarchy[T.depth-1] == T</c>
    /// 或其德摩根 <c>depth &lt; || slot !=</c>。偏移来自画像，2020 的 depth 是 300、2022–6000 是 304。
    /// </summary>
    private static SemanticMethod FoldHasParentUnsafeExpressions(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is null
            || layout.TypeHierarchyDepthDisplacement is null
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var (klassPointerLocals, klassPointerOwners) = CollectKlassPointerInfo(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteIsInst(statement, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners);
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

    /// <summary><c>0</c> / <c>0f</c> / <c>null</c>：select 另一臂与"深度不够"臂的空值，寄存器定型不同写法也不同。</summary>
    private static bool IsZeroConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0
        || expression is SemanticExpression.Constant { Value: float single } && single == 0f
        || expression is SemanticExpression.Constant { Value: double wide } && wide == 0d;

    /// <summary>
    /// select 里被选中的对象经常不再是那个局部：ABI 猜错定型时它被包成 <c>load.compound_part(call, 0)</c>，
    /// 或者定义（一次调用）被重复代进来。剥掉 0 号部件读，再按定义做结构比较。
    /// </summary>
    private static bool SameObjectValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        right = PeelConversions(right);
        if (right is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var part] }
            && SemanticConstants.TryInt64(part, out var index)
            && index == 0)
        {
            right = whole;
        }

        if (SameObject(left, right, definitions))
        {
            return true;
        }

        var leftValue = PeelConversions(left) is SemanticExpression.Local leftLocal && definitions.TryGetValue(leftLocal.Id, out var leftDefinition)
            ? leftDefinition
            : left;
        var rightValue = right is SemanticExpression.Local rightLocal && definitions.TryGetValue(rightLocal.Id, out var rightDefinition)
            ? rightDefinition
            : right;
        return Structuring.StructuredEquality.Same(PeelConversions(leftValue), PeelConversions(rightValue));
    }

    /// <summary>把空臂的 <c>r = 0</c> 改成 <c>r = null</c>（引用定型）。</summary>
    private static void RetypeNullArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        TypeConstraint asType,
        Dictionary<int, SemanticBlock> rewritten)
    {
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (rewritten.ContainsKey(resolved)
            || !blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length != 2
            || block.Statements[0] is not SemanticStatement.Assign { Target: SemanticExpression.Local assigned } zero
            || assigned.Id != target.Id)
        {
            return;
        }

        rewritten[resolved] = new SemanticBlock(
            resolved,
            [
                zero with
                {
                    Target = assigned with { Type = asType },
                    Value = new SemanticExpression.Constant(null, asType, zero.Evidence)
                },
                block.Statements[1]
            ],
            block.ExceptionSuccessors);
    }

    /// <summary>方法里其余给 r 赋 0 的语句都改成 <c>r = null</c>；已改写过的块在 <paramref name="rewritten"/> 里就地再改。</summary>
    private static void RetypeZeroAssignments(
        SemanticMethod method,
        SemanticExpression.Local target,
        TypeConstraint asType,
        Dictionary<int, SemanticBlock> rewritten)
    {
        foreach (var original in method.Blocks)
        {
            var block = rewritten.GetValueOrDefault(original.Id) ?? original;
            var changed = false;
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value } zero
                    && assigned.Id == target.Id
                    && IsZeroConstant(value))
                {
                    statements[index] = zero with
                    {
                        Target = assigned with { Type = asType },
                        Value = new SemanticExpression.Constant(null, asType, zero.Evidence)
                    };
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }
    }

    /// <summary>
    /// select 臂 / as 臂跳去的地方若是 φ 拷贝块 <c>r = r'; goto J</c>（r' 就是臂里赋的局部、块只有这两句、只从这一臂进来），
    /// 真正的汇合局部是 r、汇合点是 J；否则就是臂里的局部与跳板之后的目标。
    /// </summary>
    private static bool TryJoinThroughCopy(
        int join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local source,
        IReadOnlyDictionary<int, int> predecessors,
        out SemanticExpression.Local joinLocal,
        out int realJoin)
    {
        joinLocal = source;
        realJoin = ResolveThroughTrampolines(join, blocks);
        if (blocks.TryGetValue(realJoin, out var copy)
            && copy.Statements.Length == 2
            && copy.ExceptionSuccessors.IsEmpty
            && predecessors.GetValueOrDefault(realJoin) == 1
            && copy.Statements[0] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local copied,
                Value: SemanticExpression.Local from
            }
            && from.Id == source.Id
            && copied.Id != source.Id
            && copy.Statements[1] is SemanticStatement.Branch onward)
        {
            joinLocal = copied;
            realJoin = ResolveThroughTrampolines(onward.TargetBlock, blocks);
        }

        return true;
    }

    /// <summary>
    /// 沿只含 goto 的跳板走到「纯赋值 + <c>r = 0</c> + goto J」。
    /// 允许夹着别的 φ 拷贝，dest 不必是块里第一句。
    /// </summary>
    private static bool TryNullArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        out int join)
    {
        join = 0;
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !block.Statements[..^1].Any(statement =>
                statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && assigned.Id == target.Id
                && IsZeroConstant(value)))
        {
            return false;
        }

        join = ResolveThroughTrampolines(jump.TargetBlock, blocks);
        return true;
    }

    /// <summary>
    /// 与 <see cref="TryNullArm"/> 相同，失败臂赋的是 <paramref name="fallback"/> 而不是 0。
    /// </summary>
    private static bool TryFallbackArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        SemanticExpression fallback,
        out int join)
    {
        join = 0;
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !block.Statements[..^1].Any(statement =>
                statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && assigned.Id == target.Id
                && SameFallback(value, fallback)))
        {
            return false;
        }

        join = ResolveThroughTrampolines(jump.TargetBlock, blocks);
        return true;
    }

    private static bool SameFallback(SemanticExpression left, SemanticExpression right)
    {
        if (IsZeroConstant(left) && IsZeroConstant(right))
        {
            return true;
        }

        return (left, right) switch
        {
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            _ => false
        };
    }

    /// <summary><c>obj == null</c> / <c>obj != null</c> 两种极性；给出空走的块与非空走的块。</summary>
    private static bool TryNullTest(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression tested,
        out int nullBlock,
        out int nonNullBlock)
    {
        tested = default!;
        nullBlock = 0;
        nonNullBlock = 0;
        if (PeelConditionCode(PeelConversions(branch.Condition), definitions) is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            return false;
        }

        SemanticExpression candidate;
        if (SemanticConstants.TryInt64(comparison.Right, out var right) && right == 0)
        {
            candidate = comparison.Left;
        }
        else if (SemanticConstants.TryInt64(comparison.Left, out var left) && left == 0)
        {
            candidate = comparison.Right;
        }
        else
        {
            return false;
        }

        if (candidate.Type is not TypeConstraint.ManagedReference and not TypeConstraint.Unknown)
        {
            return false;
        }

        tested = candidate;
        var nullIsTrue = comparison.Operator is "==" or "eq";
        nullBlock = nullIsTrue ? branch.TrueBlock : branch.FalseBlock;
        nonNullBlock = nullIsTrue ? branch.FalseBlock : branch.TrueBlock;
        return true;
    }

    /// <summary>
    /// 失败边不是同一块时：两边若只是把同一组局部抄到回边，再跳到同一块，
    /// 那仍是一次 <c>is T</c> 的失败。拷贝必须逐条相同，否则两条边的值不一样，不能并。
    /// </summary>
    private static bool FailuresConverge(
        int left,
        int right,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (ResolveThroughTrampolines(left, blocks) == ResolveThroughTrampolines(right, blocks))
        {
            return true;
        }

        return TryPhiCopy(left, blocks, out var leftJoin, out var leftCopies)
            && TryPhiCopy(right, blocks, out var rightJoin, out var rightCopies)
            && leftJoin == rightJoin
            && SameCopies(leftCopies, rightCopies);
    }

    private static bool TryPhiCopy(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int join,
        out ImmutableArray<SemanticStatement> copies)
    {
        join = 0;
        copies = [];
        // 失败边先隔着几层只有 goto 的跳板，再到那块 φ 拷贝。
        blockId = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(blockId, out var block)
            || block.ExceptionSuccessors.Length != 0
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch branch)
        {
            return false;
        }

        // φ 拷贝的值没有副作用：局部、形参、活入值，或常数（as 失败那一侧的 `r = null`）。
        for (var index = 0; index < block.Statements.Length - 1; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Local or SemanticExpression.Unknown or SemanticExpression.Parameter or SemanticExpression.Constant
                })
            {
                return false;
            }
        }

        join = ResolveThroughTrampolines(branch.TargetBlock, blocks);
        copies = block.Statements[..^1];
        return true;
    }

    private static bool SameCopies(
        ImmutableArray<SemanticStatement> left,
        ImmutableArray<SemanticStatement> right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (left[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local first, Value: var leftValue }
                || right[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local second, Value: var rightValue }
                || first.Id != second.Id
                || !SameCopyValue(leftValue, rightValue))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameCopyValue(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id
        || left is SemanticExpression.Parameter leftParameter
            && right is SemanticExpression.Parameter rightParameter
            && leftParameter.Index == rightParameter.Index
        || left is SemanticExpression.Unknown && right is SemanticExpression.Unknown
        || left is SemanticExpression.Constant
            && right is SemanticExpression.Constant
            && SemanticConstants.TryInt64(left, out var leftBits)
            && SemanticConstants.TryInt64(right, out var rightBits)
            && leftBits == rightBits
        || left.Equals(right);

    private static int ResolveThroughTrampolines(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump)
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    private static bool IsPureAssignment(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
        && SemanticExpressionWalk.All(assign.Value).All(expression => expression switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject => false,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("load.", StringComparison.Ordinal)
                || name.StartsWith("metadata.", StringComparison.Ordinal)
                || name.StartsWith("arm64.", StringComparison.Ordinal)
                || name.StartsWith("ptr.", StringComparison.Ordinal)
                || name == "ssa.select",
            _ => true
        });

    private static bool TryTypeKeyFromName(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type)
    {
        type = default!;
        // 先从深度比较两侧的类型槽表达式取键（带程序集），取不到再按全名建键。
        if (PeelConversions(branch.Condition) is SemanticExpression.Binary comparison)
        {
            foreach (var side in new[] { comparison.Left, comparison.Right })
            {
                if (TryOffsetLoad(PeelConversions(side), depthOffset, definitions, out var basis)
                    && TryTypeKey(basis, definitions, typeLocals, out type)
                    && string.Equals($"{type.Namespace}.{type.Name}".TrimStart('.'), typeName.TrimStart('.'), StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName("", typeName) is { } key)
        {
            type = key;
            return true;
        }

        return false;
    }

    private static bool TryInlinedClassCastSuccess(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        long hierarchyOffset,
        long pointerSize,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType,
        out SemanticExpression.NewObject? nullFailure,
        out bool depthCheck)
    {
        success = 0;
        castObj = null;
        castType = null;
        nullFailure = null;
        depthCheck = false;
        var condition = PeelConversions(branch.Condition);
        if (condition is not SemanticExpression.Binary comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (TryDepthCompare(
                comparison.Operator,
                left,
                right,
                branch,
                blocks,
                definitions,
                typeLocals,
                depthOffset,
                out success,
                out castObj,
                out castType,
                out nullFailure))
        {
            depthCheck = true;
            return true;
        }

        return TryHierarchyCompare(
            comparison.Operator,
            left,
            right,
            branch,
            blocks,
            definitions,
            typeLocals,
            hierarchyOffset,
            pointerSize,
            out success,
            out castObj,
            out castType,
            out nullFailure);
    }

    private static bool TryDepthCompare(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType,
        out SemanticExpression.NewObject? nullFailure)
    {
        success = 0;
        castObj = null;
        castType = null;
        nullFailure = null;
        if (op is not ("<" or ">" or "lt" or "gt" or "<u" or ">u"))
        {
            return false;
        }

        if (!TryOffsetLoad(left, depthOffset, definitions, out var leftBasis)
            || !TryOffsetLoad(right, depthOffset, definitions, out var rightBasis))
        {
            return false;
        }

        var leftIsType = TryTypeName(leftBasis, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(rightBasis, definitions, typeLocals, out var rightType);
        SemanticExpression obj;
        SemanticExpression typeSide;
        string typeName;
        bool objShallowerIsTrue;
        if (leftIsType && !rightIsType && TryHierarchyObject(rightBasis, definitions, typeLocals, out obj))
        {
            typeName = leftType;
            typeSide = leftBasis;
            objShallowerIsTrue = op is ">" or "gt" or ">u";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            typeSide = rightBasis;
            objShallowerIsTrue = op is "<" or "lt" or "<u";
        }
        else
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine(
                    $"[castclass] depth-compare 认不出：left={SemanticDump.Expression(leftBasis)} type={leftIsType} right={SemanticDump.Expression(rightBasis)} type={rightIsType}");
            }

            return false;
        }

        var throwBlock = objShallowerIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = objShallowerIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                typeName,
                obj,
                out nullFailure))
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine($"[castclass] obj={SemanticDump.Expression(obj)} type={typeName} 失败边 B{throwBlock} 不是 raise 助手块");
            }

            return false;
        }

        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    private static bool TryHierarchyCompare(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType,
        out SemanticExpression.NewObject? nullFailure)
    {
        success = 0;
        castObj = null;
        castType = null;
        nullFailure = null;
        if (op is not ("==" or "!=" or "eq" or "ne"))
        {
            return false;
        }

        var leftIsType = TryTypeName(left, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(right, definitions, typeLocals, out var rightType);
        if (leftIsType == rightIsType)
        {
            return false;
        }

        var typeName = leftIsType ? leftType : rightType;
        var typeSide = leftIsType ? left : right;
        var slot = leftIsType ? right : left;
        if (!ContainsOffsetLoad(slot, hierarchyOffset, definitions, 0)
            || !ContainsNegativePointerLoad(slot, pointerSize, definitions, 0)
            || !TryFindHierarchyObject(slot, hierarchyOffset, definitions, typeLocals, out var obj))
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine(
                    $"[castclass] hierarchy-compare 认不出：slot={SemanticDump.Expression(slot)} type={typeName} "
                    + $"offset={ContainsOffsetLoad(slot, hierarchyOffset, definitions, 0)} neg={ContainsNegativePointerLoad(slot, pointerSize, definitions, 0)}");
            }

            return false;
        }

        var mismatchIsTrue = op is "!=" or "ne";
        var throwBlock = mismatchIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = mismatchIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                typeName,
                obj,
                out nullFailure))
        {
            return false;
        }

        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    private static bool TryOffsetLoad(
        SemanticExpression expression,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression basis)
    {
        basis = default!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[^1], out var offset)
            || offset != fieldOffset)
        {
            return false;
        }

        basis = PeelConversions(load.Arguments[0]);
        return true;
    }

    private static bool ContainsOffsetLoad(
        SemanticExpression expression,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 10)
        {
            return false;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary binary:
                return ContainsOffsetLoad(binary.Left, fieldOffset, definitions, depth + 1)
                    || ContainsOffsetLoad(binary.Right, fieldOffset, definitions, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.unknown" or "load.compound"
                    && intrinsic.Arguments.Length >= 2
                    && SemanticConstants.TryInt64(intrinsic.Arguments[^1], out var offset)
                    && offset == fieldOffset)
                {
                    return true;
                }

                return intrinsic.Arguments.Any(argument =>
                    ContainsOffsetLoad(argument, fieldOffset, definitions, depth + 1));
            default:
                return false;
        }
    }

    private static bool ContainsNegativePointerLoad(
        SemanticExpression expression,
        long pointerSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 10)
        {
            return false;
        }

        if (Il2CppClassFacts.TryHierarchySlot(expression, definitions, out _, out _))
        {
            return true;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary binary:
                return ContainsNegativePointerLoad(binary.Left, pointerSize, definitions, depth + 1)
                    || ContainsNegativePointerLoad(
                        binary.Right, pointerSize, definitions, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.unknown" or "load.compound"
                    && intrinsic.Arguments.Length >= 2
                    && SemanticConstants.TryInt64(intrinsic.Arguments[^1], out var offset)
                    && offset == -pointerSize)
                {
                    return true;
                }

                return intrinsic.Arguments.Any(argument =>
                    ContainsNegativePointerLoad(argument, pointerSize, definitions, depth + 1));
            default:
                return false;
        }
    }

    private static bool TryFindHierarchyObject(
        SemanticExpression expression,
        long hierarchyOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj)
    {
        obj = default!;
        return TryFindHierarchyObject(
            expression, hierarchyOffset, definitions, typeLocals, 0, out obj);
    }

    private static bool TryFindHierarchyObject(
        SemanticExpression expression,
        long hierarchyOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        int depth,
        out SemanticExpression obj)
    {
        obj = default!;
        if (depth > 10)
        {
            return false;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            && SemanticConstants.TryInt64(load.Arguments[^1], out var offset)
            && offset == hierarchyOffset
            && TryHierarchyObject(load.Arguments[0], definitions, typeLocals, out obj))
        {
            return true;
        }

        switch (current)
        {
            case SemanticExpression.Binary binary:
                return TryFindHierarchyObject(
                           binary.Left,
                           hierarchyOffset,
                           definitions,
                           typeLocals,
                           depth + 1,
                           out obj)
                    || TryFindHierarchyObject(
                           binary.Right,
                           hierarchyOffset,
                           definitions,
                           typeLocals,
                           depth + 1,
                           out obj);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (TryFindHierarchyObject(
                            argument,
                            hierarchyOffset,
                            definitions,
                            typeLocals,
                            depth + 1,
                            out obj))
                    {
                        return true;
                    }
                }

                return false;
            default:
                return false;
        }
    }

    private static SemanticStatement RewriteIsInst(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded,
        IReadOnlySet<int>? klassPointerLocals = null,
        IReadOnlyDictionary<int, SemanticExpression>? klassPointerOwners = null) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteIsInst(assign.Value, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteIsInst(expression.Value, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteIsInst(value, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteIsInst(thrown.Value, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteIsInst(
                    branch.Condition,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded,
                    klassPointerLocals,
                    klassPointerOwners)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteIsInst(
                    store.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded,
                    klassPointerLocals,
                    klassPointerOwners)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteIsInst(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded,
        IReadOnlySet<int>? klassPointerLocals = null,
        IReadOnlyDictionary<int, SemanticExpression>? klassPointerOwners = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        var changed = false;
        foreach (var argument in arguments)
        {
            var next = RewriteIsInst(argument, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners);
            changed |= !ReferenceEquals(next, argument);
            builder.Add(next);
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    private static SemanticExpression RewriteIsInst(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded,
        IReadOnlySet<int>? klassPointerLocals = null,
        IReadOnlyDictionary<int, SemanticExpression>? klassPointerOwners = null)
    {
        // 先认整条 HasParentUnsafe（`depth && slot` / `depth || !slot`）。
        // 子式里的深度读可能已经丢成 default / 多写局部，必须在下钻之前看父式。
        if (TryHasParentUnsafeBoolean(expression, definitions, typeLocals, layout, out var earlyTest, klassPointerLocals, klassPointerOwners))
        {
            folded++;
            return earlyTest;
        }

        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteIsInst(binary.Left, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners),
                Right = RewriteIsInst(binary.Right, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteIsInst(unary.Operand, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteIsInst(receiver, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
                    : null,
                Arguments = RewriteIsInst(call.Arguments, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteIsInst(
                    intrinsic.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded,
                    klassPointerLocals,
                    klassPointerOwners)
            },
            SemanticExpression.Field { Receiver: { } receiver } field => field with
            {
                Receiver = RewriteIsInst(receiver, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteIsInst(element.Array, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners),
                Index = RewriteIsInst(element.Index, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners),
                Second = element.Second is { } trailing ? RewriteIsInst(trailing, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteIsInst(
                    created.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded,
                    klassPointerLocals,
                    klassPointerOwners)
            },
            _ => expression
        };

        if (TryIsInstSealed(rewritten, definitions, typeLocals, out var obj, out var type))
        {
            folded++;
            return new SemanticExpression.Unary(
                "as",
                obj,
                new TypeConstraint.ManagedReference(type, rewritten.Evidence),
                rewritten.Evidence.Union(obj.Evidence));
        }

        if (TryHasParentUnsafeBoolean(
                rewritten,
                definitions,
                typeLocals,
                layout,
                out var isTest,
                klassPointerLocals,
                klassPointerOwners))
        {
            folded++;
            return isTest;
        }

        if (TryAsPointerLane(rewritten, out var asExpr))
        {
            folded++;
            return asExpr;
        }

        return rewritten;
    }

    /// <summary>
    /// 内联 <c>HasParentUnsafe</c> 的布尔形：
    /// <c>depth(obj) &gt;= depth(T) &amp;&amp; hierarchy[T.depth-1] == T</c> → <c>(obj as T) != null</c>；
    /// <c>depth &lt; || slot !=</c> → <c>(obj as T) == null</c>；
    /// <c>select(depth_ok, slot==T, 0)</c> 同样是 <c>is T</c>。
    /// klass 指针常被剥掉，<c>load.unknown(obj, typeHierarchyDepth)</c> 也认。
    /// </summary>
    private static bool TryHasParentUnsafeBoolean(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        IStaticFieldLookup? layout,
        out SemanticExpression isTest,
        IReadOnlySet<int>? klassPointerLocals = null,
        IReadOnlyDictionary<int, SemanticExpression>? klassPointerOwners = null)
    {
        isTest = default!;
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return false;
        }

        if (expression is SemanticExpression.Binary { Operator: "&&" or "&" or "and" or "||" or "|" or "or" } binary
            && TryHasParentUnsafePair(
                binary.Left,
                binary.Right,
                binary.Operator is "&&" or "&" or "and",
                definitions,
                typeLocals,
                depth,
                hierarchy,
                pointerSize,
                out var obj,
                out var type,
                out var isMatch)
            && TryResolveKlassPointerObject(ref obj, klassPointerLocals, klassPointerOwners))
        {
            isTest = isMatch
                ? TypeIsTest(obj, type, expression.Evidence)
                : TypeIsNotTest(obj, type, expression.Evidence);
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            && TryDepthPredicate(test, definitions, typeLocals, depth, out obj, out var typeName, out var deepIsTrue)
            && TryResolveKlassPointerObject(ref obj, klassPointerLocals, klassPointerOwners)
            && TryTypeKeyFromTypeName(test, definitions, typeLocals, depth, typeName, out type)
            && !IsPrimitive(type))
        {
            if (deepIsTrue
                && TryHierarchyPredicate(whenTrue, definitions, typeLocals, hierarchy, pointerSize, out var selectObj, out var selectType, out var eqIsTrue)
                && TryResolveKlassPointerObject(ref selectObj, klassPointerLocals, klassPointerOwners)
                && eqIsTrue
                && string.Equals(typeName, selectType, StringComparison.Ordinal)
                && SameObject(obj, selectObj, definitions)
                && IsZeroConstant(whenFalse))
            {
                isTest = TypeIsTest(obj, type, expression.Evidence);
                return true;
            }

            if (!deepIsTrue
                && IsZeroConstant(whenTrue)
                && TryHierarchyPredicate(whenFalse, definitions, typeLocals, hierarchy, pointerSize, out selectObj, out selectType, out eqIsTrue)
                && TryResolveKlassPointerObject(ref selectObj, klassPointerLocals, klassPointerOwners)
                && eqIsTrue
                && string.Equals(typeName, selectType, StringComparison.Ordinal)
                && SameObject(obj, selectObj, definitions))
            {
                isTest = TypeIsTest(obj, type, expression.Evidence);
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 深度读丢成 default / 多写局部时，只要同一条 AND/OR 里还有
    /// <c>T.depth</c> 与 <c>hierarchy[T.depth-1] == T</c>，仍是 <c>HasParentUnsafe</c>。
    /// </summary>
    private static bool TryHasParentUnsafePair(
        SemanticExpression left,
        SemanticExpression right,
        bool conjunction,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out TypeKey type,
        out bool isMatch)
    {
        obj = default!;
        type = default!;
        isMatch = false;
        if (TryDepthPredicate(left, definitions, typeLocals, depthOffset, out var depthObj, out var depthType, out var deepEnough)
            && TryHierarchyPredicate(right, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierObj, out var hierType, out var equal)
            && string.Equals(depthType, hierType, StringComparison.Ordinal)
            && SameObject(depthObj, hierObj, definitions)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, depthType, out type))
        {
            obj = depthObj;
            return FinishHasParentPair(conjunction, deepEnough, equal, out isMatch);
        }

        if (TryDepthPredicate(right, definitions, typeLocals, depthOffset, out depthObj, out depthType, out deepEnough)
            && TryHierarchyPredicate(left, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && string.Equals(depthType, hierType, StringComparison.Ordinal)
            && SameObject(depthObj, hierObj, definitions)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, depthType, out type))
        {
            obj = depthObj;
            return FinishHasParentPair(conjunction, deepEnough, equal, out isMatch);
        }

        if (TryHierarchyPredicate(left, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && MentionsTypeDepth(right, definitions, typeLocals, depthOffset, hierType)
            && TryResolveTypeKey(right, left, definitions, typeLocals, depthOffset, hierType, out type))
        {
            obj = hierObj;
            return FinishHasParentPair(conjunction, depthOk: conjunction, equal, out isMatch);
        }

        if (TryHierarchyPredicate(right, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && MentionsTypeDepth(left, definitions, typeLocals, depthOffset, hierType)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, hierType, out type))
        {
            obj = hierObj;
            return FinishHasParentPair(conjunction, depthOk: conjunction, equal, out isMatch);
        }

        return false;
    }

    private static bool FinishHasParentPair(bool conjunction, bool depthOk, bool equal, out bool isMatch)
    {
        if (conjunction)
        {
            isMatch = depthOk && equal;
            return isMatch;
        }

        isMatch = false;
        return !depthOk && !equal;
    }

    private static bool TryResolveTypeKey(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type) =>
        (TryTypeKeyFromTypeName(left, definitions, typeLocals, depthOffset, typeName, out type)
            || TryTypeKeyFromTypeName(right, definitions, typeLocals, depthOffset, typeName, out type)
            || TryTypeKeyFromFullName(typeName, out type))
        && !IsPrimitive(type);

    private static bool MentionsTypeDepth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        string typeName)
    {
        var current = PeelDefined(PeelConversions(expression), definitions);
        if (current is not SemanticExpression.Binary comparison)
        {
            return TryOffsetLoad(current, depthOffset, definitions, out var basis)
                && TryTypeName(basis, definitions, typeLocals, out var name)
                && string.Equals(name, typeName, StringComparison.Ordinal);
        }

        return MentionsTypeDepth(comparison.Left, definitions, typeLocals, depthOffset, typeName)
            || MentionsTypeDepth(comparison.Right, definitions, typeLocals, depthOffset, typeName);
    }

    private static SemanticExpression TypeIsTest(
        SemanticExpression obj,
        TypeKey type,
        EvidenceSet evidence)
    {
        var asType = new TypeConstraint.ManagedReference(type, evidence);
        return new SemanticExpression.Binary(
            "!=",
            new SemanticExpression.Unary("as", obj, asType, evidence),
            new SemanticExpression.Constant(null, asType, evidence),
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    private static SemanticExpression TypeIsNotTest(
        SemanticExpression obj,
        TypeKey type,
        EvidenceSet evidence)
    {
        var asType = new TypeConstraint.ManagedReference(type, evidence);
        return new SemanticExpression.Binary(
            "==",
            new SemanticExpression.Unary("as", obj, asType, evidence),
            new SemanticExpression.Constant(null, asType, evidence),
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    /// <summary>
    /// 收集方法内曾被赋值为对象头（<c>load.unknown(x)</c> / <c>load.unknown(x, 0)</c> / <c>load.compound(x)</c>）的局部：
    /// 它们装的是 <c>Il2CppClass*</c> 指针而非托管对象本身；若一个 klass 局部在方法内的每次赋值都来自同一托管对象（允许经
    /// <c>(T)obj</c> / <c>obj as T</c> 引用转换），则同时记录其唯一宿主对象，供类型测试还原为 <c>obj is T</c>；
    /// 否则在各形态匹配中拒绝把 klass 局部本身写成 <c>klass is T</c>。
    /// </summary>
    private static (HashSet<int> KlassLocals, Dictionary<int, SemanticExpression> UniqueOwners) CollectKlassPointerInfo(SemanticMethod method)
    {
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        var klassLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var raw })
            {
                continue;
            }

            if (!allAssigns.TryGetValue(local.Id, out var list))
            {
                allAssigns[local.Id] = list = [];
            }

            list.Add(raw);
            if (TryKlassLoadBasis(raw) is not null)
            {
                klassLocals.Add(local.Id);
            }
        }

        var owners = new Dictionary<int, SemanticExpression>();
        foreach (var id in klassLocals)
        {
            if (!allAssigns.TryGetValue(id, out var values) || values.Count == 0)
            {
                continue;
            }

            SemanticExpression? agreed = null;
            var ok = true;
            foreach (var value in values)
            {
                if (TryKlassLoadBasis(value) is not { } basis)
                {
                    ok = false;
                    break;
                }

                var root = PeelReferenceCasts(basis);
                if (root is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field))
                {
                    ok = false;
                    break;
                }

                if (agreed is null)
                {
                    agreed = root;
                }
                else if (!SemanticDefinitions.StructurallyEqual(agreed, root))
                {
                    ok = false;
                    break;
                }
            }

            if (ok && agreed is not null)
            {
                owners[id] = agreed;
            }
        }

        return (klassLocals, owners);
    }

    private static SemanticExpression? TryKlassLoadBasis(SemanticExpression raw)
    {
        var value = PeelConversions(raw);
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load
            && (load.Arguments.Length == 1
                || (SemanticConstants.TryInt64(load.Arguments[1], out var zero) && zero == 0)))
        {
            return load.Arguments[0];
        }

        return null;
    }

    private static SemanticExpression PeelReferenceCasts(SemanticExpression expression)
    {
        var current = PeelConversions(expression);
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "as" or "cast" or "copy", Operand: var inner })
            {
                current = PeelConversions(inner);
                continue;
            }

            break;
        }

        return current;
    }

    private static bool TryResolveKlassPointerObject(
        ref SemanticExpression obj,
        IReadOnlySet<int>? klassPointerLocals,
        IReadOnlyDictionary<int, SemanticExpression>? klassPointerOwners)
    {
        if (klassPointerLocals is null || obj is not SemanticExpression.Local local || !klassPointerLocals.Contains(local.Id))
        {
            return true;
        }

        if (klassPointerOwners is not null && klassPointerOwners.TryGetValue(local.Id, out var owner))
        {
            obj = owner;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 深度 / typeHierarchy 读的基址：<c>obj-&gt;klass</c>，或 klass 已被剥掉后的对象本身。
    /// TypeInfo 一侧不算对象。
    /// </summary>
    private static bool TryHierarchyObject(
        SemanticExpression basis,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj)
    {
        if (IsKlassLoad(basis, definitions, typeLocals, out obj))
        {
            return true;
        }

        if (TryTypeName(basis, definitions, typeLocals, out _))
        {
            obj = default!;
            return false;
        }

        obj = PeelConversions(SemanticDefinitions.Deref(basis, definitions));
        return obj is not SemanticExpression.Constant
            && !IsIntegerZero(obj)
            && obj is not SemanticExpression.Unknown;
    }

    /// <summary><c>depth(obj) op depth(T)</c> 作为布尔，给出对象、类型名、以及该布尔为真是否表示深度够。</summary>
    private static bool TryDepthPredicate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        out SemanticExpression obj,
        out string typeName,
        out bool deepEnoughIsTrue)
    {
        obj = default!;
        typeName = "";
        deepEnoughIsTrue = false;
        var condition = PeelDefined(PeelConversions(expression), definitions);
        if (condition is not SemanticExpression.Binary { Operator: "<" or ">" or "lt" or "gt" or "<=" or ">=" or "le" or "ge" or "<u" or ">u" or "<=u" or ">=u" } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (!TryOffsetLoad(left, depthOffset, definitions, out var leftBasis)
            || !TryOffsetLoad(right, depthOffset, definitions, out var rightBasis))
        {
            return false;
        }

        var leftIsType = TryTypeName(leftBasis, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(rightBasis, definitions, typeLocals, out var rightType);
        bool objShallowerIsTrue;
        if (leftIsType && !rightIsType && TryHierarchyObject(rightBasis, definitions, typeLocals, out obj))
        {
            typeName = leftType;
            objShallowerIsTrue = comparison.Operator is ">" or "gt" or ">u" or ">=" or "ge" or ">=u";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            objShallowerIsTrue = comparison.Operator is "<" or "lt" or "<u" or "<=" or "le" or "<=u";
        }
        else
        {
            return false;
        }

        deepEnoughIsTrue = !objShallowerIsTrue;
        return true;
    }

    private static bool TryHierarchyPredicate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName,
        out bool equalIsTrue) =>
        TryHierarchyCondition(
            PeelDefined(expression, definitions),
            definitions,
            typeLocals,
            hierarchyOffset,
            pointerSize,
            out obj,
            out typeName,
            out equalIsTrue);
}
