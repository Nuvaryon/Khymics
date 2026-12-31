using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public static partial class RuntimeHelperCallFolding
{
    private const int MaximumClassCheckRounds = 64;

    /// <summary>IL2CPP_TRACE_CLASSCHECK=1：每个深度比较为什么收 / 没收。</summary>
    private static readonly bool s_traceClassChecks = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLASSCHECK") == "1";

    /// <summary>
    /// 内联 <c>IsInstClass(o, T)</c> 的通用认法，不看续流长什么样。libil2cpp 2020–6000 的检查是
    /// <c>klass(o)-&gt;typeHierarchyDepth &gt;= T-&gt;typeHierarchyDepth &amp;&amp; klass(o)-&gt;typeHierarchy[T.depth - 1] == T</c>：
    /// 一次深度比较 D，深度够的那臂里再比一次继承槽 S（分支或 select）。o 非空时 <c>o is T</c> ⇔ D ∧ S，
    /// 所以 D 为真的地方 S 就是 <c>o is T</c>——这一步是精确的改写。
    ///
    /// 难的是 D 本身：源码里没有它。D 为假时 <c>o is T</c> 也为假；只要「深臂在 <c>o is T</c> 为假时」与浅臂做的是同一件事，
    /// D 就可以去掉、一律走深臂。clang 在这里做过的变换五花八门：两臂各抄一份续流（尾复制）、后面紧接的测试抄进两臂、
    /// φ 拷贝落在测试块自己的出边上、select 臂上不是 o 而是别的值（<c>e is OperationCanceledException ? Canceled : Faulted</c>）。
    /// 所以不认形状，而是把两臂同步执行一遍（<see cref="ClassCheckCoSimulation"/>）：纯赋值记账、副作用逐句对齐、
    /// 条件按极性配对，走到同一处时只许死局部不一样。
    ///
    /// klass 与深度的读常被 GVN-PRE 提到前面、在汇合点成了 φ（<c>if (v is JProperty p) v = p.Value; return v as JValue;</c>
    /// 里非 JProperty 那条路复用了入口读过的 <c>klass(v)</c>）。o 与 klass / 深度的关系因此不按单一定义认，
    /// 而是沿每条到达的路倒着证（<see cref="ClassCheckFacts"/>）。偏移都来自画像。
    /// </summary>
    private static SemanticMethod FoldInlinedClassChecks(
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

        // 证不出来的深度比较这一趟不再试：每收一处都要从头扫，几十处检查的大方法不能每轮重做一遍同步执行。
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, layout as IInstanceFieldLookup);
        var failed = new HashSet<int>();
        for (var round = 0; round < MaximumClassCheckRounds; round++)
        {
            if (FoldOneClassCheck(method, hierarchy, depth, (int)pointerSize, coreLib, methodTypeLocals, failed) is not { } next)
            {
                break;
            }

            method = next;
            folded++;
            // 一处类型检查收合（如拆开尾合并共享继承槽块）后，原先因共享槽或局部定型未就绪而跳过的其它检查可能已满足条件。
            failed.Clear();
        }

        for (var round = 0; round < MaximumClassCheckRounds; round++)
        {
            if (DropOneCastNullTest(method, failed) is not { } next)
            {
                break;
            }

            method = next;
            folded++;
        }

        return method;
    }

    /// <summary>
    /// IsInstClass 自己的空检查 <c>if (o == null) r = null</c> 常被尾复制成两份续流：非空那臂走到 <c>o as T</c>，空那臂是同一段代码
    /// 把 r 代成 null 的副本。<c>null as T</c> 就是 null，所以只要非空臂在 <c>o == null</c> 时与空臂做的是同一件事，这次判空就是多余的。
    /// 只看被 <c>as</c> 用到的对象，用户自己的判空（非空臂里有解引用、副作用）证不出等价，原样留着。
    /// </summary>
    private static SemanticMethod? DropOneCastNullTest(SemanticMethod method, HashSet<int> failed)
    {
        var cast = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Unary>()
            .Where(unary => unary.Operator == "as")
            .Select(unary => PeelConversions(unary.Operand))
            .Where(operand => operand is SemanticExpression.Local or SemanticExpression.Parameter)
            .ToList();
        if (cast.Count == 0)
        {
            return null;
        }

        Dictionary<int, SemanticBlock>? blocks = null;
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        foreach (var block in method.Blocks)
        {
            if (failed.Contains(-block.Id - 1)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryObjectNullTest(branch, out var tested, out var whenNull, out var whenNotNull)
                || whenNull == whenNotNull
                || !cast.Any(operand => StructuralEquality.Equal(operand, tested)))
            {
                continue;
            }

            failed.Add(-block.Id - 1);
            blocks ??= method.Blocks.ToDictionary(item => item.Id);
            definitions ??= SemanticDefinitions.Collect(method);
            var simulation = new ClassCheckCoSimulation(blocks, blocks, new HashSet<int> { block.Id }, tested, objectIsNull: true, definitions: definitions);
            if (!simulation.Equivalent(whenNotNull, whenNull))
            {
                if (s_traceClassChecks)
                {
                    Console.Error.WriteLine($"[classcheck] {method.Method} B{block.Id} 判空 {SemanticDump.Expression(tested)} 留着：{simulation.Failure}");
                }

                continue;
            }

            if (s_traceClassChecks)
            {
                Console.Error.WriteLine($"[classcheck] {method.Method} B{block.Id} 判空 {SemanticDump.Expression(tested)} 多余，去掉空臂 B{whenNull}");
            }

            failed.Remove(-block.Id - 1);
            return SemanticReachability.KeepReachable(method, new Dictionary<int, SemanticBlock>
            {
                [block.Id] = block with
                {
                    Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(whenNotNull, branch.Evidence)]
                }
            });
        }

        return null;
    }

    /// <summary><c>o == null</c> / <c>o != null</c>（o 是局部或形参，null 也可能写成 0）。</summary>
    private static bool TryObjectNullTest(SemanticStatement.ConditionalBranch branch, out SemanticExpression tested, out int whenNull, out int whenNotNull)
    {
        tested = branch.Condition;
        whenNull = whenNotNull = 0;
        if (PeelConversions(branch.Condition) is not SemanticExpression.Binary { Operator: "==" or "!=" } compare)
        {
            return false;
        }

        var (candidate, other) = IsZeroConstant(compare.Right) ? (compare.Left, compare.Right) : (compare.Right, compare.Left);
        candidate = PeelConversions(candidate);
        if (!IsZeroConstant(other) || candidate is not (SemanticExpression.Local or SemanticExpression.Parameter))
        {
            return false;
        }

        tested = candidate;
        (whenNull, whenNotNull) = compare.Operator == "=="
            ? (branch.TrueBlock, branch.FalseBlock)
            : (branch.FalseBlock, branch.TrueBlock);
        return true;
    }

    private static SemanticMethod? FoldOneClassCheck(
        SemanticMethod method,
        long hierarchy,
        long depth,
        int pointerSize,
        string coreLib,
        IReadOnlyDictionary<int, TypeKey> methodTypeLocals,
        HashSet<int> failed)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        var landings = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }

            landings.UnionWith(block.ExceptionSuccessors);
        }

        ClassCheckFacts? facts = null;
        Dictionary<int, IReadOnlyDictionary<int, TypeKey>>? reaching = null;
        Dictionary<int, ImmutableDictionary<int, SemanticExpression>>? reachingConstants = null;
        foreach (var block in method.Blocks)
        {
            if (failed.Contains(block.Id) || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            reaching ??= ReachingTypeLocals(method);
            var typeLocals = ScopedTypeLocals(block, methodTypeLocals, reaching.GetValueOrDefault(block.Id));
            var blockDefinitions = BlockDefinitions(definitions, block);
            if (!TryDepthOperands(branch, blockDefinitions, typeLocals, depth, out var objectDepth, out var typeBasis, out var typeName, out var deep, out var shallow)
                || deep == shallow
                || deep == block.Id
                || shallow == block.Id
                || !blocks.TryGetValue(deep, out var deepBlock)
                || predecessors.GetValueOrDefault(deep) is not [var only] || only != block.Id
                || landings.Contains(deep))
            {
                continue;
            }

            failed.Add(block.Id);
            var originalDeepBlock = deepBlock;
            var inlinedSharedSlot = false;
            var slotBlock = deepBlock;
            var slotBlockId = deep;
            var prefixDefinitions = blockDefinitions;
            if (!HasAnyHierarchySlotRead(deepBlock, blockDefinitions))
            {
                if (TryPurePrefixSlotBlock(deepBlock, block.Id, shallow, blocks, predecessors, landings, blockDefinitions, out slotBlock, out slotBlockId))
                {
                    prefixDefinitions = BlockDefinitions(blockDefinitions, deepBlock);
                }
                else if (TryInlineSharedSlotBlock(deepBlock, block.Id, shallow, blocks, landings, blockDefinitions, out var inlinedDeep))
                {
                    // LLVM 把多处相同 `as T` 检查的继承槽块尾合并成一个共享后继（如循环前后各做一次 `x as T` 共用 B56）：
                    // 将该共享继承槽块内联回本深度检查的私有单前驱深臂，再按统一互模拟与改写路径收合。
                    slotBlock = inlinedDeep;
                    slotBlockId = deep;
                    blocks[deep] = inlinedDeep;
                    deepBlock = inlinedDeep;
                    inlinedSharedSlot = true;
                }
                else if (TryDropRedundantDepthGuard(
                    method, block, branch, objectDepth, typeBasis, typeName, deep, shallow, deepBlock,
                    blockDefinitions, typeLocals, blocks, predecessors, landings, depth, pointerSize, coreLib,
                    ref facts, ref reachingConstants) is { } droppedRedundant)
                {
                    failed.Remove(block.Id);
                    Note(block, $"深臂已改写为 as {typeName}，去掉冗余深度检查与浅臂 B{shallow}");
                    return droppedRedundant;
                }
                else
                {
                    continue;
                }
            }

            var deepTypeLocals = ScopedTypeLocals(slotBlock, methodTypeLocals, reaching.GetValueOrDefault(slotBlockId));
            var deepDefinitions = BlockDefinitions(prefixDefinitions, slotBlock);
            facts ??= new ClassCheckFacts(blocks, predecessors, landings, method.EntryBlockId);
            if (!TryCheckedObject(method, block, objectDepth, slotBlock, deepDefinitions, deepTypeLocals, blockDefinitions, typeLocals, blocks, predecessors, typeName, hierarchy, depth, pointerSize, facts, out var obj, out var slots))
            {
                if (inlinedSharedSlot)
                {
                    blocks[deep] = originalDeepBlock;
                }

                Note(block, $"没认出被测对象（{typeName}）");
                continue;
            }

            TypeKey? resolved = TryTypeKey(typeBasis, blockDefinitions, typeLocals, out var typed)
                ? typed
                : FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                    typeName.StartsWith("System.", StringComparison.Ordinal) ? coreLib : "",
                    typeName);
            if (resolved is not { } type || IsPrimitive(type))
            {
                if (inlinedSharedSlot)
                {
                    blocks[deep] = originalDeepBlock;
                }

                Note(block, $"类型 {typeName} 没有键或是基元类型");
                continue;
            }

            var evidence = branch.Evidence;
            var asType = new TypeConstraint.ManagedReference(type, evidence);
            if (RewriteDeepArm(method, slotBlock, slots, obj, asType, evidence, deepDefinitions, slotBlockId != deep ? deepBlock : null) is not { } rewrittenDeep)
            {
                if (inlinedSharedSlot)
                {
                    blocks[deep] = originalDeepBlock;
                }

                Note(block, "深臂里还有别处读继承槽");
                continue;
            }

            // 深度检查支配的单入口深臂子区域里，Clang 常在子分支中对同一 (obj, T) 再次读取继承槽
            // （例如 Fish::SlapTail 在 `if (num < -0.3f)` 臂里重算 `Slap(bitten as LivingEntity, bonus2)`）：
            // 只要这些被 deep 严格支配的子块中的继承槽比较经 ClassCheckFacts 同样证得属于同一 (obj, T)，
            // 一并改写为 `obj is T` / `obj as T` 再送入双向互模拟。
            var rewrittenDeepBlocks = new Dictionary<int, SemanticBlock> { [slotBlockId] = rewrittenDeep };
            foreach (var extraId in CollectDominatedDeepBlocks(deep, block.Id, shallow, blocks, predecessors, landings))
            {
                if (extraId == slotBlockId
                    || !blocks.TryGetValue(extraId, out var extraBlock)
                    || !HasAnyHierarchySlotRead(extraBlock))
                {
                    continue;
                }

                var extraTypeLocals = ScopedTypeLocals(extraBlock, methodTypeLocals, reaching.GetValueOrDefault(extraId));
                var extraDefinitions = BlockDefinitions(deepDefinitions, extraBlock);
                if (TryVerifiedSlotsForObject(extraBlock, extraDefinitions, extraTypeLocals, obj, typeName, hierarchy, depth, pointerSize, facts, out var extraSlots)
                    && RewriteDeepArm(method, extraBlock, extraSlots, obj, asType, evidence, extraDefinitions) is { } rewrittenExtra)
                {
                    rewrittenDeepBlocks[extraId] = rewrittenExtra;
                }
            }

            var newBlocks = new Dictionary<int, SemanticBlock>(blocks);
            foreach (var (id, updated) in rewrittenDeepBlocks)
            {
                newBlocks[id] = updated;
            }

            // 仅禁止重新进入深度测试块与深臂入口块：前缀守卫块（slotBlockId != deep）只有 deep 一个前驱，
            // 必然先从 deep 进入 slotBlockId 一次，且若不重入 deep 绝不可能成环。
            var forbidden = new HashSet<int> { block.Id, deep };
            reachingConstants ??= ComputeReachingPureConstants(method, blocks, predecessors, landings);
            var initialStore = reachingConstants.GetValueOrDefault(block.Id)
                ?? ImmutableDictionary<int, SemanticExpression>.Empty;
            var provenNonNull = CollectProvenNonNullReceivers(method, block);
            initialStore = SeedTestBlockFieldComputations(block, initialStore, provenNonNull);
            var simulation = new ClassCheckCoSimulation(newBlocks, blocks, forbidden, obj, testedType: type, definitions: definitions, provenNonNull: provenNonNull);
            if (!simulation.Equivalent(deep, shallow, initialStore))
            {
                if (inlinedSharedSlot)
                {
                    blocks[deep] = originalDeepBlock;
                }

                Note(block, $"深臂在 {SemanticDump.Expression(obj)} 不是 {typeName} 时与浅臂 B{shallow} 不等价：{simulation.Failure}");
                continue;
            }

            failed.Remove(block.Id);

            Note(block, $"收成 {SemanticDump.Expression(obj)} is {typeName}，去掉浅臂 B{shallow}");
            var rewritten = new Dictionary<int, SemanticBlock>(rewrittenDeepBlocks)
            {
                [block.Id] = block with
                {
                    Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(deep, branch.Evidence)]
                }
            };
            var result = SemanticReachability.KeepReachable(method, rewritten);
            foreach (var updated in rewrittenDeepBlocks.Values)
            {
                result = RetypeAsTargets(result, updated, asType);
            }

            return result;
        }

        return null;

        void Note(SemanticBlock at, string message)
        {
            if (s_traceClassChecks)
            {
                Console.Error.WriteLine($"[classcheck] {method.Method} B{at.Id} {message}");
            }
        }
    }

    /// <summary>
    /// 深度比较 <c>depth(klass(o)) ⋚ depth(T)</c>：给出对象一侧的原样操作数（可能是多处赋值的局部）、T 的那个 TypeInfo、
    /// 深度够与不够各走哪块。只认 <c>o ≥ T</c> / <c>o &lt; T</c> 及其换位；差一的写法（<c>o &gt; T</c>）是别的意思。
    /// </summary>
    private static bool TryDepthOperands(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        out SemanticExpression objectDepth,
        out SemanticExpression typeBasis,
        out string typeName,
        out int deepBlock,
        out int shallowBlock)
    {
        objectDepth = typeBasis = branch.Condition;
        typeName = "";
        deepBlock = shallowBlock = 0;
        if (PeelConversions(branch.Condition) is not SemanticExpression.Binary { Operator: "<" or ">" or "<=" or ">=" or "<u" or ">u" or "<=u" or ">=u" } comparison)
        {
            return false;
        }

        var op = comparison.Operator switch
        {
            "<u" => "<",
            ">u" => ">",
            "<=u" => "<=",
            ">=u" => ">=",
            var direct => direct
        };

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        bool IsTypeDepth(SemanticExpression side, out SemanticExpression basis, out string name)
        {
            name = "";
            basis = side;
            return TryOffsetLoad(side, depthOffset, definitions, out basis) && TryTypeName(basis, definitions, typeLocals, out name);
        }

        bool deepWhenTrue;
        if (IsTypeDepth(right, out typeBasis, out typeName) && !IsTypeDepth(left, out _, out _))
        {
            objectDepth = left;
            if (op is ">" or "<=")
            {
                return false;
            }

            deepWhenTrue = op == ">=";
        }
        else if (IsTypeDepth(left, out typeBasis, out typeName) && !IsTypeDepth(right, out _, out _))
        {
            objectDepth = right;
            if (op is "<" or ">=")
            {
                return false;
            }

            deepWhenTrue = op == "<=";
        }
        else
        {
            return false;
        }

        deepBlock = deepWhenTrue ? branch.TrueBlock : branch.FalseBlock;
        shallowBlock = deepWhenTrue ? branch.FalseBlock : branch.TrueBlock;
        return true;
    }

    /// <summary>深臂里一次继承槽比较：第几句、比较本身、比较为真是否表示槽里正是 T。</summary>
    private sealed record ClassCheckSlot(int Index, SemanticExpression Comparison, bool EqualIsTrue);

    /// <summary>
    /// 被测对象 o：深度比较对象一侧的单一定义能直接给出就用它，否则从深臂 select 的臂上找候选（汇合过的 φ 局部）。
    /// 候选要在每条路上都满足：对象一侧的深度 = <c>depth(klass(o))</c>，深臂每处继承槽比较读的是 <c>klass(o)</c> 的表、T 的深度、比的是 T。
    /// 深臂里只要有一处继承槽比较对不上，整个不收（剩下的那次读会在深度不够时越界）。
    /// </summary>
    private static bool TryCheckedObject(
        SemanticMethod method,
        SemanticBlock testBlock,
        SemanticExpression objectDepth,
        SemanticBlock deepBlock,
        IReadOnlyDictionary<int, SemanticExpression> deepDefinitions,
        IReadOnlyDictionary<int, TypeKey> deepTypeLocals,
        IReadOnlyDictionary<int, SemanticExpression> testDefinitions,
        IReadOnlyDictionary<int, TypeKey> testTypeLocals,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        string typeName,
        long hierarchyOffset,
        long depthOffset,
        int pointerSize,
        ClassCheckFacts facts,
        out SemanticExpression obj,
        out ImmutableArray<ClassCheckSlot> slots)
    {
        obj = objectDepth;
        slots = [];
        var found = ImmutableArray.CreateBuilder<(int Index, SemanticExpression Comparison, SemanticExpression Slot, SemanticExpression TypeSide, bool EqualIsTrue)>();
        for (var index = 0; index < deepBlock.Statements.Length; index++)
        {
            foreach (var node in SemanticExpressionWalk.Roots(deepBlock.Statements[index]).SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
                {
                    var leftSlot = IsHierarchySlotRead(comparison.Left, deepDefinitions);
                    var rightSlot = IsHierarchySlotRead(comparison.Right, deepDefinitions);
                    if (leftSlot != rightSlot)
                    {
                        found.Add((index, comparison, leftSlot ? comparison.Left : comparison.Right, leftSlot ? comparison.Right : comparison.Left, comparison.Operator == "=="));
                    }
                }
            }
        }

        // 深臂里别的继承槽读（不在比较里、或比较对象认不出）一律不收：改写之后它们会在深度不够时执行。
        var slotReads = deepBlock.Statements
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Count(node => IsHierarchySlotRead(node, deepDefinitions));
        if (found.Count == 0 || slotReads != found.Count)
        {
            if (s_traceClassChecks)
            {
                Console.Error.WriteLine($"[classcheck]   B{testBlock.Id} 深臂 B{deepBlock.Id}：继承槽比较 {found.Count} 处、继承槽读 {slotReads} 处");
            }

            return false;
        }

        var candidates = new List<SemanticExpression>();
        void AddCandidate(SemanticExpression raw)
        {
            var peeled = PeelReferenceCasts(raw);
            if (peeled is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                && !candidates.Any(item => StructuralEquality.Equal(item, peeled)))
            {
                candidates.Add(peeled);
            }

            if (peeled is SemanticExpression.Local local
                && (testDefinitions.TryGetValue(local.Id, out var def) || deepDefinitions.TryGetValue(local.Id, out def)))
            {
                var unwrappedDef = PeelReferenceCasts(def);
                if (unwrappedDef is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                    && !candidates.Any(item => StructuralEquality.Equal(item, unwrappedDef)))
                {
                    candidates.Add(unwrappedDef);
                }
            }
        }

        var trackedKlassLocals = new HashSet<int>();
        if (TryOffsetLoad(objectDepth, depthOffset, testDefinitions, out var klass))
        {
            if (TryHierarchyObject(klass, testDefinitions, testTypeLocals, out var direct))
            {
                AddCandidate(direct);
            }

            if (PeelConversions(klass) is SemanticExpression.Local klassLocal)
            {
                trackedKlassLocals.Add(klassLocal.Id);
            }
        }
        else if (PeelConversions(objectDepth) is SemanticExpression.Local multiDepthLocal)
        {
            // objectDepth 本身可能是跨分支复用的多赋值局部（例如前一次类型测试与后续分支共享 `x9 = load(klass, 304)`）：
            // 从它的所有偏移 depthOffset 赋值提取 klass 局部种子，再沿 klass 局部反推被测对象候选。
            foreach (var b in blocks.Values)
            {
                foreach (var stmt in b.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var rhs }
                        && dst.Id == multiDepthLocal.Id
                        && TryOffsetLoad(rhs, depthOffset, testDefinitions, out var depthBasis))
                    {
                        if (TryHierarchyObject(depthBasis, testDefinitions, testTypeLocals, out var direct))
                        {
                            AddCandidate(direct);
                        }

                        if (PeelConversions(depthBasis) is SemanticExpression.Local depthKlassLocal)
                        {
                            trackedKlassLocals.Add(depthKlassLocal.Id);
                        }
                    }
                }
            }
        }

        if (trackedKlassLocals.Count > 0)
        {
            // klass 可能是多前驱汇合的 φ 局部（各前驱分别 `k = load.unknown(thing)` / `k = load.unknown((EggSphere)thing)`）：
            // 沿对 k 的所有赋值（及最多 2 层拷贝）反推被测对象候选，再交给 ClassCheckFacts 严格在每条到达路径上证明。
            for (var hop = 0; hop < 2; hop++)
            {
                var added = new List<int>();
                foreach (var b in blocks.Values)
                {
                    foreach (var stmt in b.Statements)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var rhs }
                            && trackedKlassLocals.Contains(dst.Id))
                        {
                            var rhsPeeled = PeelConversions(rhs);
                            if (rhsPeeled is SemanticExpression.Local copySrc && !trackedKlassLocals.Contains(copySrc.Id))
                            {
                                added.Add(copySrc.Id);
                            }
                            else if (rhsPeeled is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis] })
                            {
                                AddCandidate(basis);
                            }
                            else if (rhsPeeled is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basisZero, var offExpr] }
                                && SemanticConstants.TryInt64(offExpr, out var zero) && zero == 0)
                            {
                                AddCandidate(basisZero);
                            }
                        }
                    }
                }

                if (added.Count == 0)
                {
                    break;
                }

                trackedKlassLocals.UnionWith(added);
            }
        }

        foreach (var param in method.Parameters)
        {
            if (param.Type is TypeConstraint.ManagedReference)
            {
                AddCandidate(new SemanticExpression.Parameter(param.Index, param.Name, param.Type, testBlock.Statements[0].Evidence));
            }
        }

        foreach (var node in deepBlock.Statements.SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] })
            {
                AddCandidate(whenTrue);
                AddCandidate(whenFalse);
            }
        }

        var seedBlocks = new List<SemanticBlock> { testBlock, deepBlock };
        if (predecessors.TryGetValue(testBlock.Id, out var testPreds))
        {
            foreach (var predId in testPreds)
            {
                if (blocks.TryGetValue(predId, out var predBlock))
                {
                    seedBlocks.Add(predBlock);
                }
            }
        }

        foreach (var node in seedBlocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis] })
            {
                AddCandidate(basis);
            }
            else if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basisZero, var offExpr] }
                && SemanticConstants.TryInt64(offExpr, out var zero) && zero == 0)
            {
                AddCandidate(basisZero);
            }
        }

        if (s_traceClassChecks)
        {
            Console.Error.WriteLine($"[classcheck]   B{testBlock.Id} 候选 {string.Join("、", candidates.Select(SemanticDump.Expression))}（深度一侧 {SemanticDump.Expression(objectDepth)}）");
        }

        foreach (var candidate in candidates)
        {
            var klassOf = KlassOf(candidate);
            if (!facts.Same(testBlock.Id, testBlock.Statements.Length - 1, objectDepth, OffsetLoad(klassOf, depthOffset, pointerSize)))
            {
                if (s_traceClassChecks)
                {
                    Console.Error.WriteLine($"[classcheck]   B{testBlock.Id} 候选 {SemanticDump.Expression(candidate)}：深度一侧不是它的类的深度");
                }

                continue;
            }

            var verified = found.All(item =>
                TryTypeName(PeelConversions(item.TypeSide), deepDefinitions, deepTypeLocals, out var compared)
                && string.Equals(compared, typeName, StringComparison.Ordinal)
                && Il2CppClassFacts.TryHierarchySlot(item.Slot, deepDefinitions, out var tableRead, out var depthRead)
                && facts.Same(deepBlock.Id, item.Index, tableRead, OffsetLoad(klassOf, hierarchyOffset, pointerSize))
                && TryOffsetLoad(PeelConversions(depthRead), depthOffset, deepDefinitions, out var depthBasis)
                && TryTypeName(depthBasis, deepDefinitions, deepTypeLocals, out var depthType)
                && string.Equals(depthType, typeName, StringComparison.Ordinal));
            if (verified)
            {
                obj = candidate;
                slots = [.. found.Select(item => new ClassCheckSlot(item.Index, item.Comparison, item.EqualIsTrue))];
                return true;
            }

            if (s_traceClassChecks)
            {
                Console.Error.WriteLine($"[classcheck]   B{testBlock.Id} 候选 {SemanticDump.Expression(candidate)}：深臂的继承槽比较对不上（{string.Join("；", found.Select(item => SemanticDump.Expression(item.Comparison)))}）");
            }
        }

        return false;
    }

    /// <summary>
    /// 深臂里的继承槽比较已被前序趟改写成 <c>o as T</c> 时，外层深度比较
    /// <c>if (depth(o) &gt;= depth(T)) r = o as T; else r = null;</c> 已经完全冗余
    /// （<c>o as T</c> 在深度不足时本身即返回 null）：经 <see cref="ClassCheckFacts"/> 确认深度属于 <c>o</c>
    /// 且经 <see cref="ClassCheckCoSimulation"/> 证明 <c>o is T</c> 为假时深臂与浅臂等价，即安全去掉深度检查。
    /// </summary>
    private static SemanticMethod? TryDropRedundantDepthGuard(
        SemanticMethod method,
        SemanticBlock testBlock,
        SemanticStatement.ConditionalBranch branch,
        SemanticExpression objectDepth,
        SemanticExpression typeBasis,
        string typeName,
        int deep,
        int shallow,
        SemanticBlock deepBlock,
        IReadOnlyDictionary<int, SemanticExpression> testDefinitions,
        IReadOnlyDictionary<int, TypeKey> testTypeLocals,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landings,
        long depthOffset,
        int pointerSize,
        string coreLib,
        ref ClassCheckFacts? facts,
        ref Dictionary<int, ImmutableDictionary<int, SemanticExpression>>? reachingConstants)
    {
        TypeKey? resolved = TryTypeKey(typeBasis, testDefinitions, testTypeLocals, out var typed)
            ? typed
            : FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                typeName.StartsWith("System.", StringComparison.Ordinal) ? coreLib : "",
                typeName);
        if (resolved is not { } type || IsPrimitive(type))
        {
            return null;
        }

        var asCandidates = new List<SemanticExpression>();
        foreach (var node in deepBlock.Statements.SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.Unary
                {
                    Operator: "as",
                    Operand: var operand,
                    Type: TypeConstraint.ManagedReference { Type: { } castType }
                }
                && TypeKey.SameDefinition(castType, type))
            {
                var peeled = PeelReferenceCasts(operand);
                if (peeled is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                    && !asCandidates.Any(existing => StructuralEquality.Equal(existing, peeled)))
                {
                    asCandidates.Add(peeled);
                }
            }
        }

        if (asCandidates.Count == 0)
        {
            return null;
        }

        facts ??= new ClassCheckFacts(blocks, predecessors, landings, method.EntryBlockId);
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var cand in asCandidates)
        {
            if (!facts.Same(testBlock.Id, testBlock.Statements.Length - 1, objectDepth, OffsetLoad(KlassOf(cand), depthOffset, pointerSize)))
            {
                continue;
            }

            reachingConstants ??= ComputeReachingPureConstants(method, blocks, predecessors, landings);
            var initialStore = reachingConstants.GetValueOrDefault(testBlock.Id)
                ?? ImmutableDictionary<int, SemanticExpression>.Empty;
            var provenNonNull = CollectProvenNonNullReceivers(method, testBlock);
            initialStore = SeedTestBlockFieldComputations(testBlock, initialStore, provenNonNull);
            var simulation = new ClassCheckCoSimulation(
                blocks,
                blocks,
                new HashSet<int> { testBlock.Id, deep },
                cand,
                testedType: type,
                definitions: definitions,
                provenNonNull: provenNonNull);
            if (!simulation.Equivalent(deep, shallow, initialStore))
            {
                continue;
            }

            return SemanticReachability.KeepReachable(method, new Dictionary<int, SemanticBlock>
            {
                [testBlock.Id] = testBlock with
                {
                    Statements = [.. testBlock.Statements[..^1], new SemanticStatement.Branch(deep, branch.Evidence)]
                }
            });
        }

        return null;
    }

    private static bool HasAnyHierarchySlotRead(SemanticBlock block, IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        var defs = definitions is null ? s_emptyDefinitions : BlockDefinitions(definitions, block);
        return block.Statements
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => IsHierarchySlotRead(node, defs));
    }

    /// <summary>
    /// 从 <paramref name="deepId"/> 出发收集其严格支配的单入口子区域（所有前驱都在该子区域内，且不越过
    /// <paramref name="testBlockId"/>、<paramref name="shallowId"/> 或异常落地点）。
    /// </summary>
    private static List<int> CollectDominatedDeepBlocks(
        int deepId,
        int testBlockId,
        int shallowId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landings)
    {
        var dominated = new HashSet<int> { deepId };
        var ordered = new List<int> { deepId };
        var changed = true;
        while (changed && dominated.Count < 32)
        {
            changed = false;
            foreach (var id in ordered.ToArray())
            {
                if (!blocks.TryGetValue(id, out var current))
                {
                    continue;
                }

                foreach (var succ in SemanticReachability.StatementSuccessors(current).Distinct())
                {
                    if (dominated.Contains(succ)
                        || succ == testBlockId
                        || succ == shallowId
                        || landings.Contains(succ)
                        || !blocks.ContainsKey(succ)
                        || !predecessors.TryGetValue(succ, out var preds)
                        || preds.Count == 0
                        || !preds.All(dominated.Contains))
                    {
                        continue;
                    }

                    dominated.Add(succ);
                    ordered.Add(succ);
                    changed = true;
                }
            }
        }

        return ordered;
    }

    private static bool TryVerifiedSlotsForObject(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> blockDefinitions,
        IReadOnlyDictionary<int, TypeKey> blockTypeLocals,
        SemanticExpression obj,
        string typeName,
        long hierarchyOffset,
        long depthOffset,
        int pointerSize,
        ClassCheckFacts facts,
        out ImmutableArray<ClassCheckSlot> slots)
    {
        slots = ImmutableArray<ClassCheckSlot>.Empty;
        var found = new List<(int Index, SemanticExpression.Binary Comparison, SemanticExpression Slot, SemanticExpression TypeSide, bool EqualIsTrue)>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            foreach (var node in SemanticExpressionWalk.Roots(block.Statements[index]).SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
                {
                    var leftSlot = IsHierarchySlotRead(comparison.Left, blockDefinitions);
                    var rightSlot = IsHierarchySlotRead(comparison.Right, blockDefinitions);
                    if (leftSlot ^ rightSlot)
                    {
                        found.Add((index, comparison, leftSlot ? comparison.Left : comparison.Right, leftSlot ? comparison.Right : comparison.Left, comparison.Operator == "=="));
                    }
                }
            }
        }

        var slotReads = block.Statements
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Count(node => IsHierarchySlotRead(node, s_emptyDefinitions));
        if (found.Count == 0 || slotReads != found.Count)
        {
            return false;
        }

        var klassOf = KlassOf(obj);
        var verified = found.All(item =>
            TryTypeName(PeelConversions(item.TypeSide), blockDefinitions, blockTypeLocals, out var compared)
            && string.Equals(compared, typeName, StringComparison.Ordinal)
            && Il2CppClassFacts.TryHierarchySlot(item.Slot, blockDefinitions, out var tableRead, out var depthRead)
            && facts.Same(block.Id, item.Index, tableRead, OffsetLoad(klassOf, hierarchyOffset, pointerSize))
            && TryOffsetLoad(PeelConversions(depthRead), depthOffset, blockDefinitions, out var depthBasis)
            && TryTypeName(depthBasis, blockDefinitions, blockTypeLocals, out var depthType)
            && string.Equals(depthType, typeName, StringComparison.Ordinal));
        if (!verified)
        {
            return false;
        }

        slots = [.. found.Select(item => new ClassCheckSlot(item.Index, item.Comparison, item.EqualIsTrue))];
        return true;
    }

    /// <summary>
    /// 收集在 <paramref name="testBlock"/> 中于终结分支之前已被安全解引用且未被改写的实例对象（以及实例方法的 <c>this</c>）：
    /// 这些接收者在深度检查点必然非空，后续对其字段的只读重算不会抛出 <c>NullReferenceException</c>。
    /// </summary>
    private static List<SemanticExpression> CollectProvenNonNullReceivers(SemanticMethod method, SemanticBlock testBlock)
    {
        var receivers = new List<SemanticExpression>();
        void Add(SemanticExpression expr)
        {
            var root = PeelReferenceCasts(expr);
            if (root is SemanticExpression.Local or SemanticExpression.Parameter
                && !receivers.Any(existing => StructuralEquality.Equal(existing, root)))
            {
                receivers.Add(root);
            }
        }

        if (!method.IsStatic && method.Parameters.Length > 0 && method.Parameters[0].Index == 0 && method.Parameters[0].Type is TypeConstraint.ManagedReference)
        {
            var evidence = testBlock.Statements.Length > 0 ? testBlock.Statements[0].Evidence : Khymics.Decompiler.Evidence.EvidenceSet.Empty;
            Add(new SemanticExpression.Parameter(0, method.Parameters[0].Name, method.Parameters[0].Type, evidence));
        }

        for (var i = 0; i < testBlock.Statements.Length - 1; i++)
        {
            var stmt = testBlock.Statements[i];
            foreach (var node in SemanticExpressionWalk.Roots(stmt).SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.Field { IsStatic: false, Receiver: { } recv })
                {
                    Add(recv);
                }
            }

            var writes = SemanticVariableWrites.Of(stmt);
            if (writes.Anything)
            {
                receivers.RemoveAll(r => r is not SemanticExpression.Parameter { Index: 0 });
            }
            else
            {
                receivers.RemoveAll(r =>
                    (r is SemanticExpression.Local l && writes.Locals.Contains(l.Id))
                    || (r is SemanticExpression.Parameter p && writes.Parameters.Contains(p.Index)));
            }
        }

        return receivers;
    }

    /// <summary>
    /// 将 <paramref name="testBlock"/> 尾部无副作用干扰区间的局部赋值（允许读取已证非空接收者的字段，如
    /// <c>num4 = other._isWounded ? (num + 2f) : num</c>）注入互模拟初始记账表，使浅臂重算相同字段表达式时可精确对齐。
    /// </summary>
    private static ImmutableDictionary<int, SemanticExpression> SeedTestBlockFieldComputations(
        SemanticBlock testBlock,
        ImmutableDictionary<int, SemanticExpression> initialStore,
        IReadOnlyList<SemanticExpression> provenNonNull)
    {
        if (provenNonNull.Count == 0 || testBlock.Statements.Length <= 1)
        {
            return initialStore;
        }

        static bool IsSafeFieldExpression(SemanticExpression expr, IReadOnlyList<SemanticExpression> nonNull) =>
            SemanticExpressionWalk.All(expr).All(node => node switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
                SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") } => true,
                SemanticExpression.Unary { Operator: "as" or "!" or "-" or "~" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "copy" or "cast" } => true,
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "Default" or "runtime.methodinfo" or "ptr.add" } => true,
                SemanticExpression.Field field => field.IsStatic
                    || (field.Receiver is { } recv && nonNull.Any(ok => StructuralEquality.Equal(ok, PeelReferenceCasts(recv)))),
                _ => false
            });

        var seeded = new Dictionary<int, SemanticExpression>();
        for (var i = 0; i < testBlock.Statements.Length - 1; i++)
        {
            var stmt = testBlock.Statements[i];
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                && IsSafeFieldExpression(rhs, provenNonNull))
            {
                // 任何后续改写已记录表达式读到的局部时，使相关条目失效。
                var targetId = target.Id;
                var stale = seeded.Where(kv =>
                    SemanticExpressionWalk.All(kv.Value).OfType<SemanticExpression.Local>().Any(l => l.Id == targetId)).Select(kv => kv.Key).ToArray();
                foreach (var k in stale)
                {
                    seeded.Remove(k);
                }

                // 若表达式确实包含字段读取或引用了已记账局部，记下来以支持浅臂字段重算对齐。
                var expanded = SemanticExpressionRewrite.Expression(rhs, node =>
                    node is SemanticExpression.Local l && seeded.TryGetValue(l.Id, out var prev) ? prev
                    : node is SemanticExpression.Local l2 && initialStore.TryGetValue(l2.Id, out var initVal) ? initVal
                    : node);
                if (SemanticExpressionWalk.All(expanded).Any(n => n is SemanticExpression.Field))
                {
                    seeded[targetId] = expanded;
                }
                else
                {
                    seeded.Remove(targetId);
                }
            }
            else if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetOther, Value: var otherRhs } && IsQuiet(otherRhs))
            {
                var targetId = targetOther.Id;
                seeded.Remove(targetId);
                var stale = seeded.Where(kv =>
                    SemanticExpressionWalk.All(kv.Value).OfType<SemanticExpression.Local>().Any(l => l.Id == targetId)).Select(kv => kv.Key).ToArray();
                foreach (var k in stale)
                {
                    seeded.Remove(k);
                }
            }
            else if (stmt is not SemanticStatement.Branch and not SemanticStatement.ConditionalBranch)
            {
                // 任意调用或内存写入之后，先前字段读取的快照不再保证成立。
                seeded.Clear();
            }
        }

        if (seeded.Count == 0)
        {
            return initialStore;
        }

        var builder = initialStore.ToBuilder();
        foreach (var (id, expr) in seeded)
        {
            builder[id] = expr;
        }

        return builder.ToImmutable();
    }

    private static bool TryPurePrefixSlotBlock(
        SemanticBlock deepBlock,
        int testBlockId,
        int shallowBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landings,
        IReadOnlyDictionary<int, SemanticExpression> testDefinitions,
        out SemanticBlock slotBlock,
        out int slotBlockId)
    {
        slotBlock = deepBlock;
        slotBlockId = deepBlock.Id;
        if (!deepBlock.Statements.All(statement => SemanticExpressionWalk.Roots(statement).All(IsQuiet) && statement is not SemanticStatement.StoreIntrinsic))
        {
            return false;
        }

        var prefixDefs = BlockDefinitions(testDefinitions, deepBlock);
        SemanticBlock? matched = null;
        foreach (var succ in SemanticReachability.StatementSuccessors(deepBlock).Distinct())
        {
            if (succ == testBlockId || succ == deepBlock.Id || !blocks.TryGetValue(succ, out var succBlock))
            {
                return false;
            }

            if (!HasAnyHierarchySlotRead(succBlock, prefixDefs))
            {
                continue;
            }

            if (matched is not null
                || succ == shallowBlockId
                || landings.Contains(succ)
                || predecessors.GetValueOrDefault(succ) is not [var only] || only != deepBlock.Id)
            {
                return false;
            }

            matched = succBlock;
        }

        if (matched is null)
        {
            return false;
        }

        slotBlock = matched;
        slotBlockId = matched.Id;
        return true;
    }

    /// <summary>
    /// LLVM 尾合并两处同类型 <c>as T</c> 检查时，各深度比较的深臂先做纯 φ 拷贝（<c>x22 = obj; goto B_slot</c>），
    /// 再汇合到同一个共享继承槽块 <c>B_slot</c>（含 <c>typeHierarchy[depth - 1] == T</c> 比较）。
    /// 当 <paramref name="deepBlock"/> 全为无副作用纯语句且无条件跳向一个小型、同异常落地点的共享继承槽块时，
    /// 将该共享槽块内联副本并入 <paramref name="deepBlock"/> 以便独立验证并收合为 <c>as T</c>。
    /// </summary>
    private static bool TryInlineSharedSlotBlock(
        SemanticBlock deepBlock,
        int testBlockId,
        int shallowBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> landings,
        IReadOnlyDictionary<int, SemanticExpression> testDefinitions,
        out SemanticBlock inlined)
    {
        inlined = deepBlock;
        if (deepBlock.Statements.IsDefaultOrEmpty
            || deepBlock.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var succ }
            || succ == testBlockId
            || succ == deepBlock.Id
            || succ == shallowBlockId
            || landings.Contains(succ)
            || !blocks.TryGetValue(succ, out var succBlock)
            || succBlock.Statements.IsDefaultOrEmpty
            || succBlock.Statements.Length > 8
            || !deepBlock.ExceptionSuccessors.SequenceEqual(succBlock.ExceptionSuccessors)
            || !deepBlock.Statements.All(statement => SemanticExpressionWalk.Roots(statement).All(IsQuiet) && statement is not SemanticStatement.StoreIntrinsic))
        {
            return false;
        }

        var prefixDefs = BlockDefinitions(testDefinitions, deepBlock);
        if (!HasAnyHierarchySlotRead(succBlock, prefixDefs))
        {
            return false;
        }

        var merged = ImmutableArray.CreateBuilder<SemanticStatement>(deepBlock.Statements.Length - 1 + succBlock.Statements.Length);
        for (var i = 0; i < deepBlock.Statements.Length - 1; i++)
        {
            merged.Add(deepBlock.Statements[i]);
        }

        merged.AddRange(succBlock.Statements);
        inlined = deepBlock with { Statements = merged.ToImmutable() };
        return true;
    }

    private static bool IsHierarchySlotRead(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        PeelConversions(expression) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
        && Il2CppClassFacts.TryHierarchySlot(expression, definitions, out _, out _);

    private static SemanticExpression KlassOf(SemanticExpression obj) =>
        new SemanticExpression.RuntimeIntrinsic("load.unknown", [obj], new TypeConstraint.Unknown(obj.Evidence), obj.Evidence);

    private static SemanticExpression OffsetLoad(SemanticExpression basis, long offset, int pointerSize) =>
        new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [basis, new SemanticExpression.Constant((ulong)offset, new TypeConstraint.Integer(pointerSize * 8, Signedness.Unknown, basis.Evidence), basis.Evidence)],
            new TypeConstraint.Unknown(basis.Evidence),
            basis.Evidence);

    /// <summary>
    /// 深臂里每处继承槽比较换成 <c>o is T</c>（<c>(o as T) != null</c>），再把以它为条件的 select 收成
    /// <c>o as T</c> / <c>(o as T) ?? b</c> / 布尔。只读继承槽的局部赋值（没人再读）一并去掉：它们在深度不够时会越界。
    /// 那样的局部还有人读就不收。
    /// </summary>
    private static SemanticBlock? RewriteDeepArm(
        SemanticMethod method,
        SemanticBlock deepBlock,
        ImmutableArray<ClassCheckSlot> slots,
        SemanticExpression obj,
        TypeConstraint.ManagedReference asType,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        SemanticBlock? prefixBlock = null)
    {
        var cast = new SemanticExpression.Unary("as", obj, asType, evidence);
        var isType = new SemanticExpression.Binary("!=", cast, new SemanticExpression.Constant(null, asType, evidence), new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);
        var notType = isType with { Operator = "==" };
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(deepBlock.Statements.Length);
        // 深臂里先算好的 o 里面的地址（`x = o + 24`，只赋值这一次）：select 的「是 T」那一臂经它读字段时要按 T 认；
        // 以及同块或单前驱纯前缀块里对 o 的纯局部拷贝（如 `B95: x22 = destination; goto B56`），使 select 识别出 `x22` 即为 `o`。
        var interior = new Dictionary<int, SemanticExpression>();
        var objAliases = new HashSet<int>();
        if (prefixBlock is not null)
        {
            var prefixAssignedOnce = prefixBlock.Statements
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local)
                .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
                .Where(group => group.Count() == 1)
                .Select(group => group.Key)
                .ToHashSet();
            foreach (var stmt in prefixBlock.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var prefixId }, Value: var prefixVal }
                    && prefixAssignedOnce.Contains(prefixId))
                {
                    if (IsInteriorAddress(prefixVal, obj))
                    {
                        interior[prefixId] = prefixVal;
                    }
                    else if (StructuralEquality.Equal(PeelReferenceCasts(prefixVal), PeelReferenceCasts(obj))
                        || (PeelReferenceCasts(prefixVal) is SemanticExpression.Local prevPrefixAlias && objAliases.Contains(prevPrefixAlias.Id)))
                    {
                        objAliases.Add(prefixId);
                    }
                }
            }
        }

        var assignedOnce = deepBlock.Statements
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() == 1)
            .Select(group => group.Key)
            .ToHashSet();
        for (var index = 0; index < deepBlock.Statements.Length; index++)
        {
            var here = slots.Where(slot => slot.Index == index).ToArray();
            var statement = here.Length == 0
                ? deepBlock.Statements[index]
                : SemanticExpressionRewrite.Statement(deepBlock.Statements[index], expression =>
                    here.FirstOrDefault(slot => ReferenceEquals(slot.Comparison, expression)) is { } slot
                        ? slot.EqualIsTrue ? isType : notType
                        : expression);
            statement = SemanticExpressionRewrite.Statement(statement, expression => SimplifyClassSelect(expression, obj, cast, isType, notType, interior, objAliases));
            statements.Add(statement);
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var address }, Value: var computed }
                && assignedOnce.Contains(address))
            {
                if (IsInteriorAddress(computed, obj))
                {
                    interior[address] = computed;
                }
                else if (StructuralEquality.Equal(PeelReferenceCasts(computed), PeelReferenceCasts(obj))
                    || (PeelReferenceCasts(computed) is SemanticExpression.Local prevAlias && objAliases.Contains(prevAlias.Id)))
                {
                    objAliases.Add(address);
                }
            }
        }

        // 只读继承槽、改写后没人读的局部赋值去掉；还有人读就不收。
        var kept = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Count);
        var defsForCheck = definitions ?? s_emptyDefinitions;
        foreach (var statement in statements)
        {
            if (SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(node => IsHierarchySlotRead(node, defsForCheck)))
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    || IsReadAnywhere(method, deepBlock.Id, statements, local.Id))
                {
                    return null;
                }

                continue;
            }

            kept.Add(statement);
        }

        return deepBlock with { Statements = kept.ToImmutable() };
    }

    /// <summary><c>o + 常量</c> / <c>ptr.add(常量, o)</c>：o 里面的一个地址。</summary>
    private static bool IsInteriorAddress(SemanticExpression value, SemanticExpression obj)
    {
        var (first, second) = PeelConversions(value) switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } => (left, right),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } => (left, right),
            _ => (null, null)
        };
        return first is not null
            && second is not null
            && (SemanticConstants.TryInt64(first, out _) && StructuralEquality.Equal(PeelConversions(second), obj)
                || SemanticConstants.TryInt64(second, out _) && StructuralEquality.Equal(PeelConversions(first), obj));
    }

    /// <summary>
    /// 只在 <c>o is T</c> 成立时才求值的那一臂里，o 就是一个 T：出现的 o（连同先算好的 <c>o + k</c>）写成 <c>o as T</c>，
    /// 经它的字段读才按 T 的布局认（o 的静态类型常只是 object / 基类，位移 k 上的字段只有 T 才有）。
    /// </summary>
    private static SemanticExpression AsCheckedType(
        SemanticExpression arm,
        SemanticExpression obj,
        SemanticExpression cast,
        IReadOnlyDictionary<int, SemanticExpression> interior) =>
        SemanticExpressionRewrite.Expression(arm, node =>
            node is SemanticExpression.Local { Id: var id } && interior.TryGetValue(id, out var address)
                ? SemanticExpressionRewrite.Expression(address, inner => StructuralEquality.Equal(inner, obj) ? cast : inner)
                : StructuralEquality.Equal(node, obj) ? cast : node);

    private static SemanticExpression SimplifyClassSelect(
        SemanticExpression expression,
        SemanticExpression obj,
        SemanticExpression cast,
        SemanticExpression isType,
        SemanticExpression notType,
        IReadOnlyDictionary<int, SemanticExpression> interior,
        IReadOnlySet<int> objAliases)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select)
        {
            return expression;
        }

        bool positive;
        if (StructuralEquality.Equal(condition, isType))
        {
            positive = true;
        }
        else if (StructuralEquality.Equal(condition, notType))
        {
            positive = false;
        }
        else
        {
            return expression;
        }

        var (success, failure) = positive ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        var peeledSuccess = PeelConversions(success);
        if (StructuralEquality.Equal(peeledSuccess, obj)
            || (peeledSuccess is SemanticExpression.Local aliasLocal && objAliases.Contains(aliasLocal.Id)))
        {
            return IsZeroConstant(failure)
                ? cast
                : new SemanticExpression.Binary("??", cast, failure, cast.Type, select.Evidence);
        }

        if (select.Type is TypeConstraint.Integer { Width: 1 }
            && SemanticConstants.TryInt64(success, out var yes) && SemanticConstants.TryInt64(failure, out var no))
        {
            if (yes == 1 && no == 0)
            {
                return isType;
            }

            if (yes == 0 && no == 1)
            {
                return notType;
            }
        }

        // 「是 T」那一臂经 o 读内存（`o is T ? o->f : d`）：那一臂里的 o 按 T 写。只是把 o 当值用的臂不动（上面已收成 as / ??）。
        var typed = SemanticExpressionWalk.All(success).Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("load.", StringComparison.Ordinal))
            ? AsCheckedType(success, obj, cast, interior)
            : success;
        return select with { Arguments = [isType, typed, failure] };
    }

    /// <summary>局部 <paramref name="local"/> 在方法里（深臂用改写后的语句）还有没有读。</summary>
    private static bool IsReadAnywhere(SemanticMethod method, int deepBlock, IEnumerable<SemanticStatement> deepStatements, int local)
    {
        foreach (var statement in method.Blocks.Where(block => block.Id != deepBlock).SelectMany(block => block.Statements).Concat(deepStatements))
        {
            var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All);
            if (reads.Any(node => node is SemanticExpression.Local { Id: var id } && id == local))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>深臂里 <c>r = o as T</c> 的 r 改成按 T 定型，方法里其余给 r 赋的 0 也改成 <c>null</c>（否则按类型拆成两个局部）。</summary>
    private static SemanticMethod RetypeAsTargets(SemanticMethod method, SemanticBlock deepBlock, TypeConstraint.ManagedReference asType)
    {
        var current = method;
        foreach (var statement in deepBlock.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Unary { Operator: "as" } })
            {
                var rewritten = new Dictionary<int, SemanticBlock>();
                RetypeZeroAssignments(current, target, asType, rewritten);
                if (current.Blocks.FirstOrDefault(block => block.Id == deepBlock.Id) is { } deep)
                {
                    var block = rewritten.GetValueOrDefault(deep.Id) ?? deep;
                    rewritten[deep.Id] = block with
                    {
                        Statements = [.. block.Statements.Select(item => item is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } local, Value: SemanticExpression.Unary { Operator: "as" } } assign && id == target.Id
                            ? assign with { Target = local with { Type = asType } }
                            : item)]
                    };
                }

                current = SemanticReachability.KeepReachable(current, rewritten);
            }
        }

        return current;
    }

    /// <summary>
    /// 「在某一点上，表达式 a 与 b 的值相同」，沿每条到达这一点的路倒着证。只用于 klass / 类元数据（对象头的 klass 不变，
    /// 类的深度、继承表也不变），所以路上的内存写不影响；局部的改写要么正好是那个定义，要么是可以代进去的拷贝。
    /// </summary>
    private sealed class ClassCheckFacts(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landings,
        int entry)
    {
        private int _budget = 4000;

        public bool Same(int block, int index, SemanticExpression left, SemanticExpression right, int depth = 0)
        {
            left = PeelConversions(left);
            right = PeelConversions(right);
            if (depth > 12 || --_budget < 0)
            {
                return false;
            }

            if (StructuralEquality.Equal(left, right))
            {
                return true;
            }

            switch (left, right)
            {
                case (SemanticExpression.Local local, _) when right is not SemanticExpression.Local:
                    return Holds(block, index, local.Id, right, depth + 1);
                case (_, SemanticExpression.Local local) when left is not SemanticExpression.Local:
                    return Holds(block, index, local.Id, left, depth + 1);
                case (SemanticExpression.Local a, SemanticExpression.Local b):
                    return Holds(block, index, a.Id, b, depth + 1);
                case (SemanticExpression.Constant, SemanticExpression.Constant):
                    return SemanticConstants.TryInt64(left, out var a64) && SemanticConstants.TryInt64(right, out var b64) && a64 == b64;
                case (SemanticExpression.Binary a, SemanticExpression.Binary b) when a.Operator == b.Operator:
                    return Same(block, index, a.Left, b.Left, depth + 1) && Same(block, index, a.Right, b.Right, depth + 1);
                case (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) when a.Name == b.Name:
                    var leftArguments = LoadArguments(a);
                    var rightArguments = LoadArguments(b);
                    return leftArguments.Length == rightArguments.Length
                        && leftArguments.Zip(rightArguments).All(pair => Same(block, index, pair.First, pair.Second, depth + 1));
                default:
                    return false;
            }
        }

        /// <summary>
        /// <c>load.unknown(x)</c> 与 <c>load.unknown(x, 0)</c> 是同一次对象头 klass 读；
        /// 引用类型转换（<c>(T)obj</c> / <c>obj as T</c>）不改变对象的运行时 <c>Il2CppClass*</c>，因此对 0 偏移 klass 读剥离引用强转。
        /// </summary>
        private static ImmutableArray<SemanticExpression> LoadArguments(SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            if (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal))
            {
                if (intrinsic.Arguments is [var singleBasis])
                {
                    return [PeelReferenceCasts(singleBasis)];
                }

                if (intrinsic.Arguments is [var basis, var offset]
                    && SemanticConstants.TryInt64(offset, out var value) && value == 0)
                {
                    return [PeelReferenceCasts(basis)];
                }
            }

            return intrinsic.Arguments;
        }

        /// <summary>到 (<paramref name="block"/>, <paramref name="index"/>) 之前的每条路上，局部 <paramref name="local"/> 的值都等于 <paramref name="expected"/>。</summary>
        private bool Holds(int block, int index, int local, SemanticExpression expected, int depth)
        {
            var pending = new Stack<(int Block, int Index, SemanticExpression Expected)>();
            var seen = new HashSet<(int, string)>();
            pending.Push((block, index, expected));
            while (pending.TryPop(out var item))
            {
                if (--_budget < 0)
                {
                    return false;
                }

                var (at, before, value) = item;
                if (!blocks.TryGetValue(at, out var current))
                {
                    return false;
                }

                // 绕回来时状态一样：这条环路上没有别的定义，不影响结论。
                if (before == current.Statements.Length && !seen.Add((at, SemanticDump.Expression(value))))
                {
                    continue;
                }

                var resolved = false;
                for (var position = before - 1; position >= 0 && !resolved; position--)
                {
                    var statement = current.Statements[position];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign && target.Id == local)
                    {
                        if (!Same(at, position, assign.Value, value, depth + 1))
                        {
                            return false;
                        }

                        resolved = true;
                        continue;
                    }

                    if (!Untouched(statement, local, ref value))
                    {
                        return false;
                    }
                }

                if (resolved)
                {
                    continue;
                }

                if (at == entry || landings.Contains(at) || !predecessors.TryGetValue(at, out var froms) || froms.Count == 0)
                {
                    return false;
                }

                foreach (var from in froms)
                {
                    if (blocks.TryGetValue(from, out var previous))
                    {
                        pending.Push((from, previous.Statements.Length, value));
                    }
                }
            }

            return true;
        }

        /// <summary>
        /// 倒着越过一句：它不改 <paramref name="local"/>；改了 <paramref name="expected"/> 读的局部时，是局部 / 形参 / 常量的拷贝就代进去，
        /// 否则说不清。读内存的运行时原语（load.* / metadata.* / select）不改它的实参。
        /// </summary>
        private static bool Untouched(SemanticStatement statement, int local, ref SemanticExpression expected)
        {
            var reads = SemanticExpressionWalk.All(expected).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!IsQuiet(value))
                {
                    var writes = SemanticVariableWrites.Of(statement);
                    if (writes.Anything || writes.Locals.Contains(local) || writes.Locals.Overlaps(reads.Where(id => id != target.Id)))
                    {
                        return false;
                    }
                }

                if (reads.Contains(target.Id))
                {
                    if (PeelConversions(value) is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
                    {
                        return false;
                    }

                    var replacement = PeelConversions(value);
                    expected = SemanticExpressionRewrite.Expression(expected, node =>
                        node is SemanticExpression.Local { Id: var id } && id == target.Id ? replacement : node);
                }

                return true;
            }

            if (IsQuietStatement(statement))
            {
                return true;
            }

            var others = SemanticVariableWrites.Of(statement);
            return !others.Anything && !others.Locals.Contains(local) && !others.Locals.Overlaps(reads);
        }

        private static bool IsQuietStatement(SemanticStatement statement) =>
            SemanticExpressionWalk.Roots(statement).All(IsQuiet) && statement is not SemanticStatement.StoreIntrinsic;
    }

    /// <summary>不改任何局部的表达式：没有调用、构造、await、闭包，运行时原语只有读内存 / 元数据 / select 这类。</summary>
    private static bool IsQuiet(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Lambda or SemanticExpression.Await or SemanticExpression.Unknown => false,
            SemanticExpression.RuntimeIntrinsic intrinsic => IsQuietIntrinsic(intrinsic.Name),
            _ => true
        });

    /// <summary>
    /// 高度为 2 的前向必达纯常量传播（⊥ &lt; Constant / 未修改 Parameter &lt; ⊤），给出每个块终结语句之前必成立的局部值。
    /// 用于在 <see cref="ClassCheckCoSimulation"/> 中初始化双臂记账，使深度检查之前已写入默认值（如 <c>num = 0.6f</c>）
    /// 且浅臂未重写该局部的情形在汇合点能与深臂写入的相同常量对齐。
    /// </summary>
    private static Dictionary<int, ImmutableDictionary<int, SemanticExpression>> ComputeReachingPureConstants(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landings)
    {
        var pinned = SemanticDefinitions.ByRefArguments(method);
        pinned.UnionWith(SemanticDefinitions.PartiallyWritten(method));
        var assignedParams = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter p })
            {
                assignedParams.Add(p.Index);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local l })
                {
                    pinned.Add(l.Id);
                }
                else if (expr is SemanticExpression.Lambda lambda)
                {
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        pinned.Add(captured.Id);
                    }
                }
            }
        }

        // null 值代表 ⊤（非常量 / 多值冲突）；键不存在代表 ⊥（尚未赋值）。
        var entryState = new Dictionary<int, Dictionary<int, SemanticExpression?>>(method.Blocks.Count);
        var exitState = new Dictionary<int, Dictionary<int, SemanticExpression?>>(method.Blocks.Count);
        var beforeTerm = new Dictionary<int, ImmutableDictionary<int, SemanticExpression>>(method.Blocks.Count);
        var work = new Queue<int>();
        var queued = new HashSet<int>();
        work.Enqueue(method.EntryBlockId);
        queued.Add(method.EntryBlockId);
        var limit = Math.Max(64, method.Blocks.Count * 16);
        var visits = 0;

        static bool SameConstant(SemanticExpression? a, SemanticExpression? b)
        {
            if (a is null || b is null)
            {
                return a is null && b is null;
            }

            return (a, b) switch
            {
                (SemanticExpression.Constant ca, SemanticExpression.Constant cb) =>
                    (SemanticConstants.TryInt64(ca, out var ia) && SemanticConstants.TryInt64(cb, out var ib) && ia == ib)
                    || Equals(ca.Value, cb.Value),
                (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
                _ => false
            };
        }

        static bool StateEquals(Dictionary<int, SemanticExpression?> a, Dictionary<int, SemanticExpression?> b) =>
            a.Count == b.Count && a.All(kv => b.TryGetValue(kv.Key, out var other) && SameConstant(kv.Value, other));

        while (work.Count > 0 && ++visits <= limit)
        {
            var id = work.Dequeue();
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var incoming = new Dictionary<int, SemanticExpression?>();
            if (id != method.EntryBlockId && !landings.Contains(id) && predecessors.TryGetValue(id, out var preds) && preds.Count > 0)
            {
                var first = true;
                foreach (var pred in preds)
                {
                    if (!exitState.TryGetValue(pred, out var predOut))
                    {
                        continue;
                    }

                    if (first)
                    {
                        foreach (var (k, v) in predOut)
                        {
                            incoming[k] = v;
                        }

                        first = false;
                        continue;
                    }

                    foreach (var k in incoming.Keys.Union(predOut.Keys).ToArray())
                    {
                        var hasIn = incoming.TryGetValue(k, out var curVal);
                        var hasPred = predOut.TryGetValue(k, out var predVal);
                        if (!hasIn || !hasPred || curVal is null || predVal is null || !SameConstant(curVal, predVal))
                        {
                            incoming[k] = null;
                        }
                    }
                }
            }

            if (entryState.TryGetValue(id, out var prevIn) && StateEquals(prevIn, incoming) && exitState.ContainsKey(id))
            {
                continue;
            }

            entryState[id] = new Dictionary<int, SemanticExpression?>(incoming);
            var current = new Dictionary<int, SemanticExpression?>(incoming);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (i == block.Statements.Length - 1)
                {
                    var builder = ImmutableDictionary.CreateBuilder<int, SemanticExpression>();
                    foreach (var (k, v) in current)
                    {
                        if (v is not null)
                        {
                            builder[k] = v;
                        }
                    }

                    beforeTerm[id] = builder.ToImmutable();
                }

                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var raw })
                {
                    if (pinned.Contains(target.Id))
                    {
                        current[target.Id] = null;
                    }
                    else
                    {
                        var val = PeelValueConversions(raw);
                        if (val is SemanticExpression.Constant)
                        {
                            current[target.Id] = val;
                        }
                        else if (val is SemanticExpression.Parameter param && !assignedParams.Contains(param.Index))
                        {
                            current[target.Id] = val;
                        }
                        else if (val is SemanticExpression.Local src && current.TryGetValue(src.Id, out var srcVal) && srcVal is not null)
                        {
                            current[target.Id] = srcVal;
                        }
                        else
                        {
                            current[target.Id] = null;
                        }
                    }
                }
                else
                {
                    var writes = SemanticVariableWrites.Of(stmt);
                    foreach (var written in writes.Locals)
                    {
                        current[written] = null;
                    }
                }
            }

            if (!exitState.TryGetValue(id, out var prevOut) || !StateEquals(prevOut, current))
            {
                exitState[id] = current;
                foreach (var succ in SemanticReachability.StatementSuccessors(block))
                {
                    if (blocks.ContainsKey(succ) && queued.Add(succ))
                    {
                        work.Enqueue(succ);
                    }
                }
            }
        }

        return beforeTerm;
    }

    private static SemanticExpression PeelValueConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.Unary
                {
                    Operator: "cast" or "copy" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "truncate" or "float_convert"
                } unary)
            {
                expression = unary.Operand;
                continue;
            }

            return expression;
        }

        return expression;
    }

    private static bool IsQuietIntrinsic(string name) =>
        name.StartsWith("load.", StringComparison.Ordinal)
        || name.StartsWith("metadata.", StringComparison.Ordinal)
        // ptr.add 只是算地址（对象 + 位移），不写它的操作数。
        || name is "ssa.select" or "cselect" or "Default" or "runtime.methodinfo" or "ptr.add";

    /// <summary>
    /// 两段控制流同步执行，问它们做的是不是同一件事：左边是改写后的程序（深臂换成了 <c>o is T</c> 的写法，执行时 <c>o as T</c> 取 null），
    /// 右边是原程序的浅臂。纯赋值（没有副作用、不会抛）只记账不比；副作用（调用、写内存、读字段）、返回、抛出逐句比，
    /// 比之前把记账的值代进去；条件按极性配对后两臂分头走；两边走到同一处时，记账里值不同的局部必须是死的。
    /// 碰到深度比较块或深臂本身就放弃（那里两个程序不一样）。
    /// </summary>
    private sealed class ClassCheckCoSimulation(
        IReadOnlyDictionary<int, SemanticBlock> left,
        IReadOnlyDictionary<int, SemanticBlock> right,
        IReadOnlySet<int> forbidden,
        SemanticExpression obj,
        bool objectIsNull = false,
        TypeKey? testedType = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        IReadOnlyList<SemanticExpression>? provenNonNull = null)
    {
        private int _budget = 3000;
        private readonly HashSet<string> _visited = [];
        private int _opaque;

        public string Failure { get; private set; } = "";

        public bool Equivalent(int leftStart, int rightStart, ImmutableDictionary<int, SemanticExpression>? initialStore = null)
        {
            var seed = initialStore ?? ImmutableDictionary<int, SemanticExpression>.Empty;
            return Walk(leftStart, 0, seed, true, rightStart, 0, seed, true, 0);
        }

        private bool Fail(string reason)
        {
            Failure = reason;
            return false;
        }

        private bool Walk(
            int leftBlock, int leftIndex, ImmutableDictionary<int, SemanticExpression> leftStore, bool sigma,
            int rightBlock, int rightIndex, ImmutableDictionary<int, SemanticExpression> rightStore, bool start, int splitDepth)
        {
            while (true)
            {
                if (--_budget < 0)
                {
                    return Fail("超出预算");
                }

                var noSigma = false;
                if (!Settle(left, ref leftBlock, ref leftIndex, ref leftStore, ref sigma, out var leftStatement, start)
                    || !Settle(right, ref rightBlock, ref rightIndex, ref rightStore, ref noSigma, out var rightStatement, start))
                {
                    return false;
                }

                start = false;
                if (leftBlock == rightBlock && leftIndex == rightIndex)
                {
                    return Agree(leftBlock, leftIndex, leftStore, rightStore);
                }

                // 代入记账之后条件已定的一边直接走定下的那臂，不管另一边此刻停在什么语句上。
                if (leftStatement is SemanticStatement.ConditionalBranch { } leftDecided
                    && Truth(Substitute(leftDecided.Condition, leftStore, sigma)) is { } leftValue)
                {
                    (leftBlock, leftIndex) = (leftValue ? leftDecided.TrueBlock : leftDecided.FalseBlock, 0);
                    continue;
                }

                if (rightStatement is SemanticStatement.ConditionalBranch { } rightDecided
                    && Truth(Substitute(rightDecided.Condition, rightStore, false)) is { } rightValue)
                {
                    (rightBlock, rightIndex) = (rightValue ? rightDecided.TrueBlock : rightDecided.FalseBlock, 0);
                    continue;
                }

                var key = $"{leftBlock}:{leftIndex}|{rightBlock}:{rightIndex}|{sigma}|{Key(leftStore)}|{Key(rightStore)}";
                if (!_visited.Add(key))
                {
                    return true;
                }

                switch (leftStatement, rightStatement)
                {
                    case (SemanticStatement.ConditionalBranch leftBranch, SemanticStatement.ConditionalBranch rightBranch):
                    {
                        var leftCondition = Substitute(leftBranch.Condition, leftStore, sigma);
                        var rightCondition = Substitute(rightBranch.Condition, rightStore, false);
                        if (!SameHandlers(leftBlock, rightBlock, leftStore, rightStore))
                        {
                            return false;
                        }

                        bool positive;
                        if (Loose(leftCondition, rightCondition))
                        {
                            positive = true;
                        }
                        else if (Loose(leftCondition, StructuredStatementFactory.Negate(rightCondition))
                            || Loose(StructuredStatementFactory.Negate(leftCondition), rightCondition))
                        {
                            positive = false;
                        }
                        else if (splitDepth < 3 && IsBookkeeping(leftCondition))
                        {
                            // LLVM 把无副作用的纯前置守卫（如 `mouth != Teeth`）提到深度检查与继承槽读之间：
                            // 只要该纯条件的两臂在 `o is T` 为假时都与浅臂等价，则整体等价。
                            return Walk(leftBranch.TrueBlock, 0, leftStore, sigma, rightBlock, rightIndex, rightStore, false, splitDepth + 1)
                                && Walk(leftBranch.FalseBlock, 0, leftStore, sigma, rightBlock, rightIndex, rightStore, false, splitDepth + 1);
                        }
                        else
                        {
                            return Fail($"条件对不上：{SemanticDump.Expression(leftCondition)} / {SemanticDump.Expression(rightCondition)}");
                        }

                        var (rightTrue, rightFalse) = positive
                            ? (rightBranch.TrueBlock, rightBranch.FalseBlock)
                            : (rightBranch.FalseBlock, rightBranch.TrueBlock);
                        return Walk(leftBranch.TrueBlock, 0, leftStore, sigma, rightTrue, 0, rightStore, false, splitDepth)
                            && Walk(leftBranch.FalseBlock, 0, leftStore, sigma, rightFalse, 0, rightStore, false, splitDepth);
                    }

                    case (SemanticStatement.Return leftReturn, SemanticStatement.Return rightReturn):
                        return leftReturn.Value is null && rightReturn.Value is null
                            || leftReturn.Value is { } leftValue2 && rightReturn.Value is { } rightValue2
                                && Loose(Substitute(leftValue2, leftStore, sigma), Substitute(rightValue2, rightStore, false))
                            || Fail("返回值不同");
                    case (SemanticStatement.Throw leftThrow, SemanticStatement.Throw rightThrow):
                        return SameHandlers(leftBlock, rightBlock, leftStore, rightStore)
                            && (Loose(Substitute(leftThrow.Value, leftStore, sigma), Substitute(rightThrow.Value, rightStore, false)) || Fail("抛出的值不同"));
                    case (SemanticStatement.Assign or SemanticStatement.Expression or SemanticStatement.StoreIntrinsic, SemanticStatement.Assign or SemanticStatement.Expression or SemanticStatement.StoreIntrinsic):
                    {
                        var leftEffect = SubstituteStatement(leftStatement, leftStore, sigma);
                        var rightEffect = SubstituteStatement(rightStatement, rightStore, false);
                        if (!SameStatement(leftEffect, rightEffect))
                        {
                            return Fail($"副作用不同：{SemanticDump.Statement(leftEffect)} / {SemanticDump.Statement(rightEffect)}");
                        }

                        if (!SameHandlers(leftBlock, rightBlock, leftStore, rightStore))
                        {
                            return false;
                        }

                        var writes = SemanticVariableWrites.Of(leftEffect);
                        if (writes.Anything)
                        {
                            return Fail("副作用写到说不清的地方");
                        }

                        (leftStore, rightStore) = AfterEffect(leftEffect, writes, leftStore, rightStore);
                        if (sigma && WritesObject(writes))
                        {
                            sigma = false;
                        }

                        leftIndex++;
                        rightIndex++;
                        continue;
                    }

                    default:
                        if (splitDepth < 3
                            && leftStatement is SemanticStatement.ConditionalBranch pureLeftBranch
                            && IsBookkeeping(Substitute(pureLeftBranch.Condition, leftStore, sigma)))
                        {
                            // 深臂里提前了无副作用的纯条件分支（如 `if (mouth != Teeth) return 1f;`），而浅臂直接跳到公共返回/续流：
                            // 只要纯分支的两条出边各自与浅臂等价，则原分支在 `o is T` 为假时与浅臂观测等价。
                            return Walk(pureLeftBranch.TrueBlock, 0, leftStore, sigma, rightBlock, rightIndex, rightStore, false, splitDepth + 1)
                                && Walk(pureLeftBranch.FalseBlock, 0, leftStore, sigma, rightBlock, rightIndex, rightStore, false, splitDepth + 1);
                        }

                        return Fail($"语句种类不同：{Short(leftStatement)} / {Short(rightStatement)}");

                        static string Short(SemanticStatement? statement) =>
                            statement is null ? "-" : SemanticDump.Statement(statement) is { Length: > 140 } text ? text[..140] : SemanticDump.Statement(statement);
                }
            }
        }

        /// <summary>
        /// 往前走到下一句要比的语句：跳转直接跟过去，纯赋值记进账里（左边按 σ 把 <c>o as T</c> 当 null）。
        /// 记账的值里不许有会抛、会改东西的部分；字段 / 数组读算副作用。
        /// </summary>
        private bool Settle(
            IReadOnlyDictionary<int, SemanticBlock> program,
            ref int block,
            ref int index,
            ref ImmutableDictionary<int, SemanticExpression> store,
            ref bool sigma,
            out SemanticStatement? statement,
            bool start)
        {
            statement = null;
            for (var steps = 0; steps < 256; steps++)
            {
                if (!start && index == 0 && forbidden.Contains(block))
                {
                    return Fail($"回到了 B{block}");
                }

                start = false;
                if (!program.TryGetValue(block, out var current) || index >= current.Statements.Length)
                {
                    return Fail($"B{block} 没有终结语句");
                }

                var next = current.Statements[index];
                switch (next)
                {
                    case SemanticStatement.Branch jump:
                        (block, index) = (jump.TargetBlock, 0);
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    {
                        var substituted = Substitute(value, store, sigma);
                        if (!IsBookkeeping(substituted))
                        {
                            statement = next;
                            return true;
                        }

                        store = store.SetItem(target.Id, substituted);
                        // 对象本身被改写之后，后面的 `o as T` 说的是新值，不再按「检查失败」代 null。
                        if (sigma && PeelConversions(obj) is SemanticExpression.Local { Id: var objectId } && objectId == target.Id)
                        {
                            sigma = false;
                        }

                        index++;
                        continue;
                    }
                    default:
                        statement = next;
                        return true;
                }
            }

            return Fail("跳转链太长");
        }

        /// <summary>
        /// 能只记账不比的值：不抛、不改东西、不读可变内存（读 klass / 类元数据、局部算术、select、as 都行）。
        /// 地址算术（<c>ptr.add</c>：对象 + 位移，还没读）和加法一样只是算一个数——新版 clang 把 <c>o is T t ? t.f : d</c> 编成
        /// 「先算出 <c>&amp;o-&gt;f</c>、再按继承槽比较选地址」，深臂里就多这一句。
        /// </summary>
        private bool IsBookkeeping(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).All(node => node switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
                SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") } => true,
                SemanticExpression.Unary { Operator: "as" or "!" or "-" or "~" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "copy" } => true,
                SemanticExpression.Field field => !objectIsNull
                    && (field.IsStatic
                        || (provenNonNull is { Count: > 0 }
                            && field.Receiver is { } recv
                            && provenNonNull.Any(ok => StructuralEquality.Equal(ok, PeelReferenceCasts(recv))))),
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "Default" or "runtime.methodinfo" or "ptr.add" } => true,
                SemanticExpression.RuntimeIntrinsic { Name: var name } => name.StartsWith("metadata.", StringComparison.Ordinal)
                    || (!objectIsNull && IsImmutableMetadataOrKlassLoad(node as SemanticExpression.RuntimeIntrinsic, obj, definitions)),
                _ => false
            });

        private static bool IsImmutableMetadataOrKlassLoad(
            SemanticExpression.RuntimeIntrinsic? load,
            SemanticExpression testedObj,
            IReadOnlyDictionary<int, SemanticExpression>? definitions)
        {
            if (load is null || !load.Name.StartsWith("load.", StringComparison.Ordinal) || load.Arguments.IsDefaultOrEmpty)
            {
                return false;
            }

            // klass(obj): load.unknown(obj) or load.unknown(obj, 0)
            var basis = PeelConversions(load.Arguments[0]);
            if (definitions is not null && basis is SemanticExpression.Local)
            {
                basis = PeelConversions(SemanticDefinitions.Deref(basis, definitions));
            }

            if (load.Arguments.Length == 1
                || (load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var zero) && zero == 0))
            {
                if (StructuralEquality.Equal(basis, PeelConversions(testedObj)))
                {
                    return true;
                }
            }

            // klass->typeHierarchy / typeHierarchyDepth / metadata table offset load
            return basis is SemanticExpression.RuntimeIntrinsic { Name: var innerName }
                && (innerName.StartsWith("metadata.", StringComparison.Ordinal)
                    || innerName == "runtime.methodinfo"
                    || (innerName.StartsWith("load.", StringComparison.Ordinal)
                        && StructuralEquality.Equal(
                            PeelConversions(basis is SemanticExpression.RuntimeIntrinsic r && r.Arguments.Length > 0
                                ? (definitions is not null ? SemanticDefinitions.Deref(r.Arguments[0], definitions) : r.Arguments[0])
                                : basis),
                            PeelConversions(testedObj))));
        }

        /// <summary>
        /// 两边做完同一次副作用之后的记账。赋值目标两边相等（同一句、同样的实参）：从账上去掉，当作同一个未知值。
        /// 可能被写的局部（按引用交出、交给运行时原语）：两边账上本来一样就一起去掉；不一样就各换一个谁也对不上的占位——
        /// 否则一个旧值会被当成两边都有，后面的条件按它定下一臂，另一臂就没比。账上读内存的值可能被这次副作用改了，同样处理。
        /// </summary>
        private (ImmutableDictionary<int, SemanticExpression> Left, ImmutableDictionary<int, SemanticExpression> Right) AfterEffect(
            SemanticStatement effect,
            SemanticVariableWrites writes,
            ImmutableDictionary<int, SemanticExpression> leftStore,
            ImmutableDictionary<int, SemanticExpression> rightStore)
        {
            var definite = effect is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target.Id : (int?)null;
            var touched = writes.Locals
                .Concat(leftStore.Where(pair => ReadsMemory(pair.Value)).Select(pair => pair.Key))
                .Concat(rightStore.Where(pair => ReadsMemory(pair.Value)).Select(pair => pair.Key))
                .Distinct()
                .ToArray();
            foreach (var id in touched)
            {
                var agree = id == definite
                    || (leftStore.TryGetValue(id, out var a)
                        ? rightStore.TryGetValue(id, out var b) && Loose(a, b) && a is not SemanticExpression.Unknown
                        : !rightStore.ContainsKey(id));
                if (agree)
                {
                    leftStore = leftStore.Remove(id);
                    rightStore = rightStore.Remove(id);
                }
                else
                {
                    leftStore = leftStore.SetItem(id, Opaque());
                    rightStore = rightStore.SetItem(id, Opaque());
                }
            }

            return (leftStore, rightStore);
        }

        private static bool ReadsMemory(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).Any(node =>
                node is SemanticExpression.Field
                || (node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("load.", StringComparison.Ordinal)));

        private SemanticExpression Opaque() =>
            new SemanticExpression.Unknown($"opaque#{++_opaque}", null, new TypeConstraint.Unknown(obj.Evidence), obj.Evidence);

        private bool WritesObject(SemanticVariableWrites writes) =>
            PeelConversions(obj) switch
            {
                SemanticExpression.Local local => writes.Locals.Contains(local.Id),
                SemanticExpression.Parameter parameter => writes.Parameters.Contains(parameter.Index),
                _ => true
            };

        private SemanticExpression Substitute(SemanticExpression expression, ImmutableDictionary<int, SemanticExpression> store, bool sigma) =>
            Fold(SemanticExpressionRewrite.Expression(expression, node =>
                node switch
                {
                    SemanticExpression.Local { Id: var id } when store.TryGetValue(id, out var known) => known,
                    SemanticExpression.Local or SemanticExpression.Parameter when sigma && objectIsNull && StructuralEquality.Equal(node, PeelConversions(obj)) =>
                        new SemanticExpression.Constant(null, node.Type, node.Evidence),
                    SemanticExpression.Unary { Operator: "as", Operand: var operand } cast
                        when sigma
                            && !objectIsNull
                            && testedType is { } expected
                            && cast.Type is TypeConstraint.ManagedReference { Type: { } castType }
                            && SameType(castType, expected)
                            && StructuralEquality.Equal(PeelConversions(operand), PeelConversions(obj)) =>
                        new SemanticExpression.Constant(null, cast.Type, cast.Evidence),
                    _ => node
                }));

        private static bool SameType(TypeKey left, TypeKey right)
        {
            if (!TypeKey.SameDefinition(left, right))
            {
                return false;
            }

            var leftArgs = left.GenericArguments.IsDefault ? ImmutableArray<TypeKey>.Empty : left.GenericArguments;
            var rightArgs = right.GenericArguments.IsDefault ? ImmutableArray<TypeKey>.Empty : right.GenericArguments;
            return leftArgs.Length == rightArgs.Length
                && leftArgs.Zip(rightArgs).All(pair => SameType(pair.First, pair.Second));
        }

        private SemanticStatement SubstituteStatement(SemanticStatement statement, ImmutableDictionary<int, SemanticExpression> store, bool sigma) =>
            statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local } assign => assign with { Value = Substitute(assign.Value, store, sigma) },
                SemanticStatement.Assign assign => assign with { Target = Substitute(assign.Target, store, sigma), Value = Substitute(assign.Value, store, sigma) },
                _ => SemanticExpressionRewrite.Statement(statement, node => Substitute(node, store, sigma))
            };

        /// <summary>常量折叠：<c>null != null</c>、<c>!true</c>、常量条件的 select、<c>null ?? b</c>。</summary>
        private static SemanticExpression Fold(SemanticExpression expression) =>
            SemanticExpressionRewrite.Expression(expression, FoldNode);

        private static SemanticExpression FoldNode(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when SemanticConstants.TryInt64(Zeroed(compare.Left), out var a) && SemanticConstants.TryInt64(Zeroed(compare.Right), out var b):
                    return BoolConstant((a == b) == (compare.Operator == "=="), compare);
                case SemanticExpression.Unary { Operator: "!" } negation when Truth(negation.Operand) is { } negated:
                    return BoolConstant(!negated, negation);
                case SemanticExpression.Binary { Operator: "&&" } both when Truth(both.Left) is { } first:
                    return first ? both.Right : BoolConstant(false, both);
                case SemanticExpression.Binary { Operator: "||" } either when Truth(either.Left) is { } first:
                    return first ? BoolConstant(true, either) : either.Right;
                case SemanticExpression.Binary { Operator: "??", Left: SemanticExpression.Constant { Value: null } } coalesce:
                    return coalesce.Right;
                case SemanticExpression.Unary { Operator: "as", Operand: SemanticExpression.Constant operand } cast
                    when SemanticConstants.TryInt64(Zeroed(operand), out var address) && address == 0:
                    return new SemanticExpression.Constant(null, cast.Type, cast.Evidence);
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }
                    when Truth(condition) is { } chosen:
                    return chosen ? whenTrue : whenFalse;
                default:
                    return node;
            }
        }

        private static SemanticExpression Zeroed(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant { Value: null } constant => constant with { Value = 0L },
                SemanticExpression.Constant { Value: bool flag } constant => constant with { Value = flag ? 1L : 0L },
                _ => expression
            };

        private static SemanticExpression BoolConstant(bool value, SemanticExpression at) =>
            new SemanticExpression.Constant(value, new TypeConstraint.Integer(1, Signedness.Unsigned, at.Evidence), at.Evidence);

        private static bool? Truth(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant { Value: bool flag } => flag,
                SemanticExpression.Constant constant when SemanticConstants.TryInt64(Zeroed(constant), out var value) => value != 0,
                _ => null
            };

        /// <summary>结构相等，常量按数值比（<c>null</c>、<c>0</c>、<c>false</c> 都是零），忽略局部 / 常量上的定型差别；绝不剥离 <c>!</c> / <c>-</c> / <c>~</c> / <c>as</c>。</summary>
        private static bool Loose(SemanticExpression left, SemanticExpression right)
        {
            if (StructuralEquality.Equal(left, right))
            {
                return true;
            }

            left = PeelValueConversions(left);
            right = PeelValueConversions(right);
            switch (left, right)
            {
                case (SemanticExpression.Constant leftConstant, SemanticExpression.Constant rightConstant):
                    return SemanticConstants.TryInt64(Zeroed(leftConstant), out var leftValue) && SemanticConstants.TryInt64(Zeroed(rightConstant), out var rightValue) && leftValue == rightValue
                        || Equals(leftConstant.Value, rightConstant.Value);
                case (SemanticExpression.Local a, SemanticExpression.Local b):
                    return a.Id == b.Id;
                case (SemanticExpression.Parameter a, SemanticExpression.Parameter b):
                    return a.Index == b.Index;
                case (SemanticExpression.Field a, SemanticExpression.Field b):
                    return FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                        && a.IsStatic == b.IsStatic
                        && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && Loose(a.Receiver, b.Receiver));
                case (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b):
                    return Loose(a.Array, b.Array)
                        && Loose(a.Index, b.Index)
                        && (a.Second is null ? b.Second is null : b.Second is not null && Loose(a.Second, b.Second))
                        && (a.ExtraIndices.IsDefaultOrEmpty
                            ? b.ExtraIndices.IsDefaultOrEmpty
                            : !b.ExtraIndices.IsDefaultOrEmpty
                                && a.ExtraIndices.Length == b.ExtraIndices.Length
                                && a.ExtraIndices.Zip(b.ExtraIndices).All(pair => Loose(pair.First, pair.Second)));
                case (SemanticExpression.Binary a, SemanticExpression.Binary b):
                    return a.Operator == b.Operator && Loose(a.Left, b.Left) && Loose(a.Right, b.Right);
                case (SemanticExpression.Unary a, SemanticExpression.Unary b):
                    return a.Operator == b.Operator && Loose(a.Operand, b.Operand)
                        && (a.Operator != "as" || StructuralEquality.Equal(a.Type, b.Type));
                case (SemanticExpression.Call a, SemanticExpression.Call b):
                    return Equals(a.Method, b.Method)
                        && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && Loose(a.Receiver, b.Receiver))
                        && a.Arguments.Length == b.Arguments.Length
                        && a.Arguments.Zip(b.Arguments).All(pair => Loose(pair.First, pair.Second));
                case (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b):
                    return a.Name == b.Name
                        && a.Arguments.Length == b.Arguments.Length
                        && a.Arguments.Zip(b.Arguments).All(pair => Loose(pair.First, pair.Second));
                default:
                    return false;
            }
        }

        private static bool SameStatement(SemanticStatement left, SemanticStatement right) =>
            (left, right) switch
            {
                (SemanticStatement.Assign a, SemanticStatement.Assign b) => Loose(a.Target, b.Target) && Loose(a.Value, b.Value),
                (SemanticStatement.Expression a, SemanticStatement.Expression b) => Loose(a.Value, b.Value),
                (SemanticStatement.StoreIntrinsic a, SemanticStatement.StoreIntrinsic b) =>
                    a.Name == b.Name && a.Arguments.Length == b.Arguments.Length && a.Arguments.Zip(b.Arguments).All(pair => Loose(pair.First, pair.Second)),
                _ => false
            };

        /// <summary>这一处会抛时两边落到同一组落地点，记账里不同的局部在落地点都是死的。</summary>
        private bool SameHandlers(int leftBlock, int rightBlock, ImmutableDictionary<int, SemanticExpression> leftStore, ImmutableDictionary<int, SemanticExpression> rightStore)
        {
            var leftHandlers = left[leftBlock].ExceptionSuccessors;
            var rightHandlers = right[rightBlock].ExceptionSuccessors;
            if (!leftHandlers.SequenceEqual(rightHandlers))
            {
                return Fail($"落地点不同：B{leftBlock} / B{rightBlock}");
            }

            return leftHandlers.All(handler => Agree(handler, 0, leftStore, rightStore));
        }

        /// <summary>两边在 (<paramref name="block"/>, <paramref name="index"/>) 汇合：记账里值不同（或只有一边写过）的局部必须在那里是死的。</summary>
        private bool Agree(int block, int index, ImmutableDictionary<int, SemanticExpression> leftStore, ImmutableDictionary<int, SemanticExpression> rightStore)
        {
            foreach (var id in leftStore.Keys.Union(rightStore.Keys))
            {
                var same = leftStore.TryGetValue(id, out var a) && rightStore.TryGetValue(id, out var b) && Loose(a, b) && a is not SemanticExpression.Unknown;
                if (!same && ReadBeforeWrite(block, index, id))
                {
                    return Fail($"汇合到 B{block} 时局部 {id} 两边不同且之后还要读");
                }
            }

            return true;
        }

        /// <summary>从 (<paramref name="start"/>, <paramref name="index"/>) 往下（普通边和异常边、按原程序），改写之前有没有读 <paramref name="local"/>。</summary>
        private bool ReadBeforeWrite(int start, int index, int local)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<(int Block, int Index)>();
            pending.Push((start, index));
            while (pending.TryPop(out var item))
            {
                var (at, from) = item;
                if (from == 0 && !seen.Add(at) || !right.TryGetValue(at, out var block))
                {
                    continue;
                }

                foreach (var handler in block.ExceptionSuccessors)
                {
                    pending.Push((handler, 0));
                }

                var written = false;
                for (var position = from; position < block.Statements.Length; position++)
                {
                    var statement = block.Statements[position];
                    var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? SemanticExpressionWalk.All(assign.Value)
                        : SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All);
                    if (reads.Any(node => node is SemanticExpression.Local { Id: var id } && id == local))
                    {
                        return true;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == local)
                    {
                        written = true;
                        break;
                    }
                }

                if (!written)
                {
                    foreach (var next in SemanticReachability.StatementSuccessors(block))
                    {
                        pending.Push((next, 0));
                    }
                }
            }

            return false;
        }

        private static string Key(ImmutableDictionary<int, SemanticExpression> store) =>
            string.Join(";", store.OrderBy(pair => pair.Key).Select(pair => $"{pair.Key}={SemanticDump.Expression(pair.Value)}"));
    }
}
