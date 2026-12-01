using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 别的折叠都收不掉、一直留到语义阶段末尾的宽写（<c>store.compound</c>、宽的 <c>store.unknown</c>）：按目标的叶子字段逐个切。
    ///
    /// 宽写是一次搬一整段字节（<c>stp x, x</c> / <c>stp q, q</c> / <c>str q</c>），每条 lane 里的寄存器值各有来历。拆分本体
    /// （<see cref="SpanStore"/>）从 lane 出发，只认「lane 正好是一个字段」「lane 是零」「lane 是从源结构体某个字段起读出的一段」，
    /// 换一种就整条留着。这里反过来从目标出发：目标区间里每个叶子字段，取盖住它的那条 lane，在 lane 里的偏移上切出同宽的一段——
    /// <list type="bullet">
    /// <item>零 / <c>default(T)</c> 与常量：取 lane 字节像里那一段，按叶子的类型读成字面量（<c>0x3F800000_00000000</c> 是 0f 与 1f，枚举字段是枚举常量；
    /// 字节像的规则见 <see cref="ValueImageDecoding"/>）；</item>
    /// <item>值类型的值（字段、局部、调用结果）：寄存器里是它从头起的这几个字节，取它在那个偏移上的叶子（Guid 只放得进前 8 字节：<c>_a、_b、_c</c>）；</item>
    /// <item>比 lane 窄的字段读：寄存器里是源从这个字段起的一段，取源在「字段起点 + 偏移」处的叶子；</item>
    /// <item>宽度正好的标量就是它自己；两寄存器值类型的第二个寄存器是它从第 8 字节起的一段；局部只看穿到常量（字段值读进寄存器是那一刻的快照）。</item>
    /// </list>
    /// 任一叶子切不出就整条不动。切出来的叶子来自同一颗源值、相对位置与名字一一对应、类型相同时并回整颗赋值
    /// （<c>guid = value.assetId</c>，而不是十一句逐字段赋值）。
    /// 容器：普通对象、值类型局部 / 字段 / byref / this，以及一维值类型数组的元素。判据只有地址求值与 metadata 布局，不看指令形状。
    /// 放在语义阶段末尾，只接别处都没收掉的那些，整颗拷贝的折叠（PiecewiseCopyFolding 等）照旧优先。
    /// </summary>
    /// <param name="memory">镜像的只读段：常量池上的字面量读（16 字节的 `ldr q`）按段里的字节切。</param>
    /// <summary>
    /// 将写入值类型 <paramref name="owner"/> 字节区间 <c>[offset, offset + width)</c> 的单条宽写值
    /// 按布局切成各个叶字段上的赋值对；任一叶字段切不出时返回 null。
    /// 供 <see cref="CollectionAddFolding"/> 等复用通用切片求解器，避免对宽打包寄存器做有损字段截断或漏写后续字段。
    /// </summary>
    internal static List<(SemanticExpression.Field Target, SemanticExpression Value)>? TrySliceValueToFields(
        TypeKey owner,
        SemanticExpression receiver,
        long offset,
        int width,
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (width <= 0)
        {
            return null;
        }

        SemanticExpression? Definition(int id) => definitions.TryGetValue(id, out var defined) ? defined : null;
        var resolver = new AccessPathResolver(lookup, context) { Definition = Definition };
        var slicer = new LaneSlicer(lookup, resolver, context, Definition);
        if (slicer.Leaves(owner, offset, width) is not { Count: > 0 } rawLeaves)
        {
            return null;
        }

        var leaves = new List<SliceLeaf>(rawLeaves.Count);
        var pending = new Stack<SliceLeaf>(Enumerable.Reverse(rawLeaves));
        while (pending.TryPop(out var leaf))
        {
            if (slicer.Inside(leaf) is { } inside)
            {
                for (var i = inside.Count - 1; i >= 0; i--)
                {
                    pending.Push(inside[i]);
                }
            }
            else
            {
                leaves.Add(leaf);
            }
        }

        if (leaves.Count == 0)
        {
            return null;
        }

        var results = new List<(SemanticExpression.Field Target, SemanticExpression Value)>(leaves.Count);
        foreach (var leaf in leaves)
        {
            var within = leaf.Offset - offset;
            if (within < 0 || within + leaf.Width > width)
            {
                return null;
            }

            if (slicer.Slice(value, within, leaf, width, evidence) is not { } sliced)
            {
                return null;
            }

            SemanticExpression target = receiver;
            foreach (var step in leaf.Path)
            {
                target = new SemanticExpression.Field(step.Key, target, false, step.Type, evidence);
            }

            if (target is not SemanticExpression.Field fieldTarget)
            {
                return null;
            }

            results.Add((fieldTarget, sliced.Value));
        }

        return results;
    }

    public static AccessPathFoldingResult SliceLeftoverStores(SemanticMethod method, IInstanceFieldLookup? lookup, IConstantMemoryReader? memory = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || !method.Blocks.Any(block => block.Statements.Any(statement =>
                statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" })))
        {
            return new AccessPathFoldingResult(method, 0);
        }

        var originalMethod = method;
        var folded = 0;
        var splitResolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
        method = CoalesceSplitCopies(method, splitResolver, ref folded);
        if (!method.Blocks.Any(block => block.Statements.Any(statement =>
                statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" })))
        {
            return new AccessPathFoldingResult(method, folded);
        }

        // 把单赋值打包向量局部（v = insert.compound_part(insert.compound_part(0, 0, Call1), 1, Call2)）里的
        // 非常量/带调用 lane 表达式在原定义点按从左到右求值顺序先落进标量局部（ANF），使后续按叶子切宽写与
        // 读 lane 可以安全看穿 insert 链而不重复求值、不丢副作用；若本趟未实际切开任何写则整份回退。
        var materialized = MaterializePackedInsertLanes(method, includeStores: true, includeLaneReads: false);
        var beforeSliceFolded = folded;
        method = materialized;

        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var context = method.Method.DeclaringType;
        var slicer = new LaneSlicer(
            lookup,
            new AccessPathResolver(lookup, context) { Definition = facts.SingleDefinition },
            context,
            facts.SingleDefinition)
        {
            Memory = memory,
            IncomingStack = IncomingStackArgumentFolding.TryIncomingStackLayout(method, lookup as IAbiLayoutClassifier, lookup),
            NextLocal = method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).DefaultIfEmpty(0).Max() + 1
        };
        var containers = new HashSet<int>();
        (Dictionary<int, SemanticExpression> Definitions, Dictionary<int, ArrayByteCursor> Cursors)? cursorFacts = null;
        var sites = new Dictionary<int, (int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local defined } && facts.AssignCount(defined.Id) == 1)
                {
                    sites[defined.Id] = (block.Id, index);
                }
            }
        }

        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                evaluator.Use = (block.Id, index);
                evaluator.Statement = statement;
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } store)
                {
                    slicer.Position = new SlicePosition(block, index, sites, evaluator, facts);
                    var sliced = SlicedStore(store, evaluator, slicer, out var failure);
                    // 按认出的字节游标落点不只在地址求不出时试：内部指针按用处稳定的定义展开之后（372），`p = items + cursor` 求得出
                    // `items + 32 + cursor`，cursor 是字节位移、不是下标，按线性式落不到元素上，失败原因已不是「地址」。
                    // 游标与循环下标同步前进是确凿的（ArrayAddressing 登记的），落点按它算。
                    if (sliced is null
                        && CursorLanded(store, method, lookup, context, ref cursorFacts) is { } landed)
                    {
                        slicer.Fired.Clear();
                        sliced = SlicedStore(store, evaluator, slicer, out failure, landed: landed);
                        slicer.Fired.Add("cursor");
                    }

                    if (TraceSlice)
                    {
                        Console.Error.WriteLine(
                            $"[slice] {method.Method.DeclaringType.FullName}::{method.Method.Name}\t{store.Name}\t"
                            + (sliced is null ? "fail:" + failure : "ok:" + string.Join(",", slicer.Fired.Order())));
                    }

                    slicer.Fired.Clear();
                    if (sliced is { } assignments)
                    {
                        folded++;
                        statements.AddRange(assignments);
                        foreach (var assignment in assignments)
                        {
                            if (assignment is SemanticStatement.Assign { Target: var written } && RootLocal(written) is { } root)
                            {
                                containers.Add(root.Id);
                            }
                        }

                        continue;
                    }
                }

                statements.Add(statement);
            }

            evaluator.Use = null;
            evaluator.Statement = null;
            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        if (folded == beforeSliceFolded)
        {
            return new AccessPathFoldingResult(beforeSliceFolded == 0 ? originalMethod : method, beforeSliceFolded);
        }

        if (slicer.Snapshots.Count > 0)
        {
            blocks = [.. blocks.Select(block => block with { Statements = [.. block.Statements.SelectMany(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined } && slicer.Snapshots.TryGetValue(defined.Id, out var taken)
                    ? [statement, .. taken]
                    : new[] { statement })] })];
        }

        // 切开的宽写落进值类型局部之后，对这颗局部从头起、不比它窄的宽读（`ldr q0, [t]` 读一整颗 12 字节 Vector3）就是这颗局部本身。
        // 以前这对宽写 / 宽读由结构化一起收；写先切开了，读不跟着收就会被后面当成首字段（g3 ObjectBreak 的 `FromPointer<Vector3>(m_Origin.x)`）。
        var rewritten = blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
                WholeContainerRead(expression, containers, slicer.Resolver) ?? expression))]
        }).ToList();
        return new AccessPathFoldingResult(WithBlocks(method, rewritten), folded);
    }

    /// <summary>
    /// 地址求值看不穿每轮前进的字节游标（<c>p = arr + cursor; cursor += 16</c>）时，按 <see cref="ArrayAddressing"/> 认出的游标（与循环下标同步，
    /// 字段写折叠解 <c>arr[i].w</c> 用的就是它）解出这次写落在哪一格：<c>arr[i]</c>，位移不在元素起点时是元素里起于该处的字段。
    /// g3 SplineMesh MeshDefinition.TransformVertices 把一颗 Vector3 写进 Vector4[] 元素的前 12 字节，切不开就整条留成 store.unknown。
    /// </summary>
    private static SemanticExpression? CursorLanded(
        SemanticStatement.StoreIntrinsic store,
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref (Dictionary<int, SemanticExpression> Definitions, Dictionary<int, ArrayByteCursor> Cursors)? facts)
    {
        if (SpanStoreParts(store) is not var (_, target, offset))
        {
            return null;
        }

        facts ??= (SemanticDefinitions.Collect(method), ArrayAddressing.CollectByteCursors(method));
        var (definitions, cursors) = facts.Value;
        if (cursors.Count == 0
            || !ArrayAddressing.TrySlot(target, offset, definitions, lookup, context, out var array, out var index, out var fieldOffset, out var elementType, cursors))
        {
            return null;
        }

        var element = new SemanticExpression.ArrayElement(array, index, elementType, store.Evidence);
        if (fieldOffset == 0)
        {
            return element;
        }

        return ArrayAddressing.ElementKey(elementType) is { } key && lookup.FindInstanceField(key, fieldOffset, context) is { } field
            ? new SemanticExpression.Field(field.Key, element, false, field.Type, store.Evidence)
            : null;
    }

    /// <summary>
    /// ANF 化单赋值打包向量局部：若 <c>v = insert.compound_part(insert.compound_part(h, 0, e0), 1, e1)</c>
    /// 中含有非常量/非稳定局部的 lane 表达式（如 <c>Math.Max(entry.bodyMergeLevel, 1)</c>），则在原定义处按从左到右求值顺序
    /// 先落进独立标量局部 <c>t0 = e0; t1 = e1; v = insert(insert(h, 0, t0), 1, t1);</c>。
    /// 保持调用/读内存的单次求值与求值次序不变，同时使 <see cref="SliceLeftoverStores"/> 与 <see cref="ResolveLeftoverLaneReads"/>
    /// 可无副作用地解开跨循环/跨调用的打包读写。
    /// </summary>
    internal static SemanticMethod MaterializePackedInsertLanes(
        SemanticMethod method,
        bool includeStores,
        bool includeLaneReads,
        bool hoistHost = true)
    {
        var assignCounts = new Dictionary<int, int>();
        var singleDefs = new Dictionary<int, SemanticExpression>();
        var assignedParams = new HashSet<int>();
        var disqualified = new HashSet<int>();
        var nextLocal = 0;

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val })
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                singleDefs[target.Id] = val;
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter param })
            {
                assignedParams.Add(param.Index);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local loc && loc.Id < SemanticLocalRenumbering.NestedBase)
                {
                    nextLocal = Math.Max(nextLocal, loc.Id + 1);
                }

                if (node is SemanticExpression.Lambda lambda)
                {
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        disqualified.Add(captured.Id);
                    }
                }
                else if (node is SemanticExpression.Unary { Operand: SemanticExpression.Local addrLoc } unary
                    && (unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase) || unary.Operator is "&" or "ref" or "out"))
                {
                    disqualified.Add(addrLoc.Id);
                }
                else if (node is SemanticExpression.Call call && !call.Arguments.IsDefaultOrEmpty && !call.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.Arguments[i] is SemanticExpression.Local byRefArg && call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            disqualified.Add(byRefArg.Id);
                        }
                    }
                }
            }
        }

        var uncovered = DefinitionCoverage.Uncovered(method);
        var packLocals = new HashSet<int>();
        foreach (var (id, count) in assignCounts)
        {
            if (count == 1
                && !uncovered.Contains(id)
                && !disqualified.Contains(id)
                && singleDefs.TryGetValue(id, out var def)
                && def is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" })
            {
                packLocals.Add(id);
            }
        }

        if (packLocals.Count == 0)
        {
            return method;
        }

        var referenced = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (includeStores
                && statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } store
                && SpanStoreParts(store) is var (storeValues, _, _))
            {
                foreach (var storeVal in storeValues)
                {
                    if (storeVal is SemanticExpression.Local sv && packLocals.Contains(sv.Id))
                    {
                        referenced.Add(sv.Id);
                    }
                }
            }

            if (includeLaneReads)
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or "load.register_lane",
                            Arguments: [SemanticExpression.Local laneBase, SemanticExpression.Constant]
                        }
                        && packLocals.Contains(laneBase.Id))
                    {
                        referenced.Add(laneBase.Id);
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: >= 64 } } packedBase, SemanticExpression.Constant]
                        }
                        && packLocals.Contains(packedBase.Id))
                    {
                        referenced.Add(packedBase.Id);
                    }
                }
            }
        }

        if (referenced.Count == 0)
        {
            return method;
        }

        bool IsTrivialStable(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } => true,
            SemanticExpression.Local local => assignCounts.GetValueOrDefault(local.Id) <= 1
                && !uncovered.Contains(local.Id)
                && !disqualified.Contains(local.Id),
            SemanticExpression.Parameter param => !assignedParams.Contains(param.Index),
            _ => false
        };

        var anyChanged = false;
        var newBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign
                    && referenced.Contains(target.Id))
                {
                    var hoisted = new List<SemanticStatement>();
                    var rewrittenRhs = MaterializeInsertTree(rhs, assign.Evidence, hoisted);
                    if (hoisted.Count > 0)
                    {
                        outStmts.AddRange(hoisted);
                        outStmts.Add(assign with { Value = rewrittenRhs });
                        blockChanged = true;
                        anyChanged = true;
                        continue;
                    }
                }

                outStmts.Add(statement);
            }

            newBlocks.Add(blockChanged ? block with { Statements = outStmts.ToImmutable() } : block);
        }

        return anyChanged ? WithBlocks(method, newBlocks) : method;

        SemanticExpression MaterializeInsertTree(SemanticExpression expr, EvidenceSet evidence, List<SemanticStatement> hoisted)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var lane, var inserted] } insert
                && AccessPathFacts.TryInteger(lane, out _))
            {
                var nextHost = host is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }
                    ? MaterializeInsertTree(host, evidence, hoisted)
                    : hoistHost ? HoistIfNeeded(host, evidence, hoisted) : host;
                var nextInserted = HoistIfNeeded(inserted, evidence, hoisted);
                return ReferenceEquals(nextHost, host) && ReferenceEquals(nextInserted, inserted)
                    ? expr
                    : insert with { Arguments = [nextHost, lane, nextInserted] };
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [var scalar] } splat)
            {
                var nextScalar = HoistIfNeeded(scalar, evidence, hoisted);
                return ReferenceEquals(nextScalar, scalar) ? expr : splat with { Arguments = [nextScalar] };
            }

            return expr;
        }

        SemanticExpression HoistIfNeeded(SemanticExpression expr, EvidenceSet evidence, List<SemanticStatement> hoisted)
        {
            if (IsTrivialStable(expr))
            {
                return expr;
            }

            var temp = new SemanticExpression.Local(nextLocal++, null, expr.Type, expr.Evidence);
            hoisted.Add(new SemanticStatement.Assign(temp, expr, evidence));
            return temp;
        }
    }

    private static SemanticExpression.Local? RootLocal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Field { Receiver: { } receiver } => RootLocal(receiver),
            _ => null
        };

    private static SemanticExpression? WholeContainerRead(SemanticExpression expression, HashSet<int> containers, AccessPathResolver resolver) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound",
            Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var owner } } local, .. var rest]
        } load
        && containers.Contains(local.Id)
        && (rest.Length == 0 || rest.Length == 1 && AccessPathFacts.TryInteger(rest[0], out var offset) && offset == 0)
        && resolver.ValueSize(owner) is { } size
        && (load.AccessWidth == 0 ? 16 : load.AccessWidth) >= size
        && load.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
        && (load.Type is not TypeConstraint.ManagedValue { Type: var typed } || AccessPathFacts.SameType(typed, owner))
            ? local
            : null;

    /// <summary>IL2CPP_TRACE_SLICE=1：每条剩下的宽写切成了没有、用了哪几条规则，切不了卡在哪一步。</summary>
    private static readonly bool TraceSlice = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SLICE") == "1";

    private static IReadOnlyList<SemanticStatement>? SlicedStore(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        LaneSlicer slicer,
        out string? failure,
        bool computedLanesOnly = false,
        SemanticExpression? landed = null) =>
        SlicedStore(store, evaluator, slicer, out failure, out _, out _, computedLanesOnly, landed);

    private static IReadOnlyList<SemanticStatement>? SlicedStore(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        LaneSlicer slicer,
        out string? failure,
        out bool allZero,
        out int resolvedWidth,
        bool computedLanesOnly = false,
        SemanticExpression? landed = null,
        long? landedOffset = null)
    {
        failure = null;
        allZero = false;
        resolvedWidth = 0;
        if (SpanStoreParts(store) is not var (values, target, offset) || values.Length == 0)
        {
            failure = "arity";
            return null;
        }

        if (!TryInferStoreSpan(store, values, slicer, out var width, out var lane))
        {
            failure = "width";
            return null;
        }

        resolvedWidth = width;

        // 地址求值看不穿（每轮前进的字节游标）时，调用方已经解出来的落点（`a[i].f`）也说明了这次写从哪个容器的哪儿起；
        // 但落点只是起始那个容器：写的宽度超出它（跨到下一个数组元素）时，超出的字节没有容器可落，不切——切了就是静默丢掉那几个字节。
        var address = evaluator.Evaluate(target, offset, out var addressFailure);
        var segments = address is { } evaluated
            ? slicer.Segments(evaluated, width, store.Evidence, allowStubClass: true)
            : null;
        if (segments is null
            && slicer.FieldPlace(landed, landedOffset) is var (landedContainer, landedOwner, landedStart)
            && (slicer.Resolver.ValueSize(landedOwner) is not { } landedSize || landedStart + width <= landedSize))
        {
            segments = [(landedContainer, landedOwner, landedStart, 0, width, false)];
        }

        if (segments is null)
        {
            failure = address is null
                ? "address:" + addressFailure
                : "container:" + (address.Base?.Type.GetType().Name ?? "none") + (address.Terms.Length > 0 ? "+terms" : string.Empty);
            return null;
        }

        var sliced = new List<(SemanticExpression Container, TypeKey Owner, long Start, long Origin, int Width, bool IsStatic, List<(SliceLeaf Leaf, LaneSlice Slice)> Pieces)>(segments.Count);
        var multiLeafLane = false;
        foreach (var (container, owner, start, skip, segmentWidth, isStatic) in segments)
        {
            // lane 从整条写的起点数：这一段在容器坐标里的 lane 起点是 start - skip。
            var origin = start - skip;
            var effectiveContainer = container;
            var effectiveOwner = owner;
            var leaves = slicer.LeavesOf(effectiveContainer, effectiveOwner, start, segmentWidth, isStatic);
            // 多分支汇聚到基类局部（如 `InputType x; if (...) x = new SubA(); else x = GetUninitializedObject(SubB); store.compound(v, x, off);`）：
            // 本块内 x 已明确指向具体派生实例，但 x 的合并类型仍是基类，按基类偏移查不出派生字段；
            // 沿块内到达定义收窄为具体分配子类（校验可赋值到基类）后再切宽写，让常量池浮点与派生字段在同一语义轮完成折叠。
            if (leaves is not { Count: > 0 }
                && !isStatic
                && TryNarrowAllocatedContainer(effectiveContainer, effectiveOwner, slicer) is var (narrowedContainer, narrowedOwner))
            {
                effectiveContainer = narrowedContainer;
                effectiveOwner = narrowedOwner;
                leaves = slicer.LeavesOf(effectiveContainer, effectiveOwner, start, segmentWidth, isStatic);
            }

            if (leaves is not { Count: > 0 })
            {
                failure = "leaves";
                return null;
            }

            if (slicer.WithinLanes(leaves, origin, lane) is not { } split)
            {
                failure = "straddle";
                return null;
            }

            if (!slicer.CheckConstantPadding(values, lane, origin, start, segmentWidth, split))
            {
                failure = "padding-nonzero";
                return null;
            }

            multiLeafLane |= split.GroupBy(leaf => (leaf.Offset - origin) / lane).Any(group => group.Skip(1).Any());
            var pieces = new List<(SliceLeaf Leaf, LaneSlice Slice)>(split.Count);
            var pending = new Stack<SliceLeaf>(Enumerable.Reverse(split));
            while (pending.TryPop(out var leaf))
            {
                var relative = leaf.Offset - origin;
                var laneIndex = (int)(relative / lane);
                if (relative < 0 || (uint)laneIndex >= (uint)values.Length)
                {
                    failure = "lane-bounds";
                    return null;
                }

                var within = relative % lane;
                var value = values[laneIndex];
                if (slicer.Slice(value, within, leaf, lane, store.Evidence) is { } slice)
                {
                    pieces.Add((leaf, slice));
                    continue;
                }

                // 整颗切不出的值类型叶子（寄存器里是逐 lane 拼出来的向量，没有哪一段是「一颗 Vector2」）下钻到它的字段，各切各的。
                if (slicer.Inside(leaf) is not { } inside)
                {
                    failure = "slice:" + value.GetType().Name + "/" + value.Type.GetType().Name;
                    return null;
                }

                slicer.Fired.Add("split");
                for (var index = inside.Count - 1; index >= 0; index--)
                {
                    pending.Push(inside[index]);
                }
            }

            sliced.Add((effectiveContainer, effectiveOwner, start, origin, segmentWidth, isStatic, pieces));
        }

        // 跨元素的写本身就是一路盖住几个叶子（一颗元素的尾巴接着下一颗的开头），不必再要求同一段里有一路盖住两个叶子。
        if (computedLanesOnly && !multiLeafLane && segments.Count == 1)
        {
            failure = "single-leaf-lanes";
            return null;
        }

        // 全是零的宽写由字段写折叠按覆盖区间清零，不提前切。
        if (computedLanesOnly
            && (slicer.Fired.Any(rule => rule is not ("zero" or "constant" or "local-constant" or "vector-lane" or "split") && !rule.StartsWith("container:", StringComparison.Ordinal))
                || !slicer.Fired.Contains("constant") && !slicer.Fired.Contains("local-constant") && !slicer.Fired.Contains("vector-lane")))
        {
            failure = "non-literal";
            return null;
        }

        allZero = slicer.Fired.Contains("zero")
            && slicer.Fired.All(rule => rule is "zero" or "split" or "local-constant" || rule.StartsWith("container:", StringComparison.Ordinal));
        return [.. sliced.SelectMany(segment => slicer.Coalesce(segment.Container, segment.Owner, segment.Start, segment.Width, lane, segment.Pieces, store.Evidence, segment.Origin, segment.IsStatic))];
    }

    private static (SemanticExpression Container, TypeKey Owner)? TryNarrowAllocatedContainer(
        SemanticExpression container,
        TypeKey owner,
        LaneSlicer slicer)
    {
        if (container is not SemanticExpression.Local baseLocal || slicer.Position is not { } pos)
        {
            return null;
        }

        SemanticExpression? reaching = null;
        for (var i = pos.Index - 1; i >= 0; i--)
        {
            if (pos.Block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value }
                && assigned.Id == baseLocal.Id)
            {
                reaching = value;
                break;
            }
        }

        if (reaching is null)
        {
            return null;
        }

        var concrete = AllocatedSubtypeOf(reaching, slicer, depth: 0);
        if (concrete is not { } subtype
            || subtype == owner
            || slicer.Lookup.IsAssignableTo(subtype, owner, slicer.Context) != true)
        {
            return null;
        }

        return (
            new SemanticExpression.Unary(
                "cast",
                container,
                new TypeConstraint.ManagedReference(subtype, container.Evidence),
                container.Evidence),
            subtype);

        static TypeKey? AllocatedSubtypeOf(SemanticExpression expr, LaneSlicer laneSlicer, int depth)
        {
            if (depth > 6)
            {
                return null;
            }

            switch (expr)
            {
                case SemanticExpression.NewObject { ObjectType: var created }:
                    return created;
                case SemanticExpression.Call
                {
                    Method.Name: "GetUninitializedObject",
                    Arguments: [var uninitArg]
                } when MetadataTypeFromUsage(laneSlicer.DerefLocal(uninitArg)) is { } uninitType:
                    return uninitType;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.ObjectNew,
                    Arguments: [var allocArg, ..]
                } when MetadataTypeFromUsage(laneSlicer.DerefLocal(allocArg)) is { } allocType:
                    return allocType;
                case SemanticExpression.Unary { Operator: "cast" or "as" or "copy", Operand: var inner } unary:
                    if (AllocatedSubtypeOf(inner, laneSlicer, depth + 1) is { } innerType)
                    {
                        return innerType;
                    }

                    return unary.Type is TypeConstraint.ManagedReference { Type: { } castType } ? castType : null;
                case SemanticExpression.Local local when laneSlicer.DerefLocal(local) is { } def && !ReferenceEquals(def, local):
                    return AllocatedSubtypeOf(def, laneSlicer, depth + 1);
                default:
                    return null;
            }
        }

        static TypeKey? MetadataTypeFromUsage(SemanticExpression expr)
        {
            if (expr is not SemanticExpression.RuntimeIntrinsic intrinsic)
            {
                return null;
            }

            // metadata.type:* 的 Type 栏常为 System.Type（typeof(X)），必须先按 usage 名解出真正的目标类型 X。
            if (Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out var asm, out var fullName))
            {
                var dot = fullName.LastIndexOf('.');
                return dot > 0
                    ? new TypeKey(asm, fullName[..dot], fullName[(dot + 1)..])
                    : new TypeKey(asm, string.Empty, fullName);
            }

            if (intrinsic.Type is TypeConstraint.ManagedReference { Type: { } typeKey }
                && !(typeKey.Namespace == "System" && typeKey.Name == "Type")
                && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)))
            {
                return typeKey;
            }

            return null;
        }
    }

    /// <summary>指令记有显式访问宽度时直接按它；未记时按 ARM64 通道/值的物理字节宽推导（支持测试与合成宽写）。</summary>
    private static bool TryInferStoreSpan(
        SemanticStatement.StoreIntrinsic store,
        SemanticExpression[] values,
        LaneSlicer slicer,
        out int width,
        out int lane)
    {
        width = 0;
        lane = 0;
        if (store.AccessWidth > 0)
        {
            if (store.AccessWidth % values.Length != 0)
            {
                return false;
            }

            width = store.AccessWidth;
            lane = width / values.Length;
            return true;
        }

        if (values.Length == 1)
        {
            var single = slicer.DerefLocal(values[0]);
            if (single is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: var loadWidth })
            {
                width = loadWidth > 0 ? loadWidth : 16;
            }
            else if (ValueImageDecoding.TryImage(single, out _, out var imgBytes))
            {
                width = imgBytes;
            }
            else
            {
                var valueWidth = ValueWidth(single, slicer.Resolver);
                width = valueWidth > 0 ? valueWidth : store.Name == "store.compound" ? 16 : 0;
            }

            lane = width;
            return width > 0;
        }

        foreach (var item in store.Evidence.Items)
        {
            if (item.RuleId == "abi.pair-stride" && int.TryParse(item.Note, out var stride) && stride is 4 or 8 or 16)
            {
                lane = stride;
                width = stride * values.Length;
                return true;
            }
        }

        // 无显式写宽的成对写：若一路是 32 位整数立即数/标量、另一路是 64 位对象引用（非同一宿主的值类型组件对），
        // ARM64 stp 不存在 w+x 混宽指令，不按 8 字节通道猜。
        if (values.Length == 2)
        {
            var v0 = slicer.DerefLocal(values[0]);
            var v1 = slicer.DerefLocal(values[1]);
            static bool IsNarrowInt32(SemanticExpression e) => e.Type is TypeConstraint.Integer { Width: <= 32 };
            static bool IsRefLike(SemanticExpression e) => e.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer;
            if ((IsNarrowInt32(v0) && IsRefLike(v1) || IsRefLike(v0) && IsNarrowInt32(v1))
                && !(v0 is SemanticExpression.Field f0 && v1 is SemanticExpression.Field f1 && f0.Receiver is not null && f1.Receiver is not null && SemanticDefinitions.StructurallyEqual(f0.Receiver, f1.Receiver)))
            {
                return false;
            }
        }

        var laneWidths = new int[values.Length];
        var maxLane = 0;
        for (var i = 0; i < values.Length; i++)
        {
            var v = slicer.DerefLocal(values[i]);
            var laneWidth = v switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: var lw } => lw > 0 ? lw : 16,
                SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Type: TypeConstraint.Float { Width: 128 } or TypeConstraint.Integer { Width: 128 } } => 16,
                SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } => 8,
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Type: TypeConstraint.Float { Width: 128 } or TypeConstraint.Integer { Width: 128 } } => 16,
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" } => 8,
                SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.NewObject { Arguments.Length: 2, Members.IsDefault: true }, var idx] }
                    when AccessPathFacts.TryInteger(idx, out var zero) && zero == 0 => 8,
                SemanticExpression.NewObject { Arguments.Length: 2, Members.IsDefault: true } => 8,
                SemanticExpression.Constant => ValueWidth(v, slicer.Resolver),
                _ => ValueImageDecoding.TryImage(v, out _, out var img) ? img : ValueWidth(v, slicer.Resolver)
            };
            laneWidths[i] = laneWidth;
            maxLane = Math.Max(maxLane, laneWidth);
        }

        if (maxLane is not (4 or 8 or 16))
        {
            return false;
        }

        lane = maxLane;
        // 无显式写宽的打包对 + 尾标量（如 [insert_8B, float_4B]）：第一路占满 8B，第二路仅定义前 4B，总有效区间 12B。
        width = values.Length == 2 && maxLane == 8 && laneWidths[0] == 8 && laneWidths[1] == 4
            ? 12
            : maxLane * values.Length;
        return true;
    }

    /// <summary>
    /// 一条宽写按目标叶子逐字节切，给字段写折叠在「这个字段 = 这一路」的有损收法之前用（那种收法把一路收成首字段，后面的字段就丢了）：
    /// 每一路的内容都由寄存器里的值自己说清——字面量（常量、有字节像的 lane 拼装、只读段上的读）或逐 lane 拼 / 算出来的向量
    /// （<c>fsub v.4s</c> 的四条差写进相邻两颗 Vector2）——、至少一路盖住两个以上叶子、且不全是零时才切；
    /// 从内存读来原样搬走的那些（整颗拷贝）不在这里，留给后面的整颗拷贝折叠。切不开返回 null，调用方照旧处理。按方法建一次（地址求值、到达定义）。
    /// </summary>
    internal sealed class ComputedStoreSlicer
    {
        private readonly AccessPathFacts _facts;
        private readonly AddressEvaluator _evaluator;
        private readonly LaneSlicer _slicer;
        private readonly Dictionary<int, (int Block, int Index)> _sites = [];
        private readonly Dictionary<int, SemanticBlock> _blocks;

        public ComputedStoreSlicer(
            SemanticMethod method,
            IInstanceFieldLookup lookup,
            IConstantMemoryReader? memory,
            IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null,
            IncomingStackArgumentFolding.IncomingStackLayout? incomingStack = null)
        {
            _blocks = method.Blocks.ToDictionary(block => block.Id);
            _facts = new AccessPathFacts(method, lookup, outerDefinitions);
            _evaluator = new AddressEvaluator(_facts);
            _slicer = new LaneSlicer(
                lookup,
                new AccessPathResolver(lookup, method.Method.DeclaringType) { Definition = _facts.SingleDefinition },
                method.Method.DeclaringType,
                _facts.SingleDefinition)
            {
                Memory = memory,
                IncomingStack = incomingStack ?? IncomingStackArgumentFolding.TryIncomingStackLayout(method, lookup as IAbiLayoutClassifier, lookup)
            };
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local defined } && _facts.AssignCount(defined.Id) == 1)
                    {
                        _sites[defined.Id] = (block.Id, index);
                    }
                }
            }
        }

        /// <summary>
        /// 这条写按指令宽度盖住的叶子里，折出来的那几句赋值没写到、写进去的字节又有人看得见的那些——收成那几句就静默丢掉的字节。
        /// 叶子与赋值目标都写成从容器起的字段名链；赋值写的是叶子本身、它外面的整颗值、或它里面的字段都算写到。
        /// 没写到的叶子随后整颗又被写了一遍、这中间没人读得到它（<see cref="Overwritten"/>），多写的那几个字节没人看得见，不算丢。
        /// 地址求不出、宽度不明、或一个叶子都对不上（容器认得不一样）时不报。
        /// </summary>
        public IReadOnlyList<string> Unwritten(SemanticStatement.StoreIntrinsic store, SemanticBlock block, int index, IEnumerable<SemanticStatement> folded)
        {
            if (store.AccessWidth <= 0 || SpanStoreParts(store) is not var (values, target, offset) || values.Length == 0)
            {
                return [];
            }

            _evaluator.Use = (block.Id, index);
            _evaluator.Statement = store;
            try
            {
                if (_evaluator.Evaluate(target, offset, out _) is not { } address
                    || _slicer.Segments(address, store.AccessWidth, store.Evidence) is not { } segments)
                {
                    return FromTarget(store, block, index, folded);
                }

                // 跨了数组元素的写：每段的叶子只认写到同一个元素上的赋值（各元素的字段同名）。
                var assigns = folded.OfType<SemanticStatement.Assign>().ToList();
                var missing = new List<string>();
                var matched = false;
                foreach (var (container, owner, start, _, segmentWidth, isStatic) in segments)
                {
                    if (isStatic)
                    {
                        return [];
                    }

                    // 标量数组的一个元素：叶子就是它自己，写到它本身才算写到。
                    if (_slicer.IsScalarContainer(container))
                    {
                        if (assigns.Any(assign => SemanticDefinitions.StructurallyEqual(assign.Target, container)))
                        {
                            matched = true;
                        }
                        else
                        {
                            missing.Add(SemanticDump.Expression(container));
                        }

                        continue;
                    }

                    if (_slicer.Leaves(owner, start, segmentWidth) is not { Count: > 0 } leaves)
                    {
                        return [];
                    }

                    var written = assigns
                        .Where(assign => segments.Count == 1 || SemanticDefinitions.StructurallyEqual(ContainerOf(assign.Target), container))
                        .Select(assign => Names(assign.Target))
                        .Where(names => names.Length > 0)
                        .ToList();
                    foreach (var leaf in leaves)
                    {
                        var name = string.Join(".", leaf.Path.Select(binding => binding.Key.Name));
                        if (written.Any(names => names == name || name.StartsWith(names + ".", StringComparison.Ordinal) || names.StartsWith(name + ".", StringComparison.Ordinal)))
                        {
                            matched = true;
                        }
                        else if (!Overwritten(block, index, container, leaf, name))
                        {
                            missing.Add(segments.Count == 1 ? name : $"{SemanticDump.Expression(container)}.{name}");
                        }
                    }
                }

                return matched ? missing : [];
            }
            finally
            {
                _slicer.Fired.Clear();
                _evaluator.Use = null;
                _evaluator.Statement = null;
            }
        }

        /// <summary>
        /// 地址求不出时（下标里有求值器不认的运算：ootii RaycastExt.Sort 的 <c>rHitArray[j &amp; 0xFFFFFFFF]</c>）按折出来的那几句赋值对账：
        /// 写的都是同一个值类型容器里的字段时，这条写从其中位移最小的那个字段起（成对写的第 0 条 lane 落在最前面那个叶子上），
        /// 按指令宽度盖住的叶子照样逐个核对。以前这时一律不报，16 字节的 <c>stur q0</c> 收成了 <c>rHitArray[j].m_Distance = v</c>，
        /// 后 12 字节（m_UV、m_Collider）静默丢了；折成几句的也一样：<c>stp q3, q4</c> 写 SplinePoint 的 color / normal / size 三个字段，
        /// 第二个 q 寄存器按首寄存器约定定成了 12 字节的 normal，收成两句之后 size 那 4 个字节没了（g3 SplineParser.Transformation.Apply）。
        /// </summary>
        private IReadOnlyList<string> FromTarget(SemanticStatement.StoreIntrinsic store, SemanticBlock block, int index, IEnumerable<SemanticStatement> folded)
        {
            var targets = folded.Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Field written } ? written : null).ToList();
            if (targets.Count == 0 || targets.Any(target => target is null))
            {
                return [];
            }

            SemanticExpression? container = null;
            TypeKey owner = default;
            long? start = null;
            foreach (var written in targets)
            {
                if (StartInContainer(written!) is not var (at, holder, held)
                    || container is not null && !SemanticDefinitions.StructurallyEqual(container, at))
                {
                    return [];
                }

                (container, owner) = (at, held);
                start = start is { } earlier ? Math.Min(earlier, holder) : holder;
            }

            if (container is null || start is not { } first || _slicer.Leaves(owner, first, store.AccessWidth) is not { Count: > 0 } leaves)
            {
                return [];
            }

            var names = targets.Select(written => Names(written!)).ToList();
            var missing = new List<string>();
            foreach (var leaf in leaves)
            {
                var name = string.Join(".", leaf.Path.Select(binding => binding.Key.Name));
                if (!names.Any(written => written == name || name.StartsWith(written + ".", StringComparison.Ordinal) || written.StartsWith(name + ".", StringComparison.Ordinal))
                    && !Overwritten(block, index, container, leaf, name))
                {
                    missing.Add(name);
                }
            }

            return missing;
        }

        /// <summary>字段链 <paramref name="written"/> 写在哪个值类型容器里、从容器起点数的位移。容器不是值类型、位移量不出来时为 null。</summary>
        private (SemanticExpression Container, long Start, TypeKey Owner)? StartInContainer(SemanticExpression.Field written)
        {
            var chain = new List<SemanticExpression.Field>();
            SemanticExpression? container = written;
            while (container is SemanticExpression.Field field)
            {
                chain.Insert(0, field);
                container = field.Receiver;
            }

            if (container?.Type is not TypeConstraint.ManagedValue { Type: var owner })
            {
                return null;
            }

            var start = 0L;
            var parent = owner;
            foreach (var field in chain)
            {
                if (_slicer.OffsetOf(parent, field.Key.Name) is not { } step)
                {
                    return null;
                }

                start += step;
                if (field.Type is TypeConstraint.ManagedValue { Type: var inner })
                {
                    parent = inner;
                }
            }

            return (container, start, owner);
        }

        /// <summary>赋值目标沿字段链往外走到头：写的是哪个容器（局部、数组元素、对象）。</summary>
        private static SemanticExpression ContainerOf(SemanticExpression target)
        {
            var current = target;
            while (current is SemanticExpression.Field { Receiver: { } receiver })
            {
                current = receiver;
            }

            return current;
        }

        private static string Names(SemanticExpression at) => at switch
        {
            SemanticExpression.Field { Receiver: SemanticExpression.Field parent } field => $"{Names(parent)}.{field.Key.Name}",
            SemanticExpression.Field field => field.Key.Name,
            _ => string.Empty
        };

        /// <summary>
        /// 容器 <paramref name="container"/> 上的叶子 <paramref name="leaf"/> 在第 <paramref name="index"/> 句之后是不是整颗又被写了一遍、这中间没人读得到它：
        /// 同一块里往后找，先碰到盖住它的写（同一个容器上的宽写，或对它 / 它外面那颗值的赋值）就是；先碰到可能读到它的语句就不是；走到块尾也不是。
        /// 可能读到：值的那一边提到了这个容器；容器不是值类型局部（堆上的对象、数组元素、byref 指的东西别处也够得着）时，再加上调用、
        /// 说不清地址的读、读同名字段的。
        /// </summary>
        private bool Overwritten(SemanticBlock block, int index, SemanticExpression container, SliceLeaf leaf, string name)
        {
            var local = container is SemanticExpression.Local { Type: TypeConstraint.ManagedValue };
            var first = leaf.Path[0].Key;
            var visited = new HashSet<int> { block.Id };
            for (var next = index + 1; ; next++)
            {
                if (next >= block.Statements.Length)
                {
                    return false;
                }

                // 无条件接到下一块（`stp x0, xzr, [t]` 和补写 token 的 `strh` 之间隔着一次块边界）：顺着走；分叉、返回就到此为止。
                if (block.Statements[next] is SemanticStatement.Branch { TargetBlock: var goes })
                {
                    if (!visited.Add(goes) || !_blocks.TryGetValue(goes, out var following))
                    {
                        return false;
                    }

                    (block, next) = (following, -1);
                    continue;
                }

                // 值类型局部只有提到它的语句读得到；别的容器（堆上的对象、数组元素、byref 指的东西）别处也够得着。块在 try 里时调用可能抛到处理块，
                // 处理块读不读这颗局部说不清，也按够得着算。
                var shared = !local || !block.ExceptionSuccessors.IsDefaultOrEmpty;
                var statement = block.Statements[next];
                // 写屏障只是把刚写进去的引用报给 GC，不读这颗值。
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier" } })
                {
                    continue;
                }

                IEnumerable<SemanticExpression> read;
                switch (statement)
                {
                    case SemanticStatement.StoreIntrinsic { AccessWidth: > 0 } later when SpanStoreParts(later) is var (values, target, offset) && values.Length > 0:
                        _evaluator.Use = (block.Id, next);
                        _evaluator.Statement = later;
                        if (_evaluator.Evaluate(target, offset, out _) is { } address
                            && _slicer.Container(address, later.AccessWidth, later.Evidence) is var (other, _, start)
                            && SemanticDefinitions.StructurallyEqual(other, container))
                        {
                            if (start <= leaf.Offset && leaf.Offset + leaf.Width <= start + later.AccessWidth)
                            {
                                return true;
                            }

                            // 写这个容器别的地方：只有搬进去的值是读。
                            read = values;
                            break;
                        }

                        read = later.Arguments;
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var assigned } when Root(field) is { } root && SemanticDefinitions.StructurallyEqual(root, container):
                        if (Names(field) is var names && (names == name || name.StartsWith(names + ".", StringComparison.Ordinal)))
                        {
                            return true;
                        }

                        read = [assigned];
                        break;
                    default:
                        read = SemanticExpressionWalk.Roots(statement);
                        break;
                }

                foreach (var expression in read.SelectMany(SemanticExpressionWalk.All))
                {
                    if (SemanticDefinitions.StructurallyEqual(expression, container)
                        || shared && expression is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None }
                            or SemanticExpression.NewObject
                            or SemanticExpression.Await
                            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or "load.unknown" or "load.compound" }
                        || !local && expression is SemanticExpression.Field { Key: var key } && key == first)
                    {
                        return false;
                    }
                }
            }

            static SemanticExpression? Root(SemanticExpression.Field field)
            {
                SemanticExpression? current = field;
                while (current is SemanticExpression.Field { Receiver: var receiver })
                {
                    current = receiver;
                }

                return current;
            }
        }

        public IReadOnlyList<SemanticStatement>? Slice(SemanticStatement.StoreIntrinsic store, SemanticBlock block, int index, SemanticExpression? landed = null)
        {
            _evaluator.Use = (block.Id, index);
            _evaluator.Statement = store;
            _slicer.Position = new SlicePosition(block, index, _sites, _evaluator, _facts);
            try
            {
                return SlicedStore(store, _evaluator, _slicer, out _, computedLanesOnly: true, landed: landed);
            }
            finally
            {
                _slicer.Fired.Clear();
                _evaluator.Use = null;
                _evaluator.Statement = null;
            }
        }

        /// <summary>
        /// 整条写按目标叶子重切，哪种来源都行（值类型值的叶子、从源结构体读出的一段、字面量、逐 lane 的向量）：字段写折叠收出来的赋值
        /// 没写满这条写盖住的叶子时拿它顶替。要在读的地方另记一份的那种（切出来的值引用读处的快照）这里接不进去，不算切开。
        /// </summary>
        public IReadOnlyList<SemanticStatement>? Whole(SemanticStatement.StoreIntrinsic store, SemanticBlock block, int index) =>
            Whole(store, block, index, landed: null, out _, out _);

        public IReadOnlyList<SemanticStatement>? Whole(
            SemanticStatement.StoreIntrinsic store,
            SemanticBlock block,
            int index,
            SemanticExpression? landed,
            out bool allZero,
            out int resolvedWidth,
            long? landedOffset = null)
        {
            allZero = false;
            resolvedWidth = 0;
            _evaluator.Use = (block.Id, index);
            _evaluator.Statement = store;
            _slicer.Position = new SlicePosition(block, index, _sites, _evaluator, _facts);
            try
            {
                var sliced = SlicedStore(store, _evaluator, _slicer, out _, out allZero, out resolvedWidth, landed: landed, landedOffset: landedOffset);
                if (_slicer.Snapshots.Count == 0)
                {
                    return sliced;
                }

                _slicer.Snapshots.Clear();
                return null;
            }
            finally
            {
                _slicer.Fired.Clear();
                _evaluator.Use = null;
                _evaluator.Statement = null;
            }
        }
    }

    /// <summary>目标容器里的一个叶子字段：从容器起的字段链、起点（容器坐标）、宽度。</summary>
    private sealed record SliceLeaf(IReadOnlyList<InstanceFieldBinding> Path, long Offset, int Width, TypeConstraint Type);

    /// <summary>正在切的那条宽写在哪：块、下标，以及写一次的局部各自的定义处（看「刚读进来就原样写走」用）。</summary>
    private sealed record SlicePosition(
        SemanticBlock Block,
        int Index,
        IReadOnlyDictionary<int, (int Block, int Index)> Sites,
        AddressEvaluator Evaluator,
        AccessPathFacts Facts);

    /// <summary>切出来的一段：值；是某颗值类型源 <see cref="Root"/> 上的字段链 <see cref="Path"/> 时一并记下（并回整颗赋值用）。</summary>
    private sealed record LaneSlice(SemanticExpression Value, SemanticExpression? Root, IReadOnlyList<InstanceFieldBinding>? Path);

    private sealed class LaneSlicer(
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        TypeKey context,
        Func<int, SemanticExpression?> definition)
    {
        private const int MaxNesting = 6;

        /// <summary>镜像的只读段：常量池上的读（`ldr q` / `ldr d` 字面量）按段里的字节当常量。没有时不认。</summary>
        public IConstantMemoryReader? Memory { get; init; }

        /// <summary>AAPCS64 入栈实参区布局（>8 槽或大值类型按栈传参）。</summary>
        public IncomingStackArgumentFolding.IncomingStackLayout? IncomingStack { get; init; }

        private readonly Dictionary<(TypeKey Owner, string Name), long?> _offsets = [];

        /// <summary>这一条宽写用到的规则（诊断输出用）。</summary>
        public HashSet<string> Fired { get; } = [];

        public SlicePosition? Position { get; set; }

        public AccessPathResolver Resolver => resolver;

        public IInstanceFieldLookup Lookup => lookup;

        public TypeKey Context => context;

        public SemanticExpression DerefLocal(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 6 && current is SemanticExpression.Local local && definition(local.Id) is { } next; depth++)
            {
                current = next;
            }

            return current;
        }

        private TypeKey? StaticStorageOwner(SemanticExpression baseValue)
        {
            if (Analysis.Origins.OriginScope.KindOf(baseValue) is { Runtime: Analysis.Origins.RuntimeKind.StaticStorage, Subject: { } fromOrigin })
            {
                return fromOrigin;
            }

            return resolver.TrySemanticStaticStorageOwner(baseValue);
        }

        /// <summary>
        /// 宽写落进的容器、它的类型与区间起点（容器坐标）。没有下标项时是基址本身（<see cref="SpanContainer"/>）；
        /// 一维值类型数组按元素宽拆出下标，容器是那个元素，区间必须整段落在一个元素里。
        /// </summary>
        public (SemanticExpression Container, TypeKey Owner, long Start)? Container(LinearAddress at, int width, EvidenceSet evidence, bool allowStubClass = false)
        {
            if (SpanContainer(at, resolver) is var (container, owner))
            {
                Fired.Add("container:base");
                return (container, owner, at.Offset);
            }

            // 最小桩 lookup 对值类型/引用类未实现 IsValueType 时：
            // 1) ManagedValue / ManagedByRef 约束本身即说明是值类型；
            // 2) 非数组、非开放类型形参且起点命中已声明实例字段的 ManagedReference。
            if (allowStubClass && at is { Base: { } stubBase, Terms.Length: 0 } && !ManagedArrayType.IsArray(stubBase.Type))
            {
                if (stubBase.Type is TypeConstraint.ManagedValue { Type: { } mvKey }
                    && lookup.IsValueType(mvKey, context) is not false)
                {
                    Fired.Add("container:base");
                    return (stubBase, mvKey, at.Offset);
                }

                if (stubBase.Type is TypeConstraint.ManagedByRef { Type: { } byRefKey }
                    && lookup.IsValueType(byRefKey, context) is not false)
                {
                    Fired.Add("container:base");
                    return (stubBase, byRefKey, at.Offset);
                }

                if (stubBase.Type is TypeConstraint.ManagedReference { Type: { } stubKey }
                    && !ArrayAddressing.IsOpenTypeParameter(stubBase.Type)
                    && stubKey.FullName != "System.String"
                    && lookup.IsValueType(stubKey, context) is null
                    && (lookup.FindInstanceField(stubKey, at.Offset, context) is not null
                        || lookup.FindEnclosingValueField(stubKey, at.Offset, out _, context) is not null))
                {
                    Fired.Add("container:base");
                    return (stubBase, stubKey, at.Offset);
                }
            }

            if (at.Base is not { } array
                || !ManagedArrayType.IsArray(array.Type)
                || resolver.ElementLayout(array.Type) is not var (element, stride)
                || at.Terms.Length > 1
                || at.Terms.Length == 1 && at.Terms[0].Scale != stride)
            {
                return null;
            }

            var whole = Math.DivRem(at.Offset - ManagedArrayType.VectorOffset, stride, out var remainder);
            if (remainder < 0)
            {
                whole -= 1;
                remainder += stride;
            }

            if (remainder + width > stride)
            {
                return null;
            }

            SemanticExpression index;
            if (at.Terms.Length == 0)
            {
                if (whole < 0)
                {
                    return null;
                }

                index = new SemanticExpression.Constant((int)whole, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
            }
            else
            {
                var term = at.Terms[0].Index;
                index = whole == 0
                    ? term
                    : new SemanticExpression.Binary(
                        whole > 0 ? "+" : "-",
                        term,
                        new SemanticExpression.Constant(Math.Abs(whole), term.Type, evidence),
                        term.Type,
                        evidence);
            }

            var item = new SemanticExpression.ArrayElement(array, index, new TypeConstraint.ManagedValue(element, evidence), evidence);
            Fired.Add("container:element");
            return (item, element, remainder);
        }

        /// <summary>
        /// 宽写按容器切成的几段：每段 (容器, 类型, 容器里的起点, 这段在整条写里的字节偏移, 宽度)。一维值类型数组上跨了元素边界的写
        /// （clang 把相邻元素的常量初始化并成一次 <c>stur q1, [arr, #0x2c]</c>，从元素中间写到下一个元素）按元素切成几段，各段的容器是那个元素；
        /// 不跨时就是 <see cref="Container"/> 那一段。认不出容器时为 null。
        /// </summary>
        public List<(SemanticExpression Container, TypeKey Owner, long Start, long Skip, int Width, bool IsStatic)>? Segments(LinearAddress at, int width, EvidenceSet evidence, bool allowStubClass = false)
        {
            if (at is { Base: { } staticBase, Terms.Length: 0 }
                && StaticStorageOwner(staticBase) is { } staticOwner)
            {
                Fired.Add("container:static");
                return [(staticBase, staticOwner, at.Offset, 0, width, true)];
            }

            if (Container(at, width, evidence, allowStubClass) is var (single, singleOwner, singleStart))
            {
                return [(single, singleOwner, singleStart, 0, width, false)];
            }

            if (ScalarElementSegments(at, width, evidence) is { } scalars)
            {
                return [.. scalars.Select(s => (s.Container, s.Owner, s.Start, s.Skip, s.Width, false))];
            }

            if (at.Base is not { } array
                || !ManagedArrayType.IsArray(array.Type)
                || resolver.ElementLayout(array.Type) is not var (_, stride)
                || stride <= 0)
            {
                return null;
            }

            var segments = new List<(SemanticExpression Container, TypeKey Owner, long Start, long Skip, int Width, bool IsStatic)>();
            for (var skip = 0L; skip < width;)
            {
                var here = at with { Offset = unchecked(at.Offset + skip) };
                var within = ((here.Offset - ManagedArrayType.VectorOffset) % stride + stride) % stride;
                var piece = (int)Math.Min(width - skip, stride - within);
                if (Container(here, piece, evidence) is not var (container, owner, start))
                {
                    return null;
                }

                segments.Add((container, owner, start, skip, piece, false));
                skip += piece;
            }

            Fired.Add("container:elements");
            return segments;
        }

        /// <summary>
        /// 元素是标量（数值、bool、char、枚举、引用）的一维数组上、比一个元素宽的写：从元素边界起、整数个元素（`movi v0.2s, #2; stur d0, [arr, #0x24]`
        /// 是 `arr[1] = 2; arr[2] = 2;`）。每个元素自成一段，容器就是那个元素（没有字段可下钻，叶子是它自己，见 <see cref="IsScalarContainer"/>）。
        /// 下标项只认步长正好是元素宽的那一项。不是这种写时为 null。
        /// </summary>
        private List<(SemanticExpression Container, TypeKey Owner, long Start, long Skip, int Width)>? ScalarElementSegments(LinearAddress at, int width, EvidenceSet evidence)
        {
            if (at.Base is not { } array
                || !ManagedArrayType.IsSingleDimensional(array.Type)
                || !ManagedArrayType.TryElement(array.Type, out var element)
                || ScalarBytes(ArrayAddressing.RefineValueElement(element, lookup, context)) is not { } stride
                || width <= stride
                || width % stride != 0
                || at.Terms.Length > 1
                || at.Terms.Length == 1 && at.Terms[0].Scale != stride
                || (at.Offset - ManagedArrayType.VectorOffset) is var bytes && (bytes < 0 && at.Terms.Length == 0 || bytes % stride != 0))
            {
                return null;
            }

            var first = (at.Offset - ManagedArrayType.VectorOffset) / stride;
            var segments = new List<(SemanticExpression Container, TypeKey Owner, long Start, long Skip, int Width)>(width / stride);
            for (var skip = 0; skip < width; skip += stride)
            {
                var whole = first + skip / stride;
                SemanticExpression index = at.Terms.Length == 0
                    ? new SemanticExpression.Constant((int)whole, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)
                    : whole == 0
                        ? at.Terms[0].Index
                        : new SemanticExpression.Binary(
                            whole > 0 ? "+" : "-",
                            at.Terms[0].Index,
                            new SemanticExpression.Constant(Math.Abs(whole), at.Terms[0].Index.Type, evidence),
                            at.Terms[0].Index.Type,
                            evidence);
                segments.Add((new SemanticExpression.ArrayElement(array, index, element, evidence), default, 0, skip, stride));
            }

            Fired.Add("container:scalar-elements");
            return segments;
        }

        /// <summary>标量元素的字节数（引用、指针按 64 位）；值类型元素为 null。</summary>
        private static int? ScalarBytes(TypeConstraint element) =>
            element switch
            {
                TypeConstraint.Integer { Width: 1 } => 1,
                TypeConstraint.Integer { Width: var bits and (8 or 16 or 32 or 64) } => bits / 8,
                TypeConstraint.Float { Width: var bits and (32 or 64) } => bits / 8,
                TypeConstraint.Enum { Underlying.Width: var bits and (8 or 16 or 32 or 64) } => bits / 8,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                _ => null
            };

        /// <summary>
        /// 标量数组的一个元素当容器（<see cref="ScalarElementSegments"/>）：它自己就是唯一的叶子。值类型元素常被定成引用形（<c>ref Vector3</c>），
        /// 按 metadata 认回值类型，不算标量（以前算成 8 字节的引用元素，actor-controller IcoSphere 的 16 字节常量写按 8 字节一段切到了别的元素上）。
        /// </summary>
        public bool IsScalarContainer(SemanticExpression container) =>
            container is SemanticExpression.ArrayElement { Type: not TypeConstraint.ManagedValue } element
            && ScalarBytes(ArrayAddressing.RefineValueElement(element.Type, lookup, context)) is not null;

        /// <summary>区间里的叶子：静态存储区、标量容器（它自己）、或值类型/对象容器区间里的叶子字段。</summary>
        public List<SliceLeaf>? LeavesOf(SemanticExpression container, TypeKey owner, long start, int width, bool isStatic = false)
        {
            if (isStatic)
            {
                return resolver.StaticPiecesInSpan(owner, start, width) is { Count: > 0 } staticPieces
                    ? [.. staticPieces.Select(piece => new SliceLeaf(piece.Path, piece.Offset, piece.Width, piece.Path[^1].Type))]
                    : null;
            }

            return IsScalarContainer(container)
                ? start == 0 && ScalarBytes(container.Type) == width ? [new SliceLeaf([], 0, width, container.Type)] : null
                : Leaves(owner, start, width);
        }

        /// <summary>常数或只读段字节像里未被任何叶子覆盖的填充字节必须全为 0（防错位常数静默丢掉非零位）。</summary>
        public bool CheckConstantPadding(
            SemanticExpression[] values,
            int lane,
            long origin,
            long start,
            int segmentWidth,
            List<SliceLeaf> leaves)
        {
            var covered = new bool[segmentWidth];
            foreach (var leaf in leaves)
            {
                var from = (int)Math.Max(0, leaf.Offset - start);
                var to = (int)Math.Min(segmentWidth, leaf.Offset + leaf.Width - start);
                for (var i = from; i < to; i++)
                {
                    covered[i] = true;
                }
            }

            var hasGap = false;
            for (var i = 0; i < segmentWidth; i++)
            {
                if (!covered[i])
                {
                    hasGap = true;
                    break;
                }
            }

            if (!hasGap)
            {
                return true;
            }

            for (var i = 0; i < segmentWidth; i++)
            {
                if (covered[i])
                {
                    continue;
                }

                var rel = (start + i) - origin;
                var laneIdx = (int)(rel / lane);
                var within = (int)(rel % lane);
                var v = DerefLocal(values[laneIdx]);
                if (ReadOnlyImage(v) is { } ro)
                {
                    if (within >= ro.Length || ro[within] != 0)
                    {
                        return false;
                    }
                }
                else if (ValueImageDecoding.TryImage(v, out var img, out var imgLen))
                {
                    // ARM64 写入 32 位 W/S 或 64 位 D 寄存器时架构级零扩展高位字节；常量以 8/16 字节 lane 写出时，[imgLen, lane) 全为 0。
                    var effectiveLen = v is SemanticExpression.Constant && imgLen is 4 or 8 && lane is 8 or 16 && imgLen <= lane
                        ? lane
                        : imgLen;
                    if (within >= effectiveLen || (within < imgLen && img[within] != 0))
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        /// <summary>区间里的叶子字段（<see cref="AccessPathResolver.PiecesInSpan"/>），带上各自的起点与宽度。</summary>
        public List<SliceLeaf>? Leaves(TypeKey owner, long start, int width)
        {
            if (resolver.PiecesInSpan(owner, start, width) is not { } pieces)
            {
                return null;
            }

            var leaves = new List<SliceLeaf>(pieces.Count);
            foreach (var piece in pieces)
            {
                if (piece.Width <= 0)
                {
                    return null;
                }

                leaves.Add(new SliceLeaf(piece.Path, piece.Offset, piece.Width, piece.Path[^1].Type));
            }

            return leaves;
        }

        /// <summary>
        /// 跨 lane 的整颗值类型叶子（<c>stp x0, x1</c> 写一个 16 字节结构体字段：前 8 字节在 x0、后 8 字节在 x1）拆成它的叶子，
        /// 直到每个叶子都落在一条 lane 里；标量跨 lane 就是拆不开（返回 null）。
        /// </summary>
        public List<SliceLeaf>? WithinLanes(List<SliceLeaf> leaves, long start, int lane)
        {
            var result = new List<SliceLeaf>(leaves.Count);
            var pending = new Stack<SliceLeaf>(Enumerable.Reverse(leaves));
            while (pending.TryPop(out var leaf))
            {
                if ((leaf.Offset - start) % lane + leaf.Width <= lane)
                {
                    result.Add(leaf);
                    continue;
                }

                if (Inside(leaf) is not { } inside)
                {
                    return null;
                }

                Fired.Add("split");
                for (var index = inside.Count - 1; index >= 0; index--)
                {
                    pending.Push(inside[index]);
                }
            }

            return result;
        }

        /// <summary>
        /// 值类型叶子拆成它自己的叶子（字段链、起点接在它后面）。标量、嵌套太深、量不出布局的拆不了；枚举是标量，不往它的 <c>value__</c> 里走。
        /// </summary>
        public List<SliceLeaf>? Inside(SliceLeaf leaf) =>
            leaf.Path.Count <= MaxNesting
            && leaf.Type is TypeConstraint.ManagedValue { Type: var inner }
            && !(lookup.ValueTypeInstanceFields(inner, context) is { } layout && ValueImageDecoding.IsEnumLayout(layout))
            && Leaves(inner, 0, leaf.Width) is { Count: > 0 } inside
                ? [.. inside.Select(piece => piece with { Path = [.. leaf.Path, .. piece.Path], Offset = leaf.Offset + piece.Offset })]
                : null;

        /// <summary>常量地址上、整段落在只读段里的一次读（宽度按指令，`load.compound` 没记宽度时是一颗 q 寄存器）读出来的字节；不是这种读为 null。</summary>
        private byte[]? ReadOnlyImage(SemanticExpression value)
        {
            if (Memory is not { } memory
                || value is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: { Length: 1 or 2 } parts } read
                || !AccessPathFacts.TryInteger(parts[0], out var page)
                || parts.Length == 2 && !AccessPathFacts.TryInteger(parts[1], out _))
            {
                return null;
            }

            var width = read.AccessWidth > 0 ? read.AccessWidth : read.Name == "load.compound" ? 16 : 0;
            if (width is not (4 or 8 or 16))
            {
                return null;
            }

            var address = unchecked((ulong)page + (ulong)(parts.Length == 2 && AccessPathFacts.TryInteger(parts[1], out var displacement) ? displacement : 0L));
            return memory.IsReadOnly(address, width) && memory.TryRead(address, width, out var bytes) && bytes.Length >= width
                ? bytes[..width]
                : null;
        }

        /// <summary>lane 值 <paramref name="value"/> 在 lane 内偏移 <paramref name="within"/> 处、正好是 <paramref name="leaf"/> 那么宽的一段。</summary>
        public LaneSlice? Slice(SemanticExpression value, long within, SliceLeaf leaf, int laneWidth, EvidenceSet evidence)
        {
            // 整数寄存器里按位拼出来的值（`bfi x8, x11, #32, #32` 把两颗 4 字节结构体拼成一次 8 字节写、`(a & 0xFFFFFFFF) | (b << 32)`）：
            // 先按位运算的语义找出这几个字节来自哪颗值的哪几个字节，再照常切那颗值。
            if (BitPieces.Locate(value, within, leaf.Width) is { } piece && !ReferenceEquals(piece.Source, value))
            {
                Fired.Add("bits");
                if (piece.Source is null)
                {
                    return Literal(leaf, new byte[leaf.Width], evidence) is { } cleared ? new LaneSlice(cleared, null, null) : null;
                }

                value = piece.Source;
                within = piece.Within;
            }

            // 两颗值之间的选择（csel / ssa.select，含经单定义局部暂存的选择）：这一段就是在两臂的这一段里选。条件式要在每个叶子的赋值里各算一次，
            // 只认不读内存、不带调用的条件（局部 / 形参 / 常量上的运算）——前一个叶子写完之后它的值不会变。
            if (DerefLocal(value) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var taken, var other] } chosen
                && SemanticExpressionWalk.All(condition).All(node => node is SemanticExpression.Local { Type: not TypeConstraint.ManagedValue }
                    or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedValue }
                    or SemanticExpression.Constant
                    or SemanticExpression.Unary
                    or SemanticExpression.Binary))
            {
                if (Slice(taken, within, leaf, laneWidth, evidence) is { } first && Slice(other, within, leaf, laneWidth, evidence) is { } second)
                {
                    Fired.Add("select");
                    return new LaneSlice(chosen with { Arguments = [condition, first.Value, second.Value], Type = leaf.Type }, null, null);
                }

                return null;
            }

            for (var depth = 0; depth < 5; depth++)
            {
                // ARM64 EXT：ext Vd.16B, Vn.16B, Vm.16B, #shift（字节 [0, W-shift) 来自 Vn[shift..W)，[W-shift, W) 来自 Vm[0..shift)）。
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext", Arguments: [var extLow, var extHigh, var extShiftExpr] }
                    && AccessPathFacts.TryInteger(extShiftExpr, out var extShift)
                    && extShift > 0
                    && extShift < laneWidth)
                {
                    Fired.Add("ext");
                    if (within + leaf.Width <= laneWidth - extShift)
                    {
                        value = extLow;
                        within += extShift;
                        continue;
                    }

                    if (within >= laneWidth - extShift)
                    {
                        value = extHigh;
                        within -= laneWidth - extShift;
                        continue;
                    }

                    return null;
                }

                if (IsZeroValue(value) || value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
                {
                    Fired.Add("zero");
                    if (leaf.Type is TypeConstraint.ManagedValue { Type: var zeroStruct }
                        && !(lookup.ValueTypeInstanceFields(zeroStruct, context) is { } zeroLayout && ValueImageDecoding.IsEnumLayout(zeroLayout)))
                    {
                        return new LaneSlice(TypedZero(leaf.Type, evidence), null, null);
                    }

                    return Literal(leaf, new byte[leaf.Width], evidence) is { } zero ? new LaneSlice(zero, null, null) : null;
                }

                // 只读段上的一次读：常量池里的字节就是字面量（16 字节的 `ldr q` 一次装四个 float，IR 里没有别的写法）。
                if (ReadOnlyImage(value) is { } rodata)
                {
                    Fired.Add("constant");
                    return within + leaf.Width <= rodata.Length
                        && Literal(leaf, rodata.AsSpan((int)within, leaf.Width), evidence) is { } literal
                            ? new LaneSlice(literal, null, null)
                            : null;
                }

                // 未附带 ELF 镜像时（如隔离单元测试），常量池读按字节偏移拆成窄读 `load.unknown(page, disp + within)` 交给后续 ConstantPoolFolding。
                if (Memory is null && ShiftRodataLoad(value, within, leaf, evidence) is { } shiftedRodata)
                {
                    Fired.Add("rodata-shift");
                    return new LaneSlice(shiftedRodata, null, null);
                }

                // 常量的字节像（ARM64 写入 32 位 W/S 或 64 位 D 寄存器时架构级零扩展高位字节；常量以 8/16 字节 lane 写出时，[imageBytes, laneWidth) 全为 0）。
                if (ValueImageDecoding.TryImage(value, out var image, out var imageBytes))
                {
                    var effectiveBytes = value is SemanticExpression.Constant && imageBytes is 4 or 8 && laneWidth is 8 or 16 && imageBytes <= laneWidth
                        ? laneWidth
                        : imageBytes;
                    if (within + leaf.Width <= effectiveBytes)
                    {
                        ReadOnlySpan<byte> sliceBytes;
                        if (within + leaf.Width <= image.Length)
                        {
                            sliceBytes = image.AsSpan((int)within, leaf.Width);
                        }
                        else
                        {
                            var padded = new byte[effectiveBytes];
                            image.AsSpan(0, Math.Min(image.Length, effectiveBytes)).CopyTo(padded);
                            sliceBytes = padded.AsSpan((int)within, leaf.Width);
                        }

                        Fired.Add("constant");
                        return Literal(leaf, sliceBytes, evidence) is { } constant
                            ? new LaneSlice(constant, null, null)
                            : null;
                    }

                    return null;
                }

                // 静态宽读字段（`ldr d0, [statics, #off]`）：在声明类的静态布局里按 WideAccessEvidence.Offset + within 切片。
                if (value is SemanticExpression.Field { IsStatic: true } staticWide
                    && WideAccessEvidence.Read(staticWide.Evidence) is { Width: var staticReadWidth, Offset: var staticReadOffset }
                    && within + leaf.Width <= staticReadWidth
                    && SliceStaticSource(staticWide.Key.DeclaringType, staticReadOffset + within, leaf, evidence) is { } staticPiece)
                {
                    Fired.Add("static-wide");
                    return staticPiece;
                }

                // AAPCS64 入栈实参区宽读（`load.unknown/load.compound(entry_sp + off)`）。
                if (IncomingStack is { } incoming
                    && value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } stackLoad
                    && SliceIncomingStack(stackLoad, incoming, within, leaf, evidence) is { } stackPiece)
                {
                    Fired.Add("incoming-stack");
                    return stackPiece;
                }

                // 值类型的值：寄存器里是它从头起的这几个字节（但 insert.compound_part / lane_splat / ext 是多 lane 向量，不能在 within==0 直接当宿主整值返回）。
                if (value.Type is TypeConstraint.ManagedValue { Type: var valueType }
                    && value is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" or "arm64.ext" }
                    && resolver.ValueSize(valueType) is { } size
                    && within + leaf.Width <= size)
                {
                    Fired.Add("value");
                    return SubPath(valueType, within, leaf) is { } path
                        ? new LaneSlice(Chain(value, path, evidence), value, path)
                        : null;
                }

                // 唯一定义是一次带读宽证据（WideAccessEvidence）的宽字段读的局部（如 `ldp q1, q0, [src, #16]` 的 16 字节读，起点既可能是
                // 12 字节值类型 `normal` 后紧跟 `size`，也可能是标量 `_version` / `_current.value` 后紧跟后续兄弟字段）：
                // 只要偏移仍在物理读宽 `readWidth` 以内，该字节段就来自源在读的那一刻从起点字段往后的连续内存，按叶子在读处做快照。
                if (value is SemanticExpression.Local wideValue
                    && definition(wideValue.Id) is SemanticExpression.Field { IsStatic: false, Evidence: var readEvidence }
                    && WideAccessEvidence.Read(readEvidence)?.Width is int readWidth
                    && within + leaf.Width <= readWidth
                    && WideFieldRead(wideValue) is var (wideValueSource, wideValueOwner, wideValueStart))
                {
                    Fired.Add("wide-value");
                    return SubPath(wideValueOwner, wideValueStart + within, leaf) is { } path
                        ? new LaneSlice(Snapshot(wideValue, Chain(wideValueSource, path, evidence), leaf.Type, evidence), null, null)
                        : null;
                }

                // 比 lane 窄的字段读：寄存器里是源从这个字段起的一段（ldp q0, q1, [src] 整段搬）。
                // 内联取值器折回的属性读（`p.get_type()`，后备字段就是 `p.type`）同样是那个字段。
                // 当 within > 0 时，必须有宽读证据（WideAccessEvidence）证明该字段读物理上覆盖 [0, within + leaf.Width)，
                // 绝不可将普通 4 字节标量字段读（无 WideAccessEvidence）误扩成相邻字段拷贝！
                if ((value is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var fieldName }
                        || value is SemanticExpression.Call { Arguments.Length: 0, Receiver: { } getterReceiver, Method: { } getter }
                            && BackingFieldName(getterReceiver.Type, getter) is { } backing
                            && (receiver = getterReceiver) is not null
                            && (fieldName = backing) is not null)
                    && (within == 0
                        || (WideAccessEvidence.Read(value.Evidence) is { Width: var fieldReadWidth } && within + leaf.Width <= fieldReadWidth))
                    && OwnerOf(receiver.Type) is { } sourceOwner
                    && (WideAccessEvidence.Read(value.Evidence)?.Offset is >= 0 and var evOff ? evOff : OffsetOf(sourceOwner, fieldName)) is { } fieldStart)
                {
                    Fired.Add("field-tail");
                    var curReceiver = receiver;
                    var curOwner = sourceOwner;
                    var curStart = fieldStart + within;
                    for (var climb = 0; climb < 6; climb++)
                    {
                        if (SubPath(curOwner, curStart, leaf) is { } path)
                        {
                            return new LaneSlice(Chain(curReceiver, path, evidence), curReceiver, path);
                        }

                        if (curReceiver is not SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue, Receiver: { } parentReceiver, Key.Name: var parentName }
                            || OwnerOf(parentReceiver.Type) is not { } parentOwner
                            || OffsetOf(parentOwner, parentName) is not { } parentOffset)
                        {
                            break;
                        }

                        curReceiver = parentReceiver;
                        curOwner = parentOwner;
                        curStart += parentOffset;
                    }

                    return null;
                }

                // 内联宽内存读（`load.compound(src, disp)` / `load.unknown(src, disp)`）：
                // 若源类型在该偏移有对应字段则直出源字段链；否则（源未建字段表的 load.compound 宽读）按字节偏移切为窄读 load.unknown(src, disp + within)。
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: [var loadBase, .. var loadRest] } inlineLoad
                    && (inlineLoad.AccessWidth == 0 || within + leaf.Width <= inlineLoad.AccessWidth)
                    && (loadRest.Length == 0 || loadRest.Length == 1 && AccessPathFacts.TryInteger(loadRest[0], out _)))
                {
                    var loadDisp = loadRest.Length == 1 && AccessPathFacts.TryInteger(loadRest[0], out var d) ? d : 0L;
                    var resolvedBase = DerefLocal(loadBase);
                    if (OwnerOf(resolvedBase.Type) is { } loadOwner
                        && SubPath(loadOwner, loadDisp + within, leaf) is { } inlinePath)
                    {
                        Fired.Add("memory-inline");
                        return new LaneSlice(Chain(resolvedBase, inlinePath, evidence), resolvedBase, inlinePath);
                    }

                    if (inlineLoad.Name == "load.compound"
                        && (inlineLoad.AccessWidth > 0 ? within + leaf.Width <= inlineLoad.AccessWidth : within + leaf.Width <= 16)
                        && Inside(leaf) is null)
                    {
                        Fired.Add("memory-shift");
                        var shifted = inlineLoad with
                        {
                            Name = "load.unknown",
                            Arguments = [loadBase, new SemanticExpression.Constant(unchecked(loadDisp + within), loadRest.Length == 1 ? loadRest[0].Type : new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)],
                            Type = leaf.Type,
                            AccessWidth = leaf.Width
                        };
                        return new LaneSlice(shifted, null, null);
                    }
                }

                // 8B 打包对 `load.compound_part(new Vector2(a, b), 0)` 必须先于 scalar（within == 0）解开，
                // 否则 NewObject 若错标为 4B Float 会被 scalar 直接返回整个构造器而不是对应分量。
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pairObjExpr, var pairObjIdx] }
                    && AccessPathFacts.TryInteger(pairObjIdx, out var pairObjZero)
                    && pairObjZero == 0
                    && laneWidth == 8
                    && leaf.Width == 4
                    && within is 0 or 4
                    && DerefLocal(pairObjExpr) is SemanticExpression.NewObject { Arguments.Length: 2, Members.IsDefault: true } pairObjNew
                    && pairObjNew.Arguments[(int)(within / 4)] is var pairPartArg
                    && resolver.SlotWidth(pairPartArg.Type) == 4
                    && Interchangeable(pairPartArg.Type, leaf.Type))
                {
                    Fired.Add("pair-ctor");
                    return new LaneSlice(Retarget(pairPartArg, leaf.Type), null, null);
                }

                if (within == 0
                    && value is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" or "arm64.ext" }
                    && resolver.SlotWidth(value.Type) == leaf.Width
                    && Interchangeable(value.Type, leaf.Type))
                {
                    Fired.Add("scalar");
                    return new LaneSlice(Retarget(value, leaf.Type), null, null);
                }

                // SIMD 寄存器里逐 lane 拼 / 算出来的值（`fsub v.4s` 的四条差、`mov v.s[1]` 的插入链）：叶子正好是其中一条 lane。
                if (VectorLane(value, within, leaf, laneWidth, evidence) is { } laneValue)
                {
                    Fired.Add("vector-lane");
                    return new LaneSlice(laneValue, null, null);
                }

                // 64 位 GPR 按位拼装（`lo | (hi << 32)` 等，含经单定义局部暂存的拼装值）：
                // 按无重叠字节区间拆分后精确切出落在 [within, within + leaf.Width) 的唯一成员。
                if (DerefLocal(value) is SemanticExpression.Binary { Operator: "|" } packedOr
                    && TrySliceBitPackedOr(packedOr, within, leaf, evidence) is { } packedPiece)
                {
                    Fired.Add("bit-or");
                    return new LaneSlice(packedPiece, null, null);
                }

                // 成对宽读 `load.compound_part(load.compound(holder, at), idx)` 或 8B 对值 `load.compound_part(new Vector2(a, b), 0)`：
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pairInner, var pairIdxExpr] } pairPart
                    && AccessPathFacts.TryInteger(pairIdxExpr, out var pairIdx)
                    && pairIdx >= 0)
                {
                    var derefPair = DerefLocal(pairInner);
                    if (derefPair is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var pairHolder, var pairAtExpr] }
                        && AccessPathFacts.TryInteger(pairAtExpr, out var pairAt)
                        && OwnerOf(pairHolder.Type) is { } pairHolderOwner
                        && SubPath(pairHolderOwner, pairAt + pairIdx * laneWidth + within, leaf) is { } pairPath)
                    {
                        Fired.Add("pair-load");
                        return new LaneSlice(Chain(pairHolder, pairPath, evidence), pairHolder, pairPath);
                    }

                    // 64 位 GPR 传递的 ≤16 字节非 HFA 结构体（`load.compound_part(val:ManagedValue, 0|1)`，`Type = i64`）：
                    if (pairPart.Type is TypeConstraint.Integer { Width: 64 }
                        && pairIdx is 0 or 1
                        && derefPair is not SemanticExpression.RuntimeIntrinsic
                        && derefPair.Type is TypeConstraint.ManagedValue { Type: var gprOwner }
                        && resolver.ValueSize(gprOwner) is > 0 and var gprSize
                        && pairIdx * 8 + within + leaf.Width <= gprSize)
                    {
                        Fired.Add("gpr-lane");
                        value = derefPair;
                        within += pairIdx * 8;
                        continue;
                    }
                }

                // 一次宽读的第 k 路（`ldp q1, q0, [elem]` 里 q0 的高 8 字节）：源从这次读的起点 + 8k 起的一段。
                // 读和这次写之间可能隔着调用，所以在读的地方就按叶子读出来（寄存器里是那一刻的快照）。
                if (value is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local wide, var part]
                    } lanePart
                    && AccessPathFacts.TryInteger(part, out var partIndex)
                    && partIndex > 0
                    && (lanePart.AccessWidth > 0 ? lanePart.AccessWidth : resolver.SlotWidth(lanePart.Type)) is > 0 and var step
                    && WideFieldRead(wide) is var (wideSource, wideOwner, wideStart))
                {
                    Fired.Add("wide-lane");
                    return SubPath(wideOwner, wideStart + partIndex * step + within, leaf) is { } path
                        ? new LaneSlice(Snapshot(wide, Chain(wideSource, path, evidence), leaf.Type, evidence), null, null)
                        : null;
                }

                // 值类型值的第 k 格 lane 读（`load.compound_part(ray, 4)`：从 Ray 第 16 字节起读走 8 字节）：
                // 源就是那颗值，偏移加上 k × 格宽（ldp 只会产生 lane 0 / 1，按 AccessWidth 步进；lane >= 2 来自按 4 字节编号的帧槽切片）。
                if (value is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var laneOwner } } laneSource, var laneIndexExpr]
                    } valueLanePart
                    && AccessPathFacts.TryInteger(laneIndexExpr, out var valueLaneIndex)
                    && valueLaneIndex >= 0
                    && resolver.ValueSize(laneOwner) is { } ownerSize)
                {
                    var widthStep = valueLanePart.AccessWidth > 0 ? valueLanePart.AccessWidth : 4;
                    long laneStart;
                    if (valueLaneIndex * widthStep + within + leaf.Width <= ownerSize)
                    {
                        laneStart = valueLaneIndex * widthStep;
                    }
                    else if (valueLaneIndex >= 2 && valueLaneIndex * 4 + within + leaf.Width <= ownerSize)
                    {
                        laneStart = valueLaneIndex * 4;
                    }
                    else
                    {
                        laneStart = -1;
                    }

                    if (laneStart >= 0)
                    {
                        Fired.Add("value-lane");
                        value = laneSource;
                        within += laneStart;
                        continue;
                    }
                }

                // 两寄存器值类型（x0:x1）的第二个寄存器：那颗值从第 8 字节起的一段。
                if (value is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.register_lane",
                        Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var pairType } } pair, var laneArgument]
                    }
                    && AccessPathFacts.TryInteger(laneArgument, out var laneIndex)
                    && laneIndex is > 0 and < 2
                    && resolver.ValueSize(pairType) is > 8 and <= 16)
                {
                    Fired.Add("pair");
                    value = pair;
                    within += laneIndex * 8;
                    continue;
                }

                // 同一块里紧挨在前、读进来就原样写走的宽读（`ldp q0, q1, [src]` / `stp q0, q1, [dst]`，结构体按块拷贝）：
                // 两处之间没有内存写、没有调用，写的时候源对象从读的位移起的字节还是那几个，按源的字段逐叶子取。
                if (value is SemanticExpression.Local held && MemorySource(held) is var (memory, memoryOwner, memoryStart))
                {
                    Fired.Add("memory");
                    return SubPath(memoryOwner, memoryStart + within, leaf) is { } path
                        ? new LaneSlice(Chain(memory, path, evidence), memory, path)
                        : null;
                }

                // 局部只看穿到常量、纯 lane 切片、纯寄存器重排（arm64.ext）或不可变入栈实参读：
                if (value is SemanticExpression.Local laneLocal
                    && definition(laneLocal.Id) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [SemanticExpression.Local sourceValue, _] } definedLane
                    && sourceValue.Type is TypeConstraint.ManagedValue
                    && Position is not null
                    && Position.Facts.AssignCount(sourceValue.Id) == 1)
                {
                    Fired.Add("local-lane");
                    value = definedLane;
                    continue;
                }

                if (value is SemanticExpression.Local extLocal
                    && definition(extLocal.Id) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext" } definedExt)
                {
                    Fired.Add("local-ext");
                    value = definedExt;
                    continue;
                }

                if (value is SemanticExpression.Local stackLocal
                    && IncomingStack is { } incomingForLocal
                    && definition(stackLocal.Id) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } definedStackLoad
                    && SliceIncomingStack(definedStackLoad, incomingForLocal, within, leaf, evidence) is { } stackLocalPiece)
                {
                    Fired.Add("incoming-stack");
                    return stackLocalPiece;
                }

                if (value is SemanticExpression.Local staticWideLocal
                    && definition(staticWideLocal.Id) is SemanticExpression.Field { IsStatic: true } definedStaticWide
                    && WideAccessEvidence.Read(definedStaticWide.Evidence) is { Width: var sReadW, Offset: var sReadOff }
                    && within + leaf.Width <= sReadW
                    && SliceStaticSource(definedStaticWide.Key.DeclaringType, sReadOff + within, leaf, evidence) is { } staticLocalPiece)
                {
                    Fired.Add("static-wide");
                    return new LaneSlice(Snapshot(staticWideLocal, staticLocalPiece.Value, leaf.Type, evidence), null, null);
                }

                if (value is not SemanticExpression.Local local
                    || definition(local.Id) is not ({ } defined and (SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "insert.compound_part" or "arm64.lane_splat" or "load.compound" or "load.unknown" }))
                    || defined is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }
                        && !ValueImageDecoding.TryImage(defined, out _, out _)
                        && !IsStableInsertChain(defined, Position?.Facts)
                    || defined is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" }
                        && ReadOnlyImage(defined) is null
                        && (Memory is not null || ShiftRodataLoad(defined, within, leaf, evidence) is null))
                {
                    return null;
                }

                Fired.Add("local-constant");
                value = defined;
            }

            return null;
        }

        private SemanticExpression? ShiftRodataLoad(SemanticExpression value, long within, SliceLeaf leaf, EvidenceSet evidence)
        {
            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: { Length: 1 or 2 } parts } read
                || !AccessPathFacts.TryInteger(parts[0], out var page)
                || parts.Length == 2 && !AccessPathFacts.TryInteger(parts[1], out _)
                || Inside(leaf) is not null)
            {
                return null;
            }

            TypeConstraint laneType = leaf.Type switch
            {
                TypeConstraint.Float { Width: 32 or 64 } f => f,
                TypeConstraint.Integer { Width: 1 } => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } i => i,
                TypeConstraint.Enum or TypeConstraint.ManagedValue => new TypeConstraint.Integer(leaf.Width * 8, Signedness.Signed, evidence),
                _ => new TypeConstraint.Float(32, evidence)
            };
            if (parts.Length == 2 && AccessPathFacts.TryInteger(parts[1], out var disp))
            {
                return read with
                {
                    Name = "load.unknown",
                    Arguments = [parts[0], new SemanticExpression.Constant(unchecked(disp + within), parts[1].Type, evidence)],
                    Type = laneType,
                    AccessWidth = leaf.Width
                };
            }

            return read with
            {
                Name = "load.unknown",
                Arguments = [new SemanticExpression.Constant(unchecked((ulong)page + (ulong)within), parts[0].Type, evidence)],
                Type = laneType,
                AccessWidth = leaf.Width
            };
        }

        private LaneSlice? SliceStaticSource(TypeKey owner, long at, SliceLeaf leaf, EvidenceSet evidence)
        {
            if (lookup is not IStaticFieldLookup statics)
            {
                return null;
            }

            if (statics.FindStaticField(owner, at, context) is { } direct)
            {
                var fieldExpr = new SemanticExpression.Field(direct.Key, null, true, direct.Type, evidence);
                if (resolver.SlotWidth(direct.Type) == leaf.Width && Interchangeable(direct.Type, leaf.Type))
                {
                    return new LaneSlice(Retarget(fieldExpr, leaf.Type), null, null);
                }

                if (direct.Type is TypeConstraint.ManagedValue { Type: var nested } && SubPath(nested, 0, leaf) is { } path)
                {
                    return new LaneSlice(Chain(fieldExpr, path, evidence), fieldExpr, path);
                }

                return null;
            }

            if (statics.CompleteStaticFields(owner) is { IsDefaultOrEmpty: false } staticFields)
            {
                foreach (var entry in staticFields)
                {
                    if (entry.Offset <= at
                        && entry.Type is TypeConstraint.ManagedValue { Type: var enclosing }
                        && resolver.ValueSize(enclosing) is { } enclosingSize
                        && at < entry.Offset + enclosingSize)
                    {
                        var enclosingField = new SemanticExpression.Field(entry.Key, null, true, entry.Type, evidence);
                        return SubPath(enclosing, at - entry.Offset, leaf) is { } path
                            ? new LaneSlice(Chain(enclosingField, path, evidence), enclosingField, path)
                            : null;
                    }
                }
            }

            return null;
        }

        private LaneSlice? SliceIncomingStack(
            SemanticExpression.RuntimeIntrinsic stackLoad,
            IncomingStackArgumentFolding.IncomingStackLayout stack,
            long within,
            SliceLeaf leaf,
            EvidenceSet evidence)
        {
            var defs = Position is { } pos
                ? pos.Facts.SingleDefinitions
                : new Dictionary<int, SemanticExpression>();
            if (!IncomingStackArgumentFolding.TryIncomingLoadOffset(stackLoad, defs, out var entryOffset) || entryOffset < 0)
            {
                return null;
            }

            var at = entryOffset + within;
            if (stack.Slots.TryGetValue(at, out var directParam) && stack.Held.TryGetValue(at, out var directHeld))
            {
                if (directHeld == leaf.Width && Interchangeable(directParam.Type, leaf.Type))
                {
                    return new LaneSlice(Retarget(directParam, leaf.Type), null, null);
                }

                if (directParam.Type is TypeConstraint.ManagedValue { Type: var paramStruct } && SubPath(paramStruct, 0, leaf) is { } path)
                {
                    return new LaneSlice(Chain(directParam, path, evidence), directParam, path);
                }

                return null;
            }

            foreach (var (slotOffset, param) in stack.Slots)
            {
                if (slotOffset <= at
                    && stack.Held.TryGetValue(slotOffset, out var heldBytes)
                    && at < slotOffset + heldBytes
                    && param.Type is TypeConstraint.ManagedValue { Type: var enclosingParam }
                    && SubPath(enclosingParam, at - slotOffset, leaf) is { } path)
                {
                    return new LaneSlice(Chain(param, path, evidence), param, path);
                }
            }

            return null;
        }

        private static bool IsStableInsertChain(SemanticExpression expression, AccessPathFacts? facts)
        {
            if (facts is null)
            {
                return false;
            }

            static bool IsStableLeaf(SemanticExpression leaf, AccessPathFacts facts) => leaf switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } => true,
                SemanticExpression.Local or SemanticExpression.Parameter => facts.IsStable(leaf),
                _ => false
            };

            var current = expression;
            for (var depth = 0; depth < 32; depth++)
            {
                if (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, SemanticExpression.Constant, var inserted] })
                {
                    if (!IsStableLeaf(inserted, facts))
                    {
                        return false;
                    }

                    current = host;
                    continue;
                }

                if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [var scalar] })
                {
                    return IsStableLeaf(scalar, facts);
                }

                return IsStableLeaf(current, facts);
            }

            return false;
        }

        // 64 位 GPR 按位拼装（`lo | (hi << 32)` 等）：将 `|` 树拆成 `(ShiftBytes, Expr)` 项，
        // 校验其他项与 `[within, within + leaf.Width)` 无位重叠后，把覆盖该区间的唯一项切到目标叶子。
        private SemanticExpression? TrySliceBitPackedOr(
            SemanticExpression.Binary packed,
            long within,
            SliceLeaf leaf,
            EvidenceSet evidence)
        {
            if (leaf.Width is not (1 or 2 or 4 or 8))
            {
                return null;
            }

            var terms = new List<(long StartByte, int MaxBytes, SemanticExpression Expr)>();
            if (!CollectOrTerms(packed, terms) || terms.Count < 2)
            {
                return null;
            }

            var leafStart = within;
            var leafEnd = within + leaf.Width;
            (long StartByte, int MaxBytes, SemanticExpression Expr)? match = null;
            foreach (var term in terms)
            {
                var termEnd = term.StartByte + term.MaxBytes;
                if (termEnd <= leafStart || term.StartByte >= leafEnd)
                {
                    continue;
                }

                if (match is not null)
                {
                    return null;
                }

                if (term.StartByte > leafStart || termEnd < leafEnd)
                {
                    return null;
                }

                match = term;
            }

            if (match is not { } chosen)
            {
                return null;
            }

            var rel = leafStart - chosen.StartByte;
            var expr = UnwrapBitPackedTerm(chosen.Expr, leaf.Width);
            if (rel == 0 && expr.Type is TypeConstraint.Float && leaf.Type is TypeConstraint.Float && resolver.SlotWidth(expr.Type) == leaf.Width)
            {
                return Retarget(expr, leaf.Type);
            }

            if (rel == 0 && resolver.SlotWidth(expr.Type) == leaf.Width && Interchangeable(expr.Type, leaf.Type))
            {
                return Retarget(expr, leaf.Type);
            }

            if (expr.Type is TypeConstraint.ManagedValue { Type: var mvType }
                && resolver.ValueSize(mvType) is { } mvSize
                && rel + leaf.Width <= mvSize
                && SubPath(mvType, rel, leaf) is { } mvPath)
            {
                return Component(expr, mvPath, evidence);
            }

            return null;
        }

        private bool CollectOrTerms(SemanticExpression expr, List<(long StartByte, int MaxBytes, SemanticExpression Expr)> terms)
        {
            if (terms.Count > 8)
            {
                return false;
            }

            if (expr is SemanticExpression.Binary { Operator: "|" } orBin)
            {
                return CollectOrTerms(orBin.Left, terms) && CollectOrTerms(orBin.Right, terms);
            }

            var shiftBytes = 0L;
            var payload = expr;
            if (expr is SemanticExpression.Binary { Operator: "<<" } shl
                && AccessPathFacts.TryInteger(shl.Right, out var shiftBits)
                && shiftBits > 0
                && shiftBits < 64
                && shiftBits % 8 == 0)
            {
                shiftBytes = shiftBits / 8;
                payload = shl.Left;
            }

            var width = PackedTermByteWidth(payload);
            if (width <= 0 || shiftBytes + width > 8)
            {
                if (shiftBytes > 0 && width <= 0)
                {
                    width = (int)(8 - shiftBytes);
                }
                else
                {
                    return false;
                }
            }

            terms.Add((shiftBytes, width, payload));
            return true;
        }

        private int PackedTermByteWidth(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Binary { Operator: "&" } andBin)
            {
                if (AccessPathFacts.TryInteger(andBin.Right, out var rMask) && MaskByteWidth(rMask) is > 0 and var rw)
                {
                    return rw;
                }

                if (AccessPathFacts.TryInteger(andBin.Left, out var lMask) && MaskByteWidth(lMask) is > 0 and var lw)
                {
                    return lw;
                }
            }

            if (expr is SemanticExpression.Call { DisplayName: "SingleToInt32Bits" or "SingleToUInt32Bits", Arguments.Length: 1 })
            {
                return 4;
            }

            if (expr is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" or "uint_convert" or "int_convert", Operand: var inner })
            {
                var innerW = PackedTermByteWidth(inner);
                if (innerW > 0)
                {
                    return innerW;
                }
            }

            // HFA 值类型在 64 位 GPR 按位拼装里来自 32 位 `fmov w, s0`（高 32 位零扩展，如 `v0:val Vector3 | (v0.z << 32)`），
            // 仅占低 4 字节（偏移 0 的 32 位 float 首字段），不与 `<< 32` 冲突。
            if (expr.Type is TypeConstraint.ManagedValue { Type: var hfa }
                && (lookup as IAbiLayoutClassifier)?.Classify(expr.Type) is { IsHomogeneousFloatingAggregate: true }
                && lookup.FindInstanceField(hfa, 0, context) is { Type: TypeConstraint.Float { Width: 32 } })
            {
                return 4;
            }

            if (expr.Type is TypeConstraint.ManagedValue { Type: var mv } && resolver.ValueSize(mv) is > 0 and <= 8 and var mvW)
            {
                return mvW;
            }

            return resolver.SlotWidth(expr.Type) ?? 0;

            static int MaskByteWidth(long mask) =>
                unchecked((ulong)mask) switch
                {
                    0xFFUL => 1,
                    0xFFFFUL => 2,
                    0xFFFF_FFFFUL => 4,
                    _ => 0
                };
        }

        private SemanticExpression UnwrapBitPackedTerm(SemanticExpression expr, int targetWidth)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                var derefed = DerefLocal(expr);
                if (!ReferenceEquals(derefed, expr)
                    && derefed is SemanticExpression.Call { DisplayName: "SingleToInt32Bits" or "SingleToUInt32Bits" or "DoubleToInt64Bits" or "DoubleToUInt64Bits", Arguments.Length: 1 }
                        or SemanticExpression.Binary { Operator: "&" }
                        or SemanticExpression.Unary { Operator: "zero_extend" or "cast" or "uint_convert" })
                {
                    expr = derefed;
                }

                if (expr is SemanticExpression.Binary { Operator: "&" } andBin)
                {
                    var mask = AccessPathFacts.TryInteger(andBin.Right, out var rm) ? rm
                        : AccessPathFacts.TryInteger(andBin.Left, out var lm) ? lm : 0L;
                    var expectedMask = targetWidth switch { 1 => 0xFFL, 2 => 0xFFFFL, 4 => 0xFFFF_FFFFL, _ => 0L };
                    if (expectedMask != 0 && mask == expectedMask)
                    {
                        expr = AccessPathFacts.TryInteger(andBin.Right, out _) ? andBin.Left : andBin.Right;
                        continue;
                    }
                }

                if (expr is SemanticExpression.Call { DisplayName: "SingleToInt32Bits" or "SingleToUInt32Bits", Arguments: [var singleArg] } && targetWidth == 4)
                {
                    return singleArg;
                }

                if (expr is SemanticExpression.Call { DisplayName: "DoubleToInt64Bits" or "DoubleToUInt64Bits", Arguments: [var doubleArg] } && targetWidth == 8)
                {
                    return doubleArg;
                }

                if (expr is SemanticExpression.Unary { Operator: "zero_extend" or "cast" or "uint_convert", Operand: var inner })
                {
                    expr = inner;
                    continue;
                }

                break;
            }

            return expr;
        }

        /// <summary>
        /// 向量值 <paramref name="value"/> 里偏移 <paramref name="within"/> 处的那条 lane，写进叶子 <paramref name="leaf"/>：
        /// 插入链上是盖住这几个字节的最后一次插入（8 字节一格的 <c>mov v.d[1]</c> 可整格写 8 字节叶子或再往里数），没插到的落到底座上；
        /// 底座是零 / 常量取那几个字节，是值类型的值（已经按 lane 收成的 <c>new Vector2(a, b)</c>）取它在这个偏移上的叶子，
        /// 是说不出各条 lane 的浮点向量（q / d 寄存器里的局部）就按 lane 号读。掩码、整数 lane 写进浮点叶子（或反过来）是按位重解释，不认。
        /// </summary>
        private SemanticExpression? VectorLane(SemanticExpression value, long within, SliceLeaf leaf, int laneWidth, EvidenceSet evidence)
        {
            var isInsertChain = value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" };
            if (leaf.Width is not (1 or 2 or 4 or 8)
                || leaf.Type is not (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
                    && !(isInsertChain && leaf.Type is TypeConstraint.ManagedValue))
            {
                return null;
            }

            var current = value;
            var strippedInserts = false;
            for (var depth = 0; depth < 32; depth++)
            {
                if (current is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var lane, var inserted] } insert
                    || !AccessPathFacts.TryInteger(lane, out var at))
                {
                    break;
                }

                strippedInserts = true;

                // 一格多宽：降层记在插入上的按它；没记时按插进来的值，从别的寄存器取出来又没记宽度的 lane 读说不清。
                var width = insert.AccessWidth > 0
                    ? insert.AccessWidth
                    : inserted is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var read }
                        ? read
                        : inserted is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } ? 0 : resolver.SlotWidth(inserted.Type) ?? 0;
                if (width is not (4 or 8))
                {
                    return null;
                }

                var begin = at * width;
                if (within + leaf.Width <= begin || within >= begin + width)
                {
                    current = host;
                    continue;
                }

                if (within < begin || within + leaf.Width > begin + width)
                {
                    return null;
                }

                if (width == 4)
                {
                    if (within != begin)
                    {
                        return null;
                    }

                    if (leaf.Width == 4)
                    {
                        return inserted is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Type: TypeConstraint.Float } part && leaf.Type is TypeConstraint.Float
                            ? part with { Type = leaf.Type }
                            : resolver.SlotWidth(inserted.Type) == 4 && Interchangeable(inserted.Type, leaf.Type) ? Retarget(inserted, leaf.Type) : null;
                    }

                    return leaf.Width is 1 or 2
                        && leaf.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && inserted.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && resolver.SlotWidth(inserted.Type) is > 0 and <= 4
                        && Interchangeable(inserted.Type, leaf.Type)
                            ? Retarget(inserted, leaf.Type)
                            : null;
                }

                if (within == begin && leaf.Width == 8)
                {
                    return resolver.SlotWidth(inserted.Type) == 8 && Interchangeable(inserted.Type, leaf.Type)
                        ? Retarget(inserted, leaf.Type)
                        : null;
                }

                current = inserted;
                within -= begin;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [var splatScalar] } splatIntrinsic)
            {
                var elemWidth = splatIntrinsic.AccessWidth > 0 ? splatIntrinsic.AccessWidth : resolver.SlotWidth(splatScalar.Type) ?? 4;
                if (elemWidth == leaf.Width && within % elemWidth == 0 && Interchangeable(splatScalar.Type, leaf.Type))
                {
                    return Retarget(splatScalar, leaf.Type);
                }
            }

            if (current is SemanticExpression.NewObject { Arguments.Length: 2, Members.IsDefault: true } pairObject
                && leaf.Width == 4
                && within is 0 or 4)
            {
                var part = pairObject.Arguments[(int)(within / 4)];
                if (resolver.SlotWidth(part.Type) == 4 && Interchangeable(part.Type, leaf.Type))
                {
                    return Retarget(part, leaf.Type);
                }
            }

            if (IsZeroValue(current))
            {
                return TypedZero(leaf.Type, evidence, resolver);
            }

            if (ValueImageDecoding.TryImage(current, out var image, out var imageBytes))
            {
                var effectiveBytes = current is SemanticExpression.Constant && imageBytes is 4 or 8 && laneWidth is 8 or 16 && imageBytes <= laneWidth
                    ? laneWidth
                    : imageBytes;
                if (within + leaf.Width <= effectiveBytes)
                {
                    if (within + leaf.Width <= image.Length)
                    {
                        return Literal(leaf, image.AsSpan((int)within, leaf.Width), evidence);
                    }

                    var padded = new byte[effectiveBytes];
                    image.AsSpan(0, Math.Min(image.Length, effectiveBytes)).CopyTo(padded);
                    return Literal(leaf, padded.AsSpan((int)within, leaf.Width), evidence);
                }

                return null;
            }

            if (current.Type is TypeConstraint.ManagedValue { Type: var valueType })
            {
                return resolver.ValueSize(valueType) is { } size
                    && within + leaf.Width <= size
                    && SubPath(valueType, within, leaf) is { } path
                        ? Component(current, path, evidence)
                        : null;
            }

            // 经 insert.compound_part 链剥到底座（lane 0）：若底座本身是与第 0 叶子同宽、类型兼容的标量
            // （如 `ins v0.s[1], w26; ins v0.s[2], v2.s[0]; ins v0.s[3], v0.s[0]` 底座为 `w25`），直接作为第 0 叶子。
            if (strippedInserts
                && within == 0
                && resolver.SlotWidth(current.Type) == leaf.Width
                && Interchangeable(current.Type, leaf.Type))
            {
                return Retarget(current, leaf.Type);
            }

            if (leaf.Width is not (4 or 8) || within % leaf.Width != 0)
            {
                return null;
            }

            // 局部的单定义本身就是常量、广播、只读段读或可展开插入链时，不在这里按不透明向量吐出 `load.compound_part(local, k)`，
            // 留给 Slice 里的 local-constant 解引用后直接按字面量/分量切出。
            if (current is SemanticExpression.Local { Id: var definedLocalId }
                && definition(definedLocalId) is SemanticExpression.Constant
                    or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "arm64.lane_splat" or "load.compound" or "load.unknown" })
            {
                return null;
            }

            // ARM64 标量 S 寄存器写（单精度调用返回 s0、窄字段 ldr s、标量浮点运算 / 转换 / 单 lane 提取）在架构上将高位 [32..127] 清零。
            // 跨调用或栈槽复用的 `str d/q` 写出的高位 lane 是 0f，而不是从单精度标量上再切 `load.compound_part(s, k)`。
            if (within >= 4
                && within + leaf.Width <= laneWidth
                && leaf.Type is TypeConstraint.Float
                && IsScalarFloat32Producer(current))
            {
                return TypedZero(leaf.Type, evidence);
            }

            // 说不出各条 lane 的向量：类型说它是 q / d 寄存器里的浮点向量（或指令宽 8B、SSA 误标为 f32 且无窄标量定义的 d 寄存器），
            // 或是一颗只赋一次、定义就是逐 lane 拼装的局部。读的是局部此刻的值，不往它的定义里代。
            var isNarrowField = (current is SemanticExpression.Local { Id: var nfId } ? definition(nfId) : current) is SemanticExpression.Field { Type: TypeConstraint.Float { Width: 32 }, Evidence: var nfEv }
                && WideAccessEvidence.Read(nfEv) is null;
            var bits = current.Type is TypeConstraint.Float { Width: >= 64 and var typed }
                ? typed
                : laneWidth == 8 && current.Type is TypeConstraint.Float { Width: 32 } && !isNarrowField && !IsScalarFloat32Producer(current)
                    ? 64
                    : !strippedInserts
                        && laneWidth == 16
                        && leaf.Type is TypeConstraint.Float { Width: 64 }
                        && current is SemanticExpression.Local { Type: TypeConstraint.Unknown, Id: var opaqueId }
                        && definition(opaqueId) is null
                            ? 128
                            : current is SemanticExpression.Local { Id: var id }
                                && definition(id) is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Type: TypeConstraint.Float { Width: >= 64 and var built } }
                                    ? built
                                    : 0;
            return within + leaf.Width <= bits / 8 && leaf.Type is TypeConstraint.Float
                ? new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [current, new SemanticExpression.Constant(within / leaf.Width, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
                    leaf.Type,
                    evidence) { AccessWidth = leaf.Width }
                : null;

            bool IsScalarFloat32Producer(SemanticExpression expr)
            {
                if (expr.Type is not TypeConstraint.Float { Width: 32 })
                {
                    return false;
                }

                var producer = expr is SemanticExpression.Local { Id: var prodId } ? definition(prodId) : expr;
                return producer switch
                {
                    SemanticExpression.Call { Type: TypeConstraint.Float { Width: 32 } } => true,
                    SemanticExpression.Binary { Type: TypeConstraint.Float { Width: 32 } } => true,
                    SemanticExpression.Unary { Type: TypeConstraint.Float { Width: 32 } } => true,
                    SemanticExpression.Parameter { Type: TypeConstraint.Float { Width: 32 } } => true,
                    SemanticExpression.Constant => true,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: > 0 and < 8 } => true,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Type: TypeConstraint.Float { Width: 32 } } => true,
                    _ => false
                };
            }
        }

        /// <summary>
        /// 值类型的值 <paramref name="value"/> 上的字段链。按位置拼出来的构造（<c>new Vector2(a, b)</c>，实参按布局一一对应）取的是哪个字段就是哪个实参。
        /// </summary>
        private SemanticExpression Component(SemanticExpression value, IReadOnlyList<InstanceFieldBinding> path, EvidenceSet evidence) =>
            path.Count == 1
            && value is SemanticExpression.NewObject { Members.IsDefault: true, ParameterTypes.IsDefaultOrEmpty: true, ObjectType: var built, Arguments: var arguments }
            && lookup is IValueTypePartLookup parts
            && Enumerable.Range(0, arguments.Length).Where(index => parts.FindInstanceFieldByLayoutIndex(built, index, context)?.Key.Name == path[0].Key.Name).ToArray() is [var position]
            && parts.FindInstanceFieldByLayoutIndex(built, arguments.Length, context) is null
            && Interchangeable(arguments[position].Type, path[0].Type)
                ? arguments[position]
                : Chain(value, path, evidence);

        /// <summary>
        /// 把逐叶子的赋值并回整颗：整个值类型容器的叶子全来自同一颗同类型的源、相对路径一一对应时是一句 <c>容器 = 源</c>，否则逐叶子。
        /// （整颗落在区间里的值类型字段本来就是一个叶子，见 <see cref="AccessPathResolver.LeavesInSpan"/>，不用再按字段并。）
        /// </summary>
        /// <param name="laneOrigin">lane 的起点（容器坐标）：一条写跨几个元素时，后面那几段的容器从元素开头算，lane 仍从整条写的起点数。缺省是 <paramref name="start"/>。</param>
        public IReadOnlyList<SemanticStatement> Coalesce(
            SemanticExpression container,
            TypeKey owner,
            long start,
            int width,
            int lane,
            List<(SliceLeaf Leaf, LaneSlice Slice)> pieces,
            EvidenceSet evidence,
            long? laneOrigin = null,
            bool isStatic = false)
        {
            if (isStatic)
            {
                return [.. pieces.Select(piece => (SemanticStatement)new SemanticStatement.Assign(
                    ChainStatic(piece.Leaf.Path, evidence),
                    piece.Slice.Value,
                    evidence))];
            }

            // 标量容器（标量数组的一个元素）：叶子就是它自己。
            if (IsScalarContainer(container))
            {
                return [.. pieces.Select(piece => (SemanticStatement)new SemanticStatement.Assign(container, piece.Slice.Value, evidence))];
            }

            if (container.Type is not TypeConstraint.ManagedReference
                && start == 0
                && resolver.ValueSize(owner) is { } size
                && width >= size
                && resolver.LeavesInSpan(owner, 0, size)?.Count == pieces.Count
                && CommonSource(pieces) is { Type: TypeConstraint.ManagedValue { Type: var sourceType } } whole
                && AccessPathFacts.SameType(sourceType, owner))
            {
                Fired.Add("coalesce:whole");
                return [new SemanticStatement.Assign(container, whole, evidence)];
            }

            // 拆开过的字段（跨 lane 的整颗值类型叶子）各自再并：一组盖满它、来自同一颗同类型的源时是 `容器.f = 源`。
            var statements = new List<SemanticStatement>(pieces.Count);
            for (var index = 0; index < pieces.Count;)
            {
                var head = pieces[index].Leaf.Path[0];
                var end = index + 1;
                while (end < pieces.Count && pieces[end].Leaf.Path.Count > 1 && pieces[end].Leaf.Path[0].Key.Name == head.Key.Name)
                {
                    end++;
                }

                var group = pieces.GetRange(index, end - index);
                var coversWholeHead = group.All(piece => piece.Leaf.Path.Count > 1)
                    && head.Type is TypeConstraint.ManagedValue { Type: var fieldType }
                    && resolver.ValueSize(fieldType) is { } fieldSize
                    && OffsetOf(owner, head.Key.Name) is { } fieldOffset
                    && Leaves(fieldType, 0, fieldSize) is { } fieldLeaves
                    && WithinLanes(
                        [.. fieldLeaves.Select(leaf => leaf with { Path = [head, .. leaf.Path], Offset = fieldOffset + leaf.Offset })],
                        laneOrigin ?? start,
                        lane)?.Count == group.Count;
                if (coversWholeHead
                    && head.Type is TypeConstraint.ManagedValue { Type: var coalescedType }
                    && CommonSource(group, 1) is { Type: TypeConstraint.ManagedValue { Type: var groupSource } } source
                    && AccessPathFacts.SameType(groupSource, coalescedType))
                {
                    Fired.Add("coalesce:field");
                    statements.Add(new SemanticStatement.Assign(Chain(container, [head], evidence), source, evidence));
                }
                else if (coversWholeHead
                    && group.All(piece => IsZeroValue(piece.Slice.Value) || piece.Slice.Value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }))
                {
                    Fired.Add("coalesce:zero-field");
                    statements.Add(new SemanticStatement.Assign(
                        Chain(container, [head], evidence),
                        new SemanticExpression.RuntimeIntrinsic("Default", [], head.Type, evidence),
                        evidence));
                }
                else
                {
                    statements.AddRange(group.Select(piece => (SemanticStatement)new SemanticStatement.Assign(
                        Chain(container, piece.Leaf.Path, evidence),
                        piece.Slice.Value,
                        evidence)));
                }

                index = end;
            }

            return statements;
        }


        /// <summary>
        /// 每段都切自同一颗源、源路径的尾巴正好是目标路径去掉前 <paramref name="skip"/> 级之后的那一截（按字段名）、前缀都相同：
        /// 返回「源 + 公共前缀」那颗值。
        /// </summary>
        private static SemanticExpression? CommonSource(List<(SliceLeaf Leaf, LaneSlice Slice)> pieces, int skip = 0)
        {
            SemanticExpression? root = null;
            IReadOnlyList<InstanceFieldBinding>? prefix = null;
            foreach (var (leaf, slice) in pieces)
            {
                if (slice.Root is not { } sliceRoot || slice.Path is not { } path)
                {
                    return null;
                }

                var tail = leaf.Path.Count - skip;
                if (tail <= 0 || path.Count < tail)
                {
                    return null;
                }

                for (var index = 0; index < tail; index++)
                {
                    if (path[path.Count - tail + index].Key.Name != leaf.Path[skip + index].Key.Name)
                    {
                        return null;
                    }
                }

                var head = path.Take(path.Count - tail).ToArray();
                if (root is null)
                {
                    root = sliceRoot;
                    prefix = head;
                    continue;
                }

                if (!SameSource(root, sliceRoot)
                    || head.Length != prefix!.Count
                    || head.Where((binding, index) => binding.Key.Name != prefix[index].Key.Name).Any())
                {
                    return null;
                }
            }

            return root is null ? null : Chain(root, prefix!, root.Evidence);
        }

        private static bool SameSource(SemanticExpression left, SemanticExpression right) => (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key.Name == b.Key.Name
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && SameSource(a.Receiver, b.Receiver)),
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                SameSource(a.Array, b.Array)
                && SameSource(a.Index, b.Index)
                && (a.Second is null ? b.Second is null : b.Second is not null && SameSource(a.Second, b.Second)),
            (SemanticExpression.Constant a, SemanticExpression.Constant b) => Equals(a.Value, b.Value),
            _ => ReferenceEquals(left, right)
        };

        /// <summary>
        /// 值类型 <paramref name="owner"/> 里偏移 <paramref name="offset"/> 处、宽度与种类正好是 <paramref name="leaf"/> 的字段链：
        /// 起点是字段起点就看它本身，种类对不上而它是值类型就往里走；不是任何字段起点、落在某个值类型字段里面就进那个字段。
        /// </summary>
        private IReadOnlyList<InstanceFieldBinding>? SubPath(TypeKey owner, long offset, SliceLeaf leaf)
        {
            var path = new List<InstanceFieldBinding>();
            for (var depth = 0; depth < MaxNesting; depth++)
            {
                // 叶子本身是一整颗值类型字段，源在这个偏移上正好是同一种值类型：就是它。
                // 枚举当标量（不往它的 value__ 里走）：宽度对上、叶子是整数 / 枚举时就是这颗枚举值。
                if (offset == 0
                    && (leaf.Type is TypeConstraint.ManagedValue { Type: var leafType } && AccessPathFacts.SameType(leafType, owner)
                        || leaf.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && lookup.ValueTypeInstanceFields(owner, context) is { } layout
                        && ValueImageDecoding.IsEnumLayout(layout)
                        && resolver.ValueSize(owner) == leaf.Width))
                {
                    return path;
                }

                if (lookup.FindInstanceField(owner, offset, context) is { } binding)
                {
                    path.Add(binding);
                    if (resolver.SlotWidth(binding.Type) == leaf.Width && Interchangeable(binding.Type, leaf.Type))
                    {
                        return path;
                    }

                    if (binding.Type is not TypeConstraint.ManagedValue { Type: var inner })
                    {
                        return null;
                    }

                    owner = inner;
                    offset = 0;
                    continue;
                }

                if (lookup.FindEnclosingValueField(owner, offset, out var fieldStart, context) is not
                    {
                        Type: TypeConstraint.ManagedValue { Type: var enclosing }
                    } enclosingField)
                {
                    return null;
                }

                path.Add(enclosingField);
                owner = enclosing;
                offset -= fieldStart;
            }

            return null;
        }

        /// <summary>
        /// 局部是同一块里、这条宽写之前的一次宽读（load.compound / ≥ 8 字节的 load.unknown）读进来的，读处到这里没有内存写、调用，
        /// 读的基址也没换过：返回源（对象 / 值类型）、它的类型与读的起点（源坐标）。
        /// </summary>
        /// <summary>已经解出来的字段/容器落点：所在容器、容器类型、起点。</summary>
        public (SemanticExpression Container, TypeKey Owner, long Start)? FieldPlace(SemanticExpression? landed, long? knownOffset = null)
        {
            if (landed is SemanticExpression.Field { Receiver: { } receiver, Key.Name: var name })
            {
                // 沿内嵌值类型字段链向上爬到最外层托管容器（例如 `this.depth.scale` -> `this`），再结合已知偏移定位。
                var current = receiver;
                var totalOffset = OwnerOf(receiver.Type) is { } firstOwner ? OffsetOf(firstOwner, name) : null;
                while (current is SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue, Receiver: { } parent, Key.Name: var parentName }
                    && OwnerOf(parent.Type) is { } parentOwner)
                {
                    var parentOff = OffsetOf(parentOwner, parentName);
                    totalOffset = totalOffset is { } acc && parentOff is { } pOff ? acc + pOff : null;
                    current = parent;
                }

                if (OwnerOf(current.Type) is { } rootOwner && (totalOffset ?? knownOffset) is { } start)
                {
                    return (current, rootOwner, start);
                }

                return null;
            }

            if (landed is SemanticExpression.ArrayElement { Type: var elementType } element && OwnerOf(elementType) is { } elementOwner)
            {
                return (element, elementOwner, 0);
            }

            if (landed is SemanticExpression.Local or SemanticExpression.Parameter
                && OwnerOf(landed.Type) is { } localOwner)
            {
                return (landed, localOwner, knownOffset ?? 0);
            }

            return null;
        }

        /// <summary>在读的地方多读出来的叶子：宽读那个局部 → 接在它后面的赋值。</summary>
        public Dictionary<int, List<SemanticStatement>> Snapshots { get; } = [];

        /// <summary>下一个没用过的局部编号。</summary>
        public int NextLocal { get; set; }

        private SemanticExpression.Local Snapshot(SemanticExpression.Local wide, SemanticExpression read, TypeConstraint type, EvidenceSet evidence)
        {
            var taken = new SemanticExpression.Local(NextLocal++, null, type, evidence);
            if (!Snapshots.TryGetValue(wide.Id, out var list))
            {
                Snapshots[wide.Id] = list = [];
            }

            list.Add(new SemanticStatement.Assign(taken, read, evidence));
            return taken;
        }

        /// <summary>
        /// 局部的唯一定义是一次按字段起点命名的读，接收者在读的地方是什么就是什么：给出最外层可沿内嵌值类型字段连续累加位移的容器、类型和累计位移。
        /// 只沿内嵌值类型（<see cref="TypeConstraint.ManagedValue"/>）向上累加，绝不跨越引用解引用，从而 16 字节宽读跨出内层结构体边界
        /// （如 <c>this.enumerator._current.value</c> 后紧跟外层的 <c>this.enumerator._getEnumeratorRetType</c>）时仍能按物理偏移解析到外层兄弟字段。
        /// </summary>
        private (SemanticExpression Source, TypeKey Owner, long Start)? WideFieldRead(SemanticExpression.Local wide)
        {
            if (definition(wide.Id) is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name }
                || OwnerOf(receiver.Type) is not { } owner
                || OffsetOf(owner, name) is not { } start)
            {
                return null;
            }

            while (receiver is SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue, Receiver: { } parent, Key.Name: var parentName }
                && OwnerOf(parent.Type) is { } parentOwner
                && OffsetOf(parentOwner, parentName) is { } parentOffset)
            {
                receiver = parent;
                owner = parentOwner;
                start += parentOffset;
            }

            return (receiver, owner, start);
        }

        private (SemanticExpression Source, TypeKey Owner, long Start)? MemorySource(SemanticExpression.Local local)
        {
            if (Position is not { } at
                || !at.Sites.TryGetValue(local.Id, out var site)
                || site.Block != at.Block.Id
                || site.Index >= at.Index
                || at.Block.Statements[site.Index] is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", AccessWidth: >= 8, Arguments: [var address, .. var rest] }
                })
            {
                return null;
            }

            long displacement = 0;
            if (rest.Length > 1 || rest.Length == 1 && !AccessPathFacts.TryInteger(rest[0], out displacement))
            {
                return null;
            }

            for (var between = site.Index + 1; between < at.Index; between++)
            {
                if (WritesMemory(at.Block.Statements[between]))
                {
                    return null;
                }
            }

            var saved = at.Evaluator.Use;
            at.Evaluator.Use = site;
            var evaluated = at.Evaluator.Evaluate(address, out _);
            at.Evaluator.Use = saved;
            return evaluated is { Base: { } source, Terms.Length: 0 } && at.Facts.IsStable(source) && OwnerOf(source.Type) is { } owner
                ? (source, owner, evaluated.Offset + displacement)
                : null;
        }

        private static bool WritesMemory(SemanticStatement statement) =>
            statement is SemanticStatement.StoreIntrinsic
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
            || SemanticExpressionWalk.All(statement).Any(expression =>
                expression is SemanticExpression.Call or SemanticExpression.NewObject
                || expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal));

        /// <summary>值类型上内联取值器 <paramref name="getter"/> 读的那个字段（字段表里取值器正是它的那一个）。</summary>
        private string? BackingFieldName(TypeConstraint receiverType, MethodKey getter) =>
            lookup is IInlinedGetterLookup getters
            && receiverType is TypeConstraint.ManagedValue { Type: var owner }
            && lookup.ValueTypeInstanceFields(owner, context) is { } fields
                ? fields.Select(field => field.Key.Name).SingleOrDefault(name => getters.FindGetter(owner, name) is { } found && found.Equals(getter))
                : null;

        private TypeKey? OwnerOf(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: var key } when lookup.IsValueType(key, context) is not false => key,
            TypeConstraint.ManagedByRef { Type: { } key } when lookup.IsValueType(key, context) is not false => key,
            TypeConstraint.ManagedReference { Type: { } key } => resolver.ObjectLayoutOwner(key)
                ?? (lookup.IsValueType(key, context) is null && !ManagedArrayType.IsArray(type) && !ArrayAddressing.IsOpenTypeParameter(type) && key.FullName != "System.String" ? key : null),
            _ => null
        };

        public long? OffsetOf(TypeKey owner, string name)
        {
            if (!_offsets.TryGetValue((owner, name), out var offset))
            {
                offset = resolver.OffsetOf(owner, name);
                _offsets[(owner, name)] = offset;
            }

            return offset;
        }

        /// <summary>同宽的两种槽能互相赋值：同为浮点、同为整数（含枚举、bool）、同为引用 / 指针、或同一个值类型。</summary>
        private static bool Interchangeable(TypeConstraint left, TypeConstraint right) => (left, right) switch
        {
            (TypeConstraint.Float, TypeConstraint.Float) => true,
            (TypeConstraint.Integer or TypeConstraint.Enum, TypeConstraint.Integer or TypeConstraint.Enum) => true,
            (TypeConstraint.ManagedReference or TypeConstraint.NativePointer, TypeConstraint.ManagedReference or TypeConstraint.NativePointer) => true,
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => AccessPathFacts.SameType(a.Type, b.Type),
            _ => false
        };

        /// <summary>
        /// 叶子槽按字节像读成字面量（<see cref="ValueImageDecoding"/>：枚举字段是带枚举类型的常量、bool 只认 0 / 1、引用只认全 0）；
        /// 整颗值类型叶子是 <c>default(T)</c> / 对象初始化器。全零而类型解不了时按槽类型给零。
        /// </summary>
        private SemanticExpression? Literal(SliceLeaf leaf, ReadOnlySpan<byte> bytes, EvidenceSet evidence)
        {
            var literal = leaf.Type is TypeConstraint.ManagedValue { Type: var key } && ValueImageDecoding.IsAggregate(key, lookup, context)
                ? ValueImageDecoding.Whole(key, bytes, lookup, context, evidence)
                : ValueImageDecoding.Literal(leaf.Type, bytes, lookup, context, evidence);
            if (literal is null
                && leaf.Type is TypeConstraint.ManagedValue { Type: var opaqueEnum }
                && leaf.Width is 1 or 2 or 4 or 8
                && lookup.IsValueType(opaqueEnum, context) is not false
                && lookup.ValueTypeInstanceFields(opaqueEnum, context) is null
                && lookup.FindInstanceField(opaqueEnum, 0, context) is null
                && ValueImageDecoding.Literal(new TypeConstraint.Integer(leaf.Width * 8, Signedness.Signed, evidence), bytes, lookup, context, evidence) is SemanticExpression.Constant raw)
            {
                literal = raw with { Type = leaf.Type };
            }

            return literal ?? (bytes.ContainsAnyExcept((byte)0) ? null : TypedZero(leaf.Type, evidence));
        }

        private static SemanticExpression Chain(SemanticExpression container, IReadOnlyList<InstanceFieldBinding> path, EvidenceSet evidence) =>
            AccessPathFolding.Chain(container, path, evidence);

        private static SemanticExpression ChainStatic(IReadOnlyList<InstanceFieldBinding> path, EvidenceSet evidence)
        {
            SemanticExpression target = new SemanticExpression.Field(path[0].Key, null, true, path[0].Type, evidence);
            for (var index = 1; index < path.Count; index++)
            {
                target = new SemanticExpression.Field(path[index].Key, target, false, path[index].Type, evidence);
            }

            return target;
        }
    }
}
