using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 别的折叠都收不掉、一直留到语义阶段末尾的 lane 读（<c>load.compound_part(v, k)</c>）：按「它读的是那颗值的哪几个字节」解，
    /// 与按叶子切宽写的 <see cref="SliceLeftoverStores"/> 是同一件事的读那一面。
    ///
    /// lane 读从一颗寄存器值里取第 k 格（格宽记在读上；没记的按 4 字节数，定成 8 字节标量的按 8），读了几个字节看用它的地方
    /// （见 <c>LaneReader.Read</c>：比一格窄的用处取这一格的前几个字节，整颗写进内存格子的没记宽度的读是格子那么宽）。值是什么就按什么取：
    /// <list type="bullet">
    /// <item>插入链：盖住这几个字节的最后一次插入，没插到的落到底座上；</item>
    /// <item>lane 读套着 lane 读：往里面那颗值上数；</item>
    /// <item>值类型的值（局部、形参、字段、调用结果）：按布局，这几个字节正好是哪个叶子就是那个字段——不看字段叫什么
    /// （Rect 的第 8..12 字节是 m_Width，ScriptPlayable 的前 8 个字节是 m_Handle.m_Handle）；</item>
    /// <item>比自己宽的字段读（<c>ldr d0, [obj, #y]</c> 读了 y、z 两格，降层记成 y、宽度记在证据或类型上）：宿主里从这个字段的起点往后数；</item>
    /// <item>只赋一次的局部：定义式在这一句处重算还是同一个值的，看它的定义；重算不出的（定义之后内存被写过——寄存器里是定义那一刻的快照），
    /// 在定义处把这几个字节读进一个新局部，用处读它；</item>
    /// <item>零 / 有字节像的常量：那几个字节按要的类型读成字面量。</item>
    /// </list>
    /// 种类对不上（整数位当浮点用）是按位重解释，不认；解不出就不动。判据只有字节区间与 metadata 布局。
    /// 留下来的每条读卡在哪一步，<c>IL2CPP_TRACE_LANEREAD=1</c> 按原因码打印。
    /// </summary>
    public static AccessPathFoldingResult ResolveLeftoverLaneReads(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IConstantMemoryReader? memory = null,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || !method.Blocks.Any(block => block.Statements.Any(statement => SemanticExpressionWalk.All(statement).Any(node =>
                IsLaneRead(node) || IsPackedVectorLoadCandidate(node) || IsFieldOfInsert(node) || IsScalarConvertOfPacked(node)
                || node is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }))))
        {
            return new AccessPathFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;

        var folded = 0;
        // 跨分支的 SLP 向量化局部（v 在各臂由 insert.compound_part / 只读段向量常量拼成，用处全都是 lane 读）：
        // 按标量替换（SROA）把每路拆成独立标量局部，消除打包中间形。
        var sroa = SplitPackedVectorLocals(method, lookup, context, memory, ref folded);
        if (!ReferenceEquals(sroa, method))
        {
            method = sroa;
            if (!method.Blocks.Any(block => block.Statements.Any(statement => SemanticExpressionWalk.All(statement).Any(node =>
                IsLaneRead(node) || IsPackedVectorLoadCandidate(node) || IsFieldOfInsert(node) || IsScalarConvertOfPacked(node)
                || node is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }))))
            {
                return new AccessPathFoldingResult(method, folded);
            }
        }

        method = RunLaneReaderPass(method, lookup, context, memory, outerDefinitions, ref folded);

        // 若仍残留依赖 insert.compound_part / lane_splat 局部的 lane 读（例如插入的 lane 表达式含调用导致首次未解开），
        // 再按 ANF 仅物化插入的 lane 表达式重跑一次；若第二趟无新折叠则整份回退，不留无用临时局部。
        if (method.Blocks.Any(block => block.Statements.Any(statement => SemanticExpressionWalk.All(statement).Any(node =>
            IsLaneRead(node) || IsPackedVectorLoadCandidate(node)))))
        {
            var materialized = MaterializePackedInsertLanes(method, includeStores: false, includeLaneReads: true, hoistHost: false);
            if (!ReferenceEquals(materialized, method))
            {
                var beforeRetry = folded;
                var retried = RunLaneReaderPass(materialized, lookup, context, memory, outerDefinitions, ref folded);
                if (folded > beforeRetry)
                {
                    method = retried;
                }
            }
        }

        return new AccessPathFoldingResult(method, folded);
    }

    private static SemanticMethod RunLaneReaderPass(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IConstantMemoryReader? memory,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions,
        ref int folded)
    {
        var beforeReaderFolded = folded;
        var definitions = SemanticDefinitions.Collect(method);
        var mergedDefinitions = outerDefinitions is { Count: > 0 }
            ? new Dictionary<int, SemanticExpression>(definitions)
            : null;
        if (mergedDefinitions is not null && outerDefinitions is not null)
        {
            var assignedInMethod = method.Blocks
                .SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Assign>()
                .Select(a => a.Target)
                .OfType<SemanticExpression.Local>()
                .Select(l => l.Id)
                .ToHashSet();
            foreach (var (id, def) in outerDefinitions)
            {
                if (!assignedInMethod.Contains(id) && !mergedDefinitions.ContainsKey(id))
                {
                    mergedDefinitions[id] = def;
                }
            }
        }

        var allDefinitions = (IReadOnlyDictionary<int, SemanticExpression>?)mergedDefinitions ?? definitions;
        var packedVectorLocals = allDefinitions
            .Where(pair => pair.Value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" })
            .Select(pair => pair.Key)
            .ToHashSet();
        var laneLocals = allDefinitions.Where(pair => IsLaneRead(pair.Value)).Select(pair => pair.Key).ToHashSet();
        // 传递闭包：从 lane 局部派生的纯位运算/掩码局部（如 `x2 = mask & x10`，`x10 = load.register_lane(...)`）
        // 在窄消费点（`item.isPercent = x2`）同样需要进入 LowBytes 切片。
        if (laneLocals.Count > 0)
        {
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var (id, def) in allDefinitions)
                {
                    if (!laneLocals.Contains(id)
                        && def is SemanticExpression.Binary or SemanticExpression.Unary
                        && SemanticExpressionWalk.All(def).OfType<SemanticExpression.Local>().Any(l => laneLocals.Contains(l.Id)))
                    {
                        grew |= laneLocals.Add(id);
                    }
                }
            }
        }

        // 记录确实参与浮点算术/浮点存储/浮点形参/浮点返回的局部，以及具有明确 4 字节整数/枚举拷贝网证据的 f32 位载体局部。
        var trueFloatLocals = CollectTrueFloatLocals(method);
        var integralBitCarriers = CollectIntegralBitCarrierLocals(method, trueFloatLocals, lookup, context);
        var expectedUnknownUseTypes = CollectExpectedUnknownUseTypes(method, lookup, context);
        var stability = new SemanticValueStability(method);
        // 只赋一次的局部在哪一句赋的值（快照接在那一句后面）。
        var sites = new Dictionary<int, (int Block, int Index)>();
        var assigned = new Dictionary<int, int>();
        // 每次赋值的目标类型都是同一种值类型的局部（有一次不是就记 null）；以及每次赋值都是同一种标量浮点的局部。
        var valueTypes = new Dictionary<int, TypeConstraint.ManagedValue?>();
        var scalarFloatTypes = new Dictionary<int, TypeConstraint.Float?>();
        var nextLocal = 0;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local defined, Value: var assignedValue })
                {
                    assigned[defined.Id] = assigned.GetValueOrDefault(defined.Id) + 1;
                    sites[defined.Id] = (block.Id, index);
                    var held = defined.Type is TypeConstraint.ManagedValue { Type: var key } value && lookup.IsValueType(key, context) == true ? value : null;
                    valueTypes[defined.Id] = !valueTypes.TryGetValue(defined.Id, out var earlier)
                        ? held
                        : earlier is not null && held is not null && earlier.Type == held.Type ? earlier : null;
                    var scalarFloat = TryScalarFloat32(assignedValue);
                    scalarFloatTypes[defined.Id] = !scalarFloatTypes.TryGetValue(defined.Id, out var earlierFloat)
                        ? scalarFloat
                        : earlierFloat is not null && scalarFloat is not null ? earlierFloat : null;
                }

                // 新局部编在外层方法自己的那一段里：并进来的 lambda 体各占 NestedBase 之后的一段，编到那里去就成了那个 lambda 的局部。
                foreach (var local in SemanticExpressionWalk.All(block.Statements[index]).OfType<SemanticExpression.Local>())
                {
                    if (local.Id < SemanticLocalRenumbering.NestedBase)
                    {
                        nextLocal = Math.Max(nextLocal, local.Id + 1);
                    }
                }
            }
        }

        var settled = new Dictionary<int, (int Block, int Index, IReadOnlyDictionary<int, SemanticExpression> Definitions)?>();
        var resolver = new AccessPathResolver(lookup, context);
        var pathFacts = new AccessPathFacts(method, lookup, outerDefinitions);
        resolver.Definition = pathFacts.SingleDefinition;
        resolver.ArrayRankWitnesses = () => pathFacts.ArrayRankWitnesses;
        var evaluator = new AddressEvaluator(pathFacts);
        var reader = new LaneReader(lookup, resolver, evaluator, context)
        {
            Memory = memory,
            Method = method,
            AllDefinitions = allDefinitions,
            ReturnType = method.ReturnType,
            NextLocal = nextLocal,
            PackedVectorLocals = packedVectorLocals,
            IntegralBitCarrierLocals = integralBitCarriers,
            ExpectedUnknownUseTypes = expectedUnknownUseTypes,
            DefinitionSite = local =>
            {
                if (!settled.TryGetValue(local, out var known))
                {
                    settled[local] = known = assigned.GetValueOrDefault(local) == 1 && !stability.IsWrittenInPlace(local) && sites.TryGetValue(local, out var site)
                        ? (site.Block, site.Index, stability.CopyableDefinitionsAt(allDefinitions, site.Block, site.Index + 1))
                        : null;
                }

                return known;
            },
            DeclaredValueType = local => valueTypes.GetValueOrDefault(local),
            DeclaredScalarFloat = local => scalarFloatTypes.GetValueOrDefault(local)
        };
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            // 同块内多赋值局部的局部到达定义（如 `v = insert.compound_part(v, 0, dx); return load.compound_part(v, 0);`）。
            var intraBlockDefs = new Dictionary<int, SemanticExpression>();
            for (var index = 0; index < statements.Length; index++)
            {
                // 读进局部的 lane（`x = load.compound_part(v, 1)` / `x = load.register_lane(v, 1)`）在用它的那一句按窄整数用处解
                // （截断、窄赋值、窄算术、窄形参等）：只要本句提到 lane 读或任何 lane 局部都要看。
                if (SemanticExpressionWalk.All(statements[index]).Any(node => reader.IsHandledLaneRead(node)
                        || IsFieldOfInsert(node)
                        || IsScalarConvertOfPacked(node)
                        || node is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }
                        || (laneLocals.Count > 0 && node is SemanticExpression.Local { Id: var id } && laneLocals.Contains(id))
                        || (packedVectorLocals.Count > 0 && node is SemanticExpression.Local { Id: var pid } && packedVectorLocals.Contains(pid))))
                {
                    evaluator.Use = (block.Id, index);
                    evaluator.Statement = statements[index];
                    var baseDefs = stability.CopyableDefinitionsAt(allDefinitions, block.Id, index);
                    if (intraBlockDefs.Count > 0)
                    {
                        var overlaid = new Dictionary<int, SemanticExpression>(baseDefs);
                        foreach (var (id, def) in intraBlockDefs)
                        {
                            if (!overlaid.ContainsKey(id))
                            {
                                overlaid[id] = def;
                            }
                        }

                        reader.Definitions = overlaid;
                    }
                    else
                    {
                        reader.Definitions = baseDefs;
                    }

                    var next = reader.Rewrite(statements[index], ref folded);
                    if (!ReferenceEquals(next, statements[index]))
                    {
                        statements = statements.SetItem(index, next);
                    }

                    if (TraceLaneReads)
                    {
                        foreach (var kept in SemanticExpressionWalk.All(next).Where(IsLaneRead).Cast<SemanticExpression.RuntimeIntrinsic>())
                        {
                            Console.Error.WriteLine($"[lane-read] {method.Method}\t{reader.Explain(kept)}\t{reader.Describe(kept.Arguments[0], allDefinitions)}\tw{kept.AccessWidth}\t{SemanticDump.Type(kept.Type)}");
                        }
                    }
                }

                UpdateIntraBlockDefs(statements[index], intraBlockDefs, assigned);
            }

            blocks.Add(ReferenceEquals(statements, block.Statements) ? block : block with { Statements = statements });
        }

        if (folded == beforeReaderFolded)
        {
            return method;
        }

        if (reader.Snapshots.Count > 0)
        {
            blocks = [.. blocks.Select(block => block with { Statements = [.. block.Statements.SelectMany(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined } && reader.Snapshots.TryGetValue(defined.Id, out var taken)
                    ? [statement, .. taken]
                    : new[] { statement })] })];
        }

        var updatedMethod = WithBlocks(method, blocks);
        if (reader.RetypedBitCarriers.Count > 0)
        {
            updatedMethod = RetypeFloatBitCarrierWeb(updatedMethod, reader.RetypedBitCarriers, trueFloatLocals);
        }

        return updatedMethod;
    }

    private static HashSet<int> CollectTrueFloatLocals(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement, Value: SemanticExpression.Local assignedLoc } a
                && a.Target.Type is TypeConstraint.Float)
            {
                result.Add(assignedLoc.Id);
            }
            else if (statement is SemanticStatement.Return { Value: SemanticExpression.Local retLoc }
                && method.ReturnType is TypeConstraint.Float)
            {
                result.Add(retLoc.Id);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" or "<f" or "<=f" or ">f" or ">=f", Left: var l, Right: var r }:
                        if (l is SemanticExpression.Local ll) result.Add(ll.Id);
                        if (r is SemanticExpression.Local rl) result.Add(rl.Id);
                        break;
                    case SemanticExpression.Unary { Operator: "fneg" or "int_convert" or "uint_convert" or "float_extend" or "float_truncate", Operand: SemanticExpression.Local ul }:
                        result.Add(ul.Id);
                        break;
                    case SemanticExpression.Call { Arguments: { IsDefaultOrEmpty: false } cArgs, ParameterTypes: { IsDefaultOrEmpty: false } cParams }:
                        for (var i = 0; i < cArgs.Length && i < cParams.Length; i++)
                        {
                            if (cArgs[i] is SemanticExpression.Local cl && cParams[i] is TypeConstraint.Float)
                            {
                                result.Add(cl.Id);
                            }
                        }
                        break;
                    case SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } nArgs, ParameterTypes: { IsDefaultOrEmpty: false } nParams }:
                        for (var i = 0; i < nArgs.Length && i < nParams.Length; i++)
                        {
                            if (nArgs[i] is SemanticExpression.Local nl && nParams[i] is TypeConstraint.Float)
                            {
                                result.Add(nl.Id);
                            }
                        }
                        break;
                }
            }
        }

        return result;
    }

    private static ImmutableArray<TypeConstraint> ResolveNewObjectParameterTypes(
        SemanticExpression.NewObject created,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (!created.ParameterTypes.IsDefaultOrEmpty)
        {
            return created.ParameterTypes;
        }

        if (created.Arguments.IsDefaultOrEmpty)
        {
            return default;
        }

        if (!created.Members.IsDefaultOrEmpty)
        {
            var members = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
            for (var i = 0; i < created.Arguments.Length; i++)
            {
                if (i >= created.Members.Length
                    || lookup.FindInstanceFieldByName(created.ObjectType, created.Members[i].Name, context) is not { } memberField)
                {
                    return default;
                }

                members.Add(memberField.Type);
            }

            return members.MoveToImmutable();
        }

        if ((lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(created.ObjectType, created.Arguments.Length) is { IsDefaultOrEmpty: false } ctorParams)
        {
            return ctorParams;
        }

        if (lookup is IValueTypePartLookup parts
            && parts.FindInstanceFieldByLayoutIndex(created.ObjectType, created.Arguments.Length, context) is null)
        {
            var layoutTypes = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
            for (var i = 0; i < created.Arguments.Length; i++)
            {
                if (parts.FindInstanceFieldByLayoutIndex(created.ObjectType, i, context) is not { } field)
                {
                    return default;
                }

                layoutTypes.Add(field.Type);
            }

            return layoutTypes.MoveToImmutable();
        }

        return default;
    }

    /// <summary>
    /// 收集无类型局部（<c>TypeConstraint.Unknown</c>，如 <c>ldp s0, s1</c> 降层产出的 lane 局部）在全方法所有使用点上
    /// 一致要求的标量类型（<c>Float / Integer / Enum</c>），供 <see cref="LaneReader"/> 按真实消费种类校验访存，
    /// 避免在非托管指针上将浮点 lane 误折成同宽整数解引用或整数字段。
    /// </summary>
    private static Dictionary<int, TypeConstraint> CollectExpectedUnknownUseTypes(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var candidates = new Dictionary<int, TypeConstraint?>();

        void Record(SemanticExpression expr, TypeConstraint expected)
        {
            if (expr is not SemanticExpression.Local { Type: TypeConstraint.Unknown } local
                || expected is not (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum))
            {
                return;
            }

            if (!candidates.TryGetValue(local.Id, out var existing))
            {
                candidates[local.Id] = expected;
            }
            else if (existing is not null && !TypeConstraintShape.Same(existing, expected))
            {
                candidates[local.Id] = null;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } returned } && method.ReturnType is not TypeConstraint.Unknown)
            {
                Record(returned, method.ReturnType);
            }

            if (statement is SemanticStatement.Assign { Target: var target, Value: var value } && target.Type is not TypeConstraint.Unknown)
            {
                Record(value, target.Type);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call { Arguments: var args, ParameterTypes: var paramTypes }
                        when !paramTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                        {
                            Record(args[i], paramTypes[i]);
                        }
                        break;
                    case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created
                        when ResolveNewObjectParameterTypes(created, lookup, context) is { IsDefaultOrEmpty: false } newParams:
                        for (var i = 0; i < created.Arguments.Length && i < newParams.Length; i++)
                        {
                            Record(created.Arguments[i], newParams[i]);
                        }
                        break;
                }
            }
        }

        var result = new Dictionary<int, TypeConstraint>();
        foreach (var (id, type) in candidates)
        {
            if (type is not null)
            {
                result[id] = type;
            }
        }

        return result;
    }

    /// <summary>
    /// 识别 ARM64 借用 32/64 位 FP 寄存器搬运 4/8 字节整数/枚举的纯位载体局部集合：
    /// 要求局部类型为 f32 或 f64、未参与任何真实浮点运算/消费，且其纯拷贝连通分量内存在正向同宽整数/枚举生产者或消费者证据
    /// （另一分支赋入同宽整数/枚举、赋给同宽整数/枚举字段、传给同宽整数/枚举形参、或作为 <c>scvtf</c> 整型转浮点输入）。
    /// 没有正向整数证据的浮点局部保持浮点约束，不静默混入整数位。
    /// </summary>
    private static HashSet<int> CollectIntegralBitCarrierLocals(
        SemanticMethod method,
        HashSet<int> trueFloatLocals,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        bool IsMatchingIntegral(TypeConstraint type, int bits) => type switch
        {
            TypeConstraint.Integer { Width: var w } when w == bits => true,
            TypeConstraint.Enum { Underlying.Width: var w } when w == bits => true,
            TypeConstraint.ManagedValue { Type: var key } =>
                lookup.ValueTypeInstanceFields(key, context) is { Length: 1 } f
                && f[0].Key.Name == "value__"
                && f[0].Type is TypeConstraint.Integer { Width: var w } && w == bits,
            _ => false
        };

        var floatCarrierBits = new Dictionary<int, int>();
        var adj = new Dictionary<int, List<int>>();
        var witnessed = new HashSet<int>();

        void AddEdge(int a, int b)
        {
            if (a == b) return;
            if (!adj.TryGetValue(a, out var la)) adj[a] = la = [];
            if (!adj.TryGetValue(b, out var lb)) adj[b] = lb = [];
            la.Add(b);
            lb.Add(a);
        }

        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var val })
            {
                if (dst.Type is TypeConstraint.Float { Width: (32 or 64) and var dstBits })
                {
                    floatCarrierBits[dst.Id] = dstBits;
                    if (val is SemanticExpression.Local src && src.Type is TypeConstraint.Float { Width: var srcBits } && srcBits == dstBits)
                    {
                        floatCarrierBits[src.Id] = srcBits;
                        AddEdge(dst.Id, src.Id);
                    }
                    else if (val is not SemanticExpression.RuntimeIntrinsic && IsMatchingIntegral(val.Type, dstBits))
                    {
                        witnessed.Add(dst.Id);
                    }
                }
            }
            else if (stmt is SemanticStatement.Assign { Target: var slotTarget, Value: SemanticExpression.Local slotVal }
                && slotVal.Type is TypeConstraint.Float { Width: (32 or 64) and var slotBits }
                && IsMatchingIntegral(slotTarget.Type, slotBits))
            {
                floatCarrierBits[slotVal.Id] = slotBits;
                witnessed.Add(slotVal.Id);
            }

            foreach (var node in SemanticExpressionWalk.All(stmt))
            {
                if (node is SemanticExpression.Unary { Operator: "float_convert", Operand: SemanticExpression.Local fl, Type: TypeConstraint.Float }
                    && fl.Type is TypeConstraint.Float { Width: (32 or 64) and var convBits })
                {
                    // ARM64 `scvtf sD/dD, sN/dN`：指令直接把 FP 寄存器里的整数位型转成浮点值，
                    // 该操作数在指令语义上就是整数位载体而非浮点数。
                    floatCarrierBits[fl.Id] = convBits;
                    witnessed.Add(fl.Id);
                }
                else if (node is SemanticExpression.Call { Arguments: { IsDefaultOrEmpty: false } cArgs, ParameterTypes: { IsDefaultOrEmpty: false } cParams })
                {
                    for (var i = 0; i < cArgs.Length && i < cParams.Length; i++)
                    {
                        if (cArgs[i] is SemanticExpression.Local cl && cl.Type is TypeConstraint.Float { Width: (32 or 64) and var cBits } && IsMatchingIntegral(cParams[i], cBits))
                        {
                            floatCarrierBits[cl.Id] = cBits;
                            witnessed.Add(cl.Id);
                        }
                    }
                }
                else if (node is SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } nArgs, ParameterTypes: { IsDefaultOrEmpty: false } nParams })
                {
                    for (var i = 0; i < nArgs.Length && i < nParams.Length; i++)
                    {
                        if (nArgs[i] is SemanticExpression.Local nl && nl.Type is TypeConstraint.Float { Width: (32 or 64) and var nBits } && IsMatchingIntegral(nParams[i], nBits))
                        {
                            floatCarrierBits[nl.Id] = nBits;
                            witnessed.Add(nl.Id);
                        }
                    }
                }
                else if (node is SemanticExpression.Binary { Operator: "==" or "!=", Left: var bl, Right: var br })
                {
                    if (bl is SemanticExpression.Local lLoc && lLoc.Type is TypeConstraint.Float { Width: (32 or 64) and var lBits } && br is SemanticExpression.Constant cR && cR.Type is TypeConstraint.Integer)
                    {
                        floatCarrierBits[lLoc.Id] = lBits;
                        witnessed.Add(lLoc.Id);
                    }
                    else if (br is SemanticExpression.Local rLoc && rLoc.Type is TypeConstraint.Float { Width: (32 or 64) and var rBits } && bl is SemanticExpression.Constant cL && cL.Type is TypeConstraint.Integer)
                    {
                        floatCarrierBits[rLoc.Id] = rBits;
                        witnessed.Add(rLoc.Id);
                    }
                }
            }
        }

        var result = new HashSet<int>();
        var queue = new Queue<int>();
        foreach (var id in witnessed)
        {
            if (floatCarrierBits.ContainsKey(id) && !trueFloatLocals.Contains(id) && result.Add(id))
            {
                queue.Enqueue(id);
            }
        }

        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            if (!adj.TryGetValue(cur, out var neighbors)) continue;
            foreach (var next in neighbors)
            {
                if (floatCarrierBits.TryGetValue(cur, out var cb)
                    && floatCarrierBits.TryGetValue(next, out var nb)
                    && cb == nb
                    && !trueFloatLocals.Contains(next)
                    && result.Add(next))
                {
                    queue.Enqueue(next);
                }
            }
        }

        return result;
    }

    /// <summary>
    /// ARM64 借用 32 位 FP 寄存器在块/汇合之间搬运 4 字节整数/枚举值（非浮点算术参与的纯位载体局部）：
    /// 一旦源头 lane 读恢复出真实的 4 字节整数/枚举类型，沿纯拷贝边将其传播到相邻位载体局部，并把对应 `0f` 清零常量改写为整型/枚举零。
    /// </summary>
    private static SemanticMethod RetypeFloatBitCarrierWeb(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> seedTypes,
        HashSet<int> trueFloatLocals)
    {
        var retyped = new Dictionary<int, TypeConstraint>();
        foreach (var (id, type) in seedTypes)
        {
            if (!trueFloatLocals.Contains(id))
            {
                retyped[id] = type;
            }
        }

        if (retyped.Count == 0)
        {
            return method;
        }

        // 收集所有 `dst:f32 = src:f32` 纯拷贝边，并在非浮点算术局部之间传播真实类型（冲突则不传播）。
        var copyEdges = new List<(int Dst, int Src)>();
        var assignRhs = new Dictionary<int, List<SemanticExpression>>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var val })
            {
                if (!assignRhs.TryGetValue(dst.Id, out var list))
                {
                    assignRhs[dst.Id] = list = [];
                }

                list.Add(val);
                if (dst.Type is TypeConstraint.Float { Width: (32 or 64) and var dstW }
                    && val is SemanticExpression.Local src
                    && src.Type is TypeConstraint.Float { Width: var srcW }
                    && dstW == srcW
                    && dst.Id != src.Id)
                {
                    copyEdges.Add((dst.Id, src.Id));
                }
            }
        }

        bool CompatibleRhs(int id, TypeConstraint targetType)
        {
            var expectedBits = targetType switch
            {
                TypeConstraint.Integer { Width: var w } => w,
                TypeConstraint.Enum { Underlying.Width: var w } => w,
                _ => 32
            };
            if (!assignRhs.TryGetValue(id, out var list))
            {
                return true;
            }

            foreach (var v in list)
            {
                if (v is SemanticExpression.Constant c && IsZeroValue(c))
                {
                    continue;
                }

                if (v is SemanticExpression.Local l && (l.Type is TypeConstraint.Float { Width: var lw } && lw == expectedBits || retyped.ContainsKey(l.Id)))
                {
                    continue;
                }

                if (v.Type is TypeConstraint.Integer { Width: var vw } && vw == expectedBits
                    || v.Type is TypeConstraint.Enum or TypeConstraint.ManagedValue)
                {
                    continue;
                }

                return false;
            }

            return true;
        }

        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (dst, src) in copyEdges)
            {
                if (retyped.TryGetValue(src, out var srcType)
                    && !retyped.ContainsKey(dst)
                    && !trueFloatLocals.Contains(dst)
                    && CompatibleRhs(dst, srcType))
                {
                    retyped[dst] = srcType;
                    changed = true;
                }
                else if (retyped.TryGetValue(dst, out var dstType)
                    && !retyped.ContainsKey(src)
                    && !trueFloatLocals.Contains(src)
                    && CompatibleRhs(src, dstType))
                {
                    retyped[src] = dstType;
                    changed = true;
                }
            }
        }

        var newBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                var cur = stmt;
                if (cur is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Constant zeroConst } a
                    && retyped.TryGetValue(dst.Id, out var newType)
                    && IsZeroValue(zeroConst))
                {
                    cur = a with
                    {
                        Target = dst with { Type = newType },
                        Value = newType is TypeConstraint.ManagedValue
                            ? new SemanticExpression.RuntimeIntrinsic("Default", [], newType, zeroConst.Evidence)
                            : new SemanticExpression.Constant(0, newType, zeroConst.Evidence)
                    };
                }

                cur = SemanticExpressionRewrite.Statement(cur, expr =>
                    expr switch
                    {
                        SemanticExpression.Unary { Operator: "bit_cast", Operand: SemanticExpression.Local bitLoc }
                            when retyped.TryGetValue(bitLoc.Id, out var bitType) => bitLoc with { Type = bitType },
                        SemanticExpression.Local loc when retyped.TryGetValue(loc.Id, out var mappedType) =>
                            loc with { Type = mappedType },
                        _ => expr
                    });
                if (cur is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } tAssign
                    && retyped.TryGetValue(tLoc.Id, out var tMapped))
                {
                    cur = tAssign with { Target = tLoc with { Type = tMapped } };
                }

                outStmts.Add(cur);
            }

            newBlocks.Add(block with { Statements = outStmts.ToImmutable() });
        }

        return WithBlocks(method, newBlocks);
    }

    private static void UpdateIntraBlockDefs(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> intraBlockDefs,
        Dictionary<int, int> assignedCounts)
    {
        var writesMemory = statement is SemanticStatement.StoreIntrinsic
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
            || SemanticExpressionWalk.All(statement).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.memcpy" or "call.memmove" or "call.memset" });
        if (writesMemory && intraBlockDefs.Count > 0)
        {
            foreach (var key in intraBlockDefs.Keys.ToArray())
            {
                if (ReadsMemory(intraBlockDefs[key]))
                {
                    intraBlockDefs.Remove(key);
                }
            }
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var byRefId in SemanticFlow.ByRefLocals(root))
            {
                InvalidateLocalInDefs(intraBlockDefs, byRefId);
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            var prev = intraBlockDefs.GetValueOrDefault(target.Id);
            InvalidateLocalInDefs(intraBlockDefs, target.Id);
            if (assignedCounts.GetValueOrDefault(target.Id) >= 2 && !HasSideEffect(value))
            {
                var selfRefs = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(l => l.Id == target.Id);
                if (!selfRefs)
                {
                    intraBlockDefs[target.Id] = value;
                }
                else if (value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [SemanticExpression.Local { Id: var hostId }, var laneIdx, var inserted] } ins
                    && hostId == target.Id
                    && !SemanticExpressionWalk.All(inserted).OfType<SemanticExpression.Local>().Any(l => l.Id == target.Id))
                {
                    intraBlockDefs[target.Id] = prev is not null
                        ? ins with { Arguments = [prev, laneIdx, inserted] }
                        : ins with { Arguments = [new SemanticExpression.Unknown("prior-value", null, ins.Type, ins.Evidence), laneIdx, inserted] };
                }
            }
        }

        static void InvalidateLocalInDefs(Dictionary<int, SemanticExpression> map, int localId)
        {
            map.Remove(localId);
            foreach (var key in map.Keys.ToArray())
            {
                if (SemanticExpressionWalk.All(map[key]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
                {
                    map.Remove(key);
                }
            }
        }

        static bool ReadsMemory(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(n =>
                n is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
                    or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] });

        static bool HasSideEffect(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(n =>
                n is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] });
    }

    /// <summary>
    /// IL2CPP_TRACE_LANEREAD=1：这一趟之后还留着的每条 lane 读——卡在哪一步（原因码）、它的底座是什么（种类、类型、宽读证据、局部的定义）。
    /// </summary>
    private static readonly bool TraceLaneReads = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEREAD") == "1";

    /// <summary>
    /// 一次 lane 读：<c>load.compound_part(v, k)</c>，或两寄存器值的第 k 个寄存器字 <c>load.register_lane(v, k)</c>（8 字节一格；
    /// 降层自 dv174 起只这样写第二个寄存器，这一趟以前只认前一种，寄存器字的用处——<c>(int)lane</c>、交给 int 形参、<c>lane &gt;&gt; 32</c>——一个也解不到）。
    /// </summary>
    /// <summary>
    /// 标量替换（SROA）：一个局部（非取址、非 lambda 捕获）的所有写都是按 lane 插入（<c>insert.compound_part</c> 链或 0/Default），
    /// 且全方法所有读都是 <c>load.compound_part(v, k)</c>（不含整颗逃逸使用）时，为每条被读的 lane 分配独立标量局部，
    /// 把每条打包赋值拆成各 lane 的独立赋值，并把每次 lane 读换成对应标量局部。
    /// 通用消除 Clang SLP 向量化跨控制流汇合产生的打包向量局部。
    /// </summary>
    private static SemanticMethod SplitPackedVectorLocals(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IConstantMemoryReader? memory,
        ref int folded)
    {
        var resolver = new AccessPathResolver(lookup, context);
        var defs = new Dictionary<int, List<SemanticExpression>>();
        var laneReads = new Dictionary<int, HashSet<long>>();
        var disqualified = new HashSet<int>();
        var nextLocal = 0;

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!defs.TryGetValue(target.Id, out var list))
                    {
                        defs[target.Id] = list = [];
                    }

                    list.Add(value);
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
        }

        // 检查每一次使用：允许作为 load.compound_part(v, constK) 的第一实参；
        // 另外 ARM64 上把 SIMD 打包局部直接写进严格 4 字节标量/枚举目标（非宽写，无 >4 字节 WideAccessEvidence）
        // 或传给严格 4 字节形参（Call / NewObject）在硬件上等价于读取 lane 0（低 32 位），也记为 lane 0 读；任何其它整颗逃逸读淘汰该局部。
        var laneWidths = new Dictionary<int, int>();
        var consumerLaneTypes = new Dictionary<int, Dictionary<long, TypeConstraint>>();
        void RecordConsumerType(int id, long lane, TypeConstraint consumerType)
        {
            if (consumerType is TypeConstraint.Unknown)
            {
                return;
            }

            if (!consumerLaneTypes.TryGetValue(id, out var map))
            {
                consumerLaneTypes[id] = map = [];
            }

            if (!map.TryGetValue(lane, out var existing))
            {
                map[lane] = consumerType;
            }
            else if (existing is TypeConstraint.Enum && consumerType is TypeConstraint.Integer)
            {
                map[lane] = consumerType;
            }
        }

        void RecordLane(int id, long lane, int width)
        {
            if (laneWidths.TryGetValue(id, out var existing) && existing != width)
            {
                disqualified.Add(id);
                return;
            }

            laneWidths[id] = width;
            if (!laneReads.TryGetValue(id, out var lanes))
            {
                laneReads[id] = lanes = [];
            }

            lanes.Add(lane);
        }

        bool IsFourByteNewObjectArg(SemanticExpression.NewObject newObj, int argIndex)
        {
            if (!newObj.ParameterTypes.IsDefaultOrEmpty && argIndex < newObj.ParameterTypes.Length)
            {
                return resolver.SlotWidth(newObj.ParameterTypes[argIndex]) == 4;
            }

            // HFA 构造（如 new Vector3(x, y, z) / new Quaternion(...)）有时未填 ParameterTypes：
            // 当结构体布局完整、字段数等于实参数且全部字段都是 4 字节浮点时，按顺序每格即 4 字节标量参数。
            return newObj.Members.IsDefaultOrEmpty
                && lookup.CompleteUnboxedInstanceFields(newObj.ObjectType, context) is { Count: > 0 } fields
                && fields.Count == newObj.Arguments.Length
                && fields.All(f => f.Field.Type is TypeConstraint.Float { Width: 32 });
        }

        // 先预扫所有带显式 load.compound_part(v, k) 的局部，避免因声明/使用顺序遗漏窄标为 f32 的多 lane 打包局部。
        var explicitLaneReadLocals = new HashSet<int>();
        var hasHighLaneRead = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local baseLocal, SemanticExpression.Constant laneConst]
                        }
                        && AccessPathFacts.TryInteger(laneConst, out var lane)
                        && lane >= 0)
                    {
                        explicitLaneReadLocals.Add(baseLocal.Id);
                        if (lane >= 1)
                        {
                            hasHighLaneRead.Add(baseLocal.Id);
                        }
                    }
                }
            }
        }

        var copyEdges = new Dictionary<int, HashSet<int>>();
        var copySources = new Dictionary<int, HashSet<int>>();
        bool IsPackedDirectFloat(SemanticExpression.Local loc) =>
            loc.Type is TypeConstraint.Float { Width: >= 64 }
            || loc.Type is TypeConstraint.Float && hasHighLaneRead.Contains(loc.Id);
        static bool IsPackableCopyLocal(SemanticExpression.Local loc) =>
            loc.Type is TypeConstraint.Float { Width: >= 64 } or TypeConstraint.Unknown;

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                var laneReadCount = new Dictionary<int, int>();
                void CountAllowed(int id) => laneReadCount[id] = laneReadCount.GetValueOrDefault(id) + 1;

                // 打包局部之间的纯拷贝 `assign dst = src`（如 `t1606 = v2#857`、`v0#1412 = t1606`）：
                // 记为拷贝边而非整颗逃逸读；若 dst 最终被淘汰或未拆，再反向淘汰 src。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local copyTarget,
                        Value: SemanticExpression.Local copySource
                    }
                    && copyTarget.Id != copySource.Id
                    && IsPackableCopyLocal(copyTarget)
                    && IsPackableCopyLocal(copySource))
                {
                    CountAllowed(copySource.Id);
                    if (!copyEdges.TryGetValue(copySource.Id, out var targets))
                    {
                        copyEdges[copySource.Id] = targets = [];
                    }

                    targets.Add(copyTarget.Id);
                    if (!copySources.TryGetValue(copyTarget.Id, out var sources))
                    {
                        copySources[copyTarget.Id] = sources = [];
                    }

                    sources.Add(copySource.Id);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local baseLocal, SemanticExpression.Constant laneConst]
                        } laneIntrinsic
                        && AccessPathFacts.TryInteger(laneConst, out var lane)
                        && lane >= 0)
                    {
                        var width = laneIntrinsic.AccessWidth > 0
                            ? laneIntrinsic.AccessWidth
                            : (resolver.SlotWidth(laneIntrinsic.Type) is 8 ? 8 : 4);
                        CountAllowed(baseLocal.Id);
                        explicitLaneReadLocals.Add(baseLocal.Id);
                        RecordLane(baseLocal.Id, lane, width);
                        RecordConsumerType(baseLocal.Id, lane, laneIntrinsic.Type);
                    }
                }

                // 严格 4 字节标量/枚举目标的直接赋值（如 `this.PreferredUpdate = v0#193`）：低 4 字节即 lane 0。
                // 若目标带 >4 字节宽写证据（如尚未被 SliceLeftoverStores 切开的 `str d0, [this, #f0]`），整条 8/16 字节都要写，绝不能当单 lane 0 读！
                if (statement is SemanticStatement.Assign { Target: var directTarget, Value: SemanticExpression.Local directVal } directAssign
                    && IsPackedDirectFloat(directVal)
                    && resolver.SlotWidth(directTarget.Type) == 4
                    && !(WideAccessEvidence.Read(directTarget.Evidence) is { Width: > 4 })
                    && !(WideAccessEvidence.Read(directAssign.Evidence) is { Width: > 4 }))
                {
                    CountAllowed(directVal.Id);
                    RecordLane(directVal.Id, 0, 4);
                    RecordConsumerType(directVal.Id, 0, directTarget.Type);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Call { Arguments: { IsDefaultOrEmpty: false } cArgs, ParameterTypes: { IsDefaultOrEmpty: false } cParams })
                    {
                        for (var idx = 0; idx < cArgs.Length && idx < cParams.Length; idx++)
                        {
                            if (cArgs[idx] is SemanticExpression.Local argLoc
                                && IsPackedDirectFloat(argLoc)
                                && resolver.SlotWidth(cParams[idx]) == 4)
                            {
                                CountAllowed(argLoc.Id);
                                RecordLane(argLoc.Id, 0, 4);
                                RecordConsumerType(argLoc.Id, 0, cParams[idx]);
                            }
                        }
                    }
                    else if (node is SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } nArgs } newObj)
                    {
                        for (var idx = 0; idx < nArgs.Length; idx++)
                        {
                            if (nArgs[idx] is SemanticExpression.Local argLoc
                                && IsPackedDirectFloat(argLoc)
                                && IsFourByteNewObjectArg(newObj, idx))
                            {
                                CountAllowed(argLoc.Id);
                                RecordLane(argLoc.Id, 0, 4);
                                if (!newObj.ParameterTypes.IsDefaultOrEmpty && idx < newObj.ParameterTypes.Length)
                                {
                                    RecordConsumerType(argLoc.Id, 0, newObj.ParameterTypes[idx]);
                                }
                            }
                        }
                    }
                }

                // 统计语句内每个局部的非赋值目标总出现次数；若多于允许的 lane 读次数，说明存在整颗逃逸读，淘汰该局部。
                var totalReadCount = new Dictionary<int, int>();
                var skippedAssignTarget = false;
                var assignTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local t } ? t : null;
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Local local)
                    {
                        if (!skippedAssignTarget && assignTarget is not null && ReferenceEquals(local, assignTarget))
                        {
                            skippedAssignTarget = true;
                            continue;
                        }

                        totalReadCount[local.Id] = totalReadCount.GetValueOrDefault(local.Id) + 1;
                    }
                }

                foreach (var (id, total) in totalReadCount)
                {
                    if (total > laneReadCount.GetValueOrDefault(id))
                    {
                        disqualified.Add(id);
                    }
                }
            }
        }

        // 沿打包局部拷贝边做不动点反向传播：
        // 1) dst 被淘汰（或缺少定义）则 src 也被淘汰；
        // 2) dst 的显式 lane 读集合 / lane 宽沿拷贝边反向传给 src，形成整张打包拷贝网。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (src, targets) in copyEdges)
            {
                if (disqualified.Contains(src))
                {
                    continue;
                }

                foreach (var dst in targets)
                {
                    if (disqualified.Contains(dst) || !defs.ContainsKey(dst))
                    {
                        changed |= disqualified.Add(src);
                        break;
                    }

                    if (explicitLaneReadLocals.Contains(dst))
                    {
                        changed |= explicitLaneReadLocals.Add(src);
                    }

                    if (laneWidths.TryGetValue(dst, out var dstWidth) && laneReads.TryGetValue(dst, out var dstLanes))
                    {
                        foreach (var lane in dstLanes)
                        {
                            var had = laneReads.TryGetValue(src, out var existingLanes) && existingLanes.Contains(lane);
                            RecordLane(src, lane, dstWidth);
                            if (disqualified.Contains(src))
                            {
                                changed = true;
                                break;
                            }

                            if (!had)
                            {
                                changed = true;
                            }
                        }

                        if (disqualified.Contains(src))
                        {
                            break;
                        }
                    }
                }
            }
        }

        // 筛选所有可完全标量化的打包/SIMD 局部网（至少包含 1 个多定义汇合局部——纯单定义链仍由后面的 LaneReader 处理，
        // 保留常量内联）：每名成员均有显式 lane 读到达、无整颗逃逸读、整棵表达式可证无副作用，且所有定义（含成员间拷贝）
        // 都能按统一 lane 宽抽出纯标量值。通过不动点裁剪保证网内拷贝边两端同时拆或同时不拆。
        var candidates = new HashSet<int>();
        foreach (var (localId, lanes) in laneReads)
        {
            if (!disqualified.Contains(localId)
                && explicitLaneReadLocals.Contains(localId)
                && lanes.Count > 0
                && laneWidths.ContainsKey(localId)
                && defs.TryGetValue(localId, out var localDefs)
                && localDefs.Count >= 1
                && localDefs.All(def => IsPurePackedTree(def, allowSingleLaneField: lanes.Count == 1, memory: memory)))
            {
                candidates.Add(localId);
            }
        }

        // 检查某候选局部的每个定义：若定义是另一名仍在候选集里的局部（拷贝边），记作透传；否则必须能直接按 lane 抽出标量。
        var inferredLaneTypes = new Dictionary<int, Dictionary<long, TypeConstraint>>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var localId in candidates.ToArray())
            {
                if (copyEdges.TryGetValue(localId, out var targets) && targets.Any(t => !candidates.Contains(t)))
                {
                    candidates.Remove(localId);
                    changed = true;
                    continue;
                }

                var laneWidth = laneWidths[localId];
                var lanes = laneReads[localId];
                var localDefs = defs[localId];
                if (!inferredLaneTypes.TryGetValue(localId, out var laneTypes))
                {
                    inferredLaneTypes[localId] = laneTypes = [];
                }

                var consumerTypesForLocal = consumerLaneTypes.GetValueOrDefault(localId);
                var ok = true;
                foreach (var def in localDefs)
                {
                    if (def is SemanticExpression.Local srcLoc && candidates.Contains(srcLoc.Id))
                    {
                        if (inferredLaneTypes.TryGetValue(srcLoc.Id, out var srcTypes))
                        {
                            foreach (var lane in lanes)
                            {
                                if (srcTypes.TryGetValue(lane, out var st)
                                    && (!laneTypes.TryGetValue(lane, out var cur)
                                        || (cur is TypeConstraint.Unknown && st is not TypeConstraint.Unknown)
                                        || (cur is TypeConstraint.Integer && st is TypeConstraint.Float)))
                                {
                                    laneTypes[lane] = st;
                                    changed = true;
                                }
                            }
                        }

                        continue;
                    }

                    foreach (var lane in lanes)
                    {
                        var expected = consumerTypesForLocal?.GetValueOrDefault(lane);
                        if (TryExtractPackedLane(def, lane, laneWidth, resolver, lookup, context, expected, memory) is not { } extracted)
                        {
                            ok = false;
                            break;
                        }

                        var isZeroFallback = def is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 };
                        if (!laneTypes.TryGetValue(lane, out var curType)
                            || (!isZeroFallback
                                && ((curType is TypeConstraint.Unknown && extracted.Type is not TypeConstraint.Unknown)
                                    || (curType is TypeConstraint.Integer && extracted.Type is TypeConstraint.Float))))
                        {
                            laneTypes[lane] = extracted.Type;
                            changed = true;
                        }
                    }

                    if (!ok)
                    {
                        break;
                    }
                }

                if (!ok)
                {
                    candidates.Remove(localId);
                    changed = true;
                }
            }
        }

        // 仅保留至少包含 1 个多定义汇合局部（defs.Count >= 2）的连通分量：避免把纯单定义链提前从 LaneReader 截胡。
        var visitedComp = new HashSet<int>();
        var keepCandidates = new HashSet<int>();
        foreach (var seed in candidates)
        {
            if (!visitedComp.Add(seed))
            {
                continue;
            }

            var comp = new List<int>();
            var queue = new Queue<int>();
            queue.Enqueue(seed);
            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                comp.Add(cur);
                if (copyEdges.TryGetValue(cur, out var outs))
                {
                    foreach (var next in outs)
                    {
                        if (candidates.Contains(next) && visitedComp.Add(next))
                        {
                            queue.Enqueue(next);
                        }
                    }
                }

                if (copySources.TryGetValue(cur, out var ins))
                {
                    foreach (var prev in ins)
                    {
                        if (candidates.Contains(prev) && visitedComp.Add(prev))
                        {
                            queue.Enqueue(prev);
                        }
                    }
                }
            }

            if (comp.Any(id => defs[id].Count >= 2)
                && comp.Any(id => laneReads[id].Any(lane => lane > 0) || defs[id].Any(def => def is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "load.unknown" or "load.compound" }))
                && comp.All(id => laneReads[id].All(lane => inferredLaneTypes.TryGetValue(id, out var map) && map.ContainsKey(lane))))
            {
                keepCandidates.UnionWith(comp);
            }
        }

        var splitMap = new Dictionary<int, Dictionary<long, SemanticExpression.Local>>();
        var splitLaneTypes = new Dictionary<int, Dictionary<long, TypeConstraint>>();
        var splitLaneWidth = new Dictionary<int, int>();
        foreach (var localId in keepCandidates)
        {
            var lanes = laneReads[localId];
            var laneTypes = inferredLaneTypes[localId];
            var orderedLanes = lanes.OrderBy(l => l).ToArray();
            var perLane = new Dictionary<long, SemanticExpression.Local>();
            foreach (var lane in orderedLanes)
            {
                var laneType = laneTypes[lane];
                perLane[lane] = new SemanticExpression.Local(nextLocal++, null, laneType, laneType.Evidence);
            }

            splitMap[localId] = perLane;
            splitLaneTypes[localId] = laneTypes;
            splitLaneWidth[localId] = laneWidths[localId];
        }

        if (splitMap.Count == 0)
        {
            return method;
        }

        var localFolded = 0;
        var newBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && splitMap.TryGetValue(target.Id, out var perLane))
                {
                    blockChanged = true;
                    localFolded++;
                    var laneTypesForTarget = splitLaneTypes[target.Id];
                    var widthForTarget = splitLaneWidth[target.Id];
                    foreach (var (lane, laneLocal) in perLane.OrderBy(kv => kv.Key))
                    {
                        var extracted = value is SemanticExpression.Local srcLoc
                            && splitMap.TryGetValue(srcLoc.Id, out var srcPerLane)
                            && srcPerLane.TryGetValue(lane, out var srcLaneLocal)
                                ? srcLaneLocal
                                : TryExtractPackedLane(value, lane, widthForTarget, resolver, lookup, context, laneTypesForTarget[lane], memory)!;
                        outStmts.Add(new SemanticStatement.Assign(laneLocal, extracted, assign.Evidence));
                    }

                    continue;
                }

                var currentStmt = statement;
                if (currentStmt is SemanticStatement.Assign { Target: var directAssignTarget, Value: SemanticExpression.Local directValLoc } directAssignStmt
                    && IsPackedDirectFloat(directValLoc)
                    && resolver.SlotWidth(directAssignTarget.Type) == 4
                    && !(WideAccessEvidence.Read(directAssignTarget.Evidence) is { Width: > 4 })
                    && !(WideAccessEvidence.Read(directAssignStmt.Evidence) is { Width: > 4 })
                    && splitMap.TryGetValue(directValLoc.Id, out var directPerLane)
                    && directPerLane.TryGetValue(0, out var lane0Local))
                {
                    localFolded++;
                    currentStmt = directAssignStmt with { Value = lane0Local };
                }

                var rewritten = SemanticExpressionRewrite.Statement(currentStmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [SemanticExpression.Local baseLocal, SemanticExpression.Constant laneConst]
                        }
                        && splitMap.TryGetValue(baseLocal.Id, out var perLane)
                        && AccessPathFacts.TryInteger(laneConst, out var lane)
                        && perLane.TryGetValue(lane, out var scalarLocal))
                    {
                        localFolded++;
                        return scalarLocal;
                    }

                    if (expr is SemanticExpression.Call { Arguments: { IsDefaultOrEmpty: false } callArgs, ParameterTypes: { IsDefaultOrEmpty: false } callParams } callExpr)
                    {
                        ImmutableArray<SemanticExpression>.Builder? builder = null;
                        for (var idx = 0; idx < callArgs.Length && idx < callParams.Length; idx++)
                        {
                            if (callArgs[idx] is SemanticExpression.Local argLoc
                                && IsPackedDirectFloat(argLoc)
                                && resolver.SlotWidth(callParams[idx]) == 4
                                && splitMap.TryGetValue(argLoc.Id, out var argPerLane)
                                && argPerLane.TryGetValue(0, out var argLane0))
                            {
                                (builder ??= callArgs.ToBuilder())[idx] = argLane0;
                                localFolded++;
                            }
                        }

                        if (builder is not null)
                        {
                            return callExpr with { Arguments = builder.ToImmutable() };
                        }
                    }

                    if (expr is SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } newObjArgs } newObjExpr)
                    {
                        ImmutableArray<SemanticExpression>.Builder? builder = null;
                        for (var idx = 0; idx < newObjArgs.Length; idx++)
                        {
                            if (newObjArgs[idx] is SemanticExpression.Local argLoc
                                && IsPackedDirectFloat(argLoc)
                                && IsFourByteNewObjectArg(newObjExpr, idx)
                                && splitMap.TryGetValue(argLoc.Id, out var argPerLane)
                                && argPerLane.TryGetValue(0, out var argLane0))
                            {
                                (builder ??= newObjArgs.ToBuilder())[idx] = argLane0;
                                localFolded++;
                            }
                        }

                        if (builder is not null)
                        {
                            return newObjExpr with { Arguments = builder.ToImmutable() };
                        }
                    }

                    return expr;
                });
                blockChanged |= !ReferenceEquals(rewritten, statement);
                outStmts.Add(rewritten);
            }

            newBlocks.Add(blockChanged ? block with { Statements = outStmts.ToImmutable() } : block);
        }

        folded += localFolded;
        return WithBlocks(method, newBlocks);
    }

    private static bool IsPureWideBase(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Field field => field.Receiver is null || IsPureWideBase(field.Receiver),
        SemanticExpression.ArrayElement element => IsPureWideBase(element.Array)
            && IsPureWideBase(element.Index)
            && (element.Second is null || IsPureWideBase(element.Second)),
        SemanticExpression.Unary { Operator: "cast" or "truncate" or "zero_extend" or "sign_extend", Operand: var inner } => IsPureWideBase(inner),
        SemanticExpression.Binary { Operator: "+" or "-" or "*" or "<<" or ">>" or ">>u" or "&" or "|", Left: var l, Right: var r } =>
            IsPureWideBase(l) && IsPureWideBase(r),
        _ => false
    };

    private static ulong? TryRodataAddress(ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.Length == 1 && SemanticConstants.TryInt64(arguments[0], out var direct))
        {
            return unchecked((ulong)direct);
        }

        if (arguments.Length == 2
            && SemanticConstants.TryInt64(arguments[0], out var page)
            && SemanticConstants.TryInt64(arguments[1], out var disp))
        {
            return unchecked((ulong)page + (ulong)disp);
        }

        return null;
    }

    private static bool IsPurePackedTree(SemanticExpression expression, bool allowSingleLaneField = false, IConstantMemoryReader? memory = null) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { Length: 1 or 2 } roArgs } roLoad
            when memory is not null && TryRodataAddress(roArgs) is { } roAddr && memory.IsReadOnly(roAddr, roLoad.AccessWidth > 0 ? roLoad.AccessWidth : 8) => true,
        SemanticExpression.Field field when WideAccessEvidence.Read(field.Evidence) is { Width: >= 2 } =>
            field.Receiver is null || IsPureWideBase(field.Receiver),
        SemanticExpression.Field field when allowSingleLaneField =>
            field.Receiver is null || IsPureWideBase(field.Receiver),
        SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } => true,
        SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, SemanticExpression.Constant, var inserted] } =>
            IsPurePackedTree(host, allowSingleLaneField, memory) && IsPurePackedTree(inserted, allowSingleLaneField, memory),
        SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var t, var f] } =>
            IsPurePackedTree(cond, allowSingleLaneField, memory) && IsPurePackedTree(t, allowSingleLaneField, memory) && IsPurePackedTree(f, allowSingleLaneField, memory),
        SemanticExpression.Unary { Operand: var op } => IsPurePackedTree(op, allowSingleLaneField, memory),
        SemanticExpression.Binary { Left: var l, Right: var r } => IsPurePackedTree(l, allowSingleLaneField, memory) && IsPurePackedTree(r, allowSingleLaneField, memory),
        _ => false
    };

    private static SemanticExpression? TryExtractPackedLane(
        SemanticExpression expression,
        long lane,
        int laneWidth,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        TypeKey context,
        TypeConstraint? expectedType,
        IConstantMemoryReader? memory = null)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { Length: 1 or 2 } roArgs } roLoad
                when memory is not null
                    && TryRodataAddress(roArgs) is { } roAddr
                    && memory.TryRead(unchecked(roAddr + (ulong)(lane * laneWidth)), laneWidth, out var roBytes)
                    && roBytes.Length >= laneWidth:
            {
                var decodeType = expectedType ?? new TypeConstraint.Integer(laneWidth * 8, Signedness.Signed, roLoad.Evidence);
                return ValueImageDecoding.Literal(decodeType, roBytes.AsSpan(0, laneWidth), lookup, context, roLoad.Evidence);
            }
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var indexExpr, var inserted] }
                when AccessPathFacts.TryInteger(indexExpr, out var at):
                if (at == lane)
                {
                    return inserted;
                }

                return TryExtractPackedLane(host, lane, laneWidth, resolver, lookup, context, expectedType, memory);
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var t, var f] } select:
                if (TryExtractPackedLane(t, lane, laneWidth, resolver, lookup, context, expectedType, memory) is { } lt
                    && TryExtractPackedLane(f, lane, laneWidth, resolver, lookup, context, expectedType, memory) is { } lf)
                {
                    return select with { Arguments = [cond, lt, lf], Type = lt.Type is not TypeConstraint.Unknown ? lt.Type : lf.Type };
                }

                return null;
            case SemanticExpression.Field field when WideAccessEvidence.Read(field.Evidence) is { Width: var wideWidth, Offset: var wideOffset }:
            {
                var unit = resolver.SlotWidth(field.Type) ?? 0;
                if (unit is not (1 or 2 or 4 or 8) || unit != laneWidth || (lane + 1) * unit > wideWidth)
                {
                    return null;
                }

                if (lane == 0)
                {
                    return field;
                }

                if (field.IsStatic)
                {
                    return lookup is IStaticFieldLookup statics
                        && statics.FindStaticField(field.Key.DeclaringType, wideOffset + lane * unit) is { } nextStatic
                        && resolver.SlotWidth(nextStatic.Type) == unit
                        && (nextStatic.Type is TypeConstraint.Float) == (field.Type is TypeConstraint.Float)
                            ? new SemanticExpression.Field(nextStatic.Key, null, true, nextStatic.Type, field.Evidence)
                            : null;
                }

                if (field.Receiver is not { } receiver)
                {
                    return null;
                }

                var holder = receiver.Type switch
                {
                    TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
                    TypeConstraint.ManagedReference { Type: { } r } => r,
                    TypeConstraint.ManagedByRef { Type: { } b } when resolver.IsValueOwner(b) => b,
                    _ => null
                };
                if (holder is not { } owner)
                {
                    return null;
                }

                var start = resolver.IsValueOwner(owner)
                    ? resolver.OffsetOf(owner, field.Key.Name)
                    : (lookup.InstanceFieldOffset(field.Key) ?? resolver.OffsetOf(owner, field.Key.Name));
                if (start is not { } fieldStart)
                {
                    return null;
                }

                // 宽读可能跨越嵌套值类型边界（如 `ldr d2, [bounds, #8]` 读 Bounds.m_Center.z [8..12) + m_Extents.x [12..16)）：
                // 若目标偏移超出当前接收者，沿外层嵌套值类型字段链向上累加偏移再向下解析目标叶子字段。
                var currentReceiver = receiver;
                var currentOwner = owner;
                var currentOffset = fieldStart + lane * unit;
                for (var depth = 0; depth < 6; depth++)
                {
                    if (lookup.FindInstanceField(currentOwner, currentOffset, context) is { } nextInstance)
                    {
                        if (resolver.SlotWidth(nextInstance.Type) == unit
                            && (nextInstance.Type is TypeConstraint.Float) == (field.Type is TypeConstraint.Float))
                        {
                            return new SemanticExpression.Field(nextInstance.Key, currentReceiver, false, nextInstance.Type, field.Evidence);
                        }

                        if (nextInstance.Type is TypeConstraint.ManagedValue { Type: var nestedVal }
                            && lookup.IsValueType(nestedVal, context) is true
                            && TryExtractValueFieldAtOffset(
                                new SemanticExpression.Field(nextInstance.Key, currentReceiver, false, nextInstance.Type, field.Evidence),
                                nestedVal,
                                0,
                                unit,
                                resolver,
                                lookup,
                                context) is { } nestedLeaf
                            && (nestedLeaf.Type is TypeConstraint.Float) == (field.Type is TypeConstraint.Float))
                        {
                            return nestedLeaf;
                        }
                    }

                    if (lookup.IsValueType(currentOwner, context) is true
                        && TryExtractValueFieldAtOffset(currentReceiver, currentOwner, currentOffset, unit, resolver, lookup, context) is { } valueLeaf
                        && (valueLeaf.Type is TypeConstraint.Float) == (field.Type is TypeConstraint.Float))
                    {
                        return valueLeaf;
                    }

                    if (currentReceiver is not SemanticExpression.Field { IsStatic: false, Receiver: { } outerReceiver } outerField)
                    {
                        break;
                    }

                    var outerHolder = outerReceiver.Type switch
                    {
                        TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
                        TypeConstraint.ManagedReference { Type: { } r } => r,
                        TypeConstraint.ManagedByRef { Type: { } b } when resolver.IsValueOwner(b) => b,
                        _ => null
                    };
                    if (outerHolder is not { } outerOwner)
                    {
                        break;
                    }

                    var outerStart = resolver.IsValueOwner(outerOwner)
                        ? resolver.OffsetOf(outerOwner, outerField.Key.Name)
                        : (lookup.InstanceFieldOffset(outerField.Key) ?? resolver.OffsetOf(outerOwner, outerField.Key.Name));
                    if (outerStart is not { } outerFieldStart)
                    {
                        break;
                    }

                    currentOffset += outerFieldStart;
                    currentReceiver = outerReceiver;
                    currentOwner = outerOwner;
                }

                return null;
            }
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) && bits == 0:
                return expectedType switch
                {
                    TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0.0, expectedType, constant.Evidence),
                    TypeConstraint.Float => new SemanticExpression.Constant(0f, expectedType, constant.Evidence),
                    TypeConstraint.Integer or TypeConstraint.Enum => new SemanticExpression.Constant(0, expectedType, constant.Evidence),
                    _ => new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence), constant.Evidence)
                };
            case SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } zero:
                return expectedType switch
                {
                    TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0.0, expectedType, zero.Evidence),
                    TypeConstraint.Float => new SemanticExpression.Constant(0f, expectedType, zero.Evidence),
                    TypeConstraint.Integer or TypeConstraint.Enum => new SemanticExpression.Constant(0, expectedType, zero.Evidence),
                    _ => new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, zero.Evidence), zero.Evidence)
                };
            case { Type: TypeConstraint.ManagedValue { Type: var valueOwner } } valueExpr
                when lookup.IsValueType(valueOwner, context) is true:
                return TryExtractValueFieldAtOffset(valueExpr, valueOwner, lane * laneWidth, laneWidth, resolver, lookup, context);
            case { Type: TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum } scalarExpr
                when lane == 0 && resolver.SlotWidth(scalarExpr.Type) == laneWidth:
                return scalarExpr;
            default:
                return null;
        }
    }

    private static SemanticExpression? TryExtractValueFieldAtOffset(
        SemanticExpression current,
        TypeKey owner,
        long targetOffset,
        int width,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var remaining = targetOffset;
        var currentOwner = owner;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(currentOwner, remaining, context) is { } direct)
            {
                var member = new SemanticExpression.Field(direct.Key, current, false, direct.Type, current.Evidence);
                if (resolver.SlotWidth(direct.Type) == width)
                {
                    return member;
                }

                if (direct.Type is TypeConstraint.ManagedValue { Type: var nested } && lookup.IsValueType(nested, context) is true)
                {
                    current = member;
                    currentOwner = nested;
                    remaining = 0;
                    continue;
                }

                return null;
            }

            if (lookup.CompleteUnboxedInstanceFields(currentOwner, context) is not { Count: > 0 } fields)
            {
                return null;
            }

            var covering = fields.FirstOrDefault(entry =>
                entry.Offset <= remaining
                && entry.Field.Type is TypeConstraint.ManagedValue { Type: var inner }
                && lookup.UnboxedInstanceSize(inner, context) is { } innerSize
                && remaining + width <= entry.Offset + innerSize);
            if (covering.Field is null || covering.Field.Type is not TypeConstraint.ManagedValue { Type: var coveringOwner })
            {
                return null;
            }

            current = new SemanticExpression.Field(covering.Field.Key, current, false, covering.Field.Type, current.Evidence);
            currentOwner = coveringOwner;
            remaining -= covering.Offset;
        }

        return null;
    }

    private static TypeConstraint.Float? TryScalarFloat32(SemanticExpression value)
    {
        if (value.Type is TypeConstraint.Float { Width: 32 } direct)
        {
            return direct;
        }

        if (value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] })
        {
            var tf = TryScalarFloat32(t);
            var ff = TryScalarFloat32(f);
            if (tf is not null && (ff is not null || IsZeroValue(f)))
            {
                return tf;
            }

            if (ff is not null && IsZeroValue(t))
            {
                return ff;
            }
        }

        return null;
    }

    private static bool IsLaneRead(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [_, SemanticExpression.Constant] };

    private static bool IsFieldOfInsert(SemanticExpression expression) =>
        expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } };

    private static bool IsScalarConvertOfPacked(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "float_convert" or "int_convert" or "uint_convert",
            Operand: { Type: TypeConstraint.ManagedValue or TypeConstraint.Float { Width: >= 64 } } or SemanticExpression.Binary
        };

    private static bool IsPackedVectorLoadCandidate(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown",
            Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: >= 64 } }, SemanticExpression.Constant]
        };

    private sealed class LaneReader(IInstanceFieldLookup lookup, AccessPathResolver resolver, AddressEvaluator evaluator, TypeKey context)
    {
        private const int MaxDepth = 16;

        /// <summary>改写一句的过程中临时放着的 lane 读（见 <see cref="Rewrite"/>），出这一趟之前都改回原名。</summary>
        private const string Held = "load.compound_part.held";

        /// <summary>同上，原来是寄存器字读（<c>load.register_lane</c>）的那种：改回时名字不能弄混。</summary>
        private const string HeldRegister = "load.register_lane.held";

        /// <summary>同上，原来是对打包浮点向量的字节偏移读（<c>load.unknown(v:f64, 4)</c>）。</summary>
        private const string HeldUnknown = "load.unknown.held";

        /// <summary>单赋值定义为 <c>insert.compound_part</c> / <c>arm64.lane_splat</c> 的打包向量局部。</summary>
        public IReadOnlySet<int> PackedVectorLocals { get; init; } = new HashSet<int>();

        /// <summary>具有正向 4 字节整数/枚举证据且未参与真实浮点运算的 f32 位载体局部集合。</summary>
        public IReadOnlySet<int> IntegralBitCarrierLocals { get; init; } = new HashSet<int>();

        /// <summary>无类型局部（如 <c>ldp s0, s1</c> 产出的 <c>Unknown</c> 局部）在全部使用点上一致要求的标量类型。</summary>
        public IReadOnlyDictionary<int, TypeConstraint> ExpectedUnknownUseTypes { get; init; } = ImmutableDictionary<int, TypeConstraint>.Empty;

        /// <summary>在 lane 读中发现真实字段为 4 字节整数/枚举的 ARM64 FP 位载体局部。</summary>
        public Dictionary<int, TypeConstraint> RetypedBitCarriers { get; } = [];

        /// <summary>只读段常量池读取器：常量池上的宽读按字节区间直接解成标量字面量。</summary>
        public IConstantMemoryReader? Memory { get; init; }

        /// <summary>当前方法与单赋值定义（供字节游标数组槽解析延迟使用）。</summary>
        public SemanticMethod? Method { get; init; }

        public IReadOnlyDictionary<int, SemanticExpression>? AllDefinitions { get; init; }

        private Dictionary<int, ArrayByteCursor>? _cursors;

        public bool IsPackedVectorLoad(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: >= 64 }, Id: var id }, SemanticExpression.Constant]
            }
            && PackedVectorLocals.Contains(id);

        public bool IsHandledLaneRead(SemanticExpression expression) =>
            IsLaneRead(expression) || IsPackedVectorLoad(expression);

        /// <summary>这一句处可以原样重算的局部定义。</summary>
        public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; set; } = ImmutableDictionary<int, SemanticExpression>.Empty;

        /// <summary>
        /// 只赋一次、没被就地改写过的局部：它在哪一句赋的值，以及紧接那一句之后可以原样重算的定义。别的局部为 null。
        /// </summary>
        public Func<int, (int Block, int Index, IReadOnlyDictionary<int, SemanticExpression> Definitions)?> DefinitionSite { get; init; } = _ => null;

        /// <summary>每次赋值的目标都定成同一种值类型的局部：那种类型。别的局部为 null。</summary>
        public Func<int, TypeConstraint.ManagedValue?> DeclaredValueType { get; init; } = _ => null;

        /// <summary>每次赋值右值均为 f32 标量的多赋值局部（汇合处使用点常被宽标为 f128）：f32 类型，其余为 null。</summary>
        public Func<int, TypeConstraint.Float?> DeclaredScalarFloat { get; init; } = _ => null;

        /// <summary>在定义处多读出来的那几个字节：被读的局部 → 接在它的赋值后面的语句。</summary>
        public Dictionary<int, List<SemanticStatement>> Snapshots { get; } = [];

        /// <summary>下一个没用过的局部编号。</summary>
        public int NextLocal { get; set; }

        private readonly Dictionary<(int Local, long Start, int Width, string Kind), SemanticExpression> _taken = [];
        private readonly HashSet<int> _slots = [];

        /// <summary>最近一次没解出来的原因（诊断用）。</summary>
        private string? _why;

        public SemanticStatement Rewrite(SemanticStatement statement, ref int folded)
        {
            var count = folded;
            // 用处说得清要什么类型的读（整句的赋值目标、内联属性写的后备字段、调用的形参）照用处要的解。解不出就先换个名字放着
            // （里面的读照样解），最后改回来：再按它自己定的型去解，交给用处的就是种类或宽度不对的东西——整数字段的位赋给 float
            // 局部，C# 里是一次数值转换，不是原来那几个字节；8 字节的格子只收到头 4 个字节。
            SemanticExpression Wanted(SemanticExpression.RuntimeIntrinsic lane, TypeConstraint consumer, bool slot)
            {
                if (Read(lane, consumer, slot) is { } value)
                {
                    count++;
                    return value;
                }

                return lane with
                {
                    Name = lane.Name switch
                    {
                        "load.register_lane" => HeldRegister,
                        "load.unknown" => HeldUnknown,
                        _ => Held
                    }
                };
            }

            // 赋给窄整数（局部、字段）、按窄整数返回的算式，或把打包 f64/f128 向量（insert.compound_part）直接赋给 4 字节标量目标：只用到低几个字节。
            if (statement is SemanticStatement.Assign { Target: var narrowTarget, Value: var narrowValue } narrowAssign
                && (narrowValue is not SemanticExpression.RuntimeIntrinsic
                    || narrowValue is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" })
                && LowBytesFor(narrowValue, narrowTarget.Type) is { } lowAssigned)
            {
                count++;
                statement = narrowAssign with { Value = lowAssigned };
            }
            else if (statement is SemanticStatement.Return { Value: { } returned } narrowReturn
                && LowBytesFor(returned, ReturnType) is { } lowReturned)
            {
                count++;
                statement = narrowReturn with { Value = lowReturned };
            }

            // 写进内存格子（字段、数组元素）的是那一格整颗；写进 f32/f64 非浮点位载体局部若因浮点/整数种类不合失败，
            // 回退按源结构体真实 4/8 字节整数/枚举叶子读取并记录该位载体需改型（ARM64 借用 d/s 寄存器搬运整数/枚举或 `scvtf d, d`）。
            if (statement is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.RuntimeIntrinsic assigned } assign && IsHandledLaneRead(assigned))
            {
                var isSlot = target is SemanticExpression.Field or SemanticExpression.ArrayElement;
                var consumerType = target.Type is TypeConstraint.Unknown
                    && target is SemanticExpression.Local untypedTarget
                    && ExpectedUnknownUseTypes.TryGetValue(untypedTarget.Id, out var inferredConsumer)
                        ? inferredConsumer
                        : target.Type;
                var value = Wanted(assigned, consumerType, isSlot);
                if (value is SemanticExpression.RuntimeIntrinsic { Name: Held or HeldRegister or HeldUnknown }
                    && target is SemanticExpression.Local { Type: TypeConstraint.Float { Width: (32 or 64) and var carrierBits } } carrierLocal
                    && IntegralBitCarrierLocals.Contains(carrierLocal.Id)
                    && AccessPathFacts.TryInteger(assigned.Arguments[1], out var carrierLaneIdx)
                    && carrierLaneIdx >= 0
                    && carrierBits / 8 is var carrierBytes
                    && Bytes(assigned.Arguments[0], carrierLaneIdx * Unit(assigned), carrierBytes, null, assigned.Evidence, 0) is { } rawResolved
                    && resolver.SlotWidth(rawResolved.Type) == carrierBytes
                    && Kind(rawResolved.Type) == 'i')
                {
                    count++;
                    RetypedBitCarriers[carrierLocal.Id] = rawResolved.Type;
                    statement = assign with { Target = carrierLocal with { Type = rawResolved.Type }, Value = rawResolved };
                }
                else
                {
                    statement = ReferenceEquals(value, assigned) ? statement : assign with { Value = value };
                }
            }

            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                // 内联的属性写（`rig.m_Lens.SensorSize = …`，二进制里是一次字段写）没带形参表：写的是那个后备字段整颗。
                if (expression is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } backing, Arguments: [SemanticExpression.RuntimeIntrinsic only] } setter
                    && IsHandledLaneRead(only)
                    && FieldType(backing) is { } slot)
                {
                    var stored = Wanted(only, slot, slot: true);
                    return ReferenceEquals(stored, only) ? expression : setter with { Arguments = [stored] };
                }

                // 构造（`new Guid(a, b, …)` / `new Vector3(x, y, z)`）与对象初始化器（`new FireData { startPoint = … }`）的实参按形参 / 成员类型解。
                var (arguments, parameters, isMemberInit) = expression switch
                {
                    SemanticExpression.Call { Arguments: { IsDefaultOrEmpty: false } callArguments, ParameterTypes: { IsDefaultOrEmpty: false } callParameters } => (callArguments, callParameters, false),
                    SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created
                        when ResolveNewObjectParameterTypes(created, lookup, context) is { IsDefaultOrEmpty: false } newParameters => (created.Arguments, newParameters, !created.Members.IsDefaultOrEmpty),
                    _ => (default, default, false)
                };
                if (arguments.IsDefaultOrEmpty)
                {
                    return expression;
                }

                ImmutableArray<SemanticExpression>.Builder? replaced = null;
                for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
                {
                    if (arguments[index] is SemanticExpression.RuntimeIntrinsic passed
                        && IsHandledLaneRead(passed)
                        && Wanted(passed, parameters[index], slot: isMemberInit) is var argument
                        && !ReferenceEquals(argument, passed))
                    {
                        (replaced ??= arguments.ToBuilder())[index] = argument;
                    }
                    else if (NarrowedLaneBytes(arguments[index], parameters[index]) is var (source, start, width)
                        && Bytes(source, start, width, parameters[index], arguments[index].Evidence, 0) is { } narrowed)
                    {
                        count++;
                        (replaced ??= arguments.ToBuilder())[index] = narrowed;
                    }
                    else if (LowBytesFor(arguments[index], parameters[index]) is { } low)
                    {
                        count++;
                        (replaced ??= arguments.ToBuilder())[index] = low;
                    }
                }

                return replaced is null
                    ? expression
                    : expression is SemanticExpression.Call call
                        ? call with { Arguments = replaced.ToImmutable() }
                        : ((SemanticExpression.NewObject)expression) with { Arguments = replaced.ToImmutable() };
            });

            // 按整字节截出来的用处（`(byte)(x >> 8)`，x 是一格 lane 读、或只赋一次的这种局部）：Guid 的第二个寄存器字逐字节拆给 `new Guid(…)`。
            // 截的是那一格里第「移位 / 8」个字节起、截宽那么多个字节，照常按字节区间解。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (NarrowedLaneBytes(expression) is not var (source, start, width)
                    || Bytes(source, start, width, expression.Type, expression.Evidence, 0) is not { } resolved)
                {
                    return expression;
                }

                count++;
                return resolved;
            });

            // 布尔位测试 `((int)load.register_lane(v, 1) & 1) != 0` / `== 0`（含单字节 bool & 1）：
            // 先于一般截断/掩码改写执行（SemanticExpressionRewrite 自底向上），避免内层先落成 `(int)bool & 1` 触发 CS0019/CS0030。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Binary { Operator: "!=" or "==" } bitTest
                    && (AccessPathFacts.TryInteger(bitTest.Right, out var zeroR) && zeroR == 0
                        || AccessPathFacts.TryInteger(bitTest.Left, out var zeroL) && zeroL == 0))
                {
                    var testedExpr = AccessPathFacts.TryInteger(bitTest.Right, out var zr) && zr == 0 ? bitTest.Left : bitTest.Right;
                    if (testedExpr is SemanticExpression.Binary { Operator: "&" } maskAnd
                        && (AccessPathFacts.TryInteger(maskAnd.Right, out var maskR) && maskR == 1
                            || AccessPathFacts.TryInteger(maskAnd.Left, out var maskL) && maskL == 1))
                    {
                        var maskedOperand = AccessPathFacts.TryInteger(maskAnd.Right, out var mr) && mr == 1 ? maskAnd.Left : maskAnd.Right;
                        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, bitTest.Evidence);
                        var lowBool = LowBytes(maskedOperand, 1, boolType, 0);
                        var unwrappedBool = lowBool;
                        while (unwrappedBool is SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "sign_extend", Operand: var innerBool })
                        {
                            unwrappedBool = innerBool;
                        }

                        if (!ReferenceEquals(lowBool, maskedOperand) && unwrappedBool.Type is TypeConstraint.Integer { Width: 1 })
                        {
                            count++;
                            return bitTest.Operator == "!="
                                ? unwrappedBool
                                : new SemanticExpression.Unary("!", unwrappedBool, boolType, bitTest.Evidence);
                        }
                    }
                }

                return expression;
            });

            // 截断或窄整数运算（如 ARM64 32 位 mul/add wD）只要低几个字节，加减乘、按位运算、左移的低位只取决于操作数的低位：
            // 这份需求一路推到里面的 lane 读上（`(int)(load.register_lane(s, 1) + startIndex)` 里那条寄存器字只用到低 4 字节）。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Unary { Operator: "truncate" or "cast", Operand: var operand } narrowing
                    && IsNarrowableIntegral(narrowing.Type)
                    && resolver.SlotWidth(narrowing.Type) is { } demanded
                    && demanded is 1 or 2 or 4)
                {
                    var low = LowBytes(operand, demanded, narrowing.Type, 0);
                    if (ReferenceEquals(low, operand))
                    {
                        return expression;
                    }

                    count++;
                    return narrowing.Operator == "cast" && Fits(low.Type, narrowing.Type) && resolver.SlotWidth(low.Type) == demanded
                        ? low
                        : narrowing with { Operand = low };
                }

                // 常数位掩码 `x & 0xFF` / `x & 0xFFFF` 只读低 1 / 2 字节（即使运算结果类型是 32 位 int）。
                if (expression is SemanticExpression.Binary { Operator: "&" } maskedBin
                    && (AccessPathFacts.TryInteger(maskedBin.Right, out var maskValR) && maskValR > 0
                        || AccessPathFacts.TryInteger(maskedBin.Left, out var maskValL) && maskValL > 0))
                {
                    var rightIsMask = AccessPathFacts.TryInteger(maskedBin.Right, out var mvR) && mvR > 0;
                    var maskVal = rightIsMask ? mvR : (AccessPathFacts.TryInteger(maskedBin.Left, out var mvL) ? mvL : 0L);
                    var maskTarget = rightIsMask ? maskedBin.Left : maskedBin.Right;
                    var maskBytes = (maskVal & ~0xFFL) == 0 ? 1 : (maskVal & ~0xFFFFL) == 0 ? 2 : 0;
                    if (maskVal == 1)
                    {
                        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, maskedBin.Evidence);
                        var lowBool = LowBytes(maskTarget, 1, boolType, 0);
                        if (!ReferenceEquals(lowBool, maskTarget))
                        {
                            var unwrappedBool = lowBool;
                            while (unwrappedBool is SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "sign_extend", Operand: var innerBool })
                            {
                                unwrappedBool = innerBool;
                            }

                            // 在 C# / IL2CPP 中 bool 没有整型按位与；`x & 1` 读出 1 位 bool 字段是 ARM64 传递/规范化 bool 的 ABI 掩码。
                            if (unwrappedBool.Type is TypeConstraint.Integer { Width: 1 })
                            {
                                count++;
                                return unwrappedBool;
                            }
                        }
                    }

                    if (maskBytes is 1 or 2)
                    {
                        var byteType = new TypeConstraint.Integer(maskBytes * 8, Signedness.Unsigned, maskedBin.Evidence);
                        var lowOperand = LowBytes(maskTarget, maskBytes, byteType, 0);
                        if (!ReferenceEquals(lowOperand, maskTarget))
                        {
                            var unwrapped = lowOperand;
                            while (unwrapped is SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "sign_extend", Operand: var inner })
                            {
                                unwrapped = inner;
                            }

                            if (unwrapped.Type is not TypeConstraint.Integer { Width: 1 })
                            {
                                count++;
                                return rightIsMask
                                    ? maskedBin with { Left = lowOperand }
                                    : maskedBin with { Right = lowOperand };
                            }
                        }
                    }
                }

                // 裸右移 32 位取 64 位寄存器字的高半（`lsr x8, x1, #32` 读取 16 字节非 HFA 结构体第 12..16 字节的 float/int 成员）：
                if (expression is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shiftedLane, Right: var shiftAmount } highHalf
                    && AccessPathFacts.TryInteger(shiftAmount, out var shiftBits)
                    && shiftBits is > 0 and < 64
                    && shiftBits % 8 == 0)
                {
                    var unwrappedShift = shiftedLane;
                    while (unwrappedShift is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var innerShift } conv
                        && !(resolver.SlotWidth(conv.Type) is { } afterW && resolver.SlotWidth(innerShift.Type) is { } beforeW && afterW < beforeW))
                    {
                        unwrappedShift = innerShift;
                    }

                    var shiftLane = unwrappedShift as SemanticExpression.RuntimeIntrinsic
                        ?? (unwrappedShift is SemanticExpression.Local shiftLocal
                            ? (Definitions.TryGetValue(shiftLocal.Id, out var defShift) ? defShift : DefinitionSite(shiftLocal.Id)?.Definitions.GetValueOrDefault(shiftLocal.Id)) as SemanticExpression.RuntimeIntrinsic
                            : null);
                    if (shiftLane is not null
                        && IsLaneRead(shiftLane)
                        && Unit(shiftLane) is var shiftUnit
                        && shiftBits / 8 < shiftUnit
                        && Bytes(unwrappedShift, shiftBits / 8, (int)(shiftUnit - shiftBits / 8), null, highHalf.Evidence, 0) is { } highField)
                    {
                        count++;
                        return highField;
                    }
                }

                if (expression is SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^", Type: TypeConstraint.Integer } narrowBin
                    && resolver.SlotWidth(narrowBin.Type) is { } binDemanded
                    && binDemanded is 1 or 2 or 4)
                {
                    var low = LowBytes(narrowBin, binDemanded, narrowBin.Type, 0);
                    if (ReferenceEquals(low, narrowBin))
                    {
                        return expression;
                    }

                    count++;
                    return low;
                }

                return expression;
            });

            // 对 insert.compound_part 结果读值类型字段（`insert.compound_part(v, 2, ...).x`）：
            // 按字段字节区间走通用 lane 代数（不重叠则剥离插入，重叠则取插入值），消除宽向量存储拆出后的死高位插入。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } insert } field
                    && lookup.ValueTypeInstanceFields(field.Key.DeclaringType, context) is { Length: > 0 } valueFields
                    && valueFields.FirstOrDefault(item => FieldKey.SameDefinition(item.Key, field.Key)) is { } match
                    && resolver.SlotWidth(field.Type) is { } fieldWidth
                    && fieldWidth > 0
                    && Bytes(insert, match.Offset, fieldWidth, field.Type, field.Evidence, 0) is { } resolvedField)
                {
                    count++;
                    return resolvedField;
                }

                return expression;
            });

            // ARM64 fcvtzs / fcvt 标量转换只读取 Sn/Dn 最低 lane：当操作数是 HFA 值类型或打包向量算术时，按 lane 0 切片。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Unary
                    {
                        Operator: "float_convert" or "int_convert" or "uint_convert",
                        Operand: var convertOp
                    } convert
                    && (convertOp.Type is TypeConstraint.ManagedValue { Type: var mv } && lookup.IsValueType(mv, context) is true && EnumOf(convertOp.Type) is null
                        || convertOp is SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f" }))
                {
                    var laneType = convert.Type as TypeConstraint.Float ?? new TypeConstraint.Float(32, convert.Evidence);
                    var laneWidth = resolver.SlotWidth(laneType) ?? 4;
                    if (Bytes(convertOp, 0, laneWidth, laneType, convert.Evidence, 0) is { } peeled
                        && !ReferenceEquals(peeled, convertOp))
                    {
                        count++;
                        return convert with { Operand = peeled };
                    }
                }

                return expression;
            });

            // 其余的按这次读自己定的型。
            statement = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic lane || !IsHandledLaneRead(lane) || Read(lane, null, slot: false) is not { } value)
                {
                    return expression;
                }

                count++;
                return value;
            });
            folded = count;
            return SemanticExpressionRewrite.Statement(statement, expression =>
                expression switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: Held } held => held with { Name = "load.compound_part" },
                    SemanticExpression.RuntimeIntrinsic { Name: HeldRegister } held => held with { Name = "load.register_lane" },
                    SemanticExpression.RuntimeIntrinsic { Name: HeldUnknown } held => held with { Name = "load.unknown" },
                    _ => expression
                });
        }

        /// <summary>方法的返回类型（按它判返回值只用到低几个字节）。</summary>
        public TypeConstraint? ReturnType { get; init; }

        /// <summary>
        /// <paramref name="value"/> 交给 <paramref name="consumer"/> 类型的用处（形参、窄整数局部、返回值）：用处是比它窄的整数时只用到低几个字节，
        /// 里面能换成字段的 lane 读换掉；没换动的给 null。条件式的两臂各自看。
        /// </summary>
        private bool IsNarrowableIntegral(TypeConstraint type) =>
            type is TypeConstraint.Integer or TypeConstraint.Enum || EnumOf(type) is not null;

        private SemanticExpression? LowBytesFor(SemanticExpression value, TypeConstraint? consumer)
        {
            if (consumer is null
                || resolver.SlotWidth(consumer) is not { } demanded
                || demanded is not (1 or 2 or 4))
            {
                return null;
            }

            var isPackedSource = value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }
                || value is SemanticExpression.Local { Id: var pid } && PackedVectorLocals.Contains(pid);
            if (!IsNarrowableIntegral(consumer) && !(isPackedSource && consumer is TypeConstraint.Float { Width: 32 }))
            {
                return null;
            }

            if (value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select)
            {
                var left = LowBytesFor(whenTrue, consumer) ?? whenTrue;
                var right = LowBytesFor(whenFalse, consumer) ?? whenFalse;
                return ReferenceEquals(left, whenTrue) && ReferenceEquals(right, whenFalse) ? null : select with { Arguments = [condition, left, right] };
            }

            // 返回值按返回类型收窄的包装（`abi.return_cast(x)`）：里面的算式同样只用到低几个字节。
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] } wrapper)
            {
                return LowBytesFor(cast, consumer) is { } inner ? wrapper with { Arguments = [inner] } : null;
            }

            // 外层算式已经定成窄整数（`lane + startIndex` 因为 startIndex 是 int 定成了 i32）也照样往里推：里面的 lane 读仍是整个寄存器字。
            var low = LowBytes(value, demanded, consumer, 0);
            return ReferenceEquals(low, value) ? null : low;
        }

        /// <summary>
        /// 只用到低 <paramref name="bytes"/> 个字节的 <paramref name="value"/>：里面的 lane 读（或定义是 lane 读的局部）换成它低这几个字节上的字段；
        /// 只穿过低位只取决于操作数低位的运算（加、减、乘、与、或、异或、左移、取反、取负）。换不了的原样返回。
        /// </summary>
        private SemanticExpression LowBytes(SemanticExpression value, int bytes, TypeConstraint narrow, int depth)
        {
            if (depth > MaxDepth)
            {
                return value;
            }

            switch (value)
            {
                case SemanticExpression.RuntimeIntrinsic lane when IsLaneRead(lane) && AccessPathFacts.TryInteger(lane.Arguments[1], out var index):
                    return Bytes(lane.Arguments[0], index * Unit(lane), bytes, narrow, lane.Evidence, 0) ?? value;
                case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" } packed:
                    return Bytes(packed, 0, bytes, narrow, packed.Evidence, 0) ?? value;
                case SemanticExpression.Local { Id: var id } local
                    when (Definitions.TryGetValue(id, out var defined) ? defined : DefinitionSite(id)?.Definitions.GetValueOrDefault(id)) is { } defExpr:
                {
                    if (defExpr is SemanticExpression.RuntimeIntrinsic held
                        && (IsLaneRead(held) || held.Name is "insert.compound_part" or "arm64.lane_splat"))
                    {
                        return Bytes(local, 0, bytes, narrow, local.Evidence, 0) ?? value;
                    }

                    if (defExpr is SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" or "<<" }
                        or SemanticExpression.Unary { Operator: "~" or "-" or "neg" or "truncate" or "cast" or "zero_extend" or "sign_extend" })
                    {
                        var lowDef = LowBytes(defExpr, bytes, narrow, depth + 1);
                        if (!ReferenceEquals(lowDef, defExpr))
                        {
                            return lowDef;
                        }
                    }

                    return value;
                }
                case SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^", Left: var left, Right: var right } arithmetic:
                {
                    var lowLeft = LowBytes(left, bytes, narrow, depth + 1);
                    var lowRight = LowBytes(right, bytes, narrow, depth + 1);
                    if (ReferenceEquals(lowLeft, left) && ReferenceEquals(lowRight, right))
                    {
                        return value;
                    }

                    if (arithmetic.Operator == "&" && bytes == 1 && narrow is TypeConstraint.Integer { Width: 1 })
                    {
                        if (AccessPathFacts.TryInteger(lowLeft, out var ml) && (ml & 0xFF) == 1 && lowRight.Type is TypeConstraint.Integer { Width: 1 })
                        {
                            return lowRight;
                        }

                        if (AccessPathFacts.TryInteger(lowRight, out var mr) && (mr & 0xFF) == 1 && lowLeft.Type is TypeConstraint.Integer { Width: 1 })
                        {
                            return lowLeft;
                        }
                    }

                    return arithmetic with { Left = lowLeft, Right = lowRight, Type = narrow };
                }

                case SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount } shift when AccessPathFacts.TryInteger(amount, out _):
                {
                    var lowShifted = LowBytes(shifted, bytes, narrow, depth + 1);
                    return ReferenceEquals(lowShifted, shifted) ? value : shift with { Left = lowShifted, Type = narrow };
                }

                case SemanticExpression.Unary { Operator: "~" or "-" or "neg", Operand: var inner } unary:
                {
                    var lowInner = LowBytes(inner, bytes, narrow, depth + 1);
                    return ReferenceEquals(lowInner, inner) ? value : unary with { Operand = lowInner, Type = narrow };
                }

                // 不窄于所需字节数的整数转换 / 截断保持低 `bytes` 个字节按位不变。
                case SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "sign_extend", Operand: var inner } conversion
                    when (conversion.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
                        && (resolver.SlotWidth(conversion.Type) is not { } outWidth || outWidth >= bytes)
                        && (inner.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
                        && (resolver.SlotWidth(inner.Type) is not { } inWidth || inWidth >= bytes):
                {
                    var lowInner = LowBytes(inner, bytes, narrow, depth + 1);
                    return ReferenceEquals(lowInner, inner) ? value : conversion with { Operand = lowInner };
                }

                default:
                    return value;
            }
        }

        /// <summary>
        /// <c>truncate(x)</c> / <c>truncate(x &gt;&gt; 8k)</c>，x 是一格 lane 读或定义是 lane 读的局部：截的是 x 的第 k 个字节起、截宽那么多个字节。
        /// 截宽加位移要落在这一格以内；别的形状给 null。
        /// </summary>
        private (SemanticExpression Source, long Start, int Width)? NarrowedLaneBytes(SemanticExpression expression, TypeConstraint? consumer = null)
        {
            // 截宽：截断（或向窄整数/枚举的显式转换）自己定的型和用处（交给 byte/枚举形参的）里窄的那个；都说不清的不认。
            if (expression is not SemanticExpression.Unary { Operator: "truncate" or "cast", Operand: var operand } truncate
                || (truncate.Operator == "cast" && !IsNarrowableIntegral(truncate.Type)))
            {
                return null;
            }

            var own = truncate.Type is TypeConstraint.Unknown ? null : resolver.SlotWidth(truncate.Type);
            var wanted = consumer is null or TypeConstraint.Unknown ? null : resolver.SlotWidth(consumer);
            if ((own is > 0 && wanted is > 0 ? Math.Min(own.Value, wanted.Value) : own ?? wanted) is not (> 0 and var width))
            {
                return null;
            }

            var shift = 0L;
            var inner = Widened(operand);
            if (inner is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shifted, Right: var amount }
                && AccessPathFacts.TryInteger(amount, out var bits)
                && bits >= 0 && bits % 8 == 0)
            {
                shift = bits / 8;
                inner = Widened(shifted);
            }

            var lane = inner as SemanticExpression.RuntimeIntrinsic
                ?? (inner is SemanticExpression.Local local
                    ? (Definitions.TryGetValue(local.Id, out var defined) ? defined : DefinitionSite(local.Id)?.Definitions.GetValueOrDefault(local.Id)) as SemanticExpression.RuntimeIntrinsic
                    : null);
            return lane is not null
                && IsLaneRead(lane)
                && (truncate.Operator == "truncate" || shift > 0 || width < Unit(lane))
                && shift + width <= Unit(lane)
                    ? (inner, shift, width)
                    : null;

            // 加宽的转换（`(long)x`）不改低位那几个字节；收窄的转换停下。
            SemanticExpression Widened(SemanticExpression value)
            {
                while (value is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var wider } conversion
                       && !(resolver.SlotWidth(conversion.Type) is { } after && resolver.SlotWidth(wider.Type) is { } before && after < before))
                {
                    value = wider;
                }

                return value;
            }
        }

        /// <summary>诊断：底座的样子。局部带上它（唯一）的定义是什么、这一句处还能不能原样重算。</summary>
        public string Describe(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> all, int depth = 0)
        {
            var kind = value switch
            {
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
                SemanticExpression.Field field => $"field/{WideAccessEvidence.Read(field.Evidence)?.Width ?? 0}",
                _ => value.GetType().Name.ToLowerInvariant()
            };
            var text = $"{kind}:{SemanticDump.Type(value.Type)}";
            return value is SemanticExpression.Local local && depth < 3 && all.TryGetValue(local.Id, out var defined)
                ? $"{text}{(Definitions.TryGetValue(local.Id, out _) ? "=" : "!=")}{Describe(defined, all, depth + 1)}"
                : value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "load.compound_part", Arguments: [var inner, ..] } && depth < 3
                    ? $"{text}({Describe(inner, all, depth + 1)})"
                    : text;
        }

        /// <summary>
        /// 诊断：留下来的这条读按它自己的类型再解一遍，卡在哪一步。按自己的类型解得出（<c>consumer</c>）的，是用处要的种类 / 宽度和它对不上。
        /// </summary>
        public string Explain(SemanticExpression.RuntimeIntrinsic lane) => Read(lane, null, slot: false) is null ? _why ?? "?" : "consumer";

        /// <summary>
        /// 一次 lane 读的值。<paramref name="consumer"/> 是用它的地方要的类型（不知道为 null）；<paramref name="slot"/>：用处是把它整颗写进一个内存格子。
        ///
        /// 读了几个字节：用处要的比一格窄，用的是这一格的前几个字节（<c>ldp d0, d1, [rect]</c> 的第 1 格 8 个字节，赋给 f32 用的是前 4 个：m_Width）。
        /// 用处要的比一格宽，只有「没记宽度的读、整颗写进内存格子」才是那么宽——宽写按落点切出来的值就是「源从这一格起、落点那么宽的一段」
        /// （16 字节的写落到 8 字节的 Vector2 字段上，记成第 2 格的读）。记了宽度的读就是那么宽；寄存器实参只看得见第一个寄存器，
        /// 形参再宽也不能说后面几个寄存器正好是源里接下去的字节。用处说得清要什么的只按用处要的解（解不出就不解）；
        /// 说不清的按这次读自己定的型，没定型的取整格、什么种类都行。
        /// </summary>
        private SemanticExpression? Read(SemanticExpression.RuntimeIntrinsic lane, TypeConstraint? consumer, bool slot)
        {
            _why = null;
            if (!AccessPathFacts.TryInteger(lane.Arguments[1], out var index) || index < 0)
            {
                return Fail("index");
            }

            // 对打包浮点向量的字节偏移读（如 `load.unknown(v:f64, 4L)`）：第 2 实参本身就是字节偏移，不是 lane 编号。
            if (lane.Name == "load.unknown")
            {
                if (consumer is not null && resolver.SlotWidth(consumer) is > 0 and var consumerBytes)
                {
                    return Bytes(lane.Arguments[0], index, consumerBytes, consumer, lane.Evidence, 0);
                }

                var ownBytes = lane.AccessWidth > 0 ? lane.AccessWidth : resolver.SlotWidth(lane.Type) ?? 0;
                return ownBytes > 0
                    ? Bytes(lane.Arguments[0], index, ownBytes, lane.Type is TypeConstraint.Unknown ? null : lane.Type, lane.Evidence, 0)
                    : Fail("width");
            }

            var unit = Unit(lane);
            if (consumer is not null && resolver.SlotWidth(consumer) is > 0 and var needed)
            {
                return needed <= unit || slot && lane.AccessWidth == 0
                    ? Bytes(lane.Arguments[0], index * unit, needed, consumer, lane.Evidence, 0, rawCarrier: lane.Name == "load.register_lane")
                    : Fail("consumer-wider");
            }

            if (lane.Type is TypeConstraint.Unknown)
            {
                return Bytes(lane.Arguments[0], index * unit, unit, null, lane.Evidence, 0, rawCarrier: true);
            }

            return resolver.SlotWidth(lane.Type) is > 0 and var own && own <= unit
                ? Bytes(lane.Arguments[0], index * unit, own, lane.Type, lane.Evidence, 0, rawCarrier: true)
                : Fail("width");
        }

        /// <summary>
        /// 一次 lane 读的一格多宽（下标的单位）：记在读上的听它；没记的按 4 字节数（按 lane 拆、打包的那几趟造出来的读都是这个单位），
        /// 定成 8 字节标量（double、long、引用、指针）的是 8；定成值类型（如 <c>ldp q0, q1</c> 的 Quaternion）的按值类型大小。
        /// </summary>
        private int Unit(SemanticExpression.RuntimeIntrinsic lane) =>
            lane.Name == "load.register_lane"
                ? 8
                : lane.AccessWidth > 0
                ? lane.AccessWidth
                : lane.Type is TypeConstraint.ManagedValue { Type: var mv } && resolver.ValueSize(mv) is > 0 and var mvSize
                    ? mvSize
                    : lane.Type is TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 } or TypeConstraint.ManagedReference or TypeConstraint.NativePointer
                        ? 8
                        : 4;

        /// <summary>记下最里面那一步的原因（外层只是把 null 传上来）。</summary>
        private SemanticExpression? Fail(string why)
        {
            _why ??= why;
            return null;
        }

        /// <summary>值 <paramref name="value"/> 的第 <paramref name="start"/> 个字节起 <paramref name="width"/> 个字节，种类合 <paramref name="wanted"/>。</summary>
        private SemanticExpression? Bytes(SemanticExpression value, long start, int width, TypeConstraint? wanted, EvidenceSet evidence, int depth, bool rawCarrier = false)
        {
            if (depth > MaxDepth)
            {
                return Fail("depth");
            }

            switch (value)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var lane, var inserted] } insert
                    when AccessPathFacts.TryInteger(lane, out var at):
                {
                    // 插入的一格多宽：记在插入上的听它；没记的就是插进来的那个值那么宽（访存按它记下的宽度，其余按类型）。
                    var unit = insert.AccessWidth > 0
                        ? insert.AccessWidth
                        : inserted is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var read }
                            ? read
                            : resolver.SlotWidth(inserted.Type) ?? 0;
                    if (unit <= 0)
                    {
                        return Fail("insert-unit");
                    }

                    var begin = at * unit;
                    if (start + width <= begin || start >= begin + unit)
                    {
                        return Bytes(host, start, width, wanted, evidence, depth + 1, rawCarrier);
                    }

                    // 要的字节得整段落在插进来的这一格里；跨着格的拼不出一个值。
                    return start >= begin && start + width <= begin + unit
                        ? Bytes(inserted, start - begin, width, wanted, evidence, depth + 1, rawCarrier)
                        : Fail("insert-straddle");
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [var inner, var position] } nested
                    when AccessPathFacts.TryInteger(position, out var element) && element >= 0:
                {
                    var unit = Unit(nested);
                    return start + width <= unit ? Bytes(inner, element * unit + start, width, wanted, evidence, depth + 1, rawCarrier) : Fail("nested-range");
                }

                // 分配律：slice(select(c, a, b)) == select(c, slice(a), slice(b))（消除 SLP 向量化把两臂相邻整数打包进 64 位浮点的中间形）。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select:
                {
                    if (Bytes(whenTrue, start, width, wanted, evidence, depth + 1, rawCarrier) is { } trueArm
                        && Bytes(whenFalse, start, width, wanted, evidence, depth + 1, rawCarrier) is { } falseArm)
                    {
                        return select with { Arguments = [condition, trueArm, falseArm], Type = wanted ?? trueArm.Type };
                    }

                    return Fail("select");
                }

                // 方程 (4) — 标量广播（ARM64 dup / movi / lane_splat）：每条对齐的 lane 都是被广播的纯标量。
                // 含副作用（调用、分配）的元素不可跨 lane 重复求值；未标 AccessWidth 时按被读 lane 宽度取广播元素的低 width 字节（dup Vd.2S, Wn 只铺低 32 位）。
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.dup" or "arm64.lane_splat", Arguments: [var scalar, ..] } splat:
                {
                    if (!IsPureSplatElement(scalar))
                    {
                        return Fail("splat-impure");
                    }

                    if (splat.AccessWidth > 0)
                    {
                        var unit = splat.AccessWidth;
                        if ((start % unit) + width <= unit)
                        {
                            return Bytes(scalar, start % unit, width, wanted, evidence, depth + 1);
                        }

                        return Fail("splat-range");
                    }

                    return Bytes(scalar, 0, width, wanted, evidence, depth + 1);
                }

                // 方程 (1) + (8f) — 内存读字节区间：超出读宽的高字节在 ARM64 上硬件零扩展为 0；
                // 只读段常量按字节解码；落在读宽内的托管内存字节区间等价于对 addr + off + start 做 width 字节精确访问路径解析。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load:
                {
                    if (load.AccessWidth > 0 && start >= load.AccessWidth)
                    {
                        return wanted is not null
                            ? TypedZero(wanted, evidence)
                            : new SemanticExpression.Constant(0L, new TypeConstraint.Integer(width * 8, Signedness.Signed, evidence), evidence);
                    }

                    if (load.AccessWidth > 0 && start + width > load.AccessWidth)
                    {
                        return Fail("load-straddle");
                    }

                    if (Memory is not null
                        && wanted is not null
                        && TryRodataAddress(load.Arguments) is { } roAddr
                        && Memory.TryRead(unchecked(roAddr + (ulong)start), width, out var roBytes)
                        && roBytes.Length >= width
                        && ValueImageDecoding.Literal(wanted, roBytes.AsSpan(0, width), lookup, context, evidence) is { } roLit)
                    {
                        return roLit;
                    }

                    if (TrySliceMemoryLoad(load, start, width, wanted, evidence, rawCarrier) is { } memSliced)
                    {
                        return memSliced;
                    }

                    return Fail("load-memory");
                }

                // 方程 (6a) — 逐 lane SIMD 浮点/整数算术同态：
                // ARM64 fadd/fsub/fmul/fdiv（+f/-f/*f//f）在硬件上严格逐 lane 计算（Quaternion 乘是 Call，不是 Binary）；
                // slice(a op b, [s, s+w)) == slice(a, [s, s+w)) op slice(b, [s, s+w))。
                case SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f", Left: var binLeft, Right: var binRight } binary
                    when binary.Type is not TypeConstraint.ManagedValue
                        || binary.Operator is "+f" or "-f" or "*f" or "/f":
                {
                    var leftSlice = Bytes(binLeft, start, width, wanted, evidence, depth + 1);
                    var rightSlice = Bytes(binRight, start, width, wanted, evidence, depth + 1);
                    if (leftSlice is null && rightSlice is not null && IsBroadcastScalarOperand(binLeft, width, wanted, binary.Operator))
                    {
                        leftSlice = binLeft;
                    }
                    else if (rightSlice is null && leftSlice is not null && IsBroadcastScalarOperand(binRight, width, wanted, binary.Operator))
                    {
                        rightSlice = binRight;
                    }

                    if (leftSlice is not null && rightSlice is not null)
                    {
                        return binary with { Left = leftSlice, Right = rightSlice, Type = wanted ?? leftSlice.Type };
                    }

                    return Fail("binary-lane");
                }

                // 方程 (6b) — 逐 lane SIMD 类型转换同态（ARM64 scvtf / ucvtf / fcvtzs / fcvtzu 向量形态）：
                // slice(float_convert(v), [s, s+w)) == float_convert(slice(v, [s, s+w)))。
                // 注意降层可能把 2-lane `scvtf v0.2s, v0.2s` 标成 f32（按 lane 0 类型），不能要求外层类型宽度 >= 64；
                // 仅当内层操作数本身能成功切出 `[start, start + width)` 字节段时才分配，对纯标量转换天然安全返回 Fail。
                case SemanticExpression.Unary { Operator: "float_convert" or "int_convert" or "uint_convert", Operand: var convOp } unary:
                {
                    TypeConstraint? innerWanted = unary.Operator switch
                    {
                        "float_convert" => new TypeConstraint.Integer(width * 8, Signedness.Signed, evidence),
                        "int_convert" or "uint_convert" => new TypeConstraint.Float(width * 8, evidence),
                        _ => null
                    };
                    if (Bytes(convOp, start, width, innerWanted, evidence, depth + 1) is { } slicedOp)
                    {
                        var outType = wanted ?? (unary.Operator == "float_convert"
                            ? (TypeConstraint)new TypeConstraint.Float(width * 8, evidence)
                            : new TypeConstraint.Integer(width * 8, unary.Operator == "uint_convert" ? Signedness.Unsigned : Signedness.Signed, evidence));
                        return unary with { Operand = slicedOp, Type = outType };
                    }

                    return Fail("convert-lane");
                }

                // 方程 (6b') — 逐 lane 标量/SIMD 一元运算同态（fneg / neg / ~ / fsqrt / fabs / scvtf / ucvtf / fcvtzs / fcvtzu）：
                // slice(op(v), [s, s+w)) == op(slice(v, [s, s+w)))。
                case SemanticExpression.Unary { Operator: "fneg" or "neg" or "~", Operand: var unaryOp } elementUnary:
                {
                    if (Bytes(unaryOp, start, width, wanted, evidence, depth + 1) is { } slicedUnary)
                    {
                        return elementUnary with { Operand = slicedUnary, Type = wanted ?? slicedUnary.Type };
                    }

                    return Fail("unary-lane");
                }

                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.fsqrt" or "arm64.fabs" or "arm64.fneg" or "arm64.neg" or "arm64.not"
                        or "arm64.scvtf" or "arm64.ucvtf" or "arm64.fcvtzs" or "arm64.fcvtzu",
                    Arguments: [var intrOp]
                } unaryIntr:
                {
                    TypeConstraint? intrInnerWanted = unaryIntr.Name switch
                    {
                        "arm64.scvtf" => new TypeConstraint.Integer(width * 8, Signedness.Signed, evidence),
                        "arm64.ucvtf" => new TypeConstraint.Integer(width * 8, Signedness.Unsigned, evidence),
                        "arm64.fcvtzs" or "arm64.fcvtzu" => new TypeConstraint.Float(width * 8, evidence),
                        _ => wanted
                    };
                    if (Bytes(intrOp, start, width, intrInnerWanted, evidence, depth + 1) is { } slicedIntrOp)
                    {
                        var intrOutType = wanted ?? (unaryIntr.Name is "arm64.scvtf" or "arm64.ucvtf" or "arm64.fsqrt" or "arm64.fabs" or "arm64.fneg"
                            ? (TypeConstraint)new TypeConstraint.Float(width * 8, evidence)
                            : new TypeConstraint.Integer(width * 8, unaryIntr.Name == "arm64.fcvtzu" ? Signedness.Unsigned : Signedness.Signed, evidence));
                        return unaryIntr with { Arguments = [slicedIntrOp], Type = intrOutType };
                    }

                    return Fail("intrinsic-unary-lane");
                }

                // 方程 (6b'') — NEON 零/符号扩展加宽同态（`arm64.ushll(v, 0)` / `arm64.sshll(v, 0)`）：
                // 每条 lane 宽度翻倍（8b→8h→4s），因此目标偏移 `[start, start+width)` 精确对应源向量 `[start/2, start/2 + width/2)`；
                // 常见于 Clang 将 4 个相邻 bool 字段打包进 4B 读并经两级 ushll 扩到 4x32 位整数掩码（如 RigidbodyConstraints 位拼装）。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.ushll" or "arm64.sshll",
                    Arguments: [var narrowVec, var shiftArg]
                } widenIntr
                    when AccessPathFacts.TryInteger(shiftArg, out var widenShift)
                        && widenShift == 0
                        && width >= 2
                        && width % 2 == 0
                        && start % 2 == 0:
                {
                    var halfWidth = width / 2;
                    var unsigned = widenIntr.Name == "arm64.ushll";
                    // 1 字节宽槽可能是 bool（Width=1）或 byte/sbyte，传入 null 允许 LeafAt 匹配真实字段类型。
                    TypeConstraint? narrowWanted = halfWidth == 1
                        ? null
                        : new TypeConstraint.Integer(halfWidth * 8, unsigned ? Signedness.Unsigned : Signedness.Signed, evidence);
                    if (Bytes(narrowVec, start / 2, halfWidth, narrowWanted, evidence, depth + 1) is { } narrowSlice)
                    {
                        var wideType = wanted ?? new TypeConstraint.Integer(width * 8, unsigned ? Signedness.Unsigned : Signedness.Signed, evidence);
                        if (narrowSlice.Type is TypeConstraint.Integer { Width: 1 })
                        {
                            return narrowSlice;
                        }

                        return new SemanticExpression.Unary(
                            unsigned ? "zero_extend" : "sign_extend",
                            narrowSlice,
                            wideType,
                            evidence);
                    }

                    return Fail("widen-lane");
                }

                // 方程 (6c) — 逐 lane SIMD Min/Max 与一元 Math（Sqrt/Abs）同态：
                // slice(Max(a, b), [s, s+w)) == Max(slice(a, [s, s+w)), slice(b, [s, s+w)))，
                // slice(Sqrt(a), [s, s+w)) == Sqrt(slice(a, [s, s+w)))。
                case SemanticExpression.Call
                {
                    Receiver: null,
                    DisplayName: "Sqrt" or "Abs",
                    Method.DeclaringType.Name: "Math" or "Mathf" or "MathF",
                    Arguments: [var mathArg]
                } unaryMath:
                {
                    if (Bytes(mathArg, start, width, wanted, evidence, depth + 1) is { } slicedArg)
                    {
                        return unaryMath with { Arguments = [slicedArg], Type = wanted ?? slicedArg.Type };
                    }

                    return Fail("unary-math-lane");
                }

                case SemanticExpression.Call
                {
                    Receiver: null,
                    DisplayName: "Max" or "Min",
                    Method.DeclaringType.Name: "Math" or "Mathf" or "MathF",
                    Arguments: [var argA, var argB],
                    Type: TypeConstraint.Float { Width: >= 64 }
                } minMax:
                {
                    var sliceA = Bytes(argA, start, width, wanted, evidence, depth + 1);
                    var sliceB = Bytes(argB, start, width, wanted, evidence, depth + 1);
                    if (sliceA is null && sliceB is not null && IsBroadcastScalarOperand(argA, width, wanted, "+"))
                    {
                        sliceA = argA;
                    }
                    else if (sliceB is null && sliceA is not null && IsBroadcastScalarOperand(argB, width, wanted, "+"))
                    {
                        sliceB = argB;
                    }

                    if (sliceA is not null && sliceB is not null)
                    {
                        return minMax with { Arguments = [sliceA, sliceB], Type = wanted ?? sliceA.Type };
                    }

                    return Fail("minmax-lane");
                }
            }

            // 方程 (1b) — 标量调用返回（如返回 float 仅写 s0）：高于返回宽度的字节由 ARM64 ABI 清零，不重调函数。
            if (start > 0
                && value is SemanticExpression.Call { Type: TypeConstraint.Float or TypeConstraint.Integer } scalarCall
                && resolver.SlotWidth(scalarCall.Type) is > 0 and var callWidth
                && start >= callWidth)
            {
                return wanted is not null
                    ? TypedZero(wanted, evidence)
                    : new SemanticExpression.Constant(0f, new TypeConstraint.Float(width * 8, evidence), evidence);
            }

            // 按位拼装寄存器（`arm64.bfi(lo, hi, 32, 32)`、`(a & 0xFFFFFFFF) | (b << 32)`）：按字节区间直接溯源到源操作数。
            if (BitPieces.Locate(value, start, width) is { } bitPiece && !ReferenceEquals(bitPiece.Source, value))
            {
                if (bitPiece.Source is null)
                {
                    return wanted is null ? Fail("bits-zero-untyped") : TypedZero(wanted, evidence);
                }

                return Bytes(bitPiece.Source, bitPiece.Within, width, wanted, evidence, depth + 1, rawCarrier);
            }

            if (IsZeroValue(value))
            {
                return wanted is null ? Fail("zero-untyped") : TypedZero(wanted, evidence);
            }

            // 常量：那几个字节按要的类型读成字面量；没说要什么的，宽度正好就是它自己。
            if (value is SemanticExpression.Constant constant)
            {
                return (wanted is null
                    ? start == 0 && resolver.SlotWidth(constant.Type) == width ? constant : null
                    : Literal(constant, start, width, wanted, evidence)) ?? Fail("constant");
            }

            // 这颗值本身就是要的那几个字节。
            // 若局部只带着降层留下的未定型 ManagedReference 占位（如 ldp 读 16 字节 ValueTuple 的 load_result），
            // 而其单定义已是 ManagedValue 结构体，则第 0 格只是该结构体的前 width 字节而非整颗引用，必须向下穿透到定义按布局取首字段。
            if (start == 0
                && resolver.SlotWidth(value.Type) == width
                && Fits(value.Type, wanted)
                && !(value is SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: null } } untypedRef
                    && (Definitions.TryGetValue(untypedRef.Id, out var refDef)
                        ? refDef
                        : AllDefinitions?.GetValueOrDefault(untypedRef.Id))?.Type is TypeConstraint.ManagedValue))
            {
                return value;
            }

            // 值类型的值：按布局，这几个字节是它的哪个叶子。
            // 若局部的唯一定义本身是一次比该值类型窄的 lane 读（例如 `v8:val SyncData = load.compound_part(pos:val Vector3, 0)`，
            // 首寄存器约定把 4 字节标量局部误标成了 44 字节外层结构体），它物理上只装着那几字节，不能按外层结构体拼出 `.Position.x`，
            // 必须穿透到定义式按真实 lane 读切片。
            // AAPCS64 下 9..15 字节非 HFA 值类型占两个 8 字节通用寄存器，第二格（offset 8）里仅有前 (size - 8) 字节有效，
            // 超过体积的高位是 ABI 未定义的填充位；对 rawCarrier 读将有效宽度截断到 size - start 再按布局取叶子。
            if (value.Type is TypeConstraint.ManagedValue { Type: var owner }
                && resolver.ValueSize(owner) is { } size
                && start < size
                && !(value is SemanticExpression.Local typedLocal && IsNarrowLaneDefinition(typedLocal, size)))
            {
                var clampedTail = start + width > size && rawCarrier && start == RegisterLanes.LaneBytes;
                var effectiveWidth = clampedTail ? (int)(size - start) : width;
                var effectiveWanted = clampedTail && wanted is TypeConstraint.Integer { Width: 64 } ? null : wanted;
                if (start + effectiveWidth <= size)
                {
                    // 位置构造的值类型（如 `new Vector2(dot1, dot2)`）按布局切出对应实参，避免套上 `new Vector2(a, b).y` 阻碍下游 `magnitude` 识别。
                    if (value is SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } constructedValue
                        && lookup.ValueTypeInstanceFields(owner, context) is { Length: > 0 } ctorLayout
                        && ctorLayout.Length == constructedValue.Arguments.Length)
                    {
                        for (var fieldIndex = 0; fieldIndex < ctorLayout.Length; fieldIndex++)
                        {
                            var fieldEntry = ctorLayout[fieldIndex];
                            if (fieldEntry.Offset == start
                                && resolver.SlotWidth(fieldEntry.Type) == effectiveWidth
                                && Fits(fieldEntry.Type, effectiveWanted))
                            {
                                return constructedValue.Arguments[fieldIndex];
                            }
                        }
                    }

                    if (LeafAt(owner, start, effectiveWidth, effectiveWanted) is { } path)
                    {
                        return Chain(value, path, evidence);
                    }

                    // 复合值类型字节区间切片（例如从 Vector3 的 [0, 8) 切出 Vector2(v.x, v.y)）：
                    // 当目标类型是同宽的非枚举值类型且所有实例字段都能按字节区间递归解出时，直接按字段构造目标值类型。
                    if (TrySliceCompositeValue(value, start, effectiveWidth, effectiveWanted, evidence, depth) is { } slicedComposite)
                    {
                        return slicedComposite;
                    }

                    return Fail("value-leaf");
                }
            }

            // 方程 (8g) — 静态宽读字段切片（`ldr d0, [statics, #off]`）：在声明类的静态布局里从 wideOffset + start 取叶子。
            if (value is SemanticExpression.Field { IsStatic: true } staticWide
                && WideAccessEvidence.Read(staticWide.Evidence) is { Width: var staticWideWidth, Offset: var staticWideOffset }
                && start + width <= staticWideWidth
                && TryStaticWideLeaf(staticWide.Key.DeclaringType, staticWideOffset + start, width, wanted, evidence) is { } staticLeaf)
            {
                return staticLeaf;
            }

            // 方程 (8h) — 数组宽读（`ldp x0, x1, [arr + i*8]` 首路已收成带 WideAccessEvidence 的 arr[i]）：
            // 第 k 格即 arr[i + k]（一维数组且元素宽等于 lane 宽）。
            if (value is SemanticExpression.ArrayElement { Second: null } wideElem
                && WideAccessEvidence.Read(wideElem.Evidence) is { Width: var elemWide }
                && start + width <= elemWide
                && resolver.SlotWidth(wideElem.Type) is > 0 and var elemBytes
                && elemBytes == width
                && start % elemBytes == 0
                && Fits(wideElem.Type, wanted))
            {
                var step = start / elemBytes;
                if (step == 0)
                {
                    return wideElem;
                }

                SemanticExpression nextIndex = AccessPathFacts.TryInteger(wideElem.Index, out var constIdx)
                    ? new SemanticExpression.Constant(constIdx + step, wideElem.Index.Type, evidence)
                    : new SemanticExpression.Binary("+", wideElem.Index, new SemanticExpression.Constant(step, wideElem.Index.Type, evidence), wideElem.Index.Type, evidence);
                return new SemanticExpression.ArrayElement(wideElem.Array, nextIndex, wideElem.Type, evidence);
            }

            // 比自己宽的字段读（或内联属性 getter 读）：宿主里从这个字段的起点往后数（若跨出嵌套值类型字段边界，如 Bounds.m_Center.z + 4 -> m_Extents.x，
            // 沿外层字段链向上累加偏移再从外层宿主取叶子）。读了多宽记在证据上（降层记的）。
            SemanticExpression? wideFieldReceiver = null;
            FieldKey wideFieldKey = default;
            (int Width, long Offset)? wideFieldEv = null;
            if (value is SemanticExpression.Field { Receiver: { } fldRecv } field
                && WideAccessEvidence.Read(field.Evidence) is { } wfEv)
            {
                wideFieldReceiver = fldRecv;
                wideFieldKey = field.Key;
                wideFieldEv = wfEv;
            }
            else if (value is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } getterField, Receiver: { } getterRecv } getterCall
                && WideAccessEvidence.Read(getterCall.Evidence) is { } wgEv)
            {
                wideFieldReceiver = getterRecv;
                wideFieldKey = getterField;
                wideFieldEv = wgEv;
            }

            if (wideFieldReceiver is { } receiver
                && wideFieldEv is { Width: var wideFieldWidth, Offset: var wideFieldOffset }
                && OwnerOf(receiver.Type) is { } holder
                && (FieldStart(holder, wideFieldKey) ?? (wideFieldOffset >= 0 ? wideFieldOffset : (long?)null)) is { } fieldStart
                && start + width <= wideFieldWidth)
            {
                var currentReceiver = receiver;
                var currentOwner = holder;
                var currentOffset = fieldStart + start;
                for (var climb = 0; climb < 6; climb++)
                {
                    if (LeafAt(currentOwner, currentOffset, width, wanted) is { } path)
                    {
                        return Chain(currentReceiver, path, evidence);
                    }

                    if (currentReceiver is not SemanticExpression.Field { IsStatic: false, Receiver: { } outerReceiver } outerField
                        || OwnerOf(outerReceiver.Type) is not { } outerOwner
                        || FieldStart(outerOwner, outerField.Key) is not { } outerStart)
                    {
                        break;
                    }

                    currentOffset += outerStart;
                    currentReceiver = outerReceiver;
                    currentOwner = outerOwner;
                }

                return Fail("field-leaf");
            }

            if (value is not SemanticExpression.Local local)
            {
                return Fail(value switch
                {
                    SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
                    SemanticExpression.Field => "field-range",
                    _ => value.GetType().Name.ToLowerInvariant()
                });
            }

            // 局部自己已定成值类型（每次赋值的目标都是这一种值类型；读里记的还是降层时的旧型）：按布局从它身上取叶子，不展开成定义。
            // 展开了，同一颗值的几段就成了两种来源——别的趟已按局部认出的字段是 `v._a`，这里按定义解出的是 `((Guid)o)._e`，
            // 按位置的构造认不回整颗（Newtonsoft 拆箱的 Guid 交给 WriteValueAsync：`new Guid(v._a, …, ((Guid)value)._e, …)`）。
            if (DeclaredValueType(local.Id) is { Type: var held } declared
                && resolver.ValueSize(held) is { } heldSize
                && start + width <= heldSize
                && !IsNarrowLaneDefinition(local, heldSize))
            {
                return LeafAt(held, start, width, wanted) is { } path ? Chain(local with { Type = declared }, path, evidence) : Fail("local-leaf");
            }

            if (start == 0
                && width == 4
                && DeclaredScalarFloat(local.Id) is { } scalarFloat
                && Fits(scalarFloat, wanted))
            {
                return local with { Type = scalarFloat };
            }

            if (Definitions.TryGetValue(local.Id, out var defined))
            {
                return Bytes(defined, start, width, wanted, evidence, depth + 1, rawCarrier);
            }

            // 定义式在这一句处重算不出同一个值（中间有写、有调用）：寄存器里是定义那一刻的快照，就在定义处把这几个字节读出来。
            return Taken(local, start, width, wanted, evidence, depth, rawCarrier);
        }

        private bool IsNarrowLaneDefinition(SemanticExpression.Local local, int ownerSize)
        {
            if (!Definitions.TryGetValue(local.Id, out var def)
                && (DefinitionSite(local.Id) is not { } site || !site.Definitions.TryGetValue(local.Id, out def)))
            {
                return false;
            }

            return def is SemanticExpression.RuntimeIntrinsic laneDef
                && IsLaneRead(laneDef)
                && Unit(laneDef) < ownerSize;
        }

        /// <summary>
        /// 只赋一次的局部 <paramref name="local"/> 的那几个字节，在它赋值的地方读：紧接赋值之后按定义式解出来（那里定义式读的东西都还没变），
        /// 记进一个新局部，用处读这个新局部。解出来的已经是常量、或另一个只赋一次的局部，就不用再记。
        /// </summary>
        private SemanticExpression? Taken(SemanticExpression.Local local, long start, int width, TypeConstraint? wanted, EvidenceSet evidence, int depth, bool rawCarrier = false)
        {
            if (DefinitionSite(local.Id) is not { } site)
            {
                return Fail("local-multi");
            }

            var key = (local.Id, start, width, wanted is null ? "" : SemanticDump.Type(wanted));
            if (_taken.TryGetValue(key, out var known))
            {
                return known;
            }

            var outer = Definitions;
            Definitions = site.Definitions;
            var read = Definitions.TryGetValue(local.Id, out var defined)
                ? Bytes(defined, start, width, wanted, evidence, depth + 1, rawCarrier)
                : Fail("local-effects");
            Definitions = outer;
            if (read is null)
            {
                return null;
            }

            // 常量、另一个定义之后不再变的局部（含已经记下的快照）到用处还是那个值；别的在这里记一份。
            var lasting = read is SemanticExpression.Constant
                || read is SemanticExpression.Local { Id: var settled } && (_slots.Contains(settled) || DefinitionSite(settled) is not null);
            if (!lasting)
            {
                var slot = new SemanticExpression.Local(NextLocal++, null, read.Type, evidence);
                _slots.Add(slot.Id);
                if (!Snapshots.TryGetValue(local.Id, out var list))
                {
                    Snapshots[local.Id] = list = [];
                }

                list.Add(new SemanticStatement.Assign(slot, read, evidence));
                read = slot;
            }

            _taken[key] = read;
            return read;
        }

        private static bool IsPureSplatElement(SemanticExpression scalar) =>
            !SemanticExpressionWalk.All(scalar).Any(node =>
                node is SemanticExpression.Call
                    or SemanticExpression.NewObject
                    or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] or "load.unknown" or "load.compound" });

        /// <summary>
        /// 通用复合值类型字节切片：当 <paramref name="wanted"/> 是宽度恰好为 <paramref name="width"/> 的非枚举值类型时，
        /// 逐字段按偏移递归从 <paramref name="value"/> 切出各字段值并构造目标值类型（优先匹配同形参构造器，无匹配构造器时用对象初始化器）。
        /// </summary>
        private SemanticExpression? TrySliceCompositeValue(
            SemanticExpression value,
            long start,
            int width,
            TypeConstraint? wanted,
            EvidenceSet evidence,
            int depth)
        {
            if (wanted is not TypeConstraint.ManagedValue { Type: var targetType }
                || EnumOf(wanted) is not null
                || resolver.ValueSize(targetType) != width
                || lookup.ValueTypeInstanceFields(targetType, context) is not { Length: > 0 } layout
                || (layout.Length > 1 && !IsPureSplatElement(value))
                || (layout.Length == 1 && Fits(layout[0].Type, wanted)))
            {
                return null;
            }

            var args = ImmutableArray.CreateBuilder<SemanticExpression>(layout.Length);
            var memberTypes = ImmutableArray.CreateBuilder<TypeConstraint>(layout.Length);
            var members = ImmutableArray.CreateBuilder<FieldKey>(layout.Length);
            foreach (var field in layout)
            {
                if (field.Offset < 0
                    || resolver.SlotWidth(field.Type) is not (> 0 and var fieldWidth)
                    || field.Offset + fieldWidth > width
                    || Bytes(value, start + field.Offset, fieldWidth, field.Type, evidence, depth + 1) is not { } fieldValue)
                {
                    return null;
                }

                args.Add(fieldValue);
                memberTypes.Add(field.Type);
                members.Add(field.Key);
            }

            var constructors = lookup as IConstructorSignatureLookup;
            if (constructors?.ConstructorParameterTypes(targetType, args.Count) is { } ctorParams
                && ctorParams.Length == args.Count
                && Enumerable.Range(0, args.Count).All(i => Fits(args[i].Type, ctorParams[i])))
            {
                return new SemanticExpression.NewObject(
                    targetType,
                    args.MoveToImmutable(),
                    wanted,
                    evidence,
                    ctorParams);
            }

            if (constructors?.HasInstanceConstructor(targetType, args.Count) == false)
            {
                return new SemanticExpression.NewObject(
                    targetType,
                    args.MoveToImmutable(),
                    wanted,
                    evidence,
                    memberTypes.MoveToImmutable())
                {
                    Members = members.MoveToImmutable()
                };
            }

            return null;
        }

        private bool IsBroadcastScalarOperand(SemanticExpression operand, int width, TypeConstraint? wanted, string op)
        {
            if (operand is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "insert.compound_part" })
            {
                return false;
            }

            if (operand is SemanticExpression.Constant constant
                && wanted is TypeConstraint.Integer or TypeConstraint.Enum
                && AccessPathFacts.TryInteger(constant, out _))
            {
                return true;
            }

            if (operand.Type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
                && resolver.SlotWidth(operand.Type) == width
                && Fits(operand.Type, wanted))
            {
                return true;
            }

            // 标量乘除（如 `Vector3 * int`、`f64 * f32` 打包乘）：另一侧为标量形参/常量/局部时视为逐分量标量。
            return op is "*f" or "/f"
                && wanted is TypeConstraint.Float { Width: 32 }
                && operand is SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Local
                && operand.Type is TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 or 64 };
        }

        private SemanticExpression? TrySliceMemoryLoad(
            SemanticExpression.RuntimeIntrinsic load,
            long start,
            int width,
            TypeConstraint? wanted,
            EvidenceSet evidence,
            bool rawCarrier)
        {
            var baseOffset = 0L;
            if (load.Arguments.Length == 2 && !AccessPathFacts.TryInteger(load.Arguments[1], out baseOffset))
            {
                return null;
            }

            var targetOffset = unchecked(baseOffset + start);
            var access = wanted ?? new TypeConstraint.Unknown(evidence);

            SemanticExpression? ResolveBase(SemanticExpression addressBase)
            {
                if (evaluator.Evaluate(addressBase, targetOffset, out _) is not { } linear)
                {
                    return ResolveCursorSlot(addressBase, targetOffset, width, wanted, evidence, rawCarrier);
                }

                var saved = (resolver.AccessBytes, resolver.ExactWidth, resolver.Aggregate);
                resolver.AccessBytes = width;
                resolver.ExactWidth = true;
                resolver.Aggregate = false;
                try
                {
                    if (resolver.Resolve(linear, access, evidence, out _) is { } direct)
                    {
                        if (resolver.SlotWidth(direct.Type) == width && Fits(direct.Type, wanted))
                        {
                            return direct;
                        }

                        if (direct.Type is TypeConstraint.ManagedValue { Type: var valOwner }
                            && LeafAt(valOwner, 0, width, wanted) is { } nestedPath)
                        {
                            return Chain(direct, nestedPath, evidence);
                        }
                    }

                    // 目标是 ≤16 字节完整值类型（例如 ldp x0/d0/q0 读相邻 Vector2 / Quaternion 字段）：
                    // 1) 消费者明确要求同宽值类型；
                    // 2) 或无明确消费者（rawCarrier，例如独立的 `ldp d1, d0` / `ldp q0, q1` 标成 f64/f128/Unknown）：
                    //    若该偏移上正好起始一颗同宽值类型，返回整颗值类型；若值类型比当前 d 寄存器 lane 更宽（如 8B 读 12B Vector3 / 16B Quaternion 起点），
                    //    则取其首个 4B 浮点叶子并保留 WideAccessEvidence 供下游继续切 .y。
                    var wantsExactValue = wanted is TypeConstraint.ManagedValue { Type: var wantedVal } && resolver.ValueSize(wantedVal) == width;
                    var rawRegisterCarrier = rawCarrier && (wanted is null or TypeConstraint.Unknown or TypeConstraint.Float { Width: >= 64 });
                    if (wantsExactValue || rawRegisterCarrier)
                    {
                        resolver.Aggregate = true;
                        resolver.ExactWidth = false;
                        if (resolver.Resolve(linear, wanted ?? new TypeConstraint.Unknown(evidence), evidence, out _) is { } agg
                            && agg.Type is TypeConstraint.ManagedValue { Type: var aggOwner })
                        {
                            var aggSize = resolver.ValueSize(aggOwner);
                            if (aggSize == width && (rawRegisterCarrier || Fits(agg.Type, wanted)))
                            {
                                return agg;
                            }

                            if (rawRegisterCarrier && aggSize > width && wanted is TypeConstraint.Float { Width: >= 64 })
                            {
                                var float32 = new TypeConstraint.Float(32, evidence);
                                if (LeafAt(aggOwner, 0, 4, float32) is { } firstFloat)
                                {
                                    return Chain(agg, firstFloat, WideAccessEvidence.Tag(evidence, width, targetOffset));
                                }
                            }

                            if (rawCarrier
                                && wanted is null
                                && start == 0
                                && lookup.ValueTypeInstanceFields(aggOwner, context) is null
                                && (lookup as IValueTypePartLookup)?.FindInstanceFieldByLayoutIndex(aggOwner, 0, context) is null)
                            {
                                return agg;
                            }
                        }

                        // 若无明确消费者且目标偏移落在某个值类型字段起点或内部（如 `load.compound(this, 80)` 的 lane 0 / 1）：
                        // 放宽 access 为 Unknown 再由 LeafAt 解析叶子；对于不透明值类型（未知子字段），lane 0 即该字段本身。
                        if (rawCarrier && wanted is null)
                        {
                            resolver.Aggregate = false;
                            resolver.ExactWidth = false;
                            resolver.AccessBytes = 0;
                            if (resolver.Resolve(linear, new TypeConstraint.Unknown(evidence), evidence, out _) is { } untypedDirect)
                            {
                                if (untypedDirect.Type is TypeConstraint.ManagedValue { Type: var innerOwner })
                                {
                                    if (LeafAt(innerOwner, 0, width, null) is { } innerLeaf)
                                    {
                                        return Chain(untypedDirect, innerLeaf, evidence);
                                    }

                                    if (start == 0
                                        && lookup.ValueTypeInstanceFields(innerOwner, context) is null
                                        && (lookup as IValueTypePartLookup)?.FindInstanceFieldByLayoutIndex(innerOwner, 0, context) is null)
                                    {
                                        return untypedDirect;
                                    }
                                }

                                if (resolver.SlotWidth(untypedDirect.Type) == width)
                                {
                                    return untypedDirect;
                                }
                            }
                        }
                    }
                }
                finally
                {
                    (resolver.AccessBytes, resolver.ExactWidth, resolver.Aggregate) = saved;
                }

                return ResolveCursorSlot(addressBase, targetOffset, width, wanted, evidence, rawCarrier);
            }

            if (load.Arguments[0] is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var t, var f] } sel)
            {
                if (ResolveBase(t) is { } rt && ResolveBase(f) is { } rf)
                {
                    return sel with { Arguments = [cond, rt, rf], Type = wanted ?? rt.Type };
                }

                return null;
            }

            return ResolveBase(load.Arguments[0]);
        }

        private SemanticExpression? ResolveCursorSlot(
            SemanticExpression addressBase,
            long targetOffset,
            int width,
            TypeConstraint? wanted,
            EvidenceSet evidence,
            bool rawCarrier)
        {
            if (Method is null || AllDefinitions is null)
            {
                return null;
            }

            _cursors ??= ArrayAddressing.CollectByteCursors(Method);
            if (_cursors.Count == 0
                || !ArrayAddressing.TrySlot(addressBase, targetOffset, AllDefinitions, lookup, context, out var array, out var index, out var fieldOffset, out var elementType, _cursors))
            {
                return null;
            }

            var element = new SemanticExpression.ArrayElement(array, index, elementType, evidence);
            if (fieldOffset == 0 && resolver.SlotWidth(elementType) == width && Fits(elementType, wanted))
            {
                return element;
            }

            if (ArrayAddressing.ElementKey(elementType) is not { } elemKey)
            {
                return null;
            }

            if (LeafAt(elemKey, fieldOffset, width, wanted) is { } leafPath)
            {
                return Chain(element, leafPath, evidence);
            }

            if (lookup.FindInstanceField(elemKey, fieldOffset, context) is { Type: TypeConstraint.ManagedValue { Type: var valType } } wholeField)
            {
                var valSize = resolver.ValueSize(valType);
                if (valSize == width && (Fits(wholeField.Type, wanted) || (rawCarrier && wanted is null or TypeConstraint.Unknown or TypeConstraint.Float { Width: >= 64 })))
                {
                    return new SemanticExpression.Field(wholeField.Key, element, false, wholeField.Type, evidence);
                }
            }

            return null;
        }

        private SemanticExpression? TryStaticWideLeaf(
            TypeKey declaringType,
            long offset,
            int width,
            TypeConstraint? wanted,
            EvidenceSet evidence)
        {
            var runtime = lookup as IRuntimeStructureFacts;
            var statics = lookup as IStaticFieldLookup;
            if (runtime is null && statics is null)
            {
                return null;
            }

            for (var cursor = offset; cursor >= 0 && offset - cursor < 4096; cursor--)
            {
                var binding = runtime?.StaticFieldAt(declaringType, cursor, context)
                    ?? statics?.FindStaticField(declaringType, cursor, context);
                if (binding is null)
                {
                    continue;
                }

                var fieldExpr = new SemanticExpression.Field(binding.Key, null, true, binding.Type, evidence);
                if (cursor == offset
                    && resolver.SlotWidth(binding.Type) == width
                    && (Fits(binding.Type, wanted)
                        || width == 8 && binding.Type is TypeConstraint.ManagedReference && wanted is TypeConstraint.Integer { Width: 64 }))
                {
                    return fieldExpr;
                }

                if (binding.Type is TypeConstraint.ManagedValue { Type: var inner }
                    && resolver.ValueSize(inner) is { } innerSize
                    && offset - cursor + width <= innerSize
                    && LeafAt(inner, offset - cursor, width, wanted) is { } path)
                {
                    return Chain(fieldExpr, path, evidence);
                }

                return null;
            }

            return null;
        }

        private SemanticExpression? Literal(SemanticExpression.Constant constant, long start, int width, TypeConstraint? wanted, EvidenceSet evidence) =>
            wanted is not null
            && ValueImageDecoding.TryImage(constant, out var image, out var defined)
            && start + width <= defined
                ? ValueImageDecoding.Literal(wanted, image.AsSpan((int)start, width), lookup, context, evidence)
                : null;

        /// <summary>
        /// <paramref name="owner"/> 里偏移 <paramref name="offset"/> 处、正好 <paramref name="width"/> 个字节、种类合 <paramref name="wanted"/> 的字段链：
        /// 起点上的字段更宽而且是值类型就往它的首个字段里走；偏移不是字段起点、落在某个值类型字段里面就进那个字段。枚举是标量。
        /// </summary>
        private IReadOnlyList<InstanceFieldBinding>? LeafAt(TypeKey owner, long offset, int width, TypeConstraint? wanted)
        {
            var path = new List<InstanceFieldBinding>();
            for (var depth = 0; depth < 6; depth++)
            {
                if (FindFieldOrValuePart(owner, offset) is { } binding)
                {
                    path.Add(binding);
                    var slotBytes = resolver.SlotWidth(binding.Type);
                    if (slotBytes == width && Fits(binding.Type, wanted))
                    {
                        return path;
                    }

                    // 8 字节通用寄存器字读（`ldp x0, x1` 等未指定消费者类型）落在较窄的对齐标量字段上且后续填充字节内无其它字段时，
                    // 该寄存器字只包含这个标量字段（如 short token 后跟 6 字节填充）。
                    if (wanted is null
                        && width == 8
                        && slotBytes is > 0 and var narrowBytes
                        && narrowBytes < width
                        && binding.Type is not TypeConstraint.ManagedValue
                        && HasNoFieldInRange(owner, offset + narrowBytes, offset + width))
                    {
                        return path;
                    }

                    if (binding.Type is not TypeConstraint.ManagedValue { Type: var inner } || Kind(binding.Type) != 'v')
                    {
                        return null;
                    }

                    owner = inner;
                    offset = 0;
                    continue;
                }

                if (lookup.FindEnclosingValueField(owner, offset, out var fieldStart, context) is not { Type: TypeConstraint.ManagedValue { Type: var enclosing } } outer)
                {
                    return null;
                }

                path.Add(outer);
                owner = enclosing;
                offset -= fieldStart;
            }

            return null;
        }

        private InstanceFieldBinding? FindFieldOrValuePart(TypeKey owner, long offset)
        {
            if (lookup.FindInstanceField(owner, offset, context) is { } direct)
            {
                return direct;
            }

            if (lookup is IValueTypePartLookup parts && offset >= 0)
            {
                var cursor = 0L;
                for (var index = 0; index < 16 && parts.FindInstanceFieldByLayoutIndex(owner, index, context) is { } part; index++)
                {
                    if (cursor == offset)
                    {
                        return part;
                    }

                    if (resolver.SlotWidth(part.Type) is not (> 0 and var step))
                    {
                        break;
                    }

                    cursor += step;
                    if (cursor > offset)
                    {
                        break;
                    }
                }
            }

            return null;
        }

        private bool HasNoFieldInRange(TypeKey owner, long start, long end)
        {
            for (var at = start; at < end; at++)
            {
                if (lookup.FindInstanceField(owner, at, context) is not null)
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>
        /// 字段在宿主里的起点：值类型相对值的起点，对象相对对象头。对象上的字段按它自己的键找（基类和派生类可以各有一个同名字段）；
        /// 按键反查不到的（值类型、泛型）在宿主的布局里按名字找。
        /// </summary>
        private long? FieldStart(TypeKey holder, FieldKey key) =>
            resolver.IsValueOwner(holder)
                ? resolver.OffsetOf(holder, key.Name)
                : (lookup.InstanceFieldOffset(key) ?? resolver.OffsetOf(holder, key.Name));

        /// <summary>内联属性写的后备字段的类型：值类型上的字段看布局，对象上的按键反查位移再看那一格。</summary>
        private TypeConstraint? FieldType(FieldKey key) =>
            lookup.ValueTypeInstanceFields(key.DeclaringType, context)?.FirstOrDefault(item => item.Key.Name == key.Name)?.Type
            ?? (lookup.InstanceFieldOffset(key) is { } at ? lookup.FindInstanceField(key.DeclaringType, at, context)?.Type : null);

        /// <summary>接收者是什么的布局：值类型的值、指向值类型的引用、对象。指向对象引用的 byref 不算（它指的是一格引用，不是对象）。</summary>
        private TypeKey? OwnerOf(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.ManagedByRef { Type: { } key } when resolver.IsValueOwner(key) => key,
            TypeConstraint.ManagedReference { Type: { } key } => key,
            _ => null
        };

        /// <summary>
        /// 同宽的槽放不放得进要的那种位置：没说要什么都行；浮点对浮点、整数对整数、引用对引用、值类型要同一个。
        /// 枚举是整数（类型模型里有时记成值类型）：对整数都行，两边都是枚举要同一个（不同枚举之间 C# 要显式转换）。
        /// </summary>
        private bool Fits(TypeConstraint slot, TypeConstraint? wanted)
        {
            if (wanted is null)
            {
                return true;
            }

            return (Kind(slot), Kind(wanted)) switch
            {
                ('f', 'f') or ('r', 'r') or ('b', 'b') => true,
                ('i', 'i') => EnumOf(slot) is not { } held || EnumOf(wanted) is not { } asked || AccessPathFacts.SameType(held, asked),
                ('v', 'v') => AccessPathFacts.SameType(((TypeConstraint.ManagedValue)slot).Type, ((TypeConstraint.ManagedValue)wanted).Type),
                _ => false
            };
        }

        private char Kind(TypeConstraint type) => type switch
        {
            TypeConstraint.Float => 'f',
            TypeConstraint.Integer { Width: 1 } => 'b',
            TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Enum => 'i',
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 'r',
            TypeConstraint.ManagedValue => EnumOf(type) is null ? 'v' : 'i',
            _ => '?'
        };

        private TypeKey? EnumOf(TypeConstraint type) => type switch
        {
            TypeConstraint.Enum { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key }
                when lookup.ValueTypeInstanceFields(key, context) is { } layout && ValueImageDecoding.IsEnumLayout(layout) => key,
            _ => null
        };
    }
}
