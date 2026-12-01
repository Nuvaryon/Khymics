using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record HfaCarrierPhiSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// HFA 值的降层约定是「首个 lane 的寄存器代表整颗值」：<c>v11 = get_normal()</c> 定成 <c>val Vector3</c>，另两个分量写成
/// <c>v12 = v11.y</c>、<c>v13 = v11.z</c>。同一个寄存器在另一条路上只装一个分量（<c>v11 = Vector3.up.x</c>，定成 f32）时，
/// 出 SSA 后两处并进同一个局部，类型互相冲突：后面一会儿按 Vector3 读、一会儿按 float 读（g2 TrackTerrainLine.PerformRaycast 的
/// <c>z3 = x.z; y = x.y;</c>）。寄存器里实际只有首个分量，按标量那一侧为准：整值那一处拆成新的整值局部加首个分量
/// （<c>t = get_normal(); v11 = t.x</c>），同一块里随后读它别的分量 / 整颗值的地方改读 t，直到它再被赋值。
/// 判据只用局部的各次赋值类型、ABI 的 HFA 分类与 metadata 字段布局。
/// </summary>
public static class HfaCarrierPhiSplitting
{
    public static HfaCarrierPhiSplittingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null || lookup is null)
        {
            return new HfaCarrierPhiSplittingResult(method, 0);
        }

        var sites = new Dictionary<int, List<(int Block, int Index, SemanticExpression.Local Target)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (!sites.TryGetValue(target.Id, out var list))
                    {
                        sites[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, target));
                }
            }
        }

        // 局部号 → (整值那几处, 分量的字段)。分量那一侧的宽度要正好是 HFA 的元素宽。
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var carriers = new Dictionary<int, (TypeConstraint.ManagedValue Whole, ImmutableArray<ValueTypeField> Lanes)>();
        foreach (var (id, list) in sites)
        {
            var wholes = list.Select(site => site.Target.Type).OfType<TypeConstraint.ManagedValue>().ToList();
            if (list.Count < 2
                || wholes.Count == 0
                || wholes.Any(other => !TypeKey.SameDefinition(other.Type, wholes[0].Type) || !other.Type.Arguments.SequenceEqual(wholes[0].Type.Arguments)))
            {
                continue;
            }

            var whole = wholes[0];
            if (abi.Classify(whole) is not { IsHomogeneousFloatingAggregate: true } layout
                || lookup.ValueTypeInstanceFields(whole.Type, method.Method.DeclaringType) is not { } fields
                || fields.Length != layout.HomogeneousElementCount)
            {
                continue;
            }

            var element = layout.HomogeneousElementKind == Disassembly.Aapcs64TypeKind.Float64 ? 64 : 32;
            if (!list.Any(site => site.Target.Type is TypeConstraint.Float { Width: var bits } && bits == element
                || IsElementSizedLoad(blocks[site.Block].Statements[site.Index], element / 8)
                || CopiesElement(blocks[site.Block].Statements[site.Index], element, sites, blocks)))
            {
                continue;
            }

            carriers[id] = (whole, [.. fields.OrderBy(field => field.Offset)]);
        }

        if (carriers.Count == 0)
        {
            return new HfaCarrierPhiSplittingResult(method, 0);
        }

        // 拆过之后原局部在整值那几处装的是首分量：还有整值视角的读没改到（读点在汇合块里，前驱不唯一、整值局部传不过去）的，
        // 这颗就不能拆——那一读会从整颗 Vector3 变成它的 x（NetworkRigidBody.SerializeSyncVars：`WriteBlittable<Vector3>(m_net_angularVelocity.x)`）。
        for (var attempt = 0; attempt < 4; attempt++)
        {
            var result = Split(method, carriers, statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                && carriers.TryGetValue(target.Id, out var carrier)
                && CopiesElement(statement, carrier.Lanes[0].Type is TypeConstraint.Float { Width: var bits } ? bits : 32, sites, blocks));
            var stranded = Stranded(result.Method, carriers);
            if (stranded.Count == 0 || result.Split == 0)
            {
                return result;
            }

            foreach (var id in stranded)
            {
                carriers.Remove(id);
            }

            if (carriers.Count == 0)
            {
                return new HfaCarrierPhiSplittingResult(method, 0);
            }
        }

        return new HfaCarrierPhiSplittingResult(method, 0);
    }

    /// <summary>
    /// 分量那一侧的定义还没定型（webs 这一趟时常是 Unknown）：降层给 ldp / ldr 的每一路都记了指令宽度，一路正好是 HFA 的元素宽
    /// （`ldp s5, s4, [sp, #0x34]` 每路 4 字节）就是一个 float 分量。sanandreas BaseAimMovementState.UpdateArmTransformsForAWA：一条路上 v4 是这样
    /// 读回的 `rotation.x`（另三条 lane 在 v5–v7），另一条路上装整颗 `Quaternion.LookRotation(…)`；以前只认目标定成 f32 的分量，这颗没拆，
    /// 后面把整颗那处收窄成第 0 条 lane，`.y/.z/.w` 写成了 `x2.y`（错码，float 上取分量）。
    /// </summary>
    private static bool IsElementSizedLoad(SemanticStatement statement, int elementBytes) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local { Type: TypeConstraint.Unknown },
            Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.unknown", AccessWidth: var width }
        }
        && width == elementBytes;

    /// <summary>
    /// 分量那一侧只是拷贝（φ 边上的 <c>v0#220 = v0#58</c>，<c>v0#58</c> 定义时是 <c>ldp s0, s1</c> 的一路）：这次赋值的两边都因为并在 φ 里被定成了整值，定义才说了实话。
    /// blockdefenders BrickModel.GetMonsterLocalAngles：一条路 <c>ldp</c> 读 _monsterAngles 的分量，一条路是整颗 get_localEulerAngles()，没认出来就写成了 <c>x.y</c>（错码）。
    /// </summary>
    private static bool CopiesElement(
        SemanticStatement statement,
        int element,
        Dictionary<int, List<(int Block, int Index, SemanticExpression.Local Target)>> sites,
        Dictionary<int, SemanticBlock> blocks,
        int depth = 0) =>
        statement is SemanticStatement.Assign { Value: SemanticExpression.Local source }
        && depth < 4
        && sites.TryGetValue(source.Id, out var definitions)
        && definitions.All(site =>
            site.Target.Type is TypeConstraint.Float { Width: var bits } && bits == element
            || IsElementSizedLoad(blocks[site.Block].Statements[site.Index], element / 8)
            || CopiesElement(blocks[site.Block].Statements[site.Index], element, sites, blocks, depth + 1));

    /// <summary>
    /// 拆完之后仍按整值读的原局部：整颗值本身、取首分量以外的字段、取第 0 条以外的 lane。拆过的原局部在整值那几处装的正是首分量，
    /// 读首分量（<c>x.x</c>、<c>load.compound_part(x, 0)</c>）照样对。
    /// </summary>
    private static HashSet<int> Stranded(
        SemanticMethod method,
        Dictionary<int, (TypeConstraint.ManagedValue Whole, ImmutableArray<ValueTypeField> Lanes)> carriers)
    {
        var stranded = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var firstLaneBases = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
            var expressions = SemanticExpressionWalk.All(statement).ToList();
            foreach (var expression in expressions)
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local { Id: var id } based, var index] }
                        when carriers.ContainsKey(id):
                        firstLaneBases.Add(based);
                        if (!SemanticConstants.TryInt64(index, out var lane) || lane != 0)
                        {
                            stranded.Add(id);
                        }

                        break;
                    case SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var id } receiver, IsStatic: false } field
                        when carriers.TryGetValue(id, out var carrier):
                        firstLaneBases.Add(receiver);
                        if (field.Key.Name != carrier.Lanes[0].Key.Name)
                        {
                            stranded.Add(id);
                        }

                        break;
                    // 标量 float 运算的操作数按 s 寄存器读，就是首分量（g2 Track.TrackToWorldPoint 汇合块里的 `trackPoint.y *f up`，
                    // 两条路一条装整颗 `rotation * Vector3.up`、一条只装 Vector3.up.x）。当成整值读就不拆，phi 边上的 y、z 写成了 `x.y`、`x.z`（错码）。
                    case SemanticExpression.Binary { Type: TypeConstraint.Float { Width: 32 } } scalar:
                        foreach (var operand in (ReadOnlySpan<SemanticExpression>)[scalar.Left, scalar.Right])
                        {
                            if (operand is SemanticExpression.Local { Id: var operandId } && carriers.ContainsKey(operandId))
                            {
                                firstLaneBases.Add(operand);
                            }
                        }

                        break;
                }
            }

            foreach (var expression in expressions)
            {
                if (expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local
                    && carriers.TryGetValue(local.Id, out var carrier)
                    && !firstLaneBases.Contains(local)
                    && !(statement is SemanticStatement.Assign { Target: var target } && ReferenceEquals(target, local))
                    && !IsHeadOfLaneStores(statement, local, carrier.Whole))
                {
                    stranded.Add(local.Id);
                }
            }
        }

        return stranded;
    }

    /// <summary>
    /// 整颗写进同型的值类型槽（字段 / 数组元素）：HFA 分在几个 s 寄存器里，写进内存是每个分量各一条（`str s0` / `str s1, [+4]` / `str s2, [+8]`），
    /// 按约定首寄存器那条记成整颗赋值，后面几条照样补上各自的分量——拆过之后首寄存器装首分量，这一句还是对的。
    /// trench DOTweenModulePhysics.DOLookAt 的 `plugOptions.up = up ?? Vector3.up`：两条路各把一颗 Vector3 装进 s0–s2，汇合块里三条 str；
    /// 当成按整值读就不拆，剩下的分量读写成 `y = x.y`（x 已是 float，<b>错码</b>）。
    /// </summary>
    private static bool IsHeadOfLaneStores(SemanticStatement statement, SemanticExpression.Local carrier, TypeConstraint.ManagedValue whole) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field or SemanticExpression.ArrayElement,
            Target.Type: TypeConstraint.ManagedValue { Type: var slot },
            Value: var value
        }
        && ReferenceEquals(value, carrier)
        && TypeKey.SameDefinition(slot, whole.Type);

    private static HfaCarrierPhiSplittingResult Split(
        SemanticMethod method,
        Dictionary<int, (TypeConstraint.ManagedValue Whole, ImmutableArray<ValueTypeField> Lanes)> carriers,
        Func<SemanticStatement, bool> copiesElement)
    {
        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var split = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        // 读别的分量的地方常在后面的块里（中间隔着判空的分支）：只有唯一前驱的块接着前驱出口处生效的整值局部。
        var exits = new Dictionary<int, Dictionary<int, (SemanticExpression.Local Whole, ImmutableArray<ValueTypeField> Lanes)>>();
        foreach (var id in SemanticFlow.ReversePostOrder(method))
        {
            var block = blocks[id];
            var statements = new List<SemanticStatement>(block.Statements.Length);
            // 本块里此刻生效的整值局部：原局部号 → 新的整值局部。
            var live = predecessors.GetValueOrDefault(id) is [var single] && single != id && exits.TryGetValue(single, out var inherited)
                ? new Dictionary<int, (SemanticExpression.Local Whole, ImmutableArray<ValueTypeField> Lanes)>(inherited)
                : new Dictionary<int, (SemanticExpression.Local Whole, ImmutableArray<ValueTypeField> Lanes)>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                // 赋值只改右值：目标就是这颗局部本身，不能换成整值局部。
                var current = live.Count == 0
                    ? statement
                    : statement is SemanticStatement.Assign { Target: SemanticExpression.Local } local
                        ? local with { Value = SemanticExpressionRewrite.Expression(local.Value, expression => Redirect(expression, live)) }
                        : SemanticExpressionRewrite.Statement(statement, expression => Redirect(expression, live));
                if (current is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    live.Remove(target.Id);
                    if (target.Type is TypeConstraint.ManagedValue && carriers.TryGetValue(target.Id, out var carrier))
                    {
                        var lane = carrier.Lanes[0];
                        var scalar = target with { Type = lane.Type };
                        if (copiesElement(statement))
                        {
                            statements.Add(assign with { Target = scalar, Value = ((SemanticExpression.Local)assign.Value) with { Type = lane.Type } });
                            changed = true;
                            split++;
                            continue;
                        }

                        var whole = new SemanticExpression.Local(next++, null, carrier.Whole, assign.Evidence);
                        statements.Add(assign with { Target = whole });
                        statements.Add(new SemanticStatement.Assign(
                            scalar,
                            new SemanticExpression.Field(lane.Key, whole, false, lane.Type, assign.Evidence),
                            assign.Evidence));
                        live[target.Id] = (whole, carrier.Lanes);
                        changed = true;
                        split++;
                        continue;
                    }
                }

                changed |= !ReferenceEquals(current, statement);
                statements.Add(current);
            }

            exits[id] = live;
            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
            }
        }

        return split == 0
            ? new HfaCarrierPhiSplittingResult(method, 0)
            : new HfaCarrierPhiSplittingResult(SemanticReachability.KeepReachable(method, rewritten), split);
    }

    /// <summary>整值视角下读这颗局部（分量字段、按 lane 取、整颗值本身）改读新的整值局部；按 float 读的照旧。</summary>
    private static SemanticExpression Redirect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, (SemanticExpression.Local Whole, ImmutableArray<ValueTypeField> Lanes)> live) =>
        expression switch
        {
            SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var id }, IsStatic: false } field
                when live.TryGetValue(id, out var carrier) =>
                field with { Receiver = carrier.Whole },
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local { Id: var id }, var index] } part
                when live.TryGetValue(id, out var carrier)
                     && SemanticConstants.TryInt64(index, out var lane)
                     && lane >= 0 && lane < carrier.Lanes.Length =>
                new SemanticExpression.Field(carrier.Lanes[(int)lane].Key, carrier.Whole, false, carrier.Lanes[(int)lane].Type, part.Evidence),
            SemanticExpression.Local { Id: var id, Type: TypeConstraint.ManagedValue } local
                when live.TryGetValue(id, out var carrier) =>
                carrier.Whole,
            _ => expression
        };
}
