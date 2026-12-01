using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record LaneZeroLocalNarrowingResult(SemanticMethod Method, int Narrowed);

/// <summary>
/// q / d 寄存器局部（f128 / f64）每次被用都只是把第 0 条 lane 当 float 读（<c>load.compound_part(v, 0)</c>、标量 f32 运算的操作数）时，
/// 它装的就是一个 float。g3 PathGenerator.GenerateVertices 的 <c>float fullSize = size * resultSize</c>：v5 在别的路上装过一颗 Vector3、
/// 也被调用破坏过，几处定义经 φ 的拷贝并成一颗 f128 局部，内层循环里每次 <c>fullSize * x</c> 都写成
/// <c>Invoke&lt;float&gt;("load.compound_part", vector3_2, 0)</c>，声明成了 <c>double</c>。
///
/// 经拷贝连在一起的局部一起看。收成 f32 时各定义取第 0 条 lane：标量 float 原样；同构浮点聚合（首字段是 float 的值类型）取首字段；
/// 没定义的入口 / 被调用破坏的占位改成 f32 占位。
/// 用处里只要有一次不是按第 0 条 lane 的 float 读（整颗写进内存、当实参传、取别的 lane、整数运算），或有一次定义是别的宽浮点值
/// （取第 0 条 lane 只能写成 <c>load.compound_part</c>），就不动。
/// </summary>
public static class LaneZeroLocalNarrowing
{
    private static readonly TypeConstraint.Float Float32 = new(32, EvidenceSet.Empty);

    public static LaneZeroLocalNarrowingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Float { Width: 64 or 128 } } target } assign)
            {
                (definitions.TryGetValue(target.Id, out var list) ? list : definitions[target.Id] = []).Add(assign.Value);
            }
        }

        if (definitions.Count == 0)
        {
            return new LaneZeroLocalNarrowingResult(method, 0);
        }

        // 每颗候选局部出现了几次、其中几次是赋值目标、几次是第 0 条 lane 的 float 读、几次是拷进另一颗候选。
        var total = new Dictionary<int, int>();
        var targets = new Dictionary<int, int>();
        var laneZero = new Dictionary<int, int>();
        var copies = new Dictionary<int, int>();
        var webs = new Dictionary<int, int>();
        int Find(int id)
        {
            while (webs.TryGetValue(id, out var parent) && parent != id)
            {
                id = parent;
            }

            return id;
        }

        foreach (var id in definitions.Keys)
        {
            webs[id] = id;
        }

        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                && definitions.ContainsKey(target.Id))
            {
                Bump(targets, target.Id);
                if (assign.Value is SemanticExpression.Local source && definitions.ContainsKey(source.Id))
                {
                    Bump(copies, source.Id);
                    webs[Find(source.Id)] = Find(target.Id);
                }
            }
            else if (statement is SemanticStatement.Assign { Target.Type: TypeConstraint.Float { Width: 32 }, Value: SemanticExpression.Local read }
                && definitions.ContainsKey(read.Id))
            {
                // 拷进一颗 float：按 s 寄存器读，也是第 0 条 lane。
                Bump(laneZero, read.Id);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Local local when definitions.ContainsKey(local.Id):
                        Bump(total, local.Id);
                        break;
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local lanes, var lane],
                        Type: TypeConstraint.Float { Width: 32 }
                    } when definitions.ContainsKey(lanes.Id) && SemanticConstants.TryInt64(lane, out var index) && index == 0:
                        Bump(laneZero, lanes.Id);
                        break;
                    case SemanticExpression.Binary binary when IsScalarFloatOperation(binary):
                        foreach (var operand in (ReadOnlySpan<SemanticExpression>)[binary.Left, binary.Right])
                        {
                            if (operand is SemanticExpression.Local used && definitions.ContainsKey(used.Id))
                            {
                                Bump(laneZero, used.Id);
                            }
                        }

                        break;
                }
            }
        }

        var rejected = new HashSet<int>();
        foreach (var (id, values) in definitions)
        {
            var uses = Count(total, id) - Count(targets, id);
            if (uses != Count(laneZero, id) + Count(copies, id)
                || values.Any(value => !(value is SemanticExpression.Local source && definitions.ContainsKey(source.Id))
                    && LaneZero(value, lookup, method.Method.DeclaringType) is null))
            {
                rejected.Add(Find(id));
            }
        }

        var narrowed = definitions.Keys.Where(id => !rejected.Contains(Find(id))).ToHashSet();
        if (narrowed.Count == 0)
        {
            return new LaneZeroLocalNarrowingResult(method, 0);
        }

        var rewritten = 0;
        SemanticExpression Narrow(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when narrowed.Contains(local.Id):
                    rewritten++;
                    return local with { Type = Float32 with { Evidence = local.Evidence } };
                // 子表达式先改：到这里第 0 条 lane 读的已经是收窄后的 float 局部。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: 32 } } lanes, var lane]
                } when narrowed.Contains(lanes.Id) && SemanticConstants.TryInt64(lane, out var index) && index == 0:
                    return lanes;
                default:
                    return expression;
            }
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements =
            [
                .. block.Statements.Select(statement =>
                    statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && narrowed.Contains(target.Id)
                        && !(assign.Value is SemanticExpression.Local source && narrowed.Contains(source.Id))
                            ? SemanticExpressionRewrite.Statement(
                                assign with { Value = LaneZero(assign.Value, lookup, method.Method.DeclaringType)! },
                                Narrow)
                            : SemanticExpressionRewrite.Statement(statement, Narrow))
            ]
        }).ToList();
        return rewritten == 0
            ? new LaneZeroLocalNarrowingResult(method, 0)
            : new LaneZeroLocalNarrowingResult(AccessPathFolding.WithBlocks(method, blocks), narrowed.Count);
    }

    /// <summary>一次定义的第 0 条 lane 当 float 是什么；取不出时为 null。</summary>
    private static SemanticExpression? LaneZero(SemanticExpression value, IInstanceFieldLookup? lookup, TypeKey context) =>
        value switch
        {
            { Type: TypeConstraint.Float { Width: 32 } } => value,
            SemanticExpression.Unknown unknown => unknown with { Type = Float32 with { Evidence = unknown.Evidence } },
            { Type: TypeConstraint.ManagedValue { Type: { } aggregate } }
                when lookup?.UnboxedInstanceSize(aggregate, context) is > 0 and <= 16
                    && lookup.FindInstanceField(aggregate, 0, context) is { Type: TypeConstraint.Float { Width: 32 } } first =>
                new SemanticExpression.Field(first.Key, value, false, first.Type, value.Evidence),
            // 整个寄存器清零（`movi d0, #0`）：第 0 条 lane 是 0f。
            SemanticExpression.Constant { Value: 0.0 or 0f or 0L or 0 or 0UL } zero =>
                zero with { Value = 0f, Type = Float32 with { Evidence = zero.Evidence } },
            // 别的宽浮点值（向量运算、宽读）取第 0 条 lane 只能写成 load.compound_part：把用处的残留挪到定义上，不收。
            _ => null
        };

    /// <summary>标量 float 运算（结果是 f32 的算术，或另一边是 f32 的比较）：操作数按 s 寄存器读，也就是第 0 条 lane。</summary>
    private static bool IsScalarFloatOperation(SemanticExpression.Binary binary) =>
        binary.Type is TypeConstraint.Float { Width: 32 }
        || binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">="
            && (binary.Left.Type is TypeConstraint.Float { Width: 32 } || binary.Right.Type is TypeConstraint.Float { Width: 32 });

    private static void Bump(Dictionary<int, int> counts, int id) => counts[id] = Count(counts, id) + 1;

    private static int Count(Dictionary<int, int> counts, int id) => counts.TryGetValue(id, out var count) ? count : 0;
}
