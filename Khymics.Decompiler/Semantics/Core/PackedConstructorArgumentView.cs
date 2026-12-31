using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 调用按 AAPCS64 把 HFA 的各字段绑到 s0、s1、s2：<c>new Vector3(v0, v1, v2)</c>。v0 要是一颗按 lane 拼出来的向量（<c>fadd v0.2s, …; mov s1, v0.s[1]; br x2</c>），
/// 被调方读 s0 读到的是它的第 0 条 lane，不是整颗（ARM ARM 的 SIMD&amp;FP 寄存器视图）。这里把标量形参上的整颗向量换成那条 lane，否则写出来就是 <c>new Vector3((float)new Vector2(a, b), b, c)</c>。
/// 只看「类型的实例字段全是浮点、实参个数正好等于字段数」的构造：那种构造的每个形参都是一个标量（<c>new Rect(Vector2, Vector2)</c> 个数对不上，不动）。
/// </summary>
public static class PackedConstructorArgumentView
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionMap.Map(statements[index], expression => expression is SemanticExpression.NewObject created
                    ? View(created, definitions, fields, method.Method.DeclaringType)
                    : expression);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression View(
        SemanticExpression.NewObject created,
        Dictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup fields,
        Model.TypeKey context)
    {
        if (created is not { Members.IsDefault: true, Type: TypeConstraint.ManagedValue }
            || fields.ValueTypeInstanceFields(created.ObjectType, context) is not { } layout
            || layout.Length != created.Arguments.Length
            || layout.Length == 0
            || layout[0].Type is not TypeConstraint.Float { Width: (32 or 64) and var laneBits }
            || !layout.All(field => field.Type is TypeConstraint.Float { Width: var w } && w == laneBits))
        {
            return created;
        }

        var arguments = created.Arguments.ToBuilder();
        var changed = false;
        for (var slot = 0; slot < arguments.Count; slot++)
        {
            if (LaneZero(arguments[slot], definitions, laneBits) is { } lane)
            {
                arguments[slot] = lane;
                changed = true;
            }
        }

        return changed ? created with { Arguments = arguments.ToImmutable() } : created;
    }

    private static SemanticExpression? LaneZero(SemanticExpression argument, Dictionary<int, SemanticExpression> definitions, int laneBits)
    {
        var packed = argument is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var value) && IsWiderThanLane(local, laneBits)
            ? value
            : argument;
        if (packed is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
        {
            return null;
        }

        // 从外往里找第一条写 lane 0 的插入；更外层的插入写的是别的 lane。
        var current = packed;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var inner, var index, var lane] } insert)
        {
            if (SemanticConstants.TryInt64(index, out var at) && at == 0)
            {
                return (insert.AccessWidth == 0 || insert.AccessWidth == laneBits / 8)
                    && (lane.Type is not TypeConstraint.Float { Width: var lw } || lw == laneBits)
                    ? lane
                    : null;
            }

            current = inner;
        }

        return null;
    }

    private static bool IsWiderThanLane(SemanticExpression.Local local, int laneBits) =>
        local.Type is TypeConstraint.Float { Width: var width } && width > laneBits;
}
