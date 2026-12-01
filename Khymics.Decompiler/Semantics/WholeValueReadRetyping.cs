using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record WholeValueReadRetypingResult(SemanticMethod Method, int Retyped);

/// <summary>
/// q / d 寄存器整颗读一个值类型元素 / 字段（<c>ldr q2, [x10, x8, lsl #4]</c>，x10 = arr + 32）：降层时地址还认不出是元素，
/// 承接它的局部按寄存器定成 f128；LateReceiverTyping 晚一拍才把这次读收成 <c>colors2[x8]</c>，局部仍是 f128，
/// 声明写成 <c>double color = (double)colors2[i]</c>，按 lane 的读 <c>color.g</c> 落在一个 double 上。
///
/// 局部的每次赋值都是同一个值类型 T 的元素 / 字段读（或已定成 T 的局部的拷贝）、寄存器宽正好是 T 的体积时，它装的就是那颗值：
/// f64 / f128 的出现改成 T。只读了一部分（12 字节的 Vector3 先 <c>ldr d0</c> 取 x、y）、体积量不出、或有一次赋值是别的值时不动。
/// </summary>
public static class WholeValueReadRetyping
{
    public static WholeValueReadRetypingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new WholeValueReadRetypingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var hasHighLaneRead = new HashSet<int>();
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local laneLocal, var laneIdx]
                }
                && SemanticConstants.TryInt64(laneIdx, out var idx)
                && idx >= 1)
            {
                hasHighLaneRead.Add(laneLocal.Id);
            }
        }

        var assignments = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local { Type: TypeConstraint.Float { Width: 64 or 128 } }
                || assign.Target is SemanticExpression.Local { Id: var lid, Type: TypeConstraint.Float { Width: 32 } }
                    && hasHighLaneRead.Contains(lid))
            .ToList();
        if (assignments.Count == 0)
        {
            return new WholeValueReadRetypingResult(method, 0);
        }

        // 拷贝链上的局部要等源头定下来：按轮推到不动点。一个局部只要有一次赋值认不出（或和别的赋值不是同一个类型）就不定。
        var types = new Dictionary<int, TypeConstraint>();
        for (var round = 0; round < 4; round++)
        {
            var found = new Dictionary<int, TypeConstraint?>();
            foreach (var assign in assignments)
            {
                var target = (SemanticExpression.Local)assign.Target;
                var widthBits = ((TypeConstraint.Float)target.Type).Width;
                var type = WholeRead(assign.Value, widthBits, hasHighLaneRead.Contains(target.Id), types, lookup, context);
                found[target.Id] = !found.TryGetValue(target.Id, out var known)
                    ? type
                    : known is not null && type is not null && TypeConstraintShape.Same(known, type) ? known : null;
            }

            var settled = new Dictionary<int, TypeConstraint>();
            foreach (var (id, type) in found)
            {
                if (type is not null)
                {
                    settled[id] = type;
                }
            }

            var stable = settled.Count == types.Count
                && settled.All(pair => types.TryGetValue(pair.Key, out var known) && TypeConstraintShape.Same(known, pair.Value));
            types = settled;
            if (stable)
            {
                break;
            }
        }

        if (types.Count == 0)
        {
            return new WholeValueReadRetypingResult(method, 0);
        }

        var retyped = 0;
        SemanticExpression Retype(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Local { Type: TypeConstraint.Float { Width: 32 or 64 or 128 } } local
                && types.TryGetValue(local.Id, out var type))
            {
                retyped++;
                return local with { Type = type };
            }

            return expression;
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, Retype))]
        }).ToList();
        return retyped == 0
            ? new WholeValueReadRetypingResult(method, 0)
            : new WholeValueReadRetypingResult(AccessPathFolding.WithBlocks(method, blocks), retyped);
    }

    /// <summary>一次赋值的值是不是一颗体积正好 <paramref name="bits"/> 位（或有高 lane 读的 8/16 字节值类型）的值类型（元素 / 字段读，或已定型局部的拷贝）。</summary>
    private static TypeConstraint? WholeRead(
        SemanticExpression value,
        int bits,
        bool hasHighLaneRead,
        IReadOnlyDictionary<int, TypeConstraint> types,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (value is SemanticExpression.Local { Id: var source } && types.TryGetValue(source, out var copied))
        {
            return copied;
        }

        return value is SemanticExpression.ArrayElement or SemanticExpression.Field
            && value.Type is TypeConstraint.ManagedValue { Type: { } key } managed
            && lookup.UnboxedInstanceSize(key, context) is int size
            && (size * 8 == bits || (bits == 32 && hasHighLaneRead && size is 8 or 16))
                ? managed
                : null;
    }
}
