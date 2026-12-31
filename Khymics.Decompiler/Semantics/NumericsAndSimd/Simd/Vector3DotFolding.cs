using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record Vector3DotFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>a.x * b.x + a.y * b.y + a.z * b.z</c> 收成 <c>Vector3.Dot(a, b)</c>。
///
/// Unity 的点积就是这一式；Plane.Raycast 内联之后会留下两次这样的和。
/// 字段名必须是 x/y/z——这是 Vector3 布局，不是某个游戏的字段。
/// </summary>
public static class Vector3DotFolding
{
    public static Vector3DotFoldingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var reachable = definitions.ToDictionary(entry => entry.Key, entry => entry.Value);
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], reachable, abi, ref folded);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }

                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var value
                    })
                {
                    reachable[local.Id] = value;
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

        return folded == 0
            ? new Vector3DotFoldingResult(method, 0)
            : new Vector3DotFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, abi, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, abi, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, abi, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, abi, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, abi, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, abi, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, abi, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <param name="insideWiderDot">
    /// 这个节点是一条更宽点积（同一对操作数上还有 x/y/z 之外分量的乘积，<c>Quaternion</c> / <c>Vector4</c> 的四项和）的子和：
    /// 不折。自底向上先把 <c>a.x*b.x + a.y*b.y + a.z*b.z</c> 折掉，就会剩下 <c>a.w*b.w + Dot(a, b)</c>。
    /// </param>
    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi,
        ref int folded,
        bool insideWiderDot = false)
    {
        var wider = expression is SemanticExpression.Binary { Operator: "+" or "+f" }
            && (insideWiderDot || WiderDot(expression, definitions));
        var current = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, abi, ref folded, wider && IsSum(binary.Left)),
                Right = Rewrite(binary.Right, definitions, abi, ref folded, wider && IsSum(binary.Right))
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, abi, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, abi, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, abi, ref folded)
                    : null
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, abi, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, abi, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, definitions, abi, ref folded) },
            SemanticExpression.NewArray createdArray => RewriteNewArray(createdArray, definitions, abi, ref folded),
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, abi, ref folded),
                Index = Rewrite(element.Index, definitions, abi, ref folded),
                Second = element.Second is { } second ? Rewrite(second, definitions, abi, ref folded) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : Rewrite(element.ExtraIndices, definitions, abi, ref folded)
            },
            SemanticExpression.Await awaited =>
                awaited with { Expression = Rewrite(awaited.Expression, definitions, abi, ref folded) },
            _ => expression
        };

        if (wider || TryDot(current, definitions, abi) is not { } dot)
        {
            if (!wider && TryNegatedDot(current, definitions, abi) is { } negatedDot)
            {
                folded++;
                return negatedDot;
            }

            return current;
        }

        folded++;
        return dot;
    }

    private static SemanticExpression RewriteNewArray(
        SemanticExpression.NewArray createdArray,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi,
        ref int folded)
    {
        var count = folded;
        var next = createdArray.MapOperands(operand => Rewrite(operand, definitions, abi, ref count));
        folded = count;
        return next;
    }

    private static bool IsSum(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "+f" };

    /// <summary>
    /// 和里有一对操作数的 x/y/z 乘积，同一对操作数上又有别的分量的乘积（<c>a.w * b.w</c>）：这是更宽的点积。
    /// </summary>
    private static bool WiderDot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var products = new List<(SemanticExpression Left, SemanticExpression Right, string Component)>();
        foreach (var term in FlattenSum(expression, definitions))
        {
            if (SemanticDefinitions.Deref(term, definitions) is SemanticExpression.Binary { Operator: "*" or "*f" } mul
                && AnyComponent(mul.Left, definitions) is { } left
                && AnyComponent(mul.Right, definitions) is { } right
                && left.Name == right.Name)
            {
                products.Add((left.Receiver, right.Receiver, left.Name));
            }
        }

        return products.Any(vector => vector.Component is "x" or "y" or "z"
            && products.Any(other => other.Component is not ("x" or "y" or "z")
                && (Same(other.Left, vector.Left) && Same(other.Right, vector.Right)
                    || Same(other.Left, vector.Right) && Same(other.Right, vector.Left))));
    }

    private static (SemanticExpression Receiver, string Name)? AnyComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Field
        {
            Receiver: { } value,
            Key.Name: var component
        }
            ? (VectorRoot(value, definitions), component)
            : null;

    private static SemanticExpression? TryDot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi)
    {
        // 局部的定义可能是点积，但不要在使用点展开——会把 CSE 拆成多次 Dot，
        // 再把原来的赋值变成 `_ = Dot(...)`。
        if (expression is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return null;
        }

        var terms = FlattenSum(expression, definitions);
        if (terms.Count != 3)
        {
            return null;
        }

        SemanticExpression? left = null;
        SemanticExpression? right = null;
        TypeKey? type = null;
        var components = new HashSet<string>(StringComparer.Ordinal);
        foreach (var term in terms)
        {
            if (!TryProduct(term, definitions, out var first, out var second, out var name)
                || !components.Add(name))
            {
                return null;
            }

            if (left is null)
            {
                left = first;
                right = second;
                type = Owner(first) ?? Owner(second);
                continue;
            }

            if (!Same(first, left) || !Same(second, right!))
            {
                if (!Same(first, right!) || !Same(second, left))
                {
                    return null;
                }
            }
        }

        if (left is null || right is null || !components.SetEquals(["x", "y", "z"]))
        {
            return null;
        }

        // 两个操作数得是同一种三分量向量：一边是 Quaternion（四分量，Quaternion.Dot 是四项和）、一边是 Vector3 时
        // 不是任何一个类型的 Dot（actor-controller QuaternionExt.DecomposeSwingTwist 曾成 `Quaternion.Dot(rThis, rAxis)`）。
        if (Owner(left) is { } leftType && Owner(right) is { } rightType && !TypeKey.SameDefinition(leftType, rightType)
            || abi is not null && type is { } measured
               && HfaValuePacking.HomogeneousCount(new TypeConstraint.ManagedValue(measured, expression.Evidence), abi) != 3)
        {
            return null;
        }

        var owner = type ?? new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");
        return new SemanticExpression.Call(
            new MethodKey(owner, "Dot"),
            "Dot",
            null,
            [left, right],
            CallDispatch.Direct,
            expression.Type is TypeConstraint.Float
                ? expression.Type
                : new TypeConstraint.Float(32, expression.Evidence),
            expression.Evidence);
    }

    private static SemanticExpression? TryNegatedDot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi)
    {
        if (expression is not SemanticExpression.Binary { Operator: "-" or "-f" })
        {
            return null;
        }

        var negatedTerms = new List<SemanticExpression>(4);
        if (!CollectNegatedTerms(expression, definitions, [], negatedTerms, 0) || negatedTerms.Count != 3)
        {
            return null;
        }

        var resultType = expression.Type is TypeConstraint.Float
            ? expression.Type
            : new TypeConstraint.Float(32, expression.Evidence);
        var syntheticSum = new SemanticExpression.Binary(
            "+f",
            negatedTerms[0],
            new SemanticExpression.Binary("+f", negatedTerms[1], negatedTerms[2], resultType, expression.Evidence),
            resultType,
            expression.Evidence);
        if (TryDot(syntheticSum, definitions, abi) is not { } dot)
        {
            return null;
        }

        return new SemanticExpression.Unary("-", dot, resultType, expression.Evidence);
    }

    private static bool CollectNegatedTerms(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visiting,
        List<SemanticExpression> terms,
        int depth)
    {
        if (depth >= MaxFlattenDepth || terms.Count > MaxFlattenTerms)
        {
            return false;
        }

        if (expression is SemanticExpression.Local local)
        {
            if (!visiting.Add(local.Id))
            {
                return false;
            }

            try
            {
                return definitions.TryGetValue(local.Id, out var defined)
                    && CollectNegatedTerms(defined, definitions, visiting, terms, depth + 1);
            }
            finally
            {
                visiting.Remove(local.Id);
            }
        }

        if (expression is SemanticExpression.Binary { Operator: "-" or "-f" } sub)
        {
            if (!CollectNegatedTerms(sub.Left, definitions, visiting, terms, depth + 1))
            {
                return false;
            }

            terms.Add(sub.Right);
            return true;
        }

        if (expression is SemanticExpression.Unary { Operator: "-" or "-f" } neg)
        {
            terms.Add(neg.Operand);
            return true;
        }

        return false;
    }

    private const int MaxFlattenDepth = 24;
    private const int MaxFlattenTerms = 64;

    private static List<SemanticExpression> FlattenSum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var terms = new List<SemanticExpression>(4);
        FlattenSum(expression, definitions, [], terms, 0);
        return terms;
    }

    private static void FlattenSum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visiting,
        List<SemanticExpression> terms,
        int depth)
    {
        if (terms.Count >= MaxFlattenTerms)
        {
            return;
        }

        if (depth >= MaxFlattenDepth)
        {
            terms.Add(expression);
            return;
        }

        // `acc = acc + term` 会把可达定义指回自己；Deref 只剥一层局部，
        // 再对左右臂递归就会围着同一棵 `+` 转。互指的两个局部也一样。
        if (expression is SemanticExpression.Local local)
        {
            if (!visiting.Add(local.Id))
            {
                terms.Add(expression);
                return;
            }

            try
            {
                if (definitions.TryGetValue(local.Id, out var defined))
                {
                    FlattenSum(defined, definitions, visiting, terms, depth + 1);
                }
                else
                {
                    terms.Add(expression);
                }
            }
            finally
            {
                visiting.Remove(local.Id);
            }

            return;
        }

        if (expression is SemanticExpression.Binary { Operator: "+" or "+f" } add)
        {
            FlattenSum(add.Left, definitions, visiting, terms, depth + 1);
            FlattenSum(add.Right, definitions, visiting, terms, depth + 1);
            return;
        }

        terms.Add(expression);
    }

    private static bool TryProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right,
        out string component)
    {
        left = right = default!;
        component = "";
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "*" or "*f"
            } mul)
        {
            return false;
        }

        if (!TryComponent(mul.Left, definitions, out left, out var leftName)
            || !TryComponent(mul.Right, definitions, out right, out var rightName)
            || leftName != rightName)
        {
            return false;
        }

        component = leftName;
        return true;
    }

    private static bool TryComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver,
        out string name)
    {
        receiver = default!;
        name = "";
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Field
            {
                Receiver: { } value,
                Key.Name: var component
            }
            || component is not ("x" or "y" or "z"))
        {
            return false;
        }

        receiver = VectorRoot(value, definitions);
        name = component;
        return true;
    }

    /// <summary>
    /// 只剥身份拷贝，不把 <c>n = v.normalized</c> 展开成 getter。点积要挂在那个局部上，
    /// 后面的 Approximately / 除法才能复用同一次归一化。
    /// </summary>
    private static SemanticExpression VectorRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition)
            && definition is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            current = definition;
        }

        return current;
    }

    private static TypeKey? Owner(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue managed
            ? managed.Type
            : expression is SemanticExpression.Call { Method: { } method }
                ? method.DeclaringType
                : expression is SemanticExpression.Field field
                    ? field.Key.DeclaringType
                    : null;

    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && ((first.Receiver is null && second.Receiver is null)
                    || first.Receiver is { } leftCall
                    && second.Receiver is { } rightCall
                    && Same(leftCall, rightCall)),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && ((first.Receiver is null && second.Receiver is null)
                    || first.Receiver is { } leftField
                    && second.Receiver is { } rightField
                    && Same(leftField, rightField)),
            // 同一个数组的同一格（`vertices[k].x * n.x + vertices[k].y * n.y + …`，g3 RFShatterAdvanced.IsCoplanar 内联的 GetDistanceToPoint）。
            (SemanticExpression.ArrayElement { Second: null } first, SemanticExpression.ArrayElement { Second: null } second) =>
                Same(first.Array, second.Array) && Same(first.Index, second.Index),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                SemanticConstants.TryInt64(first, out var leftIndex) && SemanticConstants.TryInt64(second, out var rightIndex) && leftIndex == rightIndex,
            _ => false
        };
}
