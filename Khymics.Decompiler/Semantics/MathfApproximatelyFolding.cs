using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record MathfApproximatelyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把内联的 <c>Mathf.Approximately</c> 收回去。
///
/// Unity 的实现是
/// <c>Abs(b - a) &lt; Max(1e-6 * Max(Abs(a), Abs(b)), Epsilon * 8)</c>。
/// 和 0 比时 <c>Abs(0)</c> 会收成 <c>Max(Abs(a), 0)</c>，也认。
/// </summary>
public static class MathfApproximatelyFolding
{
    private static readonly TypeKey Mathf =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");

    public static MathfApproximatelyFoldingResult Apply(SemanticMethod method)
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
                var next = Rewrite(statements[index], reachable, ref folded);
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
            ? new MathfApproximatelyFoldingResult(method, 0)
            : new MathfApproximatelyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var current = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, ref folded),
                Right = Rewrite(binary.Right, definitions, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, ref folded) },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, ref folded)
                    : null
            },
            _ => expression
        };

        if (TryApproximately(current, definitions) is not { } matched)
        {
            return current;
        }

        folded++;
        return matched;
    }

    private static SemanticExpression? TryApproximately(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare)
        {
            return null;
        }

        var left = compare.Left;
        var right = compare.Right;
        var less = compare.Operator is "<" or "<=";
        if (TryAbsDiff(left, definitions, out var first, out var second)
            && TryThreshold(right, first, second, definitions))
        {
            var call = Approximately(first, second, compare);
            return less
                ? call
                : new SemanticExpression.Unary("!", call, call.Type, compare.Evidence);
        }

        if (TryAbsDiff(right, definitions, out first, out second)
            && TryThreshold(left, first, second, definitions))
        {
            var call = Approximately(first, second, compare);
            return less
                ? new SemanticExpression.Unary("!", call, call.Type, compare.Evidence)
                : call;
        }

        return null;
    }

    private static bool TryThreshold(
        SemanticExpression expression,
        SemanticExpression first,
        SemanticExpression second,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryMax(expression, definitions, out var left, out var right))
        {
            return false;
        }

        return TryScaledAbsMax(left, first, second, definitions) && TryEpsilon8(right, definitions)
            || TryScaledAbsMax(right, first, second, definitions) && TryEpsilon8(left, definitions);
    }

    private static bool TryScaledAbsMax(
        SemanticExpression expression,
        SemanticExpression first,
        SemanticExpression second,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryMul(expression, definitions, out var left, out var right))
        {
            return false;
        }

        return IsTiny(left, 1e-6f, definitions) && TryAbsPairMax(right, first, second, definitions)
            || IsTiny(right, 1e-6f, definitions) && TryAbsPairMax(left, first, second, definitions);
    }

    private static bool TryAbsPairMax(
        SemanticExpression expression,
        SemanticExpression first,
        SemanticExpression second,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (TryMax(expression, definitions, out var left, out var right))
        {
            return IsAbsOf(left, first, definitions) && IsAbsOfOrZero(right, second, definitions)
                || IsAbsOf(right, first, definitions) && IsAbsOfOrZero(left, second, definitions)
                || IsAbsOf(left, second, definitions) && IsAbsOfOrZero(right, first, definitions)
                || IsAbsOf(right, second, definitions) && IsAbsOfOrZero(left, first, definitions);
        }

        return IsAbsOf(expression, first, definitions) && IsZero(second, definitions)
            || IsAbsOf(expression, second, definitions) && IsZero(first, definitions);
    }

    private static bool TryAbsDiff(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression first,
        out SemanticExpression second)
    {
        first = second = default!;
        if (!TryAbs(expression, definitions, out var inner))
        {
            return false;
        }

        if (TrySub(inner, definitions, out first, out second))
        {
            return true;
        }

        first = inner;
        second = new SemanticExpression.Constant(
            0f,
            new TypeConstraint.Float(32, inner.Evidence),
            inner.Evidence);
        return true;
    }

    private static bool TryEpsilon8(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryMul(expression, definitions, out var left, out var right))
        {
            return false;
        }

        return IsEight(left, definitions) && IsEpsilon(right, definitions)
            || IsEight(right, definitions) && IsEpsilon(left, definitions);
    }

    private static bool TryAbs(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression inner)
    {
        inner = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        switch (current)
        {
            case SemanticExpression.Call { Arguments: [var argument] } call
                when (call.Method?.Name ?? call.DisplayName) is "Abs":
                inner = argument;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.fabs",
                Arguments: [var operand]
            }:
                inner = operand;
                return true;
            default:
                return false;
        }
    }

    private static bool TrySub(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        left = right = default!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "-" or "-f"
            } binary)
        {
            return false;
        }

        left = binary.Left;
        right = binary.Right;
        return true;
    }

    private static bool TryMul(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        left = right = default!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "*" or "*f"
            } binary)
        {
            return false;
        }

        left = binary.Left;
        right = binary.Right;
        return true;
    }

    private static bool TryMax(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        left = right = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Call { Arguments: [var first, var second] } call
            && (call.Method?.Name ?? call.DisplayName) is "Max")
        {
            left = first;
            right = second;
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            && SemanticDefinitions.Deref(condition, definitions) is SemanticExpression.Binary compare
            && compare.Operator is ">" or ">=" or "<" or "<=")
        {
            if (compare.Operator is ">" or ">=")
            {
                left = compare.Left;
                right = compare.Right;
                return Same(whenTrue, compare.Left, definitions)
                    && Same(whenFalse, compare.Right, definitions);
            }

            left = compare.Right;
            right = compare.Left;
            return Same(whenTrue, compare.Right, definitions)
                && Same(whenFalse, compare.Left, definitions);
        }

        return false;
    }

    private static bool IsAbsOf(
        SemanticExpression expression,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryAbs(expression, definitions, out var inner) && Same(inner, value, definitions);

    private static bool IsAbsOfOrZero(
        SemanticExpression expression,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsAbsOf(expression, value, definitions)
        || IsZero(value, definitions) && IsZero(expression, definitions);

    private static bool IsZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Constant
        {
            Value: { } value
        } && value is 0 or 0L or 0UL or 0f or 0d or 0u;

    private static bool IsEight(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return SemanticConstants.TryInt64(current, out var bits) && bits == 8
            || IsTiny(current, 8f);
    }

    private static bool IsTiny(
        SemanticExpression expression,
        float expected,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        var current = definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Constant { Value: { } value }
            && value switch
            {
                float real => MathF.Abs(real - expected) <= expected * 0.01f + 1e-12f,
                double real => Math.Abs(real - expected) <= expected * 0.01 + 1e-12,
                _ => false
            };
    }

    private static bool IsEpsilon(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) switch
        {
            SemanticExpression.Field { Key.Name: "Epsilon" } => true,
            SemanticExpression.Call call
                when (call.Method?.Name ?? call.DisplayName) is "get_Epsilon" or "Epsilon" =>
                true,
            _ => false
        };

    private static SemanticExpression Approximately(
        SemanticExpression first,
        SemanticExpression second,
        SemanticExpression origin)
    {
        var left = first;
        var right = second;
        if (IsLiteralZero(left) && !IsLiteralZero(right))
        {
            (left, right) = (right, left);
        }

        if (IsLiteralZero(right))
        {
            right = new SemanticExpression.Constant(
                0f,
                new TypeConstraint.Float(32, origin.Evidence),
                origin.Evidence);
        }

        return new SemanticExpression.Call(
            new MethodKey(Mathf, "Approximately"),
            "Approximately",
            null,
            [left, right],
            CallDispatch.Direct,
            new TypeConstraint.Integer(1, Signedness.Unsigned, origin.Evidence),
            origin.Evidence);
    }

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var first = SemanticDefinitions.Deref(left, definitions);
        var second = SemanticDefinitions.Deref(right, definitions);
        return first is SemanticExpression.Local leftLocal
            && second is SemanticExpression.Local rightLocal
                ? leftLocal.Id == rightLocal.Id
                : first.Equals(second);
    }

    private static bool IsLiteralZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value is 0 or 0L or 0UL or 0f or 0d or 0u;
}
