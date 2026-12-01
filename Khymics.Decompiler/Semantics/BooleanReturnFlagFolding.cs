using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record BooleanReturnFlagFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「只写 0/1、再当成方法返回值」的整数旗标收成 <c>bool</c>。
///
/// il2cpp 的 bool 在 ARM64 上就是 w0 里的 0/1。源码是 <c>return true</c> /
/// <c>return false</c>，二进制常收成 <c>x = 1; return x</c>。发射器看见整数会写成
/// <c>return num != 0</c>。方法返回类型已经是 bool、且这个局部没有别的用法时，
/// 那就是返回值本身。
/// </summary>
public static class BooleanReturnFlagFolding
{
    public static BooleanReturnFlagFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (BooleanType(method) is not { } boolean)
        {
            return new BooleanReturnFlagFoldingResult(method, 0);
        }

        var flags = CollectFlags(method);
        if (flags.Count == 0)
        {
            return new BooleanReturnFlagFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, flags, boolean, ref folded);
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
            ? new BooleanReturnFlagFoldingResult(method, 0)
            : new BooleanReturnFlagFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<int> CollectFlags(SemanticMethod method)
    {
        var assigned = new Dictionary<int, bool>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            assigned[local.Id] = assigned.GetValueOrDefault(local.Id, true)
                && IsFlagValue(assign.Value)
                && !RefersTo(assign.Value, local.Id);
        }

        var candidates = assigned
            .Where(entry => entry.Value)
            .Select(entry => entry.Key)
            .ToHashSet();
        if (candidates.Count == 0)
        {
            return candidates;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local used
                    && candidates.Contains(used.Id)
                    && !IsAllowedUse(statement, used.Id))
                {
                    candidates.Remove(used.Id);
                }
            }
        }

        var returned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Return { Value: { } value })
            {
                continue;
            }

            foreach (var id in candidates)
            {
                if (IsReturnedFlag(value, id))
                {
                    returned.Add(id);
                }
            }
        }

        candidates.IntersectWith(returned);
        return candidates;
    }

    private static bool IsAllowedUse(SemanticStatement statement, int id) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local target } when target.Id == id =>
                true,
            SemanticStatement.Return { Value: { } value } => IsReturnedFlag(value, id),
            _ => false
        };

    private static bool IsReturnedFlag(SemanticExpression expression, int id)
    {
        if (expression is SemanticExpression.Local local && local.Id == id)
        {
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var inner]
            })
        {
            return IsReturnedFlag(inner, id);
        }

        if (TryLowBit(expression, out var masked))
        {
            return IsReturnedFlag(masked, id);
        }

        return expression is SemanticExpression.Binary
            {
                Operator: "!=" or "==",
                Left: var left,
                Right: var right
            }
            && (IsReturnedFlag(left, id) && IsZeroOne(right)
                || IsReturnedFlag(right, id) && IsZeroOne(left));
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlySet<int> flags,
        TypeConstraint boolean,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => RewriteAssign(assign, flags, boolean, ref folded),
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = UnwrapReturned(value, flags, boolean, ref folded) },
            SemanticStatement.Expression expression => expression with
            {
                Value = RetypeLocal(expression.Value, flags, boolean)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RetypeLocal(branch.Condition, flags, boolean)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RetypeLocal(thrown.Value, flags, boolean)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = [.. store.Arguments.Select(argument =>
                    RetypeLocal(argument, flags, boolean))]
            },
            _ => statement
        };

    private static SemanticStatement RewriteAssign(
        SemanticStatement.Assign assign,
        IReadOnlySet<int> flags,
        TypeConstraint boolean,
        ref int folded)
    {
        var target = RetypeLocal(assign.Target, flags, boolean);
        var flagTarget = target is SemanticExpression.Local local && flags.Contains(local.Id);
        var value = flagTarget
            ? RewriteAssigned(assign.Value, flags, boolean, ref folded)
            : RetypeLocal(assign.Value, flags, boolean);
        return assign with { Target = target, Value = value };
    }

    private static SemanticExpression RewriteAssigned(
        SemanticExpression value,
        IReadOnlySet<int> flags,
        TypeConstraint boolean,
        ref int folded)
    {
        var peeled = PeelLowBit(value);
        if (IsZeroOne(peeled))
        {
            folded++;
            return BooleanConstant(peeled, boolean);
        }

        if (!IsFlagValue(peeled))
        {
            return RetypeLocal(value, flags, boolean);
        }

        folded++;
        return AsBoolean(peeled, flags, boolean);
    }

    private static SemanticExpression UnwrapReturned(
        SemanticExpression value,
        IReadOnlySet<int> flags,
        TypeConstraint boolean,
        ref int folded)
    {
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var inner]
            })
        {
            folded++;
            return UnwrapReturned(inner, flags, boolean, ref folded);
        }

        if (TryLowBit(value, out var masked))
        {
            folded++;
            return UnwrapReturned(masked, flags, boolean, ref folded);
        }

        if (value is SemanticExpression.Binary { Operator: "!=" or "==" } compare
            && TryFlagAndZeroOne(compare, flags, out var flag, out var zeroOne))
        {
            folded++;
            var local = RetypeLocal(flag, flags, boolean);
            var isTrueLiteral = !IsZero(zeroOne);
            var keep = compare.Operator == "==" ? isTrueLiteral : !isTrueLiteral;
            return keep
                ? local
                : new SemanticExpression.Unary("!", local, boolean, compare.Evidence);
        }

        return RetypeLocal(value, flags, boolean);
    }

    private static bool TryFlagAndZeroOne(
        SemanticExpression.Binary compare,
        IReadOnlySet<int> flags,
        out SemanticExpression flag,
        out SemanticExpression zeroOne)
    {
        if (IsFlag(compare.Left, flags) && IsZeroOne(compare.Right))
        {
            flag = compare.Left;
            zeroOne = compare.Right;
            return true;
        }

        if (IsFlag(compare.Right, flags) && IsZeroOne(compare.Left))
        {
            flag = compare.Right;
            zeroOne = compare.Left;
            return true;
        }

        flag = default!;
        zeroOne = default!;
        return false;
    }

    private static bool IsFlag(SemanticExpression expression, IReadOnlySet<int> flags) =>
        expression is SemanticExpression.Local local && flags.Contains(local.Id);

    private static SemanticExpression RetypeLocal(
        SemanticExpression expression,
        IReadOnlySet<int> flags,
        TypeConstraint boolean) =>
        expression is SemanticExpression.Local local && flags.Contains(local.Id)
            ? local with { Type = boolean }
            : expression;

    private static SemanticExpression AsBoolean(
        SemanticExpression value,
        IReadOnlySet<int> flags,
        TypeConstraint boolean) =>
        RetypeLocal(value, flags, boolean) is SemanticExpression.Local local
            ? local with { Type = boolean }
            : value with { Type = boolean };

    private static SemanticExpression PeelLowBit(SemanticExpression expression) =>
        TryLowBit(expression, out var inner) ? PeelLowBit(inner) : expression;

    private static bool TryLowBit(SemanticExpression expression, out SemanticExpression inner)
    {
        if (expression is SemanticExpression.Binary { Operator: "&" } binary)
        {
            if (IsIntegerLiteral(binary.Left, 1) && !IsIntegerLiteral(binary.Right, 1))
            {
                inner = binary.Right;
                return true;
            }

            if (IsIntegerLiteral(binary.Right, 1) && !IsIntegerLiteral(binary.Left, 1))
            {
                inner = binary.Left;
                return true;
            }
        }

        inner = default!;
        return false;
    }

    private static SemanticExpression BooleanConstant(
        SemanticExpression value,
        TypeConstraint boolean) =>
        new SemanticExpression.Constant(!IsZero(value), boolean, value.Evidence);

    private static TypeConstraint? BooleanType(SemanticMethod method)
    {
        if (IsBooleanLike(method.ReturnType))
        {
            return method.ReturnType;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "abi.return_cast",
                        Type: var type
                    }
                }
                && IsBooleanLike(type))
            {
                return type;
            }
        }

        return null;
    }

    private static bool IsBooleanLike(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type.Namespace: "System", Type.Name: "Boolean" }
            or TypeConstraint.Enum { Type.Namespace: "System", Type.Name: "Boolean" };

    private static bool RefersTo(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local local && local.Id == id);

    private static bool IsFlagValue(SemanticExpression expression) =>
        IsZeroOne(PeelLowBit(expression))
        || IsBooleanLike(PeelLowBit(expression).Type);

    private static bool IsZeroOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value } constant
        && constant.Type is not TypeConstraint.Float
        && (value is bool || IsInteger(value, 0) || IsInteger(value, 1));

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && (IsInteger(value, 0) || value is false);

    private static bool IsIntegerLiteral(SemanticExpression expression, long expected) =>
        SemanticConstants.TryInt64(expression, out var bits) && bits == expected;

    private static bool IsInteger(object value, long expected) =>
        SemanticConstants.TryInt64(value, out var bits) && bits == expected;
}
