using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

public sealed record BaseConstructorFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 删掉无参基类构造调用。C# 的 <c>: base()</c> 是隐式的；il2cpp 却会留下
/// <c>call.unknown(this, metadata.method:Base::.ctor)</c>。带用户实参的
/// <c>base(x)</c> 不动。
/// </summary>
public static class BaseConstructorFolding
{
    public static BaseConstructorFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (IsParameterlessBaseCtor(statement, assignments))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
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
            ? new BaseConstructorFoldingResult(method, 0)
            : new BaseConstructorFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool IsParameterlessBaseCtor(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        };
        return value is not null && IsParameterlessBaseCtor(value, assignments);
    }

    private static bool IsParameterlessBaseCtor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.Call call
            && (call.DisplayName is ".ctor" || call.Method?.Name is ".ctor")
            && call.Arguments.IsDefaultOrEmpty
            && IsThis(call.Receiver, assignments))
        {
            return true;
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } intrinsic
            || intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        var sawThis = false;
        var sawCtor = false;
        foreach (var argument in intrinsic.Arguments)
        {
            var current = Unwrap(argument, assignments);
            if (IsThis(current, assignments))
            {
                sawThis = true;
                continue;
            }

            if (IsCtorUsage(current, assignments))
            {
                sawCtor = true;
                continue;
            }

            if (current is SemanticExpression.Unknown)
            {
                continue;
            }

            return false;
        }

        return sawThis && sawCtor;
    }

    private static bool IsThis(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression is null ? null : Unwrap(expression, assignments);
        return current is SemanticExpression.Parameter { Index: -1 };
    }

    private static bool IsCtorUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.Call { DisplayName: ".ctor" })
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out _,
                out var methodName)
            && methodName is ".ctor" or ".cctor";
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }
}
