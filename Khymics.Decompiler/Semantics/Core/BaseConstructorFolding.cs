using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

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
        var folded = 0;
        var rewritten = RewriteBlocks(method.Blocks, method.Method.DeclaringType, assignments, ref folded);

        return folded == 0
            ? new BaseConstructorFoldingResult(method, 0)
            : new BaseConstructorFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, SemanticBlock> RewriteBlocks(
        IReadOnlyList<SemanticBlock> blocks,
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (IsParameterlessBaseCtor(statement, currentOwner, assignments))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                var next = RewriteLambdasInStatement(statement, currentOwner, assignments, ref folded);
                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                }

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

        return rewritten;
    }

    private static SemanticStatement RewriteLambdasInStatement(
        SemanticStatement statement,
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> outerAssignments,
        ref int folded)
    {
        var changed = false;
        var localFolded = 0;
        var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
        {
            if (expression is not SemanticExpression.Lambda lambda)
            {
                return expression;
            }

            var updated = RewriteLambda(lambda, currentOwner, outerAssignments, ref localFolded);
            if (!ReferenceEquals(updated, lambda))
            {
                changed = true;
            }

            return updated;
        });
        folded += localFolded;
        return changed ? rewritten : statement;
    }

    private static SemanticExpression.Lambda RewriteLambda(
        SemanticExpression.Lambda lambda,
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> outerAssignments,
        ref int folded)
    {
        var nextLambda = lambda;
        if (!lambda.Body.IsDefaultOrEmpty)
        {
            var lambdaAssignments = MergeAssignments(outerAssignments, lambda.Body);
            var body = ImmutableArray.CreateBuilder<SemanticStatement>(lambda.Body.Length);
            var bodyChanged = false;
            foreach (var stmt in lambda.Body)
            {
                if (IsParameterlessBaseCtor(stmt, currentOwner, lambdaAssignments))
                {
                    folded++;
                    bodyChanged = true;
                    continue;
                }

                var next = RewriteLambdasInStatement(stmt, currentOwner, lambdaAssignments, ref folded);
                if (!ReferenceEquals(next, stmt))
                {
                    bodyChanged = true;
                }

                body.Add(next);
            }

            if (bodyChanged)
            {
                nextLambda = nextLambda with { Body = body.ToImmutable() };
            }
        }

        if (nextLambda.Graph is { } graph)
        {
            var graphAssignments = MergeAssignments(outerAssignments, SemanticMethodWalk.AllStatements(graph));
            var graphOwner = graph.Method.DeclaringType;
            var graphRewritten = RewriteBlocks(graph.Blocks, graphOwner, graphAssignments, ref folded);
            if (graphRewritten.Count > 0)
            {
                nextLambda = nextLambda with { Graph = SemanticReachability.KeepReachable(graph, graphRewritten) };
            }
        }

        return nextLambda;
    }

    private static IReadOnlyDictionary<int, SemanticExpression> MergeAssignments(
        IReadOnlyDictionary<int, SemanticExpression> outerAssignments,
        IEnumerable<SemanticStatement> statements)
    {
        var merged = new Dictionary<int, SemanticExpression>(outerAssignments);
        var localCounts = new Dictionary<int, int>();
        var localValues = new Dictionary<int, SemanticExpression>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                localCounts[local.Id] = localCounts.GetValueOrDefault(local.Id) + 1;
                localValues[local.Id] = assign.Value;
            }
        }

        foreach (var (id, value) in localValues)
        {
            if (localCounts[id] == 1)
            {
                merged[id] = value;
            }
        }

        return merged;
    }

    private static bool IsParameterlessBaseCtor(
        SemanticStatement statement,
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        };
        return value is not null && IsParameterlessBaseCtor(value, currentOwner, assignments);
    }

    private static bool IsParameterlessBaseCtor(
        SemanticExpression expression,
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.Call call
            && (call.DisplayName is ".ctor" || call.Method?.Name is ".ctor")
            && call.Method is { DeclaringType: var owner }
            && !TypeKey.SameDefinition(owner, currentOwner)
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

            if (IsCtorUsage(current, currentOwner, assignments))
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
        TypeKey currentOwner,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.Call { DisplayName: ".ctor", Method: { } callMethod })
        {
            return !TypeKey.SameDefinition(callMethod.DeclaringType, currentOwner);
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName,
                out var methodName)
            && methodName == ".ctor"
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } targetOwner
            && !TypeKey.SameDefinition(targetOwner, currentOwner);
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
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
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
