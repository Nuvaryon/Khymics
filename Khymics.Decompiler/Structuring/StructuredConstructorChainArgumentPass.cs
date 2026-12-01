using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>public X(X other, int a) : this(a, other != null ? other.b : -1f)</c>：实参的三目编成 if/else 给局部赋值，汇合后才调本类 / 基类构造。
/// 构造初始化器里只能写表达式，局部提不上去，发射层只能留 <c>CallUnknown(".ctor", …)</c>。
/// 紧挨着构造调用的 if/else 两臂都只是给同一组局部赋纯读、这些局部又只当这次调用的实参时，收回三目。
/// </summary>
public sealed class StructuredConstructorChainArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.Semantic.Method.Name != ".ctor" || context.Semantic.IsStatic)
        {
            return body;
        }

        var statements = body.Statements;
        var chain = -1;
        for (var index = 0; index < statements.Length && chain < 0; index++)
        {
            if (ChainCall(statements[index]) is not null)
            {
                chain = index;
            }
        }

        while (chain > 0 && ChainCall(statements[chain]) is { } call)
        {
            if (statements[chain - 1] is StructuredStatement.If { Else: { } otherwise } conditional
                && IsPure(conditional.Condition)
                && Assignments(conditional.Then) is { } whenTrue
                && Assignments(otherwise) is { } whenFalse
                && whenTrue.Count > 0
                && whenTrue.Keys.ToHashSet().SetEquals(whenFalse.Keys)
                && OnlyChainArguments(body, conditional, call, whenTrue.Keys))
            {
                var arguments = call.Arguments.Select(argument => argument is SemanticExpression.Local local && whenTrue.TryGetValue(local.Id, out var value)
                    ? new SemanticExpression.RuntimeIntrinsic("ssa.select", [conditional.Condition, value, whenFalse[local.Id]], local.Type, argument.Evidence)
                    : argument).ToImmutableArray();
                var site = (StructuredStatement.Semantic)statements[chain];
                statements = statements
                    .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                    .RemoveAt(chain - 1);
                chain--;
                continue;
            }

            // 单臂条件赋值（C# `x = a ?? b` 在构造初始化器里降成 `t = a; if (t == null) { t = b; } this..ctor(t);`）：
            // 初值纯无副作用且 t 仅在这两句与构造调用中出现时，收回 `ssa.select` 条件表达式并代入初始化器。
            if (chain >= 2
                && statements[chain - 1] is StructuredStatement.If { Else: null } singleArm
                && IsPure(singleArm.Condition)
                && singleArm.Then.Statements is
                [
                    StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local fallbackTarget, Value: var fallbackValue }
                    }
                ]
                && IsChainArgumentExpression(fallbackValue)
                && !SemanticExpressionWalk.All(fallbackValue).OfType<SemanticExpression.Local>().Any(l => l.Id == fallbackTarget.Id)
                && statements[chain - 2] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local initTarget, Value: var initValue }
                }
                && initTarget.Id == fallbackTarget.Id
                && IsPure(initValue)
                && TrySingleChainArgumentIndex(call, initTarget.Id, out var singleArgIndex)
                && PrecedingArgumentsArePure(call, singleArgIndex)
                && MentionsIn(body, initTarget.Id) == 3 + MentionsInExpression(singleArm.Condition, initTarget.Id))
            {
                var substitutedCondition = SemanticExpressionMap.Map(
                    singleArm.Condition,
                    expr => expr is SemanticExpression.Local l && l.Id == initTarget.Id ? initValue : expr);
                var selected = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [substitutedCondition, fallbackValue, initValue],
                    initTarget.Type,
                    call.Arguments[singleArgIndex].Evidence);
                var site = (StructuredStatement.Semantic)statements[chain];
                var arguments = call.Arguments.SetItem(singleArgIndex, selected);
                statements = statements
                    .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                    .RemoveAt(chain - 1)
                    .RemoveAt(chain - 2);
                chain -= 2;
                continue;
            }

            // ECMA-334 §15.11.2：`: this(a, new B())` / `: base(...)` 实参从左到右求值；
            // 紧邻在构造链调用前的单次使用临时局部（如 `FormatterConverter fc = new FormatterConverter(); this..ctor(default, fc);`）
            // 在其左侧实参均无副作用时可直接代入初始化器，避免发射层退回 CallUnknown(".ctor", this, ...)。
            if (statements[chain - 1] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temp, Value: var initializerValue }
                }
                && IsChainArgumentExpression(initializerValue)
                && TrySingleChainArgumentIndex(call, temp.Id, out var argIndex)
                && PrecedingArgumentsArePure(call, argIndex)
                && MentionsIn(body, temp.Id) == 2)
            {
                var site = (StructuredStatement.Semantic)statements[chain];
                var arguments = call.Arguments.SetItem(argIndex, initializerValue);
                statements = statements
                    .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                    .RemoveAt(chain - 1);
                chain--;
                continue;
            }

            break;
        }

        return statements == body.Statements ? body : StructuredStatementFactory.Block(statements);
    }

    private static int MentionsInExpression(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Count(l => l.Id == localId);

    private static bool IsChainArgumentExpression(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => field.Receiver is null || IsChainArgumentExpression(field.Receiver),
            SemanticExpression.Unary unary => IsChainArgumentExpression(unary.Operand),
            SemanticExpression.Binary binary => IsChainArgumentExpression(binary.Left) && IsChainArgumentExpression(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true } => true,
            SemanticExpression.Call call => (call.Receiver is null || IsChainArgumentExpression(call.Receiver))
                && call.Arguments.All(IsChainArgumentExpression),
            SemanticExpression.NewObject created => created.Arguments.All(IsChainArgumentExpression),
            SemanticExpression.NewArray array => (array.Length is null || IsChainArgumentExpression(array.Length))
                && array.Elements.All(IsChainArgumentExpression),
            _ => false
        };

    private static bool TrySingleChainArgumentIndex(SemanticExpression.Call call, int localId, out int argIndex)
    {
        argIndex = -1;
        for (var i = 0; i < call.Arguments.Length; i++)
        {
            if (call.Arguments[i] is SemanticExpression.Local local && local.Id == localId)
            {
                if (argIndex >= 0)
                {
                    return false;
                }

                argIndex = i;
            }
            else if (SemanticExpressionWalk.All(call.Arguments[i]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
            {
                return false;
            }
        }

        return argIndex >= 0;
    }

    private static bool PrecedingArgumentsArePure(SemanticExpression.Call call, int argIndex)
    {
        for (var i = 0; i < argIndex; i++)
        {
            var arg = call.Arguments[i];
            if (!IsPure(arg) && arg is not SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
            {
                return false;
            }
        }

        return true;
    }

    private static int MentionsIn(StructuredStatement.Block body, int localId)
    {
        var mentions = 0;
        StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is SemanticExpression.Local local && local.Id == localId)
            {
                mentions++;
            }

            return expression;
        });
        return mentions;
    }

    private static SemanticExpression.Call? ChainCall(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Parameter { Index: -1 } } call
            }
        }
            ? call
            : null;

    /// <summary>一臂的语句全是给局部赋纯读（每个局部一次）时的 局部 → 值。</summary>
    private static Dictionary<int, SemanticExpression>? Assignments(StructuredStatement.Block arm)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in arm.Statements)
        {
            if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                || !IsPure(value)
                || !values.TryAdd(target.Id, value))
            {
                return null;
            }
        }

        return values;
    }

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
            SemanticExpression.Unary unary => IsPure(unary.Operand),
            SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
            _ => false
        };

    /// <summary>这组局部在这个 if/else 之外只作为这次调用的整条实参出现。</summary>
    private static bool OnlyChainArguments(
        StructuredStatement.Block body,
        StructuredStatement.If conditional,
        SemanticExpression.Call call,
        IEnumerable<int> locals)
    {
        var ids = locals.ToHashSet();
        if (ids.Any(id => call.Arguments.Count(argument => argument is SemanticExpression.Local local && local.Id == id) != 1))
        {
            return false;
        }

        var allowed = ids.Count + ids.Count + ids.Count;
        var mentions = 0;
        StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is SemanticExpression.Local local && ids.Contains(local.Id))
            {
                mentions++;
            }

            return expression;
        });
        return mentions == allowed;
    }
}
