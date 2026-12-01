using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LTO 的死实参消除：被调方不读的形参，调用方不再准备寄存器，但实参的计算还在（有调用，删不掉）：
/// <c>_ = des + "," + sys.ToString(); staMgr.SendAdEvent(0, null, false);</c>。
/// 紧挨着的这次调用上有一格写着默认值，被调方的体确实不读这一格、类型又对得上（只有一格对得上）：值就是这一格的实参。被调方不读，放回去行为不变。
/// 判据只来自被调方自己的体和形参类型。
/// </summary>
public sealed class StructuredDeadArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return context.Callees is { } facts ? Block(body, facts) : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, ICalleeOutliningFacts facts)
    {
        var statements = block.Statements.Select(statement => Nested(statement, facts)).ToList();
        var changed = !statements.SequenceEqual(block.Statements);
        for (var index = 0; index + 1 < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var discarded } }
                && discarded.Type is not TypeConstraint.Unknown
                && statements[index + 1] is StructuredStatement.Semantic { Statement: var next } following
                && Carried(next) is { } call
                && WithArgument(call, discarded, facts) is { } rewritten)
            {
                statements[index + 1] = following with { Statement = Replaced(next, rewritten) };
                statements.RemoveAt(index);
                changed = true;
            }
        }

        return changed ? StructuredStatementFactory.Block(statements) : block;
    }

    private static StructuredStatement Nested(StructuredStatement statement, ICalleeOutliningFacts facts) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, facts),
            StructuredStatement.If branch => branch with
            {
                Then = Block(branch.Then, facts),
                Else = branch.Else is { } otherwise ? Block(otherwise, facts) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, facts) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, facts) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, facts) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, facts) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, facts) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, facts) })],
                Default = Block(selection.Default, facts)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Block(guarded.Body, facts),
                Handler = Block(guarded.Handler, facts),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = Block(c.Body, facts) })],
                Finally = guarded.Finally is { } fin ? Block(fin, facts) : null
            },
            _ => statement
        };

    private static SemanticExpression.Call? Carried(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Return { Value: SemanticExpression.Call call } => call,
            _ => null
        };

    private static SemanticStatement Replaced(SemanticStatement statement, SemanticExpression.Call call) =>
        statement switch
        {
            SemanticStatement.Expression expression => expression with { Value = call },
            SemanticStatement.Assign assign => assign with { Value = call },
            SemanticStatement.Return returned => returned with { Value = call },
            _ => statement
        };

    private static SemanticExpression.Call? WithArgument(SemanticExpression.Call call, SemanticExpression value, ICalleeOutliningFacts facts)
    {
        if (call is not { Dispatch: CallDispatch.Direct, Method: { } method }
            || call.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.Length != call.Arguments.Length
            || call.Receiver is { } receiver && !IsStable(receiver)
            || facts.ResolveMethod(method) is not { } member
            || facts.MemberBody(member) is not { } body)
        {
            return null;
        }

        var read = body.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        var slots = Enumerable.Range(0, call.Arguments.Length)
            .Where(index => IsDefault(call.Arguments[index])
                && !read.Contains(index)
                && Fits(value.Type, call.ParameterTypes[index]))
            .ToArray();
        // 实参从左到右求值：这一格前面的实参不能有副作用，否则挪到它们后面就换了先后。
        return slots is [var slot] && call.Arguments.Take(slot).All(IsStable)
            ? call with { Arguments = call.Arguments.SetItem(slot, value) }
            : null;
    }

    private static bool IsDefault(SemanticExpression argument) =>
        argument is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
        // 寄存器没人准备：入口带进来的或上一次调用留下的残值。
        || argument is SemanticExpression.Unknown unknown && SemanticAbi.IsPlaceholder(unknown)
        || argument is SemanticExpression.Constant constant
            && (constant.Value is null or false || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);

    private static bool IsStable(SemanticExpression expression) =>
        expression is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter;

    private static bool Fits(TypeConstraint value, TypeConstraint parameter) =>
        (value, parameter) switch
        {
            // 共享泛型的读（`List<string>` 的 get_Item）类型还是 T / object。
            (TypeConstraint.ManagedReference { Type: var from }, TypeConstraint.ManagedReference { Type: { } to }) =>
                from is { } known && TypeKey.SameDefinition(known, to) || SharedGenericUseFolding.MayHoldSharedArgument(value),
            (TypeConstraint.ManagedValue { Type: var from }, TypeConstraint.ManagedValue { Type: var to }) => TypeKey.SameDefinition(from, to),
            (TypeConstraint.Integer { Width: var from }, TypeConstraint.Integer { Width: var to }) => from == to,
            (TypeConstraint.Float { Width: var from }, TypeConstraint.Float { Width: var to }) => from == to,
            (TypeConstraint.Enum { Type: var from }, TypeConstraint.Enum { Type: var to }) => TypeKey.SameDefinition(from, to),
            _ => false
        };
}
