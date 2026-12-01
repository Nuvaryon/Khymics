using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

internal static class SemanticLocalCollector
{
    public static HashSet<int> Collect(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            Visit(statement, result);
        }

        return result;
    }

    private static void Visit(SemanticStatement statement, ISet<int> result)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                Visit(assign.Target, result);
                Visit(assign.Value, result);
                break;
            case SemanticStatement.Expression expression:
                Visit(expression.Value, result);
                break;
            case SemanticStatement.Return { Value: not null } returned:
                Visit(returned.Value, result);
                break;
            case SemanticStatement.Throw thrown:
                Visit(thrown.Value, result);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    Visit(argument, result);
                }

                break;
            case SemanticStatement.ConditionalBranch branch:
                Visit(branch.Condition, result);
                break;
            case SemanticStatement.IndirectBranch branch:
                Visit(branch.Target, result);
                break;
        }
    }

    private static void Visit(SemanticExpression expression, ISet<int> result)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                result.Add(local.Id);
                break;
            case SemanticExpression.Binary binary:
                Visit(binary.Left, result);
                Visit(binary.Right, result);
                break;
            case SemanticExpression.Unary unary:
                Visit(unary.Operand, result);
                break;
            case SemanticExpression.Call call:
                if (call.Receiver is not null)
                {
                    Visit(call.Receiver, result);
                }

                foreach (var argument in call.Arguments)
                {
                    Visit(argument, result);
                }

                break;
            case SemanticExpression.Field { Receiver: not null } field:
                Visit(field.Receiver, result);
                break;
            case SemanticExpression.ArrayElement element:
                Visit(element.Array, result);
                Visit(element.Index, result);
                if (element.Second is { } trailing)
                {
                    Visit(trailing, result);
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        Visit(extra, result);
                    }
                }

                break;
            case SemanticExpression.Dereference deref:
                Visit(deref.Pointer, result);
                break;
            case SemanticExpression.AddressOf addr:
                Visit(addr.Target, result);
                break;
            case SemanticExpression.StackAlloc stackAlloc:
                Visit(stackAlloc.Count, result);
                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Visit(argument, result);
                }

                break;
            case SemanticExpression.NewArray array:
                foreach (var item in array.Lengths.Concat(array.Elements.IsDefault ? [] : array.Elements))
                {
                    Visit(item, result);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Visit(argument, result);
                }

                break;
            case SemanticExpression.Await awaitExpression:
                Visit(awaitExpression.Expression, result);
                break;
            case SemanticExpression.Lambda lambda:
                if (lambda.StructuredBody is { } structured)
                {
                    foreach (var local in StructuredExpressionWalk.All(structured).OfType<SemanticExpression.Local>())
                    {
                        result.Add(local.Id);
                    }
                }
                else
                {
                    foreach (var item in lambda.BodyStatements)
                    {
                        Visit(item, result);
                    }
                }

                break;
        }
    }
}
