using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit;

internal static class EvidenceWalker
{
    public static IReadOnlyList<EvidenceRef> Collect(StructuredStatement root)
    {
        var result = new HashSet<EvidenceRef>();
        Visit(root, result);
        return result
            .OrderBy(item => item.AddressStart ?? ulong.MaxValue)
            .ThenBy(item => item.RuleId, StringComparer.Ordinal)
            .ThenBy(item => item.SourceKind)
            .ThenBy(item => item.Confidence)
            .ThenBy(item => item.AddressEnd ?? ulong.MaxValue)
            .ThenBy(item => item.MetadataToken ?? uint.MaxValue)
            .ThenBy(item => item.ImageHash, StringComparer.Ordinal)
            .ThenBy(item => item.UnityProfile, StringComparer.Ordinal)
            .ThenBy(item => item.Note, StringComparer.Ordinal)
            .ToArray();
    }

    private static void Visit(StructuredStatement statement, ISet<EvidenceRef> result)
    {
        Add(statement.Evidence, result);
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Visit(semantic.Statement, result);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Visit(child, result);
                }

                break;
            case StructuredStatement.If conditional:
                Visit(conditional.Condition, result);
                Visit(conditional.Then, result);
                if (conditional.Else is not null)
                {
                    Visit(conditional.Else, result);
                }

                break;
            case StructuredStatement.While loop:
                Visit(loop.Condition, result);
                Visit(loop.Body, result);
                break;
            case StructuredStatement.DoWhile loop:
                Visit(loop.Body, result);
                Visit(loop.Condition, result);
                break;
            case StructuredStatement.For loop:
                Visit(loop.Initializer, result);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        Visit(extra, result);
                    }
                }

                Visit(loop.Condition, result);
                Visit(loop.Iterator, result);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        Visit(extra, result);
                    }
                }

                Visit(loop.Body, result);
                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is not null)
                {
                    Visit(loop.Item, result);
                }

                Visit(loop.Collection, result);
                Visit(loop.Body, result);
                break;
            case StructuredStatement.Using scoped:
                Visit(scoped.Resource, result);
                Visit(scoped.Initializer, result);
                Visit(scoped.Body, result);
                break;
            case StructuredStatement.Switch selection:
                Visit(selection.Selector, result);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        Visit(match, result);
                    }

                    Visit(item.Body, result);
                    Add(item.Evidence, result);
                }

                Visit(selection.Default, result);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is not null)
                {
                    Visit(guarded.Exception, result);
                }

                Visit(guarded.Body, result);
                Visit(guarded.Handler, result);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is not null)
                        {
                            Visit(clause.Exception, result);
                        }

                        if (clause.Filter is not null)
                        {
                            Visit(clause.Filter, result);
                        }

                        Visit(clause.Body, result);
                        Add(clause.Evidence, result);
                    }
                }

                if (guarded.Finally is not null)
                {
                    Visit(guarded.Finally, result);
                }

                break;
        }
    }

    private static void Visit(SemanticStatement statement, ISet<EvidenceRef> result)
    {
        Add(statement.Evidence, result);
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

    private static void Visit(SemanticExpression expression, ISet<EvidenceRef> result)
    {
        Add(expression.Evidence, result);
        switch (expression)
        {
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

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Visit(argument, result);
                }

                break;
            case SemanticExpression.NewArray array:
                foreach (var length in array.Lengths)
                {
                    Visit(length, result);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Visit(argument, result);
                }

                break;
        }
    }

    private static void Add(EvidenceSet evidence, ISet<EvidenceRef> result)
    {
        foreach (var item in evidence.Items)
        {
            result.Add(item);
        }
    }
}
