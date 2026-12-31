using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed class MethodSummaryBuilder(bool requireFactEvidence = true)
{
    public MethodSummary Build(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return new SummaryBuildSession(method, requireFactEvidence).Build();
    }
}

internal sealed partial class SummaryBuildSession
{
    private readonly SemanticMethod _method;
    private readonly bool _requireFactEvidence;
    private readonly Dictionary<int, SummaryParameterUse> _parameterUses = [];
    private readonly Dictionary<int, SummaryValue> _localOrigins = [];
    private readonly List<SummaryValue> _returns = [];
    private readonly List<SummaryMemoryEffect> _reads = [];
    private readonly List<SummaryMemoryEffect> _writes = [];
    private readonly List<SummaryAllocationEffect> _allocations = [];
    private readonly List<SummaryThrowEffect> _throws = [];
    private readonly List<SummaryCallEffect> _calls = [];
    private readonly List<OrderedMethodEffect> _ordered = [];
    private EvidenceSet _evidence = EvidenceSet.Empty;
    private bool _exact;
    private int _order;

    public SummaryBuildSession(SemanticMethod method, bool requireFactEvidence)
    {
        _method = method;
        _requireFactEvidence = requireFactEvidence;
        _exact = method.Blocks.Count == 1;
        foreach (var parameter in method.Parameters)
        {
            _parameterUses[parameter.Index] = SummaryParameterUse.None;
        }
    }

    public MethodSummary Build()
    {
        var blocks = _method.Blocks.ToDictionary(b => b.Id);
        var order = new List<SemanticBlock>(_method.Blocks.Count);
        var visited = new HashSet<int>();
        var postorder = new List<SemanticBlock>(_method.Blocks.Count);
        void Dfs(int id)
        {
            if (!visited.Add(id) || !blocks.TryGetValue(id, out var b))
            {
                return;
            }

            foreach (var succ in SemanticReachability.StatementSuccessors(b).Concat(b.ExceptionSuccessors))
            {
                Dfs(succ);
            }

            postorder.Add(b);
        }

        Dfs(_method.EntryBlockId);
        postorder.Reverse();
        order.AddRange(postorder);
        foreach (var b in _method.Blocks.OrderBy(block => block.Id))
        {
            if (!visited.Contains(b.Id))
            {
                order.Add(b);
            }
        }

        var localWriteCounts = new Dictionary<int, int>();
        foreach (var b in order)
        {
            foreach (var s in b.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
                {
                    localWriteCounts[loc.Id] = localWriteCounts.GetValueOrDefault(loc.Id) + 1;
                }
            }
        }

        foreach (var block in order)
        {
            foreach (var statement in block.Statements)
            {
                VisitStatement(statement);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local loc }
                    && localWriteCounts.GetValueOrDefault(loc.Id) > 1)
                {
                    _localOrigins[loc.Id] = new SummaryValue(SummaryValueKind.Unknown);
                }
            }
        }

        var parameters = _method.Parameters.Select(parameter => new SummaryParameter(
            parameter.Index,
            parameter.Name,
            parameter.Type,
            _parameterUses.GetValueOrDefault(parameter.Index)));
        return new MethodSummary(
            _method.Method,
            parameters,
            _returns,
            _reads,
            _writes,
            _allocations,
            _throws,
            _calls,
            _ordered,
            _exact,
            _evidence,
            _method.IsStatic,
            _method.ReturnType);
    }

    private void VisitStatement(SemanticStatement statement)
    {
        Observe(statement.Evidence);
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                VisitAssignment(assign);
                break;
            case SemanticStatement.Expression expression:
                VisitExpression(expression.Value);
                break;
            case SemanticStatement.Return @return:
                VisitReturn(@return);
                break;
            case SemanticStatement.Throw @throw:
                VisitExpression(@throw.Value);
                AddThrow(
                    TypeFrom(@throw.Value.Type),
                    "throw",
                    DescribeValue(@throw.Value));
                MarkParameters(@throw.Value, SummaryParameterUse.Escapes);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    VisitExpression(argument);
                    MarkParameters(argument, SummaryParameterUse.Escapes);
                }

                AddUnknown($"store:{store.Name}");
                break;
            case SemanticStatement.ConditionalBranch branch:
                VisitExpression(branch.Condition);
                _exact = false;
                break;
            case SemanticStatement.Branch:
                _exact = false;
                break;
            case SemanticStatement.IndirectBranch branch:
                VisitExpression(branch.Target);
                AddUnknown("control:indirect");
                _exact = false;
                break;
            default:
                _exact = false;
                break;
        }
    }

    private void VisitAssignment(SemanticStatement.Assign assign)
    {
        Observe(assign.Target.Evidence);
        VisitLValuePrelude(assign.Target);
        VisitExpression(assign.Value);
        switch (assign.Target)
        {
            case SemanticExpression.Local local:
                _localOrigins[local.Id] = DescribeValue(assign.Value);
                break;
            case SemanticExpression.Parameter parameter when parameter.Index >= 0:
                MarkParameter(parameter.Index, SummaryParameterUse.Written);
                break;
            case SemanticExpression.Field field:
                AddWrite(LocationFor(field), DescribeValue(assign.Value));
                MarkParameters(assign.Value, SummaryParameterUse.Escapes);
                break;
            case SemanticExpression.ArrayElement array:
                AddWrite(LocationFor(array), DescribeValue(assign.Value));
                MarkParameters(assign.Value, SummaryParameterUse.Escapes);
                break;
            case SemanticExpression.Unknown:
            case SemanticExpression.RuntimeIntrinsic:
                AddUnknown("assign-target");
                break;
        }
    }

    private void VisitLValuePrelude(SemanticExpression target)
    {
        switch (target)
        {
            case SemanticExpression.Field { Receiver: { } receiver }:
                VisitExpression(receiver);
                break;
            case SemanticExpression.ArrayElement array:
                VisitExpression(array.Array);
                VisitExpression(array.Index);
                if (array.Second is { } trailing)
                {
                    VisitExpression(trailing);
                }

                if (!array.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in array.ExtraIndices)
                    {
                        VisitExpression(extra);
                    }
                }

                break;
            case SemanticExpression.Dereference deref:
                VisitExpression(deref.Pointer);
                break;
            case SemanticExpression.AddressOf addr:
                VisitExpression(addr.Target);
                break;
            case SemanticExpression.Unknown:
            case SemanticExpression.RuntimeIntrinsic:
                VisitExpression(target);
                break;
        }
    }

    private void VisitReturn(SemanticStatement.Return @return)
    {
        if (@return.Value is null)
        {
            return;
        }

        VisitExpression(@return.Value);
        var returnValue = DescribeValue(@return.Value);
        _returns.Add(returnValue);
        if (returnValue.Kind == SummaryValueKind.Unknown)
        {
            _exact = false;
        }

        MarkParameters(
            @return.Value,
            SummaryParameterUse.Returned | SummaryParameterUse.Escapes);
    }

    private void Observe(EvidenceSet evidence)
    {
        _evidence = _evidence.Union(evidence);
        if (_requireFactEvidence && evidence.Confidence != EvidenceConfidence.Fact)
        {
            _exact = false;
        }
    }
}
