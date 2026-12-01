using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

public readonly record struct ControlFlowEdgeIdentity(
    int Source,
    int Target,
    StructuredEdgeKind Kind,
    int? CaseIndex)
{
    public static ControlFlowEdgeIdentity From(StructuredControlFlowEdge edge) =>
        new(edge.Source, edge.Target, edge.Kind, edge.CaseIndex);
}

public sealed record ControlFlowCoverageReport(
    ImmutableArray<ControlFlowEdgeIdentity> SourceEdges,
    ImmutableArray<ControlFlowEdgeIdentity> CoveredEdges,
    ImmutableArray<ControlFlowEdgeIdentity> MissingEdges,
    ImmutableArray<ControlFlowEdgeIdentity> ExtraEdges)
{
    public bool IsComplete => MissingEdges.IsEmpty && ExtraEdges.IsEmpty;
}

public static class ControlFlowCoverageVerifier
{
    public static ControlFlowCoverageReport Verify(
        ControlFlowGraph graph,
        IEnumerable<ControlFlowEdgeIdentity> coveredEdges)
        => Verify(graph.Edges, coveredEdges);

    public static ControlFlowCoverageReport Verify(
        IEnumerable<StructuredControlFlowEdge> sourceEdges,
        IEnumerable<ControlFlowEdgeIdentity> coveredEdges)
    {
        ArgumentNullException.ThrowIfNull(sourceEdges);
        ArgumentNullException.ThrowIfNull(coveredEdges);
        var source = Order(sourceEdges
                .Select(ControlFlowEdgeIdentity.From)
                .Distinct())
            .ToImmutableArray();
        var covered = Order(coveredEdges.Distinct()).ToImmutableArray();
        var sourceSet = source.ToHashSet();
        var coveredSet = covered.ToHashSet();
        return new ControlFlowCoverageReport(
            source,
            covered,
            source.Where(edge => !coveredSet.Contains(edge)).ToImmutableArray(),
            covered.Where(edge => !sourceSet.Contains(edge)).ToImmutableArray());
    }

    private static IOrderedEnumerable<ControlFlowEdgeIdentity> Order(
        IEnumerable<ControlFlowEdgeIdentity> edges) =>
        edges.OrderBy(edge => edge.Source)
            .ThenBy(edge => edge.Target)
            .ThenBy(edge => edge.Kind)
            .ThenBy(edge => edge.CaseIndex ?? -1);
}

internal sealed class EdgeCoverageTracker
{
    private readonly HashSet<ControlFlowEdgeIdentity> _covered = [];

    public void Cover(StructuredControlFlowEdge edge) =>
        _covered.Add(ControlFlowEdgeIdentity.From(edge));

    /// <summary>
    /// 按后继集合批量记账。异常边被排除在外：它只有在真的发出 try/catch 时才算表达，
    /// 顺带标上会把"处理器整段没出现在输出里"伪装成完整覆盖。
    /// </summary>
    public void Cover(IEnumerable<StructuredControlFlowEdge> edges)
    {
        foreach (var edge in edges.Where(item =>
                     item.Kind != StructuredEdgeKind.Exception))
        {
            Cover(edge);
        }
    }

    public IReadOnlyCollection<ControlFlowEdgeIdentity> Covered => _covered;

    public void Clear() => _covered.Clear();

    public ControlFlowEdgeIdentity[] Snapshot() => [.. _covered];

    public void Restore(IEnumerable<ControlFlowEdgeIdentity> snapshot)
    {
        _covered.Clear();
        foreach (var edge in snapshot)
        {
            _covered.Add(edge);
        }
    }

    public ControlFlowCoverageReport Verify(ControlFlowGraph graph) =>
        ControlFlowCoverageVerifier.Verify(graph, _covered);

    /// <summary>
    /// 区域归约的记账核对。
    ///
    /// 验证集按「含异常边的可达集」取：区域归约会把受保护块收成 <c>try/catch</c>，
    /// 那条异常边是真的表达出来了，得算进来——否则它落在验证集外，覆盖它反而被
    /// 记成"多余覆盖"。反过来，没被 <c>try</c> 收掉的异常边会留成缺口。
    /// </summary>
    public ControlFlowCoverageReport VerifyReachable(ControlFlowGraph graph) =>
        ControlFlowCoverageVerifier.Verify(
            graph.Edges.Where(edge =>
                graph.ReachableWithExceptions.Contains(edge.Source)
                && graph.ReachableWithExceptions.Contains(edge.Target)),
            _covered);
}
