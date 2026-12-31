using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 虚 / 接口调用解出签名之后，落在栈上的形参按 AAPCS64 NSAA 偏移取调用前写进出参区的值
/// （出参区的到达定义见 <see cref="OutgoingArea"/>，与直接调用的 <see cref="StackArgumentBinding"/> 同一套）。
/// </summary>
public sealed partial class VirtualDispatchFolding
{
    /// <summary>
    /// 正在绑定的那次调用的出参区：相对调用时 sp 的偏移 → 调用前最后写进那一格的值和写宽。
    /// 由 <see cref="CollectFramePassedAggregates"/> 在每个绑定点按同一现场备好；lambda 体里清空（它有自己的帧）。
    /// </summary>
    private IReadOnlyDictionary<long, OutgoingCell>? t_stackArguments;

    private OutgoingArea? t_outgoing;

    private (SemanticMethod Method, SemanticBlock Block, int BeforeIndex, Dictionary<int, SemanticBlock> UniquePredecessors)? t_stackSite;

    /// <summary>IL2CPP_TRACE_ABIBIND：出参区为什么是空的。</summary>
    private string? t_stackTrace;

    private IReadOnlyDictionary<long, OutgoingCell>? CollectOutgoingStackArguments(
        SemanticMethod method,
        SemanticBlock block,
        int beforeIndex)
    {
        var cells = OutgoingArea.CellsBefore(method, block, beforeIndex, ref t_outgoing, out var why);
        var moved = StackArgumentBinding.MovedStackPointerCells(
            block,
            beforeIndex,
            t_outgoing?.Definitions ?? SemanticDefinitions.Collect(method),
            t_outgoing?.BodySp);
        if (moved is { Count: > 0 })
        {
            cells = moved;
            why = $"alloca/动态 sp 移动后出参区 {moved.Count} 格";
        }

        var uniquePredecessors = ReferenceEquals(t_stackSite?.Method, method)
            ? t_stackSite.Value.UniquePredecessors
            : StackArgumentBinding.UniquePredecessors(method);
        t_stackSite = (method, block, beforeIndex, uniquePredecessors);
        t_stackTrace = s_traceAbiBind ? why : null;
        return cells;
    }

    /// <summary>栈上的形参：出参区里那个偏移上调用前写进去的值（9–16 字节的结构体占两格，按字段布局拼回去；宽写里的 HFA 分量沿同一套 <see cref="StackArgumentBinding.WideReadLane"/> 切回）。</summary>
    private SemanticExpression? StackArgument(
        TypeConstraint declared,
        int offset,
        int size,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence)
    {
        if (t_stackArguments is not { } stack)
        {
            return null;
        }

        Func<OutgoingCell, long, int, SemanticExpression?>? wideLane = t_stackSite is { } site && t_outgoing is { } area
            ? (cell, delta, element) => StackArgumentBinding.WideReadLane(
                site.Block,
                site.BeforeIndex,
                area.Definitions,
                site.UniquePredecessors,
                cell,
                delta,
                element,
                evidence)
            : null;
        return StackArgumentBinding.ValueAt(declared, offset, size, stack, t_instanceFields, abi, evidence, wideLane);
    }
}
