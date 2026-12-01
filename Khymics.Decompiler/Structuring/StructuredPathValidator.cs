namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 区域归约结果的路径核对：结构化体和 CFG 同步走一遍，每条路径上执行的语句和分叉极性都得对得上。
/// 实现在 <see cref="FlowEquivalence"/>；这里只是“不等价才返回原因”的便利外壳，
/// 无法判定（含异常边、含 try 的体）时不下结论。
/// </summary>
internal static class StructuredPathValidator
{
    /// <summary>返回第一处不一致的描述；一致或核对不了时返回 <c>null</c>。</summary>
    public static string? FindMismatch(ControlFlowGraph graph, StructuredStatement.Block body)
    {
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(body);
        var result = FlowEquivalence.CheckBody(graph, body);
        return result.IsMismatch ? result.Reason : null;
    }
}
