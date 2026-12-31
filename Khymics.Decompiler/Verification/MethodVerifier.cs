using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Verification;

public static class MethodVerifier
{
    public static MethodVerificationMetrics Verify(MachineMethod method)
    {
        var operations = method.Blocks.Values
            .SelectMany(block => block.Operations)
            .ToArray();
        var accounted = operations
            .Where(operation => operation.InstructionSize > 0)
            .Select(operation => (operation.Address, operation.InstructionSize))
            .Distinct()
            .Count();
        var edges = method.Blocks.Values
            .SelectMany(block => block.Successors)
            .ToArray();
        var unknownIndirect = edges.Count(edge => edge.Kind == ControlFlowEdgeKind.Indirect && edge.Target is null);
        // 只把指向真实存在基本块的边计为已覆盖：悬空边或未解析间接边必须反映在 HasSilentEdgeLoss 中，不能硬编码 false。
        var validEdges = edges.Count(edge => edge.Target is { } target && method.Blocks.ContainsKey(target));
        var opaque = operations
            .Where(operation => operation.Opcode == MachineOpcode.Opaque)
            .Select(operation => (operation.Address, operation.InstructionSize))
            .Distinct()
            .Count();
        return new MethodVerificationMetrics(
            method.Method.ToString(),
            method.DecodedInstructionCount,
            accounted,
            opaque,
            edges.Length,
            unknownIndirect,
            method.Diagnostics.Items.Count,
            method.DecodedInstructionCount != accounted,
            validEdges,
            HasSilentEdgeLoss: validEdges != edges.Length);
    }

    /// <summary>端到端验证：同时校验 Machine 记账与结构化阶段的控制流边覆盖完整度。</summary>
    public static MethodVerificationMetrics Verify(MachineMethod method, StructuredMethod? structured)
    {
        var baseline = Verify(method);
        if (structured is null || structured.EdgeCoverage is null)
        {
            return baseline with
            {
                CoveredControlFlowEdges = 0,
                HasSilentEdgeLoss = baseline.HasSilentEdgeLoss || baseline.ControlFlowEdges > 0
            };
        }

        var structuredComplete = structured.EdgeCoverage.IsComplete;
        var hasSilentLoss = baseline.HasSilentEdgeLoss || (!structuredComplete && baseline.ControlFlowEdges > 0);
        var covered = structuredComplete
            ? baseline.CoveredControlFlowEdges
            : Math.Min(
                Math.Max(0, baseline.ControlFlowEdges - 1),
                Math.Min(baseline.CoveredControlFlowEdges, structured.EdgeCoverage.CoveredEdges.Length));
        return baseline with
        {
            CoveredControlFlowEdges = covered,
            HasSilentEdgeLoss = hasSilentLoss
        };
    }

    public static IReadOnlyList<string> ValidateAccounting(MachineMethod method)
    {
        var metrics = Verify(method);
        var failures = new List<string>();
        if (metrics.HasSilentInstructionLoss)
        {
            failures.Add(
                $"{metrics.Method}: 解码 {metrics.DecodedInstructions} 条，"
                + $"只记账 {metrics.AccountedInstructions} 条。");
        }

        foreach (var block in method.Blocks.Values)
        {
            if (block.Operations.Count == 0)
            {
                failures.Add($"{metrics.Method}: 空基本块 {block.Id}。");
            }

            foreach (var edge in block.Successors)
            {
                if (edge.Target is { } target && !method.Blocks.ContainsKey(target))
                {
                    failures.Add(
                        $"{metrics.Method}: {block.Id} 指向不存在的块 {target}。");
                }
            }
        }

        return failures;
    }
}
