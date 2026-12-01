using System.Globalization;
using System.Text;
using Khymics.Decompiler.Verification;

namespace Khymics.Decompiler.Benchmarking;

public static class BenchmarkReportWriter
{
    public static string Render(
        LayeredBenchmarkResult benchmark,
        CutoverDecision decision)
    {
        ArgumentNullException.ThrowIfNull(benchmark);
        ArgumentNullException.ThrowIfNull(decision);
        var text = new StringBuilder();
        text.AppendLine("# C# IL2CPP 分层基准");
        text.AppendLine();
        text.AppendLine($"- schema：`{benchmark.Schema}`");
        text.AppendLine($"- 冻结语料指纹：`{benchmark.CorpusFingerprint}`");
        text.AppendLine($"- 输入指纹：`{benchmark.InputFingerprint}`");
        text.AppendLine($"- 输出指纹：`{benchmark.OutputFingerprint}`");
        text.AppendLine($"- 逐方法身份数：{benchmark.Methods.Count}");
        text.AppendLine($"- 切换结论：{(decision.Accepted ? "通过" : "拒绝")}");
        text.AppendLine();
        text.AppendLine(
            "| 游戏 | 覆盖率 | 指令记账 | Opaque | CFG 边 | 调用召回 | 字符串召回 | 语法 | 结构编译 | 确定性 |");
        text.AppendLine(
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
        foreach (var game in benchmark.Coverage.Keys.Order(StringComparer.Ordinal))
        {
            var coverage = benchmark.Coverage[game];
            var arm = benchmark.Arm.GetValueOrDefault(game);
            var recall = benchmark.Recall.GetValueOrDefault(game);
            var emission = benchmark.Emission.GetValueOrDefault(game);
            text.Append("| ").Append(game).Append(" | ")
                .Append(Percent(coverage.Ratio)).Append(" | ")
                .Append(Percent(arm?.AccountingRatio ?? 0)).Append(" | ")
                .Append(Percent(arm?.OpaqueRatio ?? 0)).Append(" | ")
                .Append(Percent(arm?.EdgeCoverageRatio ?? 0)).Append(" | ")
                .Append(Percent(recall?.CallRecall ?? 0)).Append(" | ")
                .Append(Percent(recall?.StringRecall ?? 0)).Append(" | ")
                .Append(Percent(emission?.SyntaxCleanRatio ?? 0)).Append(" | ")
                .Append(Percent(emission?.RoslynCleanRatio ?? 0)).Append(" | ")
                .Append(Percent(emission?.DeterminismRatio ?? 0)).AppendLine(" |");
        }

        text.AppendLine();
        text.AppendLine("## 门禁失败");
        text.AppendLine();
        if (decision.Failures.Count == 0)
        {
            text.AppendLine("- 无");
        }
        else
        {
            foreach (var failure in decision.Failures)
            {
                text.Append("- ").AppendLine(failure);
            }
        }

        text.AppendLine();
        text.AppendLine("## 净提升");
        text.AppendLine();
        if (decision.Improvements.Count == 0)
        {
            text.AppendLine("- 无");
        }
        else
        {
            foreach (var improvement in decision.Improvements)
            {
                text.Append("- ").AppendLine(improvement);
            }
        }

        return text.ToString();
    }

    public static void Write(
        string path,
        LayeredBenchmarkResult benchmark,
        CutoverDecision decision)
    {
        var fullPath = Path.GetFullPath(path);
        Directory.CreateDirectory(Path.GetDirectoryName(fullPath)!);
        File.WriteAllText(
            fullPath,
            Render(benchmark, decision),
            new UTF8Encoding(false));
    }

    private static string Percent(double value) =>
        value.ToString("P2", CultureInfo.InvariantCulture);
}
