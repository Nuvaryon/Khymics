using System.Globalization;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一次比字段宽的读（<c>ldr d</c> / <c>ldr q</c> 落在 4 / 8 字节字段上，clang 把相邻字段的读并成一次）。
/// 降级时字段已经按起点解出来了，读的宽度和起点记在证据里；后面那次同宽的写据此把相邻字段一起拷过去，
/// 不会只写第一个字段、把后面的丢掉。
/// </summary>
internal static class WideAccessEvidence
{
    private const string Rule = "lowering.wide-read";

    public static EvidenceSet Tag(EvidenceSet evidence, int width, long offset) =>
        evidence.Union(new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                Rule,
                string.Create(CultureInfo.InvariantCulture, $"{width}@{offset}"))
        ]));

    public static (int Width, long Offset)? Read(EvidenceSet evidence)
    {
        if (evidence.Items.IsDefaultOrEmpty)
        {
            return null;
        }

        foreach (var item in evidence.Items)
        {
            if (item.RuleId != Rule)
            {
                continue;
            }

            var at = item.Note.IndexOf('@', StringComparison.Ordinal);
            if (at > 0
                && int.TryParse(item.Note.AsSpan(0, at), NumberStyles.Integer, CultureInfo.InvariantCulture, out var width)
                && long.TryParse(item.Note.AsSpan(at + 1), NumberStyles.Integer, CultureInfo.InvariantCulture, out var offset))
            {
                return (width, offset);
            }
        }

        return null;
    }
}

/// <summary>
/// 读比值类型字段窄：<c>ldr d11, [x0, #gravity]</c> 只读 Vector3 的 x、y（z 另读一次）。这次读的结果是那几条 lane，不是整颗值。
/// </summary>
internal static class PartialReadEvidence
{
    private const string Rule = "lowering.partial-read";

    public static EvidenceSet Tag(EvidenceSet evidence, int width) =>
        evidence.Union(new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                Rule,
                width.ToString(CultureInfo.InvariantCulture))
        ]));

    public static int? Read(EvidenceSet evidence)
    {
        if (evidence.Items.IsDefaultOrEmpty)
        {
            return null;
        }

        foreach (var item in evidence.Items)
        {
            if (item.RuleId == Rule && int.TryParse(item.Note, NumberStyles.Integer, CultureInfo.InvariantCulture, out var width))
            {
                return width;
            }
        }

        return null;
    }
}
