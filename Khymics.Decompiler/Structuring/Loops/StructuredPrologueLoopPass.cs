using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 空范围守卫编成 <c>if (n &gt;= 1) { init; goto L; }</c>，循环头却落在
/// 后面某个 <c>if</c> 的 then 里、紧跟在 throw/return 之后。latch-for
/// 已经把 <c>L</c> 收成 for，但整方法仍是 <c>goto L</c>。
///
/// 完整 <see cref="GotoCleanupPass"/> 的 skip-goto 反转会拆掉循环里的
/// 字符 switch，这里只搬这一处：then 以 <c>goto L</c> 结尾，且 L 后面
/// 是 for/while。il2cpp 2020–6000 的 counted for 入口都是这个形状，
/// 不绑脚本或类型名。
/// </summary>
public sealed class StructuredPrologueLoopPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(body, gotos);
        return RewriteBlock(body, gotos);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Dictionary<string, int> gotos)
    {
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(block.Statements.Select(item => RewriteNested(item, gotos))))
            .Statements
            .ToList();
        while (TryHoistOnce(statements, gotos))
        {
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        Dictionary<string, int> gotos) =>
        StructuredRewrite.MapBlocks(statement, child => RewriteBlock(child, gotos));

    private static bool TryHoistOnce(
        List<StructuredStatement> statements,
        Dictionary<string, int> gotos)
    {
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.If prologue
                || !ThenEndsWithGoto(prologue.Then, out var label, out var setup)
                || gotos.GetValueOrDefault(label) != 1)
            {
                continue;
            }

            for (var later = index + 1; later < statements.Count; later++)
            {
                if (statements[later] is not StructuredStatement.If host)
                {
                    continue;
                }

                if (!TrySplitHost(host, label, out var reduced, out var suffix)
                    || later - index > 8)
                {
                    continue;
                }

                var thenLabels = new List<string>();
                var thenGotos = new Dictionary<string, int>(StringComparer.Ordinal);
                foreach (var item in setup.Concat(suffix))
                {
                    StructuredLabels.CollectLabels(item, thenLabels);
                    StructuredLabels.CountGotos(item, thenGotos);
                }

                var elseLabels = new List<string>();
                var elseGotos = new Dictionary<string, int>(StringComparer.Ordinal);
                if (prologue.Else is { } existingElse)
                {
                    foreach (var item in existingElse.Statements)
                    {
                        StructuredLabels.CollectLabels(item, elseLabels);
                        StructuredLabels.CountGotos(item, elseGotos);
                    }
                }

                for (var middle = index + 1; middle < later; middle++)
                {
                    StructuredLabels.CollectLabels(statements[middle], elseLabels);
                    StructuredLabels.CountGotos(statements[middle], elseGotos);
                }

                StructuredLabels.CollectLabels(reduced, elseLabels);
                StructuredLabels.CountGotos(reduced, elseGotos);

                if (thenLabels.Any(elseGotos.ContainsKey)
                    || elseLabels.Any(thenGotos.ContainsKey)
                    || elseLabels.Any(lbl => gotos.GetValueOrDefault(lbl) > elseGotos.GetValueOrDefault(lbl))
                    || thenLabels.Any(lbl => gotos.GetValueOrDefault(lbl) > thenGotos.GetValueOrDefault(lbl)))
                {
                    continue;
                }

                gotos[label] = 0;
                var then = StructuredStatementFactory.Block([.. setup, .. suffix]);
                var skip = new List<StructuredStatement>();
                for (var middle = index + 1; middle < later; middle++)
                {
                    skip.Add(statements[middle]);
                }

                skip.Add(reduced);
                var otherwise = prologue.Else is { } existing
                    ? StructuredStatementFactory.Block([.. existing.Statements, .. skip])
                    : StructuredStatementFactory.Block(skip);
                statements[index] = prologue with { Then = then, Else = otherwise };
                statements.RemoveRange(index + 1, later - index);
                return true;
            }
        }

        return false;
    }

    private static bool ThenEndsWithGoto(
        StructuredStatement.Block then,
        out string label,
        out ImmutableArray<StructuredStatement> setup)
    {
        label = "";
        setup = [];
        var last = LastVisible(then.Statements);
        if (last < 0 || then.Statements[last] is not StructuredStatement.Goto jump)
        {
            return false;
        }

        label = jump.TargetLabel;
        setup = then.Statements.RemoveAt(last);
        return true;
    }

    /// <summary>
    /// 循环头常落在 then（源码 if 未反转）或 else（发射层把
    /// <c>QuoteMode</c> 检查翻过来）。两边都认。
    /// </summary>
    private static bool TrySplitHost(
        StructuredStatement.If host,
        string label,
        out StructuredStatement.If reduced,
        out ImmutableArray<StructuredStatement> suffix)
    {
        reduced = host;
        suffix = [];
        if (TrySplitAtLabel(host.Then, label, out var before, out suffix)
            && PrefixEndsWithTransfer(before)
            && SuffixStartsWithLoop(suffix))
        {
            reduced = host with { Then = StructuredStatementFactory.Block(before) };
            return true;
        }

        if (host.Else is { } otherwise
            && TrySplitAtLabel(otherwise, label, out before, out suffix)
            && PrefixEndsWithTransfer(before)
            && SuffixStartsWithLoop(suffix))
        {
            reduced = host with { Else = StructuredStatementFactory.Block(before) };
            return true;
        }

        return false;
    }

    private static bool TrySplitAtLabel(
        StructuredStatement.Block block,
        string label,
        out ImmutableArray<StructuredStatement> before,
        out ImmutableArray<StructuredStatement> suffix)
    {
        before = [];
        suffix = [];
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not StructuredStatement.Label named
                || named.Name != label)
            {
                continue;
            }

            before = block.Statements.RemoveRange(index, block.Statements.Length - index);
            suffix = block.Statements.RemoveRange(0, index + 1);
            return suffix.Length > 0;
        }

        return false;
    }

    private static bool PrefixEndsWithTransfer(ImmutableArray<StructuredStatement> prefix)
    {
        var last = LastVisible(prefix);
        return last >= 0 && StructuredContinuation.AlwaysTransfers(prefix[last]);
    }

    private static bool SuffixStartsWithLoop(ImmutableArray<StructuredStatement> suffix)
    {
        var skipped = 0;
        foreach (var statement in suffix)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.For or StructuredStatement.While)
            {
                return true;
            }

            if (statement is StructuredStatement.Semantic && skipped++ < 4)
            {
                continue;
            }

            return false;
        }

        return false;
    }

    private static int LastVisible(ImmutableArray<StructuredStatement> statements)
    {
        for (var index = statements.Length - 1; index >= 0; index--)
        {
            if (!StructuredContinuation.IsInvisible(statements[index]))
            {
                return index;
            }
        }

        return -1;
    }
}
