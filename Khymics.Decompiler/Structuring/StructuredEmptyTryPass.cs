using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 体已经空了的 try：<c>try { } catch { … }</c> 的处理器永远到不了（空体不会抛），整句删；<c>try { } finally { F }</c> 就是 F。
///
/// 体变空是前面几趟的结果：catch 臂里受 finally 落地点保护的那段只有类型过滤（<c>ex as T</c>），过滤被收成 catch 的类型、
/// 未读的赋值删掉之后，嵌套 try 只剩一个处理器（ConsentWrapperAndroid.InvokeLoadMessage 的
/// <c>try { } catch (Exception e) { Log(…); throw e; }</c>）。处理器里有标签（可能被外面的 goto 跳进来）时不动。
/// </summary>
public sealed class StructuredEmptyTryPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        var changed = false;
        foreach (var statement in block.Statements)
        {
            var rewritten = RewriteNested(statement);
            if (rewritten is StructuredStatement.Try { Body.Statements.IsEmpty: true } empty
                && !StructuredBlocks.Children(empty).Any(HasLabel))
            {
                if (empty.EffectiveFinally is { } finallyBlock)
                {
                    output.AddRange(finallyBlock.Statements);
                }

                changed = true;
                continue;
            }

            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? block with { Statements = output.ToImmutable() } : block;
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        StructuredRewrite.MapBlocks(statement, RewriteBlock);

    private static bool HasLabel(StructuredStatement statement) =>
        StructuredLabels.ContainsLabel(statement);
}
