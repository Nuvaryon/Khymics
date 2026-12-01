namespace Khymics.Decompiler.Structuring;

/// <summary>
/// latch-for 之后把 <c>work; continue</c> 这类共享尾巴抄进每个 <c>goto</c>。
/// 不用完整 <see cref="GotoCleanupPass"/>：skip-goto 反转会拆掉刚收好的循环。
/// </summary>
public sealed class StructuredSharedGotoTailPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return GotoCleanupPass.RewriteSharedTails(body, StructuredDuplicationBudget.For(context, body));
    }
}
