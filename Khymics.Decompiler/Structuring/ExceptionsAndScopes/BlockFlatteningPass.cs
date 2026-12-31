namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把嵌套的裸语句块摊平。
///
/// 归约器按区域拼语句，一个区域一个块，所以顺序执行的语句常常分居在几层 <c>Block</c> 里。
/// 发射出来看不出差别（C# 的块只是作用域），但对后面几个 pass 差别很大：代入、条件合并、
/// 循环识别都只在**同一层的相邻语句**之间成立，隔着一层块就都不成立了。
///
/// 摊平只动纯粹的块——带标签的、try 的体、循环体都各有各的边界，由各自的节点持有，不在此列。
/// </summary>
public sealed class BlockFlatteningPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredBlocks.Flatten(body);
    }
}
