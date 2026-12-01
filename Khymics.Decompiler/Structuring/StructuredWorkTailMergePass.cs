namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 守卫子句定形之后的尾巴合并：<c>if (c) { U; T; return; } F; T;</c> → <c>if (c) { U } else { F } T;</c>
/// （U 为空时即 <c>if (!c) { F } T;</c>），T 至少有一句正文（不全是 return / throw / break / continue）。
///
/// 尾巴复制把共享的收尾抄进了各条返回路径，归约器摆两臂时极性随 clang 的布局，常把一份收尾放进 if 臂、
/// 另一份放进后面那个 if 的臂里（<c>if (!p) { T; return; } if (a) { D; T; return; } E; return;</c>）。
/// 前面的 <see cref="TailMergePass"/> 只比同一层里 if 后面的那段，认不出；<see cref="StructuredReduceNestingPass"/>
/// 把离开的轻臂定成守卫之后，主路径上的那份收尾到了块末，这时才对得上（Singleton.Awake 回到
/// <c>if (_persistent) { … } OnAwake();</c>）。
/// 只差出口的后缀不合——那正是守卫子句本身。块末落出就是 return（void 方法体）/ continue（循环体）时按那句出口比。
/// 换名与等价判据同 <see cref="TailMergePass"/>（不受控制流闸门检查，等价由构造保证）。
/// </summary>
public sealed class StructuredWorkTailMergePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return IfJoinResugarPass.MergeWorkTails(body, StructuredStatementFactory.IsVoid(context.Semantic.ReturnType));
    }
}
