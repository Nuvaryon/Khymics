namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 尾巴合并：if 两臂（或无 else 的 if 与后面那段）末尾相同的语句提到汇合之后，容许两份尾巴只差
/// 只活在后缀 / 各自臂里的局部名字，或只差后缀第一句里的一处值（值留在臂里写进新临时量）。
/// 尾巴复制拆开汇合、拆网给每份尾巴各起局部名、内联把汇合变量的值填进每份尾巴之后，
/// 源码里那段公共尾巴和那个汇合变量就靠这一趟收回来。
///
/// 不受控制流闸门检查（闸门逐句比较、连局部编号一起比，看不出换名后的等价）；等价由构造保证：
/// 换名只落在整个体里只出现在本臂 / 本后缀的局部上，洞只在先于它求值的只有常量时才提出来，
/// 真支不终结时不提后面的尾巴。
/// </summary>
public sealed class TailMergePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return IfJoinResugarPass.MergeTails(body);
    }
}
