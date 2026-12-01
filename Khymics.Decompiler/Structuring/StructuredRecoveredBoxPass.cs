using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 尾部合并的装箱：几条路把不同的值放进同一个帧槽、<c>x0</c> 放各自的类型，汇合到同一句 <c>Box(x0, &amp;slot)</c>。语义层看 <c>x0</c> 有几个定义，说不出装的是什么；
/// 尾巴抄进各臂、内联代进去之后类型才定下来：判据和语义层同一份（<see cref="ValueBoxFolding.RecoveredPayload"/>）。传给 object 就是隐式装箱。
/// </summary>
public sealed class StructuredRecoveredBoxPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var declaring = context.Semantic.Method.DeclaringType;
        var assignments = ValueBoxFolding.SingleAssignments(context.Semantic);
        var addressLocals = ValueBoxFolding.CollectAddressLocals(context.Semantic);
        return StructuredExpressionWalk.All(body).Any(node => ValueBoxFolding.RecoveredPayload(node, declaring, context.FieldLookup, assignments, addressLocals) is not null)
            ? StructuredExpressionMap.Map(body, node => ValueBoxFolding.RecoveredPayload(node, declaring, context.FieldLookup, assignments, addressLocals) ?? node)
            : body;
    }
}
