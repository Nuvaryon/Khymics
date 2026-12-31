using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 抛不出异常的块不挂异常边。
///
/// 降层按 LSDA 的调用点给块挂异常后继，挂的是装着调用的块；同一个 try 范围里只有跳转、拷贝的块本来就不挂。
/// 折叠把调用折掉之后（接口派发的慢路径 helper 折进随后那次 <c>Dispose()</c>），原来装它的块空了，那条边却还在：
/// finally 识别拿正常路与异常路上的 F 对比，正常路上多出一个带异常边的空块，<c>using</c> 就认不出来
/// （game_4 KNC.AndroidTools.GetAdvertisingId）。
/// 「抛不出」只认最保守的一类：语句全是给局部赋局部 / 常量 / 局部上的算术与比较，或跳转。读字段、读元素、读内存都算可能抛
/// （隐式空检查折掉之后，空引用就落在读上）。
/// </summary>
public static class ThrowFreeBlockEdges
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => !block.ExceptionSuccessors.IsDefaultOrEmpty && block.Statements.All(CannotThrow)))
        {
            return method;
        }

        return SemanticReachability.WithBlocks(method, method.Blocks.Select(block =>
            !block.ExceptionSuccessors.IsDefaultOrEmpty && block.Statements.All(CannotThrow)
                ? block with { ExceptionSuccessors = [] }
                : block));
    }

    private static bool CannotThrow(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Branch => true,
            SemanticStatement.ConditionalBranch { Condition: var condition } => IsInert(condition),
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => IsInert(value),
            _ => false
        };

    /// <summary>除法 / 取余会除零，转换会失败：不算。</summary>
    private static bool IsInert(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Binary { Operator: not ("/" or "%" or "div" or "rem" or "udiv" or "sdiv" or "urem" or "srem") }
            or SemanticExpression.Unary { Operator: "!" or "-" or "~" });
}
