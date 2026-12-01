using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// clang 把两臂上同一个取值器提到选择外面只调一次：源码 <c>main != null ? main.transform : transform</c> 成了
/// <c>((main != null) ? main : this).transform</c>（g2 SeaWaterPlane.GetFollowPosition、sa Weapon.GetFireDirWithoutPed）。
/// 两臂类型不同（Camera / SeaWaterPlane）时 C# 定不出条件表达式的类型（CS0173），把这次无参调用 / 字段读分进两臂：
/// <c>(c ? a.transform : this.transform)</c>。每次仍只有一臂求值、恰好读一次。两臂是同一个类型时原样（本来就编得过）。
/// </summary>
public sealed class StructuredSelectMemberPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionMap.Map(body, Distribute);
    }

    private static SemanticExpression Distribute(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Call { Receiver: SemanticExpression.RuntimeIntrinsic select, Arguments: [], StructureReturn: null } call
                when DifferentArms(select):
                return select with
                {
                    Arguments = [select.Arguments[0], call with { Receiver = select.Arguments[1] }, call with { Receiver = select.Arguments[2] }],
                    Type = call.Type
                };
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.RuntimeIntrinsic select } field
                when DifferentArms(select):
                return select with
                {
                    Arguments = [select.Arguments[0], field with { Receiver = select.Arguments[1] }, field with { Receiver = select.Arguments[2] }],
                    Type = field.Type
                };
            default:
                return expression;
        }
    }

    /// <summary>两臂是不同的引用类型的选择。</summary>
    private static bool DifferentArms(SemanticExpression.RuntimeIntrinsic select) =>
        SemanticSubstitution.IsSelect(select.Name)
        && select.Arguments is [_, { Type: TypeConstraint.ManagedReference { Type: { } left } }, { Type: TypeConstraint.ManagedReference { Type: { } right } }]
        && !TypeKey.SameDefinition(left, right);
}
