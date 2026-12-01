using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 按分量算的标量运算结果上再读分量（代入之后才连起来的 <c>(safeArea /f w).xMin</c>）：写成分量上的运算 <c>safeArea.xMin / w</c>。
/// 结构体没有这种运算符，运算对象是首 lane 寄存器代表的那颗值，读的就是它的这个成员。字段读和内联的取值器一样。
/// 对象初始化器上读成员同理。
/// </summary>
public sealed class StructuredOperatorComponentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionMap.Map(body, expression => expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } lanes } field =>
                lanes with
                {
                    Left = lanes.Left.Type is TypeConstraint.ManagedValue { Type: var lt } && TypeKey.SameDefinition(lt, field.Key.DeclaringType)
                        ? field with { Receiver = lanes.Left }
                        : lanes.Left,
                    Right = lanes.Right.Type is TypeConstraint.ManagedValue { Type: var rt } && TypeKey.SameDefinition(rt, field.Key.DeclaringType)
                        ? field with { Receiver = lanes.Right }
                        : lanes.Right,
                    Type = field.Type
                },
            SemanticExpression.Call
            {
                Arguments.Length: 0,
                InlinedAccessor: InlinedAccessorKind.Getter,
                InlinedField: not null,
                Receiver: SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } lanes
            } getter =>
                lanes with
                {
                    Left = lanes.Left.Type is TypeConstraint.ManagedValue { Type: var glt }
                        && getter.Method is { DeclaringType: var leftDecl }
                        && TypeKey.SameDefinition(glt, leftDecl)
                        ? getter with { Receiver = lanes.Left }
                        : lanes.Left,
                    Right = lanes.Right.Type is TypeConstraint.ManagedValue { Type: var grt }
                        && getter.Method is { DeclaringType: var rightDecl }
                        && TypeKey.SameDefinition(grt, rightDecl)
                        ? getter with { Receiver = lanes.Right }
                        : lanes.Right,
                    Type = getter.Type
                },
            // 指针经过 φ 的读（`p = i == 2 ? &this.z : i == 1 ? &this.y : &this.x; return *p`）：字段是按最后那路的外层类型解的，写在别的路上读的就是这颗值本身。
            SemanticExpression.Field
            {
                IsStatic: false,
                Key.DeclaringType: var owner,
                Receiver: { Type: TypeConstraint.ManagedValue { Type: var held } } holder,
                Type: TypeConstraint.ManagedValue { Type: var read }
            } when TypeKey.SameDefinition(held, read) && !TypeKey.SameDefinition(held, owner) => holder,
            // 对象初始化器上读刚写的成员（位域打包的 `new Range { lower = x }` 取回 lower）：就是那个值。
            // 仅当构造本身无副作用（值类型无构造器对象初始化器或已知纯构造器）且其余成员值均纯、不抛时才可折叠。
            SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.NewObject { Members: { IsDefaultOrEmpty: false } members, Arguments: var values } created
            } field when (created.Type is TypeConstraint.ManagedValue || KnownPureCalls.IsPure(created))
                && members.Length == values.Length
                && members.ToList().FindIndex(member => FieldKey.SameDefinition(member, field.Key)) is >= 0 and var position
                && values.Where((_, index) => index != position).All(IsPure) =>
                values[position],
            _ => expression
        });
    }

    private static bool IsPure(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u"),
            SemanticExpression.Unary unary => unary.Operator is not ("pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box"),
            SemanticExpression.Field { IsStatic: true, Receiver: null } field => KnownPureCalls.IsConstantField(field),
            SemanticExpression.Field { IsStatic: false, Receiver: { } r } => StructuredLocalWrites.StackRoot(r) is not null || r is SemanticExpression.Parameter { Index: -1 },
            _ => false
        });
}
