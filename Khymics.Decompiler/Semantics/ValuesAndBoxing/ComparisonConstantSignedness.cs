using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 比较里的 32 位整数常量按另一侧的类型读：另一侧是 32 位带符号整数（或底层带符号的枚举）时，位型 ≥ 2^31 的常量是负数；
/// 另一侧是 32 位无符号整数时，负常量是它的无符号读法。降层把 <c>mov w9, #imm</c> 的位型一律按无符号读（<c>4022033640</c>），
/// 判等时条件码说不出有无符号，要等选择子定了型才知道。不改的话 <c>int == 3303439849</c> 在 C# 里恒假（提升成 long 比）；
/// 结构化按值域求判定树时，这个 case 与按带符号读的大小比较（条件码折叠已按 lt / le / gt / ge 改成负数）对不上，被当不可达整段删掉
/// （TextCore TextGenerator.ValidateHtmlTag：AddSpriteAsset、SearchForSpriteByHashCode 等几支从输出里消失）。
/// 只看两侧类型与常量的位型，与具体方法无关。
/// </summary>
public static class ComparisonConstantSignedness
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var changed = false;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" } compare)
            {
                return expression;
            }

            var left = Reread(compare.Left, compare.Right);
            var right = Reread(compare.Right, compare.Left);
            if (ReferenceEquals(left, compare.Left) && ReferenceEquals(right, compare.Right))
            {
                return expression;
            }

            changed = true;
            return compare with { Left = left, Right = right };
        });
        return changed ? result : method;
    }

    private static SemanticExpression Reread(SemanticExpression expression, SemanticExpression other)
    {
        if (expression is not SemanticExpression.Constant { Value: not null } constant
            || constant.Type is not (TypeConstraint.Integer or TypeConstraint.Unknown)
            || !SemanticConstants.TryInt64(constant.Value, out var raw)
            || Width(constant.Type) is not (32 or 0))
        {
            return expression;
        }

        switch (other.Type)
        {
            case TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }:
            case TypeConstraint.Enum { Underlying: { Width: 32, Signedness: Signedness.Signed } }:
                if (raw is >= 0x80000000L and <= 0xFFFFFFFFL)
                {
                    return new SemanticExpression.Constant((long)(int)(uint)raw, new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence), constant.Evidence);
                }

                break;
            case TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }:
            case TypeConstraint.Enum { Underlying: { Width: 32, Signedness: Signedness.Unsigned } }:
                if (raw is < 0 and >= int.MinValue)
                {
                    return new SemanticExpression.Constant((long)(uint)(int)raw, new TypeConstraint.Integer(32, Signedness.Unsigned, constant.Evidence), constant.Evidence);
                }

                break;
        }

        return expression;
    }

    private static int Width(TypeConstraint type) => type is TypeConstraint.Integer { Width: var bits } ? bits : 0;
}
