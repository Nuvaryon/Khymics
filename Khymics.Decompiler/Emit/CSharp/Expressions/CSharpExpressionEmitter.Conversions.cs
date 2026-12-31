using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpExpressionEmitter
{

    /// <summary>收窄后的运算树里每个叶子都不超过 32 位（没有剩下要先截一次的 long）。</summary>
    private bool NarrowsWholly(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" } binary =>
            NarrowsWholly(binary.Left) && NarrowsWholly(binary.Right),
        _ => TypeOf(expression) is TypeConstraint.Integer { Width: > 1 and <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 }
    };

    private static bool IsLow32Mask(SemanticExpression operand) =>
        operand is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
        && SemanticConstants.TryInt64(constant, out var bits)
        && unchecked((uint)bits) == uint.MaxValue;

    private bool ResultNeedsNoCast(SemanticExpression.Binary binary)
    {
        if (VectorOperandType(binary, TypeOf, IsEnumLike) is not null)
        {
            return true;
        }

        var result = CSharpTypeRenderer.RenderName(binary.Type);

        // bool 上的 & | ^ 是 C# 的布尔逻辑运算（ECMA-334 §12.13.5），结果本来就是 bool。
        // 直接发射的 & | ^ 两侧类型写法相同（CanEmitBinaryDirectly），看左侧就够。
        if (binary.Operator is "&" or "|" or "^"
            && result == "bool"
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == "bool")
        {
            return true;
        }

        // 同一个枚举之间的 & | ^ 结果就是这个枚举（ECMA-334 §12.13.3），不必再转回去。
        if (binary.Operator is "&" or "|" or "^"
            && IsEnumLike(TypeOf(binary.Left))
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == result
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) == result)
        {
            return true;
        }

        // byte / short / char 参加运算先提升到 int（ECMA-334 §12.4.7）：`array[i] << 8` 本来就是 int，再写 (int) 是多余的。
        if (result == "int"
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) is "byte" or "sbyte" or "short" or "ushort" or "char" or "int"
            && (binary.Operator is "<<" or ">>"
                || CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) is "byte" or "sbyte" or "short" or "ushort" or "char" or "int"))
        {
            return true;
        }

        if (!SelfPromoting.Contains(result))
        {
            return false;
        }

        var leftName = CSharpTypeRenderer.RenderName(TypeOf(binary.Left));
        var rightName = CSharpTypeRenderer.RenderName(TypeOf(binary.Right));

        // 移位的结果类型由左操作数定，右操作数多宽都不影响。
        if (binary.Operator is "<<" or ">>")
        {
            return leftName == result;
        }

        if (leftName != result)
        {
            return false;
        }

        return rightName == result
            || (result, rightName) is ("long", "int")
                or ("ulong", "uint")
                or ("double", "float");
    }

    /// <summary>
    /// 赋值、返回、实参位目标类型已明确时，把内层未定型 <c>bit_cast&lt;Unknown|object&gt;</c>
    /// （可被 <c>abi.return_cast</c> / <c>copy</c> 包裹）直接按目标标量类型做位重解释：
    /// 消除 <c>(float)Il2CppIntrinsics.Unary&lt;object&gt;("bit_cast", x)</c> 与 <c>(double)Il2CppIntrinsics.Unary&lt;object&gt;("bit_cast", bits)</c>。
    /// </summary>
    internal ExpressionSyntax? TryEmitBitCastForTarget(SemanticExpression value, TypeConstraint target)
    {
        var normalizedTarget = target is TypeConstraint.ManagedValue { Type: var targetKey }
            ? ValueOf(targetKey, target.Evidence)
            : target;
        if (normalizedTarget is not (TypeConstraint.Float { Width: 32 or 64 }
            or TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 }
            or TypeConstraint.Enum))
        {
            return null;
        }

        var inner = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (inner is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var retInner] })
            {
                inner = retInner;
                continue;
            }

            if (inner is SemanticExpression.Unary { Operator: "copy", Operand: var copyInner })
            {
                inner = copyInner;
                continue;
            }

            break;
        }

        if (inner is not SemanticExpression.Unary
            {
                Operator: "bit_cast",
                Type: TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
            } bitCast)
        {
            return null;
        }

        return TryEmitBitCast(bitCast with { Type = normalizedTarget });
    }

    /// <summary>
    /// 按位重解释（ARM64 <c>fmov w, s</c> / <c>fmov s, w</c> / <c>fmov x, d</c> / <c>fmov d, x</c> 及同宽标量位重解释）。
    /// 浮点↔整数必须用 <c>BitConverter</c> 保持 IEEE-754 位型，绝不能写成数值强转；托管引用或结构体按位转整数不是合法 C#，留作未解出。
    /// </summary>
    private ExpressionSyntax? TryEmitBitCast(SemanticExpression.Unary unary)
    {
        var target = unary.Type is TypeConstraint.ManagedValue { Type: var tgtKey }
            ? ValueOf(tgtKey, unary.Type.Evidence)
            : unary.Type;
        var rawSource = TypeOf(unary.Operand);
        var source = rawSource is TypeConstraint.ManagedValue { Type: var srcKey }
            ? ValueOf(srcKey, rawSource.Evidence)
            : rawSource;
        var targetName = CSharpTypeRenderer.RenderName(target);
        var sourceName = CSharpTypeRenderer.RenderName(source);
        if (targetName != "object" && targetName == sourceName)
        {
            return Emit(unary.Operand);
        }

        if (source is TypeConstraint.Float { Width: 32 } && target is TypeConstraint.Integer { Width: var intBits } targetInt)
        {
            var singleBits = BitConverterCall("SingleToInt32Bits", Emit(unary.Operand));
            if (intBits == 32 && targetInt.Signedness != Signedness.Unsigned && !targetInt.IsCharacter)
            {
                return singleBits;
            }

            if (intBits == 64)
            {
                var unsigned32 = SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.UIntKeyword)),
                    singleBits);
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), unsigned32);
            }

            return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), singleBits);
        }

        if (source is TypeConstraint.Float { Width: 64 } && target is TypeConstraint.Integer { Width: var longBits } targetLong)
        {
            var doubleBits = BitConverterCall("DoubleToInt64Bits", Emit(unary.Operand));
            return longBits == 64 && targetLong.Signedness != Signedness.Unsigned && !targetLong.IsCharacter
                ? doubleBits
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), doubleBits);
        }

        if (target is TypeConstraint.Float { Width: 32 } && source is TypeConstraint.Integer)
        {
            var arg = sourceName == "int"
                ? Emit(unary.Operand)
                : SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            return BitConverterCall("Int32BitsToSingle", arg);
        }

        if (target is TypeConstraint.Float { Width: 64 } && source is TypeConstraint.Integer { Width: >= 64 })
        {
            var arg = sourceName == "long"
                ? Emit(unary.Operand)
                : SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            return BitConverterCall("Int64BitsToDouble", arg);
        }

        if (IsBoolean(source) && target is TypeConstraint.Integer { Width: > 1 })
        {
            var ternary = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.ConditionalExpression(
                    EmitOperand(unary.Operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
            return targetName == "int"
                ? ternary
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), ternary);
        }

        if ((source is TypeConstraint.Integer or TypeConstraint.Enum)
            && (target is TypeConstraint.Integer or TypeConstraint.Enum)
            && targetName != "object")
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(Emit(unary.Operand)));
        }

        return null;

        static ExpressionSyntax BitConverterCall(string method, ExpressionSyntax argument) =>
            SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("BitConverter"),
                    SyntaxFactory.IdentifierName(method)),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(argument))));
    }

    /// <summary>逻辑运算的一个操作数：本身是 bool 就原样写，整数/枚举写成 <c>x != 0</c>，托管引用写成 <c>x != null</c>，其它不处理。</summary>
    private ExpressionSyntax? AsCondition(SemanticExpression operand)
    {
        if (IsBooleanValued(operand))
        {
            return SyntaxFactory.ParenthesizedExpression(Emit(operand));
        }

        var type = TypeOf(operand);
        if (type is TypeConstraint.Integer or TypeConstraint.Enum)
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.BinaryExpression(
                    SyntaxKind.NotEqualsExpression,
                    Emit(operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
        }

        if (type is TypeConstraint.ManagedReference)
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.BinaryExpression(
                    SyntaxKind.NotEqualsExpression,
                    Emit(operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
        }

        return null;
    }

    private bool CanEmitBinaryDirectly(SemanticExpression.Binary binary)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        var sameType = CSharpTypeRenderer.RenderName(leftType)
            == CSharpTypeRenderer.RenderName(rightType);
        if (binary.Operator is "==" or "!=")
        {
            // 接口字段跟 this、基类跟派生类在 C# 里都能 ==，不必两边定型字面相同。
            // 不放开这一点，`CurrentInteractedObject == this` 会退化成 Binary。
            // T? == T 也是语言里的提升比较，il2cpp 把 Nullable<bool> 收成整字之后
            // 我们还原成 `x == false`，两端 RenderName 是 bool? 对 bool。
            // 两个不同的枚举之间没有 ==（CS0019）：按整数比（TryEmitIntegerEquality）。
            if (EnumKey(leftType) is { } leftEnum
                && EnumKey(rightType) is { } rightEnum
                && !TypeKey.SameDefinition(leftEnum, rightEnum))
            {
                return false;
            }

            // 32 位有符号整数（int/sbyte/short）与 32 位无符号整数（uint）在 C# 中 `int == uint` 会提升为 `long == long`，
            // 导致 `-1 == (uint)-1` 静默翻转为 false（ARM64 `cmp w0, w1; eq` 按 32 位位型比较应为 true，如 Timing.ProcessIndex.Equals）。
            // 仅当有符号一侧是非负常量（值域与 uint 无损重合，如 `u == 0`）时才允许直接发射；其余一律走 TryEmitIntegerEquality 对齐 32 位符号性。
            if (IsSigned32ToUnsigned32Mismatch(binary.Left, leftType, binary.Right, rightType)
                || IsSigned32ToUnsigned32Mismatch(binary.Right, rightType, binary.Left, leftType))
            {
                return false;
            }

            if (Promotable(leftType, rightType) || IsNullableLifted(leftType, rightType))
            {
                return true;
            }

            if (IsReferenceStorage(leftType) && IsReferenceStorage(rightType))
            {
                if (sameType
                    || IsObjectDeclared(leftType)
                    || IsObjectDeclared(rightType)
                    || leftType is TypeConstraint.Unknown or TypeConstraint.Conflict
                    || rightType is TypeConstraint.Unknown or TypeConstraint.Conflict)
                {
                    return true;
                }

                if (TypeKeyOf(leftType) is { } lk && TypeKeyOf(rightType) is { } rk)
                {
                    if (CSharpCoercion.TypeHierarchy is null && _parameterDefaults is null)
                    {
                        return true;
                    }

                    return CSharpCoercion.TypeHierarchy?.Invoke(lk, rk) == true
                        || CSharpCoercion.TypeHierarchy?.Invoke(rk, lk) == true
                        || (_parameterDefaults as IMethodSignatureLookup)?.HasEqualityOperator(lk, rk) == true;
                }

                return false;
            }

            if (sameType
                && (IsNumeric(leftType)
                    || IsBoolean(leftType)
                    || IsEnumLike(leftType)
                    || CSharpTypeRenderer.IsPointer(leftType)
                    || (TypeKeyOf(leftType) is { } sameKey
                        && (CSharpTypeRenderer.IsNullable(sameKey)
                            || (sameKey.Namespace == "System" && sameKey.Name is "IntPtr" or "UIntPtr")
                            || (_parameterDefaults as IMethodSignatureLookup)?.HasEqualityOperator(sameKey, sameKey) == true))))
            {
                return true;
            }

            return TypeKeyOf(leftType) is { } opLeft
                && TypeKeyOf(rightType) is { } opRight
                && (_parameterDefaults as IMethodSignatureLookup)?.HasEqualityOperator(opLeft, opRight) == true;
        }

        if (binary.Operator is "&&" or "||")
        {
            return IsBooleanValued(binary.Left) && IsBooleanValued(binary.Right);
        }

        if (binary.Operator is "<" or "<=" or ">" or ">=")
        {
            // 同一个枚举之间 C# 有关系运算符：`type <= ExtraType.String` 不用转 int。枚举和整数比才要（`(int)e > 19`，连续 case 收成的区间检查）。
            if (IsEnumLike(leftType) || IsEnumLike(rightType))
            {
                return sameType;
            }

            // 无符号关系在 uint / ulong 上必须走强制转换。C# 的 < > 默认有符号，
            // 直接写出 `x - 9 > 5` 会改掉 b.hi 的语义。
            // char / byte / ushort 提升到 int 之后仍是非负数，有符号比较与无符号一致，
            // 不必写成 `(uint)c <= (uint)':'`。
            if ((IsUnsignedWord(leftType) || IsUnsignedWord(rightType))
                && (!PromotesToNonNegativeInt(leftType) || !PromotesToNonNegativeInt(rightType)))
            {
                return false;
            }

            return sameType && IsNumeric(leftType)
                || Promotable(leftType, rightType)
                || CanCompareValueToNumeric(leftType, rightType)
                || CanCompareValueToNumeric(rightType, leftType);
        }

        if (binary.Operator is "<<" or ">>")
        {
            return leftType is TypeConstraint.Integer { Width: > 1 }
                && rightType is TypeConstraint.Integer;
        }

        if (binary.Operator is "&" or "|" or "^")
        {
            return sameType
                && (IsBoolean(leftType)
                    || leftType is TypeConstraint.Integer { Width: > 1 }
                    || IsEnumLike(leftType));
        }

        // 枚举与整数的加减是底层值运算：C# 要写成 `(int)e - 63`，不能 `e - 63`。
        // 比较已经在 AlignEnumComparison 里把字面量收成枚举成员，不走这里。
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "+f" or "-f" or "*f" or "/f"
            && IsEnumLike(leftType) != IsEnumLike(rightType))
        {
            return false;
        }

        // 托管引用参与不了算术：`this + 96` 是没还原成字段访问的地址计算，C# 里根本写不出。
        // 退成 intrinsic 才诚实——至少标明这里在按字节算地址，而不是发一句编译不过的加法。
        // 字符串的 `+` 是连接，不在此列。
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "+f" or "-f" or "*f" or "/f"
            && (IsReferenceArithmetic(leftType) || IsReferenceArithmetic(rightType)))
        {
            return false;
        }

        return sameType && IsNumeric(leftType)
            || Promotable(leftType, rightType)
            || VectorOperandType(binary, TypeOf, IsEnumLike) is not null;
    }

    /// <summary>
    /// 这个类型参与算术就是非法的。<c>string</c> 的 <c>+</c> 是连接，得放过。
    /// </summary>
    private static bool IsReferenceArithmetic(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference reference
        && !(reference.Type is { } key
            && key.Namespace == "System"
            && key.Name == "String");

    /// <summary>
    /// C# 提升比较：<c>T? == T</c> / <c>T != T?</c>。hasValue 在第一字节的
    /// 整字测试还原之后就会走到这里。
    /// </summary>
    private static bool IsNullableLifted(TypeConstraint left, TypeConstraint right) =>
        IsNullableOf(left, right) || IsNullableOf(right, left);

    private static bool IsNullableOf(TypeConstraint nullable, TypeConstraint inner)
    {
        if (TypeKeyOf(nullable) is not { } key || !CSharpTypeRenderer.IsNullable(key))
        {
            return false;
        }

        if (key.Arguments.Length == 1)
        {
            return CSharpTypeRenderer.RenderName(key.Arguments[0])
                == CSharpTypeRenderer.RenderName(inner);
        }

        return CSharpTypeRenderer.RenderName(nullable) is { } name
            && name.EndsWith('?')
            && name[..^1] == CSharpTypeRenderer.RenderName(inner);
    }

    /// <summary>
    /// 值类型和整数立即数对不上运算符时，按整数比较。枚举在 il2cpp 里就是底层整数，
    /// <c>(int)state == 3</c> 才是那次比较；两边装箱成 <c>(object)</c> 会变成引用相等。
    /// </summary>
    private ExpressionSyntax? TryEmitValueIntegerCompare(
        SemanticExpression.Binary binary,
        SyntaxKind kind)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        SemanticExpression? value = null;
        SemanticExpression? number = null;
        TypeConstraint? numeric = null;
        if (leftType is TypeConstraint.ManagedValue && binary.Right is SemanticExpression.Constant rightConstant
            && (IsNumeric(rightType) || IsIntegerLiteral(rightConstant)))
        {
            value = binary.Left;
            number = binary.Right;
            numeric = IsNumeric(rightType) ? rightType : new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
        }
        else if (rightType is TypeConstraint.ManagedValue && binary.Left is SemanticExpression.Constant leftConstant
            && (IsNumeric(leftType) || IsIntegerLiteral(leftConstant)))
        {
            value = binary.Right;
            number = binary.Left;
            numeric = IsNumeric(leftType) ? leftType : new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
        }

        if (value is null || number is null || numeric is null)
        {
            return null;
        }

        if (kind is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
            && IsTypeParameter(TypeOf(value))
            && number.Type is TypeConstraint.ManagedReference
            && IsZeroConstant(number))
        {
            return SyntaxFactory.BinaryExpression(kind,
                SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)), Parenthesized(Emit(value))),
                SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
        }

        // Nullable<T> 和 0 比：比的是开头那个 hasValue（`ldrb w8, [x0, #off]; cbz w8`）。
        if (TypeOf(value) is TypeConstraint.ManagedValue { Type: var carrier }
            && CSharpTypeRenderer.IsNullable(carrier)
            && SemanticConstants.TryInt64(number, out var compared)
            && compared == 0)
        {
            ExpressionSyntax hasValue = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                Parenthesized(Emit(value)),
                SyntaxFactory.IdentifierName("HasValue"));
            return kind == SyntaxKind.NotEqualsExpression
                ? hasValue
                : SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, hasValue);
        }

        return SyntaxFactory.BinaryExpression(
            kind,
            SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(numeric),
                Parenthesized(Emit(value))),
            Emit(number));
    }

    /// <summary>
    /// 两侧都是整数视图（整数 / bool / 枚举）、C# 的 <c>==</c> 却接不住（枚举对整数、bool 对 int、两个不同的枚举）时按整数比：
    /// 机器层比的是两个寄存器里的值。落到下面的 <c>(object)a == (object)b</c> 是引用相等，两个装箱出来的值永远不等
    /// （BombManager.DeductBombLeft 的 <c>(int)GameBombs[i].bombType == bombType</c> 曾写成
    /// <c>(object)gameBombs[i].bombType == (object)bombType</c>，条件恒假）。
    /// 一侧是 bool、另一侧是 0/1 两臂的选择（cset 出来的真值）时两侧都按 bool 写（SimpleJSON 的 <c>m_Data == (bool)obj</c>）；
    /// 其余两侧转到同一个整数类型：宽度取两侧较宽的、至少 32 位（C# 也先提升到 int 再比）；正好是这个宽度的一侧无符号就按无符号
    /// （那一侧不必再转；更窄的 byte / ushort 提升成 int，不算）——同宽的有符号 / 无符号互转只是重解释位型，相等关系不变。
    /// </summary>
    private ExpressionSyntax? TryEmitIntegerEquality(SemanticExpression.Binary binary, SyntaxKind kind)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        if (!IsIntegerView(leftType) || !IsIntegerView(rightType))
        {
            return null;
        }

        if (IsBoolean(leftType) && BitsCondition(binary.Right) is { } rightCondition)
        {
            return SyntaxFactory.BinaryExpression(kind, EmitOperand(binary.Left, kind, isRight: false), OperandOf(rightCondition, kind, isRight: true));
        }

        if (IsBoolean(rightType) && BitsCondition(binary.Left) is { } leftCondition)
        {
            return SyntaxFactory.BinaryExpression(kind, OperandOf(leftCondition, kind, isRight: false), EmitOperand(binary.Right, kind, isRight: true));
        }

        var width = Math.Max(32, Math.Max(ViewWidth(leftType), ViewWidth(rightType)));
        var preferSigned32 = width == 32
            && ((leftType is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                    && binary.Right is SemanticExpression.Unary { Operator: "cast", Operand: var rInner }
                    && TypeOf(rInner) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false })
                || (rightType is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                    && binary.Left is SemanticExpression.Unary { Operator: "cast", Operand: var lInner }
                    && TypeOf(lInner) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }));
        var compared = new TypeConstraint.Integer(
            width,
            !preferSigned32 && (IsUnsignedView(leftType) && ViewWidth(leftType) == width || IsUnsignedView(rightType) && ViewWidth(rightType) == width)
                ? Signedness.Unsigned
                : Signedness.Signed,
            binary.Evidence);
        var leftExpr = preferSigned32 && binary.Left is SemanticExpression.Unary { Operator: "cast", Operand: var unwrappedLeft }
            && TypeOf(unwrappedLeft) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                ? unwrappedLeft
                : binary.Left;
        var rightExpr = preferSigned32 && binary.Right is SemanticExpression.Unary { Operator: "cast", Operand: var unwrappedRight }
            && TypeOf(unwrappedRight) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                ? unwrappedRight
                : binary.Right;
        return SyntaxFactory.BinaryExpression(
            kind,
            OperandOf(CoercedOperand(leftExpr, compared), kind, isRight: false),
            OperandOf(CoercedOperand(rightExpr, compared), kind, isRight: true));
    }

    private static bool IsSigned32ToUnsigned32Mismatch(
        SemanticExpression signedSide,
        TypeConstraint signedType,
        SemanticExpression unsignedSide,
        TypeConstraint unsignedType) =>
        signedType is TypeConstraint.Integer { Width: <= 32 and > 1, Signedness: Signedness.Signed, IsCharacter: false }
        && unsignedType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned, IsCharacter: false }
        && !(signedSide is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var v) && v >= 0);

    /// <summary>值就是寄存器里那个整数的类型：整数、bool、按值定型的枚举。按引用定型的（装箱的）枚举比的是指针，不算。</summary>
    private bool IsIntegerView(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 0 } or TypeConstraint.Enum
        || IsBoolean(type)
        || type is TypeConstraint.ManagedValue && IsEnumLike(type);

    /// <summary>整数视图的宽度：枚举按底层类型（只知道是枚举、不知底层的按 int）。</summary>
    private static int ViewWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var width } => width,
        TypeConstraint.Enum { Underlying.Width: var width } => width,
        _ => 32
    };

    private static bool IsUnsignedView(TypeConstraint type) =>
        IsUnsignedWord(type)
        || type is TypeConstraint.Enum { Underlying: var underlying } && IsUnsignedWord(underlying);

    /// <summary>
    /// 0/1 两臂的选择当真值写：<c>c ? 1 : 0</c> 是 <c>c</c>，<c>c ? 0 : 1</c> 是 <c>!c</c>。条件本身不是真值、或两臂不是 0/1 时不算——
    /// 任意整数当真值得写成 <c>!= 0</c>，跟 bool 比的就不再是同一个值。
    /// </summary>
    private ExpressionSyntax? BitsCondition(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            || !IsBooleanValued(condition))
        {
            return null;
        }

        if (IsLiteral(whenTrue, 1) && IsLiteral(whenFalse, 0))
        {
            return Emit(condition);
        }

        return IsLiteral(whenTrue, 0) && IsLiteral(whenFalse, 1)
            ? Emit(InvertHere(condition) ?? new SemanticExpression.Unary("!", condition, condition.Type, condition.Evidence))
            : null;
    }

    /// <summary>
    /// 两侧定型对不上 C# 运算符时，按结果类型强制转换再写运算符。寄存器上的
    /// <c>long &amp; mask</c>、<c>Unknown ^ bool</c> 否则会整条退成
    /// <c>Il2CppIntrinsics.Binary</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitCoercedBinary(
        SemanticExpression.Binary binary,
        SyntaxKind kind)
    {
        if (binary.Operator is "==" or "!=")
        {
            if (TryEmitValueIntegerCompare(binary, kind) is { } valueCompare)
            {
                return valueCompare;
            }

            if (TryEmitIntegerEquality(binary, kind) is { } integerEquality)
            {
                return integerEquality;
            }

            var objectType = SyntaxFactory.PredefinedType(
                SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
            return SyntaxFactory.BinaryExpression(
                kind,
                SyntaxFactory.CastExpression(objectType, EmitOperand(binary.Left)),
                SyntaxFactory.CastExpression(objectType, EmitOperand(binary.Right)));
        }

        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        var enumArithmetic = IsEnumLike(leftType) || IsEnumLike(rightType);
        if (!IsNumeric(binary.Type)
            && !IsBoolean(binary.Type)
            && !IsUntyped(binary.Type)
            && !enumArithmetic)
        {
            return null;
        }

        if (binary.Operator is "<" or "<=" or ">" or ">=")
        {
            // 若任一侧是浮点，绝不可按整型强转比较（会丢失小数或 NaN 语义）。
            if (leftType is TypeConstraint.Float || rightType is TypeConstraint.Float)
            {
                var floatWidth = leftType is TypeConstraint.Float { Width: 64 } || rightType is TypeConstraint.Float { Width: 64 }
                    ? 64
                    : 32;
                var floatTarget = new TypeConstraint.Float(floatWidth, binary.Evidence);
                return SyntaxFactory.BinaryExpression(
                    kind,
                    CoercedOperand(binary.Left, floatTarget),
                    CoercedOperand(binary.Right, floatTarget));
            }

            // ECMA-334 §12.4.7.3：long 与 uint 混合比较在 C# 里提升为有符号 long（不可强转成 ulong，否则 -1L < 5u 静默翻转！）。
            // 仅当存在 64 位无符号操作数（ulong）时采用 ulong；两侧皆 ≤32 位且一侧无符号时采用 uint；其余 64 位采用有符号 long。
            var leftWidth = IntegerWidth(leftType);
            var rightWidth = IntegerWidth(rightType);
            var any64 = leftWidth == 64 || rightWidth == 64;
            var any64Unsigned = (leftWidth == 64 && IsUnsignedWord(leftType)) || (rightWidth == 64 && IsUnsignedWord(rightType));
            var any32Unsigned = !any64 && (IsUnsignedWord(leftType) || IsUnsignedWord(rightType));
            var compared = new TypeConstraint.Integer(
                any64 ? 64 : 32,
                any64Unsigned || any32Unsigned ? Signedness.Unsigned : Signedness.Signed,
                binary.Evidence);
            return SyntaxFactory.BinaryExpression(
                kind,
                CoercedOperand(binary.Left, compared),
                CoercedOperand(binary.Right, compared));
        }

        // 像素宽 / mip 步进在 SSA 里常跟 float 并号。机器做的是整数移位，
        // C# 不能写 float >> int，要先收到整数再写运算符。引用 / 指针不算。
        if (binary.Operator is "<<" or ">>")
        {
            if (!IsShiftOperandCoercible(leftType) || !IsShiftCountCoercible(rightType) || IsBoolean(binary.Type))
            {
                return null;
            }

            var leftTarget = ShiftLeftType(binary);
            var shifted = SyntaxFactory.BinaryExpression(
                kind,
                CoercedOperand(binary.Left, leftTarget),
                EmitShiftCount(binary.Right));
            return CSharpTypeRenderer.RenderName(binary.Type)
                == CSharpTypeRenderer.RenderName(leftTarget)
                ? shifted
                : SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(binary.Type),
                    SyntaxFactory.ParenthesizedExpression(shifted));
        }

        if (binary.Operator is not ("+" or "-" or "*" or "/" or "%" or "&" or "|" or "^"
            or "+f" or "-f" or "*f" or "/f"))
        {
            return null;
        }

        var target = enumArithmetic
            ? EnumUnderlyingArithmeticType(leftType, rightType, binary.Type, binary.Evidence)
            : IsBoolean(binary.Type)
                ? new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence)
                : IsUntyped(binary.Type)
                    ? new TypeConstraint.Integer(64, Signedness.Signed, binary.Evidence)
                    : binary.Type;
        var leftValue = CoercedOperand(binary.Left, target);
        var rightValue = CoercedOperand(binary.Right, target);
        var expression = SyntaxFactory.BinaryExpression(kind, leftValue, rightValue);
        if (ProducesBoolean(binary.Operator)
            || enumArithmetic && !IsUnsignedWord(binary.Type))
        {
            return expression;
        }

        var resultType = IsUntyped(binary.Type) ? target : binary.Type;

        // 两侧都已按 target 写，target 是 int / long / float / double 时 C# 的结果类型就是它：
        // `num + (c ? 1 : 0)` 不必写成 `(int)(num + (c ? 1 : 0))`。窄整数（结果提升成 int）、无符号（字面量重定型有符号问题）照旧转换。
        var rendered = CSharpTypeRenderer.RenderName(resultType);
        if (rendered is "int" or "long" or "float" or "double"
            && rendered == CSharpTypeRenderer.RenderName(target))
        {
            return expression;
        }

        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(resultType),
            SyntaxFactory.ParenthesizedExpression(expression));
    }

    /// <summary>
    /// 逻辑右移：C# 对无符号数的 <c>&gt;&gt;</c> 就是 LSR。il2cpp 2020–6000
    /// 都把 <c>LSR</c> 降成 <c>&gt;&gt;u</c>，源码写成
    /// <c>(int)((uint)x &gt;&gt; n)</c> / <c>(long)((ulong)x &gt;&gt; n)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitLogicalShift(SemanticExpression.Binary binary)
    {
        if (!IsShiftOperandCoercible(TypeOf(binary.Left))
            || !IsShiftCountCoercible(TypeOf(binary.Right))
            || IsBoolean(binary.Type))
        {
            return null;
        }

        var width = IntegerWidth(binary.Type) == 64 || IntegerWidth(TypeOf(binary.Left)) == 64
            ? 64
            : 32;
        var unsigned = new TypeConstraint.Integer(width, Signedness.Unsigned, binary.Evidence);
        var shifted = SyntaxFactory.BinaryExpression(
            SyntaxKind.RightShiftExpression,
            CoercedOperand(binary.Left, unsigned),
            EmitShiftCount(binary.Right));
        if (binary.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } result
            && IntegerWidth(result) == width)
        {
            return shifted;
        }

        var shown = binary.Type is TypeConstraint.Integer { Width: > 1 }
            ? binary.Type
            : new TypeConstraint.Integer(width, Signedness.Signed, binary.Evidence);
        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(shown),
            SyntaxFactory.ParenthesizedExpression(shifted));
    }

    private ExpressionSyntax? TryEmitUnsignedDivision(SemanticExpression.Binary binary)
    {
        if (!IsNumeric(TypeOf(binary.Left)) && !IsUntyped(TypeOf(binary.Left))
            || !IsNumeric(TypeOf(binary.Right)) && !IsUntyped(TypeOf(binary.Right))
            || binary.Type is TypeConstraint.Float
            || IsBoolean(binary.Type))
        {
            return null;
        }

        // 被除数只有 32 位（`mov w8, w9` 再 umull 乘回来的除以常数）：商也只有 32 位，常数和结果按寄存器宽度记成 64 位不算。
        var width = IntegerWidth(TypeOf(binary.Left)) is 32 && binary.Right is SemanticExpression.Constant divisor
                && SemanticConstants.TryInt64(divisor, out var divisorBits) && divisorBits is > 0 and <= uint.MaxValue
            ? 32
            : IntegerWidth(binary.Type) == 64 || IntegerWidth(TypeOf(binary.Left)) == 64 || IntegerWidth(TypeOf(binary.Right)) == 64
                ? 64
                : 32;
        var unsigned = new TypeConstraint.Integer(width, Signedness.Unsigned, binary.Evidence);
        var divided = SyntaxFactory.BinaryExpression(
            binary.Operator == "/u" ? SyntaxKind.DivideExpression : SyntaxKind.ModuloExpression,
            CoercedOperand(binary.Left, unsigned),
            CoercedOperand(binary.Right, unsigned));
        if (binary.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } result
            && IntegerWidth(result) == width)
        {
            return divided;
        }

        var shown = binary.Type is TypeConstraint.Integer { Width: > 1 }
            ? binary.Type
            : new TypeConstraint.Integer(width, Signedness.Signed, binary.Evidence);
        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(shown),
            SyntaxFactory.ParenthesizedExpression(divided));
    }

    /// <summary>
    /// 移位的左操作数：数值之外，<c>cset</c> 出来的 bool（<c>lsl w8, w8, #3</c> 是 <c>(c ? 1 : 0) &lt;&lt; 3</c>）与枚举
    /// （clang 把 <c>e == A || e == B …</c> 编成位测试 <c>(1 &lt;&lt; e) &amp; mask</c>，移位数是枚举）都按整数值参与，转成 int 再移。
    /// </summary>
    private bool IsShiftOperandCoercible(TypeConstraint type) =>
        IsNumeric(type) || IsUntyped(type) || IsBoolean(type) || IsEnumLike(type) || type is TypeConstraint.ManagedValue;

    /// <summary>移位数：C# 只收 int，数值与枚举转成 int，bool 写成它的 0/1。</summary>
    private bool IsShiftCountCoercible(TypeConstraint type) =>
        IsNumeric(type) || IsUntyped(type) || IsBoolean(type) || IsEnumLike(type);

    /// <summary>
    /// C# 移位的左操作数只有 int / uint / long / ulong。结果宽度跟它走。
    /// </summary>
    private static TypeConstraint ShiftLeftType(SemanticExpression.Binary binary)
    {
        if (binary.Type is TypeConstraint.Integer { Width: >= 64 } wide)
        {
            return wide.Width == 64
                ? wide
                : new TypeConstraint.Integer(64, wide.Signedness, binary.Evidence);
        }

        if (binary.Type is TypeConstraint.Integer { Width: > 1 } word)
        {
            return word.Width >= 32
                ? word
                : new TypeConstraint.Integer(32, word.Signedness, binary.Evidence);
        }

        return new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
    }

    /// <summary>
    /// 字面量能原样写进目标类型时先改写，再强制转换：<c>(int)63f</c> 其实就是 <c>63</c>。
    /// </summary>
    private ExpressionSyntax CoercedOperand(SemanticExpression operand, TypeConstraint target)
    {
        if (operand is SemanticExpression.Constant constant
            && !IsEnumLike(TypeOf(constant))
            && (CSharpLiteralTyping.Retype(constant, target, _enums) ?? LowBitsLiteral(constant, target)) is { } typed)
        {
            return EmitOperand(typed, SyntaxKind.CastExpression, isRight: false);
        }

        // 按转换的操作数加括号：转换 / 一元式本身不必再套（`((uint)length) > 2147483646U`），运算式照旧套上。
        return CSharpCoercion.Apply(EmitOperand(operand, SyntaxKind.CastExpression, isRight: false), WrittenType(operand), target);
    }

    /// <summary>
    /// 写出来的那个名字在 C# 里的类型：形参 / 实例字段声明成枚举、这次使用处只是整数视图（跳转表越界检查的无符号比较，
    /// 源码 <c>(uint)skill &gt; 27u</c>）时，名字仍是枚举，要补的转换得按枚举算，不然就写成 <c>skill &gt; 27U</c>。其余同 <see cref="TypeOf"/>。
    /// </summary>
    private TypeConstraint WrittenType(SemanticExpression operand) =>
        TypeOf(operand) is TypeConstraint.Integer view
        && !IsEnumLike(view)
        && DeclaredType(operand) is { } declared
        && IsEnumLike(declared)
            ? declared
            : TypeOf(operand);

    /// <summary>
    /// 写出来的名字在 C# 里的声明类型：形参按签名，实例字段按 metadata（<see cref="CSharpCoercion.FieldType"/>），
    /// 调用（含内联访问器折回的 getter）按被调方法声明的返回类型（<see cref="CSharpCoercion.ReturnType"/>）。
    /// </summary>
    private TypeConstraint? DeclaredType(SemanticExpression operand) =>
        operand switch
        {
            SemanticExpression.Parameter parameter => _names.DeclaredParameterType(parameter.Index),
            SemanticExpression.Field field => CSharpCoercion.FieldType?.Invoke(field.Key),
            SemanticExpression.Call { Method: { } callee } => CSharpCoercion.ReturnType?.Invoke(callee),
            SemanticExpression.ArrayElement element when ManagedArrayType.TryElement(TypeOf(element.Array), out var elemType) => elemType,
            SemanticExpression.Binary binary => DeclaredBinaryType(binary),
            SemanticExpression.Unary { Operator: "cast" or "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary => unary.Type,
            SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, _] } select
                when SemanticSubstitution.IsSelect(select.Name) => SelectArmType(select, TypeOf) ?? TypeOf(whenTrue),
            _ => null
        };

    private TypeConstraint? DeclaredBinaryType(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>")
        {
            var left = TypeOf(binary.Left);
            var right = TypeOf(binary.Right);
            if (left is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                && (binary.Operator is "<<" or ">>"
                    || right is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }))
            {
                return new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
            }

            if (left is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed, IsCharacter: false }
                && (binary.Operator is "<<" or ">>"
                    || right is TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false }))
            {
                return new TypeConstraint.Integer(64, Signedness.Signed, binary.Evidence);
            }
        }

        return null;
    }

    private TypeConstraint.Integer EnumUnderlyingArithmeticType(
        TypeConstraint left,
        TypeConstraint right,
        TypeConstraint resultType,
        EvidenceSet evidence)
    {
        (int Width, bool Signed)? TryUnderlying(TypeConstraint t) => t switch
        {
            TypeConstraint.Enum { Underlying: var u } => (u.Width, u.Signedness != Signedness.Unsigned),
            TypeConstraint.ManagedValue { Type: var key } when _enums?.IsEnum(key) == true =>
                _enums.Underlying(key) ?? _enums.Underlying(key.Definition),
            TypeConstraint.ManagedReference { Type: { } key } when _enums?.IsEnum(key) == true =>
                _enums.Underlying(key) ?? _enums.Underlying(key.Definition),
            _ => null
        };

        var underlying = TryUnderlying(left) ?? TryUnderlying(right) ?? TryUnderlying(resultType);
        if (underlying is { Width: >= 64 })
        {
            return new TypeConstraint.Integer(64, underlying.Value.Signed ? Signedness.Signed : Signedness.Unsigned, evidence);
        }

        if (underlying is { Width: 32, Signed: false })
        {
            return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        }

        return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
    }

    /// <summary>
    /// 32 位环运算的一个操作数：放不进运算类型的整数字面量（按 64 位定型的，或定成 32 位却存着零扩展位型的
    /// <c>Int64/i32=4294967295</c>）取低 32 位按运算的类型写；两臂都是字面量的选择逐臂这样写。别的操作数不动。
    /// 这里只有低 32 位有意义，截断与字面量自己的定型对不对无关。
    /// </summary>
    private static SemanticExpression NarrowWideOperand(SemanticExpression operand, TypeConstraint.Integer word) =>
        operand switch
        {
            SemanticExpression.Constant { Type: TypeConstraint.Integer } constant
                when constant.Value is not (null or bool or char or float or double or string)
                    && SemanticConstants.TryInt64(constant, out var bits)
                    && SemanticConstants.LowBits(bits, 32, word.Signedness != Signedness.Unsigned) is var low
                    && low != bits =>
                constant with { Value = low, Type = word },
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var condition, SemanticExpression.Constant whenTrue, SemanticExpression.Constant whenFalse],
                Type: TypeConstraint.Integer
            } select =>
                select with { Arguments = [condition, NarrowWideOperand(whenTrue, word), NarrowWideOperand(whenFalse, word)], Type = word },
            _ => operand
        };

    /// <summary>
    /// 整数字面量要写成放不下它的更窄整数类型时，那个位置只看低位（w 寄存器运算、N 字节存储、模 2^N 的环运算）：
    /// 直接写按目标宽度截出来的值，与无检查的显式转换同义——<c>(int)4294967294L</c> 是编译期常量转换溢出（CS0221），
    /// 值就是 <c>-2</c>。不是整数字面量、目标是 bool / char / 64 位整数时回 null。只在按原值改写失败之后用。
    /// </summary>
    internal static SemanticExpression.Constant? LowBitsLiteral(SemanticExpression.Constant constant, TypeConstraint target) =>
        target is TypeConstraint.Integer { Width: 8 or 16 or 32, IsCharacter: false } narrow
        && constant.Value is not (null or bool or char or float or double or string or decimal)
        && SemanticConstants.TryInt64(constant, out var raw)
            ? new SemanticExpression.Constant(
                SemanticConstants.LowBits(raw, narrow.Width, narrow.Signedness != Signedness.Unsigned),
                target,
                constant.Evidence)
            : null;

    /// <summary>
    /// 宽度不同的数值仍可直接写成 C# 运算符：隐式数值提升会补齐。唯一的例外是
    /// <c>ulong</c> 与有符号整数之间没有隐式转换，那种组合只能退回 intrinsic。
    /// 寄存器宽度推出来的类型经常一边 32 位一边 64 位，不放开这一点，绝大多数比较
    /// 都会退化成 <c>Il2CppIntrinsics.Binary</c>，明明是 <c>i &lt; n</c> 也读不出来。
    /// </summary>
    private static bool Promotable(TypeConstraint left, TypeConstraint right) =>
        IsNumeric(left)
        && IsNumeric(right)
        && !(IsUnsigned64(left) ^ IsUnsigned64(right));

    private static bool IsUnsigned64(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned };

    private static bool IsManagedNameable(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { } value }
            && CSharpTypeRenderer.IsDirectTypeName(value)
        || type is TypeConstraint.ManagedReference { Type: { } reference }
            && CSharpTypeRenderer.IsDirectTypeName(reference);

    private bool CanEmitUnaryDirectly(SemanticExpression.Unary unary)
    {
        var operandType = TypeOf(unary.Operand) is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            ? TypeOf(unary.Operand)
            : unary.Operand.Type;
        return unary.Operator switch
        {
            "!" => IsBoolean(operandType),
            "~" => operandType is TypeConstraint.Integer { Width: > 1 },
            "+" or "-" => IsNumeric(operandType)
                && operandType is not TypeConstraint.Integer
                {
                    Width: 64,
                    Signedness: Signedness.Unsigned
                },
            _ => false
        };
    }

    /// <summary>
    /// il2cpp 的 bool 是个 0/1 字节，取它的真值编译器写成 <c>(x &amp; 1) != 0</c>；源码里就是
    /// <c>x</c>。语义层也折这个形状，但它跑在表达式内联之前——那时操作数还是个类型未知的
    /// 局部，看不出是 bool。这里按全方法统一后的类型再收一遍。
    ///
    /// C# 里 <c>bool &amp; 1</c> 和 <c>bool != 0</c> 都不合法，不折就只能退回
    /// <c>Il2CppIntrinsics.Binary</c>，所以这一步既是可读性也是可编译性。
    /// </summary>
    private ExpressionSyntax? TryEmitBooleanTest(SemanticExpression.Binary binary)
    {
        if (binary.Right is not SemanticExpression.Constant { Value: { } constant })
        {
            return null;
        }

        var operand = binary.Left is SemanticExpression.Binary
            {
                Operator: "&",
                Right: SemanticExpression.Constant { Value: { } mask }
            } masked
            && IsOne(mask)
            ? masked.Left
            : binary.Left;
        if (operand is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var selected, var whenTrue, var whenFalse]
            }
            && IsLiteral(whenTrue, 1)
            && IsLiteral(whenFalse, 0))
        {
            operand = selected;
        }

        if (!IsBoolean(TypeOf(operand)) && !IsBooleanValued(operand)
            && !TryPeelBooleanConversion(operand, binary, out operand))
        {
            return null;
        }

        // 只认和 0、1 的比较。bool 跟别的常量比，结果恒定，那说明这个"是 bool"的判断本身
        // 就不可靠——按原样发出来，别把一个错的定型变成一句错的代码。
        var truth = (binary.Operator, zero: IsZero(constant), one: IsOne(constant)) switch
        {
            ("!=", true, _) or ("==", _, true) => true,
            ("==", true, _) or ("!=", _, true) => false,
            _ => (bool?)null
        };
        return truth switch
        {
            true => Emit(operand),
            false => SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.LogicalNotExpression,
                EmitOperand(operand)),
            _ => null
        };
    }

    /// <summary>
    /// <c>bic dest, #1, flag</c> 落下就是 <c>1 &amp; ~flag</c>。对 0/1 的 bool 这就是
    /// <c>!flag</c>；C# 里 <c>~</c> 也不能作用在 bool 上。
    /// </summary>
    private ExpressionSyntax? TryEmitBooleanInvert(SemanticExpression.Binary binary)
    {
        if (binary.Operator != "&")
        {
            return null;
        }

        var flag = TryOneAndNotBoolean(binary.Left, binary.Right)
            ?? TryOneAndNotBoolean(binary.Right, binary.Left);
        if (flag is null)
        {
            return null;
        }

        return SyntaxFactory.PrefixUnaryExpression(
            SyntaxKind.LogicalNotExpression,
            EmitOperand(flag));
    }

    private SemanticExpression? TryOneAndNotBoolean(
        SemanticExpression maybeOne,
        SemanticExpression maybeNot)
    {
        if (!IsConstantOne(maybeOne)
            || maybeNot is not SemanticExpression.Unary { Operator: "~", Operand: var inner }
            || !IsBoolean(TypeOf(inner)) && !IsBooleanValued(inner))
        {
            return null;
        }

        return inner;
    }

    private static bool IsConstantOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value } && IsOne(value);

    private static bool IsZero(object value) => IsInteger(value, 0);

    private static bool IsOne(object value) => IsInteger(value, 1);

    /// <summary>
    /// 真值常量按 0/1 认。<c>bool</c> 那侧的字面量已经写成 <c>false</c>／<c>true</c> 了
    /// （目标是 bool 的字面量会照目标类型改写），两种写法都得认，否则 <c>flag != 0</c>
    /// 折不回 <c>flag</c>，只会变成 <c>flag != false</c>。
    /// </summary>
    private static bool IsInteger(object value, long expected) =>
        value is bool truth
            ? (truth ? 1 : 0) == expected
            : SemanticConstants.TryInt64(value, out var bits) && bits == expected;

    private static bool ProducesBoolean(string operation) =>
        operation is "==" or "!=" or "<" or "<=" or ">" or ">="
            or "&&" or "||";

    /// <summary>
    /// 宽度大于 1 的无符号整数。宽度 1 是 bool，不能拿去写 <c>(uint)</c>。
    /// </summary>
    private static bool IsUnsignedWord(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: > 1 };

    /// <summary>
    /// C# 把 <c>byte</c> / <c>ushort</c> / <c>char</c> 提升到 <c>int</c> 再比。
    /// 这些值都在 0..65535，提升后的有符号比较与 ARM64 的无符号比较相同。
    /// </summary>
    private static bool PromotesToNonNegativeInt(TypeConstraint type) =>
        CSharpTypeRenderer.IsCharacter(type)
        || type is TypeConstraint.Integer { Width: > 0 and <= 16 }
        || !IsUnsignedWord(type) && IsNumeric(type);

    private static int IntegerWidth(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: var width and > 1 } ? width : 0;

    internal static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue
            {
                Type.Namespace: "System",
                Type.Name: "Boolean"
            };

    /// <summary>
    /// 这个表达式写成 C# 是不是个 <c>bool</c>。比较与逻辑运算本身就是，无论它在 IR 里
    /// 带的是什么定型——机器层的比较结果只是一个标志位，宽度说明不了什么。
    /// </summary>
    private bool IsBooleanValued(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Binary binary => ProducesBoolean(binary.Operator)
            || IsBoolean(TypeOf(expression)),
        SemanticExpression.Unary { Operator: "!" } => true,
        // csel 的字面量臂按另一臂写（EmitSelectArm）：一臂是 bool、另一臂是 0 / 1 时整条就是 bool
        // （UpgradeUI 的 `(c ? false : flag) == 1` 该写成 `c ? false : flag`）。两臂都是字面量的照旧是整数。
        SemanticExpression.RuntimeIntrinsic { Name: "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
            IsBoolean(TypeOf(expression))
            || BooleanArm(whenTrue, whenFalse) && BooleanArm(whenFalse, whenTrue),
        _ => IsBoolean(TypeOf(expression))
    };

    private bool BooleanArm(SemanticExpression arm, SemanticExpression other) =>
        arm is SemanticExpression.Constant
            ? (IsLiteral(arm, 0) || IsLiteral(arm, 1)) && other is not SemanticExpression.Constant && IsBooleanValued(other)
            : IsBooleanValued(arm);

    /// <summary>
    /// 按位运算的字面量和结果类型一起决定。父表达式与发射端必须看到同一个类型，
    /// 否则 <c>e &amp; E.Member</c> 写出来是枚举，移位或条件选择却仍把它当整数。
    /// </summary>
    private SemanticExpression.Binary AlignBitwiseLiteral(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("&" or "|" or "^"))
        {
            return binary;
        }

        var onRight = binary.Right is SemanticExpression.Constant;
        if ((onRight ? binary.Right : binary.Left) is not SemanticExpression.Constant literal
            || !SemanticConstants.TryInt64(literal, out var bits))
        {
            return binary;
        }

        var operand = onRight ? binary.Left : binary.Right;
        var type = TypeOf(operand);
        if (EnumKey(type) is { } key && _enums?.TryName(key, unchecked((ulong)bits), out _) == true)
        {
            var member = literal with { Type = type };
            return onRight
                ? binary with { Right = member, Type = type }
                : binary with { Left = member, Type = type };
        }

        // 与非负常量相与后高位为零。掩码放得进操作数时，结果沿用操作数的宽度。
        return binary.Operator == "&"
            && binary.Type is TypeConstraint.Integer { Width: 64 }
            && literal.Value is not (null or bool or char or float or double or string)
            && type is TypeConstraint.Integer { Width: 32, IsCharacter: false } word
            && !IsEnumLike(operand.Type)
            && bits >= 0 && bits <= (word.Signedness == Signedness.Unsigned ? uint.MaxValue : int.MaxValue)
                ? binary with { Type = word }
                : binary;
    }

    /// <summary>
    /// <see cref="AlignBitwiseLiteral"/> 收过的枚举按位运算（<c>wheel.Alignment &amp; WheelAlignment.Front</c>）写出来就是这个枚举，
    /// 跟它比较的常量也按枚举定型。不定型时常量是 ulong 的 0，整式被补成 <c>(ulong)(wheel.Alignment &amp; WheelAlignment.Front) != 0</c>
    /// （sanandreas Vehicle.BrakeBias）。别的二元式（<c>e + 1</c>）写出来未必是枚举，照旧不动。
    /// </summary>
    private bool IsEnumBitwise(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "&" or "|" or "^" } binary
        && EnumKey(binary.Type) is { } key
        && EnumKey(TypeOf(binary.Left)) is { } left
        && EnumKey(TypeOf(binary.Right)) is { } right
        && TypeKey.SameDefinition(key, left)
        && TypeKey.SameDefinition(key, right);

    private SemanticExpression.Binary AlignEnumComparison(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("==" or "!=" or "<" or "<=" or ">" or ">="))
        {
            return binary;
        }

        if (binary.Left is SemanticExpression.Binary leftBinary)
        {
            binary = binary with { Left = AlignBitwiseLiteral(leftBinary) };
        }

        if (binary.Right is SemanticExpression.Binary rightBinary)
        {
            binary = binary with { Right = AlignBitwiseLiteral(rightBinary) };
        }

        // il2cpp 把枚举比较降成 `e.value__ != 15`。value__ 是底层整数字段，
        // C# 源码写的是成员名。先剥掉再按枚举定型收立即数。
        if (PeelEnumValueField(binary.Left) is { } peeledLeft)
        {
            binary = binary with { Left = peeledLeft };
        }

        if (PeelEnumValueField(binary.Right) is { } peeledRight)
        {
            binary = binary with { Right = peeledRight };
        }

        if (PeelEnumMask(binary.Left) is { } maskedLeft)
        {
            binary = binary with { Left = maskedLeft };
        }

        if (PeelEnumMask(binary.Right) is { } maskedRight)
        {
            binary = binary with { Right = maskedRight };
        }

        // 枚举从 64 位寄存器截回自身宽度（`cmp w0, #50` 降成的 `truncate(x0:UILayers, i32)`）或保持符号扩展到寄存器宽度：
        // 位型与数值未变，只是 ARM64 寄存器宽度的痕迹，剥掉后才能按枚举成员比较（`value.Layer != UILayers.PopupLayer`）。
        if (PeelEnumRegisterWidth(binary.Left) is { } narrowedLeft)
        {
            binary = binary with { Left = narrowedLeft };
        }

        if (PeelEnumRegisterWidth(binary.Right) is { } narrowedRight)
        {
            binary = binary with { Right = narrowedRight };
        }

        // 另一侧是同一个枚举时，包在这一侧外面的宽度转换（截断 / 扩展 / `(int)`）只是寄存器宽度的痕迹：
        // 比较的就是两颗枚举值。不剥会写成 `(object)e == (object)(int)f` 这种装箱比较。
        if (PeelEnumConversion(binary.Left, binary.Right) is { } unwrappedLeft)
        {
            binary = binary with { Left = unwrappedLeft };
        }

        if (PeelEnumConversion(binary.Right, binary.Left) is { } unwrappedRight)
        {
            binary = binary with { Right = unwrappedRight };
        }

        if (IsEnumLike(binary.Left.Type)
            && binary.Right is SemanticExpression.Constant constant
            && (binary.Left is not SemanticExpression.Binary || IsEnumBitwise(binary.Left)))
        {
            return binary with
            {
                Right = constant with
                {
                    Type = binary.Left.Type,
                    Evidence = constant.Evidence.Union(binary.Left.Type.Evidence)
                }
            };
        }

        if (IsEnumLike(binary.Right.Type)
            && binary.Left is SemanticExpression.Constant left
            && (binary.Right is not SemanticExpression.Binary || IsEnumBitwise(binary.Right)))
        {
            return binary with
            {
                Left = left with
                {
                    Type = binary.Right.Type,
                    Evidence = left.Evidence.Union(binary.Right.Type.Evidence)
                }
            };
        }

        // 跟枚举判等的是两臂都是常数的选择（csel 选的是两个底层整数）：两臂按那个枚举写，源码是
        // `action.GetInteractionActionType() == (isStoolModeActive ? InteractionActionType.Take : InteractionActionType.Put)`。
        // 大小比较不动：枚举没有关系运算符，那边本来就按整数写。
        if (binary.Operator is "==" or "!="
            && IsEnumLike(binary.Left.Type)
            && binary.Left is not SemanticExpression.Binary
            && EnumArms(binary.Right, binary.Left.Type) is { } rightArms)
        {
            return binary with { Right = rightArms };
        }

        if (binary.Operator is "==" or "!="
            && IsEnumLike(binary.Right.Type)
            && binary.Right is not SemanticExpression.Binary
            && EnumArms(binary.Left, binary.Right.Type) is { } leftArms)
        {
            return binary with { Left = leftArms };
        }

        return binary;
    }

    /// <summary>
    /// 无符号底层的枚举跟底层宽度的掩码相与（<c>value &amp; 255</c>：AAPCS64 不保证窄实参寄存器的高位，clang 先截位）：
    /// 枚举值本来就在那个宽度里，相与什么也没改，比较的就是枚举本身（AFPSCounter.OperationMode 的 setter 是
    /// <c>operationMode == value</c>，曾写成 <c>(object)operationMode == (object)((uint)((int)value &amp; 255))</c>）。
    /// </summary>
    private SemanticExpression? PeelEnumMask(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "&",
            Left: var inner,
            Right: SemanticExpression.Constant mask
        }
        && TypeOf(inner) is TypeConstraint.Enum { Underlying: { Signedness: Signedness.Unsigned, Width: var width and > 1 and < 64 } }
        && SemanticConstants.TryInt64(mask, out var bits)
        && (ulong)bits == (1UL << width) - 1
            ? inner
            : null;

    private static SemanticExpression? EnumArms(SemanticExpression expression, TypeConstraint type) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ssa.select" or "cselect",
            Arguments: [var condition, SemanticExpression.Constant whenTrue, SemanticExpression.Constant whenFalse]
        } select
        && SemanticConstants.TryInt64(whenTrue, out _)
        && SemanticConstants.TryInt64(whenFalse, out _)
            ? select with
            {
                Arguments =
                [
                    condition,
                    whenTrue with { Type = type, Evidence = whenTrue.Evidence.Union(type.Evidence) },
                    whenFalse with { Type = type, Evidence = whenFalse.Evidence.Union(type.Evidence) }
                ],
                Type = type
            }
            : null;

    /// <summary>
    /// 枚举的实例字段只有 <c>value__</c>，比较/运算读的就是它。源码里没有这次字段访问。
    /// </summary>
    private SemanticExpression? PeelEnumValueField(SemanticExpression expression) =>
        expression is SemanticExpression.Field
        {
            Key.Name: "value__",
            IsStatic: false,
            Receiver: { } receiver
        }
        && IsEnumLike(TypeOf(receiver))
            ? receiver
            : null;

    private SemanticExpression? PeelEnumRegisterWidth(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend",
                Operand: var inner,
                Type: TypeConstraint.Integer { Width: var targetWidth }
            } unary
            || EnumKey(TypeOf(inner)) is not { } enumKey)
        {
            return null;
        }

        var (underlyingWidth, signed) = TypeOf(inner) is TypeConstraint.Enum { Underlying: var explicitUnderlying }
            ? (explicitUnderlying.Width, explicitUnderlying.Signedness == Signedness.Signed ? (bool?)true : explicitUnderlying.Signedness == Signedness.Unsigned ? false : null)
            : _enums?.Underlying(enumKey) is { } fromMeta
                ? (fromMeta.Width, (bool?)fromMeta.Signed)
                : (32, (bool?)null);
        if (targetWidth < underlyingWidth)
        {
            return null;
        }

        if (unary.Operator == "zero_extend" && signed == true)
        {
            return null;
        }

        if (unary.Operator == "sign_extend" && signed == false)
        {
            return null;
        }

        return inner;
    }

    private SemanticExpression? PeelEnumConversion(SemanticExpression expression, SemanticExpression other) =>
        expression is SemanticExpression.Unary
        {
            Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "cast",
            Operand: var inner
        }
        && EnumKey(TypeOf(inner)) is { } innerKey
        && EnumKey(TypeOf(other)) is { } otherKey
        && TypeKey.SameDefinition(innerKey, otherKey)
            ? inner
            : null;

    private TypeKey? EnumKey(TypeConstraint type) => type switch
    {
        TypeConstraint.Enum { Type: var key } => key,
        TypeConstraint.ManagedValue { Type: { } key } when _enums?.IsEnum(key) == true => key,
        _ => null
    };

    private bool IsEnumLike(TypeConstraint type) =>
        type is TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type: { } value }
            && _enums?.IsEnum(value) == true
        || type is TypeConstraint.ManagedReference { Type: { } reference }
            && _enums?.IsEnum(reference) == true;

    /// <summary>
    /// <c>Transform.transform</c> 是自身。源码里 <c>GetCameraTransform().forward</c>
    /// 被 il2cpp 编成再取一次 <c>get_transform</c>，写出来就是多余的一层。
    /// </summary>
    private bool IsIdentityProperty(string property, SemanticExpression receiver)
    {
        if (property != "transform")
        {
            return false;
        }

        return TypeOf(receiver) is TypeConstraint.ManagedReference
            {
                Type: { Namespace: "UnityEngine", Name: "Transform" }
            }
            or TypeConstraint.ManagedValue
            {
                Type: { Namespace: "UnityEngine", Name: "Transform" }
            };
    }

    private static bool IsIntegerLiteral(SemanticExpression.Constant constant) =>
        constant.Value is long or ulong or int or uint or short or ushort or byte or sbyte;

    private static bool IsNumeric(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 }
            or TypeConstraint.Float
            or TypeConstraint.Enum;

    /// <summary>
    /// 字符串下标在 metadata 里是 <c>char</c>。il2cpp 常按 <c>uint16</c> 定型，
    /// 比较就会写成 <c>(int)c == 92</c>。
    /// </summary>
    internal static bool IsStringCharAccess(SemanticExpression expression) =>
        expression is SemanticExpression.Call { Method: { } method, Arguments.Length: 1 }
        && method.Name is "get_Chars" or "get_Item"
        && string.Equals(method.DeclaringType.Name, "String", StringComparison.Ordinal)
        && (string.IsNullOrEmpty(method.DeclaringType.Namespace)
            || string.Equals(method.DeclaringType.Namespace, "System", StringComparison.Ordinal));

    /// <summary>
    /// 剥掉接到声明类型时 C# 本来就会做的隐式转换。只剥一层用户
    /// <c>op_Implicit</c>，可叠编译器 <c>float_convert</c>。不剥 <c>op_Explicit</c>。
    /// </summary>
    private SemanticExpression? TryPeelDeclaredImplicit(
        SemanticExpression value,
        TypeConstraint declared)
    {
        if (TryPeelLosslessEnumRoundTrip(value, declared) is { } enumValue)
        {
            return enumValue;
        }

        var current = value;
        var changed = false;
        while (current is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert" or "cast"
                    or "sign_extend" or "zero_extend",
                Operand: { } inner
            } conversion
            && (AcceptsDeclaredImplicit(TypeOf(inner), declared) && KeepsValue(conversion)
                || IsUserImplicitTo(inner, declared, out _)))
        {
            current = inner;
            changed = true;
        }

        if (IsUserImplicitTo(current, declared, out var converted))
        {
            current = converted;
            changed = true;
        }

        return changed ? current : null;
    }

    /// <summary>
    /// ARM64 AAPCS64 与 invoker 参数槽会对窄枚举（如 <c>: byte</c> / <c>: short</c>）做
    /// <c>zero_extend(truncate(e))</c> 或 <c>sign_extend(truncate(e))</c> 的机器层宽度往返。
    /// 若整条整型截断/扩展链上的每个中间宽度都不小于该枚举的底层整数宽度，且目标类型正是同一枚举，
    /// 则该往返恒等保值，直接剥回原枚举表达式（避免发射成 <c>(byte)op</c> 触发 CS1503）。
    /// </summary>
    internal SemanticExpression? TryPeelLosslessEnumRoundTrip(
        SemanticExpression value,
        TypeConstraint target)
    {
        var current = value;
        var minWidth = int.MaxValue;
        var steps = 0;
        while (current is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "truncate" or "cast",
                Type: TypeConstraint.Integer { Width: var width },
                Operand: { } inner
            })
        {
            minWidth = Math.Min(minWidth, width);
            current = inner;
            steps++;
        }

        if (steps == 0)
        {
            return null;
        }

        var innerType = TypeOf(current);
        int? underlyingWidth = innerType switch
        {
            TypeConstraint.Enum { Underlying.Width: var width } => width,
            TypeConstraint.ManagedValue { Type: var key } =>
                (_enums?.Underlying(key) ?? _enums?.Underlying(key.Definition))?.Width,
            _ => null
        };
        if (underlyingWidth is not { } bits || minWidth < bits)
        {
            return null;
        }

        if (CSharpTypeRenderer.RenderName(innerType) == CSharpTypeRenderer.RenderName(target)
            || TypeKeyOf(innerType) is { } sourceKey
                && TypeKeyOf(target) is { } targetKey
                && TypeKey.SameDefinition(sourceKey, targetKey))
        {
            return current;
        }

        return null;
    }

    private bool IsUserImplicitTo(
        SemanticExpression expression,
        TypeConstraint declared,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } call
            || call.Method is { Name: not "op_Implicit" }
            || !AcceptsDeclaredImplicit(TypeOf(expression), declared)
            || !CanPeelImplicitConversion(call, converted))
        {
            return false;
        }

        operand = AsOperatorOperand(converted, call, _enums, TypeOf);
        return true;
    }

    /// <summary>
    /// 剥掉用户隐式转换之后留下的实参。运算符吃的是数值、交进去的是比较结果（cset 出来的 0/1，<c>op_Implicit(a[i] &gt; 0)</c>）时，
    /// 交给运算符的是 <c>c ? 1 : 0</c>：直接写比较就成了 bool 接到 ObscuredInt 上（CS0029）。交进去的是枚举时是 <c>(int)e</c>
    /// （枚举到 int 没有隐式转换，连着用户转换更没有）。运算符吃的是枚举时同理是 <c>c ? E.值为1的成员 : E.值为0的成员</c>
    /// （<c>style.display = isDragGhost ? DisplayStyle.None : DisplayStyle.Flex</c>，UIElements 的 <c>StyleEnum&lt;T&gt;.op_Implicit(T)</c>）。
    /// </summary>
    /// <summary>
    /// 交给吃枚举的运算符的那颗值写成这个枚举。剥掉用户转换之后 C# 按操作数写出来的类型重新选运算符：整数式子接到
    /// <c>StyleLength</c> 上选中的是 <c>op_Implicit(float)</c>，不是机器码调的 <c>op_Implicit(StyleKeyword)</c>（编得过、值是错的）。
    /// 0 / 1 的值是两个成员之间的选择；值只有两种的整数式子同理；别的整数式子写明转换。
    /// </summary>
    private static SemanticExpression AsEnumOperand(SemanticExpression converted, TypeConstraint declared, IEnumMemberNamer? enums)
    {
        SemanticExpression Member(SemanticExpression value) =>
            value is SemanticExpression.Constant literal && CSharpLiteralTyping.Retype(literal, declared, enums) is { } named
                ? named
                : new SemanticExpression.Unary("cast", value, declared, value.Evidence);

        if (IsBoolean(converted.Type) && converted is not SemanticExpression.Constant)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    converted,
                    new SemanticExpression.Constant(1, declared, converted.Evidence),
                    new SemanticExpression.Constant(0, declared, converted.Evidence)
                ],
                declared,
                converted.Evidence);
        }

        if (converted is SemanticExpression.Binary binary
            && TwoValued(binary) is SemanticExpression.RuntimeIntrinsic { Arguments: [var flag, var whenTrue, var whenFalse] } chosen)
        {
            return chosen with { Arguments = [flag, Member(whenTrue), Member(whenFalse)], Type = declared };
        }

        return converted is SemanticExpression.Constant
            || CSharpTypeRenderer.RenderName(converted.Type) != CSharpTypeRenderer.RenderName(declared)
                ? Member(converted)
                : converted;
    }

    internal static SemanticExpression AsOperatorOperand(
        SemanticExpression converted,
        SemanticExpression.Call conversion,
        IEnumMemberNamer? enums = null,
        Func<SemanticExpression, TypeConstraint>? typeOf = null)
    {
        if (!conversion.ParameterTypes.IsDefaultOrEmpty
            && conversion.ParameterTypes[0] is var declared
            && CSharpLiteralTyping.IsEnumTarget(declared, enums))
        {
            return AsEnumOperand(converted, declared, enums);
        }

        if (conversion.ParameterTypes.IsDefaultOrEmpty
            || conversion.ParameterTypes[0] is not TypeConstraint.Integer { Width: > 1 } and not TypeConstraint.Float)
        {
            return converted;
        }

        var numeric = conversion.ParameterTypes[0];
        var actualType = typeOf?.Invoke(converted) ?? converted.Type;

        if (IsBoolean(actualType))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    converted,
                    new SemanticExpression.Constant(1, numeric, converted.Evidence),
                    new SemanticExpression.Constant(0, numeric, converted.Evidence)
                ],
                numeric,
                converted.Evidence);
        }

        // 吃 long 的运算符接 int 范围内的常量（`days_prev = 0L` 的 ObscuredLong）：int 到 long 是标准隐式转换，可以接在用户转换前面，不写 L 后缀。
        if (converted is SemanticExpression.Constant constant
            && numeric is TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned }
            && CSharpLiteralTyping.InLongContext(constant) is { } plain)
        {
            return plain;
        }

        if (actualType is TypeConstraint.Enum)
        {
            return new SemanticExpression.Unary("cast", converted, numeric, converted.Evidence);
        }

        // ECMA-334 §10.5.3：用户定义 op_Implicit(P) 仅当实参静态类型存在到 P 的标准隐式转换时才能直接隐式触发。
        // ARM64 ABI 常对 int 局部分配 32→64 零扩展（如 `(uint)instanceId` 交给 `InstanceId.op_Implicit(int)`），
        // 直接剥离 op_Implicit 会留下 CS1503（cannot convert from 'uint' to 'InstanceId'）。
        var fromName = CSharpTypeRenderer.RenderName(actualType);
        var toName = CSharpTypeRenderer.RenderName(numeric);
        if (CSharpCoercion.IsNumericName(fromName)
            && CSharpCoercion.IsNumericName(toName)
            && fromName != toName
            && !CSharpCoercion.IsImplicitNumeric(fromName, toName))
        {
            if (converted is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                var innerType = typeOf?.Invoke(inner) ?? inner.Type;
                var innerName = CSharpTypeRenderer.RenderName(innerType);
                if (innerName == toName
                    || CSharpCoercion.IsNumericName(innerName) && CSharpCoercion.IsImplicitNumeric(innerName, toName))
                {
                    return inner;
                }
            }

            return new SemanticExpression.Unary("cast", converted, numeric, converted.Evidence);
        }

        return converted;
    }

    /// <summary>
    /// 剥掉的这一层数值转换自己也得是 C# 会隐式做的（加宽）：<c>(double)(int)x</c> 接到 double 形参上，外层 int → double 是隐式的，
    /// 剥掉照样由 C# 补上；里层 double → int 是截断，再剥就成了 <c>x</c>，值变了（IAPSystem 的
    /// <c>new ItemTransactionParameters(…, (int)gemsAddCount, …)</c> 曾写成 <c>gemsAddCount</c>）。
    /// 枚举转成不比底层窄的整数不丢值，照旧剥；非数值（引用）转换不在这里判。
    /// </summary>
    private bool KeepsValue(SemanticExpression.Unary conversion)
    {
        var source = TypeOf(conversion.Operand);
        var target = TypeOf(conversion);
        var from = CSharpTypeRenderer.RenderName(source);
        var to = CSharpTypeRenderer.RenderName(target);
        if (!CSharpCoercion.IsNumericName(to)
            || !CSharpCoercion.IsNumericName(from) && source is not TypeConstraint.Enum)
        {
            return true;
        }

        return from == to
            || CSharpCoercion.IsNumericName(from) && CSharpCoercion.IsImplicitNumeric(from, to)
            || source is TypeConstraint.Enum { Underlying.Width: var underlying }
                && target is TypeConstraint.Integer { Width: var width }
                && width >= underlying;
    }

    private static bool AcceptsDeclaredImplicit(TypeConstraint source, TypeConstraint target)
    {
        var from = CSharpTypeRenderer.RenderName(source);
        var to = CSharpTypeRenderer.RenderName(target);
        return from == to
            || CSharpCoercion.IsNumericName(from)
                && CSharpCoercion.IsNumericName(to)
                && CSharpCoercion.IsImplicitNumeric(from, to);
    }

    private static bool IsObjectDeclared(TypeConstraint type)
    {
        var name = CSharpTypeRenderer.RenderName(type);
        return name is "object" or "Object"
            || type is TypeConstraint.ManagedReference
            {
                Type: { Namespace: "System", Name: "Object" }
            };
    }

    /// <summary>
    /// 寄存器还没定型时结果会写成 <c>object</c>。位运算 / 算术在 C# 里对 object
    /// 没有重载，只能先按整数写，否则整条退化成 <c>Il2CppIntrinsics.Binary</c>。
    /// </summary>
    private static bool IsUntyped(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict
        || type is TypeConstraint.ManagedReference { Type: null }
        || type is TypeConstraint.ManagedReference
        {
            Type: { Namespace: "System", Name: "Object" }
        };

    /// <summary>
    /// 带隐式转换的值类型（<c>ObscuredFloat</c> 一类）跟数字比，源码写的是
    /// <c>energy &lt; 5f</c>。写成 <c>(float)energy</c> 才能过编译，也比
    /// <c>Binary</c> intrinsic 接近源码。
    /// </summary>
    private bool CanCompareValueToNumeric(TypeConstraint valueType, TypeConstraint numericType)
    {
        if (!IsNumeric(numericType))
        {
            return false;
        }

        if (valueType is not TypeConstraint.ManagedValue { Type: var valueKey })
        {
            return false;
        }

        if (!IsComparableValueType(valueType))
        {
            return false;
        }

        var hasMetadata = _parameterDefaults is not null
            || CSharpCoercion.HasUserConversion is not null
            || CSharpCoercion.HasUserNumericConversion is not null;
        if (!hasMetadata)
        {
            return true;
        }

        if (HasExplicitOrImplicitUserConversion(valueType, numericType))
        {
            return true;
        }

        if (TypeKeyOf(numericType) is { } numKey
            && (_parameterDefaults as IMethodSignatureLookup)?.HasComparisonOperator(valueKey, numKey) == true)
        {
            return true;
        }

        return false;
    }

    private static bool IsComparableValueType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: not "System" and not "UnityEngine"
        };

    private static bool TryPeelImplicitNumeric(
        SemanticExpression expression,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } call
            || call.Method is { Name: not "op_Implicit" }
            || !IsNumeric(expression.Type))
        {
            return false;
        }

        operand = converted;
        return true;
    }

    /// <summary>
    /// 值类型一侧先转到对面的数值类型：<c>CurrentEnergyValue &lt; 5f</c> 在 C# 里
    /// 靠的是隐式转换，发射成显式转换既合法，也不需要在这里恢复 op_Implicit 调用。
    /// </summary>
    private ExpressionSyntax EmitComparable(
        SemanticExpression operand,
        SemanticExpression other,
        SyntaxKind kind,
        bool isRight)
    {
        var type = TypeOf(operand);
        var counterpart = TypeOf(other);
        // `object == (object)0`（IL 装箱字面量与 object 引用相等比较）：C# 的 == / != 不对 int 做隐式装箱（CS0019），
        // 必须保留显式 `(object)` 强转以维持精确装箱语义与可编译性。
        if (kind is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
            && CSharpTypeRenderer.RenderName(counterpart) == "object"
            && operand is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: <= 32 } } boxedConst }
            && CSharpTypeRenderer.RenderName(type) == "object")
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                Parenthesized(Emit(boxedConst with { Type = new TypeConstraint.Integer(32, Signedness.Signed, boxedConst.Evidence) })));
        }

        // IR 里已经是 op_Implicit→数值：源码写 <c>energy &lt; 5f</c> /
        // <c>chainType == 0</c>。只剥 Implicit，Explicit 仍留转换。
        if (TryPeelImplicitNumeric(operand, out var peeled)
            && (IsNumeric(counterpart) || TryPeelImplicitNumeric(other, out _)))
        {
            return EmitOperand(peeled, kind, isRight);
        }

        // 对面是同一个枚举（按值定型的字段对枚举形参）时两侧本来就是同一个类型，转过去是 `(OperationMode)operationMode == value`。
        if (IsComparableValueType(type) && IsNumeric(counterpart)
            && !(EnumKey(type) is { } operandEnum && EnumKey(counterpart) is { } counterpartEnum
                && TypeKey.SameDefinition(operandEnum, counterpartEnum)))
        {
            if (CanCompareValueToNumeric(type, counterpart)
                && !((_parameterDefaults as IMethodSignatureLookup)?.HasComparisonOperator(
                        ((TypeConstraint.ManagedValue)type).Type,
                        TypeKeyOf(counterpart) ?? default) == true
                    && !HasExplicitOrImplicitUserConversion(type, counterpart)))
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(counterpart),
                    Parenthesized(Emit(operand)));
            }
        }

        // 整数转过来的浮点、对面已经是浮点（不是另一个整数转过来的）：数值提升替它转，转换可以不写（`w / x`）。
        if (operand is SemanticExpression.Unary { Operator: "float_convert" or "cast", Type: TypeConstraint.Float, Operand: var converted } conversion
            && TypeOf(converted) is TypeConstraint.Integer
            && counterpart is TypeConstraint.Float
            && !(other is SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var otherConverted } && TypeOf(otherConverted) is TypeConstraint.Integer))
        {
            var saved = _promotedConversion;
            _promotedConversion = conversion;
            try
            {
                return EmitOperand(operand, kind, isRight);
            }
            finally
            {
                _promotedConversion = saved;
            }
        }

        return EmitOperand(operand, kind, isRight);
    }
}
