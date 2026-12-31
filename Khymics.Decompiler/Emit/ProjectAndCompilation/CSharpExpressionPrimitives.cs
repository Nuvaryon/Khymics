using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal static class CSharpExpressionPrimitives
{
    public static ExpressionSyntax Constant(
        SemanticExpression.Constant constant,
        IEnumMemberNamer? enums = null)
    {
        // 引用位置上的整数 0 是空引用：定型已经按位置改成了引用，值还是寄存器里的那个 0（`mov x1, xzr`）。
        // 值留着 0，认「整数 0」的各趟（判等后的恒等赋值、φ 常数折叠……）照常认得；只在写出来时是 null。
        if (constant.Type is TypeConstraint.ManagedReference
            && constant.Value is byte or sbyte or short or ushort or int or uint or long or ulong
            && SemanticConstants.TryInt64(constant, out var referenceBits) && referenceBits == 0)
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
        }

        if (CSharpTypeRenderer.IsCharacter(constant.Type)
            && CharacterCode(constant.Value) is { } code)
        {
            return CharacterLiteral(code);
        }

        // 定成浮点的位串常量写成 IEEE 字面量。只看定型：以前 64 位整数的位串「像个好看的浮点数」也写成浮点，
        // `m_Flags & 0x40000000` 就成了 `m_Flags & 2f`（0x40000000 恰是 2.0f 的编码；编不过，也不是那个值）。
        // 位串该不该当浮点由 FloatContextConstantTyping 按使用位置定，不按值长得像不像。
        if (constant.Value is not float and not double and not decimal
            && constant.Type is TypeConstraint.Float floatType
            && ConstantPoolFolding.TryIntegerBitsForEmit(constant.Value) is { } floatBits)
        {
            if (floatType.Width == 64)
            {
                var asDouble = BitConverter.Int64BitsToDouble(unchecked((long)floatBits));
                if (!double.IsNaN(asDouble))
                {
                    return Double(asDouble);
                }
            }
            else if (ConstantPoolFolding.TryNiceFloat(floatBits) is { } nice)
            {
                return Float(nice);
            }
            else if (floatBits <= uint.MaxValue)
            {
                var asSingle = BitConverter.Int32BitsToSingle(unchecked((int)floatBits));
                if (!float.IsNaN(asSingle))
                {
                    return Float(asSingle);
                }
            }
        }

        if (ShouldEmitEnumBits(constant.Type, enums)
            && constant.Value is byte or sbyte or short or ushort or int or uint or long or ulong)
        {
            // 负的枚举成员 / 有偏跳转表的 case 值（`case -1:`）是合法的：按位重解释，
            // 不做范围检查——Convert.ToUInt64 对负数会抛 OverflowException，整个方法随之失败。
            return UnsignedBits(
                IntegerBits(constant.Value),
                constant.Type,
                enums);
        }

        if (constant.Value is ulong bits)
        {
            return UnsignedBits(bits, constant.Type, enums);
        }

        // 立即数的装箱类型与定型未必一致：定型说 int、装箱着 long，写出来就是 `1L`。发射器
        // 是按定型决定要不要补转换的，于是 `i + 1L` 谁都不觉得需要转换，赋回 int 局部时
        // 编译器却说 long 转不成 int（CS0266）。字面量按定型写，两边看到的类型才是同一个。
        if (Reinterpreted(constant) is { } typed)
        {
            return UnsignedBits(typed, constant.Type, enums);
        }

        if (constant.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } }
            && constant.Value is byte or sbyte or short or ushort or int or uint or long or ulong)
        {
            return UnsignedBits(IntegerBits(constant.Value), constant.Type, enums);
        }

        // 浮点同理：定型说 float、装箱着 double（HFA 拆 lane、存储拆字段拆出来的 0.0），写成 `0.0` 赋给 float 编不过（CS0664）。
        // 值在 float 里原样放得下才按 float 写。
        if (constant.Value is double wide
            && (double)(float)wide == wide
            && CSharpTypeRenderer.RenderName(constant.Type) == "float")
        {
            return Float((float)wide);
        }

        return constant.Value switch
        {
            null => SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
            bool value => SyntaxFactory.LiteralExpression(
                value ? SyntaxKind.TrueLiteralExpression : SyntaxKind.FalseLiteralExpression),
            char value => CharacterLiteral(value),
            string value => SyntaxFactory.LiteralExpression(
                SyntaxKind.StringLiteralExpression,
                SyntaxFactory.Literal(value)),
            float value => Float(value),
            double value => Double(value),
            decimal value => Numeric($"{value.ToString(CultureInfo.InvariantCulture)}m"),
            byte value => Numeric(value.ToString(CultureInfo.InvariantCulture)),
            sbyte value => Numeric(value.ToString(CultureInfo.InvariantCulture)),
            short value => Numeric(value.ToString(CultureInfo.InvariantCulture)),
            ushort value => Numeric(value.ToString(CultureInfo.InvariantCulture)),
            int value => WellKnownInteger(value, 32, signed: true) ?? Numeric(value.ToString(CultureInfo.InvariantCulture)),
            uint value => WellKnownInteger(value, 32, signed: false) ?? Numeric($"{value.ToString(CultureInfo.InvariantCulture)}U"),
            long value => WellKnownInteger(value, 64, signed: true) ?? Numeric($"{value.ToString(CultureInfo.InvariantCulture)}L"),
            ulong value => WellKnownInteger(unchecked((long)value), 64, signed: false) ?? Numeric($"{value.ToString(CultureInfo.InvariantCulture)}UL"),
            _ => SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(constant.Type))
        };
    }

    /// <summary>
    /// Unity 枚举也是 <c>ManagedValue</c>，命名空间却是 <c>UnityEngine</c>。
    /// 原先把这类值类型排除在枚举字面量之外，是怕 <c>Vector3</c> 的位模式被收成强制转换；
    /// 成员表认得出的枚举（<c>RenderMode.ScreenSpaceCamera</c>）必须走这条路。
    /// </summary>
    private static bool ShouldEmitEnumBits(TypeConstraint type, IEnumMemberNamer? enums) =>
        type is TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue managed
            && enums?.IsEnum(managed.Type) == true;

    /// <summary>
    /// 整数字面量在自己定型下的位串；值在那个宽度里放不下时返回 <c>null</c>——那说明定型本身
    /// 就是错的，截断会悄悄改掉值，宁可保留原来的写法。
    /// <para>
    /// W 位（W &lt; 64）的一串位在 IR 里有两种装法：W 寄存器写入的零扩展（<c>movn w8, #0</c> 降层成 0xFFFFFFFF，
    /// csinv 的 wzr 臂同理）和按符号规范化的（-1）。两种都是同一串 W 位，与定型的有无符号无关，按定型写（<see cref="UnsignedBits"/>）；
    /// 以前只认后一种，前一种经常量折叠换成 <c>long</c> 装箱后写成 <c>4294967295L</c>（spine Triangulator 的
    /// <c>int num18 = … ? 1 : 4294967295L</c>，CS0266），而同一个值装在 <c>ulong</c> 里时写的是 <c>-1</c>。
    /// </para>
    /// </summary>
    private static ulong? Reinterpreted(SemanticExpression.Constant constant)
    {
        if (constant.Type is not TypeConstraint.Integer integer
            || constant.Value is null or bool or string or char or float or double
            || constant.Value is not (byte or sbyte or short or ushort or int or uint or long))
        {
            return null;
        }

        var value = Convert.ToInt64(constant.Value, CultureInfo.InvariantCulture);
        return Fits(value, integer) ? unchecked((ulong)value) : null;
    }

    /// <summary>
    /// 整数装箱值的原始位串：负数按装箱宽度补码重解释（与 <see cref="EnumMemberNamer.Bits"/> 同一套，
    /// 成员表里 <c>Backward = -1</c> 存的是 0xFFFFFFFF），不做范围检查。
    /// </summary>
    private static ulong IntegerBits(object value) =>
        EnumMemberNamer.Bits(value)
        ?? (SemanticConstants.TryInt64(value, out var signed) ? unchecked((ulong)signed) : 0UL);

    private static bool Fits(long value, TypeConstraint.Integer integer) => integer switch
    {
        { Width: 1 } => value is 0 or 1,
        { Width: >= 64 } => true,
        { Width: var width and > 1 } =>
            value >= -(1L << (width - 1)) && value <= (long)((1UL << width) - 1),
        _ => false
    };

    private static char? CharacterCode(object? value)
    {
        if (value is char character)
        {
            return character;
        }

        // 大于 long.MaxValue 的 ulong 是负位移的补码，Convert.ToInt64 会把整个方法打崩。
        return value is not null
            && SemanticConstants.TryInt64(value, out var code)
            && code is >= char.MinValue and <= char.MaxValue
            ? (char)code
            : null;
    }

    private static ExpressionSyntax CharacterLiteral(char value) =>
        SyntaxFactory.LiteralExpression(
            SyntaxKind.CharacterLiteralExpression,
            SyntaxFactory.Literal(value));

    private static ExpressionSyntax UnsignedBits(
        ulong value,
        TypeConstraint type,
        IEnumMemberNamer? enums) => type switch
    {
        TypeConstraint.Integer { IsCharacter: true } => CharacterLiteral((char)value),
        TypeConstraint.Integer { IsNativeInteger: true } native =>
            Numeric($"unchecked(({CSharpTypeRenderer.RenderName(native)})0x{value:X}UL)"),
        TypeConstraint.Integer { Width: 1 } =>
            SyntaxFactory.LiteralExpression(
                value == 0 ? SyntaxKind.FalseLiteralExpression : SyntaxKind.TrueLiteralExpression),
        TypeConstraint.Integer { Width: <= 8, Signedness: Signedness.Unsigned } =>
            Numeric(((byte)value).ToString(CultureInfo.InvariantCulture)),
        TypeConstraint.Integer { Width: <= 8 } =>
            Numeric(unchecked((sbyte)value).ToString(CultureInfo.InvariantCulture)),
        TypeConstraint.Integer { Width: <= 16, Signedness: Signedness.Unsigned } =>
            Numeric(((ushort)value).ToString(CultureInfo.InvariantCulture)),
        TypeConstraint.Integer { Width: <= 16 } =>
            Numeric(unchecked((short)value).ToString(CultureInfo.InvariantCulture)),
        TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Unsigned } =>
            WellKnownInteger((uint)value, 32, signed: false) ?? Numeric($"{((uint)value).ToString(CultureInfo.InvariantCulture)}U"),
        TypeConstraint.Integer { Width: <= 32 } =>
            WellKnownInteger(unchecked((int)value), 32, signed: true) ?? Numeric(unchecked((int)value).ToString(CultureInfo.InvariantCulture)),
        TypeConstraint.Integer { Signedness: Signedness.Unsigned } =>
            WellKnownInteger(unchecked((long)value), 64, signed: false) ?? Numeric($"{value.ToString(CultureInfo.InvariantCulture)}UL"),
        TypeConstraint.Integer =>
            WellKnownInteger(unchecked((long)value), 64, signed: true) ?? Numeric($"{unchecked((long)value).ToString(CultureInfo.InvariantCulture)}L"),
        // 位串就是浮点编码：直接写成字面量。`BitConverter.Int32BitsToSingle(0x42EE0000)` 与
        // `119f` 是同一个值，源码里写的是后者。非有限值没有字面量，仍按位重建。
        TypeConstraint.Float { Width: 32 } =>
            Float(BitConverter.Int32BitsToSingle(unchecked((int)(uint)value))),
        TypeConstraint.Float =>
            Double(BitConverter.Int64BitsToDouble(unchecked((long)value))),
        // C# 指针（T*）的零是 null，非零地址要显式转换（ECMA-334 §23.5.1：整数到指针只有显式转换）。
        TypeConstraint.NativePointer pointer when value == 0 && CSharpTypeRenderer.IsPointer(pointer) =>
            SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
        TypeConstraint.NativePointer pointer when CSharpTypeRenderer.IsPointer(pointer) =>
            SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(pointer), Numeric($"0x{value:X}UL")),
        TypeConstraint.NativePointer when value == 0 => Numeric("0"),
        TypeConstraint.NativePointer => Numeric($"unchecked((nint)0x{value:X}UL)"),
        TypeConstraint.ManagedReference { Type: { } enumType }
            when enums?.IsEnum(enumType) == true =>
            EnumConstant(enumType, value, enums),
        TypeConstraint.ManagedReference when value == 0 =>
            SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
        TypeConstraint.ManagedReference reference =>
            UnknownBits(value, reference),
        TypeConstraint.ManagedByRef byRef =>
            UnknownBits(value, byRef),
        TypeConstraint.ManagedValue managed
            when managed.Type.FullName == "System.Boolean" =>
            SyntaxFactory.LiteralExpression(
                value == 0 ? SyntaxKind.FalseLiteralExpression : SyntaxKind.TrueLiteralExpression),
        TypeConstraint.ManagedValue managed
            when managed.Type.FullName == "System.Single" =>
            Float(BitConverter.Int32BitsToSingle(unchecked((int)(uint)value))),
        TypeConstraint.ManagedValue managed
            when managed.Type.FullName == "System.Double" =>
            Double(BitConverter.Int64BitsToDouble(unchecked((long)value))),
        TypeConstraint.ManagedValue managed
            when managed.Type.Namespace == "System"
                 && managed.Type.Name is "IntPtr" or "UIntPtr" =>
            Numeric(
                $"unchecked(({(managed.Type.Name == "IntPtr" ? "nint" : "nuint")})0x{value:X}UL)"),
        TypeConstraint.ManagedValue managed
            when managed.Type.Namespace == "System"
                 && managed.Type.Name is ("SByte" or "Byte"
                     or "Int16" or "UInt16"
                     or "Int32" or "UInt32"
                     or "Int64" or "UInt64"
                     or "Char") =>
            Numeric(
                $"unchecked(({CSharpTypeRenderer.RenderName(managed)})0x{value:X}UL)"),
        TypeConstraint.Enum enumeration =>
            EnumConstant(enumeration.Type, value, enums),
        // 共享实例的枚举占位（Int32Enum 一族）不是哪个枚举，只说「是这么宽的整数」：常量照整数写，接到真正的枚举上时由转换那一层写出成员名
        // （`new Nullable<Int32Enum>(2)` 赋给 `Required?` 字段是 `Required.Always`）。
        TypeConstraint.ManagedValue managed
            when Semantics.SharedGenericPlaceholders.EnumUnderlying(managed.Type) is var (placeholderWidth, placeholderSign) =>
            UnsignedBits(value, new TypeConstraint.Integer(placeholderWidth, placeholderSign, managed.Evidence), enums),
        TypeConstraint.ManagedValue managed
            when enums?.IsEnum(managed.Type) == true =>
            EnumConstant(managed.Type, value, enums),
        // Nullable<T> 的全零位模式就是 null（hasValue 是首字节，为 0 即无值）；`x != 0` 是 `x != null`。
        TypeConstraint.ManagedValue managed
            when value == 0 && CSharpTypeRenderer.IsNullable(managed.Type) =>
            SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
        // 值类型的全零位模式就是 default(T)（字段全为 0 / null / false），与命名空间无关（`endTime != default(DateTime)`）。
        TypeConstraint.ManagedValue managed when value == 0 =>
            SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(managed)),
        TypeConstraint.ManagedValue managed =>
            UnknownBits(value, managed),
        _ => Numeric($"{value.ToString(CultureInfo.InvariantCulture)}UL")
    };

    /// <summary>
    /// 有成员表就写成 <c>SoundType.BasketballBounce</c>；没有就退回
    /// <c>(SoundType)80</c>。两种都是合法 C#，前者才是源码里的写法。
    /// </summary>
    private static ExpressionSyntax EnumConstant(
        TypeKey type,
        ulong value,
        IEnumMemberNamer? enums)
    {
        // 外层泛型的实参保存在 TypeKey.Arguments，单用 FullName 会把不同实例写成同一个开放类型。
        var enumName = CSharpTypeRenderer.RenderName(type);
        ExpressionSyntax Member(string member) =>
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseName(enumName),
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(member, "Value")));

        // 寄存器里的立即数常比底层类型宽（`and w8, w8, #0xfffffff7` 取出来是 64 位的 4294967287）：按底层宽度截回来再认。
        // 成员表里的值本来就按这个宽度存（负成员 `Backward = -1` 存的是 0xFFFFFFFF）。
        var underlying = enums?.Underlying(type);
        if (underlying is { Width: < 64 and var narrow })
        {
            value &= (1UL << narrow) - 1;
        }

        ExpressionSyntax? Named(ulong bits)
        {
            if (enums?.TryName(type, bits, out var name) == true)
            {
                return Member(name);
            }

            // 标志枚举的组合值写成成员按位或：GetFields(BindingFlags.Instance | BindingFlags.NonPublic)，不写 (BindingFlags)36。
            return enums?.TryCombination(type, bits, out var names) == true
                ? names.Skip(1).Aggregate(
                    Member(names[0]),
                    (combined, member) => SyntaxFactory.BinaryExpression(SyntaxKind.BitwiseOrExpression, combined, Member(member)))
                : null;
        }

        if (Named(value) is { } named)
        {
            return named;
        }

        // 清掉某个成员（某几个标志）的掩码：`filter &= ~UpdateFilter.Smart` 编出来是 `and w8, w8, #0xfffffff7`。
        // 按底层宽度取反之后是成员（组合）就写成取反——C# 对枚举定义了 ~，结果还是这个枚举，值逐位相同。
        if (underlying is { Width: var width }
            && (width >= 64 ? ~value : ~value & ((1UL << width) - 1)) is var complement and not 0
            && Named(complement) is { } cleared)
        {
            return SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.BitwiseNotExpression,
                cleared is BinaryExpressionSyntax ? SyntaxFactory.ParenthesizedExpression(cleared) : cleared);
        }

        // 认不出的值按底层类型写成数再转：有符号底层上高位为 1 的是负数（`(E)(-9)`，不是放不进 int 的 `(E)4294967287`）；
        // 负数要带括号，`(E)-9` 会被读成减法。
        var number = underlying switch
        {
            { Signed: true, Width: < 64 and var signedWidth } when (value >> (signedWidth - 1) & 1) != 0 =>
                (unchecked((long)value) - (1L << signedWidth)).ToString(CultureInfo.InvariantCulture),
            { Signed: false } => value.ToString(CultureInfo.InvariantCulture),
            _ => unchecked((long)value).ToString(CultureInfo.InvariantCulture)
        };
        var literal = Numeric(number);
        return SyntaxFactory.CastExpression(
            SyntaxFactory.ParseTypeName(enumName),
            number.StartsWith('-') ? SyntaxFactory.ParenthesizedExpression(literal) : literal);
    }

    public static SyntaxKind BinaryKind(string operation) => operation switch
    {
        // 浮点四则的机器操作码与整数不同，写成 C# 却是同一个运算符。
        "+" or "+f" => SyntaxKind.AddExpression,
        "-" or "-f" => SyntaxKind.SubtractExpression,
        "*" or "*f" => SyntaxKind.MultiplyExpression,
        "/" or "/f" => SyntaxKind.DivideExpression,
        "%" => SyntaxKind.ModuloExpression,
        "&" => SyntaxKind.BitwiseAndExpression,
        "|" => SyntaxKind.BitwiseOrExpression,
        "^" => SyntaxKind.ExclusiveOrExpression,
        "&&" => SyntaxKind.LogicalAndExpression,
        "||" => SyntaxKind.LogicalOrExpression,
        "??" => SyntaxKind.CoalesceExpression,
        "<<" => SyntaxKind.LeftShiftExpression,
        ">>" => SyntaxKind.RightShiftExpression,
        ">>>" => SyntaxKind.UnsignedRightShiftExpression,
        "==" => SyntaxKind.EqualsExpression,
        "!=" => SyntaxKind.NotEqualsExpression,
        "<" => SyntaxKind.LessThanExpression,
        "<=" => SyntaxKind.LessThanOrEqualExpression,
        ">" => SyntaxKind.GreaterThanExpression,
        ">=" => SyntaxKind.GreaterThanOrEqualExpression,
        _ => SyntaxKind.None
    };

    public static SyntaxKind UnaryKind(string operation) => operation switch
    {
        "-" => SyntaxKind.UnaryMinusExpression,
        "+" => SyntaxKind.UnaryPlusExpression,
        "!" => SyntaxKind.LogicalNotExpression,
        "~" => SyntaxKind.BitwiseNotExpression,
        // 表达式位置上的自增只能写前缀：`x = ++n` 与 `n = op_Increment(n)` 求值结果一致，
        // 后缀会差一次。语句位置由发射端另行收成 `n++`。
        "++" => SyntaxKind.PreIncrementExpression,
        "--" => SyntaxKind.PreDecrementExpression,
        _ => SyntaxKind.None
    };

    public static ExpressionSyntax Numeric(string text) => SyntaxFactory.ParseExpression(text);

    private static ExpressionSyntax Float(float value)
    {
        if (float.IsNaN(value))
        {
            return SyntaxFactory.ParseExpression("float.NaN");
        }

        if (float.IsPositiveInfinity(value))
        {
            return SyntaxFactory.ParseExpression("float.PositiveInfinity");
        }

        if (float.IsNegativeInfinity(value))
        {
            return SyntaxFactory.ParseExpression("float.NegativeInfinity");
        }

        if (BclSingleNames.TryGetValue(BitConverter.SingleToInt32Bits(value), out var bclNamed))
        {
            return bclNamed();
        }

        if (HasUnityMathf && UnitySingleNames.TryGetValue(BitConverter.SingleToInt32Bits(value), out var unityNamed))
        {
            return unityNamed();
        }

        // 负浮点字面量必须拆成 PrefixUnaryExpression('-', positiveLiteral)，
        // 不可把负号直接拼进单个数字 token（否则生成 `--1.5f` 或 `(MyType)-1.5f` 被解析成二元减法！）。
        if (float.IsNegative(value))
        {
            var magnitude = MathF.Abs(value);
            return SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.UnaryMinusExpression,
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.NumericLiteralExpression,
                    SyntaxFactory.Literal(
                        magnitude.ToString("R", CultureInfo.InvariantCulture) + "f",
                        magnitude)));
        }

        return SyntaxFactory.LiteralExpression(
            SyntaxKind.NumericLiteralExpression,
            SyntaxFactory.Literal(
                value.ToString("R", CultureInfo.InvariantCulture) + "f",
                value));
    }

    private static ExpressionSyntax Double(double value)
    {
        if (double.IsNaN(value))
        {
            return SyntaxFactory.ParseExpression("double.NaN");
        }

        if (double.IsPositiveInfinity(value))
        {
            return SyntaxFactory.ParseExpression("double.PositiveInfinity");
        }

        if (double.IsNegativeInfinity(value))
        {
            return SyntaxFactory.ParseExpression("double.NegativeInfinity");
        }

        if (DoubleNames.TryGetValue(BitConverter.DoubleToInt64Bits(value), out var named))
        {
            return named();
        }

        if (double.IsNegative(value))
        {
            var magnitude = Math.Abs(value);
            return SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.UnaryMinusExpression,
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.NumericLiteralExpression,
                    SyntaxFactory.Literal(DoubleText(magnitude), magnitude)));
        }

        return SyntaxFactory.LiteralExpression(
            SyntaxKind.NumericLiteralExpression,
            SyntaxFactory.Literal(DoubleText(value), value));
    }

    /// <summary>
    /// 著名常量写回名字。C# 编译器把 const（<c>Mathf.PI</c>、<c>float.MaxValue</c>、<c>int.MaxValue</c>……）连同常量子表达式
    /// （<c>2f * Mathf.PI</c>）折成字面值，IL 与机器码里只剩 <c>6.2831855f</c>（g2 源码 <c>Mathf.PI</c> 38 处，输出里 π 系字面量 50 处）。
    /// 按位相等才认，值不变、只换写法：<c>Mathf.Deg2Rad</c> 是 Unity 按 <c>PI * 2F / 360F</c> 在 float 上折出来的那一个值，
    /// <c>Rad2Deg</c> 是 <c>1F / Deg2Rad</c>。π 的倍分数写成 <c>Mathf.PI * 2f</c> / <c>Mathf.PI * 0.5f</c>（嵌进运算时由操作数的优先级加括号；
    /// 乘 2 的幂是精确的，结合顺序不改值）。类型名用限定名，由 <see cref="CSharpShellUsings"/> 收短并补 using。
    /// </summary>
    private static readonly Dictionary<int, Func<ExpressionSyntax>> BclSingleNames = BuildBclSingleNames();

    private static readonly Dictionary<int, Func<ExpressionSyntax>> UnitySingleNames = BuildUnitySingleNames();

    private static readonly Dictionary<long, Func<ExpressionSyntax>> DoubleNames = BuildDoubleNames();

    private static readonly TypeKey UnityMathfKey = new("", "UnityEngine", "Mathf");

    /// <summary>
    /// 仅当当前会话未挂元数据查询（独立单测）或元数据里确实存在 <c>UnityEngine.Mathf</c> 时才将 π 系浮点常量写回 <c>UnityEngine.Mathf.*</c>，
    /// 避免在纯 .NET / 非 Unity 程序集里凭空引入不存在的 <c>UnityEngine.Mathf</c>（CS0103/CS0246）。
    /// </summary>
    private static bool HasUnityMathf =>
        CSharpCoercion.IsValueType is not { } lookup || lookup(UnityMathfKey) is not null;

    private static Dictionary<int, Func<ExpressionSyntax>> BuildBclSingleNames()
    {
        var names = new Dictionary<int, Func<ExpressionSyntax>>();
        void Add(float value, Func<ExpressionSyntax> syntax) => names.TryAdd(BitConverter.SingleToInt32Bits(value), syntax);
        Add(float.MaxValue, () => Member(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.FloatKeyword)), "MaxValue"));
        Add(float.MinValue, () => Member(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.FloatKeyword)), "MinValue"));
        return names;
    }

    private static Dictionary<int, Func<ExpressionSyntax>> BuildUnitySingleNames()
    {
        const float pi = (float)Math.PI;
        const float deg2Rad = pi * 2f / 360f;
        const float rad2Deg = 1f / deg2Rad;
        var names = new Dictionary<int, Func<ExpressionSyntax>>();
        void Add(float value, Func<ExpressionSyntax> syntax) => names.TryAdd(BitConverter.SingleToInt32Bits(value), syntax);
        foreach (var sign in new[] { 1f, -1f })
        {
            Add(sign * pi, () => Signed(sign, Member(SyntaxFactory.ParseName("UnityEngine.Mathf"), "PI")));
            Add(sign * deg2Rad, () => Signed(sign, Member(SyntaxFactory.ParseName("UnityEngine.Mathf"), "Deg2Rad")));
            Add(sign * rad2Deg, () => Signed(sign, Member(SyntaxFactory.ParseName("UnityEngine.Mathf"), "Rad2Deg")));
            Add(pi * (sign * 2f), () => Times(Member(SyntaxFactory.ParseName("UnityEngine.Mathf"), "PI"), Float(sign * 2f)));
            Add(pi * (sign * 0.5f), () => Times(Member(SyntaxFactory.ParseName("UnityEngine.Mathf"), "PI"), Float(sign * 0.5f)));
        }

        return names;
    }

    private static Dictionary<long, Func<ExpressionSyntax>> BuildDoubleNames()
    {
        var names = new Dictionary<long, Func<ExpressionSyntax>>();
        void Add(double value, Func<ExpressionSyntax> syntax) => names.TryAdd(BitConverter.DoubleToInt64Bits(value), syntax);
        Add(double.MaxValue, () => Member(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.DoubleKeyword)), "MaxValue"));
        Add(double.MinValue, () => Member(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.DoubleKeyword)), "MinValue"));
        foreach (var sign in new[] { 1.0, -1.0 })
        {
            Add(sign * Math.PI, () => Signed(sign, Member(SyntaxFactory.ParseName("System.Math"), "PI")));
            Add(sign * Math.E, () => Signed(sign, Member(SyntaxFactory.ParseName("System.Math"), "E")));
            Add(Math.PI * (sign * 2.0), () => Times(Member(SyntaxFactory.ParseName("System.Math"), "PI"), Double(sign * 2.0)));
            Add(Math.PI * (sign * 0.5), () => Times(Member(SyntaxFactory.ParseName("System.Math"), "PI"), Double(sign * 0.5)));
        }

        return names;
    }

    /// <summary><c>int.MaxValue</c> / <c>MinValue</c>、<c>uint.MaxValue</c>、<c>long.MaxValue</c> / <c>MinValue</c>、<c>ulong.MaxValue</c>（按写出来的类型认）。</summary>
    private static ExpressionSyntax? WellKnownInteger(long value, int width, bool signed)
    {
        var keyword = (width, signed) switch
        {
            (32, true) => SyntaxKind.IntKeyword,
            (32, false) => SyntaxKind.UIntKeyword,
            (64, true) => SyntaxKind.LongKeyword,
            _ => SyntaxKind.ULongKeyword
        };
        var member = (width, signed, value) switch
        {
            (32, true, int.MaxValue) or (32, false, uint.MaxValue) or (64, true, long.MaxValue) or (64, false, -1L) => "MaxValue",
            (32, true, int.MinValue) or (64, true, long.MinValue) => "MinValue",
            _ => null
        };
        return member is null ? null : Member(SyntaxFactory.PredefinedType(SyntaxFactory.Token(keyword)), member);
    }

    private static MemberAccessExpressionSyntax Member(ExpressionSyntax type, string name) =>
        SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, type, SyntaxFactory.IdentifierName(name));

    private static ExpressionSyntax Signed(double sign, ExpressionSyntax value) =>
        sign < 0 ? SyntaxFactory.PrefixUnaryExpression(SyntaxKind.UnaryMinusExpression, value) : value;

    private static ExpressionSyntax Times(ExpressionSyntax left, ExpressionSyntax right) =>
        SyntaxFactory.BinaryExpression(SyntaxKind.MultiplyExpression, left, right);

    /// <summary>
    /// <c>double</c> 字面量得看出来是浮点：整数值往round-trip 文本里写出来是 <c>2</c>，
    /// 那在 C# 里是个 <c>int</c>，参与运算的提升规则都变了，写成 <c>2.0</c> 才是原意。
    /// </summary>
    private static string DoubleText(double value)
    {
        var text = value.ToString("R", CultureInfo.InvariantCulture);
        return text.AsSpan().IndexOfAny('.', 'e', 'E') >= 0 ? text : text + ".0";
    }

    private static ExpressionSyntax UnknownBits(ulong value, TypeConstraint type)
    {
        var rendered = CSharpTypeRenderer.RenderName(type);
        if (rendered == "void")
        {
            rendered = "object";
        }

        return SyntaxFactory.ParseExpression(
            $"Il2CppIntrinsics.Unknown<{rendered}>(\"非零托管位模式\", 0x{value:X}UL)");
    }
}
