using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把一个已发射的表达式接到目标类型上。赋值两端与"实参对形参"是同一个问题：SSA 把值定成
/// <c>object</c>、另一端却已收敛到具体托管类型是常态，C# 不接受这种隐式转换。
/// </summary>
internal sealed record CSharpCoercionHooks(
    Func<TypeKey, TypeKey, bool?>? TypeHierarchy = null,
    Func<IReadOnlyList<TypeKey>, TypeKey?>? CommonSupertype = null,
    Func<TypeKey, bool>? IsEnumType = null,
    Func<TypeKey, bool?>? IsValueType = null,
    Func<FieldKey, TypeConstraint?>? FieldType = null,
    Func<TypeKey, (string Name, TypeConstraint Type)?>? SoleField = null,
    Func<TypeKey, string, bool>? IsSoleFieldPublic = null,
    Func<TypeKey, string, bool>? IsSoleFieldWritable = null,
    Func<TypeKey, bool>? HasUserNumericConversion = null,
    Func<TypeKey, TypeConstraint, (string Name, TypeConstraint Type)?>? MatchingUnionField = null,
    Func<MethodKey, TypeConstraint?>? ReturnType = null)
{
    public static CSharpCoercionHooks Empty { get; } = new();
}

internal static class CSharpCoercion
{
    private static readonly AsyncLocal<CSharpCoercionHooks?> s_hooks = new();

    private static CSharpCoercionHooks Current => s_hooks.Value ?? CSharpCoercionHooks.Empty;

    internal static IDisposable EnterScope(CSharpCoercionHooks hooks)
    {
        var previous = s_hooks.Value;
        s_hooks.Value = hooks;
        return new ScopeRestore(previous);
    }

    private sealed class ScopeRestore(CSharpCoercionHooks? previous) : IDisposable
    {
        public void Dispose() => s_hooks.Value = previous;
    }

    /// <summary>
    /// 类型继承关系的查询（<c>(from, to) =&gt; from 能否赋给 to</c>；说不清返回 null），由发射会话按 metadata 装上。
    /// 改为 <see cref="AsyncLocal{T}"/> 隔离，支持并发按类型导出且避免工作线程钩子为空或跨会话污染。
    /// </summary>
    internal static Func<TypeKey, TypeKey, bool?>? TypeHierarchy
    {
        get => Current.TypeHierarchy;
        set => s_hooks.Value = Current with { TypeHierarchy = value };
    }

    internal static Func<IReadOnlyList<TypeKey>, TypeKey?>? CommonSupertype
    {
        get => Current.CommonSupertype;
        set => s_hooks.Value = Current with { CommonSupertype = value };
    }

    internal static Func<TypeKey, bool>? IsEnumType
    {
        get => Current.IsEnumType;
        set => s_hooks.Value = Current with { IsEnumType = value };
    }

    internal static Func<TypeKey, bool?>? IsValueType
    {
        get => Current.IsValueType;
        set => s_hooks.Value = Current with { IsValueType = value };
    }

    internal static Func<FieldKey, TypeConstraint?>? FieldType
    {
        get => Current.FieldType;
        set => s_hooks.Value = Current with { FieldType = value };
    }

    internal static Func<TypeKey, (string Name, TypeConstraint Type)?>? SoleField
    {
        get => Current.SoleField;
        set => s_hooks.Value = Current with { SoleField = value };
    }

    internal static Func<TypeKey, string, bool>? IsSoleFieldPublic
    {
        get => Current.IsSoleFieldPublic;
        set => s_hooks.Value = Current with { IsSoleFieldPublic = value };
    }

    internal static Func<TypeKey, string, bool>? IsSoleFieldWritable
    {
        get => Current.IsSoleFieldWritable;
        set => s_hooks.Value = Current with { IsSoleFieldWritable = value };
    }

    internal static Func<TypeKey, bool>? HasUserNumericConversion
    {
        get => Current.HasUserNumericConversion;
        set => s_hooks.Value = Current with { HasUserNumericConversion = value };
    }

    internal static Func<TypeKey, TypeConstraint, (string Name, TypeConstraint Type)?>? MatchingUnionField
    {
        get => Current.MatchingUnionField;
        set => s_hooks.Value = Current with { MatchingUnionField = value };
    }

    internal static Func<MethodKey, TypeConstraint?>? ReturnType
    {
        get => Current.ReturnType;
        set => s_hooks.Value = Current with { ReturnType = value };
    }

    /// <summary>
    /// 只在 C# 确实允许强制转换时才补：数值之间、引用之间、以及从 <c>object</c> 下行。
    /// 数值与引用互转在 C# 里根本不合法，补了只会把一个错误换成另一个，那类走显式重解释。
    /// </summary>
    public static ExpressionSyntax Apply(
        ExpressionSyntax expression,
        TypeConstraint source,
        TypeConstraint target)
    {
        var to = CSharpTypeRenderer.RenderName(target);
        var from = CSharpTypeRenderer.RenderName(source);
        // C# 按引用返回属性/方法及 AAPCS64 >16B 间接传值形参在 IR 中带 ManagedByRef(T)，
        // 在右值位置上它本身即是 T，无需包成 FromPointer<T>((long)expr)。
        if (source is TypeConstraint.ManagedByRef { Type: { } referent }
            && (target is TypeConstraint.ManagedValue { Type: var targetValue } && TypeKey.SameDefinition(referent, targetValue)
                || target is TypeConstraint.ManagedReference { Type: { } targetRef } && TypeKey.SameDefinition(referent, targetRef)))
        {
            return expression;
        }

        if ((CSharpTypeRenderer.IsPointer(target) || CSharpTypeRenderer.IsPointer(source)) && to != from)
        {
            return Pointer(expression, source, target, to, from);
        }

        // 被调方不读的实参（LLVM 删了死参，调用前寄存器里什么也没放）留成占位：接到数值 / bool 形参上就是那个类型的零，
        // `(int)default(object)` 运行时反而会抛（Yodo1U3dBannerAdSize 的 `new …(0, 0, Type.Banner)`）。
        if (expression is DefaultExpressionSyntax && to != from)
        {
            switch (to)
            {
                case "int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte":
                    return SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0));
                case "float":
                    return SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal("0f", 0f));
                case "double":
                    return SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal("0.0", 0d));
                case "bool":
                    return SyntaxFactory.LiteralExpression(SyntaxKind.FalseLiteralExpression);
                case "char":
                    return SyntaxFactory.LiteralExpression(SyntaxKind.CharacterLiteralExpression, SyntaxFactory.Literal('\0'));
            }
        }

        // 清零接到别的值类型上还是清零：共享代码按占位定型的 default(Int32Enum?) 接到 NavMeshPathStatus? 形参上，转一层既多余也编不过。
        if (expression is DefaultExpressionSyntax
            && to != from
            && target is TypeConstraint.ManagedValue { Type: { Name.Length: > 0, Namespace: not "System" } or { Name: "Nullable`1" } })
        {
            return SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(target));
        }

        // 丢失值的占位按 object 定型：接到引用上就是 null（<c>UpdateView(null)</c>，不写 <c>(BaseEvent)(default(object))</c>）。类型形参上可能是值类型，照旧。
        if (expression is DefaultExpressionSyntax
            && from == "object"
            && target is TypeConstraint.ManagedReference { Type: { } reference }
            && !IsUnboundTypeParameter(reference)
            && IsValueType?.Invoke(reference) != true)
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
        }

        // null / 0 接到类型形参上：T 可能是值类型，C# 只认 default(T)（CS0403），类形参上也写得通。
        if ((target is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } referenceParameter } && IsUnboundTypeParameter(referenceParameter)
                || target is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } valueParameter } && IsUnboundTypeParameter(valueParameter))
            && (expression.IsKind(SyntaxKind.NullLiteralExpression) || IsZeroLiteral(expression)))
        {
            return SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(target));
        }

        // null 接到引用上还是 null，转不转都一样。
        if (target is TypeConstraint.ManagedReference && expression.IsKind(SyntaxKind.NullLiteralExpression))
        {
            return expression;
        }

        // 引用返回位上的整数 0 是空指针，不是装箱后的 0（但浮点 0f / 0.0、bool false 以及显式装箱 `(object)0` 绝不是空指针！）。
        if (target is TypeConstraint.ManagedReference
            && IsNumericName(from)
            && from is not ("float" or "double" or "decimal")
            && source is not TypeConstraint.Float
            && source is not TypeConstraint.Integer { Width: 1 }
            && expression is not CastExpressionSyntax { Type: PredefinedTypeSyntax { Keyword.RawKind: (int)SyntaxKind.ObjectKeyword } }
            && IsZeroLiteral(expression))
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
        }

        // 共享代码里按 object 定型的值接到类型形参上：源码里它就是 T（`RaiseHeadChangedEvent(value2, item.Value)`），这里要转一下。
        if (from == "object"
            && (target is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } boundValue } && IsUnboundTypeParameter(boundValue)
                || target is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } boundReference } && IsUnboundTypeParameter(boundReference)))
        {
            return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), expression is IdentifierNameSyntax or MemberAccessExpressionSyntax ? expression : SyntaxFactory.ParenthesizedExpression(expression));
        }

        // 整数 / 浮点接到类型形参上：方法体按实例（KeyedPriorityQueue<uint, object, ulong>）分析，类型外壳上那是 K / P，源码里值本来就是这个类型。
        if ((source is TypeConstraint.Integer or TypeConstraint.Float || IsNumericName(from))
            && (target is TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null } }
                || target is TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } }))
        {
            return expression;
        }

        // 值本来就是类型形参（`(T)Enum.Parse(typeof(T), s)`）：方法体按枚举共享的实例分析，返回位上写着占位，类型外壳上那是 T，再转一层是错的。
        if (source is TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null } }
                or TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } }
            && target is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "SByteEnum" or "Int16Enum" or "Int32Enum" or "Int64Enum" or "ByteEnum" or "UInt16Enum" or "UInt32Enum" or "UInt64Enum" } })
        {
            return expression;
        }

        // 类型形参转不到基元（CS0030）：枚举按底层整数共享的实例把这个值定成了整数，它本来就是 T（`return (T)Enum.Parse(typeof(T), s);`）。
        if (IsNumericName(to)
            && (source is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } valueParameter2 } && IsUnboundTypeParameter(valueParameter2)
                || source is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } referenceParameter2 } && IsUnboundTypeParameter(referenceParameter2)))
        {
            return expression;
        }

        // 共享代码按占位实参写的构造（`new KeyValuePair<object, object>(k, v)`）接到闭合实例上：构造的就是这个实例，泛型实例之间没有转换。
        if (expression is ObjectCreationExpressionSyntax creation
            && target is TypeConstraint.ManagedValue
            && to != from
            && to.IndexOf('<') is > 0 and var open
            && from.StartsWith(to[..(open + 1)], StringComparison.Ordinal))
        {
            return creation.WithType(CSharpTypeRenderer.RenderStorage(target).WithTriviaFrom(creation.Type));
        }

        // 共享实例的 new Nullable<Int32Enum>(x) 写出来只是 x（整数）；接到 E? 上这层整数到枚举要写出来（`return (OGActionType?)2;`）。
        if (from is "SByteEnum?" or "Int16Enum?" or "Int32Enum?" or "Int64Enum?" or "ByteEnum?" or "UInt16Enum?" or "UInt32Enum?" or "UInt64Enum?"
            && to.EndsWith('?')
            && to != from)
        {
            return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), expression is LiteralExpressionSyntax or IdentifierNameSyntax ? expression : SyntaxFactory.ParenthesizedExpression(expression));
        }

        if (to == from
            || to is "object" or "void"
            // 全共享占位就是类型形参（单方法分析按共享实例写签名）：T[] 的元素接上去不用转。
            || to.EndsWith(FullySharedGenericAbi.AnyTypeName, StringComparison.Ordinal)
            || to.EndsWith(FullySharedGenericAbi.StructTypeName, StringComparison.Ordinal)
            || !AreDistinctKnownTypes(source, target)
                && (SameNestedReference(source, target)
                    || SameNestedRenderedNameFor(source, target, from, to))
            || SameGenericDefinition(source, target))
        {
            return expression;
        }

        // 读枚举底层值的 (int)e 又要转回同一个枚举：源码就是 e。
        if (expression.GetAnnotations(CSharpExpressionEmitter.EnumValueAnnotation).FirstOrDefault()?.Data == to
            && expression is CastExpressionSyntax { Expression: var enumValue })
        {
            return enumValue;
        }

        // 目标是没有实参的泛型定义（签名里的 T? / List<T> 没解出 T）：写出来的 Nullable<object> 只是占位，不知道是哪个实例。
        // 只有来源毫无泛型信息（object 下行，DictionaryExtension 的 (Dictionary<object, object>)item.Value）时转过去才和同样按占位
        // 写出来的声明对得上；值接到 T? 上（Voodoo 的 AddIfNotNull<double>(d, "cpm", (Nullable<object>)Cpm)，CS0030）、来源是类型形参
        // 或别的实例（VoodooSauce 的 return GetItems<T>() 曾写成 (List<object>)((object)…)，CS0029）时转到占位上反而编不过，也不是源码，不转。
        if (CSharpTypeRenderer.IsOpenDefinition(target)
            && source is not TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
        {
            return expression;
        }

        // ECMA CHAR 和 uint16 同宽。il2cpp 把 StringBuilder.Append(char)
        // 的形参标成 ushort；再套 (ushort)c 会绑到 Append(ushort)，源码是 char。
        // 注意 char -> short 在 C# 中不是隐式转换（CS0266），仅对无符号 16 位 ushort 省略转换。
        if (source is TypeConstraint.Integer { IsCharacter: true }
            && target is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned, IsCharacter: false })
        {
            return expression;
        }

        // T → T? 是 C# 隐式转换。il2cpp 把赋值收成 new Nullable<T>(x)，
        // 类型名对齐成 T? 之后不应再套 (T?)((object)x)。
        if (to.EndsWith('?') && to[..^1] == from)
        {
            return expression;
        }

        // 任意枚举接到 System.Enum：隐式装箱。源码写 `Enum x = Foo.Bar`，
        // 不要套 (Enum)((object)Foo.Bar)。
        if (IsSystemEnum(target) && source is TypeConstraint.Enum)
        {
            return expression;
        }

        if (TryTypeof(expression) is { } typeOf
            && (IsSystemTypeName(to) || IsRuntimeTypeHandleName(to)))
        {
            return typeOf;
        }

        var wrapped = Wrap(expression);

        // lambda 传给委托形参时不必写转换：C# 会从形参类型推断委托，连 lambda 的形参类型一起
        // 推。硬写一层 `(Comparison<object>)` 反而把形参钉死在共享泛型的 object 上，体内的
        // `p.Field` 就编不过了。lambda 本来也只能出现在委托上下文里，没有别的合法目标。
        if (IsLambda(wrapped))
        {
            return wrapped;
        }

        // 从 object 出发到任何类型都有合法写法：值类型是拆箱，引用类型是下行转换。
        // 这条必须排在数值/引用的分流之前，否则 object→int 这类会被误判成不可转换。
        //
        // SSA 把无关类型并成 Conflict 时 RenderName 也是 object。字面量 0 接到
        // 非 System 值类型上是 default(T)（Vector3.zero 的机器码就是清寄存器），
        // 接到引用上是 null；不要写成 (Point)0UL 那种编不过的拆箱。
        if (from == "object")
        {
            if (IsZeroLiteral(expression))
            {
                if (target is TypeConstraint.ManagedValue { Type.Namespace: not "System" })
                {
                    return SyntaxFactory.DefaultExpression(
                        CSharpTypeRenderer.RenderStorage(target));
                }

                if (target is TypeConstraint.ManagedReference)
                {
                    return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
                }

                if (TryNumericZero(target) is { } zero)
                {
                    return zero;
                }
            }

            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                wrapped);
        }

        // il2cpp 的 bool 就是 0/1 字节，整数与它之间不是强制转换而是真值判断；
        // C# 也不允许 (bool) 一个整数。
        if (to == "bool" && IsNumericName(from))
        {
            if (TryConditionFromBits(expression) is { } condition)
            {
                return condition;
            }

            // `(a == 0 || a == 5)` 写出来已经是 bool。语义类型还停在整数上时
            // 再套 `!= 0`，返回值就多一层。
            if (IsBooleanSyntax(expression))
            {
                return Unwrap(expression);
            }

            if (IsIntegerLiteral(expression, 0) || IsZeroLiteral(expression))
            {
                return SyntaxFactory.LiteralExpression(SyntaxKind.FalseLiteralExpression);
            }

            if (IsIntegerLiteral(expression, 1))
            {
                return SyntaxFactory.LiteralExpression(SyntaxKind.TrueLiteralExpression);
            }

            return SyntaxFactory.BinaryExpression(
                SyntaxKind.NotEqualsExpression,
                wrapped,
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.NumericLiteralExpression,
                    SyntaxFactory.Literal(0)));
        }

        // `c ? 1 : 0` 本身就是 int：接到 int 上不再包 `(int)(…)`。别的数值类型照旧转换（窄类型没有从 int 的隐式转换，
        // long / float 去掉转换会改变重载选择）。
        if (from == "bool" && to == "int")
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.ConditionalExpression(
                    wrapped,
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.NumericLiteralExpression,
                        SyntaxFactory.Literal(1)),
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.NumericLiteralExpression,
                        SyntaxFactory.Literal(0))));
        }

        if (from == "bool" && IsNumericName(to))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.ConditionalExpression(
                        wrapped,
                        SyntaxFactory.LiteralExpression(
                            SyntaxKind.NumericLiteralExpression,
                            SyntaxFactory.Literal(1)),
                        SyntaxFactory.LiteralExpression(
                            SyntaxKind.NumericLiteralExpression,
                            SyntaxFactory.Literal(0)))));
        }

        // bool → 枚举：cset 的 0/1 接到枚举上，源码是 (E)(cond ? 1 : 0)，不是指针重解释。
        if (from == "bool" && IsEnumConstraint(target))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.ConditionalExpression(
                        wrapped,
                        SyntaxFactory.LiteralExpression(
                            SyntaxKind.NumericLiteralExpression,
                            SyntaxFactory.Literal(1)),
                        SyntaxFactory.LiteralExpression(
                            SyntaxKind.NumericLiteralExpression,
                            SyntaxFactory.Literal(0)))));
        }

        // 枚举 → bool：真值测试就是不等于 0（字面量 0 能隐式转成任何枚举）。
        if (to == "bool" && IsEnumConstraint(source))
        {
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.NotEqualsExpression,
                SyntaxFactory.ParenthesizedExpression(wrapped),
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.NumericLiteralExpression,
                    SyntaxFactory.Literal(0)));
        }

        // 托管引用的真值测试：机器码测的是"这个指针非零"，il2cpp 的 null 引用就是零指针，
        // 所以它恰好是 C# 的 `x != null`。
        if (to == "bool" && source is TypeConstraint.ManagedReference)
        {
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.NotEqualsExpression,
                wrapped,
                SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
        }

        // 剩下的 bool 一侧对的是引用：φ 归并把某条路上的引用和另一条路上的 0/1 合到同一个
        // 局部上了。C# 里这两者之间没有任何转换写法，而机器码测的就是"这个指针非零"——
        // 按指针写出来既编得过，也没有假装类型已经恢复。
        if (to == "bool")
        {
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.NotEqualsExpression,
                ToPointer(wrapped),
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.NumericLiteralExpression,
                    SyntaxFactory.Literal(0)));
        }

        if (from == "bool")
        {
            // SSA 把 bool / op_Implicit 并进值类型局部之后，FromPointer 会把
            // `arr[i]` 收成 `FromPointer<T>((long)flag ? 1L : 0L)`。
            if (target is TypeConstraint.ManagedValue { Type.Namespace: not "System" })
            {
                return wrapped;
            }

            return FromPointer(
                target,
                SyntaxFactory.ConditionalExpression(
                    wrapped,
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.NumericLiteralExpression,
                        SyntaxFactory.Literal(1L)),
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.NumericLiteralExpression,
                        SyntaxFactory.Literal(0L))));
        }

        // 只有一个公开字段的值类型接到数值上：寄存器里就是那个字段。
        // 若该结构体声明了用户自定义转换运算符（op_Implicit/op_Explicit，如定点数 Fixed16），绝不绕过转换直接读裸字段！
        if (IsNumericName(to)
            && source is TypeConstraint.ManagedValue { Type: var single }
            && HasUserNumericConversion?.Invoke(single) != true
            && SoleField?.Invoke(single) is var (soleName, soleType)
            && (IsSoleFieldPublic is null || IsSoleFieldPublic(single, soleName))
            && IsNumericName(CSharpTypeRenderer.RenderName(soleType)))
        {
            var read = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                wrapped,
                SyntaxFactory.IdentifierName(soleName));
            return Apply(read, soleType, target);
        }

        // 带隐式转换的值类型接到数值上：源码是 `energy < 5f` / `(float)energy`，
        // 走 ToPointer 会把一次合法转换写成指针重解释。
        if (IsNumericName(to)
            && source is TypeConstraint.ManagedValue { Type.Namespace: not "System" })
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                wrapped);
        }

        // 枚举在机器层是整数，接到枚举定型上就是一次强制转换，不是指针重解释。
        // 0 更不是 null：`interpolation = null` 对 RigidbodyInterpolation 根本编不过。
        // C++ 把枚举写成类型名时形参是 ManagedValue，仍按枚举收。
        if (IsNumericName(from) && IsEnumConstraint(target))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                wrapped);
        }

        // 反过来：连续枚举 switch 会收成 `(int)e - first`。C# 不允许 `e - 63`，
        // 走 ToPointer 会把一次合法的底层值运算写成指针重解释。
        if (IsEnumConstraint(source) && IsNumericName(to))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                wrapped);
        }

        // 其它值类型同样不能是 null。零写成 default，非零仍标成 FromPointer——
        // 那是还没恢复成字段/运算的栈上 struct，假装 (T)整数 会编不过。
        // System 基元（Single/Int32）走后面的数值转换，不要收成 default/FromPointer。
        //
        // 32 位及以下的整数 / bool / Length / 三元选择是计数，不是指针。
        // SSA 把它们并进 ObscuredInt 一类值类型局部之后，FromPointer 会把
        // `arr[i] ? 1 : 2` 收成 `FromPointer<T>((long)…)`。64 位整数仍可能
        // 是寄存器里的地址，继续走 FromPointer。
        // 数值接到声明了用户转换运算符的值类型上：直接显式转换 `(S)x`，避免绕过转换或对 readonly 字段写出 CS0191。
        if (IsNumericName(from)
            && target is TypeConstraint.ManagedValue { Type: var userConverted }
            && !IsZeroLiteral(expression)
            && HasUserNumericConversion?.Invoke(userConverted) == true)
        {
            return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
        }

        // 数值接到只有一个公开可写字段的值类型上：就是造一颗（readonly 字段不能在对象初始化器赋值，CS0191）。
        if (IsNumericName(from)
            && target is TypeConstraint.ManagedValue { Type: var built }
            && !IsZeroLiteral(expression)
            && HasUserNumericConversion?.Invoke(built) != true
            && SoleField?.Invoke(built) is var (fieldName, fieldType)
            && (IsSoleFieldWritable is not null
                ? IsSoleFieldWritable(built, fieldName)
                : IsSoleFieldPublic is null || IsSoleFieldPublic(built, fieldName))
            && IsNumericName(CSharpTypeRenderer.RenderName(fieldType)))
        {
            return SyntaxFactory.ObjectCreationExpression(CSharpTypeRenderer.RenderStorage(target))
                .WithInitializer(SyntaxFactory.InitializerExpression(
                    SyntaxKind.ObjectInitializerExpression,
                    SyntaxFactory.SingletonSeparatedList<ExpressionSyntax>(SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        SyntaxFactory.IdentifierName(fieldName),
                        Apply(expression, source, fieldType)))));
        }

        // 显式布局联合体（所有实例字段均位于偏移 0，例如 UnityEngine.jvalue）：
        // 若存在唯一同基元类型的公开字段（如 long → j、int → i、float → f），写成 `new S { f = value }`，避免退回 FromPointer。
        // 注意：数组元素（如 `jvalue[][0]`）在 IR 中偶见带 ManagedReference 约束，MatchingUnionField 本身会严格核验 IsValueType。
        TypeKey? candidateUnionType = target switch
        {
            TypeConstraint.ManagedValue { Type: var t } => t,
            TypeConstraint.ManagedReference { Type: { } t } => t,
            _ => null,
        };
        if (IsNumericName(from)
            && candidateUnionType is { } unionType
            && !IsZeroLiteral(expression)
            && MatchingUnionField?.Invoke(unionType, source) is var (unionField, unionFieldType))
        {
            return SyntaxFactory.ObjectCreationExpression(CSharpTypeRenderer.RenderStorage(target))
                .WithInitializer(SyntaxFactory.InitializerExpression(
                    SyntaxKind.ObjectInitializerExpression,
                    SyntaxFactory.SingletonSeparatedList<ExpressionSyntax>(SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        SyntaxFactory.IdentifierName(unionField),
                        Apply(expression, source, unionFieldType)))));
        }

        if (IsNumericName(from)
            && target is TypeConstraint.ManagedValue { Type.Namespace: not "System" })
        {
            if (IsKnownIntegerValue(expression, source))
            {
                return wrapped;
            }

            return IsZeroLiteral(expression)
                ? SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(target))
                : FromPointer(target, wrapped);
        }

        // Nullable<T> 与其底层类型 T / 数值类型 / 枚举 / 另一个 Nullable<U> 之间的隐式提升与显式转换
        // （绝不能让 `int? -> long?`、`MyEnum? -> int?` 落到底部绕 `(U?)(object)expr`，那会在运行时必抛 InvalidCastException！）。
        if (from.EndsWith('?') && to.EndsWith('?'))
        {
            var innerFrom = from[..^1];
            var innerTo = to[..^1];
            var fromNumeric = IsNumericName(innerFrom);
            var toNumeric = IsNumericName(innerTo);
            if ((fromNumeric || IsNullableEnum(source)) && (toNumeric || IsNullableEnum(target)))
            {
                if (fromNumeric && toNumeric && IsImplicitNumeric(innerFrom, innerTo))
                {
                    return expression;
                }

                return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
            }
        }

        if (to.EndsWith('?') && !from.EndsWith('?'))
        {
            var innerTo = to[..^1];
            if (from == innerTo || (IsNumericName(from) && IsNumericName(innerTo) && IsImplicitNumeric(from, innerTo)))
            {
                return expression;
            }

            if ((IsNumericName(from) || IsEnumConstraint(source))
                && (IsNumericName(innerTo) || IsNullableEnum(target)))
            {
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
            }
        }

        if (from.EndsWith('?') && !to.EndsWith('?'))
        {
            var innerFrom = from[..^1];
            if (to == innerFrom
                || ((IsNumericName(innerFrom) || IsNullableEnum(source))
                    && (IsNumericName(to) || IsEnumConstraint(target))))
            {
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
            }
        }

        if (IsNumericName(from) != IsNumericName(to))
        {
            if (IsNumericName(from))
            {
                // il2cpp 的引用就是一枚 64 位指针，常量整数 0 指针即 C# 的 null（浮点 0f/0.0 绝不是空指针）。
                if (IsZeroLiteral(expression)
                    && from is not ("float" or "double" or "decimal")
                    && source is not TypeConstraint.Float)
                {
                    return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
                }

                if ((IsKnownIntegerValue(expression, source) && CanReceiveIntegerDirectly(target))
                    || IsBoxableFloatToReference(source, target))
                {
                    return wrapped;
                }

                // 其余数值→引用没有合法写法：用显式重解释函数标出，比 (T)(object)someLong
                // 那种装箱假象诚实——那种写法编得过、一跑就炸，还会让人以为类型已经恢复。
                return FromPointer(target, wrapped);
            }

            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.InvocationExpression(
                            SyntaxFactory.MemberAccessExpression(
                                SyntaxKind.SimpleMemberAccessExpression,
                                SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
                                SyntaxFactory.IdentifierName("ToPointer")))
                        .WithArgumentList(SyntaxFactory.ArgumentList(
                            SyntaxFactory.SingletonSeparatedList(
                                SyntaxFactory.Argument(wrapped))))));
        }

        // C# 允许的隐式数值转换（int→double、float→double…）。il2cpp 的
        // float_convert / 赋值定型会再套一层 (double)，源码里没有。
        // 变窄或有符号变化（uint→int、long→int）仍要显式转换。
        if (IsNumericName(from) && IsNumericName(to) && IsImplicitNumeric(from, to))
        {
            return expression;
        }

        // 整数 0 接到 float：源码是 `float x = 0` / `return 0f`，不要写成 `(float)0UL`。
        if (IsNumericName(from) && IsZeroLiteral(expression) && TryNumericZero(target) is { } typedZero)
        {
            return typedZero;
        }

        // Unity 没有 Vector2→Vector3 的强制转换。源码写的是补 z=0 的构造。
        if (TryUnityVectorWiden(expression, source, target) is { } widened)
        {
            return widened;
        }

        // 结构体方法里的 this（IR 按「指向这颗值」定成引用视图）接到同一个结构体定义的值上：C# 里 this 就是那颗值，不用转。
        // 绕 object 是装箱再拆回同型（`(UniTask<T>)((object)this)`），运行时不错，只是多一次装箱，也不是源码。
        if (expression is ThisExpressionSyntax
            && source is TypeConstraint.ManagedReference { Type: { } thisKey }
            && target is TypeConstraint.ManagedValue { Type: { } valueKey }
            && TypeKey.SameDefinition(thisKey, valueKey))
        {
            return expression;
        }

        // 两个枚举之间是 C# 的显式枚举转换（按底层整数换类型），直接写 `(B)a`。枚举有时定成引用 / 值类型键（按 metadata 认是不是枚举），
        // 落到下面「绕 object」那一支就成了 `(FormatterAssemblyStyle)((object)handling)`：拆箱要求类型完全一致，运行时必抛 InvalidCastException。
        if (IsEnumConstraint(source) && IsEnumConstraint(target))
        {
            return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
        }

        // 值类型之间的转换（更大 HFA 截成更小的那种）是强制转换，不能装箱：
        // <c>(Vector2)((object)vector3)</c> 拆箱会炸，源码也不是这么写的。
        if (source is TypeConstraint.ManagedValue && target is TypeConstraint.ManagedValue)
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                wrapped);
        }

        // null 接到只有一个（引用）字段的值类型上：寄存器里的就是那个字段，为空就是整颗 default（CancellationToken 的 _source 为空，
        // `TrySetCanceled(default(CancellationToken))`）。以前绕 object 写成 `(CancellationToken)((object)null)`，运行时拆箱必抛。
        if (expression is LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NullLiteralExpression }
            && target is TypeConstraint.ManagedValue { Type: var nulled }
            && SoleField?.Invoke(nulled) is var (_, nulledField)
            && nulledField is TypeConstraint.ManagedReference)
        {
            return SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(target));
        }

        // this 接到基类或自身实现的接口上是 C# 的隐式引用转换，源码里就写 this。
        // 但若元数据明确显示 `fromKey` 不可赋给 `toKey`（例如基类方法里向下转型 `(Derived)this`），
        // 绝不可吞掉转型！互不相关的两个局部仍然必须绕 object，见 UnrelatedReferenceTypesGoThroughObject。
        if (expression is ThisExpressionSyntax
            && target is TypeConstraint.ManagedReference { Type: var thisTargetKey })
        {
            var isKnownNonUpcast = source is TypeConstraint.ManagedReference { Type: { } thisSourceKey }
                && thisTargetKey is { } targetRefKey
                && TypeHierarchy is { } thisHierarchy
                && !IsUnboundTypeParameter(thisSourceKey)
                && !IsUnboundTypeParameter(targetRefKey)
                && thisHierarchy(thisSourceKey, targetRefKey) == false;
            if (!isKnownNonUpcast)
            {
                return expression;
            }
        }

        // 数组到 System.Array、object 和非泛型集合接口是隐式引用转换（`ref T[]` 形参的值视图也是数组）：源码写 `array.CopyTo(newArray, 0)`，
        // 不是 `(Array)((object)newArray)`。数组不在元数据的继承链里，下面查不到。
        if ((source is TypeConstraint.ManagedReference { Type: { } arrayKey } && ManagedArrayType.IsArray(arrayKey)
                || source is TypeConstraint.ManagedValue { Type: { } viewKey } && ManagedArrayType.IsArray(viewKey))
            && target is TypeConstraint.ManagedReference
            {
                Type: { Namespace: "System", Name: "Array" or "Object" } or { Namespace: "System.Collections", Name: "IEnumerable" or "ICollection" or "IList" }
            })
        {
            return expression;
        }

        // 一维数组 S[] 到 IList<S> 及它的基接口（ICollection<S>、IEnumerable<S>、IReadOnlyList<S>、IReadOnlyCollection<S>）同样是隐式引用转换：
        // 源码写 `Enumerable.ToList<T>(array)`，不是 `(IEnumerable<T>)((object)array)`。
        if (IsArrayToItsGenericCollection(source, target))
        {
            return expression;
        }

        // 继承链查得到时：上行是隐式转换，源码不写；下行直接 `(T)x`。
        if (source is TypeConstraint.ManagedReference { Type: { } fromKey }
            && target is TypeConstraint.ManagedReference { Type: { } toKey }
            && TypeHierarchy is { } hierarchy
            && !IsUnboundTypeParameter(fromKey)
            && !IsUnboundTypeParameter(toKey))
        {
            if (hierarchy(fromKey, toKey) == true)
            {
                return expression;
            }

            if (hierarchy(toKey, fromKey) == true)
            {
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
            }
        }

        // 引用之间未必存在直接转换（互不相关的类型、泛型形参都会被拒），绕一次 object
        // 总是合法，语义上也就是一次下行转换。lambda 是例外：它只能直接转成委托类型，
        // 绕 object 之后委托类型就无从推断了。
        if (s_traceObjectCasts && !IsNumericName(to) && !IsLambda(wrapped))
        {
            // IL2CPP_TRACE_OBJECTCAST=1：绕 object 的转换。源是值类型、目标是另一种类型时拆箱 / 转换在运行时必然失败（值类型的装箱只能拆回它自己），
            // 是错值的强信号（多半是首字段 / 整颗、实例代换一类的上游错误被这里兜住了）。
            var text = expression.ToFullString();
            Console.Error.WriteLine($"[objcast] {CastKind(source)}->{CastKind(target)} {from} -> {to} : {(text.Length > 120 ? text[..120] : text)}");
        }

        // 编译期无符号最大值/越界整型常量强转到有符号整型（如 `(int)uint.MaxValue` / `(long)ulong.MaxValue`）在默认编译上下文下触发 CS0221；
        // 直接按补码写回有符号常量（如 `-1`）或 `unchecked((T)...)`，既消除编译错误也更贴近源码（Unity layer mask `-1`）。
        if (IsNumericName(from) && IsNumericName(to) && TryCheckedConstantCast(expression, to) is { } safeCast)
        {
            return safeCast;
        }

        var operand = IsNumericName(to) || IsLambda(wrapped)
            ? wrapped
            : SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    wrapped));
        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.RenderStorage(target),
            operand);
    }

    private static ExpressionSyntax? TryCheckedConstantCast(ExpressionSyntax expression, string targetName)
    {
        var inner = Unwrap(expression);
        if (inner is MemberAccessExpressionSyntax
            {
                Expression: PredefinedTypeSyntax { Keyword.RawKind: var kw },
                Name.Identifier.ValueText: var boundName
            }
            && boundName is "MaxValue" or "MinValue")
        {
            if (boundName == "MaxValue" && kw == (int)SyntaxKind.UIntKeyword && targetName == "int")
            {
                return SyntaxFactory.PrefixUnaryExpression(
                    SyntaxKind.UnaryMinusExpression,
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)));
            }

            if (boundName == "MaxValue" && kw == (int)SyntaxKind.ULongKeyword && targetName == "long")
            {
                return SyntaxFactory.PrefixUnaryExpression(
                    SyntaxKind.UnaryMinusExpression,
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1L)));
            }

            if (targetName is "sbyte" or "byte" or "short" or "ushort" or "char" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint")
            {
                var boundValue = (kw, boundName) switch
                {
                    ((int)SyntaxKind.SByteKeyword, "MinValue") => (decimal)sbyte.MinValue,
                    ((int)SyntaxKind.SByteKeyword, "MaxValue") => (decimal)sbyte.MaxValue,
                    ((int)SyntaxKind.ByteKeyword, "MinValue") => (decimal)byte.MinValue,
                    ((int)SyntaxKind.ByteKeyword, "MaxValue") => (decimal)byte.MaxValue,
                    ((int)SyntaxKind.ShortKeyword, "MinValue") => (decimal)short.MinValue,
                    ((int)SyntaxKind.ShortKeyword, "MaxValue") => (decimal)short.MaxValue,
                    ((int)SyntaxKind.UShortKeyword, "MinValue") => (decimal)ushort.MinValue,
                    ((int)SyntaxKind.UShortKeyword, "MaxValue") => (decimal)ushort.MaxValue,
                    ((int)SyntaxKind.CharKeyword, "MinValue") => (decimal)char.MinValue,
                    ((int)SyntaxKind.CharKeyword, "MaxValue") => (decimal)char.MaxValue,
                    ((int)SyntaxKind.IntKeyword, "MinValue") => (decimal)int.MinValue,
                    ((int)SyntaxKind.IntKeyword, "MaxValue") => (decimal)int.MaxValue,
                    ((int)SyntaxKind.UIntKeyword, "MinValue") => (decimal)uint.MinValue,
                    ((int)SyntaxKind.UIntKeyword, "MaxValue") => (decimal)uint.MaxValue,
                    ((int)SyntaxKind.LongKeyword, "MinValue") => (decimal)long.MinValue,
                    ((int)SyntaxKind.LongKeyword, "MaxValue") => (decimal)long.MaxValue,
                    ((int)SyntaxKind.ULongKeyword, "MinValue") => (decimal)ulong.MinValue,
                    ((int)SyntaxKind.ULongKeyword, "MaxValue") => (decimal)ulong.MaxValue,
                    _ => (decimal?)null
                };
                if (boundValue is { } num && ConstantOverflowsIntegralTarget(num, targetName))
                {
                    return SyntaxFactory.CheckedExpression(
                        SyntaxKind.UncheckedExpression,
                        SyntaxFactory.CastExpression(SyntaxFactory.ParseTypeName(targetName), Wrap(expression)));
                }
            }
        }

        if (TryConstantIntegralDecimal(inner, out var constantValue)
            && ConstantOverflowsIntegralTarget(constantValue, targetName))
        {
            return SyntaxFactory.CheckedExpression(
                SyntaxKind.UncheckedExpression,
                SyntaxFactory.CastExpression(SyntaxFactory.ParseTypeName(targetName), Wrap(expression)));
        }

        return null;
    }

    private static bool TryConstantIntegralDecimal(ExpressionSyntax expression, out decimal value)
    {
        if (expression is LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NumericLiteralExpression, Token.Value: var raw })
        {
            switch (raw)
            {
                case sbyte v: value = v; return true;
                case byte v: value = v; return true;
                case short v: value = v; return true;
                case ushort v: value = v; return true;
                case char v: value = v; return true;
                case int v: value = v; return true;
                case uint v: value = v; return true;
                case long v: value = v; return true;
                case ulong v: value = v; return true;
            }
        }

        if (expression is PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.UnaryMinusExpression, Operand: var operand }
            && TryConstantIntegralDecimal(Unwrap(operand), out var positive))
        {
            value = -positive;
            return true;
        }

        if (expression is PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.BitwiseNotExpression, Operand: var bitOperand }
            && TryConstantIntegralDecimal(Unwrap(bitOperand), out var rawBits))
        {
            if (rawBits is >= long.MinValue and <= long.MaxValue)
            {
                value = ~(long)rawBits;
                return true;
            }
        }

        value = 0m;
        return false;
    }

    private static bool ConstantOverflowsIntegralTarget(decimal value, string targetName) => targetName switch
    {
        "sbyte" => value is < sbyte.MinValue or > sbyte.MaxValue,
        "byte" => value is < byte.MinValue or > byte.MaxValue,
        "short" => value is < short.MinValue or > short.MaxValue,
        "ushort" => value is < ushort.MinValue or > ushort.MaxValue,
        "char" => value is < char.MinValue or > char.MaxValue,
        "int" => value is < int.MinValue or > int.MaxValue,
        "uint" => value is < uint.MinValue or > uint.MaxValue,
        "long" => value is < long.MinValue or > long.MaxValue,
        "ulong" => value is < ulong.MinValue or > ulong.MaxValue,
        "nint" => value is < long.MinValue or > long.MaxValue,
        "nuint" => value is < 0 or > ulong.MaxValue,
        _ => false
    };

    private static readonly bool s_traceObjectCasts = Environment.GetEnvironmentVariable("IL2CPP_TRACE_OBJECTCAST") == "1";

    private static string CastKind(TypeConstraint type) => type switch
    {
        _ when IsEnumConstraint(type) => "enum",
        TypeConstraint.ManagedValue => "value",
        TypeConstraint.ManagedReference { Type: { } key } when IsUnboundTypeParameter(key) => "typeparam",
        TypeConstraint.ManagedReference { Type: { } key } when IsValueType?.Invoke(key) == true => "value",
        TypeConstraint.ManagedReference => "ref",
        TypeConstraint.Integer or TypeConstraint.Float => "scalar",
        _ => "other"
    };

    /// <summary>
    /// 一维数组到以它的元素类型为实参的泛型集合接口（C# 规范：<c>S[]</c> 到 <c>IList&lt;S&gt;</c> 及其基接口有隐式引用转换；
    /// 只读的两个接口同理）。元素类型与接口实参按写出来的类型名比：基元（<c>int</c>）没有类型键，泛型形参（<c>T</c>）没有程序集，两边写法一致就是同一个类型。
    /// 协变到基类元素（<c>string[]</c> 到 <c>IEnumerable&lt;object&gt;</c>）这里不认，照旧走继承链那一段。
    /// </summary>
    private static bool IsArrayToItsGenericCollection(TypeConstraint source, TypeConstraint target)
    {
        if (target is not TypeConstraint.ManagedReference { Type: { Namespace: "System.Collections.Generic" } collection }
            || !ManagedArrayType.IsSingleDimensional(source)
            || !ManagedArrayType.TryElement(source, out var element))
        {
            return false;
        }

        var constructed = collection.IsConstructed || !PrintedGenericTypeKeys.TryParse(collection, out var parsed) ? collection : parsed;
        var name = constructed.Name;
        var tick = name.IndexOf('`', StringComparison.Ordinal);
        if ((tick < 0 ? name : name[..tick]) is not ("IEnumerable" or "ICollection" or "IList" or "IReadOnlyCollection" or "IReadOnlyList")
            || constructed.Arguments is not [var argument])
        {
            return false;
        }

        // 引用共享的方法体里宿主自己的类型形参按 object 分析：`T[] array` 在体里是 `object[]`，而被调签名按实例闭合之后写的是 `IEnumerable<T>`。
        // 两边是同一个 T（体里的 object[] 若真是 object[]，源码交给 IEnumerable<T> 之前必有显式转换，那次转换会留在机器码里）。
        if (IsUnboundTypeParameter(argument)
            && element is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
        {
            return true;
        }

        return CSharpTypeRenderer.RenderStorage(element).ToString()
            == CSharpTypeRenderer.RenderStorage(ManagedArrayType.ConstraintOf(argument, target.Evidence)).ToString();
    }

    /// <summary>
    /// 同一个泛型定义的两种写法（方法体按实例 <c>Node&lt;uint, object&gt;</c> 分析，类型外壳上是 <c>Node&lt;K, V&gt;</c>）：是同一个类型，源码没有这次转换。
    /// 泛型实例之间没有转换关系，写了也编不过。实参都写全的两个实例（<c>List&lt;int&gt;</c> 与 <c>List&lt;string&gt;</c>）不算。
    /// </summary>
    private static bool SameGenericDefinition(TypeConstraint source, TypeConstraint target) =>
        (source, target) switch
        {
            (TypeConstraint.ManagedValue { Type: var left }, TypeConstraint.ManagedValue { Type: var right }) => SameDefinitionWithOpenSide(left, right),
            (TypeConstraint.ManagedReference { Type: { } left }, TypeConstraint.ManagedReference { Type: { } right }) => SameDefinitionWithOpenSide(left, right),
            _ => false
        };

    private static bool SameDefinitionWithOpenSide(TypeKey left, TypeKey right) =>
        TypeKey.SameDefinition(left, right)
        && (left.GenericArguments.IsDefaultOrEmpty || right.GenericArguments.IsDefaultOrEmpty
            || left.GenericArguments.Any(HoldsTypeParameter) || right.GenericArguments.Any(HoldsTypeParameter));

    private static bool HoldsTypeParameter(TypeKey key) =>
        IsUnboundTypeParameter(key) || !key.GenericArguments.IsDefaultOrEmpty && key.GenericArguments.Any(HoldsTypeParameter);

    /// <summary>泛型形参占位（<c>T</c>）没有程序集、没有命名空间、不是构造/嵌套/指针/数组类型，继承链上查不到，也不该按名字硬对。
    /// 若元数据 <see cref="IsValueType"/> 明确认出它是已定义的全局命名空间类型（如 <c>Player</c> / <c>GameManager</c>），绝不误判为类型形参。</summary>
    internal static bool IsUnboundTypeParameter(TypeKey key) =>
        string.IsNullOrEmpty(key.Assembly)
        && string.IsNullOrEmpty(key.Namespace)
        && !string.IsNullOrEmpty(key.Name)
        && key.Arguments.IsDefaultOrEmpty
        && key.Name.IndexOfAny(['.', '+', '/', '[', '*', '`', '<']) < 0
        && IsValueType?.Invoke(key) is null;

    /// <summary>
    /// 类型形参 T（或完全共享实例的占位类型）的零值接到别的引用类型上：T → object 是装箱，值类型 T 的零装箱后是个对象，不是 null。
    /// 「零值按被赋的一侧定型」只在不换表示时成立，这里不成立（bdg BattleUtil.ParseExtra&lt;T&gt; 循环找不到时的 <c>return default(T);</c>
    /// 曾写成 <c>return null;</c>）。
    /// </summary>
    internal static bool BoxesTypeParameterZero(TypeConstraint zero, TypeConstraint target) =>
        (zero switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: { } key } => key,
            _ => (TypeKey?)null
        }) is { } own
        && (IsUnboundTypeParameter(own) || own.Name == FullySharedGenericAbi.AnyTypeName)
        && target is TypeConstraint.ManagedReference { Type: { } reference }
        && reference != own;

    /// <summary>
    /// 元数据里确实是值类型（不是 Nullable）的零值接到 <c>object</c> / <c>ValueType</c> 上：同样是装箱，装出来的是一个对象，不是 null
    /// （<c>var m = new Module(); return m;</c>，返回类型是 object——g3 firstpass ES3Type_XxxModule.Read&lt;T&gt; 曾写成 <c>return null;</c>）。
    /// Nullable 的零值装箱就是 null，照旧按目标写。目标是别的类时值类型根本接不上去，那是零值的类型定错了，也照旧。
    /// </summary>
    internal static bool BoxesValueTypeZero(TypeConstraint zero, TypeConstraint target) =>
        zero is TypeConstraint.ManagedValue { Type: { } own }
        && IsValueType?.Invoke(own) == true
        && !CSharpTypeRenderer.IsNullable(own)
        && target is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" or "ValueType" } };

    /// <summary>
    /// lambda 与方法组只能直接转成委托类型。<c>(Comparison&lt;T&gt;)((a, b) =&gt; …)</c> 合法，
    /// 而 <c>(Comparison&lt;T&gt;)((object)((a, b) =&gt; …))</c> 编不过——委托类型无从推断。
    /// </summary>
    private static bool IsLambda(ExpressionSyntax expression) => expression switch
    {
        LambdaExpressionSyntax => true,
        ParenthesizedExpressionSyntax parenthesized => IsLambda(parenthesized.Expression),
        _ => false
    };

    /// <summary>
    /// metadata 里嵌套类型常只有叶子名（<c>BuyCallBack</c>，Namespace 空），
    /// 另一处写成 <c>MenuBuyPopup.BuyCallBack</c>。那是同一个类型，不是
    /// 互不相关的两个引用。框架类型（<c>Object</c> / <c>Exception</c>）不靠短名合并。
    /// </summary>
    internal static bool SameNestedReference(TypeConstraint source, TypeConstraint target)
    {
        if (source is not TypeConstraint.ManagedReference { Type: { } from }
            || target is not TypeConstraint.ManagedReference { Type: { } to })
        {
            return false;
        }

        return SameNestedType(from, to);
    }

    private static bool AreDistinctKnownTypes(TypeConstraint source, TypeConstraint target)
    {
        if (source is not TypeConstraint.ManagedReference { Type: { } fromKey }
            || target is not TypeConstraint.ManagedReference { Type: { } toKey }
            || IsUnboundTypeParameter(fromKey)
            || IsUnboundTypeParameter(toKey))
        {
            return false;
        }

        if (!AssembliesCompatible(fromKey, toKey))
        {
            return true;
        }

        return TypeHierarchy is { } hierarchy
            && hierarchy(fromKey, toKey) == false
            && hierarchy(toKey, fromKey) == false;
    }

    private static bool SameNestedRenderedNameFor(
        TypeConstraint source,
        TypeConstraint target,
        string left,
        string right)
    {
        if (!SameNestedRenderedName(left, right))
        {
            return false;
        }

        // 两个不同的非空命名空间（如 Game.AI.State 与 AI.State）绝非同一嵌套类型。
        if (source is TypeConstraint.ManagedReference { Type: { } fromKey }
            && target is TypeConstraint.ManagedReference { Type: { } toKey }
            && !string.IsNullOrEmpty(fromKey.Namespace)
            && !string.IsNullOrEmpty(toKey.Namespace)
            && !string.Equals(fromKey.Namespace, toKey.Namespace, StringComparison.Ordinal))
        {
            return false;
        }

        return true;
    }

    private static bool IsNullableEnum(TypeConstraint constraint)
    {
        var key = constraint switch
        {
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.ManagedReference { Type: { } r } => r,
            _ => (TypeKey?)null
        };
        return key is { } nullable
            && CSharpTypeRenderer.IsNullable(nullable)
            && nullable.Arguments is [var inner]
            && IsEnumType?.Invoke(inner) == true;
    }

    private static bool CanReceiveIntegerDirectly(TypeConstraint target)
    {
        if (target is not TypeConstraint.ManagedReference { Type: { } key })
        {
            return true;
        }

        if (key.Namespace == "System")
        {
            var tick = key.Name.IndexOf('`', StringComparison.Ordinal);
            var stem = tick >= 0 ? key.Name[..tick] : key.Name;
            if (stem is "Object" or "ValueType" or "IComparable" or "IFormattable" or "IConvertible" or "IEquatable" or "ISpanFormattable")
            {
                return true;
            }
        }

        return HasUserNumericConversion?.Invoke(key) == true;
    }

    /// <summary>
    /// 渲染名已经是 <c>MenuBuyPopup.BuyCallBack</c> 对 <c>BuyCallBack</c> 时，
    /// TypeKey 的 Namespace/Name 怎么切都算同一嵌套类型。不合并
    /// <c>Object</c> / <c>UnityEngine.Object</c> 这类框架短名。
    /// </summary>
    internal static bool SameNestedRenderedName(string left, string right)
    {
        if (string.IsNullOrEmpty(left)
            || string.IsNullOrEmpty(right)
            || IsFrameworkRenderedName(left)
            || IsFrameworkRenderedName(right))
        {
            return false;
        }

        return left.EndsWith("." + right, StringComparison.Ordinal)
            || right.EndsWith("." + left, StringComparison.Ordinal)
            || left.EndsWith("+" + right, StringComparison.Ordinal)
            || right.EndsWith("+" + left, StringComparison.Ordinal);
    }

    private static bool IsFrameworkRenderedName(string name) =>
        name is "object" or "Object" or "Exception" or "Delegate" or "MulticastDelegate"
            or "Type" or "Enum" or "ValueType" or "Array" or "String" or "string"
        || name.StartsWith("System.", StringComparison.Ordinal)
        || name.StartsWith("UnityEngine.", StringComparison.Ordinal)
        || name.StartsWith("UnityEditor.", StringComparison.Ordinal);

    internal static bool SameNestedType(TypeKey left, TypeKey right)
    {
        if (TypeKey.SameDefinition(left, right))
        {
            return true;
        }

        if (IsFrameworkType(left) || IsFrameworkType(right)
            || !AssembliesCompatible(left, right))
        {
            return false;
        }

        var leftLeaf = LeafName(left);
        var rightLeaf = LeafName(right);
        return leftLeaf.Length > 0
            && string.Equals(leftLeaf, rightLeaf, StringComparison.Ordinal)
            && (IsBareLeaf(left) || IsBareLeaf(right));
    }

    private static bool AssembliesCompatible(TypeKey left, TypeKey right) =>
        string.IsNullOrEmpty(left.Assembly)
        || string.IsNullOrEmpty(right.Assembly)
        || string.Equals(left.Assembly, right.Assembly, StringComparison.Ordinal);

    private static bool IsFrameworkType(TypeKey type) =>
        IsFrameworkNamespace(type.Namespace)
        || IsFrameworkNamespace(ParentName(type));

    private static bool IsFrameworkNamespace(string? ns) =>
        ns is "System" or "UnityEngine" or "UnityEditor"
        || ns is { Length: > 0 }
            && (ns.StartsWith("System.", StringComparison.Ordinal)
                || ns.StartsWith("UnityEngine.", StringComparison.Ordinal)
                || ns.StartsWith("UnityEditor.", StringComparison.Ordinal));

    private static string LeafName(TypeKey type)
    {
        var name = type.Name;
        var plus = name.LastIndexOf('+');
        if (plus >= 0)
        {
            name = name[(plus + 1)..];
        }

        var dot = name.LastIndexOf('.');
        return dot >= 0 ? name[(dot + 1)..] : name;
    }

    private static string ParentName(TypeKey type)
    {
        var name = type.Name;
        var plus = name.LastIndexOf('+');
        var dot = name.LastIndexOf('.');
        var cut = Math.Max(plus, dot);
        return cut > 0 ? name[..cut] : type.Namespace;
    }

    private static bool IsBareLeaf(TypeKey type) =>
        string.IsNullOrEmpty(type.Namespace)
        && type.Name.IndexOf('.') < 0
        && type.Name.IndexOf('+') < 0;

    /// <summary>
    /// 转换的操作数要不要括号。名字、成员访问、调用、字面量这些本来就比强制转换结合得紧，
    /// 套上括号只是噪声——<c>(Object)((object)(x.y))</c> 里三层括号一层都不需要。
    /// </summary>
    private static ExpressionSyntax Wrap(ExpressionSyntax expression) =>
        expression is IdentifierNameSyntax
            or ThisExpressionSyntax
            or MemberAccessExpressionSyntax
            or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax
            or ObjectCreationExpressionSyntax
            or LiteralExpressionSyntax
            or ParenthesizedExpressionSyntax
            or CastExpressionSyntax
            or PredefinedTypeSyntax
            or TypeOfExpressionSyntax
            ? expression
            : SyntaxFactory.ParenthesizedExpression(expression);

    private static TypeOfExpressionSyntax? TryTypeof(ExpressionSyntax expression)
    {
        var inner = Unwrap(expression);
        while (inner is CastExpressionSyntax cast)
        {
            inner = Unwrap(cast.Expression);
        }

        return inner as TypeOfExpressionSyntax;
    }

    private static bool IsSystemTypeName(string name) =>
        name is "Type" or "System.Type";

    private static bool IsRuntimeTypeHandleName(string name) =>
        name is "RuntimeTypeHandle" or "System.RuntimeTypeHandle";

    private static bool IsSystemEnum(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && key.Namespace == "System"
        && key.Name == "Enum";

    /// <summary>
    /// Unity 的 Vector2 接到 Vector3 是 <c>new Vector3(v.x, v.y, 0f)</c>，不是强制转换。
    /// </summary>
    private static ExpressionSyntax? TryUnityVectorWiden(
        ExpressionSyntax expression,
        TypeConstraint source,
        TypeConstraint target)
    {
        if (source is not TypeConstraint.ManagedValue
            {
                Type: { Namespace: "UnityEngine", Name: "Vector2" }
            }
            || target is not TypeConstraint.ManagedValue
            {
                Type: { Namespace: "UnityEngine", Name: "Vector3" }
            })
        {
            return null;
        }

        // 仅当原表达式是无副作用的简单路径（标识符、this、纯成员链、括号或未定义局部占位）时才展开为 new Vector3(v.x, v.y, 0f)；
        // 含调用/下标/复杂表达式时必须发 `(Vector3)expr`（利用 UnityEngine.Vector3 的隐式/显式转换运算符），
        // 杜绝将有副作用的表达式（如 `GetNextPoint()`）重复求值两次！
        if (!IsSafeToDuplicateForVectorWiden(expression))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(target),
                Wrap(expression));
        }

        var receiver = Wrap(expression);
        return SyntaxFactory.ObjectCreationExpression(
                CSharpTypeRenderer.RenderStorage(target))
            .WithArgumentList(SyntaxFactory.ArgumentList(
                SyntaxFactory.SeparatedList(
                    [
                        SyntaxFactory.Argument(
                            SyntaxFactory.MemberAccessExpression(
                                SyntaxKind.SimpleMemberAccessExpression,
                                receiver,
                                SyntaxFactory.IdentifierName("x"))),
                        SyntaxFactory.Argument(
                            SyntaxFactory.MemberAccessExpression(
                                SyntaxKind.SimpleMemberAccessExpression,
                                receiver,
                                SyntaxFactory.IdentifierName("y"))),
                        SyntaxFactory.Argument(CSharpExpressionPrimitives.Numeric("0f"))
                    ])));
    }

    private static bool IsSafeToDuplicateForVectorWiden(ExpressionSyntax expression) => expression switch
    {
        IdentifierNameSyntax or ThisExpressionSyntax => true,
        ParenthesizedExpressionSyntax parenthesized => IsSafeToDuplicateForVectorWiden(parenthesized.Expression),
        InvocationExpressionSyntax
        {
            Expression: MemberAccessExpressionSyntax
            {
                Expression: IdentifierNameSyntax { Identifier.Text: "Il2CppIntrinsics" },
                Name: GenericNameSyntax { Identifier.Text: "Unknown" }
            }
        } => true,
        _ => false
    };

    /// <summary>把一个引用按 64 位指针取出来。</summary>
    private static ExpressionSyntax ToPointer(ExpressionSyntax value) =>
        SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
                    SyntaxFactory.IdentifierName("ToPointer")))
            .WithArgumentList(SyntaxFactory.ArgumentList(
                SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(value))));

    /// <summary>
    /// 一侧是 C# 指针（<c>T*</c>）的转换（ECMA-334 §23.5）：指针与整数之间、两种指针之间只有显式转换；0 / default 接到指针上是 null；
    /// 托管引用接到指针上先取它的地址（<c>ToPointer</c> 给出 long），指针接到引用上按地址重解释。别的都走不通，原样交出去让编译器指出来。
    /// </summary>
    private static ExpressionSyntax Pointer(ExpressionSyntax expression, TypeConstraint source, TypeConstraint target, string to, string from)
    {
        var targetPointer = CSharpTypeRenderer.IsPointer(target);
        if (targetPointer && (IsZeroLiteral(expression) || expression is DefaultExpressionSyntax || expression.IsKind(SyntaxKind.NullLiteralExpression)))
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
        }

        if (to is "nint" or "nuint" && (IsZeroLiteral(expression) || expression is DefaultExpressionSyntax || expression.IsKind(SyntaxKind.NullLiteralExpression)))
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0));
        }

        var wrapped = Wrap(expression);
        if (targetPointer)
        {
            return source is TypeConstraint.ManagedReference or TypeConstraint.Conflict || from == "object"
                ? SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), ToPointer(wrapped))
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), wrapped);
        }

        if (to == "bool")
        {
            return SyntaxFactory.BinaryExpression(SyntaxKind.NotEqualsExpression, wrapped, SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
        }

        if (IsNumericName(to) || to is "nint" or "nuint")
        {
            return SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(target), wrapped);
        }

        return target is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            ? FromPointer(target, wrapped)
            : expression;
    }

    /// <summary>
    /// 把一个 64 位指针重解释成目标类型。
    ///
    /// 形参是 <c>long</c>，而走到这里的源虽然都是数值，却不一定是整数：SIMD lane 取出来的
    /// 值常被定型成 <c>float</c>，那种隐式转不过去。统一补一次显式转换——源已经是整数时它
    /// 只是冗余，是浮点时才救得回编译。
    /// </summary>
    private static ExpressionSyntax FromPointer(TypeConstraint target, ExpressionSyntax value) =>
        SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
                    SyntaxFactory.GenericName("FromPointer")
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(
                            SyntaxFactory.SingletonSeparatedList(
                                CSharpTypeRenderer.RenderStorage(target))))))
            .WithArgumentList(SyntaxFactory.ArgumentList(
                SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Argument(
                        SyntaxFactory.CastExpression(
                            SyntaxFactory.PredefinedType(
                                SyntaxFactory.Token(SyntaxKind.LongKeyword)),
                            value)))));

    /// <summary>
    /// <c>(cond ? 1 : 0)</c> 接到 bool 上就是 <c>cond</c>。发射器在定型还是整数时
    /// 会先写出三元，赋值/返回再转 bool，不收回去就会留下
    /// <c>((x == 15) ? 1 : 0) != 0</c>。
    /// </summary>
    private static bool IsBooleanSyntax(ExpressionSyntax expression)
    {
        var inner = expression is ParenthesizedExpressionSyntax paren
            ? paren.Expression
            : expression;
        return inner switch
        {
            PrefixUnaryExpressionSyntax unary =>
                unary.Kind() == SyntaxKind.LogicalNotExpression,
            BinaryExpressionSyntax binary => binary.Kind() is SyntaxKind.EqualsExpression
                or SyntaxKind.NotEqualsExpression
                or SyntaxKind.LessThanExpression
                or SyntaxKind.GreaterThanExpression
                or SyntaxKind.LessThanOrEqualExpression
                or SyntaxKind.GreaterThanOrEqualExpression
                or SyntaxKind.LogicalAndExpression
                or SyntaxKind.LogicalOrExpression,
            LiteralExpressionSyntax literal => literal.Kind() is SyntaxKind.TrueLiteralExpression
                or SyntaxKind.FalseLiteralExpression,
            IsPatternExpressionSyntax => true,
            _ => false
        };
    }

    private static ExpressionSyntax? TryConditionFromBits(ExpressionSyntax expression)
    {
        var inner = expression is ParenthesizedExpressionSyntax paren
            ? paren.Expression
            : expression;
        return inner is ConditionalExpressionSyntax conditional
            && IsIntegerLiteral(conditional.WhenTrue, 1)
            && IsIntegerLiteral(conditional.WhenFalse, 0)
                ? Unwrap(conditional.Condition)
                : null;
    }

    private static ExpressionSyntax Unwrap(ExpressionSyntax expression) =>
        expression is ParenthesizedExpressionSyntax paren
            ? Unwrap(paren.Expression)
            : expression;

    private static bool IsIntegerLiteral(ExpressionSyntax expression, long expected)
    {
        var inner = expression is ParenthesizedExpressionSyntax paren
            ? paren.Expression
            : expression;
        return inner is LiteralExpressionSyntax { Token.Value: { } value }
            && value switch
            {
                int number => number == expected,
                long number => number == expected,
                uint number => number == expected,
                ulong number => number == (ulong)expected,
                short number => number == expected,
                ushort number => number == expected,
                byte number => number == expected,
                sbyte number => number == expected,
                _ => false
            };
    }

    public static bool IsNumericName(string name) => name is
        "byte" or "sbyte" or "ushort" or "short" or "uint" or "int"
        or "ulong" or "long" or "nint" or "nuint" or "float" or "double" or "decimal" or "char";

    /// <summary>
    /// C# 的隐式数值转换。il2cpp（2020–6000）算完常再 <c>scvtf</c> /
    /// 按目标槽定型，源码只写一次赋值。
    /// </summary>
    public static bool IsImplicitNumeric(string from, string to)
    {
        if (from == to)
        {
            return true;
        }

        return (from, to) switch
        {
            ("sbyte", "short" or "int" or "long" or "float" or "double" or "decimal") => true,
            ("byte", "short" or "ushort" or "int" or "uint" or "long" or "ulong"
                or "float" or "double" or "decimal") => true,
            ("short", "int" or "long" or "float" or "double" or "decimal") => true,
            ("ushort", "int" or "uint" or "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("int", "long" or "float" or "double" or "decimal") => true,
            ("uint", "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("long", "float" or "double" or "decimal") => true,
            ("ulong", "float" or "double" or "decimal") => true,
            ("char", "ushort" or "int" or "uint" or "long" or "ulong"
                or "float" or "double" or "decimal") => true,
            ("float", "double") => true,
            _ => false
        };
    }

    /// <summary>
    /// 已经恢复的计数 / bool，不是某个值类型的地址。SSA 把它们并进
    /// struct 局部之后，FromPointer 会把 <c>array.Length</c> /
    /// <c>flag ? 1 : 0</c> 收成指针重解释。
    /// 64 位整数寄存器仍可能是地址，不算进去。
    /// </summary>
    private static bool IsEnumConstraint(TypeConstraint type) =>
        type is TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type: { } value }
            && IsEnumType?.Invoke(value) == true
        || type is TypeConstraint.ManagedReference { Type: { } reference }
            && IsEnumType?.Invoke(reference) == true;

    /// <summary>
    /// IEEE-754 浮点值（System.Single / System.Double）在 C# 中隐式装箱到 object / ValueType 及其实作的 System 接口
    /// （IComparable / IFormattable / IConvertible / IEquatable / ISpanFormattable），绝非原生内存指针。
    /// </summary>
    private static bool IsBoxableFloatToReference(TypeConstraint source, TypeConstraint target)
    {
        if (source is not TypeConstraint.Float
            || target is not TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: var name } })
        {
            return false;
        }

        var tick = name.IndexOf('`', StringComparison.Ordinal);
        var stem = tick >= 0 ? name[..tick] : name;
        return stem is "Object" or "ValueType" or "IComparable" or "IFormattable" or "IConvertible" or "IEquatable" or "ISpanFormattable";
    }

    private static bool IsKnownIntegerValue(
        ExpressionSyntax expression,
        TypeConstraint source)
    {
        expression = PeelCasts(expression);
        if (IsKnownIntegerMember(expression))
        {
            return true;
        }

        if (source is TypeConstraint.Integer { Width: <= 32 })
        {
            return true;
        }

        if (expression is ConditionalExpressionSyntax)
        {
            return true;
        }

        if (expression is BinaryExpressionSyntax binary
            && binary.OperatorToken.ValueText is "==" or "!=" or "<" or ">" or "<=" or ">=")
        {
            return true;
        }

        return expression is InvocationExpressionSyntax invocation
            && IsIntegerConversionName(invocation);
    }

    private static bool IsKnownIntegerMember(ExpressionSyntax expression)
    {
        expression = PeelCasts(expression);
        return expression is MemberAccessExpressionSyntax member
            && member.Name.Identifier.ValueText is "Length" or "_stringLength";
    }

    private static ExpressionSyntax PeelCasts(ExpressionSyntax expression)
    {
        expression = Unwrap(expression);
        while (expression is CastExpressionSyntax cast)
        {
            expression = Unwrap(cast.Expression);
        }

        return expression;
    }

    private static bool IsIntegerConversionName(InvocationExpressionSyntax invocation)
    {
        var name = invocation.Expression switch
        {
            IdentifierNameSyntax identifier => identifier.Identifier.ValueText,
            MemberAccessExpressionSyntax member => member.Name.Identifier.ValueText,
            _ => null
        };
        return name is "op_Implicit" or "op_Explicit" or "get_Length" or "get_Count";
    }

    /// <summary>目标是数值时，把字面量 0 写成对应宽度的 0 / 0f / 0d。</summary>
    private static ExpressionSyntax? TryNumericZero(TypeConstraint target) => target switch
    {
        TypeConstraint.Float { Width: 32 } => CSharpExpressionPrimitives.Numeric("0f"),
        TypeConstraint.Float => CSharpExpressionPrimitives.Numeric("0d"),
        TypeConstraint.Integer { Width: 1 } => SyntaxFactory.LiteralExpression(
            SyntaxKind.FalseLiteralExpression),
        TypeConstraint.Integer integer when IsNumericName(CSharpTypeRenderer.RenderName(integer)) =>
            SyntaxFactory.LiteralExpression(
                SyntaxKind.NumericLiteralExpression,
                SyntaxFactory.Literal(0)),
        _ => null
    };

    /// <summary>这个表达式是不是整型零（含括号、强制转换、<c>default(long)</c>）。</summary>
    private static bool IsZeroLiteral(ExpressionSyntax expression)
    {
        while (expression is ParenthesizedExpressionSyntax paren)
        {
            expression = paren.Expression;
        }

        if (expression is LiteralExpressionSyntax
            {
                RawKind: (int)SyntaxKind.DefaultLiteralExpression
                    or (int)SyntaxKind.NullLiteralExpression
            })
        {
            return true;
        }

        if (expression is LiteralExpressionSyntax { Token.Value: { } value })
        {
            return value switch
            {
                int number => number == 0,
                long number => number == 0,
                uint number => number == 0,
                ulong number => number == 0,
                short number => number == 0,
                ushort number => number == 0,
                byte number => number == 0,
                sbyte number => number == 0,
                // 按位全零的浮点（`movi d0, #0` 清出来的 +0.0）接到值类型 / 引用上也是清零；-0.0 带符号位，不算。
                float number => BitConverter.SingleToInt32Bits(number) == 0,
                double number => BitConverter.DoubleToInt64Bits(number) == 0,
                _ => false
            };
        }

        if (expression is DefaultExpressionSyntax defaulted)
        {
            return IsNumericName(defaulted.Type.ToString());
        }

        return expression is CastExpressionSyntax cast && IsZeroLiteral(cast.Expression);
    }
}
