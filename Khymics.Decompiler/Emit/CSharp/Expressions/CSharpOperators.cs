using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 运算符方法的还原。C# 的 <c>a + b</c>、<c>x != null</c>、<c>(int)obscured</c> 在 IL 里都是
/// 普通静态调用（<c>op_Addition</c>、<c>op_Inequality</c>、<c>op_Implicit</c>），Unity 代码
/// 里到处都是这三种。照调用写出来是 <c>Vector3.op_Addition(a, b)</c>——编得过，但没人这么写源码。
///
/// 发射端与桩声明端必须用同一套判定：调用点写成 <c>a + b</c> 而桩里只有个名叫
/// <c>op_Addition</c> 的静态方法，就是一条 CS0019。所以判定集中在这里，两边都问它。
/// </summary>
internal static class CSharpOperators
{
    /// <summary>运算符类别：决定发射形状，也决定桩该声明成什么。</summary>
    public enum Kind
    {
        Binary,
        Unary,
        Conversion
    }

    public readonly record struct Operator(Kind Kind, string Token, string MetadataName);

    private static readonly Dictionary<string, string> Binaries = new(StringComparer.Ordinal)
    {
        ["op_Addition"] = "+",
        ["op_CheckedAddition"] = "+",
        ["op_Subtraction"] = "-",
        ["op_CheckedSubtraction"] = "-",
        ["op_Multiply"] = "*",
        ["op_CheckedMultiply"] = "*",
        ["op_Division"] = "/",
        ["op_CheckedDivision"] = "/",
        ["op_Modulus"] = "%",
        ["op_BitwiseAnd"] = "&",
        ["op_BitwiseOr"] = "|",
        ["op_ExclusiveOr"] = "^",
        ["op_LeftShift"] = "<<",
        ["op_RightShift"] = ">>",
        ["op_UnsignedRightShift"] = ">>>",
        ["op_Equality"] = "==",
        ["op_Inequality"] = "!=",
        ["op_LessThan"] = "<",
        ["op_GreaterThan"] = ">",
        ["op_LessThanOrEqual"] = "<=",
        ["op_GreaterThanOrEqual"] = ">="
    };

    private static readonly Dictionary<string, string> Unaries = new(StringComparer.Ordinal)
    {
        ["op_UnaryNegation"] = "-",
        ["op_CheckedUnaryNegation"] = "-",
        ["op_UnaryPlus"] = "+",
        ["op_LogicalNot"] = "!",
        ["op_OnesComplement"] = "~",
        ["op_Increment"] = "++",
        ["op_CheckedIncrement"] = "++",
        ["op_Decrement"] = "--",
        ["op_CheckedDecrement"] = "--",
        ["op_True"] = "true",
        ["op_False"] = "false"
    };

    /// <summary>C# 11 checked 运算符标记（仅外壳声明时需要输出 <c>checked</c> 关键字）。</summary>
    public static bool IsChecked(string metadataName) =>
        metadataName is "op_CheckedAddition" or "op_CheckedSubtraction" or "op_CheckedMultiply"
            or "op_CheckedDivision" or "op_CheckedUnaryNegation" or "op_CheckedIncrement"
            or "op_CheckedDecrement" or "op_CheckedExplicit";

    /// <summary>
    /// C# 对这两个的约束比别的一元运算符严：形参和返回类型都必须是宿主类型（CS0559）。
    /// 别的一元运算符只约束形参，返回什么都合法（<c>operator !</c> 返回 bool 很常见）。
    /// </summary>
    private static bool ProducesOwner(string token) => token is "++" or "--";

    /// <summary>
    /// C# 要求这几组运算符成对声明（CS0216）。桩按对补，缺一半就编不过。
    /// </summary>
    private static readonly Dictionary<string, string> Pairs = new(StringComparer.Ordinal)
    {
        ["=="] = "!=",
        ["!="] = "==",
        ["<"] = ">",
        [">"] = "<",
        ["<="] = ">=",
        [">="] = "<=",
        ["true"] = "false",
        ["false"] = "true"
    };

    public static string? Counterpart(string token) => Pairs.GetValueOrDefault(token);

    /// <summary>
    /// metadata 方法名对应的运算符形状与形参个数（不是运算符名返回 null）。类型外壳按 metadata 声明运算符时问它，
    /// 跟调用点的 <see cref="Classify"/> 用同一张表。
    /// </summary>
    public static (Kind Kind, string Token, int Arity)? Shape(string metadataName) =>
        metadataName is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit"
            ? (Kind.Conversion, metadataName == "op_Implicit" ? "implicit" : "explicit", 1)
            : Binaries.TryGetValue(metadataName, out var binary)
                ? (Kind.Binary, binary, 2)
                : Unaries.TryGetValue(metadataName, out var unary)
                    ? (Kind.Unary, unary, 1)
                    : null;

    /// <summary><c>++</c> / <c>--</c> 的返回类型必须是宿主类型（CS0559）。</summary>
    public static bool MustProduceOwner(string token) => ProducesOwner(token);

    /// <summary>
    /// 相等运算符里另一侧是 <c>null</c> 时，返回非 null 的那一侧。这一形状不需要用户定义
    /// 运算符——任何引用都能跟 null 比——所以发射端写成 <c>x != null</c>，桩也不必补。
    /// 两端都得问同一个判定，否则会补出用不上的桩、或者写出没有声明的运算符。
    /// </summary>
    public static SemanticExpression? NullComparison(SemanticExpression.Call call)
    {
        ArgumentNullException.ThrowIfNull(call);
        if (call.Arguments.Length != 2)
        {
            return null;
        }

        return (IsNull(call.Arguments[0]), IsNull(call.Arguments[1])) switch
        {
            (true, false) => call.Arguments[1],
            (false, true) => call.Arguments[0],
            _ => null
        };
    }

    /// <summary>
    /// <c>!(x != null)</c> 是源码里的 <c>x == null</c>。il2cpp 把引用比较降成
    /// <c>op_Inequality</c>，结构化取反时只套了一层 <c>!</c>，发射就会写成
    /// <c>!(clip != null)</c>。
    /// </summary>
    public static SemanticExpression.Call? InvertEquality(SemanticExpression.Call call)
    {
        ArgumentNullException.ThrowIfNull(call);
        var name = call.Method?.Name ?? call.DisplayName;
        if (name is not ("op_Equality" or "op_Inequality"))
        {
            return null;
        }

        // 返回值不是布尔（例如 SqlInt32 / Unity.Mathematics.bool3 等三值/向量相等运算符）时不可互换 == 与 !=。
        if (call.Type is not (TypeConstraint.Integer { Width: 1 } or TypeConstraint.Unknown))
        {
            return null;
        }

        var flipped = name == "op_Equality" ? "op_Inequality" : "op_Equality";
        return call with
        {
            Method = call.Method is { } key ? key with { Name = flipped } : null,
            DisplayName = flipped
        };
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.Constant { Value: { } value }
            && value is 0L or 0UL or 0
            && expression.Type is TypeConstraint.ManagedReference;

    /// <summary>
    /// 调用点上的形参类型。il2cpp 的元数据不总给得出形参表，缺的时候按实参定型算。
    /// 发射端和桩声明端必须用同一份：一边按实参算出运算符、另一边因为形参表是空的而补了个
    /// 静态方法，写出来的 <c>a + b</c> 就没有声明接得住（CS0019、CS0023）。
    /// </summary>
    public static ImmutableArray<TypeConstraint> ParameterTypes(SemanticExpression.Call call)
    {
        ArgumentNullException.ThrowIfNull(call);
        return call.ParameterTypes.IsDefaultOrEmpty && call.Arguments.Length > 0
            ? [.. call.Arguments.Select(argument => argument.Type)]
            : call.ParameterTypes;
    }

    /// <summary><c>System.IntPtr</c> / <c>System.UIntPtr</c> 的 <c>==</c> / <c>!=</c>：C# 9 起就是 nint / nuint 上的内建比较。</summary>
    public static bool IsNativeIntegerComparison(MethodKey method) =>
        method is { Name: "op_Equality" or "op_Inequality", GenericArity: 0, DeclaringType: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } };

    /// <summary><c>System.IntPtr</c> / <c>System.UIntPtr</c> 声明的原生整数运算符（C# 9+ nint / nuint 内建运算，显式调用会报 CS0571）。</summary>
    public static bool IsNativeIntegerDeclaringType(TypeKey declaringType) =>
        declaringType is { Namespace: "System", Name: "IntPtr" or "UIntPtr" };

    /// <summary>
    /// 这次调用能不能写成运算符。只看名字不够：形参个数要对得上，而且 C# 规定运算符必须声明在
    /// 某个操作数的类型上——形参全是 <c>object</c>（定型没收敛）时补不出合法的桩，那种照旧写成
    /// 静态调用，编得过而且不骗人。
    /// </summary>
    public static Operator? Classify(
        MethodKey method,
        int argumentCount,
        bool hasReceiver,
        ImmutableArray<TypeConstraint> parameterTypes,
        TypeConstraint returnType)
    {
        if (hasReceiver || method.GenericArity != 0)
        {
            return null;
        }

        var owner = CSharpTypeRenderer.RenderName(method.DeclaringType);
        if (method.Name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit")
        {
            if (argumentCount == 1
                && IsNativeIntegerDeclaringType(method.DeclaringType)
                && Convertible(returnType, out _))
            {
                return new Operator(Kind.Conversion, "explicit", method.Name);
            }

            return argumentCount == 1
                && Convertible(returnType, out var to)
                && Operand(parameterTypes, out var from)
                && to.TrimEnd('?') != from.TrimEnd('?')
                && (to == owner || from == owner || IsOwner(returnType, method.DeclaringType) || IsOwner(parameterTypes[0], method.DeclaringType))
                    ? new Operator(Kind.Conversion, "explicit", method.Name)
                    : null;
        }

        // System.IntPtr / UIntPtr 的内建运算符（== / != / + / - 等）：IR 里操作数常被定型为 64 位整数或指针，
        // 按「至少一侧是宿主类型」会漏判而退回显式调运算符方法（CS0571）。
        if (argumentCount == 2
            && IsNativeIntegerDeclaringType(method.DeclaringType)
            && Binaries.TryGetValue(method.Name, out var nativeBinary))
        {
            return new Operator(Kind.Binary, nativeBinary, method.Name);
        }

        if (Binaries.TryGetValue(method.Name, out var binary))
        {
            return argumentCount == 2
                && Declares(parameterTypes, 2, owner, method.DeclaringType, out _)
                    ? new Operator(Kind.Binary, binary, method.Name)
                    : null;
        }

        if (Unaries.TryGetValue(method.Name, out var unary))
        {
            if (argumentCount != 1
                || !Declares(parameterTypes, 1, owner, method.DeclaringType, out _))
            {
                return null;
            }

            return !ProducesOwner(unary)
                || (Nameable(returnType, out var produced) && (produced == owner || IsOwner(returnType, method.DeclaringType)))
                    ? new Operator(Kind.Unary, unary, method.Name)
                    : null;
        }

        return null;
    }

    /// <summary>
    /// 这一端就是宿主类型（按定义比）：泛型宿主的运算符声明在定义上（<c>StyleEnum&lt;T&gt;.implicit operator StyleEnum&lt;T&gt;(StyleKeyword)</c>），
    /// 调用点上两端写的是实例（<c>StyleEnum&lt;DisplayStyle&gt;</c>），按写出来的名字比对不上定义的名字。
    /// </summary>
    private static bool IsOwner(TypeConstraint type, TypeKey owner) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var held } => TypeKey.SameDefinition(held, owner),
            TypeConstraint.ManagedReference { Type: { } held } => TypeKey.SameDefinition(held, owner),
            TypeConstraint.ManagedByRef { Direction: ByRefDirection.In, Type: { } held } => TypeKey.SameDefinition(held, owner),
            _ => false
        };

    /// <summary>
    /// 转换运算符的操作数类型名。这里不查宿主：C# 只要求转换的两端之一是宿主类型
    /// （<c>implicit operator ObscuredInt(int)</c> 是合法声明），查形参会把"转成宿主"
    /// 那个方向全判死，而 Unity 代码里恰恰到处都是这个方向。方向由调用方按两端一起判。
    /// </summary>
    private static bool Operand(ImmutableArray<TypeConstraint> parameterTypes, out string name)
    {
        name = string.Empty;
        return !parameterTypes.IsDefaultOrEmpty
            && parameterTypes.Length == 1
            && Convertible(parameterTypes[0], out name);
    }

    /// <summary>
    /// 转换运算符的一端：能写出名字，或者是可空值类型（<c>int?</c>）。C# 对用户定义转换的约束是去掉可空之后两端不同、
    /// 其中一端是宿主（ECMA-334 §15.10.4）——<c>implicit operator int?(JSONNode aNode)</c> 是合法声明，SimpleJSON 就有一整组；
    /// 只按返回类型区分的这组写成普通方法，彼此就是重复成员（CS0111）。
    /// </summary>
    private static bool Convertible(TypeConstraint type, out string name) =>
        Nameable(type, out name)
        || name.EndsWith('?') && name.IndexOf('?') == name.Length - 1 && name.Length > 1 && name[..^1] is not ("object" or "void");

    /// <summary>
    /// 形参解析齐了、都能写出名字，而且至少有一个就是宿主类型——这正是 C# 对二元和一元运算符
    /// 声明的要求（CS0563、CS0562）。<paramref name="first"/> 带回第一个形参的类型名。
    /// 宿主之外的那个操作数可以是 <c>object</c>：<c>operator ==(JSONNode a, object b)</c> 是合法声明，
    /// 宿主占着一侧也就不存在"定型没收敛、补不出合法桩"的问题；只有转换运算符不许经过 object（CS0553）。
    /// </summary>
    private static bool Declares(
        ImmutableArray<TypeConstraint> parameterTypes,
        int count,
        string owner,
        TypeKey declaring,
        out string first)
    {
        first = string.Empty;
        if (parameterTypes.IsDefaultOrEmpty || parameterTypes.Length != count)
        {
            return false;
        }

        var names = new string[count];
        for (var index = 0; index < count; index++)
        {
            if (!Nameable(parameterTypes[index], out var name) && name != "object")
            {
                return false;
            }

            names[index] = name;
        }

        first = names[0];
        return names.Contains(owner, StringComparer.Ordinal) || parameterTypes.Any(type => IsOwner(type, declaring));
    }

    /// <summary>
    /// 能不能作为运算符的操作数类型写出来。<c>object</c> 说明定型没收敛到具体类型，
    /// 拿它声明运算符一定非法；<c>void</c>、空名同理。
    /// </summary>
    private static bool Nameable(TypeConstraint type, out string name)
    {
        if (type is TypeConstraint.ManagedByRef byRef)
        {
            if (byRef.Direction != ByRefDirection.In || CSharpTypeRenderer.RenderByRefElementName(byRef) is not { } elementName)
            {
                name = string.Empty;
                return false;
            }

            name = elementName;
            return name is not ("object" or "void" or "")
                && !name.Contains('?', StringComparison.Ordinal);
        }

        name = CSharpTypeRenderer.RenderName(type);
        return name is not ("object" or "void" or "")
            && !name.Contains('?', StringComparison.Ordinal);
    }
}
