using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal static class CSharpTypeRenderer
{
    private static readonly AsyncLocal<string?> s_sharedTypeParameterName = new();
    private static readonly AsyncLocal<bool> s_noTypeParametersInScope = new();

    internal static IDisposable EnterSharedTypeParameterScope(string? parameterName, bool noTypeParametersInScope = false)
    {
        var previousName = s_sharedTypeParameterName.Value;
        var previousNoParams = s_noTypeParametersInScope.Value;
        s_sharedTypeParameterName.Value = string.IsNullOrWhiteSpace(parameterName) ? null : parameterName;
        s_noTypeParametersInScope.Value = noTypeParametersInScope;
        return new SharedTypeParameterRestore(previousName, previousNoParams);
    }

    private sealed class SharedTypeParameterRestore(string? previousName, bool previousNoParams) : IDisposable
    {
        public void Dispose()
        {
            s_sharedTypeParameterName.Value = previousName;
            s_noTypeParametersInScope.Value = previousNoParams;
        }
    }

    public static TypeSyntax Render(TypeConstraint type) =>
        SyntaxFactory.ParseTypeName(RenderName(type));

    /// <summary>
    /// 方法 / 属性声明的返回类型。按引用返回（签名的返回类型带 byref）写成 <c>ref T</c>；别处的 byref 值是一枚地址，照旧。
    /// </summary>
    public static TypeSyntax RenderReturn(TypeConstraint type) =>
        type is TypeConstraint.ManagedByRef { Type: { } referent }
            ? SyntaxFactory.RefType(Render(new TypeConstraint.ManagedValue(referent, type.Evidence)))
            : Render(type);

    /// <summary>泛型实参位置上的类型：指针不能作类型实参（CS0306），写成同宽的 nint。</summary>
    public static TypeSyntax RenderTypeArgument(TypeConstraint type) =>
        IsPointer(type) ? SyntaxFactory.ParseTypeName("nint") : Render(type);

    /// <summary>写出来是 C# 指针类型（<c>T*</c> / <c>delegate*&lt;...&gt;</c>）。</summary>
    public static bool IsPointer(TypeConstraint? type) =>
        type is TypeConstraint.FunctionPointer
        || type is TypeConstraint.NativePointer && UnmanagedPointerTyping.IsTypedPointer(type);

    public static TypeSyntax RenderStorage(TypeConstraint type) =>
        RenderName(type) == "void"
            ? SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword))
            : Render(type);

    /// <summary>
    /// 类型名，内置类型按 C# 别名写（<c>System.String</c> 是 <c>string</c>）。判定要拿类型名
    /// 互相比对时必须都走这里：一边写 <c>System.String</c>、另一边写 <c>string</c> 就永远
    /// 对不上，而内置类型上声明的运算符（string 的 <c>==</c>、decimal 的 <c>+</c>）全靠这个比对。
    /// </summary>
    internal static string RenderName(TypeKey type) => Managed(type);

    public static string RenderName(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer when integer.IsCharacter => "char",
        TypeConstraint.Integer integer => integer.Width switch
        {
            1 => "bool",
            8 when integer.Signedness == Signedness.Unsigned => "byte",
            8 => "sbyte",
            16 when integer.Signedness == Signedness.Unsigned => "ushort",
            16 => "short",
            32 when integer.Signedness == Signedness.Unsigned => "uint",
            32 => "int",
            64 when integer.Signedness == Signedness.Unsigned => "ulong",
            64 => "long",
            _ => "nint"
        },
        TypeConstraint.Float { Width: 32 } => "float",
        TypeConstraint.Float => "double",
        // 元素能写成 C# 指针的指针（metadata 的 ELEMENT_TYPE_PTR、UnmanagedPointerTyping 定型的局部）写成 T*；元素说不清的仍是 nint。
        TypeConstraint.NativePointer { Pointee: var pointee } when UnmanagedPointerTyping.IsElement(pointee) => RenderName(pointee!) + "*",
        TypeConstraint.NativePointer => "nint",
        TypeConstraint.FunctionPointer fnPtr => RenderFunctionPointer(fnPtr),
        TypeConstraint.ManagedReference reference =>
            reference.Type is null ? "object" : Managed(reference.Type.Value),
        TypeConstraint.ManagedByRef => "nint",
        TypeConstraint.ManagedValue value =>
            value.Type.FullName == "System.Void" ? "void" : Managed(value.Type),
        TypeConstraint.Enum value => Managed(value.Type),
        TypeConstraint.Conflict => "object",
        _ => "object"
    };

    private static string RenderFunctionPointer(TypeConstraint.FunctionPointer fnPtr)
    {
        var prefix = fnPtr.IsUnmanaged
            ? string.IsNullOrEmpty(fnPtr.CallingConvention)
                ? "delegate* unmanaged"
                : $"delegate* unmanaged[{fnPtr.CallingConvention}]"
            : "delegate*";
        var typeArgs = fnPtr.Parameters.Select(RenderName).Append(RenderName(fnPtr.ReturnType));
        return $"{prefix}<{string.Join(", ", typeArgs)}>";
    }

    /// <summary>
    /// ECMA <c>ELEMENT_TYPE_CHAR</c>（0x03）与 <c>System.Char</c>。il2cpp 2020–6000
    /// 字符串下标就是这个类型；不要跟 <c>ushort</c>（0x07）混。
    /// </summary>
    internal static bool IsCharacter(TypeConstraint type) =>
        RenderName(type) == "char";

    internal static bool IsDirectTypeName(TypeKey type)
    {
        var name = type.Name;
        var open = name.IndexOf('[');
        return IsSimpleManagedName(open >= 0 ? name[..open] : name);
    }

    /// <summary>
    /// 泛型定义名（<c>List`1</c>）可以写成 <c>List&lt;object&gt;</c>，不要整型退化成
    /// <c>object</c>。指针仍拒绝；数组先剥掉 <c>[]</c> / <c>[,]</c> 再看元素名，
    /// 否则 <c>T[][]</c> 只去一层会留下括号，Length 整句退化成 <c>field.get</c>。
    /// </summary>
    private static bool IsSimpleManagedName(string name)
    {
        if (name.Length == 0 || name.IndexOfAny(['[', ']', '*', '&']) >= 0)
        {
            return false;
        }

        // 嵌套泛型每一段都可以带自己的 arity（`List`1.Enumerator`、`Outer`1+Inner`2`）：反引号后必须是数字，
        // 数字后只能是段结束。
        foreach (var segment in name.Split(['.', '+'], StringSplitOptions.RemoveEmptyEntries))
        {
            var tick = segment.IndexOf('`');
            if (tick < 0)
            {
                continue;
            }

            var arity = segment[(tick + 1)..];
            if (tick == 0 || arity.Length == 0 || !arity.All(char.IsDigit))
            {
                return false;
            }
        }

        return true;
    }

    private static string Managed(TypeKey type)
    {
        // 完全共享的那份实例化里的占位类型：代码写的是类型形参（方法体取自这份实例化时，签名里的 T 打印成了占位类型，别处的 `default(__Il2CppFullySharedGenericType)` 编不过）。
        // `where T : struct` 的形参占位是另一个名字（__Il2CppFullySharedGenericStructType），同样是那个类型形参
        // （Newtonsoft EnumUtils.GetFlagsValues<T> 的 `T value2 = value`）。只有一个类型形参时就是它；多个时按位置认还没做。
        if (type.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
        {
            return s_sharedTypeParameterName.Value ?? "T";
        }

        // 在真实元数据确认当前类型与方法均无泛型形参（arity == 0）时，从内联/未代换泛型成员泄漏出的裸类型参数名
        // （如 mscorlib.dll::List`1.ToArray() 的 `mscorlib.dll::T` -> `T[]`）在当前作用域未定义（CS0246），统一安全降级为 `object`。
        if (s_noTypeParametersInScope.Value && IsLeakedTypeParameterInNonGenericScope(type))
        {
            return "object";
        }

        if (TryRewriteGenericName(type, out var rewritten))
        {
            type = rewritten;
        }

        if (ManagedArrayType.RankOf(type.Name) is var rank and >= 1)
        {
            var element = type with
            {
                Name = type.Name[..^ManagedArrayType.RankSuffix(rank).Length]
            };
            var inner = Managed(element);
            // 元素写不出名字（退成 object）时整颗数组也只能是 object；元素本来就是 System.Object 时是 object[]
            // （`new object[] { move, rate, … }` 声明成 object 就没有下标可写）。
            return inner == "object" && !IsSystemObject(element) ? "object" : inner + ManagedArrayType.RankSuffix(rank);
        }

        if (IsNullable(type) && type.Arguments.Length == 1)
        {
            var inner = Managed(type.Arguments[0]);
            return inner == "object" ? "object" : inner + "?";
        }

        var definition = type.Definition;
        if (!IsDirectTypeName(definition))
        {
            return "object";
        }

        if (!type.IsConstructed)
        {
            return ManagedName(definition.FullName);
        }

        return CSharpNames.GenericTypeName(
            definition.Namespace,
            definition.Name,
            type.Arguments.Select(Managed).ToArray());
    }

    private static bool IsSystemObject(TypeKey type) =>
        !type.IsConstructed && type.Namespace == "System" && type.Name == "Object";

    private static bool IsLeakedTypeParameterInNonGenericScope(TypeKey type)
    {
        if (CSharpCoercion.IsUnboundTypeParameter(type))
        {
            return true;
        }

        // 来自外部程序集开放泛型的类型形参可能携带程序集名（如 `TypeKey("mscorlib.dll", "", "T")`）：
        // 无命名空间、无泛型实参、未命中元数据真实类型定义且符合经典泛型形参命名（`T` / `TKey` / `T1` 等）时按泄漏形参降级。
        return string.IsNullOrEmpty(type.Namespace)
            && !string.IsNullOrEmpty(type.Name)
            && type.Arguments.IsDefaultOrEmpty
            && type.Name[0] == 'T'
            && (type.Name.Length == 1 || char.IsUpper(type.Name[1]) || char.IsDigit(type.Name[1]))
            && type.Name.IndexOfAny(['.', '+', '/', '[', '*', '`', '<']) < 0
            && CSharpCoercion.IsValueType?.Invoke(type) is null
            && CSharpCoercion.IsValueType?.Invoke(type with { Assembly = string.Empty }) is null;
    }

    /// <summary>
    /// metadata / dump 常把构造泛型写进 Name（<c>Nullable&lt;double&gt;</c>），
    /// 没有填 <see cref="TypeKey.GenericArguments"/>。再走 Identifier 会变成
    /// <c>Nullable_double_</c>。拆开后再按构造泛型渲染。
    /// </summary>
    private static bool TryRewriteGenericName(TypeKey type, out TypeKey rewritten)
    {
        rewritten = type;
        if (type.IsConstructed)
        {
            return false;
        }

        var fromName = TrySplitGeneric(type.Name, out var definition, out var arguments);
        if (!fromName && !TrySplitGeneric(type.FullName, out definition, out arguments))
        {
            return false;
        }

        // 嵌套类型的 Name 本身带点（`List.Enumerator`）：点前面是外层类型，不是命名空间。
        // 只有 Name 里没有命名空间信息、又是从 FullName 拆出来的，才把前缀当命名空间。
        var ns = type.Namespace;
        var name = definition;
        if (!fromName)
        {
            if (!string.IsNullOrEmpty(ns) && definition.StartsWith(ns + ".", StringComparison.Ordinal))
            {
                name = definition[(ns.Length + 1)..];
            }
            else
            {
                var dot = definition.LastIndexOf('.');
                if (dot >= 0)
                {
                    ns = definition[..dot];
                    name = definition[(dot + 1)..];
                }
            }
        }
        else if (string.IsNullOrEmpty(ns))
        {
            var dot = definition.LastIndexOf('.');
            if (dot >= 0)
            {
                ns = definition[..dot];
                name = definition[(dot + 1)..];
            }
        }

        if (name is "Nullable")
        {
            name = "Nullable`1";
        }

        rewritten = new TypeKey(
            type.Assembly,
            ns,
            name,
            arguments.Select(item => FromPrintedName(type.Assembly, item)).ToImmutableArray());
        return true;
    }

    /// <summary>
    /// 把写在 Name 里的实参（<c>double</c> / <c>System.Int32</c> / <c>int?</c> / <c>Foo&lt;A.B, C.D&gt;</c> / <c>int[]</c>）
    /// 收成 TypeKey。递归拆嵌套泛型并按深度 0 切命名空间点号，避免把泛型实参里的点号误切为外层命名空间，
    /// 同时正确识别可空后缀 <c>T?</c> 与数组后缀 <c>T[]</c>。
    /// </summary>
    internal static TypeKey FromPrintedName(string assembly, string printed)
    {
        printed = printed.Trim();
        if (printed.Length == 0)
        {
            return new TypeKey(assembly, "", "Object");
        }

        // 数组后缀（如 `System.Int32[]`、`int[,]`）：剥掉最外层数组秩再递归元素类型。
        var arrayRank = ManagedArrayType.RankOf(printed);
        if (arrayRank >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(arrayRank);
            var elem = FromPrintedName(assembly, printed[..^suffix.Length]);
            return elem with { Name = elem.Name + suffix };
        }

        // 可空后缀（如 `int?`、`System.DateTime?`）：收成 System.Nullable`1<inner>。
        if (printed.EndsWith('?') && printed.Length > 1)
        {
            var inner = FromPrintedName(assembly, printed[..^1]);
            return new TypeKey("mscorlib.dll", "System", "Nullable`1", [inner]);
        }

        // 嵌套构造泛型（如 `System.Collections.Generic.List<A.B, C.D>`）：先按尖括号配平拆分。
        if (TrySplitGeneric(printed, out var genericDef, out var genericArgs))
        {
            var defDot = genericDef.LastIndexOf('.');
            var defNs = defDot >= 0 ? genericDef[..defDot] : "";
            var defName = defDot >= 0 ? genericDef[(defDot + 1)..] : genericDef;
            if (defName == "Nullable" && genericArgs.Length == 1)
            {
                defNs = "System";
                defName = "Nullable`1";
            }
            else if (!defName.Contains('`', StringComparison.Ordinal))
            {
                defName = $"{defName}`{genericArgs.Length}";
            }

            return new TypeKey(
                assembly,
                defNs,
                defName,
                [.. genericArgs.Select(arg => FromPrintedName(assembly, arg))]);
        }

        var ns = "";
        var name = printed;
        var dot = printed.LastIndexOf('.');
        if (dot >= 0)
        {
            ns = printed[..dot];
            name = printed[(dot + 1)..];
        }

        // 仅当命名空间是 System 或写成小写 C# 关键字时才映射为基元/System 类型；
        // 绝不可把 UnityEngine.Object 或全局命名空间下的自定义类 `Object`/`String`/`Single` 篡改成 System.Object！
        if (ns == "System")
        {
            return name switch
            {
                "Void" => new TypeKey(assembly, "System", "Void"),
                "Boolean" => new TypeKey(assembly, "System", "Boolean"),
                "SByte" => new TypeKey(assembly, "System", "SByte"),
                "Byte" => new TypeKey(assembly, "System", "Byte"),
                "Char" => new TypeKey(assembly, "System", "Char"),
                "Int16" => new TypeKey(assembly, "System", "Int16"),
                "UInt16" => new TypeKey(assembly, "System", "UInt16"),
                "Int32" => new TypeKey(assembly, "System", "Int32"),
                "UInt32" => new TypeKey(assembly, "System", "UInt32"),
                "Int64" => new TypeKey(assembly, "System", "Int64"),
                "UInt64" => new TypeKey(assembly, "System", "UInt64"),
                "Single" => new TypeKey(assembly, "System", "Single"),
                "Double" => new TypeKey(assembly, "System", "Double"),
                "Decimal" => new TypeKey(assembly, "System", "Decimal"),
                "String" => new TypeKey(assembly, "System", "String"),
                "Object" => new TypeKey(assembly, "System", "Object"),
                _ => new TypeKey(assembly, ns, name)
            };
        }

        if (ns.Length == 0)
        {
            return name switch
            {
                "void" => new TypeKey(assembly, "System", "Void"),
                "bool" => new TypeKey(assembly, "System", "Boolean"),
                "sbyte" => new TypeKey(assembly, "System", "SByte"),
                "byte" => new TypeKey(assembly, "System", "Byte"),
                "char" => new TypeKey(assembly, "System", "Char"),
                "short" => new TypeKey(assembly, "System", "Int16"),
                "ushort" => new TypeKey(assembly, "System", "UInt16"),
                "int" => new TypeKey(assembly, "System", "Int32"),
                "uint" => new TypeKey(assembly, "System", "UInt32"),
                "long" => new TypeKey(assembly, "System", "Int64"),
                "ulong" => new TypeKey(assembly, "System", "UInt64"),
                "float" => new TypeKey(assembly, "System", "Single"),
                "double" => new TypeKey(assembly, "System", "Double"),
                "decimal" => new TypeKey(assembly, "System", "Decimal"),
                "string" => new TypeKey(assembly, "System", "String"),
                "object" => new TypeKey(assembly, "System", "Object"),
                _ => new TypeKey(assembly, ns, name)
            };
        }

        return new TypeKey(assembly, ns, name);
    }

    /// <summary>
    /// script.json / 合成泛型方法记录把方法类型实参写在 <see cref="MethodKey.Name"/> 末尾
    /// （如 <c>GetStorageDataType&lt;Color&gt;</c>），没有填 <see cref="MethodKey.GenericArguments"/>。
    /// 按与 <see cref="TryRewriteGenericName"/> 相同的配平解析拆出各类型实参。
    /// </summary>
    internal static ImmutableArray<TypeKey> ParsePrintedMethodArguments(string methodName, string assembly)
    {
        // 显式接口实现名（如 `System.Collections.Generic.ICollection<KeyValuePair<TKey, TValue>>.CopyTo`）
        // 在接口前缀里自带 `<...>`，绝不可把接口的类型实参当成方法自己的泛型实参（CS0308）。
        // 只解析末尾方法名段里的 `<...>`（最后一段 `.` 之后）。
        var tail = methodName;
        var depth = 0;
        var lastTopDot = -1;
        for (var i = 0; i < methodName.Length; i++)
        {
            switch (methodName[i])
            {
                case '<': depth++; break;
                case '>': depth--; break;
                case '.' when depth == 0: lastTopDot = i; break;
            }
        }

        if (lastTopDot >= 0 && lastTopDot + 1 < methodName.Length)
        {
            tail = methodName[(lastTopDot + 1)..];
        }

        return TrySplitGeneric(tail, out _, out var arguments)
            ? [.. arguments.Select(item => FromPrintedName(assembly, item))]
            : [];
    }

    private static bool TrySplitGeneric(
        string name,
        out string definition,
        out ImmutableArray<string> arguments)
    {
        definition = "";
        arguments = [];
        var open = name.IndexOf('<');
        var close = name.LastIndexOf('>');
        if (open <= 0 || close != name.Length - 1 || close <= open)
        {
            return false;
        }

        definition = name[..open];
        var inner = name[(open + 1)..close];
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        for (var index = 0; index < inner.Length; index++)
        {
            var character = inner[index];
            if (character == '<')
            {
                depth++;
            }
            else if (character == '>')
            {
                depth--;
            }
            else if (character == ',' && depth == 0)
            {
                parts.Add(inner[start..index].Trim());
                start = index + 1;
            }
        }

        parts.Add(inner[start..].Trim());
        if (parts.Count == 0 || parts.Exists(string.IsNullOrEmpty))
        {
            return false;
        }

        arguments = parts.ToImmutableArray();
        return true;
    }

    /// <summary>
    /// 泛型定义本身（<c>Nullable`1</c>、<c>List`1</c>、<c>List`1.Enumerator</c>，没有实参）：渲染出来的 <c>&lt;object&gt;</c> 是占位，不是哪个实例。
    /// 数组看元素。
    /// </summary>
    internal static bool IsOpenDefinition(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => IsOpenDefinition(key),
            TypeConstraint.ManagedValue { Type: var key } => IsOpenDefinition(key),
            TypeConstraint.Enum { Type: var key } => IsOpenDefinition(key),
            _ => false
        };

    private static bool IsOpenDefinition(TypeKey key)
    {
        if (key.IsConstructed || TryRewriteGenericName(key, out _))
        {
            return false;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            return IsOpenDefinition(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] });
        }

        return key.FullName.Split(['.', '+']).Any(segment =>
            segment.IndexOf('`') is var tick and > 0
            && tick + 1 < segment.Length
            && segment[(tick + 1)..].All(char.IsDigit));
    }

    internal static bool IsNullable(TypeKey type)
    {
        if (TryRewriteGenericName(type, out var rewritten))
        {
            type = rewritten;
        }

        var name = type.Definition.Name;
        var full = type.Definition.FullName;
        return name is "Nullable`1" or "Nullable"
            || full is "System.Nullable`1" or "System.Nullable";
    }

    internal static string ManagedName(string name) => name switch
    {
        "System.Void" or "void" => "void",
        "System.Boolean" or "bool" => "bool",
        "System.SByte" or "sbyte" => "sbyte",
        "System.Byte" or "byte" => "byte",
        "System.Char" or "char" => "char",
        "System.Int16" or "short" => "short",
        "System.UInt16" or "ushort" => "ushort",
        "System.Int32" or "int" => "int",
        "System.UInt32" or "uint" => "uint",
        "System.Int64" or "long" => "long",
        "System.UInt64" or "ulong" => "ulong",
        "System.Single" or "float" => "float",
        "System.Double" or "double" => "double",
        "System.String" or "string" => "string",
        "System.Object" or "object" => "object",
        "System.Decimal" or "decimal" => "decimal",
        _ => CSharpNames.TypeName(name)
    };
}

