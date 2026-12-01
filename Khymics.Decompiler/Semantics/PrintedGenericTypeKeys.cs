using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// script.json 一侧把类型实参写进名字的键（<c>Enumerator&lt;object&gt;</c>、<c>KeyValuePair&lt;string, int&gt;</c>）
/// 与带 <see cref="TypeKey.GenericArguments"/> 的键之间的换算。metadata 一侧的键用反引号 arity 与 GenericArguments，
/// 两边要比对同一个类型定义时先把打印形拆开。
/// </summary>
public static class PrintedGenericTypeKeys
{
    public static bool TryParse(TypeKey printed, out TypeKey constructed)
    {
        constructed = printed;
        // 末尾那组 <…> 才是实参。编译器状态机叫 `<AsIEnumerator>d__1<T>`，
        // 第一个 `<` 是方法名，不是泛型列表。
        if (!TrySplitTrailingArguments(printed.Name, out var head, out var argumentText))
        {
            return false;
        }

        var arguments = ImmutableArray.CreateBuilder<TypeKey>();
        foreach (var part in SplitTopLevel(argumentText))
        {
            if (PrintedTypeKey(part.Trim()) is not { } argument)
            {
                return false;
            }

            arguments.Add(argument);
        }

        if (arguments.Count == 0)
        {
            return false;
        }

        constructed = new TypeKey(printed.Assembly, printed.Namespace, head, arguments.ToImmutable());
        return true;
    }

    /// <summary>
    /// 从名字末尾拆出最后一组尖括号实参。<c>Enumerator&lt;object&gt;</c> 的头是
    /// <c>Enumerator</c>；<c>&lt;Foo&gt;d__1&lt;T&gt;</c> 的头是 <c>&lt;Foo&gt;d__1</c>。
    /// </summary>
    /// <summary>
    /// 名字的末尾带着打印出来的类型实参：script.json 与按 registration 合成的泛型实例方法记录把方法实参写在方法名里
    /// （<c>Timeout&lt;__Il2CppFullySharedGenericType&gt;</c>、<c>Materialize&lt;UniTask&gt;</c>），键上的元数那一格是 0。
    /// 编译器起的 <c>&lt;Start&gt;b__0</c> 这类名字不算（那组尖括号不在末尾，或前面没有名字）。
    /// </summary>
    public static bool HasPrintedArguments(string name) =>
        TrySplitTrailingArguments(name, out _, out _);

    /// <summary>
    /// 这个方法的作用域里有没有类型形参：方法自己是泛型的（元数、带实参的键、或把实参打印在名字里的实例记录），
    /// 或声明类型（连同外层，嵌套类型的外层全名在命名空间那一格）是泛型定义 / 实例 / 打印形的实例。
    /// 「T 在不在作用域里」各趟原来各判各的，漏的情形不一样（完全共享的泛型方法 <c>Timeout&lt;__Il2CppFullySharedGenericType&gt;</c>
    /// 元数是 0，有两处把它当成了非泛型宿主）；统一从这里问。
    /// </summary>
    public static bool TypeParametersInScope(MethodKey method) =>
        method.GenericArity > 0
        || method.IsConstructed
        || HasPrintedArguments(method.Name)
        || IsGenericType(method.DeclaringType);

    private static bool IsGenericType(TypeKey type) =>
        type.IsConstructed
        || type.Name.Contains('`', StringComparison.Ordinal)
        || (type.Namespace?.Contains('`', StringComparison.Ordinal) ?? false)
        || TryParse(type, out var printed) && !printed.Arguments.IsDefaultOrEmpty;

    private static bool TrySplitTrailingArguments(string name, out string head, out string arguments)
    {
        head = "";
        arguments = "";
        if (name.Length < 3 || name[^1] != '>')
        {
            return false;
        }

        var depth = 0;
        for (var index = name.Length - 1; index >= 0; index--)
        {
            var ch = name[index];
            if (ch == '>')
            {
                depth++;
                continue;
            }

            if (ch != '<')
            {
                continue;
            }

            depth--;
            if (depth != 0)
            {
                continue;
            }

            head = name[..index];
            arguments = name[(index + 1)..^1];
            return head.Length > 0 && arguments.Length > 0;
        }

        return false;
    }

    private static IEnumerable<string> SplitTopLevel(string text)
    {
        var depth = 0;
        var start = 0;
        for (var index = 0; index < text.Length; index++)
        {
            switch (text[index])
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    depth--;
                    break;
                case ',' when depth == 0:
                    yield return text[start..index];
                    start = index + 1;
                    break;
            }
        }

        yield return text[start..];
    }

    /// <summary>C# 关键字写法和 <c>System.Int32</c> 都收成 System 基元键；别的名字按最后一个点拆命名空间。</summary>
    private static TypeKey? PrintedTypeKey(string printed)
    {
        if (printed.Length == 0)
        {
            return null;
        }

        // C# 关键字与 CLR 短名（`Double`、`Int32`）都指向 System 基元。
        var keyword = printed switch
        {
            "object" or "Object" => "Object",
            "string" or "String" => "String",
            "bool" or "Boolean" => "Boolean",
            "byte" or "Byte" => "Byte",
            "sbyte" or "SByte" => "SByte",
            "char" or "Char" => "Char",
            "short" or "Int16" => "Int16",
            "ushort" or "UInt16" => "UInt16",
            "int" or "Int32" => "Int32",
            "uint" or "UInt32" => "UInt32",
            "long" or "Int64" => "Int64",
            "ulong" or "UInt64" => "UInt64",
            "float" or "Single" => "Single",
            "double" or "Double" => "Double",
            "nint" or "IntPtr" => "IntPtr",
            "nuint" or "UIntPtr" => "UIntPtr",
            _ => null
        };
        if (keyword is not null)
        {
            return new TypeKey("System.Private.CoreLib", "System", keyword);
        }

        if (printed.EndsWith("[]", StringComparison.Ordinal) || printed.EndsWith('?'))
        {
            // 数组 / 可空实参：体积是指针 / 得另算，这里先不认。
            return null;
        }

        var open = printed.IndexOf('<');
        var head = open >= 0 ? printed[..open] : printed;
        var dot = head.LastIndexOf('.');
        var key = new TypeKey(string.Empty, dot >= 0 ? head[..dot] : string.Empty, dot >= 0 ? head[(dot + 1)..] : head);
        if (open < 0)
        {
            return key;
        }

        return TryParse(key with { Name = printed[(dot + 1)..] }, out var nested) ? nested : null;
    }


    /// <summary>
    /// 带 GenericArguments，或名字末尾写着一组 <c>&lt;…&gt;</c> 实参。编译器生成的类型名以 <c>&lt;</c> 开头
    /// （<c>&lt;GetEnumerator&gt;d__7&lt;object&gt;</c>、<c>&lt;&gt;c__DisplayClass5_0&lt;T&gt;</c>），开头那组是方法名，不是实参：
    /// 只看第一个 <c>&lt;</c> 的位置会把泛型类里的状态机 / 闭包类全当成非泛型，字段就照定义表的偏移去找
    /// （运行时对泛型实例是重新布局的，定义表里值类型字段的偏移不是实例的偏移）。
    /// </summary>
    public static bool LooksGeneric(TypeKey key) =>
        key.IsConstructed || TrySplitTrailingArguments(key.Name, out _, out _);

    /// <summary>打印形先拆成带实参的键；不是泛型写法就原样返回。</summary>
    public static TypeKey Normalize(TypeKey key) =>
        !key.IsConstructed && TryParse(key, out var constructed) ? constructed : key;

    internal static string StripArity(string text) => System.Text.RegularExpressions.Regex.Replace(text, "`\\d+", string.Empty);
}
