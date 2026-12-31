namespace Khymics.Decompiler.Semantics;

/// <summary>
/// C# 编译器为 lambda 生成的静态容器类型与它的缓存字段的名字形状。
///
/// 容器是 <c>&lt;&gt;c</c>（泛型方法里的 lambda 是 <c>&lt;&gt;c__N</c>，泛型实例化后带实参表 / arity）；
/// 里面的 <c>&lt;&gt;9</c> 是单例，<c>&lt;&gt;9__M_N</c> 是无状态 lambda 的缓存单元。这些名字含 <c>&lt;</c>/<c>&gt;</c>，
/// 不是合法的 C# 标识符，用户代码写不出来——这是「编译器不可言说名」，本身就是结构证据。
/// il2cpp / 导出会把尖括号洗成下划线（<c>__c</c> / <c>__9__M_N</c>），两种拼法都认。
/// </summary>
internal static class LambdaContainerNames
{
    /// <summary>
    /// <c>&lt;&gt;c</c> / <c>&lt;&gt;c__2</c> / <c>&lt;&gt;c`1</c> / <c>&lt;&gt;c__2&lt;object&gt;</c> 及洗名后的 <c>__c</c> / <c>__c__2</c>。
    /// <c>&lt;&gt;c__DisplayClass…</c>（闭包环境）不是容器：<c>c__</c> 后必须是数字。
    /// </summary>
    public static bool IsContainerType(string? typeName)
    {
        var simple = SimpleName(typeName);
        if (simple.Length < 3)
        {
            return false;
        }

        if (!(simple.StartsWith("<>c", StringComparison.Ordinal) || simple.StartsWith("__c", StringComparison.Ordinal)))
        {
            return false;
        }

        var index = 3;
        if (index < simple.Length && simple[index] == '_')
        {
            if (index + 2 >= simple.Length || simple[index + 1] != '_' || !char.IsDigit(simple[index + 2]))
            {
                return false;
            }

            index += 2;
            while (index < simple.Length && char.IsDigit(simple[index]))
            {
                index++;
            }
        }

        // 其后只能是：结束、泛型 arity（`1）、实参表（<…>，洗名后是 _…_）。
        return index == simple.Length || simple[index] is '`' or '<' or '_';
    }

    /// <summary>缓存单元：<c>&lt;&gt;9__13_0</c> / <c>__9__13_0</c>（方法序号_lambda 序号）。<c>&lt;&gt;9</c> 单例不是。</summary>
    public static bool IsCacheCellField(string? fieldName)
    {
        if (string.IsNullOrEmpty(fieldName))
        {
            return false;
        }

        foreach (var prefix in new[] { "<>9__", "__9__", "_9__" })
        {
            if (fieldName.StartsWith(prefix, StringComparison.Ordinal)
                && fieldName.Length > prefix.Length
                && char.IsDigit(fieldName[prefix.Length]))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>容器里的单例实例字段 <c>&lt;&gt;9</c>（洗名后 <c>__9</c>）：所有无状态 lambda 的委托目标。</summary>
    public static bool IsSingletonField(string? fieldName) =>
        fieldName is "<>9" or "__9" or "_9";

    /// <summary>
    /// 类型名的最后一段，只在尖括号 / 方括号之外按 <c>.</c> 与 <c>+</c> 切（泛型实参里的点号不是嵌套分隔）。
    /// </summary>
    private static string SimpleName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return string.Empty;
        }

        var depth = 0;
        var cut = -1;
        for (var index = 0; index < name.Length; index++)
        {
            switch (name[index])
            {
                case '<' when index + 1 < name.Length && name[index + 1] == '>':
                    // 编译器名里的 `<>` 不是泛型实参表。
                    index++;
                    break;
                case '<':
                    depth++;
                    break;
                case '>':
                    depth = Math.Max(0, depth - 1);
                    break;
                case '.' or '+' when depth == 0:
                    cut = index;
                    break;
            }
        }

        return cut >= 0 ? name[(cut + 1)..] : name;
    }
}
