using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// C# 编译器生成名在 metadata 里带着 <c>&lt;&gt;</c>，il2cpp 洗成下划线之后两边对不上。
/// 比较、查找只认规范化后的形状，不绑某个游戏的类型名。
/// </summary>
internal static class CompilerGeneratedNames
{
    public static string Normalize(string name) =>
        string.IsNullOrEmpty(name)
            ? name
            : name.Replace("<>", "__", StringComparison.Ordinal)
                .Replace("<", "_", StringComparison.Ordinal)
                .Replace(">", "_", StringComparison.Ordinal)
                .Replace("|", "_", StringComparison.Ordinal);

    public static bool Same(string left, string right) =>
        string.Equals(left, right, StringComparison.Ordinal)
        || string.Equals(Normalize(left), Normalize(right), StringComparison.Ordinal);

    /// <summary>
    /// 自动属性 <c>T Model { get; set; }</c> 在 metadata 里是
    /// <c>&lt;Model&gt;k__BackingField</c>（il2cpp 洗成 <c>_Model_k__BackingField</c>）。
    /// 按属性名查字段时两边都认；这是 C# 编译器约定，与 Unity / metadata 版本无关。
    /// </summary>
    public static bool SameField(string left, string right) =>
        Same(left, right)
        || string.Equals(AutoPropertyStem(left), AutoPropertyStem(right), StringComparison.Ordinal);

    public static string AutoPropertyStem(string name) =>
        TryStripBackingField(name, out var property) ? property : name;

    public static bool TryStripBackingField(string name, out string property)
    {
        property = name;
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        const string suffix = ">k__BackingField";
        if (name[0] == '<'
            && name.Length > suffix.Length + 1
            && name.EndsWith(suffix, StringComparison.Ordinal))
        {
            var close = name.IndexOf('>');
            if (close > 1)
            {
                property = name[1..close];
                return property.Length > 0;
            }
        }

        const string washed = "_k__BackingField";
        if (name[0] == '_'
            && name.Length > washed.Length + 1
            && name.EndsWith(washed, StringComparison.Ordinal))
        {
            property = name[1..^washed.Length];
            return property.Length > 0;
        }

        return false;
    }

    /// <summary>
    /// 嵌套类型在 metadata 里是 <c>Outer+Inner</c>，方法声明类型经常只有
    /// <c>Inner</c>。比字段时只认最后一段，避免整棵嵌套类型的 load/store 对不上。
    /// 共享泛型实例名（<c>ObjectPool&lt;object&gt;</c> / <c>ObjectPool_object_</c>）
    /// 与 metadata 定义名（<c>ObjectPool`1</c>）是同一类型，不能当成两个宿主。
    /// </summary>
    public static bool SameTypeName(string left, string right)
    {
        if (Same(left, right)
            || Same(NestedSimpleName(left), NestedSimpleName(right)))
        {
            return true;
        }

        var leftDefinition = GenericDefinitionName(NestedSimpleName(left));
        var rightDefinition = GenericDefinitionName(NestedSimpleName(right));
        return Same(leftDefinition, rightDefinition)
            && HasGenericArity(leftDefinition)
            && HasGenericArity(rightDefinition);
    }

    /// <summary>
    /// script.json 把 <c>TMP_ListPool&lt;T&gt;.&lt;&gt;c</c> 拆成
    /// Namespace=<c>TMPro.TMP_ListPool</c>，metadata 外层是 <c>TMP_ListPool`1</c>。
    /// 一边带着 arity、一边被点号剥掉实参时仍是同一类型；
    /// <c>Foo`1</c> 对 <c>Foo`2</c> 不算。
    /// </summary>
    /// <summary>
    /// 比名字可以放宽嵌套类型的几种拼法（名字前面可能是外层的全名、短名或什么都没有），但前缀互不相干时就是两个类型：
    /// <c>System.Object</c> 不是 <c>UnityEngine.Object</c>（只比短名时，任何普通类都「能当 UnityEngine.Object 用」）。
    /// </summary>
    private static bool QualifiersCompatible(string left, string right)
    {
        var (first, second) = (Qualifier(left), Qualifier(right));
        return first.Length == 0
            || second.Length == 0
            || first == second
            || first.EndsWith("." + second, StringComparison.Ordinal)
            || second.EndsWith("." + first, StringComparison.Ordinal);
    }

    /// <summary>最后一段简单名之前的部分（配平尖括号里的点或加号不算）。</summary>
    private static string Qualifier(string name)
    {
        var cut = -1;
        for (var index = 0; index < name.Length; index++)
        {
            var ch = name[index];
            if (ch == '<')
            {
                var close = MatchingClose(name, index);
                if (close > index)
                {
                    index = close;
                    continue;
                }
            }
            else if (ch == '.')
            {
                cut = index;
            }
        }

        return cut > 0 ? name[..cut] : string.Empty;
    }

    public static bool SameTypeNameAllowingStrippedArity(string left, string right)
    {
        if (!QualifiersCompatible(left, right))
        {
            return false;
        }

        if (SameTypeName(left, right))
        {
            return true;
        }

        var leftDefinition = GenericDefinitionName(NestedSimpleName(left));
        var rightDefinition = GenericDefinitionName(NestedSimpleName(right));
        if (Same(leftDefinition, rightDefinition))
        {
            return true;
        }

        var leftStem = StripGenericArity(leftDefinition);
        var rightStem = StripGenericArity(rightDefinition);
        return !string.IsNullOrEmpty(leftStem)
            && Same(leftStem, rightStem)
            && HasGenericArity(leftDefinition) != HasGenericArity(rightDefinition);
    }

    /// <summary>
    /// script.json 的 <c>Outer.Nested$$Method</c> 会把外层路径塞进
    /// <see cref="TypeKey.Namespace"/>。只对嵌套编译器类型这样拆；
    /// 普通类型的 Namespace 是真命名空间。
    /// </summary>
    public static TypeKey? ScriptEnclosingType(TypeKey owner)
    {
        if (string.IsNullOrEmpty(owner.Namespace)
            || !LooksLikeCompilerGeneratedType(owner.Name))
        {
            return null;
        }

        var ns = owner.Namespace;
        var dot = ns.LastIndexOf('.');
        return new TypeKey(
            owner.Assembly,
            dot < 0 ? string.Empty : ns[..dot],
            dot < 0 ? ns : ns[(dot + 1)..]);
    }

    public static bool LooksLikeCompilerGeneratedType(string name)
    {
        var simple = NestedSimpleName(name);
        return !string.IsNullOrEmpty(simple)
            && (simple[0] == '<'
                || simple.StartsWith("__c", StringComparison.Ordinal)
                || simple.Contains("<>c", StringComparison.Ordinal)
                || simple.Contains("DisplayClass", StringComparison.Ordinal)
                || simple.Contains("d__", StringComparison.Ordinal));
    }

    /// <summary>
    /// 把 script.json / 共享实例名收成 metadata 的泛型定义名。
    /// <c>ObjectPool&lt;object&gt;</c>、<c>ObjectPool_object_</c>、<c>ObjectPool`1</c>
    /// 都是 <c>ObjectPool`1</c>。没有实参或 arity 的普通类型原样返回，避免
    /// <c>Foo</c> 和 <c>Foo`1</c> 被收成同一个。
    /// </summary>
    public static string GenericDefinitionName(string name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return name;
        }

        var open = IndexOfGenericArgumentList(name);
        if (open > 0 && name[^1] == '>')
        {
            var arity = CountGenericArguments(name.AsSpan(open));
            return arity > 0 ? $"{name[..open]}`{arity}" : name[..open];
        }

        var tick = name.LastIndexOf('`');
        if (tick > 0 && tick < name.Length - 1 && IsAritySuffix(name.AsSpan(tick + 1)))
        {
            return name;
        }

        if (name.EndsWith("_object_", StringComparison.Ordinal) && name.Length > 8)
        {
            var (stem, count) = StripTrailingPlaceholderArgs(name, "_object_", "_object");
            if (count > 0)
            {
                return $"{stem}`{count}";
            }
        }

        if (name.EndsWith("_object", StringComparison.Ordinal) && name.Length > 7)
        {
            var (stem, count) = StripTrailingPlaceholderArgs(name, "_object_", "_object");
            if (count > 0)
            {
                return $"{stem}`{count}";
            }
        }

        const string shared = "_Il2CppFullySharedGenericType_";
        if (name.EndsWith(shared, StringComparison.Ordinal) && name.Length > shared.Length)
        {
            var (stem, count) = StripTrailingPlaceholderArgs(name, shared, "_Il2CppFullySharedGenericType");
            if (count > 0)
            {
                return $"{stem}`{count}";
            }
        }

        return name;
    }

    private static (string Stem, int Count) StripTrailingPlaceholderArgs(string name, string padded, string bare)
    {
        var current = name;
        var count = 0;
        while (current.Length > 0)
        {
            if (current.EndsWith(padded, StringComparison.Ordinal) && current.Length > padded.Length)
            {
                current = current[..^padded.Length];
                count++;
                continue;
            }

            if (current.EndsWith(bare, StringComparison.Ordinal) && current.Length > bare.Length)
            {
                current = current[..^bare.Length];
                count++;
                continue;
            }

            break;
        }

        // 双泛型占位拼接如 Foo_object__object_ 会留下尾部分隔符 `_`
        while (count > 1 && current.EndsWith('_') && !current.EndsWith("__", StringComparison.Ordinal))
        {
            current = current[..^1];
        }

        return count > 0 && current.Length > 0 ? (current, count) : (name, 0);
    }

    /// <summary>
    /// 跳过编译器生成的 <c>&lt;&gt;</c>，落到真正的泛型实参列表。
    /// <c>&lt;&gt;c__2&lt;object&gt;</c> 的实参从第二个 <c>&lt;</c> 开始。
    /// </summary>
    private static int IndexOfGenericArgumentList(string name)
    {
        for (var index = 0; index < name.Length; index++)
        {
            if (name[index] != '<')
            {
                continue;
            }

            if (index + 1 < name.Length && name[index + 1] == '>')
            {
                index++;
                continue;
            }

            // `<AsIEnumerator>d__1<T>`：第一组是编译器方法名，后面还有
            // `d__1<T>`。真正的实参是最后那组；`<` 在 0 时更不能当 arity。
            var close = MatchingClose(name, index);
            if (close > index
                && close + 1 < name.Length
                && name.IndexOf('<', close + 1) >= 0)
            {
                index = close;
                continue;
            }

            return index;
        }

        return -1;
    }

    private static int MatchingClose(string name, int open)
    {
        var depth = 0;
        for (var index = open; index < name.Length; index++)
        {
            switch (name[index])
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    depth--;
                    if (depth == 0)
                    {
                        return index;
                    }

                    break;
            }
        }

        return -1;
    }

    private static bool HasGenericArity(string name)
    {
        var tick = name.LastIndexOf('`');
        return tick > 0 && tick < name.Length - 1 && IsAritySuffix(name.AsSpan(tick + 1));
    }

    private static string StripGenericArity(string name)
    {
        var tick = name.LastIndexOf('`');
        return tick > 0 && tick < name.Length - 1 && IsAritySuffix(name.AsSpan(tick + 1))
            ? name[..tick]
            : name;
    }

    /// <summary>
    /// 供类型名索引分桶使用的归一化词干：对任意满足 <see cref="SameTypeName"/> 或
    /// <see cref="SameTypeNameAllowingStrippedArity"/> 的两串类型名（含尖括号实参内带点号或加号的闭合实例名），
    /// 归一化词干必然相同，将类型解析稳定在 O(1) 哈希桶查找。
    /// </summary>
    public static string TypeStemKey(string name) =>
        Normalize(StripGenericArity(GenericDefinitionName(NestedSimpleName(name))));

    private static bool IsAritySuffix(ReadOnlySpan<char> text)
    {
        if (text.IsEmpty)
        {
            return false;
        }

        foreach (var character in text)
        {
            if (character is < '0' or > '9')
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// <c>&lt;T, Dictionary&lt;int, string&gt;&gt;</c> 这种实参列表的 arity。
    /// 只数最外层逗号，嵌套泛型不算新参数。
    /// </summary>
    private static int CountGenericArguments(ReadOnlySpan<char> brackets)
    {
        if (brackets.Length < 2 || brackets[0] != '<' || brackets[^1] != '>')
        {
            return 0;
        }

        var inner = brackets[1..^1];
        if (inner.IsEmpty)
        {
            return 0;
        }

        var arity = 1;
        var depth = 0;
        foreach (var character in inner)
        {
            switch (character)
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    depth--;
                    break;
                case ',' when depth == 0:
                    arity++;
                    break;
            }
        }

        return arity;
    }

    public static bool ContainsNormalized(string haystack, string needle) =>
        haystack.Contains(needle, StringComparison.Ordinal)
        || Normalize(haystack).Contains(Normalize(needle), StringComparison.Ordinal);

    /// <summary>
    /// 嵌套类型在 usage 里是 <c>Outer+&lt;Foo&gt;d__1</c>，script.json 是
    /// <c>Outer.&lt;Foo&gt;d__1$$MoveNext</c>。比较时只取外层配平尖括号之外的最后一段，
    /// 忽略泛型实参 <c>&lt;...&gt;</c> 及编译器前缀 <c>&lt;.ctor&gt;</c> 内部的 <c>.</c> 与 <c>+</c>。
    /// </summary>
    public static string NestedSimpleName(string name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return name;
        }

        var cut = -1;
        for (var index = 0; index < name.Length; index++)
        {
            var ch = name[index];
            if (ch == '<')
            {
                var close = MatchingClose(name, index);
                if (close > index)
                {
                    index = close;
                    continue;
                }
            }
            else if (ch is '.' or '+')
            {
                cut = index;
            }
        }

        return cut >= 0 ? name[(cut + 1)..] : name;
    }

    /// <summary>按最外层（<c>depth == 0</c>）点号或加号拆分类型路径段，保留每段自身的泛型实参 <c>&lt;...&gt;</c>。</summary>
    public static List<string> SplitTopLevelTypeSegments(string name, bool splitPlus = false)
    {
        var result = new List<string>(4);
        if (string.IsNullOrEmpty(name))
        {
            return result;
        }

        var start = 0;
        for (var index = 0; index < name.Length; index++)
        {
            var ch = name[index];
            if (ch == '<')
            {
                var close = MatchingClose(name, index);
                if (close > index)
                {
                    index = close;
                    continue;
                }
            }
            else if (ch == '.' || (splitPlus && ch == '+'))
            {
                if (index > start)
                {
                    result.Add(name[start..index]);
                }

                start = index + 1;
            }
        }

        if (start < name.Length)
        {
            result.Add(name[start..]);
        }

        return result;
    }

    /// <summary>
    /// script.json 的 <c>Type.Nested$$Method</c> 是否就是这个编译器类型上的方法。
    /// </summary>
    public static bool ScriptMentionsType(string scriptName, string typeName)
    {
        if (string.IsNullOrEmpty(scriptName) || string.IsNullOrEmpty(typeName))
        {
            return false;
        }

        foreach (var marker in TypeMarkers(typeName))
        {
            if (ContainsNormalized(scriptName, "." + marker + "$$")
                || ContainsNormalized(scriptName, "+" + marker + "$$")
                || ContainsNormalized(scriptName, ":" + marker + "$$")
                || scriptName.Contains("." + marker + "<", StringComparison.Ordinal)
                || scriptName.Contains("+" + marker + "<", StringComparison.Ordinal)
                || scriptName.StartsWith(marker + ".", StringComparison.Ordinal)
                || scriptName.StartsWith(marker + "+", StringComparison.Ordinal)
                // 只有方法表的转储里嵌套类型不带外层名：`<ReturnSelf>d__2<object>$$MoveNext`。
                || scriptName.StartsWith(marker + "<", StringComparison.Ordinal)
                || Normalize(scriptName).StartsWith(Normalize(marker) + ".", StringComparison.Ordinal)
                || StartsWithTypeMarker(scriptName, marker))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 外层方法声明类型对 script.json 闭包名。
    /// <c>ListPool&lt;UIVertex&gt;</c> 的嵌套编译器类型写成
    /// <c>ListPool.&lt;&gt;c&lt;UIVertex&gt;$$b__3_0</c>，不是
    /// <c>ListPool&lt;UIVertex&gt;.&lt;&gt;c</c>。整段 enclosing 当子串会漏；
    /// 有实参时每个实参都要出现，避免收进 FullySharedGeneric 那份。
    /// </summary>
    public static bool ScriptMentionsEnclosing(string scriptName, string enclosing)
    {
        if (string.IsNullOrEmpty(scriptName) || string.IsNullOrEmpty(enclosing))
        {
            return false;
        }

        if (ContainsNormalized(scriptName, enclosing) || ScriptMentionsType(scriptName, enclosing))
        {
            return MentionsGenericArguments(scriptName, enclosing);
        }

        var outer = OuterGenericName(enclosing);
        return !string.IsNullOrEmpty(outer)
            && (ScriptMentionsType(scriptName, outer) || StartsWithTypePrefix(scriptName, outer))
            && MentionsGenericArguments(scriptName, enclosing);
    }

    private static string OuterGenericName(string enclosing)
    {
        var open = IndexOfGenericArgumentList(enclosing);
        var outer = open > 0 ? enclosing[..open] : GenericDefinitionName(enclosing);
        var tick = outer.LastIndexOf('`');
        return tick > 0 ? outer[..tick] : outer;
    }

    private static bool StartsWithTypePrefix(string scriptName, string outer) =>
        scriptName.StartsWith(outer + ".", StringComparison.Ordinal)
        || scriptName.StartsWith(outer + "+", StringComparison.Ordinal)
        || scriptName.Contains("." + outer + ".", StringComparison.Ordinal)
        || scriptName.Contains("." + outer + "+", StringComparison.Ordinal)
        || Normalize(scriptName).StartsWith(Normalize(outer) + ".", StringComparison.Ordinal)
        || Normalize(scriptName).Contains("." + Normalize(outer) + ".", StringComparison.Ordinal);

    private static bool MentionsGenericArguments(string scriptName, string enclosing)
    {
        var open = IndexOfGenericArgumentList(enclosing);
        if (open < 0 || enclosing[^1] != '>')
        {
            return true;
        }

        foreach (var argument in TopLevelGenericArguments(enclosing[open..]))
        {
            var simple = NestedSimpleName(argument.Trim());
            if (string.IsNullOrEmpty(simple) || !ContainsNormalized(scriptName, simple))
            {
                return false;
            }
        }

        return true;
    }

    private static IEnumerable<string> TopLevelGenericArguments(string brackets)
    {
        if (brackets.Length < 2 || brackets[0] != '<' || brackets[^1] != '>')
        {
            yield break;
        }

        var inner = brackets[1..^1];
        var depth = 0;
        var start = 0;
        for (var index = 0; index < inner.Length; index++)
        {
            var character = inner[index];
            if (character == '<')
            {
                depth++;
                continue;
            }

            if (character == '>')
            {
                depth--;
                continue;
            }

            if (character != ',' || depth != 0)
            {
                continue;
            }

            yield return inner[start..index];
            start = index + 1;
        }

        yield return inner[start..];
    }

    /// <summary>
    /// 根类型在 script.json 里是 <c>CellObject$$&lt;Foo&gt;b__9_0</c>，前面没有
    /// <c>.</c> / <c>+</c>。只认「整段名字以 <c>Type$$</c> 开头」，避免
    /// <c>Npc$$</c> 误配 <c>PrisonerNpc$$</c>。
    /// </summary>
    private static bool StartsWithTypeMarker(string scriptName, string marker)
    {
        var prefix = marker + "$$";
        return scriptName.StartsWith(prefix, StringComparison.Ordinal)
            || Normalize(scriptName).StartsWith(Normalize(prefix), StringComparison.Ordinal);
    }

    private static IEnumerable<string> TypeMarkers(string typeName)
    {
        var simple = NestedSimpleName(typeName);
        foreach (var variant in ArityVariants(simple))
        {
            yield return variant;
        }
    }

    /// <summary>
    /// metadata 里是 <c>&lt;&gt;c__2`1</c>，script.json 是
    /// <c>TagHolder.&lt;&gt;c__2&lt;object&gt;$$b__2_0</c>。比较时剥掉 arity 后缀，
    /// 才能对上泛型显示类上的无捕获 lambda。
    /// </summary>
    private static IEnumerable<string> ArityVariants(string name)
    {
        yield return name;
        var tick = name.IndexOf('`', StringComparison.Ordinal);
        if (tick > 0)
        {
            yield return name[..tick];
        }

        var normalized = Normalize(name);
        if (!string.Equals(normalized, name, StringComparison.Ordinal))
        {
            yield return normalized;
        }

        var normalizedTick = normalized.IndexOf('`', StringComparison.Ordinal);
        if (normalizedTick > 0)
        {
            yield return normalized[..normalizedTick];
        }
    }

    /// <summary>
    /// <c>&lt;.ctor&gt;b__33_0</c> 与 dump 里的 <c>$$b__33_0</c> 对上的那一段。
    /// </summary>
    public static string ClosureOrdinal(string methodName)
    {
        var index = methodName.IndexOf("b__", StringComparison.Ordinal);
        return index >= 0 ? methodName[index..] : methodName;
    }

    /// <summary>
    /// 编译器生成的闭包方法：<c>&lt;Foo&gt;b__1_0</c>，il2cpp 洗成
    /// <c>_Foo_b__1_0</c>。源码里没有这个成员。
    /// </summary>
    public static bool IsClosureMethodName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = NestedSimpleName(name);
        var index = simple.IndexOf("b__", StringComparison.Ordinal);
        if (index < 0)
        {
            return false;
        }

        return simple[0] is '<' or '_' || simple.Contains('>');
    }

    /// <summary>
    /// 局部函数 <c>&lt;M&gt;g__Name|k_0</c>，il2cpp 洗成 <c>_M_g__Name_k_0</c>。源码里没有这个成员。
    /// </summary>
    public static bool IsLocalFunctionMethodName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = NestedSimpleName(name);
        var index = simple.IndexOf("g__", StringComparison.Ordinal);
        return index > 0 && simple[0] is '<' or '_' && (simple.Contains('|') || simple.Contains('>') || simple[index - 1] is '_' or '>');
    }

    /// <summary>
    /// 编译器为 lambda / 局部函数 / async 包装 / 迭代器 finally 生成的方法：源码里没有，折叠成功就不该出现，
    /// 没折成功而代码还在引用时才保留。
    /// </summary>
    public static bool IsCompilerGeneratedMethodName(string? name) =>
        IsClosureMethodName(name)
        || IsLocalFunctionMethodName(name)
        || Semantics.DisplayClassLambdaFolding.IsAsyncWrapperMethod(name)
        || IsIteratorFinallyMethod(name);

    /// <summary>
    /// 嵌套显示类指向外层的字段：<c>&lt;&gt;8__locals1</c>，il2cpp 洗完是
    /// <c>CS___8__locals1</c> / <c>__8__locals1</c>。任意游戏的编译器都用这个名字。
    /// </summary>
    public static bool IsHoistedEnclosingLocals(string? name) =>
        !string.IsNullOrEmpty(name) && ContainsNormalized(name, "8__locals");

    public static bool IsIteratorStateField(string? name)
    {
        if (string.IsNullOrEmpty(name)) return false;
        var simple = NestedSimpleName(name);
        return MatchesCompilerFieldMarker(simple, "1__state", requireTrailingDigits: false)
            || simple is "$PC" or "_PC" or "U24PC";
    }

    public static bool IsIteratorCurrentField(string? name)
    {
        if (string.IsNullOrEmpty(name)) return false;
        var simple = NestedSimpleName(name);
        return MatchesCompilerFieldMarker(simple, "2__current", requireTrailingDigits: false)
            || simple is "$current" or "_current" or "U24current";
    }

    public static bool IsIteratorDisposingField(string? name)
    {
        if (string.IsNullOrEmpty(name)) return false;
        var simple = NestedSimpleName(name);
        return simple is "$disposing" or "_disposing" or "U24disposing";
    }

    public static bool IsOuterThisField(string? name)
    {
        if (string.IsNullOrEmpty(name)) return false;
        var simple = NestedSimpleName(name);
        return MatchesCompilerFieldMarker(simple, "4__this", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "f__this", requireTrailingDigits: false)
            || simple is "$this" or "_this" or "U24this";
    }

    public static bool IsStateMachineField(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = NestedSimpleName(name);
        return IsIteratorStateField(simple)
            || IsOuterThisField(simple)
            || IsIteratorDisposingField(simple)
            || MatchesCompilerFieldMarker(simple, "t__builder", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "u__", requireTrailingDigits: true)
            || MatchesCompilerFieldMarker(simple, "t__stack", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "v__promiseOfValueOrEnd", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "w__disposeMode", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "l__initialThreadId", requireTrailingDigits: false)
            || MatchesCompilerFieldMarker(simple, "x__combinedTokens", requireTrailingDigits: false);
    }

    private static bool MatchesCompilerFieldMarker(string simple, string marker, bool requireTrailingDigits)
    {
        var index = simple.IndexOf(marker, StringComparison.Ordinal);
        if (index < 0)
        {
            return false;
        }

        var after = index + marker.Length;
        if (requireTrailingDigits)
        {
            if (after >= simple.Length)
            {
                return false;
            }

            for (var i = after; i < simple.Length; i++)
            {
                if (!char.IsAsciiDigit(simple[i]))
                {
                    return false;
                }
            }
        }
        else if (after != simple.Length)
        {
            return false;
        }

        if (index == 0)
        {
            return true;
        }

        var prefix = simple.AsSpan(0, index);
        if (prefix[0] == '<' && prefix[^1] == '>')
        {
            return true;
        }

        if (prefix.Equals("CS$<>", StringComparison.Ordinal)
            || prefix.Equals("CS___", StringComparison.Ordinal))
        {
            return true;
        }

        foreach (var ch in prefix)
        {
            if (ch is not ('_' or '$' or '<' or '>'))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 编译器给跨 yield / await 的 foreach 枚举器、using 资源生成的 <c>&lt;&gt;7__wrapN</c>：它是一个没有用户名的局部，
    /// 不是状态机协议——写它的是用户代码（取枚举器、赋资源），不能当簿记删掉，读它的也要落到同一个局部上。
    /// </summary>
    public static bool IsWrapField(string? name) =>
        !string.IsNullOrEmpty(name)
        && MatchesCompilerFieldMarker(NestedSimpleName(name), "7__wrap", requireTrailingDigits: true);

    /// <summary>
    /// 编译器给 foreach / using 生成的 <c>&lt;&gt;m__Finally1</c>，il2cpp 洗完是
    /// <c>__m__Finally1</c>。源码里没有这个方法。
    /// </summary>
    public static bool IsIteratorFinallyMethod(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = NestedSimpleName(name);
        var mark = simple.IndexOf("m__Finally", StringComparison.Ordinal);
        if (mark < 0)
        {
            return false;
        }

        for (var index = mark + "m__Finally".Length; index < simple.Length; index++)
        {
            if (!char.IsDigit(simple[index]))
            {
                return false;
            }
        }

        return mark == 0
            || simple[mark - 1] is '_' or '>' or '<';
    }

    /// <summary>
    /// 状态机 / 显示类字段对应的用户名：形参原名，或 <c>&lt;gameObject&gt;5__2</c>
    /// / <c>_gameObject_5__2</c> 里那一段。协议字段没有用户名。
    /// </summary>
    public static string? UserCaptureName(string? fieldName)
    {
        if (string.IsNullOrEmpty(fieldName)
            || IsStateMachineField(fieldName)
            || IsHoistedEnclosingLocals(fieldName)
            || IsIteratorCurrentField(fieldName)
            || IsWrapField(fieldName))
        {
            return null;
        }

        var simple = NestedSimpleName(fieldName);
        // 迭代器参数副本字段：Roslyn `<>3__<paramName>`（`__3__<paramName>`）或 Mono `<$><paramName>`（`___<paramName>`）。
        if (simple.StartsWith("<>3__", StringComparison.Ordinal))
        {
            var paramName = simple["<>3__".Length..];
            return string.IsNullOrEmpty(paramName) ? null : paramName;
        }

        if (simple.StartsWith("__3__", StringComparison.Ordinal))
        {
            var paramName = simple["__3__".Length..];
            return string.IsNullOrEmpty(paramName) ? null : paramName;
        }

        if (simple.StartsWith("<$>", StringComparison.Ordinal))
        {
            var paramName = simple["<$>".Length..];
            return string.IsNullOrEmpty(paramName) ? null : paramName;
        }

        // 状态机抬升局部字段：`<name>5__N`（原样）或 `_name_5__N`（il2cpp 规范化后），以及 Mono `<name>__N`（`_name___N`）。
        var raw5 = simple.IndexOf(">5__", StringComparison.Ordinal);
        if (raw5 > 1 && simple[0] == '<')
        {
            var hoisted = simple[1..raw5];
            return string.IsNullOrEmpty(hoisted) ? null : hoisted;
        }

        var monoRaw = simple.IndexOf(">__", StringComparison.Ordinal);
        if (monoRaw > 1 && simple[0] == '<' && monoRaw + 3 < simple.Length && char.IsAsciiDigit(simple[monoRaw + 3]))
        {
            var hoisted = simple[1..monoRaw];
            return string.IsNullOrEmpty(hoisted) ? null : hoisted;
        }

        var normalized = Normalize(simple);
        var mark = normalized.IndexOf("_5__", StringComparison.Ordinal);
        if (mark > 1 && normalized[0] == '_')
        {
            var hoisted = normalized[1..mark];
            return string.IsNullOrEmpty(hoisted) ? null : hoisted;
        }

        var monoNorm = normalized.IndexOf("___", StringComparison.Ordinal);
        if (monoNorm > 1 && normalized[0] == '_' && monoNorm + 3 < normalized.Length && char.IsAsciiDigit(normalized[monoNorm + 3]))
        {
            var hoisted = normalized[1..monoNorm];
            return string.IsNullOrEmpty(hoisted) ? null : hoisted;
        }

        var legacyMark = normalized.IndexOf("5__", StringComparison.Ordinal);
        if (legacyMark > 0)
        {
            var core = normalized[..legacyMark].Trim('_');
            return string.IsNullOrEmpty(core) ? null : core;
        }

        // 普通捕获字段（例如 `_Time`、`_AnimDuration`、`delay`）保持原名，绝不 Trim('_')。
        return string.IsNullOrEmpty(simple) ? null : simple;
    }
}
