using System.Collections.Immutable;

namespace Khymics.Decompiler.Model;

public readonly record struct TypeKey(
    string Assembly,
    string Namespace,
    string Name,
    ImmutableArray<TypeKey> GenericArguments = default)
{

    /// <summary>
    /// 内容相等：ImmutableArray 的默认相等按**底层数组引用**比较 ⇒ 内容相同的两个 TypeKey
    /// 判定不等、哈希也不同 ⇒ Dictionary/HashSet 出现重复键（"唯一候选"失灵 ⇒ 残差与误解析），
    /// 且枚举顺序取决于哪个实例先被插入（受分配影响 ⇒ 多一次分配就翻面）。
    /// 实测（game_1）：修前"加一行惰性打印"会把探针 34 变 12；修后 A/B 完全一致，
    /// 且 `AnalyticsSystem` 的 `_oneTimeEventSentIds`（元数据里是 `List<string>`）不再被解析成 `List<object>`。
    /// </summary>
    public bool Equals(TypeKey other) =>
        string.Equals(Assembly, other.Assembly, StringComparison.Ordinal)
        && string.Equals(Namespace, other.Namespace, StringComparison.Ordinal)
        && string.Equals(Name, other.Name, StringComparison.Ordinal)
        && Arguments.AsSpan().SequenceEqual(other.Arguments.AsSpan());

    public override int GetHashCode()
    {
        // 廉价哈希，且与 Equals 保持一致（相等 ⇒ 同哈希）：只哈希三个字符串与参数**个数**。
        // 参数内容不同的键只会碰撞（由 Equals 兜底），不再遍历 Arguments——那是热路径上的大头
        // （实测：遍历版让 g3 满额导出从约 25 分钟涨到 70 分钟量级）。
        var hash = new HashCode();
        hash.Add(Assembly, StringComparer.Ordinal);
        hash.Add(Namespace, StringComparer.Ordinal);
        hash.Add(Name, StringComparer.Ordinal);
        hash.Add(Arguments.Length);
        return hash.ToHashCode();
    }

    public ImmutableArray<TypeKey> Arguments =>
        GenericArguments.IsDefault ? [] : GenericArguments;

    public bool IsConstructed => Arguments.Length > 0;

    /// <summary>
    /// 去掉实参之后的键，拼法原样（名字不动：反引号写在哪一段决定实参归哪一层，发射和按名字查定义都看它）。
    /// 名字上没写元数的拼法（打印形拆出来的 <c>("…Tasks", "Task", [T])</c>）去掉实参之后和同名的非泛型类型是同一把键，
    /// 元数就丢了：拿去查定义可以，**判是不是同一个定义要用带实参的原键**（<see cref="SameDefinition(TypeKey, TypeKey)"/> 本来就不看实参是什么）。
    /// </summary>
    public TypeKey Definition =>
        IsConstructed ? new TypeKey(Assembly, Namespace, Name) : this;

    /// <summary>
    /// 类型形参的个数，连外层的一起算（实例的实参表就是这么排的）。带实参的键看实参个数；名字末尾打印着实参的
    /// （<c>Enumerator&lt;object&gt;</c>）数那一组；否则是名字和命名空间位（嵌套类型的外层全名）上反引号元数之和
    /// （<c>("…Generic.Dictionary`2", "Enumerator")</c> 是 2）。什么都没写的是 0：非泛型。
    /// </summary>
    public int Arity
    {
        get
        {
            if (Arguments.Length > 0)
            {
                return Arguments.Length;
            }

            var name = Name ?? string.Empty;
            var ns = Namespace ?? string.Empty;
            var head = TrimTrailingArguments(name);
            var nameArity = head.Length != name.Length
                ? CountTopLevelTypeArguments(name.AsSpan(head.Length + 1, name.Length - head.Length - 2))
                : WrittenArity(name);
            var nsArity = WrittenArity(ns) + PrintedGenericArity(ns);
            return nsArity + nameArity;
        }
    }

    private static int CountTopLevelTypeArguments(ReadOnlySpan<char> inner)
    {
        if (inner.IsEmpty)
        {
            return 0;
        }

        var angleDepth = 0;
        var bracketDepth = 0;
        var count = 1;
        foreach (var character in inner)
        {
            switch (character)
            {
                case '<':
                    angleDepth++;
                    break;
                case '>':
                    angleDepth--;
                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    bracketDepth--;
                    break;
                case ',' when angleDepth == 0 && bracketDepth == 0:
                    count++;
                    break;
            }
        }

        return count;
    }

    private static int PrintedGenericArity(string text)
    {
        if (!text.Contains('<', StringComparison.Ordinal))
        {
            return 0;
        }

        var total = 0;
        var index = 0;
        while (index < text.Length)
        {
            if (text[index] == '<' && index > 0 && text[index - 1] != '.')
            {
                var depth = 0;
                var end = index;
                for (; end < text.Length; end++)
                {
                    if (text[end] == '<') depth++;
                    else if (text[end] == '>')
                    {
                        depth--;
                        if (depth == 0) break;
                    }
                }

                if (end < text.Length && depth == 0)
                {
                    total += CountTopLevelTypeArguments(text.AsSpan(index + 1, end - index - 1));
                    index = end + 1;
                    continue;
                }
            }

            index++;
        }

        return total;
    }

    private static int WrittenArity(string? text)
    {
        var total = 0;
        for (var tick = text?.IndexOf('`') ?? -1; tick >= 0; tick = text!.IndexOf('`', tick + 1))
        {
            var end = tick + 1;
            while (end < text!.Length && char.IsAsciiDigit(text[end]))
            {
                end++;
            }

            if (end > tick + 1
                && SafeNumerics.TryParseAsciiInt32(text.AsSpan(tick + 1, end - tick - 1), out var parsedArity))
            {
                total += parsedArity;
            }
        }

        return total;
    }

    public string FullName =>
        string.IsNullOrEmpty(Namespace) ? Name : $"{Namespace}.{Name}";

    public override string ToString() => $"{Assembly}:{FullName}";

    /// <summary>
    /// 识别 BCL 核心库程序集别名（Unity 2020 的 <c>mscorlib.dll</c>、Unity 6000 / .NET Core 的
    /// <c>System.Private.CoreLib</c>、<c>netstandard</c>、<c>System.Runtime</c>）。
    /// </summary>
    public static bool IsCoreLibAssembly(string? assembly)
    {
        if (string.IsNullOrEmpty(assembly))
        {
            return false;
        }

        var stem = assembly.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? assembly[..^4]
            : assembly;
        return stem.Equals("mscorlib", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("netstandard", StringComparison.OrdinalIgnoreCase)
            || stem.Equals("System.Runtime", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>两个程序集名是否等价（忽略 <c>.dll</c> 后缀，且核心库别名互相视作等价）。</summary>
    public static bool SameAssemblyOrCoreLib(string? left, string? right)
    {
        if (string.Equals(left, right, StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        if (IsCoreLibAssembly(left) && IsCoreLibAssembly(right))
        {
            return true;
        }

        if (string.IsNullOrEmpty(left) || string.IsNullOrEmpty(right))
        {
            return false;
        }

        var leftStem = left.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? left[..^4] : left;
        var rightStem = right.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? right[..^4] : right;
        return string.Equals(leftStem, rightStem, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>
    /// 同一个类型定义：全名相同，类型形参的个数（<see cref="Arity"/>）也相同。嵌套类型的命名空间位写的是外层类型全名，metadata 一侧带
    /// 反引号 arity（<c>System.Collections.Generic.List`1</c>），script.json 一侧没有（<c>…List</c>）；全名去掉反引号再比，
    /// 元数另外比。同名不同元数的是两个类型（Task / Task`1、Action / Action`1…`16、ValueTuple`2…`8、Nullable / Nullable`1）：
    /// 以前只比剥掉元数的全名，这些全判成同一个定义，按字段名对拷贝、认内联访问器、算可赋值的各趟就把一个类型的成员安到另一个上
    /// （UniTask.AsAsyncUnitUniTask 把 <c>UniTask&lt;AsyncUnit&gt;</c> 的两次字段写认成了从非泛型 <c>this</c> 整颗拷过来）。
    /// </summary>
    public static bool SameDefinition(TypeKey left, TypeKey right)
    {
        if (string.Equals(left.Name, right.Name, StringComparison.Ordinal)
            && string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal))
        {
            // 名字一字不差时元数只可能差在实参上：一边带、一边不带，名字上又没写（`("…", "UniTask", [T])` 对非泛型的 `UniTask`）。
            return left.Arguments.Length == right.Arguments.Length || left.Arity == right.Arity;
        }

        // 嵌套类型的三种拼法说的是同一个定义：
        //   ("System.Collections.Generic.List`1", "Enumerator")            metadata
        //   ("System.Collections.Generic", "List.Enumerator") + [object]   script.json 的外层.内层，实参在键上
        //   ("System.Collections.Generic.List", "Enumerator<object>")      打印形（实参写在名字里）
        // 全名去掉反引号 arity 与名字末尾的 <…> 后比，元数各按各的写法数。
        return string.Equals(CanonicalFullName(left), CanonicalFullName(right), StringComparison.Ordinal)
            && left.Arity == right.Arity;
    }

    private static string CanonicalFullName(TypeKey key)
    {
        // default(TypeKey) 的字串是 null。
        var name = TrimTrailingArguments(key.Name ?? string.Empty);
        var ns = StripPrintedArguments(key.Namespace ?? string.Empty);
        var full = string.IsNullOrEmpty(ns) ? name : $"{ns}.{name}";
        return StripArity(full);
    }

    private static string StripPrintedArguments(string text)
    {
        if (!text.Contains('<', StringComparison.Ordinal))
        {
            return text;
        }

        var sb = new System.Text.StringBuilder(text.Length);
        var index = 0;
        while (index < text.Length)
        {
            if (text[index] == '<' && index > 0 && text[index - 1] != '.')
            {
                var depth = 0;
                var end = index;
                for (; end < text.Length; end++)
                {
                    if (text[end] == '<') depth++;
                    else if (text[end] == '>')
                    {
                        depth--;
                        if (depth == 0) break;
                    }
                }

                if (end < text.Length && depth == 0)
                {
                    index = end + 1;
                    continue;
                }
            }

            sb.Append(text[index]);
            index++;
        }

        return sb.ToString();
    }

    /// <summary>
    /// 去掉名字末尾那组打印出来的实参 <c>&lt;…&gt;</c>（从末尾配对尖括号）。编译器生成的名字自己就以 <c>&lt;</c> 打头：
    /// <c>&lt;&gt;c__DisplayClass2_0&lt;object&gt;</c> 的头是 <c>&lt;&gt;c__DisplayClass2_0</c>，第一个 <c>&lt;</c> 不是实参表
    /// （以前按第一个 <c>&lt;</c> 剥，剥不动，共享泛型里显示类构造的方法键与显示类的定义对不上）。
    /// </summary>
    private static string TrimTrailingArguments(string name)
    {
        if (!name.EndsWith('>'))
        {
            return name;
        }

        var depth = 0;
        for (var index = name.Length - 1; index > 0; index--)
        {
            if (name[index] == '>')
            {
                depth++;
            }
            else if (name[index] == '<' && --depth == 0)
            {
                return name[..index];
            }
        }

        return name;
    }

    private static string StripArity(string text)
    {
        if (text.IndexOf('`') < 0)
        {
            return text;
        }

        var builder = new System.Text.StringBuilder(text.Length);
        for (var index = 0; index < text.Length; index++)
        {
            if (text[index] == '`')
            {
                while (index + 1 < text.Length && char.IsDigit(text[index + 1]))
                {
                    index++;
                }

                continue;
            }

            builder.Append(text[index]);
        }

        return builder.ToString();
    }
}

public readonly record struct MethodKey(
    TypeKey DeclaringType,
    string Name,
    uint? Token = null,
    int GenericArity = 0,
    ImmutableArray<TypeKey> GenericArguments = default)
{
    public ImmutableArray<TypeKey> Arguments =>
        GenericArguments.IsDefault ? [] : GenericArguments;

    public bool IsConstructed => Arguments.Length > 0;

    /// <summary>泛型实参按内容比（默认的相等比的是 ImmutableArray 里那个数组对象，同一个方法的两把键就成了不相等）。</summary>
    public bool Equals(MethodKey other) =>
        DeclaringType == other.DeclaringType
        && string.Equals(Name, other.Name, StringComparison.Ordinal)
        && Token == other.Token
        && GenericArity == other.GenericArity
        && Arguments.SequenceEqual(other.Arguments);

    public override int GetHashCode() => HashCode.Combine(DeclaringType, Name, Token, GenericArity, Arguments.Length);

    public override string ToString() =>
        Token is null
            ? $"{DeclaringType}::{Name}`{GenericArity}"
            : $"{DeclaringType}::{Name}`{GenericArity}[0x{Token:X8}]";
}

public readonly record struct FieldKey(
    TypeKey DeclaringType,
    string Name,
    uint? Token = null)
{
    /// <summary>
    /// 严格结构相等（含 <see cref="Token"/>），保证传递性与哈希契约一致；
    /// 允许任意一侧缺失 <see cref="Token"/> 的成对匹配请显式调用 <see cref="TokenCompatibleEquals"/> 或 <see cref="SameDefinition"/>，
    /// 忽略 <see cref="Token"/> 的集合比较请使用 <see cref="ByDeclaringAndName"/>。
    /// </summary>
    public bool Equals(FieldKey other) =>
        DeclaringType == other.DeclaringType
        && string.Equals(Name, other.Name, StringComparison.Ordinal)
        && Token == other.Token;

    public override int GetHashCode() => HashCode.Combine(DeclaringType, Name, Token);

    /// <summary>按 <c>(DeclaringType, Name)</c> 匹配且在任一侧缺失 <see cref="Token"/> 时视为兼容的成对比较（非传递，不可用于哈希集合）。</summary>
    public static bool TokenCompatibleEquals(FieldKey left, FieldKey right) =>
        left.DeclaringType == right.DeclaringType
        && string.Equals(left.Name, right.Name, StringComparison.Ordinal)
        && (left.Token is null || right.Token is null || left.Token == right.Token);

    /// <summary>按 <c>(DeclaringType, Name)</c> 忽略 <see cref="Token"/> 的传递相等比较器。</summary>
    public static IEqualityComparer<FieldKey> ByDeclaringAndName { get; } = new DeclaringAndNameEqualityComparer();

    private sealed class DeclaringAndNameEqualityComparer : IEqualityComparer<FieldKey>
    {
        public bool Equals(FieldKey x, FieldKey y) =>
            x.DeclaringType == y.DeclaringType
            && string.Equals(x.Name, y.Name, StringComparison.Ordinal);

        public int GetHashCode(FieldKey obj) => HashCode.Combine(obj.DeclaringType, obj.Name);
    }

    /// <summary>
    /// 同一个字段定义，声明类型的拼法可以不一样（嵌套类型有的路径只写短名 <c>Settings</c>）：两边都有 token 且在同一程序集时看 token，否则看声明类型是不是同一个定义。
    /// </summary>
    public static bool SameDefinition(FieldKey left, FieldKey right) =>
        left.Name == right.Name
        && (left.Token is { } a && right.Token is { } b && TypeKey.SameAssemblyOrCoreLib(left.DeclaringType.Assembly, right.DeclaringType.Assembly)
            ? a == b
            : TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType));

    public override string ToString() =>
        Token is null
            ? $"{DeclaringType}::{Name}"
            : $"{DeclaringType}::{Name}[0x{Token:X8}]";
}
