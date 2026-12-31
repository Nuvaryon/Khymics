using System.Globalization;
using System.Linq;
using System.Text;
using Khymics.Decompiler.Model;
using Microsoft.CodeAnalysis.CSharp;

namespace Khymics.Decompiler.Emit;

internal static class CSharpNames
{
    public static string Identifier(string? value, string fallback = "unknown")
    {
        if (string.IsNullOrEmpty(value))
        {
            value = string.IsNullOrEmpty(fallback) ? "unknown" : fallback;
        }
        else if (value.Length > 1 && value[0] == '@')
        {
            if (SyntaxFacts.GetKeywordKind(value[1..]) != SyntaxKind.None)
            {
                // 已转义的 C# 关键字标识符（如 `@default`）再次清洗时必须保持幂等，不能把前导 `@` 刷成 `_`（`_default`）。
                value = value[1..];
            }
            else if (IsPlainNonFormatIdentifierPart(value.AsSpan(1)))
            {
                value = "_" + value[1..];
            }
        }

        var isCompilerSyntax = IsCompilerGeneratedStructure(value);
        var builder = new StringBuilder(value.Length + 4);
        for (var i = 0; i < value.Length; i++)
        {
            var ch = value[i];
            if (ch == '_')
            {
                builder.Append('_');
                continue;
            }

            if (isCompilerSyntax && ch is '<' or '>' or '|' or '=' or '.' or '-' or '$')
            {
                builder.Append('_');
                continue;
            }

            // IL 织入器（如 Mirror weaver `_Read_Mirror.ReadyMessage`）或外部元数据段之间的单点号/连字符（`my-type`）按习惯归一为 `_`。
            if (ch is '.' or '-'
                && i > 0
                && i + 1 < value.Length
                && value[i - 1] != ch
                && value[i + 1] != ch
                && IsPlainNonFormatChar(value[i - 1])
                && IsPlainNonFormatChar(value[i + 1]))
            {
                builder.Append('_');
                continue;
            }

            var category = CharUnicodeInfo.GetUnicodeCategory(ch);
            // Roslyn 的 SyntaxFacts.IsIdentifierPartCharacter 对 UnicodeCategory.Format (Cf，如 \u200B..\u206F, \uFEFF) 返回 true，
            // 但编译器在计算 Identifier.ValueText 时会把全部 Cf 字符剥除，导致混淆器生成的不同 Cf 序列全部碰撞到同一名字（CS0102）。
            // 对 Cf/Cc/Cs/Co/Cn/So/Sm/Sk/Sc（含混淆器 `$a`）、标点与空白统一采用单射 `_uXXXX` 编码。
            if (!RequiresBijectiveHexEscape(ch, category))
            {
                if (builder.Length == 0
                    ? SyntaxFacts.IsIdentifierStartCharacter(ch)
                    : SyntaxFacts.IsIdentifierPartCharacter(ch))
                {
                    builder.Append(ch);
                    continue;
                }

                if (builder.Length == 0 && SyntaxFacts.IsIdentifierPartCharacter(ch))
                {
                    // 能当标识符的一部分、只是不能打头（数字）：前面垫一个下划线，字符留着（`2` 写成 `_2`）。
                    builder.Append('_').Append(ch);
                    continue;
                }
            }

            builder.Append("_u").Append(((int)ch).ToString("X4", CultureInfo.InvariantCulture));
        }

        if (builder.Length == 0 || !SyntaxFacts.IsIdentifierStartCharacter(builder[0]) || CharUnicodeInfo.GetUnicodeCategory(builder[0]) == UnicodeCategory.Format)
        {
            builder.Insert(0, '_');
        }

        // 清洗不能造出 `_`：C# 里它是弃元，作用域里一旦有个叫 `_` 的声明，所有 `_ = x` 都绑到它头上（CS0122）。
        // 源码里本来就叫 `_` 的（lambda 形参）不动。
        if (builder.Length == 1 && builder[0] == '_' && value != "_")
        {
            builder.Append('_');
        }

        var result = builder.ToString();
        return SyntaxFacts.GetKeywordKind(result) != SyntaxKind.None
            ? $"@{result}"
            : result;
    }

    private static bool IsPlainNonFormatChar(char ch) =>
        !RequiresBijectiveHexEscape(ch, CharUnicodeInfo.GetUnicodeCategory(ch))
        && SyntaxFacts.IsIdentifierPartCharacter(ch);

    private static bool IsPlainNonFormatIdentifierPart(ReadOnlySpan<char> span)
    {
        if (span.IsEmpty)
        {
            return false;
        }

        for (var i = 0; i < span.Length; i++)
        {
            if (!IsPlainNonFormatChar(span[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsCompilerGeneratedStructure(string value)
    {
        if (value.Length == 0)
        {
            return false;
        }

        if (value[0] == '<' && value.Contains('>'))
        {
            return true;
        }

        if (value is ".ctor" or ".cctor")
        {
            return true;
        }

        if (value.StartsWith("__StaticArrayInitTypeSize", StringComparison.Ordinal)
            || value.StartsWith("$BurstDirectCallInitializer", StringComparison.Ordinal)
            || value.StartsWith("CS$<>", StringComparison.Ordinal))
        {
            return true;
        }

        return false;
    }

    private static bool RequiresBijectiveHexEscape(char ch, UnicodeCategory category) =>
        ch == '$'
        || category is UnicodeCategory.Format
            or UnicodeCategory.Control
            or UnicodeCategory.Surrogate
            or UnicodeCategory.PrivateUse
            or UnicodeCategory.OtherNotAssigned
            or UnicodeCategory.OtherSymbol
            or UnicodeCategory.MathSymbol
            or UnicodeCategory.ModifierSymbol
            or UnicodeCategory.CurrencySymbol
            or UnicodeCategory.SpaceSeparator
            or UnicodeCategory.LineSeparator
            or UnicodeCategory.ParagraphSeparator
            or UnicodeCategory.OtherPunctuation
            or UnicodeCategory.OpenPunctuation
            or UnicodeCategory.ClosePunctuation
            or UnicodeCategory.DashPunctuation
            or UnicodeCategory.InitialQuotePunctuation
            or UnicodeCategory.FinalQuotePunctuation;

    /// <summary>C# 保留字（写成标识符要加 @）。</summary>
    public static bool IsKeyword(string name) => SyntaxFacts.GetKeywordKind(name) != SyntaxKind.None;

    /// <summary>
    /// Il2CppDumper / script.json 把共享泛型实例写成 <c>Foo_object_</c>。
    /// 那是 <c>Foo&lt;T&gt;</c> 的共享方法名，不是源码标识符。
    /// </summary>
    public static string? StripSharedGenericSuffix(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return name;
        }

        // metadata usage / 语义 DisplayName：Foo<object>。Identifier 会把尖括号收成
        // Foo_object_，必须先剥掉共享实例后缀。
        if (name.EndsWith("<object>", StringComparison.Ordinal) && name.Length > 8)
        {
            return name[..^8];
        }

        // script.json 里泛型方法实例写成 `Start<GameManager.<Load>d__13>`：末尾配平的一组尖括号是类型实参，
        // 发射层另按 MethodKey.GenericArguments 补，这里只留方法名。开头就是 `<` 的（`<Foo>b__0`）不是实例化。
        if (name.EndsWith('>') && TrailingInstantiationStart(name) is { } open && open > 0)
        {
            return name[..open];
        }

        if (name.EndsWith("_object_", StringComparison.Ordinal) && name.Length > 8)
        {
            return name[..^8];
        }

        return name;
    }

    /// <summary>
    /// script / 共享实例把 <c>Foo&lt;T&gt;</c> 写成 <c>Foo&lt;object&gt;</c> /
    /// <c>Foo_object_</c>。那是一参泛型，不是源码标识符上的 arity 0。
    /// </summary>
    public static int OpenGenericArity(MethodKey method)
    {
        if (method.GenericArity > 0)
        {
            return method.GenericArity;
        }

        if (method.IsConstructed)
        {
            return method.Arguments.Length;
        }

        var tail = TrailingSegment(method.Name);
        return HasSharedObjectSuffix(tail) ? 1 : PrintedArity(tail);
    }

    public static int OpenGenericArity(TypeKey type)
    {
        if (type.IsConstructed)
        {
            return type.Arguments.Length;
        }

        var total = 0;
        if (!string.IsNullOrEmpty(type.Namespace))
        {
            total += SumSegmentArities(type.Namespace);
        }

        if (!string.IsNullOrEmpty(type.Name))
        {
            total += SumSegmentArities(type.Name);
        }

        return total;
    }

    private static int SumSegmentArities(string value)
    {
        var total = 0;
        foreach (var segment in SplitTopLevelSegments(value))
        {
            if (HasSharedObjectSuffix(segment))
            {
                total += 1;
                continue;
            }

            if (PrintedArity(segment) is > 0 and var printed)
            {
                total += printed;
                continue;
            }

            var tick = segment.LastIndexOf('`');
            if (tick > 0
                && tick + 1 < segment.Length
                && int.TryParse(segment[(tick + 1)..], System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var arity))
            {
                total += Math.Max(arity, 0);
            }
        }

        return total;
    }

    private static IEnumerable<string> SplitTopLevelSegments(string value)
    {
        var depth = 0;
        var start = 0;
        for (var i = 0; i < value.Length; i++)
        {
            switch (value[i])
            {
                case '<':
                    depth++;
                    break;
                case '>' when depth > 0:
                    depth--;
                    break;
                case '.' or '+' when depth == 0:
                    if (i > start)
                    {
                        yield return value[start..i];
                    }

                    start = i + 1;
                    break;
            }
        }

        if (start < value.Length)
        {
            yield return value[start..];
        }
    }

    private static string TrailingSegment(string name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return string.Empty;
        }

        var depth = 0;
        var lastTopDot = -1;
        for (var i = 0; i < name.Length; i++)
        {
            switch (name[i])
            {
                case '<':
                    depth++;
                    break;
                case '>' when depth > 0:
                    depth--;
                    break;
                case '.' when depth == 0:
                    lastTopDot = i;
                    break;
            }
        }

        return lastTopDot >= 0 && lastTopDot + 1 < name.Length
            ? name[(lastTopDot + 1)..]
            : name;
    }

    private static int PrintedArity(string name)
    {
        if (!name.EndsWith('>'))
        {
            return 0;
        }

        var depth = 0;
        var count = 1;
        for (var index = name.Length - 1; index > 0; index--)
        {
            switch (name[index])
            {
                case '>':
                    depth++;
                    break;
                case '<':
                    depth--;
                    if (depth == 0)
                    {
                        return count;
                    }

                    break;
                case ',' when depth == 1:
                    count++;
                    break;
            }
        }

        return 0;
    }

    private static bool HasSharedObjectSuffix(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.EndsWith("<object>", StringComparison.Ordinal)
            || name.EndsWith("_object_", StringComparison.Ordinal));

    /// <summary>名字末尾那组配平尖括号的起点；不配平或不在末尾就返回 <see langword="null"/>。</summary>
    private static int? TrailingInstantiationStart(string name)
    {
        var depth = 0;
        for (var index = name.Length - 1; index >= 0; index--)
        {
            switch (name[index])
            {
                case '>':
                    depth++;
                    break;
                case '<':
                    depth--;
                    if (depth == 0)
                    {
                        return index;
                    }

                    break;
            }
        }

        return null;
    }

    public static string MethodIdentifier(string? value, string fallback = "UnknownCall") =>
        Identifier(StripSharedGenericSuffix(value), fallback);

    /// <summary>
    /// 属性访问器对应的属性名，不是访问器时返回 null。取值器不带参数、赋值器带一个参数；
    /// <c>get_Item</c> 这类索引器带参数，不在此列。
    /// </summary>
    public static string? PropertyOf(string? method, int argumentCount)
    {
        if (string.IsNullOrEmpty(method) || method.Length <= 4)
        {
            return null;
        }

        var isGetter = method.StartsWith("get_", StringComparison.Ordinal);
        if (!isGetter && !method.StartsWith("set_", StringComparison.Ordinal))
        {
            return null;
        }

        return argumentCount == (isGetter ? 0 : 1)
            ? Identifier(method[4..], "Property")
            : null;
    }

    /// <summary>
    /// 这个调用是不是索引器访问，是的话给出下标的个数。属性取值器不带参数，所以"取值器形状的
    /// 名字 + 至少一个参数"只能是索引器；赋值器多带一个值。索引器的默认名是 <c>Item</c>，
    /// 但可以改（<c>string</c> 的就叫 <c>Chars</c>），所以按形状认而不是按名字认。
    /// </summary>
    public static int? IndexerArity(string? method, int argumentCount)
    {
        if (string.IsNullOrEmpty(method) || method.Length <= 4)
        {
            return null;
        }

        if (method.StartsWith("get_", StringComparison.Ordinal))
        {
            return argumentCount >= 1 ? argumentCount : null;
        }

        return method.StartsWith("set_", StringComparison.Ordinal) && argumentCount >= 2
            ? argumentCount - 1
            : null;
    }

    public static bool IsSetter(string? method) =>
        method is not null && method.StartsWith("set_", StringComparison.Ordinal);

    /// <summary>
    /// 事件访问器：<c>add_Foo(h)</c> / <c>remove_Foo(h)</c> 在源码里是
    /// <c>Foo += h</c> / <c>Foo -= h</c>。只认单实参，自定义访问器带更多参数的不动。
    /// </summary>
    public static (string Name, bool IsAdd)? EventAccessor(string? method, int argumentCount)
    {
        if (argumentCount != 1 || string.IsNullOrEmpty(method))
        {
            return null;
        }

        if (method.StartsWith("add_", StringComparison.Ordinal) && method.Length > 4)
        {
            return (Identifier(method[4..], "Event"), true);
        }

        if (method.StartsWith("remove_", StringComparison.Ordinal) && method.Length > 7)
        {
            return (Identifier(method[7..], "Event"), false);
        }

        return null;
    }

    private const string BackingSuffix = "k__BackingField";

    /// <summary>
    /// 自动属性的后备字段所对应的属性名，不是后备字段时返回 <c>null</c>。
    ///
    /// <c>&lt;X&gt;k__BackingField</c> 是编译器为 <c>public T X { get; set; }</c> 生成的，源码里
    /// 写不出这个名字。il2cpp 又会把访问器内联掉，二进制里只剩对这个字段的直接读写，照字面
    /// 发出来就是 <c>this._X_k__BackingField</c>——源码里那一处是 <c>X</c>。
    /// </summary>
    public static string? BackingProperty(string? field) =>
        BackingPropertyName(field) is { } name ? Identifier(name, "Property") : null;

    public static string? BackingPropertyName(string? field)
    {
        if (field is null || field.Length <= BackingSuffix.Length + 2 || field[0] != '<')
        {
            return null;
        }

        var close = field.IndexOf('>');
        return close > 1
            && field.AsSpan(close + 1).SequenceEqual(BackingSuffix)
                ? field[1..close]
                : null;
    }

    /// <summary>
    /// 字段访问点该写的成员名。后备字段写成属性名，但正在发射的方法自己就是那个属性的访问器
    /// 时不能改写：<c>get_X</c> 与属性 <c>X</c> 不能共存（CS0082），而它的方法体读的就是
    /// 这个字段。
    ///
    /// <paramref name="isWrite"/>：赋值目标不走 <see cref="WellKnownBclMembers"/> 的属性映射——
    /// 那些属性（Count / Length / Current / Key / Value）都只读，<c>list.Count = n</c> 是 CS0200；
    /// 对它的写本身就说明有一段被调方法的体没外联回去，照字段原样写出来。
    /// </summary>
    public static string FieldMember(
        string? field,
        string? ownerProperty,
        TypeKey? declaringType = null,
        bool isWrite = false)
    {
        if (!isWrite
            && declaringType is { } type
            && WellKnownBclMembers.PropertyName(type, field) is { } wellKnown
            && !string.Equals(wellKnown, ownerProperty, StringComparison.Ordinal))
        {
            return wellKnown;
        }

        return BackingProperty(field) is { } property
            && !string.Equals(property, ownerProperty, StringComparison.Ordinal)
                ? property
                : Identifier(field, "field");
    }

    /// <summary>
    /// 正在发射的方法若是属性访问器，给出那个属性名——同名的属性桩会与它撞名。
    /// </summary>
    public static string? AccessorProperty(string? method) =>
        method is not null
        && method.Length > 4
        && (method.StartsWith("get_", StringComparison.Ordinal)
            || method.StartsWith("set_", StringComparison.Ordinal))
            ? Identifier(method[4..], "Property")
            : null;

    public static string TypeName(string value) => GenericTypeName(string.Empty, value, null);

    /// <summary>
    /// 把带 arity 的名字与实参渲染成合法的 C# 类型名。嵌套泛型的实参属于声明它的那一层：
    /// <c>List`1.Enumerator</c> + <c>[T]</c> 是 <c>List&lt;T&gt;.Enumerator</c>，不是 <c>List.Enumerator&lt;T&gt;</c>，
    /// 更不能在反引号处一刀切成 <c>List&lt;T&gt;</c>——那会把枚举器悄悄改成列表。metadata 一侧嵌套类型把外层
    /// 全名放在命名空间位（<c>System.Collections.Generic.List`1</c> + <c>Enumerator</c>），所以命名空间段也参与
    /// 分配。名字里没有 arity 而实参又有（dump 里的 <c>List.Enumerator&lt;X&gt;</c>）时，实参归类型名的最外层；
    /// 显式 arity 不够时余下的归最内层；没给实参就按 arity 用 <c>object</c> 占位。
    /// metadata / usage 里嵌套类型是 <c>Outer+Inner</c>，C# 要写成 <c>Outer.Inner</c>。
    /// </summary>
    public static string GenericTypeName(string ns, string name, IReadOnlyList<string>? arguments)
    {
        var namespaceSegments = (ns ?? string.Empty)
            .Split(['.', '+'], StringSplitOptions.RemoveEmptyEntries)
            .Select(SplitArity)
            .ToArray();
        var segments = namespaceSegments
            .Concat((name ?? string.Empty)
                .Split(['.', '+'], StringSplitOptions.RemoveEmptyEntries)
                .Select(SplitArity))
            .ToArray();
        if (segments.Length == 0)
        {
            return arguments is { Count: > 0 }
                ? "UnknownType<" + string.Join(", ", arguments) + ">"
                : "UnknownType";
        }

        var explicitArity = segments.Sum(segment => segment.Arity);
        var assigned = new List<string>[segments.Length];
        for (var index = 0; index < segments.Length; index++)
        {
            assigned[index] = [];
        }

        if (arguments is null)
        {
            for (var index = 0; index < segments.Length; index++)
            {
                assigned[index].AddRange(Enumerable.Repeat("object", segments[index].Arity));
            }
        }
        else if (explicitArity < arguments.Count
            && ResolveArityChain(segments, namespaceSegments.Length, arguments.Count) is { } chain)
        {
            var cursor = 0;
            for (var level = 0; level < chain.Length; level++)
            {
                assigned[segments.Length - chain.Length + level].AddRange(arguments.Skip(cursor).Take(chain[level]));
                cursor += chain[level];
            }
        }
        else if (explicitArity == 0)
        {
            assigned[Math.Min(namespaceSegments.Length, segments.Length - 1)].AddRange(arguments);
        }
        else
        {
            var cursor = 0;
            for (var index = 0; index < segments.Length; index++)
            {
                for (var slot = 0; slot < segments[index].Arity; slot++)
                {
                    assigned[index].Add(cursor < arguments.Count ? arguments[cursor] : "object");
                    cursor++;
                }
            }

            if (cursor < arguments.Count)
            {
                assigned[^1].AddRange(arguments.Skip(cursor));
            }
        }

        var parts = new List<string>(segments.Length);
        for (var index = 0; index < segments.Length; index++)
        {
            var part = Identifier(StripSharedGenericSuffix(segments[index].Core), "UnknownType");
            if (assigned[index].Count > 0)
            {
                part += "<" + string.Join(", ", assigned[index]) + ">";
            }

            parts.Add(part);
        }

        return string.Join(".", parts);
    }

    /// <summary>
    /// 点分全名（不带 arity）对应的唯一类型定义自己声明的泛型形参个数（metadata 名字上的反引号 arity：嵌套类型只记
    /// 自己新增的那几个）；不是类型（命名空间）或对不上唯一定义给 null。发射前由会话挂上（AsyncLocal 作用域隔离，避免跨线程/异步串味）。
    /// </summary>
    private static readonly AsyncLocal<Func<string, int?>?> s_ownGenericArity = new();

    internal static Func<string, int?>? OwnGenericArity
    {
        get => s_ownGenericArity.Value;
        set => s_ownGenericArity.Value = value;
    }

    /// <summary>
    /// 名字上没写元数的类型（命名空间位、名字）带着这么多个类型实参时，从最外层类型到它自己每一层各声明了几个形参；
    /// 对不上唯一定义为 null。会话装（见 <c>FactDbSemanticAdapters.OwnArityChain</c>）。
    /// </summary>
    private static readonly AsyncLocal<Func<string, string, int, int[]?>?> s_ownArityChain = new();

    internal static Func<string, string, int, int[]?>? OwnArityChain
    {
        get => s_ownArityChain.Value;
        set => s_ownArityChain.Value = value;
    }

    /// <summary>
    /// C# 匿名类型（<c>&lt;&gt;f__AnonymousTypeN`M</c>）构造函数的形参名列表（按参数位次，即源码里的属性名）。
    /// 元数据驱动：查不到或非匿名类型返回 null。
    /// </summary>
    private static readonly AsyncLocal<Func<TypeKey, int, System.Collections.Immutable.ImmutableArray<string>?>?> s_anonymousTypeProperties = new();

    internal static Func<TypeKey, int, System.Collections.Immutable.ImmutableArray<string>?>? AnonymousTypeProperties
    {
        get => s_anonymousTypeProperties.Value;
        set => s_anonymousTypeProperties.Value = value;
    }

    internal static bool IsAnonymousTypeName(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.StartsWith("<>f__AnonymousType", StringComparison.Ordinal)
            || name.StartsWith("__f__AnonymousType", StringComparison.Ordinal)
            || name.Contains("+<>f__AnonymousType", StringComparison.Ordinal)
            || name.Contains(".<>f__AnonymousType", StringComparison.Ordinal));

    // 字段键可能只保留内层的元数。按实参总数查找整个声明链，再逐层核对已知元数。
    private static int[]? ResolveArityChain((string Core, int Arity)[] segments, int namespaceLength, int count)
    {
        var chain = OwnArityChain?.Invoke(
            string.Join(".", segments.Take(namespaceLength).Select(s => s.Core)),
            string.Join(".", segments.Skip(namespaceLength).Select(s => s.Core)),
            count) ?? OwnArities(segments);
        if (chain is null || chain.Length > segments.Length)
        {
            return null;
        }

        var offset = segments.Length - chain.Length;
        for (var index = 0; index < segments.Length; index++)
        {
            var own = index < offset ? 0 : chain[index - offset];
            if (own < 0 || own > count || segments[index].Arity > 0 && segments[index].Arity != own)
            {
                return null;
            }
            count -= own;
        }

        return count == 0 ? chain : null;
    }

    /// <summary>每一段自己的泛型形参个数（命名空间段为 0）；最内层对不上类型定义时给 null（照旧分配）。</summary>
    private static int[]? OwnArities((string Core, int Arity)[] segments)
    {
        if (OwnGenericArity is not { } lookup)
        {
            return null;
        }

        var own = new int[segments.Length];
        var prefix = string.Empty;
        int? last = null;
        for (var index = 0; index < segments.Length; index++)
        {
            prefix = prefix.Length == 0 ? segments[index].Core : prefix + "." + segments[index].Core;
            last = lookup(prefix);
            own[index] = last ?? 0;
        }

        return last is null ? null : own;
    }

    private static (string Core, int Arity) SplitArity(string segment)
    {
        var tick = segment.IndexOf('`');
        if (tick < 0)
        {
            return (segment, 0);
        }

        var digits = segment.AsSpan(tick + 1);
        var count = 0;
        while (count < digits.Length && char.IsAsciiDigit(digits[count]))
        {
            count++;
        }

        var arity = count > 0 && SafeNumerics.TryParseAsciiInt32(digits[..count], out var parsedArity)
            ? parsedArity
            : 0;
        return (segment[..tick], arity);
    }
}
