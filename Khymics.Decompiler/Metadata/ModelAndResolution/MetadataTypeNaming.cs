using System.Collections.Immutable;
using System.Text;

namespace Khymics.Decompiler.Metadata;

public enum MetadataTypeNamingMode
{
    CSharpSyntax = 0,
    RawMetadata = 1
}

/// <summary>
/// 把解码出的 <see cref="Il2CppTypeNode"/> 写成 C# 类型名：<c>Dictionary&lt;string, List&lt;int&gt;&gt;</c>、
/// <c>float[,]</c>、<c>byte*</c>、嵌套类型的 <c>Outer.Inner</c>、泛型形参的 <c>T</c>。
///
/// 名字要能编译，所以两件事必须做：<c>List`1</c> 这类反引号名去掉 arity 后缀；C# 关键字类型
/// （<c>int</c>／<c>string</c>）用关键字而不是 <c>System.Int32</c>——源码里就是这么写的。
/// </summary>
public sealed class MetadataTypeNaming
{
    private readonly MetadataMemberModel model;
    private readonly Il2CppTypeGraph? graph;
    private readonly MetadataTypeNamingMode _mode;
    private readonly bool _sanitizeCSharpIdentifiers;
    private readonly Lazy<ImmutableArray<string>> _parameterNames;

    public MetadataTypeNaming(MetadataMemberModel model, Il2CppTypeGraph? graph)
        : this(model, graph, MetadataTypeNamingMode.CSharpSyntax, sanitizeCSharpIdentifiers: false)
    {
    }

    public MetadataTypeNaming(
        MetadataMemberModel model,
        Il2CppTypeGraph? graph,
        MetadataTypeNamingMode mode,
        bool sanitizeCSharpIdentifiers = false)
    {
        this.model = model;
        this.graph = graph;
        _mode = mode;
        _sanitizeCSharpIdentifiers = sanitizeCSharpIdentifiers;
        _parameterNames = new(BuildParameterNames);
    }
    private static readonly ImmutableDictionary<string, string> Primitives =
        new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["System.Void"] = "void",
            ["System.Boolean"] = "bool",
            ["System.Char"] = "char",
            ["System.SByte"] = "sbyte",
            ["System.Byte"] = "byte",
            ["System.Int16"] = "short",
            ["System.UInt16"] = "ushort",
            ["System.Int32"] = "int",
            ["System.UInt32"] = "uint",
            ["System.Int64"] = "long",
            ["System.UInt64"] = "ulong",
            ["System.Single"] = "float",
            ["System.Double"] = "double",
            ["System.String"] = "string",
            ["System.Object"] = "object",
            ["System.IntPtr"] = "nint",
            ["System.UIntPtr"] = "nuint",
            ["System.Decimal"] = "decimal"
        }.ToImmutableDictionary(StringComparer.Ordinal);

    /// <summary>基元类型的 <c>Il2CppTypeEnum</c>——签名里大量类型没有 typeDefinition 可查。</summary>
    private static readonly ImmutableDictionary<int, string> ByKind =
        new Dictionary<int, string>
        {
            [0x01] = "void",
            [0x02] = "bool",
            [0x03] = "char",
            [0x04] = "sbyte",
            [0x05] = "byte",
            [0x06] = "short",
            [0x07] = "ushort",
            [0x08] = "int",
            [0x09] = "uint",
            [0x0A] = "long",
            [0x0B] = "ulong",
            [0x0C] = "float",
            [0x0D] = "double",
            [0x0E] = "string",
            [0x16] = "System.TypedReference",
            [0x18] = "nint",
            [0x19] = "nuint",
            [0x1B] = "nint",
            [0x1C] = "object"
        }.ToImmutableDictionary();

    /// <summary>类型定义自己的名字（含外层与命名空间），供类型声明与成员限定使用。</summary>
    public string DefinitionName(int typeDefinitionIndex, bool withNamespace, bool withGenerics) =>
        DefinitionNameCore(typeDefinitionIndex, withNamespace, withGenerics, _sanitizeCSharpIdentifiers, visited: null, depth: 0);

    /// <summary>类型定义自己的名字（含外层与命名空间），可选开启 C# 关键字与非法字符标识符清洗。</summary>
    public string DefinitionName(int typeDefinitionIndex, bool withNamespace, bool withGenerics, bool sanitizeCSharpIdentifiers) =>
        DefinitionNameCore(typeDefinitionIndex, withNamespace, withGenerics, sanitizeCSharpIdentifiers, visited: null, depth: 0);

    private string DefinitionNameCore(
        int typeDefinitionIndex,
        bool withNamespace,
        bool withGenerics,
        bool sanitizeCSharpIdentifiers,
        HashSet<int>? visited,
        int depth)
    {
        if (model.TypeAt(typeDefinitionIndex) is not { } type)
        {
            return "object";
        }

        var builder = new StringBuilder();
        if (depth < 32
            && model.DeclaringTypes.TryGetValue(typeDefinitionIndex, out var outer)
            && outer != typeDefinitionIndex)
        {
            visited ??= [typeDefinitionIndex];
            if (visited.Add(outer))
            {
                builder.Append(DefinitionNameCore(outer, withNamespace, withGenerics, sanitizeCSharpIdentifiers, visited, depth + 1)).Append('.');
            }
            else if (withNamespace && !string.IsNullOrEmpty(type.Namespace))
            {
                AppendNamespace(builder, type.Namespace, sanitizeCSharpIdentifiers);
                builder.Append('.');
            }
        }
        else if (withNamespace && !string.IsNullOrEmpty(type.Namespace))
        {
            AppendNamespace(builder, type.Namespace, sanitizeCSharpIdentifiers);
            builder.Append('.');
        }

        var simple = Simple(type.Name);
        builder.Append(sanitizeCSharpIdentifiers
            ? Emit.CSharpNames.Identifier(simple, "UnknownType")
            : simple);
        if (withGenerics && OwnParameters(typeDefinitionIndex) is { Length: > 0 } names)
        {
            var renderedNames = sanitizeCSharpIdentifiers
                ? names.Select(n => Emit.CSharpNames.Identifier(n, "T"))
                : names;
            builder.Append('<').Append(string.Join(", ", renderedNames)).Append('>');
        }

        return builder.ToString();
    }

    private static void AppendNamespace(StringBuilder builder, string ns, bool sanitizeCSharpIdentifiers)
    {
        if (!sanitizeCSharpIdentifiers)
        {
            builder.Append(ns);
            return;
        }

        var segments = ns.Split('.');
        for (var i = 0; i < segments.Length; i++)
        {
            if (i > 0)
            {
                builder.Append('.');
            }

            builder.Append(Emit.CSharpNames.Identifier(segments[i], "Ns"));
        }
    }

    /// <summary>
    /// 类型自己声明的泛型形参。CLI 让嵌套类型把外层的形参再声明一遍（<c>Dictionary`2/Enumerator</c> 的容器里也有 TKey、TValue），
    /// C# 里它们属于外层：嵌套类型只写自己新增的那几个，即跳过外层容器的形参个数。外层比自己还多（元数据不合常理）时照旧全写。
    /// </summary>
    public ImmutableArray<string> OwnParameters(int typeDefinitionIndex)
    {
        if (model.TypeAt(typeDefinitionIndex) is not { } type)
        {
            return [];
        }

        var names = Parameters(type.GenericContainerIndex);
        var inherited = model.DeclaringTypes.TryGetValue(typeDefinitionIndex, out var outer)
            && outer != typeDefinitionIndex
            && model.TypeAt(outer) is { } declaring
                ? Arity(declaring.GenericContainerIndex)
                : 0;
        return inherited > 0 && inherited <= names.Length ? [.. names.Skip(inherited)] : names;
    }

    /// <summary>类型自己声明的泛型形参记录，与 <see cref="OwnParameters"/> 同序（外层容器的那几个同样跳过）。</summary>
    public ImmutableArray<MetadataGenericParameter> OwnGenericParameters(int typeDefinitionIndex)
    {
        if (model.TypeAt(typeDefinitionIndex) is not { } type)
        {
            return [];
        }

        var parameters = GenericParameters(type.GenericContainerIndex);
        var inherited = model.DeclaringTypes.TryGetValue(typeDefinitionIndex, out var outer)
            && outer != typeDefinitionIndex
            && model.TypeAt(outer) is { } declaring
                ? Arity(declaring.GenericContainerIndex)
                : 0;
        return inherited > 0 && inherited <= parameters.Length ? [.. parameters.Skip(inherited)] : parameters;
    }

    /// <summary>泛型容器里的形参记录，与 <see cref="Parameters"/> 同序。</summary>
    public ImmutableArray<MetadataGenericParameter> GenericParameters(int containerIndex)
    {
        if (containerIndex < 0 || containerIndex >= model.GenericContainers.Length)
        {
            return [];
        }

        var container = model.GenericContainers[containerIndex];
        var builder = ImmutableArray.CreateBuilder<MetadataGenericParameter>(Math.Max(container.TypeArgumentCount, 0));
        for (var slot = 0; slot < container.TypeArgumentCount; slot++)
        {
            var index = container.GenericParameterStart + slot;
            if (index >= 0 && index < model.GenericParameters.Length)
            {
                builder.Add(model.GenericParameters[index]);
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>泛型容器的形参个数（不是泛型返回 0）。</summary>
    private int Arity(int containerIndex) =>
        containerIndex >= 0 && containerIndex < model.GenericContainers.Length
            ? Math.Max(model.GenericContainers[containerIndex].TypeArgumentCount, 0)
            : 0;

    /// <summary>metadata 的 <c>TypeIndex</c> 写成 C# 类型名。</summary>
    public string Render(int typeIndex) =>
        Render(typeIndex, _mode, _sanitizeCSharpIdentifiers);

    public string Render(int typeIndex, MetadataTypeNamingMode mode, bool sanitizeCSharpIdentifiers = false) =>
        graph?.Decode(typeIndex) is { } node ? Render(node, mode, sanitizeCSharpIdentifiers) : "object";

    public string Render(Il2CppTypeNode node) =>
        Render(node, _mode, _sanitizeCSharpIdentifiers);

    public string Render(Il2CppTypeNode node, MetadataTypeNamingMode mode, bool sanitizeCSharpIdentifiers = false)
    {
        switch (node.Kind)
        {
            case Il2CppTypeGraph.SzArray:
                return $"{Element(node, mode, sanitizeCSharpIdentifiers)}[]";
            case Il2CppTypeGraph.Array:
                return $"{Element(node, mode, sanitizeCSharpIdentifiers)}[{new string(',', Math.Max(node.ArrayRank, 1) - 1)}]";
            case Il2CppTypeGraph.Ptr:
                return $"{Element(node, mode, sanitizeCSharpIdentifiers)}*";
            case Il2CppTypeGraph.ByRefKind or Il2CppTypeGraph.CModReqd or Il2CppTypeGraph.CModOpt:
                return Element(node, mode, sanitizeCSharpIdentifiers);
            // 形参名与声明处（类型外壳的形参表）同一个清洗：编译器生成的匿名类型形参叫 `<sa>j__TPar`，
            // 声明写成 `_sa_j__TPar`、引用照原名写就成了 `< sa > j__TPar`（CS0246）。
            case Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar:
                return node.GenericParameterIndex is { } parameter
                    && parameter >= 0
                    && parameter < model.GenericParameters.Length
                        ? ParameterName(parameter, mode)
                        : "object";
            case Il2CppTypeGraph.Class or Il2CppTypeGraph.ValueType:
                return Named(node.TypeDefinitionIndex, withGenerics: true, sanitizeCSharpIdentifiers);
            case Il2CppTypeGraph.GenericInstance:
                var arguments = node.Arguments;
                if (!arguments.IsEmpty && NestedGenericName(node.TypeDefinitionIndex, arguments, mode, sanitizeCSharpIdentifiers) is { } nested)
                {
                    return nested;
                }

                // 源码把 Nullable<int> 写成 int?（ECMA-334 §8.3.12，两者是同一个类型）。
                if (arguments is [var underlying]
                    && node.TypeDefinitionIndex is { } generic
                    && model.TypeAt(generic) is { Namespace: "System", Name: "Nullable`1" })
                {
                    return $"{Render(underlying, mode, sanitizeCSharpIdentifiers)}?";
                }

                var name = Named(node.TypeDefinitionIndex, withGenerics: arguments.IsEmpty, sanitizeCSharpIdentifiers);
                return arguments.IsEmpty
                    ? name
                    : $"{name}<{string.Join(", ", arguments.Select(arg => Render(arg, mode, sanitizeCSharpIdentifiers)))}>";
            case 0x1B:
                return mode == MetadataTypeNamingMode.RawMetadata ? "delegate*" : "nint";
            default:
                return ByKind.GetValueOrDefault(node.Kind, "object");
        }
    }

    /// <summary>
    /// 嵌套类型的泛型实例：CLI 把外层的形参也记进内层的形参表（<c>Dictionary`2/Enumerator</c> 有 2 个），C# 写法里它们属于外层——
    /// <c>Dictionary&lt;string, JSONNode&gt;.Enumerator</c>，不是 <c>Dictionary.Enumerator&lt;string, JSONNode&gt;</c>（CS0305）。
    /// 按每一层自己新增的形参个数（本层形参数减外层形参数）逐层分配实参；不是嵌套类型或个数对不上返回 null。
    /// </summary>
    private string? NestedGenericName(
        int? definition,
        ImmutableArray<Il2CppTypeNode> arguments,
        MetadataTypeNamingMode mode,
        bool sanitizeCSharpIdentifiers)
    {
        if (definition is not { } index
            || !model.DeclaringTypes.TryGetValue(index, out var parent)
            || parent == index)
        {
            return null;
        }

        var chain = new List<int> { index };
        for (var current = parent; chain.Count < 32; )
        {
            chain.Insert(0, current);
            if (!model.DeclaringTypes.TryGetValue(current, out var next) || next == current)
            {
                break;
            }

            current = next;
        }

        var builder = new StringBuilder();
        if (model.TypeAt(chain[0]) is { Namespace: { Length: > 0 } space })
        {
            AppendNamespace(builder, space, sanitizeCSharpIdentifiers);
            builder.Append('.');
        }

        var used = 0;
        var inherited = 0;
        for (var level = 0; level < chain.Count; level++)
        {
            if (model.TypeAt(chain[level]) is not { } type)
            {
                return null;
            }

            var total = Arity(type.GenericContainerIndex);
            var own = total - inherited;
            if (own < 0 || used + own > arguments.Length)
            {
                return null;
            }

            if (level > 0)
            {
                builder.Append('.');
            }

            var simple = Simple(type.Name);
            builder.Append(sanitizeCSharpIdentifiers
                ? Emit.CSharpNames.Identifier(simple, "UnknownType")
                : simple);
            if (own > 0)
            {
                builder.Append('<')
                    .Append(string.Join(", ", arguments.Skip(used).Take(own).Select(arg => Render(arg, mode, sanitizeCSharpIdentifiers))))
                    .Append('>');
            }

            used += own;
            inherited = total;
        }

        return used == arguments.Length ? builder.ToString() : null;
    }

    /// <summary>某个 <c>TypeIndex</c> 解码后的结构，形参的 <c>ref/out</c> 与字段标志位要看它。</summary>
    public Il2CppTypeNode? Node(int typeIndex) => graph?.Decode(typeIndex);

    /// <summary>
    /// 字段的常量值（<c>const</c> 与枚举成员）。值按类型的 <c>Il2CppTypeEnum</c> 从默认值数据段
    /// 里读，长度由类型定，不能按固定宽度截。
    /// </summary>
    public object? FieldConstant(int fieldIndex) =>
        model.FieldDefaults.TryGetValue(fieldIndex, out var value)
            ? Constant(value)
            : null;

    public object? ParameterConstant(int parameterIndex) =>
        TryParameterDefault(parameterIndex, out var value) ? value : null;

    /// <summary>
    /// 形参在 metadata 里有没有默认值。<c>dataIndex == -1</c> 是显式 <c>null</c>
    /// （il2cpp <c>kDefaultValueIndexNull</c>），和「没有默认值」不是一回事。
    /// </summary>
    public bool TryParameterDefault(int parameterIndex, out object? value)
    {
        value = null;
        if (!model.ParameterDefaults.TryGetValue(parameterIndex, out var stored))
        {
            return false;
        }

        if (stored.DataIndex < 0)
        {
            return true;
        }

        value = Constant(stored);
        return true;
    }

    private object? Constant(MetadataDefaultValue value)
    {
        var blob = model.DefaultValueData;
        var offset = value.DataIndex;
        if (offset < 0 || offset >= blob.Length)
        {
            return null;
        }

        var kind = Kind(value.TypeIndex);
        return MetadataBlobReader.Read(
            blob.AsSpan()[offset..],
            kind,
            compressedScalars: model.Version >= 29);
    }

    /// <summary>
    /// 默认值的 <c>TypeIndex</c> 经常是枚举本身（<c>VALUETYPE</c>），值却按底层整数存。
    /// il2cpp 的 <c>Enum::GetEnumFieldValue</c> 走的是 <c>value__</c> 的类型，不是这层包装。
    /// </summary>
    private int Kind(int typeIndex)
    {
        var node = graph?.Decode(typeIndex);
        if (node is null)
        {
            return 0;
        }

        if (node.Kind is not (Il2CppTypeGraph.ValueType or Il2CppTypeGraph.Class)
            || node.TypeDefinitionIndex is not { } definition
            || model.TypeAt(definition) is not { IsEnum: true } type)
        {
            return node.Kind;
        }

        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (index < 0 || index >= model.Fields.Length)
            {
                continue;
            }

            var field = model.Fields[index];
            if (field.Name == "value__" && graph?.Decode(field.TypeIndex) is { } underlying)
            {
                return underlying.Kind;
            }
        }

        return 0x08;
    }

    /// <summary>泛型容器里各形参的名字，声明与引用都要用。</summary>
    public ImmutableArray<string> Parameters(int containerIndex)
    {
        if (containerIndex < 0 || containerIndex >= model.GenericContainers.Length)
        {
            return [];
        }

        var container = model.GenericContainers[containerIndex];
        var builder = ImmutableArray.CreateBuilder<string>(Math.Max(container.TypeArgumentCount, 0));
        for (var slot = 0; slot < container.TypeArgumentCount; slot++)
        {
            var index = container.GenericParameterStart + slot;
            if (index >= 0 && index < model.GenericParameters.Length)
            {
                builder.Add(ParameterName(index, _mode));
            }
        }

        return builder.ToImmutable();
    }

    internal ImmutableArray<string> CSharpParameterNames => _parameterNames.Value;

    private string ParameterName(int parameter, MetadataTypeNamingMode mode) =>
        mode == MetadataTypeNamingMode.RawMetadata
            ? model.GenericParameters[parameter].Name
            : _parameterNames.Value[parameter];

    // VAR/MVAR 指向参数表的行。混淆后的名字既可能清洗后重名，也可能把嵌套类型继承的槽改名。
    // 按词法作用域从外向内分配一次，声明、约束和类型引用都读取该行的同一个名字。
    private ImmutableArray<string> BuildParameterNames()
    {
        var names = model.GenericParameters.Select(p => Emit.CSharpNames.Identifier(p.Name, "T")).ToArray();
        var visited = new bool[model.GenericContainers.Length];
        for (var index = 0; index < visited.Length; index++)
        {
            Bind(index, 0);
        }

        return [.. names];

        void Bind(int index, int depth)
        {
            if ((uint)index >= (uint)visited.Length || visited[index] || depth >= 32)
            {
                return;
            }

            visited[index] = true;
            var container = model.GenericContainers[index];
            var start = container.GenericParameterStart;
            var count = container.TypeArgumentCount;
            if (count <= 0 || start < 0 || start > names.Length - count)
            {
                return;
            }

            var used = new HashSet<string>(StringComparer.Ordinal);
            var inherited = 0;
            var owner = container.OwnerIndex;
            var method = container.IsMethod != 0;
            if (method)
            {
                var member = (uint)owner < (uint)model.Methods.Length ? model.Methods[owner] : null;
                owner = member?.DeclaringTypeIndex ?? -1;
                for (var slot = 0; slot < member?.ParameterCount; slot++)
                {
                    var parameter = member.ParameterStart + slot;
                    if ((uint)parameter < (uint)model.Parameters.Length)
                    {
                        used.Add(Emit.CSharpNames.Identifier(model.Parameters[parameter].Name, $"arg{slot}"));
                    }
                }
            }
            else
            {
                if (model.TypeAt(owner) is { } type)
                {
                    used.Add(Emit.CSharpNames.Identifier(Simple(type.Name), "UnknownType"));
                }
                owner = model.DeclaringTypes.GetValueOrDefault(owner, -1);
            }

            if (model.TypeAt(owner) is { GenericContainerIndex: var outer }
                && (uint)outer < (uint)visited.Length && outer != index)
            {
                Bind(outer, depth + 1);
                var parent = model.GenericContainers[outer];
                var offset = parent.GenericParameterStart;
                var length = parent.TypeArgumentCount;
                if (length > 0 && offset >= 0 && offset <= names.Length - length)
                {
                    inherited = !method && length <= count ? length : 0;
                    for (var slot = 0; slot < length; slot++)
                    {
                        used.Add(names[offset + slot]);
                        if (slot < inherited)
                        {
                            names[start + slot] = names[offset + slot];
                        }
                    }
                }
            }

            // 先占用所有原有的合法名字，否则给重名项分配的 T0 可能抢走后续已有的 T0。
            List<int>? conflicts = null;
            for (var slot = inherited; slot < count; slot++)
            {
                if (!used.Add(names[start + slot]))
                {
                    (conflicts ??= []).Add(start + slot);
                }
            }

            if (conflicts is null)
            {
                return;
            }

            var next = 0;
            foreach (var row in conflicts)
            {
                do
                {
                    names[row] = $"T{next++}";
                }
                while (!used.Add(names[row]));
            }
        }
    }

    /// <summary>
    /// 反引号后缀是 il2cpp 里的 arity 标记（<c>List`1</c>），C# 里不写。
    /// 编译器生成名里的 <c>&lt;&gt;</c> 也必须清掉：<c>ParseTypeName("Outer.&lt;&gt;c")</c>
    /// 会被当成空泛型实参，发射成 <c>Outer. &lt; &gt; c</c>，整份文件都编不过。
    /// </summary>
    public static string Simple(string name)
    {
        var mark = name.IndexOf('`', StringComparison.Ordinal);
        var core = mark < 0 ? name : name[..mark];

        // Il2Cpp emits compiler generated static-array types in metadata as
        // ``__StaticArrayInitTypeSize = 32`` (the spaces and '=' are part of
        // the metadata name).  Keeping that spelling makes a field type render
        // as ``T.__StaticArrayInitTypeSize = 32`` which is not C# syntax, while
        // the corresponding shell type is already named
        // ``__StaticArrayInitTypeSize_32``.  Normalize this one well-known
        // compiler spelling before the generic identifier cleanup below so
        // fields and their nested shell type resolve to the same identifier.
        const string staticArrayPrefix = "__StaticArrayInitTypeSize";
        if (core.StartsWith(staticArrayPrefix, StringComparison.Ordinal))
        {
            var suffix = core[staticArrayPrefix.Length..].Trim();
            if (suffix.StartsWith("=", StringComparison.Ordinal)
                && int.TryParse(suffix[1..].Trim(), out var size)
                && size >= 0)
            {
                return $"{staticArrayPrefix}_{size}";
            }
        }

        if (core.IndexOfAny(['<', '>']) < 0)
        {
            return core;
        }

        var builder = new StringBuilder(core.Length);
        foreach (var character in core)
        {
            builder.Append(character is '<' or '>' ? '_' : character);
        }

        return builder.ToString();
    }

    private string Element(Il2CppTypeNode node, MetadataTypeNamingMode mode, bool sanitizeCSharpIdentifiers) =>
        node.Element is { } element ? Render(element, mode, sanitizeCSharpIdentifiers) : "object";

    private string Named(int? typeDefinitionIndex, bool withGenerics, bool sanitizeCSharpIdentifiers)
    {
        if (typeDefinitionIndex is not { } index || model.TypeAt(index) is not { } type)
        {
            return "object";
        }

        // BCL 的基元类型按关键字写。判据是全名，而不是"在 System 命名空间里"——
        // System.Guid 之类不是基元，得照原名写。
        var full = type.FullName;
        return Primitives.TryGetValue(full, out var keyword)
            ? keyword
            : DefinitionName(index, withNamespace: true, withGenerics, sanitizeCSharpIdentifiers);
    }
}
