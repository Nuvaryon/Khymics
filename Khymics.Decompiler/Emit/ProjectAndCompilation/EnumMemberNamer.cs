using System.Globalization;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 把枚举的底层整数值反查成成员名。方法体里的
/// <c>(InteractionActionType)15</c>、<c>PlaySoundAtPosition(80, …)</c>
/// 在源码里写的是 <c>InteractionActionType.Grab</c>、<c>SoundType.BasketballBounce</c>。
/// </summary>
public interface IEnumMemberNamer
{
    bool IsEnum(TypeKey type);

    bool TryName(TypeKey type, ulong value, out string name);

    /// <summary>
    /// 标了 <c>[Flags]</c> 的枚举上不等于任何单个成员的值：拆成成员的按位或（按值从小到大），拆不开给 false。
    /// </summary>
    bool TryCombination(TypeKey type, ulong value, out IReadOnlyList<string> names)
    {
        names = [];
        return false;
    }

    /// <summary>
    /// 枚举的底层整数类型（<c>value__</c> 字段的类型）：宽度与符号。成员表里的值按这个宽度存；寄存器里的立即数常比它宽
    /// （<c>and w8, w8, #0xfffffff7</c> 取出来是 64 位的 4294967287），要先截回这个宽度才认得出成员。不知道时为 null。
    /// </summary>
    (int Width, bool Signed)? Underlying(TypeKey type) => null;
}

/// <summary>
/// 从 metadata 的枚举字段常量建表。按 <see cref="TypeKey"/> 精确匹配，
/// 对不上再按全名——程序集名在事实侧和成员表侧偶尔不一致，全名仍是同一个枚举。
/// </summary>
public sealed class EnumMemberNamer : IEnumMemberNamer
{
    private readonly HashSet<TypeKey> _types;
    private readonly HashSet<string> _fullNames;
    private readonly Dictionary<(TypeKey Type, ulong Value), string> _byKey;
    private readonly Dictionary<(string FullName, ulong Value), string> _byName;
    private readonly Dictionary<string, List<(ulong Value, string Name)>> _members;
    private readonly HashSet<string> _flags;
    private readonly Dictionary<TypeKey, (int Width, bool Signed)> _underlyingByKey = [];
    private readonly Dictionary<string, (int Width, bool Signed)> _underlying = new(StringComparer.Ordinal);
    private readonly HashSet<string> _ambiguousFullNames = new(StringComparer.Ordinal);

    /// <param name="flags">标了 <c>[Flags]</c> 的枚举（见 <see cref="FlagsEnums"/>）。</param>
    public EnumMemberNamer(IEnumerable<(TypeKey Type, ulong Value, string Name)> members, IEnumerable<TypeKey>? flags = null)
    {
        _types = [];
        _fullNames = new HashSet<string>(StringComparer.Ordinal);
        _byKey = [];
        _byName = new Dictionary<(string, ulong), string>();
        _members = new Dictionary<string, List<(ulong, string)>>(StringComparer.Ordinal);
        _flags = new HashSet<string>(flags?.Select(type => NormalizeNestedName(type.FullName)) ?? [], StringComparer.Ordinal);
        var assemblyByFullName = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var (type, value, name) in members)
        {
            if (string.IsNullOrEmpty(name) || name == "value__")
            {
                continue;
            }

            var full = NormalizeNestedName(type.FullName);
            _types.Add(type);
            _fullNames.Add(full);
            if (!string.IsNullOrEmpty(type.Assembly))
            {
                if (assemblyByFullName.TryGetValue(full, out var existingAssembly)
                    && !string.Equals(existingAssembly, type.Assembly, StringComparison.Ordinal))
                {
                    _ambiguousFullNames.Add(full);
                }
                else
                {
                    assemblyByFullName[full] = type.Assembly;
                }
            }

            _byKey.TryAdd((type, value), name);
            if (_byName.TryAdd((full, value), name))
            {
                if (!_members.TryGetValue(full, out var list))
                {
                    _members[full] = list = [];
                }

                list.Add((value, name));
            }
        }
    }

    /// <param name="flags">标了 <c>[Flags]</c> 的枚举的类型下标（<see cref="FlagsEnums.Read"/>）。</param>
    public static EnumMemberNamer FromMetadata(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        IReadOnlySet<int>? flags = null)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(naming);
        var members = new List<(TypeKey, ulong, string)>();
        var flagged = new List<TypeKey>();
        var underlying = new List<(TypeKey, (int, bool))>();
        var byIndex = model.Types.ToDictionary(type => type.Index);
        foreach (var type in model.Types)
        {
            if (!type.IsEnum)
            {
                continue;
            }

            var simple = MetadataTypeNaming.Simple(type.Name);
            var storage = Fields(model, type).FirstOrDefault(field => field.Name == "value__") is { } valueField
                ? UnderlyingOf(naming.Render(valueField.TypeIndex))
                : null;
            foreach (var key in EnumKeys(model, type, byIndex, simple))
            {
                if (flags?.Contains(type.Index) == true)
                {
                    flagged.Add(key);
                }

                if (storage is { } known)
                {
                    underlying.Add((key, known));
                }

                foreach (var field in Fields(model, type))
                {
                    if (field.Name is "value__" or "")
                    {
                        continue;
                    }

                    if (Bits(naming.FieldConstant(field.Index)) is not { } value
                        && !TryCompressedEnumBits(model, field.Index, out value))
                    {
                        continue;
                    }

                    members.Add((key, value, field.Name));
                }
            }
        }

        var namer = new EnumMemberNamer(members, flagged);
        foreach (var (key, known) in underlying)
        {
            namer._underlyingByKey.TryAdd(key, known);
            namer._underlying.TryAdd(NormalizeNestedName(key.FullName), known);
        }

        return namer;
    }

    /// <summary><c>value__</c> 的类型名（C# 关键字或 System 全名）对应的宽度与符号；不是整数时为 null。</summary>
    private static (int Width, bool Signed)? UnderlyingOf(string rendered) =>
        rendered switch
        {
            "sbyte" or "System.SByte" => (8, true),
            "byte" or "System.Byte" => (8, false),
            "short" or "System.Int16" => (16, true),
            "ushort" or "System.UInt16" or "char" or "System.Char" => (16, false),
            "int" or "System.Int32" => (32, true),
            "uint" or "System.UInt32" => (32, false),
            "long" or "System.Int64" => (64, true),
            "ulong" or "System.UInt64" => (64, false),
            _ => null
        };

    public (int Width, bool Signed)? Underlying(TypeKey type)
    {
        if (CSharpTypeRenderer.IsScopedTypeParameter(type))
        {
            return null;
        }

        if (_underlyingByKey.TryGetValue(type, out var exact))
        {
            return exact;
        }

        var full = NormalizeNestedName(type.FullName);
        if (!string.IsNullOrEmpty(type.Assembly) && _ambiguousFullNames.Contains(full))
        {
            return null;
        }

        return _underlying.TryGetValue(full, out var known) ? known : null;
    }

    /// <summary>
    /// metadata 里嵌套枚举的名字是短名、命名空间是空的，外层类型在
    /// <c>DeclaringTypeIndex</c>。script / 类型键把它写成
    /// <c>Namespace=Config, Name=ITEM_TYPE</c>。两种键都登记。
    /// 名字里的 <c>/</c>、<c>+</c> 是 2020–6000 都有的嵌套拼法。
    /// </summary>
    private static IEnumerable<TypeKey> EnumKeys(
        MetadataMemberModel model,
        MetadataTypeMembers type,
        Dictionary<int, MetadataTypeMembers> byIndex,
        string simple)
    {
        var image = ImageName(model, type.Index);
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var keys = new List<TypeKey>();
        void Add(string ns, string name)
        {
            if (seen.Add($"{ns}\0{name}"))
            {
                keys.Add(new TypeKey(image, ns, name));
            }
        }

        Add(type.Namespace ?? string.Empty, simple);
        var nested = NestedNamespace(model, type, byIndex, []);
        Add(nested, simple);
        if (simple.IndexOfAny(['/', '+']) >= 0)
        {
            var parts = simple.Split(['/', '+'], StringSplitOptions.RemoveEmptyEntries);
            var name = parts[^1];
            var head = string.Join('.', parts[..^1]);
            var ns = string.IsNullOrEmpty(nested) ? head : $"{nested}.{head}";
            Add(ns, name);
        }

        return keys;
    }

    private static string NestedNamespace(
        MetadataMemberModel model,
        MetadataTypeMembers type,
        Dictionary<int, MetadataTypeMembers> byIndex,
        HashSet<int> visiting)
    {
        // declaringTypeIndex 在 2020–6000 里经常不是类型定义下标。
        // 外层关系在 nestedTypes 表，模型已经反查进 DeclaringTypes。
        if (!model.DeclaringTypes.TryGetValue(type.Index, out var parentIndex)
            || parentIndex == type.Index
            || !visiting.Add(type.Index)
            || !byIndex.TryGetValue(parentIndex, out var parent))
        {
            return type.Namespace ?? string.Empty;
        }

        var parentNs = NestedNamespace(model, parent, byIndex, visiting);
        var parentName = MetadataTypeNaming.Simple(parent.Name)
            .Replace('/', '.')
            .Replace('+', '.');
        return string.IsNullOrEmpty(parentNs) ? parentName : $"{parentNs}.{parentName}";
    }

    public bool IsEnum(TypeKey type) =>
        !CSharpTypeRenderer.IsScopedTypeParameter(type)
        && (_types.Contains(type) || _fullNames.Contains(NormalizeNestedName(type.FullName)));

    /// <summary>
    /// 一个枚举类型定义里值等于 <paramref name="value"/> 的成员名，直接读这个类型自己的字段常量（不经整张成员表）：
    /// 形参默认值在 metadata 里只是一个数，源码写的是 <c>Ease ease = Ease.OutSine</c>。
    /// 不是枚举、没有这个值的成员（标志位组合）时返回 false。
    /// </summary>
    public static bool TryMemberOf(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        MetadataTypeMembers type,
        object? value,
        out string name)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(naming);
        ArgumentNullException.ThrowIfNull(type);
        name = string.Empty;
        if (!type.IsEnum || Bits(value) is not { } wanted)
        {
            return false;
        }

        foreach (var field in Fields(model, type))
        {
            if (field.Name is "value__" or "")
            {
                continue;
            }

            if (Bits(naming.FieldConstant(field.Index)) is not { } bits
                && !TryCompressedEnumBits(model, field.Index, out bits))
            {
                continue;
            }

            if (bits == wanted)
            {
                name = field.Name;
                return true;
            }
        }

        return false;
    }

    public bool TryName(TypeKey type, ulong value, out string name)
    {
        if (CSharpTypeRenderer.IsScopedTypeParameter(type))
        {
            name = string.Empty;
            return false;
        }

        var full = NormalizeNestedName(type.FullName);
        var allowByName = string.IsNullOrEmpty(type.Assembly) || !_ambiguousFullNames.Contains(full);

        bool Lookup(ulong candidate, out string matched) =>
            _byKey.TryGetValue((type, candidate), out matched!)
            || allowByName && _byName.TryGetValue((full, candidate), out matched!);

        if (Lookup(value, out name))
        {
            return true;
        }

        // 严格按枚举底层宽度截回符号扩展位：64 位 long/ulong 枚举绝不可截断低 32 位（否则会把 0xFFFFFFFF_80000000UL 误匹配成 0x80000000UL）；
        // 8/16 位有符号负成员（sbyte/short）按各自宽度掩码，32 位及未知底层按低 32 位。
        var underlying = Underlying(type);
        if (underlying is { Width: 64 })
        {
            return false;
        }

        if (underlying is { Width: 8 }
            && ((value >> 8) is 0x00FF_FFFF_FFFF_FFFFUL or 0x00FF_FFFFUL)
            && Lookup(value & 0xFFUL, out name))
        {
            return true;
        }

        if (underlying is { Width: 16 }
            && ((value >> 16) is 0x0000_FFFF_FFFF_FFFFUL or 0x0000_FFFFUL)
            && Lookup(value & 0xFFFFUL, out name))
        {
            return true;
        }

        return value >> 32 == 0xFFFFFFFF
            && Lookup(value & 0xFFFFFFFFUL, out name);
    }

    /// <summary>
    /// 标志枚举的组合值从大到小取被它整个盖住的成员（多位的成员也行：<c>Front = FrontLeft | FrontRight</c>），取完正好为零才算拆开，
    /// 名字按值从小到大排（<c>(BindingFlags)36</c> → <c>Instance | NonPublic</c>）。
    /// </summary>
    public bool TryCombination(TypeKey type, ulong value, out IReadOnlyList<string> names)
    {
        names = [];
        var full = NormalizeNestedName(type.FullName);
        if (value == 0 || CSharpTypeRenderer.IsScopedTypeParameter(type)
            || !_flags.Contains(full) || !_members.TryGetValue(full, out var members))
        {
            return false;
        }

        var rest = value;
        var taken = new List<(ulong Value, string Name)>();
        foreach (var member in members.Where(item => item.Value != 0).OrderByDescending(item => item.Value))
        {
            if ((member.Value & rest) == member.Value)
            {
                taken.Add(member);
                rest &= ~member.Value;
            }
        }

        if (rest != 0 || taken.Count < 2)
        {
            return false;
        }

        names = [.. taken.OrderBy(item => item.Value).Select(item => item.Name)];
        return true;
    }

    /// <summary>il2cpp 嵌套名用 <c>/</c> 或 <c>+</c>，C# 类型键用 <c>.</c>；泛型外层类型上的 <c>`N</c> 元数后缀与去掉元数的拼法对齐。</summary>
    private static string NormalizeNestedName(string fullName)
    {
        if (string.IsNullOrEmpty(fullName))
        {
            return string.Empty;
        }

        var normalized = fullName.Replace('/', '.').Replace('+', '.');
        if (!normalized.Contains('`', StringComparison.Ordinal))
        {
            return normalized;
        }

        var parts = normalized.Split('.');
        for (var i = 0; i < parts.Length; i++)
        {
            var tick = parts[i].IndexOf('`');
            if (tick > 0 && tick + 1 < parts[i].Length && parts[i][(tick + 1)..].All(char.IsDigit))
            {
                parts[i] = parts[i][..tick];
            }
        }

        return string.Join('.', parts);
    }

    /// <summary>
    /// 类型图缺席或 <c>TypeIndex</c> 解成 <c>VALUETYPE</c> 时，<see cref="MetadataTypeNaming.FieldConstant"/>
    /// 读不出数。枚举成员在 v29+ 仍是压缩 I4（il2cpp <c>Enum::GetEnumFieldValue</c>），
    /// 按这条读一次就能把表建起来，不依赖二进制里的 types 表。
    /// </summary>
    private static bool TryCompressedEnumBits(
        MetadataMemberModel model,
        int fieldIndex,
        out ulong value)
    {
        value = 0;
        if (model.Version < 29
            || !model.FieldDefaults.TryGetValue(fieldIndex, out var def)
            || def.DataIndex < 0
            || def.DataIndex >= model.DefaultValueData.Length
            || !MetadataBlobReader.TryReadCompressedInt32(
                model.DefaultValueData.AsSpan()[def.DataIndex..],
                out var number,
                out _))
        {
            return false;
        }

        value = unchecked((uint)number);
        return true;
    }

    private static IEnumerable<MetadataFieldMember> Fields(
        MetadataMemberModel model,
        MetadataTypeMembers type)
    {
        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (index >= 0 && index < model.Fields.Length)
            {
                yield return model.Fields[index];
            }
        }
    }

    private static string ImageName(MetadataMemberModel model, int typeIndex)
    {
        foreach (var image in model.Images)
        {
            if (typeIndex >= image.TypeStart
                && typeIndex < image.TypeStart + image.TypeCount)
            {
                return image.Name;
            }
        }

        return string.Empty;
    }

    internal static ulong? Bits(object? value) => value switch
    {
        null => null,
        bool truth => truth ? 1UL : 0UL,
        char character => character,
        byte number => number,
        ushort number => number,
        uint number => number,
        ulong number => number,
        sbyte number => unchecked((byte)number),
        short number => unchecked((ushort)number),
        int number => unchecked((uint)number),
        long number => unchecked((ulong)number),
        _ => ConvertBits(value)
    };

    private static ulong? ConvertBits(object value)
    {
        try
        {
            return Convert.ToUInt64(value, CultureInfo.InvariantCulture);
        }
        catch (Exception exception) when (
            exception is FormatException or InvalidCastException or OverflowException)
        {
            return null;
        }
    }
}
