using System.Globalization;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

/// <summary>
/// 根据画像里的 C++ 字段列表推结构布局（支持 LP64 / LLP64 / ILP32 及各目标 ABI 对齐规则）。
/// 没有 Clang 探针时用它补 <c>compiled_layouts</c>；同一数据模型下有探针实测值的类型不会被覆盖，
/// 切换数据模型时自动从源码结构重算。结果本身不是事实，调用方仍必须用目标 binary 的 registration 指针图验收。
/// </summary>
public static class PortableRegistrationLayout
{
    private static readonly HashSet<string> Required =
    [
        "Il2CppCodeRegistration",
        "Il2CppMetadataRegistration",
        "Il2CppCodeGenModule"
    ];

    private static readonly Regex TypeName = new(
        @"^[A-Za-z_]\w*$",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    public static SourceProfileBundle Attach(SourceProfileBundle profile)
    {
        ArgumentNullException.ThrowIfNull(profile);
        return AttachCore(profile, SpecForProfile(profile), preserveNullDataModel: true);
    }

    public static SourceProfileBundle Attach(SourceProfileBundle profile, TargetDataModel dataModel)
    {
        ArgumentNullException.ThrowIfNull(profile);
        return AttachCore(profile, SpecForDataModel(dataModel), preserveNullDataModel: false);
    }

    public static SourceProfileBundle Attach(SourceProfileBundle profile, TargetAbiSpec abiSpec)
    {
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentNullException.ThrowIfNull(abiSpec);
        return AttachCore(profile, abiSpec, preserveNullDataModel: false);
    }

    internal static bool MatchesAbi(SourceProfileBundle profile, TargetAbiSpec abiSpec)
    {
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentNullException.ThrowIfNull(abiSpec);
        var profileModel = profile.DataModel ?? TargetDataModel.LP64;
        if (profileModel != abiSpec.DataModel)
        {
            return false;
        }

        return abiSpec.DataModel != TargetDataModel.ILP32
            || (profile.Int64AlignmentBytes == abiSpec.Int64AlignmentBytes
                && profile.DoubleAlignmentBytes == abiSpec.DoubleAlignmentBytes);
    }

    private static TargetAbiSpec SpecForProfile(SourceProfileBundle profile)
    {
        var effectiveModel = profile.DataModel ?? TargetDataModel.LP64;
        if (effectiveModel == TargetDataModel.ILP32
            && profile.Int64AlignmentBytes == 4
            && profile.DoubleAlignmentBytes == 4)
        {
            return TargetAbiSpec.From(TargetAbi.X86_Cdecl);
        }

        return SpecForDataModel(effectiveModel);
    }

    private static TargetAbiSpec SpecForDataModel(TargetDataModel dataModel) => dataModel switch
    {
        TargetDataModel.ILP32 => TargetAbiSpec.From(TargetAbi.Aapcs32),
        TargetDataModel.LLP64 => TargetAbiSpec.From(TargetAbi.Win64),
        _ => TargetAbiSpec.Aapcs64
    };

    private static SourceProfileBundle AttachCore(
        SourceProfileBundle profile,
        TargetAbiSpec abiSpec,
        bool preserveNullDataModel)
    {
        var structs = (profile.Registration?.Structs ?? [])
            .Concat(profile.Layout?.Structs ?? [])
            .Where(item => item.Name.Length > 0)
            .GroupBy(item => item.Name, StringComparer.Ordinal)
            .ToDictionary(
                group => group.Key,
                group => group
                    .OrderByDescending(item => item.Fields.Count)
                    .First(),
                StringComparer.Ordinal);
        var canReuseExisting = MatchesAbi(profile, abiSpec);
        var layouts = canReuseExisting
            ? new Dictionary<string, ClangTypeLayout>(profile.CompiledLayouts, StringComparer.Ordinal)
            : new Dictionary<string, ClangTypeLayout>(StringComparer.Ordinal);
        var alignments = new Dictionary<string, ulong>(StringComparer.Ordinal);
        var visiting = new HashSet<string>(StringComparer.Ordinal);

        bool TryEnsure(string name, out ClangTypeLayout layout, out ulong alignment)
        {
            if (CompiledLayoutLookup.Find(layouts, name) is { } existing)
            {
                layout = existing;
                if (alignments.TryGetValue(name, out alignment))
                {
                    return true;
                }

                // 探针已有布局但尚未记录最大成员对齐：优先由字段定义计算真实对齐，而非按 size 臆测。
                if (structs.TryGetValue(name, out var existingStruct) && visiting.Add(name))
                {
                    var okAlign = TryLayout(existingStruct, TryEnsure, abiSpec, out _, out alignment);
                    visiting.Remove(name);
                    if (okAlign)
                    {
                        alignments[name] = alignment;
                        return true;
                    }
                }

                alignment = existing.Size >= 8 ? 8 : existing.Size >= 4 ? 4 : existing.Size >= 2 ? 2 : (ulong)1;
                return true;
            }

            if (!structs.TryGetValue(name, out var structure) || !visiting.Add(name))
            {
                layout = default!;
                alignment = 0;
                return false;
            }

            var ok = TryLayout(structure, TryEnsure, abiSpec, out layout, out alignment);
            visiting.Remove(name);
            if (ok)
            {
                layouts[name] = layout;
                alignments[name] = alignment;
            }

            return ok;
        }

        foreach (var name in structs.Keys
                     .OrderBy(item => Required.Contains(item) ? 0 : 1)
                     .ThenBy(item => item, StringComparer.Ordinal))
        {
            _ = TryEnsure(name, out _, out _);
        }

        var keepNullProvenance = preserveNullDataModel && profile.DataModel is null;
        return SourceProfileJson.WithContentHash(profile with
        {
            CompiledLayouts = layouts,
            DataModel = keepNullProvenance ? null : abiSpec.DataModel,
            Int64AlignmentBytes = keepNullProvenance ? null : abiSpec.Int64AlignmentBytes,
            DoubleAlignmentBytes = keepNullProvenance ? null : abiSpec.DoubleAlignmentBytes
        });
    }

    private static readonly Regex AlignMacro = new(
        @"\bALIGN_(?:TYPE|FIELD)\s*\(\s*(?<align>\d+)\s*\)",
        RegexOptions.Compiled | RegexOptions.CultureInvariant);

    private static bool TryLayout(
        CppStructProfile structure,
        TryEnsureLayout tryEnsure,
        TargetAbiSpec abiSpec,
        out ClangTypeLayout layout,
        out ulong maximumAlignment)
    {
        var fields = new Dictionary<string, ulong>(StringComparer.Ordinal);
        ulong offset = 0;
        maximumAlignment = 1;
        if (!string.IsNullOrWhiteSpace(structure.BaseType))
        {
            if (!tryEnsure(structure.BaseType, out var baseLayout, out var baseAlignment))
            {
                layout = default!;
                return false;
            }

            foreach (var (baseField, baseOffset) in baseLayout.Fields)
            {
                fields[baseField] = baseOffset;
            }

            offset = baseLayout.Size;
            maximumAlignment = Math.Max(maximumAlignment, baseAlignment);
        }

        var ordered = structure.Fields.OrderBy(field => field.Ordinal).ToList();
        for (var index = 0; index < ordered.Count;)
        {
            var field = ordered[index];
            if (field.UnionGroup is { } group)
            {
                var members = new List<CppFieldProfile>();
                while (index < ordered.Count && ordered[index].UnionGroup == group)
                {
                    members.Add(ordered[index]);
                    index++;
                }

                if (!TryLayoutUnion(members, tryEnsure, abiSpec, offset, fields, out offset, out var align))
                {
                    layout = default!;
                    return false;
                }

                maximumAlignment = Math.Max(maximumAlignment, align);
                continue;
            }

            if (field.BitWidth is >= 0)
            {
                var packed = new List<CppFieldProfile>();
                while (index < ordered.Count
                       && ordered[index].UnionGroup is null
                       && ordered[index].BitWidth is >= 0)
                {
                    packed.Add(ordered[index]);
                    index++;
                }

                if (!TryLayoutBitfields(packed, abiSpec, offset, fields, out offset, out var align))
                {
                    layout = default!;
                    return false;
                }

                maximumAlignment = Math.Max(maximumAlignment, align);
                continue;
            }

            if (!TryStorage(field, tryEnsure, abiSpec, out var size, out var alignment))
            {
                layout = default!;
                return false;
            }

            offset = Align(offset, alignment);
            fields[field.Name] = offset;
            offset = checked(offset + size);
            maximumAlignment = Math.Max(maximumAlignment, alignment);
            index++;
        }

        layout = new ClangTypeLayout(Align(offset, maximumAlignment), fields);
        return true;
    }

    private static bool TryLayoutUnion(
        List<CppFieldProfile> members,
        TryEnsureLayout tryEnsure,
        TargetAbiSpec abiSpec,
        ulong offset,
        Dictionary<string, ulong> fields,
        out ulong next,
        out ulong alignment)
    {
        alignment = 1;
        ulong size = 0;
        foreach (var member in members)
        {
            if (member.BitWidth is > 0)
            {
                if (!TryPrimitive(member.Type, abiSpec, out var unit, out var unitAlign))
                {
                    next = 0;
                    return false;
                }

                alignment = Math.Max(alignment, unitAlign);
                size = Math.Max(size, unit);
                fields[member.Name] = Align(offset, alignment);
                continue;
            }

            if (!TryStorage(member, tryEnsure, abiSpec, out var memberSize, out var memberAlign))
            {
                next = 0;
                return false;
            }

            alignment = Math.Max(alignment, memberAlign);
            size = Math.Max(size, memberSize);
            fields[member.Name] = Align(offset, alignment);
        }

        var start = Align(offset, alignment);
        foreach (var member in members)
        {
            fields[member.Name] = start;
        }

        next = checked(start + Align(size, alignment));
        return true;
    }

    private static bool TryLayoutBitfields(
        List<CppFieldProfile> packed,
        TargetAbiSpec abiSpec,
        ulong offset,
        Dictionary<string, ulong> fields,
        out ulong next,
        out ulong alignment)
    {
        alignment = 1;
        var bitCursor = checked(offset * 8);
        foreach (var field in packed)
        {
            if (field.BitWidth is not { } width || width < 0
                || !TryPrimitive(field.Type, abiSpec, out var unit, out var unitAlign))
            {
                next = offset;
                return false;
            }

            alignment = Math.Max(alignment, unitAlign);
            var unitBits = checked(unit * 8);
            if (width == 0)
            {
                // 零宽位域：强制后续位域对齐到声明类型对齐边界（Itanium C++ / AAPCS64）。
                bitCursor = Align(bitCursor, checked(unitAlign * 8));
                continue;
            }

            var widthBits = (ulong)width;
            // Itanium C++ / AAPCS64 位域打包：若当前位游标放不下而不跨过声明类型自然对齐的存储单元边界，则推进到下一个存储单元边界。
            if (widthBits <= unitBits
                && (bitCursor / unitBits) != ((bitCursor + widthBits - 1) / unitBits))
            {
                bitCursor = Align(bitCursor, unitBits);
            }
            else if (widthBits > unitBits)
            {
                bitCursor = Align(bitCursor, unitBits);
            }

            var unitStart = (bitCursor / unitBits) * unit;
            fields[field.Name] = Math.Max(offset, unitStart);
            bitCursor = checked(bitCursor + widthBits);
        }

        next = (bitCursor + 7) / 8;
        return true;
    }

    private static bool TryStorage(
        CppFieldProfile field,
        TryEnsureLayout tryEnsure,
        TargetAbiSpec abiSpec,
        out ulong size,
        out ulong alignment)
    {
        if (field.NestedFields is { Count: > 0 } nested)
        {
            var synthetic = new CppStructProfile(
                field.Name,
                string.Empty,
                nested.Select((item, index) => item with { Ordinal = index }).ToList());
            if (!TryLayout(synthetic, tryEnsure, abiSpec, out var nestedLayout, out var nestedAlignment))
            {
                size = alignment = 0;
                return false;
            }

            // union 具名成员：重叠后的大小已经是 Align(max, align)。
            if (field.Type.Equals("union", StringComparison.Ordinal))
            {
                ulong unionSize = 0;
                ulong unionAlign = 1;
                foreach (var member in nested)
                {
                    if (member.BitWidth is > 0)
                    {
                        if (!TryPrimitive(member.Type, abiSpec, out var unit, out var unitAlign))
                        {
                            size = alignment = 0;
                            return false;
                        }

                        unionAlign = Math.Max(unionAlign, unitAlign);
                        unionSize = Math.Max(unionSize, unit);
                        continue;
                    }

                    if (!TryStorage(member, tryEnsure, abiSpec, out var memberSize, out var memberAlign))
                    {
                        size = alignment = 0;
                        return false;
                    }

                    unionAlign = Math.Max(unionAlign, memberAlign);
                    unionSize = Math.Max(unionSize, memberSize);
                }

                size = Align(unionSize, unionAlign);
                alignment = unionAlign;
            }
            else
            {
                size = nestedLayout.Size;
                alignment = nestedAlignment;
            }
        }
        else if (!TryPrimitive(field.Type, abiSpec, out size, out alignment)
                 && !TryNamedStruct(field.Type, tryEnsure, out size, out alignment))
        {
            size = alignment = 0;
            return false;
        }

        if (field.ArrayExtent is { } extentText)
        {
            var inner = extentText.Trim().Trim('[', ']').Trim();
            if (ulong.TryParse(
                    inner,
                    NumberStyles.None,
                    CultureInfo.InvariantCulture,
                    out var extent)
                && extent > 0)
            {
                size = checked(size * extent);
            }
            else
            {
                // IL2CPP_ZERO_LEN_ARRAY / 空柔性数组：字段仍占一个偏移，不占大小。
                size = 0;
            }
        }

        return true;
    }

    private static bool TryNamedStruct(
        string type,
        TryEnsureLayout tryEnsure,
        out ulong size,
        out ulong alignment)
    {
        size = alignment = 0;
        var name = StripQualifiers(type);
        if (!TypeName.IsMatch(name) || !tryEnsure(name, out var layout, out var structAlignment))
        {
            return false;
        }

        size = layout.Size;
        alignment = structAlignment;
        return size > 0 || layout.Fields.Count > 0;
    }

    private static bool TryPrimitive(string type, TargetAbiSpec abiSpec, out ulong size, out ulong alignment)
    {
        ulong explicitAlign = 0;
        var stripped = AlignMacro.Replace(type, match =>
        {
            if (ulong.TryParse(match.Groups["align"].Value, NumberStyles.None, CultureInfo.InvariantCulture, out var parsed)
                && parsed > explicitAlign)
            {
                explicitAlign = parsed;
            }

            return string.Empty;
        });

        var cleaned = StripQualifiers(stripped);
        var ptrSize = (ulong)abiSpec.PointerSize;
        if (cleaned.Contains('*', StringComparison.Ordinal)
            || cleaned is "size_t" or "ssize_t" or "ptrdiff_t" or "intptr_t" or "uintptr_t"
                or "il2cpp_array_size_t" or "Il2CppMethodPointer" or "InvokerMethod" or "Il2CppGCHandle"
            || cleaned.EndsWith("Handle", StringComparison.Ordinal))
        {
            size = ptrSize;
            alignment = Math.Max(ptrSize, explicitAlign);
            return true;
        }

        if (cleaned is "long" or "unsigned long" or "signed long" or "long int" or "unsigned long int")
        {
            size = (ulong)abiSpec.LongSizeBytes;
            alignment = Math.Max(size, explicitAlign);
            return true;
        }

        if (cleaned is "double")
        {
            size = 8;
            alignment = Math.Max((ulong)abiSpec.DoubleAlignmentBytes, explicitAlign);
            return true;
        }

        if (cleaned is "int64_t" or "uint64_t" or "int64" or "uint64"
            or "long long" or "unsigned long long" or "signed long long"
            or "long long int" or "unsigned long long int")
        {
            size = 8;
            alignment = Math.Max((ulong)abiSpec.Int64AlignmentBytes, explicitAlign);
            return true;
        }

        if (cleaned is "GenericParameterConstraintIndex"
            or "int16_t" or "uint16_t" or "int16" or "uint16"
            or "short" or "unsigned short" or "signed short" or "short int" or "unsigned short int"
            or "Il2CppChar" or "char16_t")
        {
            size = 2;
            alignment = Math.Max(2UL, explicitAlign);
            return true;
        }

        if (cleaned is "int8_t" or "uint8_t" or "int8" or "uint8"
            or "char" or "unsigned char" or "signed char" or "bool" or "byte")
        {
            size = 1;
            alignment = Math.Max(1UL, explicitAlign);
            return true;
        }

        if (cleaned is "int32_t" or "uint32_t" or "int32" or "uint32"
            or "int" or "unsigned int" or "signed int" or "unsigned" or "signed"
            or "float" or "il2cpp_hresult_t" or "il2cpp_array_lower_bound_t" or "Il2CppTypeEnum"
            || cleaned.StartsWith("enum ", StringComparison.Ordinal)
            || cleaned.EndsWith("Index", StringComparison.Ordinal)
            || cleaned.EndsWith("Enum", StringComparison.Ordinal)
            || cleaned.EndsWith("Kind", StringComparison.Ordinal)
            || cleaned.EndsWith("DataType", StringComparison.Ordinal)
            || cleaned.EndsWith("DefinitionData", StringComparison.Ordinal))
        {
            size = 4;
            alignment = Math.Max(4UL, explicitAlign);
            return true;
        }

        size = alignment = 0;
        return false;
    }

    private static string StripQualifiers(string type)
    {
        var tokens = type.Split([' ', '\t', '\r', '\n'], StringSplitOptions.RemoveEmptyEntries);
        var filtered = tokens.Where(token => token is not ("const" or "volatile" or "struct" or "class"));
        return string.Join(' ', filtered);
    }

    private static ulong Align(ulong value, ulong alignment) =>
        alignment <= 1
            ? value
            : checked((value + alignment - 1) & ~(alignment - 1));

    private delegate bool TryEnsureLayout(string name, out ClangTypeLayout layout, out ulong alignment);
}
