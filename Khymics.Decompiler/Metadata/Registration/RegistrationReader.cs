using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Metadata;

public sealed class RegistrationReader(
    IBinaryImage image,
    SourceProfileBundle profile,
    EvidenceConfidence profileConfidence,
    TargetDataModel? dataModel = null)
{
    private const ulong MaximumRegistrationCount = 100_000_000;
    private readonly TargetDataModel _dataModel = dataModel
        ?? profile.DataModel
        ?? TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian).DataModel;

    public ProvenFact<CodeRegistration> ReadCodeRegistration(ulong address)
    {
        var structure = RequiredStruct("Il2CppCodeRegistration");
        var layout = RequiredLayout(structure.Name);
        var genericMethods = ReadTable(address, structure, layout, "genericMethodPointersCount", "genericMethodPointers");
        // 全版本 Unity（2020–6000.6）中 genericAdjustorThunks 均无独立计数字段，与 genericMethodPointers 共享 genericMethodPointersCount。
        var genericAdjustorThunks = ReadTable(address, structure, layout, "genericAdjustorThunksCount", "genericAdjustorThunks")
            ?? (genericMethods is { Count: > 0 } gm
                ? ReadSharedCountTable(address, layout, "genericAdjustorThunks", gm.Count)
                : null);
        var result = new CodeRegistration(
            address,
            ReadTable(address, structure, layout, "reversePInvokeWrapperCount", "reversePInvokeWrappers"),
            genericMethods,
            ReadTable(address, structure, layout, "invokerPointersCount", "invokerPointers"),
            ReadTable(address, structure, layout, "codeGenModulesCount", "codeGenModules"),
            genericAdjustorThunks);
        return Fact(result, address, structure.Name);
    }

    public ProvenFact<MetadataRegistration> ReadMetadataRegistration(ulong address)
    {
        var structure = RequiredStruct("Il2CppMetadataRegistration");
        var layout = RequiredLayout(structure.Name);
        var result = new MetadataRegistration(
            address,
            ReadTable(address, structure, layout, "genericClassesCount", "genericClasses"),
            ReadTable(address, structure, layout, "genericInstsCount", "genericInsts"),
            ReadTable(address, structure, layout, "genericMethodTableCount", "genericMethodTable"),
            ReadTable(address, structure, layout, "typesCount", "types"),
            ReadTable(address, structure, layout, "methodSpecsCount", "methodSpecs"),
            ReadTable(address, structure, layout, "fieldOffsetsCount", "fieldOffsets"),
            ReadTable(address, structure, layout, "typeDefinitionsSizesCount", "typeDefinitionsSizes"),
            ReadTable(address, structure, layout, "metadataUsagesCount", "metadataUsages"),
            ReadTable(address, structure, layout, "alwaysInitMetadataUsagesCount", "alwaysInitMetadataUsages"));
        return Fact(result, address, structure.Name);
    }

    public ProvenFact<CodeGenModule> ReadCodeGenModule(ulong address)
    {
        var structure = RequiredStruct("Il2CppCodeGenModule");
        var layout = RequiredLayout(structure.Name);
        var namePointer = ReadPointerField(address, layout, "moduleName");
        var name = image.ReadCString(namePointer);
        var methods = ReadTable(
                address,
                structure,
                layout,
                "methodPointerCount",
                "methodPointers")
            ?? throw new InvalidDataException("Il2CppCodeGenModule 缺少 method pointer 表。");
        // 全版本 Unity 中 Il2CppCodeGenModule.invokerIndices 均无独立计数字段，与 methodPointers 共享 methodPointerCount。
        var invokerIndices = ReadTable(address, structure, layout, "invokerIndicesCount", "invokerIndices")
            ?? (methods.Count > 0
                ? ReadSharedCountTable(address, layout, "invokerIndices", methods.Count)
                : null);
        var result = new CodeGenModule(
            address,
            name,
            methods,
            ReadTable(address, structure, layout, "adjustorThunkCount", "adjustorThunks"),
            invokerIndices,
            ReadTable(address, structure, layout, "rgctxRangesCount", "rgctxRanges"),
            ReadTable(address, structure, layout, "rgctxsCount", "rgctxs"));
        return Fact(result, address, structure.Name);
    }

    public bool ValidatePointerGraph(
        CodeRegistration code,
        MetadataRegistration metadata,
        out IReadOnlyList<string> failures)
    {
        var result = new List<string>();
        Validate(code.ReversePInvokeWrappers, "reverse P/Invoke wrappers", result);
        Validate(code.GenericMethodPointers, "generic method pointers", result);
        Validate(code.GenericAdjustorThunks, "generic adjustor thunks", result);
        Validate(code.InvokerPointers, "invoker pointers", result);
        Validate(code.CodeGenModules, "codegen modules", result);
        Validate(metadata.GenericClasses, "generic classes", result);
        Validate(metadata.GenericInstantiations, "generic instantiations", result);
        Validate(metadata.GenericMethodTable, "generic method table", result);
        Validate(metadata.Types, "types", result);
        Validate(metadata.MethodSpecs, "method specs", result);
        Validate(metadata.FieldOffsets, "field offsets", result);
        Validate(metadata.TypeDefinitionSizes, "type definition sizes", result);
        Validate(metadata.MetadataUsages, "metadata usages", result);
        Validate(metadata.AlwaysInitMetadataUsages, "always-init metadata usages", result);
        failures = result;
        return result.Count == 0;
    }

    private RegistrationTable? ReadSharedCountTable(
        ulong address,
        ClangTypeLayout layout,
        string pointerName,
        ulong sharedCount)
    {
        if (!CompiledLayoutLookup.TryOffset(layout, pointerName, out var pointerOffset))
        {
            return null;
        }

        ulong pointer;
        try
        {
            pointer = image.ReadRelocatedPointer(checked(address + pointerOffset));
        }
        catch (InvalidDataException)
        {
            return null;
        }

        if (pointer == 0)
        {
            return null;
        }

        if (!image.IsReadableVirtualAddress(pointer))
        {
            return null;
        }

        return new RegistrationTable(sharedCount, pointer);
    }

    private RegistrationTable? ReadTable(
        ulong address,
        CppStructProfile structure,
        ClangTypeLayout layout,
        string countName,
        string pointerName)
    {
        if (!CompiledLayoutLookup.TryOffset(layout, countName, out var countOffset)
            || !CompiledLayoutLookup.TryOffset(layout, pointerName, out var pointerOffset))
        {
            return null;
        }

        var field = FindStructField(structure, countName)
            ?? throw new InvalidDataException(
                $"{structure.Name}.{countName} 缺少源码字段描述。");
        var countAddress = checked(address + countOffset);
        if (image.TryGetRelocationTarget(countAddress, out _))
        {
            throw new InvalidDataException(
                $"{structure.Name}.{countName} 地址 0x{countAddress:X} 上存在重定位（实为指针而非计数）。");
        }

        var count = ReadCount(countAddress, field.Type);
        if (count > MaximumRegistrationCount)
        {
            throw new InvalidDataException(
                $"{structure.Name}.{countName}={count} 超过安全上限。");
        }

        var pointer = image.ReadRelocatedPointer(checked(address + pointerOffset));
        var table = new RegistrationTable(count, pointer);
        if (count > 0
            && !image.IsReadableVirtualAddress(pointer))
        {
            throw new InvalidDataException(
                $"{structure.Name}.{pointerName} 指针 0x{pointer:X} 不在可读内存段。");
        }

        return table;
    }

    private ulong ReadPointerField(
        ulong address,
        ClangTypeLayout layout,
        string field)
    {
        if (!CompiledLayoutLookup.TryOffset(layout, field, out var offset))
        {
            throw new InvalidDataException($"布局中缺少字段 {field}。");
        }

        return image.ReadRelocatedPointer(checked(address + offset));
    }

    /// <summary>
    /// 只读结构里一张表的计数：不读别的表、不建事实，布局里没有这个字段或地址读不到时返回 false。
    /// 按重定位逐条试 registration 基址时先用它筛——几乎每条都不是，整读一遍要读八张表、建一份证据，读不成的还抛异常。
    /// </summary>
    public bool TryReadTableCount(ulong address, string structName, string countName, out ulong count)
    {
        count = 0;
        if (!_countFields.TryGetValue((structName, countName), out var field))
        {
            field = CountField(structName, countName);
            _countFields[(structName, countName)] = field;
        }

        if (field is not { } known || address > ulong.MaxValue - known.Offset)
        {
            return false;
        }

        var at = address + known.Offset;
        switch (known.Width)
        {
            case CountWidth.Int64:
                return image.TryReadUInt64(at, out count);
            case CountWidth.Pointer:
                return image.TryReadPointer(at, out count);

            default:
                var read = image.TryReadUInt32(at, out var narrow);
                count = narrow;
                return read;
        }
    }

    private readonly Dictionary<(string Structure, string Count), (ulong Offset, CountWidth Width)?> _countFields = [];

    private (ulong Offset, CountWidth Width)? CountField(string structName, string countName)
    {
        var structure = profile.Registration.Structs.FirstOrDefault(item => item.Name == structName)
            ?? profile.Layout.Structs.FirstOrDefault(item => item.Name == structName);
        if (structure is null
            || FindStructField(structure, countName) is not { } field)
        {
            return null;
        }

        try
        {
            return CompiledLayoutLookup.TryOffset(RequiredLayout(structure.Name), countName, out var offset)
                ? (offset, WidthOf(field.Type))
                : null;
        }
        catch (InvalidDataException)
        {
            return null;
        }
    }

    private enum CountWidth
    {
        Int32,
        Int64,
        Pointer
    }

    private CountWidth WidthOf(string type)
    {
        var normalized = type.Replace("const", string.Empty, StringComparison.Ordinal).Trim();
        if (normalized.Contains("64", StringComparison.Ordinal))
        {
            return CountWidth.Int64;
        }

        if (normalized.Contains("size_t", StringComparison.Ordinal)
            || normalized.Contains("intptr_t", StringComparison.Ordinal)
            || normalized.Contains("uintptr_t", StringComparison.Ordinal))
        {
            return CountWidth.Pointer;
        }

        if (normalized is "long" or "unsigned long" or "signed long" or "long int" or "unsigned long int")
        {
            return _dataModel == TargetDataModel.LP64 ? CountWidth.Int64 : CountWidth.Int32;
        }

        return CountWidth.Int32;
    }

    private ulong ReadCount(ulong address, string type) => WidthOf(type) switch
    {
        CountWidth.Int64 => image.ReadUInt64(address),
        CountWidth.Pointer => image.ReadPointer(address),
        _ => image.ReadUInt32(address)
    };

    private void Validate(
        RegistrationTable? table,
        string name,
        ICollection<string> failures)
    {
        if (table is null)
        {
            return;
        }

        if (table.Value.Count > MaximumRegistrationCount)
        {
            failures.Add($"{name} count 超过安全上限。");
        }
        else if (table.Value.Count == 0 && table.Value.Address != 0)
        {
            failures.Add($"{name} count 为 0 但指针非空。");
        }
        else if (table.Value.Count > 0
                 && !image.IsReadableVirtualAddress(table.Value.Address))
        {
            failures.Add($"{name} 指针 0x{table.Value.Address:X} 不在可读内存段。");
        }

    }

    private CppStructProfile RequiredStruct(string name) =>
        profile.Registration.Structs.FirstOrDefault(item => item.Name == name)
        ?? profile.Layout.Structs.FirstOrDefault(item => item.Name == name)
        ?? throw new InvalidDataException($"source profile 缺少 {name}。");

    private static CppFieldProfile? FindStructField(CppStructProfile structure, string name)
    {
        var exact = structure.Fields.FirstOrDefault(item => item.Name == name);
        if (exact is not null)
        {
            return exact;
        }

        var wanted = name.Replace("_", string.Empty, StringComparison.Ordinal)
            .ToLowerInvariant();
        return structure.Fields.FirstOrDefault(item =>
            item.Name.Replace("_", string.Empty, StringComparison.Ordinal)
                .ToLowerInvariant() == wanted);
    }

    private ClangTypeLayout RequiredLayout(string name) =>
        CompiledLayoutLookup.Required(profile.CompiledLayouts, name);

    private ProvenFact<T> Fact<T>(T value, ulong address, string structure)
    {
        var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Registration,
                    profileConfidence,
                    $"registration.{structure}",
                    $"按 source profile {profile.UnityVersion} 读取",
                    address,
                    null,
                    UnityProfile: profile.ContentHash)
            ]);
        return new ProvenFact<T>(value, profileConfidence, evidence);
    }
}
