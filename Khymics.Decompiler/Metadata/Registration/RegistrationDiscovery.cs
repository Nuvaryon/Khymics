using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Metadata;

public sealed record RegistrationDiscoveryResult(
    ProvenFact<CodeRegistration> Code,
    ProvenFact<MetadataRegistration> Metadata);

public static class RegistrationDiscovery
{
    public static RegistrationDiscoveryResult Discover(
        IBinaryImage image,
        SourceProfileBundle profile,
        int typeDefinitionCount,
        EvidenceConfidence profileConfidence = EvidenceConfidence.Fact)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(profile);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(typeDefinitionCount);
        var abiSpec = TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian);
        if (!PortableRegistrationLayout.MatchesAbi(profile, abiSpec)
            && ((profile.Layout?.Structs.Count ?? 0) > 0 || (profile.Registration?.Structs.Count ?? 0) > 0))
        {
            profile = PortableRegistrationLayout.Attach(profile, abiSpec);
        }

        var reader = new RegistrationReader(
            image,
            profile,
            profileConfidence,
            abiSpec.DataModel);
        var code = DiscoverCode(image, profile, reader);
        var metadata = DiscoverMetadata(
            image,
            profile,
            reader,
            typeDefinitionCount);
        return new RegistrationDiscoveryResult(
            WithDiscoveryEvidence(
                code,
                "registration.discovery.code",
                code.Value.Address,
                "唯一最高分候选且前 40 个 CodeGenModule 全部通过名称/表边界验证"),
            WithDiscoveryEvidence(
                metadata,
                "registration.discovery.metadata",
                metadata.Value.Address,
                "fieldOffsets/typeDefinitionSizes 计数等于 metadata typeDefinitions，"
                + "且抽样指针至少 85% 可读"));
    }

    internal static bool IsCodeGenModuleName(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.EndsWith(".dll", StringComparison.Ordinal)
            || string.Equals(name, "__Generated", StringComparison.Ordinal));

    private static ProvenFact<CodeRegistration> DiscoverCode(
        IBinaryImage image,
        SourceProfileBundle profile,
        RegistrationReader reader)
    {
        var layout = RequiredLayout(profile, "Il2CppCodeRegistration");
        if (!CompiledLayoutLookup.TryOffset(layout, "codeGenModules", out var pointerOffset)
            || !CompiledLayoutLookup.TryOffset(layout, "codeGenModulesCount", out _))
        {
            throw new InvalidDataException(
                "source profile 缺少 codeGenModules count/pointer 布局。");
        }

        // 先按「指向 *.dll / __Generated 的 reloc → CodeGenModule → 指针表 → CR」找。
        // 把每条 reloc 都当 CR 基址扫，27 万候选会大量同分，UniqueBest 直接失败。
        if (TryDiscoverCodeByModuleNames(image, profile, reader, pointerOffset) is { } named)
        {
            return named;
        }

        var field = DiscoverCodeGenModulesField(image, profile, reader);
        if (field is not null)
        {
            return field;
        }

        var candidates = new List<(ProvenFact<CodeRegistration> Fact, int Score)>();
        foreach (var relocationOffset in image.RelocationAddresses)
        {
            if (relocationOffset < pointerOffset)
            {
                continue;
            }

            var address = relocationOffset - pointerOffset;
            try
            {
                var fact = reader.ReadCodeRegistration(address);
                if (ScoreCodeGenModules(image, reader, fact.Value) is not { } score)
                {
                    continue;
                }

                candidates.Add((fact, score));
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                // Relocation only supplies a candidate base; all structure
                // invariants must pass before it can become a fact.
            }
        }

        return UniqueBest(candidates, "Il2CppCodeRegistration");
    }

    private static int? ScoreCodeGenModules(
        IBinaryImage image,
        RegistrationReader reader,
        CodeRegistration code)
    {
        if (code.CodeGenModules is not { Count: >= 1 } modules
            || modules.Count > int.MaxValue)
        {
            return null;
        }

        var probe = (int)Math.Min(modules.Count, 40);
        var valid = 0;
        for (var index = 0; index < probe; index++)
        {
            var moduleAddress = image.ReadRelocatedPointer(checked(
                modules.Address + (ulong)index * (ulong)image.PointerSize));
            var module = reader.ReadCodeGenModule(moduleAddress);
            if (IsCodeGenModuleName(module.Value.Name)
                && module.Value.MethodPointers.Count <= 10_000_000)
            {
                valid++;
            }
        }

        return valid == probe ? valid : null;
    }

    private static ProvenFact<CodeRegistration>? TryDiscoverCodeByModuleNames(
        IBinaryImage image,
        SourceProfileBundle profile,
        RegistrationReader reader,
        ulong codeGenModulesOffset)
    {
        var moduleLayout = RequiredLayout(profile, "Il2CppCodeGenModule");
        if (!CompiledLayoutLookup.TryOffset(moduleLayout, "moduleName", out var nameOffset))
        {
            nameOffset = 0;
        }

        var modules = new Dictionary<ulong, string>();
        foreach (var relocationOffset in image.RelocationAddresses)
        {
            if (relocationOffset < nameOffset
                || !image.TryGetRelocationTarget(relocationOffset, out var target)
                || target == 0
                || !IsReadableDataAddress(image, target)
                || !LooksLikeIdentifierPointer(image, target)
                || !image.TryReadCString(target, out var name, 160)
                || !IsCodeGenModuleName(name))
            {
                continue;
            }

            var address = relocationOffset - nameOffset;
            try
            {
                var module = reader.ReadCodeGenModule(address);
                if (string.IsNullOrEmpty(name)
                    || !string.Equals(module.Value.Name, name, StringComparison.Ordinal)
                    || module.Value.MethodPointers.Count > 10_000_000)
                {
                    continue;
                }

                modules[address] = name;
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                // Il2CppImage.name 也指向 *.dll；当 CodeGenModule 读失败即可排除。
            }
        }

        if (modules.Count < 1)
        {
            return null;
        }

        var slots = new List<ulong>();
        foreach (var relocationOffset in image.RelocationAddresses)
        {
            if (image.TryGetRelocationTarget(relocationOffset, out var target)
                && modules.ContainsKey(target))
            {
                slots.Add(relocationOffset);
            }
        }

        slots.Sort();
        var stride = (ulong)image.PointerSize;
        var tables = new List<(ulong Address, int Count)>();
        var start = 0;
        while (start < slots.Count)
        {
            var end = start + 1;
            while (end < slots.Count && slots[end] == slots[end - 1] + stride)
            {
                end++;
            }

            var count = end - start;
            if (count >= 1)
            {
                tables.Add((slots[start], count));
            }

            start = end;
        }

        var matches = new List<ProvenFact<CodeRegistration>>();
        foreach (var (tableAddress, tableCount) in tables)
        {
            foreach (var relocationOffset in image.RelocationAddresses)
            {
                if (relocationOffset < codeGenModulesOffset
                    || !image.TryGetRelocationTarget(relocationOffset, out var target)
                    || target != tableAddress)
                {
                    continue;
                }

                try
                {
                    var fact = reader.ReadCodeRegistration(
                        relocationOffset - codeGenModulesOffset);
                    if (fact.Value.CodeGenModules is { } found
                        && found.Address == tableAddress
                        && found.Count == (ulong)tableCount
                        && ScoreCodeGenModules(image, reader, fact.Value) is not null)
                    {
                        var hasValidHead = fact.Value.GenericMethodPointers is { Count: > 0 } gmp
                            && HasExecutableTableEntries(image, gmp.Address, gmp.Count, allowAllZero: false)
                            && fact.Value.InvokerPointers is { Count: > 0 } inv
                            && HasExecutableTableEntries(image, inv.Address, inv.Count, allowAllZero: false);
                        if (!hasValidHead
                            && relocationOffset >= (ulong)image.PointerSize
                            && TryRecoverFullCodeRegistration(
                                image,
                                relocationOffset - (ulong)image.PointerSize,
                                found,
                                out var recovered))
                        {
                            var recoveredEvidence = new EvidenceSet(
                                [
                                    new EvidenceRef(
                                        EvidenceSourceKind.Registration,
                                        EvidenceConfidence.Fact,
                                        "registration.discovery.codegen-modules-recovered",
                                        "由已验证的 codeGenModules 回溯恢复完整 Il2CppCodeRegistration（含 genericMethodPointers / invokerPointers）",
                                        AddressStart: recovered.Address,
                                        AddressEnd: relocationOffset + (ulong)image.PointerSize,
                                        UnityProfile: profile.ContentHash)
                                ]);
                            matches.Add(new ProvenFact<CodeRegistration>(
                                recovered,
                                EvidenceConfidence.Fact,
                                recoveredEvidence));
                        }
                        else
                        {
                            matches.Add(fact);
                        }
                    }
                }
                catch (Exception exception) when (
                    exception is InvalidDataException
                        or OverflowException
                        or ArgumentOutOfRangeException)
                {
                    // Candidate rejected.
                }
            }
        }

        var unique = matches
            .DistinctBy(item => item.Value.Address)
            .ToArray();
        return unique.Length == 1
            ? unique[0]
            : null;
    }

    private static bool IsReadableDataAddress(IBinaryImage image, ulong address) =>
        image.MemoryRanges.Any(range =>
            range.ContainsMemoryAddress(address)
            && range.IsReadable
            && !range.IsExecutable);

    private static bool LooksLikeIdentifierPointer(IBinaryImage image, ulong address)
    {
        if (!image.TryReadBytes(address, 1, out var bytes) || bytes.IsEmpty)
        {
            return false;
        }

        var first = bytes.Span[0];
        return first is (>= (byte)'A' and <= (byte)'Z')
            or (>= (byte)'a' and <= (byte)'z')
            or (byte)'_';
    }

    private static ProvenFact<CodeRegistration>? DiscoverCodeGenModulesField(
        IBinaryImage image,
        SourceProfileBundle profile,
        RegistrationReader reader)
    {
        var candidates = new List<(ulong FieldAddress, RegistrationTable Table, int Score)>();
        var pointerWidth = (ulong)image.PointerSize;
        foreach (var relocationOffset in image.RelocationAddresses)
        {
            if (relocationOffset < pointerWidth
                || !image.TryReadUInt32(
                    relocationOffset - pointerWidth,
                    out var count)
                || count is < 1 or > 100_000
                || !image.TryGetRelocationTarget(
                    relocationOffset,
                    out var tableAddress))
            {
                continue;
            }

            try
            {
                var probe = Math.Min((int)count, 40);
                var valid = 0;
                for (var index = 0; index < probe; index++)
                {
                    var moduleAddress = image.ReadRelocatedPointer(checked(
                        tableAddress + (ulong)index * (ulong)image.PointerSize));
                    var module = reader.ReadCodeGenModule(moduleAddress);
                    if (IsCodeGenModuleName(module.Value.Name))
                    {
                        valid++;
                    }
                }

                if (valid == probe)
                {
                    candidates.Add((
                        relocationOffset,
                        new RegistrationTable(count, tableAddress),
                        valid));
                }
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                // Candidate rejected.
            }
        }

        var ranked = candidates
            .OrderByDescending(candidate => candidate.Score)
            .ThenBy(candidate => candidate.FieldAddress)
            .ToArray();
        if (ranked.Length == 0
            || ranked.Length > 1 && ranked[0].Score == ranked[1].Score)
        {
            return null;
        }

        var selected = ranked[0];
        var fieldBase = selected.FieldAddress - pointerWidth;
        var layout = RequiredLayout(profile, "Il2CppCodeRegistration");
        if (CompiledLayoutLookup.TryOffset(layout, "codeGenModules", out var profilePointerOffset)
            && selected.FieldAddress >= profilePointerOffset)
        {
            try
            {
                var nativeFact = reader.ReadCodeRegistration(selected.FieldAddress - profilePointerOffset);
                if (nativeFact.Value.CodeGenModules is { } nativeModules
                    && nativeModules.Address == selected.Table.Address
                    && nativeModules.Count == selected.Table.Count
                    && nativeFact.Value.GenericMethodPointers is { Count: > 0 } gmp
                    && HasExecutableTableEntries(image, gmp.Address, gmp.Count, allowAllZero: false)
                    && nativeFact.Value.InvokerPointers is { Count: > 0 } inv
                    && HasExecutableTableEntries(image, inv.Address, inv.Count, allowAllZero: false))
                {
                    return nativeFact;
                }
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                // 当前 profile 的 Il2CppCodeRegistration 偏移与目标不匹配，尝试跨版本布局回溯恢复。
            }
        }

        if (TryRecoverFullCodeRegistration(image, fieldBase, selected.Table, out var recovered))
        {
            var recoveredEvidence = new EvidenceSet(
                [
                    new EvidenceRef(
                        EvidenceSourceKind.Registration,
                        EvidenceConfidence.Fact,
                        "registration.discovery.codegen-modules-recovered",
                        "由已验证的 codeGenModules 回溯恢复完整 Il2CppCodeRegistration（含 genericMethodPointers / invokerPointers）",
                        AddressStart: recovered.Address,
                        AddressEnd: selected.FieldAddress + pointerWidth,
                        UnityProfile: profile.ContentHash)
                ]);
            return new ProvenFact<CodeRegistration>(
                recovered,
                EvidenceConfidence.Fact,
                recoveredEvidence);
        }

        var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Registration,
                    EvidenceConfidence.Fact,
                    "registration.discovery.codegen-modules",
                    "版本无关地验证 count/pointer 对及前 40 个 CodeGenModule",
                    AddressStart: fieldBase,
                    AddressEnd: selected.FieldAddress + pointerWidth,
                    UnityProfile: profile.ContentHash)
            ]);
        return new ProvenFact<CodeRegistration>(
            new CodeRegistration(
                fieldBase,
                null,
                null,
                null,
                selected.Table),
            EvidenceConfidence.Fact,
            evidence);
    }

    /// <summary>
    /// 当所选 profile 的 <c>Il2CppCodeRegistration.codeGenModules</c> 偏移与目标二进制不一致时
    /// （例如同为 md29 的 2021.3 [+0x68/+0x70] 与 2022.1+ [+0x78/+0x80]），从已锚定的
    /// <c>codeGenModulesCount</c> 回溯验证 Unity 2020–6000 四种标准头布局（按指针宽缩放，支持 32/64 位），恢复
    /// <c>reversePInvokeWrappers</c>、<c>genericMethodPointers</c>、<c>genericAdjustorThunks</c>、<c>invokerPointers</c>。
    /// </summary>
    private static bool TryRecoverFullCodeRegistration(
        IBinaryImage image,
        ulong codeGenModulesCountAddress,
        RegistrationTable codeGenModules,
        out CodeRegistration recovered)
    {
        recovered = default!;
        var p = (ulong)image.PointerSize;
        if (p is not (4 or 8))
        {
            return false;
        }

        // Unity 2020–6000 全部四种 Il2CppCodeRegistration 布局的 (codeGenModulesCount 偏移, 是否含 genericAdjustorThunks)
        (ulong CountOffset, bool HasAdjustorThunks)[] layouts =
        [
            (15 * p, true),  // 2022.1+ – 6000.6 (0x78 / 0x3C)
            (13 * p, true),  // 2020.3 – 2021.3 / 2022.1 early (0x68 / 0x34)
            (12 * p, false), // 2020.2 (0x60 / 0x30)
            (14 * p, false)  // 2020.1 (0x70 / 0x38)
        ];

        CodeRegistration? found = null;
        foreach (var (countOffset, hasAdjustorThunks) in layouts)
        {
            if (codeGenModulesCountAddress < countOffset)
            {
                continue;
            }

            var baseAddr = codeGenModulesCountAddress - countOffset;
            if (!TryReadValidatedTable(image, baseAddr, 0, p, 100_000, requireExecutableEntries: true, allowEmpty: true, out var reversePInvoke)
                || !TryReadValidatedTable(image, baseAddr, 2 * p, 3 * p, 5_000_000, requireExecutableEntries: true, allowEmpty: false, out var genericMethods))
            {
                continue;
            }

            RegistrationTable? adjustorThunks = null;
            ulong invokerCountOffset;
            ulong invokerPtrOffset;
            if (hasAdjustorThunks)
            {
                if (!TryReadPointer(image, baseAddr + 4 * p, out var adjustorPtr))
                {
                    continue;
                }

                if (adjustorPtr != 0
                    && (!IsInLoadSegment(image, adjustorPtr)
                        || !HasExecutableTableEntries(image, adjustorPtr, genericMethods.Count, allowAllZero: true)))
                {
                    continue;
                }

                if (adjustorPtr != 0)
                {
                    adjustorThunks = new RegistrationTable(genericMethods.Count, adjustorPtr);
                }

                invokerCountOffset = 5 * p;
                invokerPtrOffset = 6 * p;
            }
            else
            {
                invokerCountOffset = 4 * p;
                invokerPtrOffset = 5 * p;
            }

            if (!TryReadValidatedTable(image, baseAddr, invokerCountOffset, invokerPtrOffset, 1_000_000, requireExecutableEntries: true, allowEmpty: false, out var invokers))
            {
                continue;
            }

            var candidate = new CodeRegistration(
                baseAddr,
                reversePInvoke,
                genericMethods,
                invokers,
                codeGenModules,
                adjustorThunks);
            if (found is not null)
            {
                // 多个布局同时通过校验时不猜测。
                return false;
            }

            found = candidate;
        }

        if (found is null)
        {
            return false;
        }

        recovered = found;
        return true;
    }

    private static bool TryReadValidatedTable(
        IBinaryImage image,
        ulong baseAddr,
        ulong countOffset,
        ulong pointerOffset,
        ulong maxCount,
        bool requireExecutableEntries,
        bool allowEmpty,
        out RegistrationTable table)
    {
        table = default;
        var countAddr = baseAddr + countOffset;
        if (image.TryGetRelocationTarget(countAddr, out _)
            || !image.TryReadUInt32(countAddr, out var count)
            || count > maxCount
            || (!allowEmpty && count == 0)
            || !TryReadPointer(image, baseAddr + pointerOffset, out var ptr))
        {
            return false;
        }

        if (count == 0)
        {
            if (ptr != 0)
            {
                return false;
            }

            table = new RegistrationTable(0, 0);
            return true;
        }

        if (!IsInLoadSegment(image, ptr)
            || (requireExecutableEntries && !HasExecutableTableEntries(image, ptr, count, allowAllZero: false)))
        {
            return false;
        }

        table = new RegistrationTable(count, ptr);
        return true;
    }

    private static bool TryReadPointer(IBinaryImage image, ulong address, out ulong value)
    {
        try
        {
            value = image.ReadRelocatedPointer(address);
            return true;
        }
        catch (InvalidDataException)
        {
            value = 0;
            return false;
        }
    }

    private static bool IsInLoadSegment(IBinaryImage image, ulong address) =>
        address != 0 && image.IsReadableVirtualAddress(address);

    private static bool HasExecutableTableEntries(IBinaryImage image, ulong tableAddress, ulong count, bool allowAllZero)
    {
        var probe = (int)Math.Min(count, 16);
        var nonZero = 0;
        for (var index = 0; index < probe; index++)
        {
            if (!TryReadPointer(image, checked(tableAddress + (ulong)index * (ulong)image.PointerSize), out var entry))
            {
                return false;
            }

            if (entry == 0)
            {
                continue;
            }

            if (!image.IsExecutableVirtualAddress(entry))
            {
                return false;
            }

            nonZero++;
        }

        return allowAllZero || nonZero > 0;
    }

    private static ProvenFact<MetadataRegistration> DiscoverMetadata(
        IBinaryImage image,
        SourceProfileBundle profile,
        RegistrationReader reader,
        int typeDefinitionCount)
    {
        var layout = RequiredLayout(profile, "Il2CppMetadataRegistration");
        if (!CompiledLayoutLookup.TryOffset(layout, "fieldOffsets", out var pointerOffset))
        {
            throw new InvalidDataException(
                "source profile 缺少 MetadataRegistration.fieldOffsets 布局。");
        }

        var candidates = new List<(ProvenFact<MetadataRegistration> Fact, int Score)>();
        foreach (var relocationOffset in image.RelocationAddresses)
        {
            if (relocationOffset < pointerOffset)
            {
                continue;
            }

            var address = relocationOffset - pointerOffset;
            // 先只读 fieldOffsetsCount：计数不等于 typeDefinitions 数的，整读之后一样会被拒。几乎每条重定位都是这种，
            // 整读要对每条读八张表、建一份证据，读不成的还抛异常（g1 七十万条重定位：4 秒、6.7 GB 临时分配）。
            if (!reader.TryReadTableCount(address, "Il2CppMetadataRegistration", "fieldOffsetsCount", out var fieldCount)
                || fieldCount != (ulong)typeDefinitionCount)
            {
                continue;
            }

            try
            {
                var fact = reader.ReadMetadataRegistration(address);
                if (fact.Value.FieldOffsets is not { Count: > 0 } fields
                    || fact.Value.TypeDefinitionSizes is not { Count: > 0 } sizes
                    || fields.Count != sizes.Count
                    || fields.Count != (ulong)typeDefinitionCount
                    || !reader.ValidatePointerGraph(
                        new CodeRegistration(address, null, null, null, null),
                        fact.Value,
                        out _))
                {
                    continue;
                }

                var sampled = 0;
                var valid = 0;
                var step = Math.Max(1UL, fields.Count / 200);
                for (ulong index = 0; index < fields.Count && sampled < 200; index += step)
                {
                    var entry = image.ReadRelocatedPointer(checked(
                        fields.Address + index * (ulong)image.PointerSize));
                    sampled++;
                    if (entry == 0
                        || image.IsReadableVirtualAddress(entry))
                    {
                        valid++;
                    }
                }

                var minSamples = Math.Min(20, typeDefinitionCount);
                if (sampled >= minSamples && valid * 100 >= sampled * 85)
                {
                    candidates.Add((fact, valid));
                }
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                // See code registration discovery above.
            }
        }

        return UniqueBest(candidates, "Il2CppMetadataRegistration");
    }

    private static ProvenFact<T> UniqueBest<T>(
        IEnumerable<(ProvenFact<T> Fact, int Score)> candidates,
        string name)
    {
        var ranked = candidates
            .OrderByDescending(candidate => candidate.Score)
            .ThenBy(candidate => Address(candidate.Fact.Value))
            .ToArray();
        if (ranked.Length == 0
            || ranked.Length > 1 && ranked[0].Score == ranked[1].Score)
        {
            throw new InvalidDataException(
                ranked.Length == 0
                    ? $"未发现通过全部不变量的 {name}。"
                    : $"{name} 最高分候选不唯一。");
        }

        return ranked[0].Fact;
    }

    private static ulong Address<T>(T value) => value switch
    {
        CodeRegistration code => code.Address,
        MetadataRegistration metadata => metadata.Address,
        _ => 0
    };

    private static ClangTypeLayout RequiredLayout(
        SourceProfileBundle profile,
        string name) =>
        CompiledLayoutLookup.Required(profile.CompiledLayouts, name);

    private static ProvenFact<T> WithDiscoveryEvidence<T>(
        ProvenFact<T> fact,
        string rule,
        ulong address,
        string detail) =>
        fact with
        {
            Evidence = fact.Evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                rule,
                detail,
                AddressStart: address,
                AddressEnd: address))
        };
}
