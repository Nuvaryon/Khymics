using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Benchmarking;

public sealed record RegistrationMethodBindingResult(
    int ModulesRead,
    int ModulesExactlyMatched,
    int MethodsBound,
    ImmutableArray<string> MatchedModuleNames,
    ImmutableArray<string> Diagnostics)
{
    public bool ContainsModule(string imageName) =>
        MatchedModuleNames.Contains(imageName, StringComparer.Ordinal);
}

public static class RegistrationMethodBinder
{
    public static int BindFieldOffsets(
        ElfImage image,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        if (registration.Value.FieldOffsets is not { Count: > 0 } table)
        {
            return 0;
        }

        var bound = 0;
        foreach (var type in facts.Types.Values.OrderBy(item => item.Value.Index))
        {
            if (type.Value.Fields.Count <= 0
                || (ulong)type.Value.Index >= table.Count)
            {
                continue;
            }

            var offsetsAddress = image.ReadRelocatedPointer(checked(
                table.Address
                + (ulong)type.Value.Index * (ulong)image.PointerSize));
            if (offsetsAddress == 0
                || !image.LoadSegments.Any(segment =>
                    segment.IsReadable
                    && segment.ContainsMemoryAddress(offsetsAddress)))
            {
                continue;
            }

            var evidence = registration.Evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Registration,
                EvidenceConfidence.Fact,
                "registration.field-offset",
                $"type[{type.Value.Index}] 的字段偏移表",
                AddressStart: offsetsAddress,
                AddressEnd: checked(
                    offsetsAddress + (ulong)type.Value.Fields.Count * sizeof(int))));
            for (var ordinal = 0; ordinal < type.Value.Fields.Count; ordinal++)
            {
                var offset = unchecked((int)image.ReadUInt32(
                    checked(offsetsAddress + (ulong)ordinal * sizeof(int))));
                // 类实例字段的 0 不是合法位移（Il2CppObject 头占 0..pointer*2-1）。
                // 泛型定义在表里整列写 0，留给 FieldLayout 在实例化时算；这里不能把
                // 占位 0 当成事实，否则 load.unknown(this, 16) 永远对不上 m_Stack。
                // ThreadStatic 在表里是 tlsOff | 0x80000000（负数），不是运行时的
                // FieldInfo.offset == -1。丢掉高位就再也对不上 TLS 块内位移。
                if (!Il2CppFieldOffsets.IsBindableRegistrationOffset(
                        offset,
                        IsSystemValueTypeOrEnum(facts, type.Value)))
                {
                    continue;
                }

                if (facts.BindFieldOffset(
                        type.Value.Fields.Start + ordinal,
                        offset,
                        evidence))
                {
                    bound++;
                }
            }
        }

        return bound;
    }

    private static bool IsSystemValueTypeOrEnum(FactDb facts, TypeDefinition type) =>
        InstanceFieldLayoutBinder.IsSystemValueTypeOrEnum(facts, type);

    /// <summary>
    /// 解码 <c>MetadataRegistration.typeDefinitionsSizes</c>。libil2cpp
    /// <c>Il2CppTypeDefinitionSizes.instance_size</c> 永远是结构体第一个
    /// <c>uint32</c>（<c>FromTypeDefinition</c> 用它填 <c>Il2CppClass.instance_size</c>）。
    /// 值类型的这项含 <c>Il2CppObject</c> 头，未装箱大小由调用方减。
    /// </summary>
    public static int BindTypeDefinitionSizes(
        ElfImage image,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        if (registration.Value.TypeDefinitionSizes is not { Count: > 0 } table)
        {
            return 0;
        }

        var bound = 0;
        foreach (var type in facts.Types.Values.OrderBy(item => item.Value.Index))
        {
            if ((ulong)type.Value.Index >= table.Count)
            {
                continue;
            }

            var sizesAddress = image.ReadRelocatedPointer(checked(
                table.Address
                + (ulong)type.Value.Index * (ulong)image.PointerSize));
            if (sizesAddress == 0
                || !image.LoadSegments.Any(segment =>
                    segment.IsReadable
                    && segment.ContainsMemoryAddress(sizesAddress)))
            {
                continue;
            }

            var instanceSize = unchecked((int)image.ReadUInt32(sizesAddress));
            if (instanceSize <= 0)
            {
                continue;
            }

            var evidence = registration.Evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Registration,
                EvidenceConfidence.Fact,
                "registration.type-definition-size",
                $"type[{type.Value.Index}] 的 instance_size",
                AddressStart: sizesAddress,
                AddressEnd: checked(sizesAddress + sizeof(uint))));
            if (facts.BindInstanceSize(type.Value.Index, instanceSize, evidence))
            {
                bound++;
            }
        }

        return bound;
    }

    /// <summary>
    /// 脱离 <c>script.json</c> 直接按 ECMA-335 MethodDef token RID（<c>(token &amp; 0x00FFFFFF) - 1</c>）
    /// 将每个 <see cref="CodeGenModule.MethodPointers"/> 绑定到 <see cref="FactDb"/>。
    /// 对链接器 ICF 折叠到同一地址的不同方法也能逐一精确绑定，互不丢失。
    /// </summary>
    public static RegistrationMethodBindingResult BindFromMetadata(
        ElfImage image,
        RegistrationReader reader,
        ProvenFact<CodeRegistration> code,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(reader);
        ArgumentNullException.ThrowIfNull(code);
        ArgumentNullException.ThrowIfNull(facts);
        if (code.Value.CodeGenModules is not { Count: > 0 } modules
            || modules.Count > int.MaxValue)
        {
            return new RegistrationMethodBindingResult(0, 0, 0, [], []);
        }

        var methodsByAssemblyAndRid = new Dictionary<string, Dictionary<int, int>>(StringComparer.Ordinal);
        foreach (var methodFact in facts.Methods.Values)
        {
            var method = methodFact.Value;
            if (method.Token is not { } token || (token >> 24) != 0x06)
            {
                continue;
            }

            var rid = (int)(token & 0x00FFFFFF) - 1;
            if (rid < 0 || !facts.Types.TryGetValue(method.DeclaringTypeIndex, out var ownerFact))
            {
                continue;
            }

            var owner = ownerFact.Value;
            if (!methodsByAssemblyAndRid.TryGetValue(owner.AssemblyName, out var byRid))
            {
                methodsByAssemblyAndRid[owner.AssemblyName] = byRid = [];
            }

            byRid.TryAdd(rid, method.Index);
        }

        var modulesRead = 0;
        var modulesMatched = 0;
        var methodsBound = 0;
        var matchedModuleNames = ImmutableArray.CreateBuilder<string>();
        var diagnostics = ImmutableArray.CreateBuilder<string>();

        for (var moduleIndex = 0; moduleIndex < (int)modules.Count; moduleIndex++)
        {
            try
            {
                var moduleAddress = image.ReadRelocatedPointer(
                    checked(modules.Address + (ulong)moduleIndex * (ulong)image.PointerSize));
                if (moduleAddress == 0)
                {
                    diagnostics.Add($"CodeGenModule[{moduleIndex}]: 表槽为空");
                    continue;
                }

                var module = reader.ReadCodeGenModule(moduleAddress);
                modulesRead++;
                if (module.Value.MethodPointers.Count is 0 || module.Value.MethodPointers.Count > int.MaxValue)
                {
                    facts.AddCodeGenModule(module);
                    continue;
                }

                if (!methodsByAssemblyAndRid.TryGetValue(module.Value.Name, out var byRid))
                {
                    facts.AddCodeGenModule(module);
                    diagnostics.Add($"{module.Value.Name}: metadata 中不存在该程序集的方法表");
                    continue;
                }

                // 证据置信度继承已通过目标不变量验收的 CodeRegistration（code.Confidence / code.Evidence），
                // 避免跨 metadata 版本（如 v29 画像读 v31 目标）时因 reader 残留 Candidate 先验而把所有方法和类型降级。
                var moduleConfidence = code.CanRewrite ? EvidenceConfidence.Fact : module.Confidence;
                var baseEvidence = code.CanRewrite ? code.Evidence : module.Evidence;
                var evidence = baseEvidence.Add(new EvidenceRef(
                    EvidenceSourceKind.Registration,
                    moduleConfidence,
                    "registration.method-pointer-rid",
                    $"{module.Value.Name} 的 methodPointers 按 ECMA-335 token RID 直接绑定",
                    AddressStart: module.Value.MethodPointers.Address,
                    AddressEnd: checked(
                        module.Value.MethodPointers.Address
                        + module.Value.MethodPointers.Count * (ulong)image.PointerSize)));

                facts.AddCodeGenModule(new ProvenFact<CodeGenModule>(
                    module.Value,
                    moduleConfidence,
                    evidence));

                var moduleBound = 0;
                var nonZeroPointers = 0;
                for (var slot = 0; slot < (int)module.Value.MethodPointers.Count; slot++)
                {
                    var address = image.ReadRelocatedPointer(checked(
                        module.Value.MethodPointers.Address + (ulong)slot * (ulong)image.PointerSize));
                    if (address == 0)
                    {
                        continue;
                    }

                    nonZeroPointers++;
                    if (byRid.TryGetValue(slot, out var methodIndex)
                        && facts.BindMethodNativeAddressByIndex(methodIndex, address, evidence, module.Value.Name))
                    {
                        moduleBound++;
                    }
                }

                if (moduleBound > 0)
                {
                    methodsBound += moduleBound;
                    modulesMatched++;
                    matchedModuleNames.Add(module.Value.Name);
                }
                else if (nonZeroPointers > 0)
                {
                    diagnostics.Add($"{module.Value.Name}: {nonZeroPointers} 个非空 methodPointer 未命中任何 MethodDef RID");
                }
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                diagnostics.Add($"CodeGenModule[{moduleIndex}]: {exception.Message}");
            }
        }

        return new RegistrationMethodBindingResult(
            modulesRead,
            modulesMatched,
            methodsBound,
            matchedModuleNames.ToImmutable(),
            diagnostics.ToImmutable());
    }

    public static RegistrationMethodBindingResult Bind(
        ElfImage image,
        RegistrationReader reader,
        ProvenFact<CodeRegistration> code,
        FactDb facts,
        IEnumerable<ScriptMethodRecord> scriptMethods)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(reader);
        ArgumentNullException.ThrowIfNull(code);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(scriptMethods);
        if (code.Value.CodeGenModules is not { Count: > 0 } modules
            || modules.Count > int.MaxValue)
        {
            return new RegistrationMethodBindingResult(0, 0, 0, [], []);
        }

        var scripts = scriptMethods
            .Where(method => method.Address != 0)
            .GroupBy(method => method.ImageName, StringComparer.Ordinal)
            .ToDictionary(
                group => group.Key,
                group => group.ToArray(),
                StringComparer.Ordinal);
        var modulesRead = 0;
        var modulesMatched = 0;
        var methodsBound = 0;
        var matchedModuleNames = ImmutableArray.CreateBuilder<string>();
        var diagnostics = ImmutableArray.CreateBuilder<string>();
        for (var moduleIndex = 0; moduleIndex < (int)modules.Count; moduleIndex++)
        {
            try
            {
                BindModule(
                    image,
                    reader,
                    facts,
                    scripts,
                    modules.Address,
                    moduleIndex,
                    ref modulesRead,
                    ref modulesMatched,
                    ref methodsBound,
                    matchedModuleNames,
                    diagnostics);
            }
            catch (Exception exception) when (
                exception is InvalidDataException
                    or OverflowException
                    or ArgumentOutOfRangeException)
            {
                diagnostics.Add(
                    $"CodeGenModule[{moduleIndex}]: {exception.Message}");
            }
        }

        return new RegistrationMethodBindingResult(
            modulesRead,
            modulesMatched,
            methodsBound,
            matchedModuleNames.ToImmutable(),
            diagnostics.ToImmutable());
    }

    private static void BindModule(
        ElfImage image,
        RegistrationReader reader,
        FactDb facts,
        Dictionary<string, ScriptMethodRecord[]> scripts,
        ulong modulesAddress,
        int moduleIndex,
        ref int modulesRead,
        ref int modulesMatched,
        ref int methodsBound,
        ImmutableArray<string>.Builder matchedModuleNames,
        ImmutableArray<string>.Builder diagnostics)
    {
        var moduleAddress = image.ReadRelocatedPointer(
            checked(modulesAddress + (ulong)moduleIndex * (ulong)image.PointerSize));
        if (moduleAddress == 0)
        {
            diagnostics.Add($"CodeGenModule[{moduleIndex}]: 表槽为空");
            return;
        }

        var module = reader.ReadCodeGenModule(moduleAddress);
        modulesRead++;
        // 不要求 methodPointers 条数不少于 script 条数：script.json 会把泛型实例化
        // 也算在该 image 名下，而它们存放在 genericMethodPointers 里，本表天然更短
        // （CoreModule 是 8081 对 24072）。真正的证明是下面那条——每个非空指针都能在
        // 该模块的 script 地址集里找到；script 多出来的项不归因于本表，不影响结论。
        if (!scripts.TryGetValue(module.Value.Name, out var expected)
            || module.Value.MethodPointers.Count is 0
            || module.Value.MethodPointers.Count > int.MaxValue)
        {
            diagnostics.Add(
                scripts.TryGetValue(module.Value.Name, out var known)
                    ? $"{module.Value.Name}: methodPointers={module.Value.MethodPointers.Count}, "
                        + $"script={known.Length}"
                    : $"{module.Value.Name}: script 中不存在同名模块");
            facts.AddCodeGenModule(module);
            return;
        }

        var nativeAddresses = new ulong[(int)module.Value.MethodPointers.Count];
        for (var index = 0; index < nativeAddresses.Length; index++)
        {
            nativeAddresses[index] = image.ReadRelocatedPointer(checked(
                module.Value.MethodPointers.Address
                + (ulong)index * (ulong)image.PointerSize));
        }

        var addresses = new List<(int Slot, ulong Address)>(nativeAddresses.Length);
        for (var slot = 0; slot < nativeAddresses.Length; slot++)
        {
            if (nativeAddresses[slot] != 0)
            {
                addresses.Add((slot, nativeAddresses[slot]));
            }
        }

        var recordsByAddress = expected
            .GroupBy(record => record.Address)
            .ToDictionary(
                group => group.Key,
                group => group.ToArray());
        var matchedRecords = new ScriptMethodRecord?[addresses.Count];
        var unmatchedNative = 0;
        for (var nativeIndex = 0; nativeIndex < addresses.Count; nativeIndex++)
        {
            var (slot, address) = addresses[nativeIndex];
            if (!recordsByAddress.TryGetValue(address, out var matches))
            {
                unmatchedNative++;
                continue;
            }

            var expectedToken = 0x06000000U | (uint)(slot + 1);
            if (matches.Length == 1)
            {
                // 即使该地址在部分 script.json 中仅命中 1 条记录，若其 Token 明确非当前槽位（ICF 折叠了其他方法），亦不得跨方法误绑。
                if (matches[0].Token is null or 0 || matches[0].Token == expectedToken)
                {
                    matchedRecords[nativeIndex] = matches[0];
                }
            }
            else
            {
                // 链接器 ICF 会把多个等价方法折到同一个地址：按 methodPointers 槽位 == (token & 0x00FFFFFF) - 1 精确消歧。
                var byRid = matches.FirstOrDefault(record => record.Token == expectedToken);
                if (byRid is not null)
                {
                    matchedRecords[nativeIndex] = byRid;
                }
            }
        }

        var uniqueMatches = matchedRecords.Count(record => record is not null);
        if (addresses.Count == 0 || uniqueMatches == 0)
        {
            diagnostics.Add(
                addresses.Count == 0
                    ? $"{module.Value.Name}: methodPointers 全为空，无从取证"
                    : $"{module.Value.Name}: {unmatchedNative} 个非空 methodPointer "
                        + "不在 script 目标模块地址集合中，且没有唯一命中项");
            facts.AddCodeGenModule(module);
            return;
        }

        if (unmatchedNative > 0)
        {
            diagnostics.Add(
                $"{module.Value.Name}: {unmatchedNative} 个非空 methodPointer "
                + "不在 script 目标模块地址集合中；仍绑定唯一命中项");
        }

        if (unmatchedNative == 0)
        {
            modulesMatched++;
        }

        matchedModuleNames.Add(module.Value.Name);
        var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Registration,
                    EvidenceConfidence.Fact,
                    "registration.codegen-module.target-layout",
                    $"{module.Value.Name} 的名称、计数及表指针均由目标 ELF 验证",
                    AddressStart: module.Value.Address,
                    AddressEnd: checked(
                        module.Value.Address + (ulong)image.PointerSize * 3)),
                new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    unmatchedNative == 0
                        ? "registration.method-pointer-parity"
                        : "registration.method-pointer-unique",
                    unmatchedNative == 0
                        ? $"{module.Value.Name} 的 {module.Value.MethodPointers.Count} 项 "
                            + $"methodPointers（{addresses.Count} 项非空）全部属于 "
                            + "script.json 的目标模块地址集合；ICF 同址项按 token RID 精确消歧，"
                            + "其余 script 项不归因于该直接表"
                        : $"{module.Value.Name} 的 {uniqueMatches} 项 methodPointer "
                            + "在 script.json 地址集中命中（含 token RID 消歧）；"
                            + $"{unmatchedNative} 项未命中不绑定",
                    AddressStart: module.Value.MethodPointers.Address,
                    AddressEnd: checked(
                        module.Value.MethodPointers.Address
                        + module.Value.MethodPointers.Count
                            * (ulong)image.PointerSize))
            ]);
        facts.AddCodeGenModule(new ProvenFact<CodeGenModule>(
            module.Value,
            EvidenceConfidence.Fact,
            evidence));
        for (var index = 0; index < matchedRecords.Length; index++)
        {
            if (matchedRecords[index] is { Token: not null } matched
                && facts.BindMethodNativeAddress(
                    matched.Method,
                    addresses[index].Address,
                    evidence,
                    matched.ImageName))
            {
                methodsBound++;
            }
        }
    }
}
