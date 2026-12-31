using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// 脱离第三方 <c>script.json</c> 独立发现托管方法与值类型 adjustor thunk：
/// 直接从 <c>global-metadata.dat</c> + <c>CodeRegistration.codeGenModules</c> 的
/// <c>methodPointers[(token &amp; 0x00FFFFFF) - 1]</c> 与 <c>adjustorThunks</c>（<c>Il2CppTokenAdjustorThunkPair</c>）
/// 合成完整的 <see cref="ScriptMethodRecord"/> 清单，同时天然免疫链接器 ICF 同址折叠。
/// </summary>
public static class NativeMethodCatalog
{
    public sealed record NativeDiscoveryResult(
        ImmutableArray<ScriptMethodRecord> Methods,
        IReadOnlyDictionary<ulong, ScriptMethodRecord> AdjustorThunks);

    public static NativeDiscoveryResult Synthesize(
        IBinaryImage image,
        GlobalMetadata metadata,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(facts);

        MetadataMemberReader.TryRead(metadata, out var members, out _);
        var naming = members is not null
            ? new MetadataTypeNaming(
                members,
                facts.MetadataRegistration?.Value.Types is { Count: > 0 } types
                    ? new Il2CppTypeGraph(image, types, members.Types.Length)
                    : null)
            : null;

        var methodsByAssemblyAndToken = new Dictionary<(string Assembly, uint Token), (MethodDefinition Method, TypeDefinition Owner)>();
        foreach (var methodFact in facts.Methods.Values)
        {
            var method = methodFact.Value;
            if (method.Token is not { } token || (token >> 24) != 0x06)
            {
                continue;
            }

            if (!facts.Types.TryGetValue(method.DeclaringTypeIndex, out var ownerFact))
            {
                continue;
            }

            methodsByAssemblyAndToken.TryAdd((ownerFact.Value.AssemblyName, token), (method, ownerFact.Value));
        }

        var synthesized = ImmutableArray.CreateBuilder<ScriptMethodRecord>();
        var adjustorThunks = new Dictionary<ulong, ScriptMethodRecord>();
        var byAssemblyAndTokenRecord = new Dictionary<(string Assembly, uint Token), ScriptMethodRecord>();

        foreach (var moduleFact in facts.CodeGenModules.Values.OrderBy(item => item.Value.Name, StringComparer.Ordinal))
        {
            var module = moduleFact.Value;
            if (module.MethodPointers.Count == 0 || module.MethodPointers.Count > int.MaxValue)
            {
                continue;
            }

            var count = (int)module.MethodPointers.Count;
            for (var slot = 0; slot < count; slot++)
            {
                var token = 0x06000000U | (uint)(slot + 1);
                if (!methodsByAssemblyAndToken.TryGetValue((module.Name, token), out var entry))
                {
                    continue;
                }

                ulong address;
                try
                {
                    address = image.ReadRelocatedPointer(checked(
                        module.MethodPointers.Address + (ulong)slot * (ulong)image.PointerSize));
                }
                catch (InvalidDataException)
                {
                    continue;
                }

                if (address == 0)
                {
                    continue;
                }

                var ownerName = naming is not null
                    ? naming.DefinitionName(entry.Owner.Index, withNamespace: true, withGenerics: false)
                    : string.IsNullOrEmpty(entry.Owner.Namespace)
                        ? entry.Owner.Name
                        : $"{entry.Owner.Namespace}.{entry.Owner.Name}";
                var record = new ScriptMethodRecord(
                    address,
                    $"{ownerName}$${entry.Method.Name}",
                    string.Empty,
                    token,
                    module.Name)
                {
                    MethodDefinitionIndex = entry.Method.Index,
                    SeparatorIndex = ownerName.Length
                };
                synthesized.Add(record);
                byAssemblyAndTokenRecord[(module.Name, token)] = record;
            }

            ReadModuleAdjustorThunks(image, module, byAssemblyAndTokenRecord, adjustorThunks);
        }

        return new NativeDiscoveryResult(
            [.. synthesized
                .OrderBy(record => record.Address)
                .ThenBy(record => record.ImageName, StringComparer.Ordinal)
                .ThenBy(record => record.Name, StringComparer.Ordinal)
                .ThenBy(record => record.Token)],
            adjustorThunks);
    }

    /// <summary>
    /// 从所有已绑定的 <see cref="CodeGenModule.AdjustorThunks"/> 读取值类型拆箱 adjustor thunk 地址，
    /// 映射到其对应的托管方法记录（供调用目标解析器直接识别）。
    /// </summary>
    public static IReadOnlyDictionary<ulong, ScriptMethodRecord> ReadAdjustorThunks(
        IBinaryImage image,
        FactDb facts,
        IEnumerable<ScriptMethodRecord> knownMethods)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(knownMethods);

        var byAssemblyAndToken = new Dictionary<(string Assembly, uint Token), ScriptMethodRecord>();
        foreach (var record in knownMethods)
        {
            if (record.Token is { } token and not 0 && !string.IsNullOrEmpty(record.ImageName))
            {
                byAssemblyAndToken.TryAdd((record.ImageName, token), record);
            }
        }

        var result = new Dictionary<ulong, ScriptMethodRecord>();
        foreach (var moduleFact in facts.CodeGenModules.Values)
        {
            ReadModuleAdjustorThunks(image, moduleFact.Value, byAssemblyAndToken, result);
        }

        return result;
    }

    private static void ReadModuleAdjustorThunks(
        IBinaryImage image,
        CodeGenModule module,
        Dictionary<(string Assembly, uint Token), ScriptMethodRecord> byAssemblyAndToken,
        Dictionary<ulong, ScriptMethodRecord> thunks)
    {
        if (module.AdjustorThunks is not { Count: > 0 } table || table.Count > int.MaxValue)
        {
            return;
        }

        // Il2CppTokenAdjustorThunkPair = { uint32_t token; Il2CppMethodPointer adjustorThunk; }
        // 64 位对齐：token@0, ptr@8, stride=16；32 位：token@0, ptr@4, stride=8。
        var pointerOffset = (ulong)image.PointerSize;
        var stride = checked((ulong)image.PointerSize * 2);
        var count = (int)table.Count;
        for (var i = 0; i < count; i++)
        {
            var entryAddress = checked(table.Address + (ulong)i * stride);
            if (!image.TryReadUInt32(entryAddress, out var token) || token == 0)
            {
                continue;
            }

            ulong thunkAddress;
            try
            {
                thunkAddress = image.ReadRelocatedPointer(checked(entryAddress + pointerOffset));
            }
            catch (InvalidDataException)
            {
                continue;
            }

            if (thunkAddress != 0
                && byAssemblyAndToken.TryGetValue((module.Name, token), out var targetRecord)
                && targetRecord.Address != thunkAddress)
            {
                thunks.TryAdd(thunkAddress, targetRecord);
            }
        }
    }
}
