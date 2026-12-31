using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 解码 <c>MetadataRegistration.genericInsts</c>。
///
/// 表是 <c>const Il2CppGenericInst* const *</c>（il2cpp 源码
/// <c>il2cpp-class-internals.h</c>），每项指向
/// <c>{ uint32 type_argc; const Il2CppType** type_argv; }</c>。
/// <c>Il2CppMethodSpec.classIndexIndex</c> 用的就是这张表的下标；不解它，
/// <c>StaticInstance&lt;GameManager&gt;.get_Instance</c> 这类 GenericMethod usage
/// 就只剩定义名，后面跟 MethodInfo 走到 <c>static_fields</c> 也定不出 T。
///
/// 实参必须全部落在已解码的 types 表里：对不上就跳过这一项，不半套实例化，
/// 也不因一项失败把整表作废——types 表里偶发对不齐不该让所有 methodSpec 都丢 T。
/// </summary>
public static class GenericInstBinder
{
    private const int MaximumGenericArguments = 64;

    public static int Bind(
        IBinaryImage image,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        if (registration.Value.GenericInstantiations is not { Count: > 0 } table
            || registration.Value.Types is not { Count: > 0 } types
            || facts.TypeModels.Count == 0
            || table.Count > int.MaxValue / (ulong)image.PointerSize
            || types.Count > int.MaxValue / (ulong)image.PointerSize)
        {
            return 0;
        }

        var indexByType = TypeAddresses(image, types);
        if (indexByType.Count == 0)
        {
            return 0;
        }

        var typeCount = checked((int)types.Count);
        var maxModelIndex = typeCount - 1;
        foreach (var existingIndex in facts.TypeModels.Keys)
        {
            if (existingIndex > maxModelIndex)
            {
                maxModelIndex = existingIndex;
            }
        }

        var totalSlots = maxModelIndex + 1;
        var modelList = new List<TypeModel>(totalSlots);
        for (var i = 0; i < totalSlots; i++)
        {
            if (facts.TypeModels.TryGetValue(i, out var modelFact))
            {
                modelList.Add(modelFact.Value);
            }
            else
            {
                modelList.Add(new TypeModel(i, 0, null, null, []));
            }
        }

        var aliasIndex = new TypeModelBinder.AliasIndex(modelList);
        var definitions = facts.Types.Count;
        var count = checked((int)table.Count);
        var pointer = (ulong)image.PointerSize;
        var tableEnd = SafeNumerics.TryMulUInt64((ulong)count, pointer, out var tableBytes)
            && SafeNumerics.TryAddUInt64(table.Address, tableBytes, out var endAddr)
                ? endAddr
                : table.Address;
        var evidence = registration.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Registration,
            registration.Confidence,
            "registration.generic-insts",
            $"{count} 项 Il2CppGenericInst*；实参按 types 表地址或结构等价反查下标，表外合成 Il2CppType 实时补录",
            AddressStart: table.Address,
            AddressEnd: tableEnd));
        var bound = 0;
        for (var index = 0; index < count; index++)
        {
            if (!SafeNumerics.TryMulUInt64((ulong)index, pointer, out var slotDisp)
                || !SafeNumerics.TryAddUInt64(table.Address, slotDisp, out var slot)
                || !image.TryReadRelocatedPointer(slot, out var instance)
                || instance == 0
                || !image.TryReadUInt32(instance, out var argc)
                || argc is 0 or > MaximumGenericArguments
                || !SafeNumerics.TryAddUInt64(instance, pointer, out var argvSlot)
                || !image.TryReadRelocatedPointer(argvSlot, out var argv)
                || argv == 0)
            {
                continue;
            }

            var arguments = ImmutableArray.CreateBuilder<int>((int)argc);
            var readable = true;
            for (var argument = 0u; argument < argc; argument++)
            {
                if (!SafeNumerics.TryMulUInt64(argument, pointer, out var argDisp)
                    || !SafeNumerics.TryAddUInt64(argv, argDisp, out var argSlot)
                    || !image.TryReadRelocatedPointer(argSlot, out var type)
                    || type == 0
                    || !TypeModelBinder.TryResolveOrSynthesizeTypeIndex(
                        image,
                        type,
                        indexByType,
                        modelList,
                        definitions,
                        facts,
                        registration.Confidence,
                        evidence,
                        out var typeIndex,
                        aliasIndex: aliasIndex))
                {
                    readable = false;
                    break;
                }

                arguments.Add(typeIndex);
            }

            if (!readable)
            {
                continue;
            }

            if (facts.AddGenericInst(
                    new ProvenFact<GenericInst>(
                        new GenericInst(index, arguments.ToImmutable()),
                        registration.Confidence,
                        evidence)))
            {
                bound++;
            }
        }

        return bound;
    }

    /// <summary>
    /// types 表每项是 <c>Il2CppType*</c>。genericInst 的 argv 存的也是这种指针，
    /// 必须先建成地址 → 下标，才能把实参落回 TypeModel。
    /// </summary>
    private static Dictionary<ulong, int> TypeAddresses(
        IBinaryImage image,
        RegistrationTable types)
    {
        var count = checked((int)types.Count);
        var map = new Dictionary<ulong, int>(count);
        var pointer = (ulong)image.PointerSize;
        for (var index = 0; index < count; index++)
        {
            var address = image.ReadRelocatedPointer(
                checked(types.Address + (ulong)index * pointer));
            if (address != 0)
            {
                map.TryAdd(address, index);
            }
        }

        return map;
    }
}
