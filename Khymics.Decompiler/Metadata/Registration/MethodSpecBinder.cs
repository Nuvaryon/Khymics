using System.Buffers.Binary;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 解码 <c>MetadataRegistration.methodSpecs</c>。
///
/// <c>Il2CppMethodSpec</c> 是三个 int32（il2cpp 源码 <c>il2cpp-metadata.h</c>：
/// <c>methodDefinitionIndex</c> / <c>classIndexIndex</c> / <c>methodIndexIndex</c>），
/// 表存在二进制而不是 global-metadata.dat 里。<c>GenericMethod</c> 类的 usage 槽存的是
/// 这张表的下标——不解它，那些槽就只能停在 <c>methodSpec[N]</c> 这种占位上。
///
/// 全表的 <c>methodDefinitionIndex</c> 必须都落在已解码 methodDef 的范围内才绑定：
/// 只要有一项越界，就说明这张表的地址或步长认错了，不能只绑一半。
/// </summary>
public static class MethodSpecBinder
{
    private const int EntrySize = sizeof(int) * 3;

    public static int Bind(
        IBinaryImage image,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(registration);
        ArgumentNullException.ThrowIfNull(facts);
        if (facts.Methods.Count == 0)
        {
            return 0;
        }

        if (registration.Value.MethodSpecs is not { Count: > 0 } table)
        {
            return metadata is { Version: >= 108 }
                ? BindFromGlobalMetadata(metadata, registration, facts)
                : 0;
        }

        if (table.Count > int.MaxValue / EntrySize)
        {
            return 0;
        }

        var count = checked((int)table.Count);
        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = image.ReadBytes(table.Address, count * EntrySize).Span;
        }
        catch (InvalidDataException)
        {
            return 0;
        }

        var specs = new MethodSpec[count];
        var methodCount = facts.Methods.Count;
        for (var index = 0; index < count; index++)
        {
            var at = index * EntrySize;
            var methodDefinition = BinaryPrimitives.ReadInt32LittleEndian(bytes[at..]);
            if (methodDefinition < 0 || methodDefinition >= methodCount)
            {
                facts.Diagnostics.Warn(
                    "METHOD_SPEC_RANGE",
                    $"methodSpecs[{index}].methodDefinitionIndex={methodDefinition} "
                    + $"超出已解码方法范围 [0,{methodCount})；整表不予绑定。");
                return 0;
            }

            specs[index] = new MethodSpec(
                index,
                methodDefinition,
                BinaryPrimitives.ReadInt32LittleEndian(bytes[(at + 4)..]),
                BinaryPrimitives.ReadInt32LittleEndian(bytes[(at + 8)..]));
        }

        var evidence = registration.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Registration,
            registration.Confidence,
            "registration.method-specs",
            $"{count} 项 Il2CppMethodSpec 的 methodDefinitionIndex 全部落在 "
            + $"[0,{methodCount}) 内",
            AddressStart: table.Address,
            AddressEnd: checked(table.Address + (ulong)(count * EntrySize))));
        var bound = 0;
        foreach (var spec in specs)
        {
            if (facts.AddMethodSpec(
                    new ProvenFact<MethodSpec>(spec, registration.Confidence, evidence)))
            {
                bound++;
            }
        }

        return bound;
    }

    /// <summary>
    /// Unity 6000.6（metadata v108）起 <c>methodSpecs</c> 从 <c>MetadataRegistration</c> 移入 <c>global-metadata.dat</c>，
    /// 按连续下标分成三张压缩表：<c>methodSpecsOnGenericType</c>、<c>genericMethodSpecsOnType</c>、<c>methodSpecs</c>
    /// （见 libil2cpp <c>GlobalMetadata::BuildGenericMethodFromMethodSpec</c>）。
    /// </summary>
    private static int BindFromGlobalMetadata(
        GlobalMetadata metadata,
        ProvenFact<MetadataRegistration> registration,
        FactDb facts)
    {
        var onGenericType = TableMeta(metadata, "methodSpecsOnGenericType");
        var genericOnType = TableMeta(metadata, "genericMethodSpecsOnType");
        var both = TableMeta(metadata, "methodSpecs");
        var total = onGenericType.Count + genericOnType.Count + both.Count;
        if (total <= 0)
        {
            return 0;
        }

        var declaredMethods = TableMeta(metadata, "methods").Count;
        var methodIndexSize = IndexSize(declaredMethods > 0 ? declaredMethods : facts.Methods.Count);
        var instCount = registration.Value.GenericInstantiations is { Count: > 0 } insts
            ? (int)Math.Min(insts.Count, int.MaxValue)
            : 0;
        var genericInstIndexSize = instCount > 0 ? IndexSize(instCount) : 0;

        // 按每张非空表的「段长 ÷ 条数」反校验或补解 genericInstIndex 宽度。
        if (genericInstIndexSize == 0)
        {
            if (onGenericType.Stride > 0 && onGenericType.Stride - methodIndexSize is 1 or 2 or 4)
            {
                genericInstIndexSize = onGenericType.Stride - methodIndexSize;
            }
            else if (genericOnType.Stride > 0 && genericOnType.Stride - methodIndexSize is 1 or 2 or 4)
            {
                genericInstIndexSize = genericOnType.Stride - methodIndexSize;
            }
            else if (both.Stride > 0 && (both.Stride - methodIndexSize) % 2 == 0
                && (both.Stride - methodIndexSize) / 2 is 1 or 2 or 4)
            {
                genericInstIndexSize = (both.Stride - methodIndexSize) / 2;
            }
            else
            {
                return 0;
            }
        }

        var twoFieldStride = methodIndexSize + genericInstIndexSize;
        var threeFieldStride = methodIndexSize + (2 * genericInstIndexSize);
        if ((onGenericType.Count > 0 && onGenericType.Stride != twoFieldStride)
            || (genericOnType.Count > 0 && genericOnType.Stride != twoFieldStride)
            || (both.Count > 0 && both.Stride != threeFieldStride))
        {
            return 0;
        }

        var methodCount = facts.Methods.Count;
        var specs = new List<MethodSpec>(total);
        var specIndex = 0;

        if (!ReadCategory("methodSpecsOnGenericType", onGenericType.Count, twoFieldStride, hasClass: true, hasMethod: false))
        {
            return 0;
        }

        if (!ReadCategory("genericMethodSpecsOnType", genericOnType.Count, twoFieldStride, hasClass: false, hasMethod: true))
        {
            return 0;
        }

        if (!ReadCategory("methodSpecs", both.Count, threeFieldStride, hasClass: true, hasMethod: true))
        {
            return 0;
        }

        var evidence = new EvidenceSet([
            new EvidenceRef(
                EvidenceSourceKind.Metadata,
                EvidenceConfidence.Fact,
                "metadata.v108.method-specs",
                $"v108 global-metadata 三表共 {specs.Count} 项 MethodSpec 的 methodDefinitionIndex 全部落在 [0,{methodCount}) 内")
        ]);
        var bound = 0;
        foreach (var spec in specs)
        {
            if (facts.AddMethodSpec(new ProvenFact<MethodSpec>(spec, EvidenceConfidence.Fact, evidence)))
            {
                bound++;
            }
        }

        return bound;

        bool ReadCategory(string tableName, int count, int stride, bool hasClass, bool hasMethod)
        {
            if (count <= 0)
            {
                return true;
            }

            if (!metadata.TryGetTableSlice(tableName, out var slice) || slice.Length < count * stride)
            {
                return false;
            }

            var span = slice.Span;
            for (var i = 0; i < count; i++)
            {
                var at = i * stride;
                var methodDef = ReadIndex(span, at, methodIndexSize);
                if (methodDef < 0 || methodDef >= methodCount)
                {
                    facts.Diagnostics.Warn(
                        "METHOD_SPEC_RANGE",
                        $"{tableName}[{i}].methodDefinitionIndex={methodDef} 超出已解码方法范围 [0,{methodCount})；整表不予绑定。");
                    return false;
                }

                var pos = at + methodIndexSize;
                var classInst = -1;
                var methodInst = -1;
                if (hasClass)
                {
                    classInst = ReadIndex(span, pos, genericInstIndexSize);
                    pos += genericInstIndexSize;
                }

                if (hasMethod)
                {
                    methodInst = ReadIndex(span, pos, genericInstIndexSize);
                }

                specs.Add(new MethodSpec(specIndex++, methodDef, classInst, methodInst));
            }

            return true;
        }
    }

    private static (int Count, int Stride) TableMeta(GlobalMetadata metadata, string name)
    {
        if (!metadata.TryGetTable(name, out var table)
            || table is null
            || table.Size <= 0
            || table.ExtraFields.IsDefaultOrEmpty
            || table.ExtraFields[0] <= 0
            || table.Size % table.ExtraFields[0] != 0)
        {
            return (0, 0);
        }

        var count = table.ExtraFields[0];
        return (count, table.Size / count);
    }

    private static int IndexSize(int count) =>
        count <= byte.MaxValue ? 1 : count <= ushort.MaxValue ? 2 : 4;

    private static int ReadIndex(ReadOnlySpan<byte> span, int offset, int size) => size switch
    {
        1 => span[offset] == byte.MaxValue ? -1 : span[offset],
        2 => BinaryPrimitives.ReadUInt16LittleEndian(span[offset..]) is var pair && pair == ushort.MaxValue ? -1 : pair,
        _ => BinaryPrimitives.ReadInt32LittleEndian(span[offset..])
    };
}
