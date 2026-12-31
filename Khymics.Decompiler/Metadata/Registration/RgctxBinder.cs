using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 解码 <c>Il2CppCodeGenModule.rgctxRanges / rgctxs</c>。
///
/// libil2cpp <c>MetadataCache::GetRGCTXs(image, token)</c> 按
/// <c>Il2CppTokenRangePair</c> 二分，再读 <c>rgctxs[range.start + i]</c>。
/// token 既可能是方法（<c>GenericMethod::InflateRGCTXLocked</c> 填
/// <c>method-&gt;rgctx_data</c>），也可能是类型（<c>Class::InitLocked</c> 填
/// <c>klass-&gt;rgctx_data</c>）。两张表共用这套字节布局，按 token 分开存。
/// </summary>
public static class RgctxBinder
{
    /// <summary>
    /// <c>Il2CppTokenRangePair</c> 在 2020–6000 源码里都是
    /// <c>{ uint32_t token; Il2CppRange { int32_t start, length; } }</c>。
    /// AAPCS64 三个 4 字节字段紧排，12 字节。macOS 宿主探针曾把内嵌
    /// <c>Il2CppRange</c> 按 8 对齐量成 16，不能拿去切 Android ELF。
    /// </summary>
    public const int PackedTokenRangePairSize = 12;

    private const int PackedRangeStartOffset = 4;
    private const int PackedRangeLengthOffset = 8;
    private const int PointerDefinitionSize = 16;
    private const int PointerDataOffset = 8;
    private const int InlineDefinitionSize = 8;
    private const int InlineDataOffset = 4;
    private const int V108ValueStride = 5;
    private const byte V108ConstrainedCallType = 5;
    private const byte V108ConstrainedCallMethod = 6;
    private const byte V108FieldOffsetType = 7;
    private const byte V108FieldOffsetField = 8;
    private const int MaximumSlotsPerToken = 65_536;

    public static int Bind(
        IBinaryImage image,
        FactDb facts,
        SourceProfileBundle? profile = null,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        if (metadata is { Version: >= 108 }
            && TryBindFromGlobalMetadata(metadata, facts, out var v108Bound))
        {
            return v108Bound;
        }

        if (facts.CodeGenModules.Count == 0
            || !TryResolveLayout(
                profile,
                image.PointerSize,
                out var rangeSize,
                out var startOffset,
                out var lengthOffset,
                out var definitionSize,
                out var typeOffset,
                out var dataOffset,
                out var dataIsPointer))
        {
            return 0;
        }

        var constrainedEncodedOffset = ResolveConstrainedEncodedOffset(profile);
        var metadataVersion = metadata?.Version ?? 0;
        var bound = 0;
        foreach (var module in facts.CodeGenModules.Values)
        {
            bound += BindModule(
                image,
                facts,
                module,
                rangeSize,
                startOffset,
                lengthOffset,
                definitionSize,
                typeOffset,
                dataOffset,
                dataIsPointer,
                constrainedEncodedOffset,
                metadataVersion);
        }

        return bound;
    }

    /// <summary>
    /// Unity 6000.6（metadata v108）起 <c>rgctxRanges</c> 与 <c>rgctxValues</c> 移入 <c>global-metadata.dat</c>，
    /// 每个镜像在 <c>Il2CppImageDefinition.rgctxRangesStart/Count</c> 给出它在 <c>rgctxRanges</c>（12B <c>Il2CppTokenRangePair</c>）
    /// 中的区间；<c>rgctxValues</c> 每项 5 字节（1B <c>type</c> + 4B <c>data</c>），其中
    /// <c>(CONSTRAINED_CALL_TYPE=5, CONSTRAINED_CALL_METHOD=6)</c> 与 <c>(FIELD_OFFSET_TYPE=7, FIELD_OFFSET_FIELD=8)</c>
    /// 各占连续两项 5B 记录并合成为运行期 <c>rgctx_data[]</c> 中的 1 个槽位（见 libil2cpp <c>GenericMetadata::InflateRGCTXLocked</c>）。
    /// </summary>
    private static bool TryBindFromGlobalMetadata(
        GlobalMetadata metadata,
        FactDb facts,
        out int bound)
    {
        bound = 0;
        if (!metadata.TryGetTableSlice("rgctxRanges", out var rangesSlice)
            || !metadata.TryGetTableSlice("rgctxValues", out var valuesSlice)
            || rangesSlice.IsEmpty
            || valuesSlice.IsEmpty
            || !MetadataMemberReader.TryRead(metadata, out var memberModel, out _)
            || memberModel is null)
        {
            return false;
        }

        var rangesSpan = rangesSlice.Span;
        var valuesSpan = valuesSlice.Span;
        var totalRanges = rangesSpan.Length / PackedTokenRangePairSize;
        var totalValues = valuesSpan.Length / V108ValueStride;
        if (totalRanges <= 0 || totalValues <= 0)
        {
            return false;
        }

        var anyImageRanges = false;
        foreach (var img in memberModel.Images)
        {
            if (img.RgctxRangesStart < 0 || img.RgctxRangesCount <= 0)
            {
                continue;
            }

            anyImageRanges = true;
            var rangeStart = img.RgctxRangesStart;
            var rangeEnd = Math.Min(totalRanges, rangeStart + img.RgctxRangesCount);
            for (var r = rangeStart; r < rangeEnd; r++)
            {
                var at = r * PackedTokenRangePairSize;
                var token = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(rangesSpan[at..]);
                var start = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(rangesSpan[(at + PackedRangeStartOffset)..]);
                var length = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(rangesSpan[(at + PackedRangeLengthOffset)..]);
                if (token == 0
                    || start < 0
                    || length is <= 0 or > MaximumSlotsPerToken
                    || (long)start + length > totalValues)
                {
                    continue;
                }

                var slots = ImmutableArray.CreateBuilder<RgctxSlot>(length);
                var readable = 0;
                for (var i = 0; i < length; i++)
                {
                    var valAt = (start + i) * V108ValueStride;
                    var rawType = valuesSpan[valAt];
                    var rawData = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(valuesSpan[(valAt + 1)..]);

                    if (rawType is >= Il2CppRgctxDataType.Type and <= Il2CppRgctxDataType.Array)
                    {
                        var valid = rawData >= 0
                            && (rawType == Il2CppRgctxDataType.Method
                                ? facts.MethodSpecs.Count == 0 || facts.MethodSpecs.ContainsKey(rawData)
                                : facts.TypeModels.Count == 0 || facts.TypeModels.ContainsKey(rawData));
                        if (valid)
                        {
                            slots.Add(new RgctxSlot(rawType, rawData));
                            readable++;
                        }
                        else
                        {
                            slots.Add(default);
                        }
                    }
                    else if (rawType == V108ConstrainedCallType)
                    {
                        if (i + 1 < length)
                        {
                            var nextAt = (start + i + 1) * V108ValueStride;
                            var nextType = valuesSpan[nextAt];
                            var nextData = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(valuesSpan[(nextAt + 1)..]);
                            if (nextType == V108ConstrainedCallMethod)
                            {
                                i++;
                                if (DecodedConstrainedMethod(nextData, metadata.Version) is var (usage, method)
                                    && !(usage == MetadataUsageKind.GenericMethod && facts.MethodSpecs.Count > 0 && !facts.MethodSpecs.ContainsKey(method))
                                    && !(usage == MetadataUsageKind.Method && facts.Methods.Count > 0 && !facts.Methods.ContainsKey(method)))
                                {
                                    // 规范化为统一的 TopThreeBits 编码存入 RgctxSlot，确保下游 FactDbSemanticAdapters 跨版本一致解码。
                                    var canonical = unchecked((int)MetadataUsageEncoding.TopThreeBits.Encode(usage, checked((uint)method)));
                                    slots.Add(new RgctxSlot(Il2CppRgctxDataType.Constrained, canonical, rawData));
                                    readable++;
                                }
                                else
                                {
                                    slots.Add(default);
                                }

                                continue;
                            }
                        }

                        slots.Add(default);
                    }
                    else if (rawType == V108FieldOffsetType)
                    {
                        if (i + 1 < length && valuesSpan[(start + i + 1) * V108ValueStride] == V108FieldOffsetField)
                        {
                            var fieldData = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(valuesSpan[((start + i + 1) * V108ValueStride + 1)..]);
                            i++;
                            slots.Add(new RgctxSlot(Il2CppRgctxDataType.FieldOffset, fieldData, rawData));
                            readable++;
                            continue;
                        }

                        // 字段偏移对在运行期 rgctx_data[] 中同样占 1 个槽位，保留占位以维持后续槽号精确对齐。
                        slots.Add(default);
                    }
                    else
                    {
                        slots.Add(default);
                    }
                }

                if (readable == 0)
                {
                    continue;
                }

                var evidence = new EvidenceSet([
                    new EvidenceRef(
                        EvidenceSourceKind.Metadata,
                        EvidenceConfidence.Fact,
                        "metadata.v108.rgctx",
                        $"{img.Name} token 0x{token:X8} 的 {readable}/{slots.Count} 项 v108 RGCTX")
                ]);
                if (facts.AddRgctx(img.Name, token, slots.ToImmutable(), evidence, EvidenceConfidence.Fact))
                {
                    bound += readable;
                }
            }
        }

        return anyImageRanges;
    }

    private static int BindModule(
        IBinaryImage image,
        FactDb facts,
        ProvenFact<CodeGenModule> module,
        int rangeSize,
        int startOffset,
        int lengthOffset,
        int definitionSize,
        int typeOffset,
        int dataOffset,
        bool dataIsPointer,
        ulong constrainedEncodedOffset,
        int metadataVersion)
    {
        if (module.Value.RgctxRanges is not { } ranges
            || module.Value.RgctxDefinitions is not { } definitions
            || ranges.Count == 0
            || definitions.Count == 0
            || ranges.Count > (ulong)(int.MaxValue / rangeSize)
            || definitions.Count > (ulong)(int.MaxValue / definitionSize))
        {
            return 0;
        }

        var count = checked((int)ranges.Count);
        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = image.ReadBytes(ranges.Address, count * rangeSize).Span;
        }
        catch (InvalidDataException)
        {
            return 0;
        }

        var bound = 0;
        for (var index = 0; index < count; index++)
        {
            var at = index * rangeSize;
            var token = image.IsLittleEndian
                ? System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes[at..])
                : System.Buffers.Binary.BinaryPrimitives.ReadUInt32BigEndian(bytes[at..]);
            var start = image.IsLittleEndian
                ? System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes[(at + startOffset)..])
                : System.Buffers.Binary.BinaryPrimitives.ReadInt32BigEndian(bytes[(at + startOffset)..]);
            var length = image.IsLittleEndian
                ? System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes[(at + lengthOffset)..])
                : System.Buffers.Binary.BinaryPrimitives.ReadInt32BigEndian(bytes[(at + lengthOffset)..]);
            if (token == 0
                || start < 0
                || length is <= 0 or > MaximumSlotsPerToken
                || (ulong)start + (uint)length > definitions.Count)
            {
                continue;
            }

            var slots = ImmutableArray.CreateBuilder<RgctxSlot>(length);
            slots.Count = length;
            var readable = 0;
            for (var slot = 0; slot < length; slot++)
            {
                var address = checked(
                    definitions.Address + (ulong)(start + slot) * (ulong)definitionSize);
                if (!TryReadSlot(
                        image,
                        facts,
                        address,
                        typeOffset,
                        dataOffset,
                        dataIsPointer,
                        constrainedEncodedOffset,
                        metadataVersion,
                        out var entry))
                {
                    TraceDropped(image, module.Value.Name, token, slot, address, typeOffset, dataOffset, dataIsPointer, facts);
                    continue;
                }

                slots[slot] = entry;
                readable++;
            }

            if (readable == 0)
            {
                continue;
            }

            var evidence = module.Evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Registration,
                module.Confidence,
                "registration.rgctx",
                $"{module.Value.Name} token 0x{token:X8} 的 {readable}/{length} 项 RGCTX",
                AddressStart: checked(
                    definitions.Address + (ulong)start * (ulong)definitionSize),
                AddressEnd: checked(
                    definitions.Address
                    + (ulong)(start + length) * (ulong)definitionSize)));
            if (facts.AddRgctx(
                    module.Value.Name,
                    token,
                    slots.ToImmutable(),
                    evidence,
                    module.Confidence))
            {
                bound += readable;
            }
        }

        return bound;
    }

    // IL2CPP_TRACE_RGCTXBIND=1：每个读不出来的 RGCTX 项打一行（模块、token、槽号、种类、原始数据），看是哪一步丢的。
    private static readonly bool TraceBinding = Environment.GetEnvironmentVariable("IL2CPP_TRACE_RGCTXBIND") == "1";

    private static void TraceDropped(
        IBinaryImage image,
        string module,
        uint token,
        int slot,
        ulong address,
        int typeOffset,
        int dataOffset,
        bool dataIsPointer,
        FactDb facts)
    {
        if (!TraceBinding)
        {
            return;
        }

        var kind = image.TryReadUInt32(checked(address + (ulong)typeOffset), out var readKind) ? readKind.ToString() : "?";
        var data = "?";
        var index = "?";
        if (dataIsPointer)
        {
            try
            {
                var pointer = image.ReadRelocatedPointer(checked(address + (ulong)dataOffset));
                data = $"0x{pointer:X}";
                index = pointer != 0 && image.TryReadUInt32(pointer, out var pointed) ? pointed.ToString() : "?";
            }
            catch (InvalidDataException)
            {
                data = "unrelocated";
            }
        }
        else if (image.TryReadUInt32(checked(address + (ulong)dataOffset), out var inline))
        {
            index = inline.ToString();
        }

        Console.Error.WriteLine($"[rgctx-bind] {module}\t0x{token:X8}\t[{slot}]\tkind={kind}\tdata={data}\tindex={index}\tmethodSpecs={facts.MethodSpecs.Count}\ttypes={facts.TypeModels.Count}");
    }

    private static bool TryReadSlot(
        IBinaryImage image,
        FactDb facts,
        ulong address,
        int typeOffset,
        int dataOffset,
        bool dataIsPointer,
        ulong constrainedEncodedOffset,
        int metadataVersion,
        out RgctxSlot slot)
    {
        slot = default;
        if (!image.TryReadUInt32(checked(address + (ulong)typeOffset), out var kind)
            || kind is < Il2CppRgctxDataType.Type or > Il2CppRgctxDataType.Constrained)
        {
            return false;
        }

        int dataIndex;
        if (dataIsPointer)
        {
            ulong data;
            try
            {
                data = image.ReadRelocatedPointer(checked(address + (ulong)dataOffset));
            }
            catch (InvalidDataException)
            {
                return false;
            }

            if (data == 0 || !image.TryReadUInt32(data, out var index))
            {
                return false;
            }

            // 2022+ 完整泛型共享的约束调用（<c>il2cpp_codegen_runtime_constrained_call</c>）：data 指向
            // <c>Il2CppRGCTXConstrainedData { TypeIndex __typeIndex; uint32_t __encodedMethodIndex; }</c>，方法下标与 metadata usage
            // 同一种编码（高 3 位是 MethodDef / MethodRef，GlobalMetadata::GetConstrainedCallFromRgctxDefinition）。槽里记被调的方法。
            if (kind == Il2CppRgctxDataType.Constrained)
            {
                if (!image.TryReadUInt32(checked(data + constrainedEncodedOffset), out var encoded)
                    || DecodedConstrainedMethod(unchecked((int)encoded), metadataVersion) is not var (usage, method)
                    || usage == MetadataUsageKind.GenericMethod && facts.MethodSpecs.Count > 0 && !facts.MethodSpecs.ContainsKey(method)
                    || usage == MetadataUsageKind.Method && facts.Methods.Count > 0 && !facts.Methods.ContainsKey(method))
                {
                    return false;
                }

                slot = new RgctxSlot(Il2CppRgctxDataType.Constrained, unchecked((int)encoded), unchecked((int)index));
                return true;
            }

            dataIndex = unchecked((int)index);
        }
        else if (!image.TryReadUInt32(
                     checked(address + (ulong)dataOffset),
                     out var encoded)
                 || unchecked((int)encoded) < 0)
        {
            return false;
        }
        else
        {
            dataIndex = unchecked((int)encoded);
        }

        if (dataIndex < 0)
        {
            return false;
        }

        if (kind == Il2CppRgctxDataType.Method)
        {
            if (facts.MethodSpecs.Count > 0 && !facts.MethodSpecs.ContainsKey(dataIndex))
            {
                return false;
            }
        }
        else if (facts.TypeModels.Count > 0 && !facts.TypeModels.ContainsKey(dataIndex))
        {
            return false;
        }

        slot = new RgctxSlot(checked((int)kind), dataIndex);
        return true;
    }

    /// <summary>
    /// 约束调用项里编码过的方法下标（<c>GetEncodedIndexType</c> / <c>GetDecodedMethodIndex</c>）：MethodDef 或 MethodRef（methodSpec）。
    /// v108 (Unity 6000.6+) 移除了 <c>kIl2CppMetadataUsageIl2CppType</c>，Method 前移为 2、GenericMethod 前移为 5。
    /// 别的种类返回 null。
    /// </summary>
    public static (MetadataUsageKind Usage, int Index)? DecodedConstrainedMethod(int encoded, int metadataVersion = 0)
    {
        var bits = unchecked((uint)encoded);
        var rawKind = (bits & 0xE0000000u) >> 29;
        var usage = metadataVersion >= 108
            ? rawKind switch
            {
                2 => MetadataUsageKind.Method,
                5 => MetadataUsageKind.GenericMethod,
                _ => MetadataUsageKind.Invalid
            }
            : (MetadataUsageKind)rawKind;
        var index = metadataVersion is > 0 and <= 24
            ? unchecked((int)(bits & 0x1FFFFFFFu))
            : unchecked((int)((bits & 0x1FFFFFFEu) >> 1));
        return usage is MetadataUsageKind.Method or MetadataUsageKind.GenericMethod ? (usage, index) : null;
    }

    /// <summary>
    /// TokenRangePair 一律紧排 12 字节。RGCTX 定义：2020 是内嵌
    /// <c>Il2CppRGCTXDefinitionData</c>（int32），2021+ 是 <c>const void*</c>（64 位 16B、32 位 8B）。
    /// 没有画像时沿用指针形态，给单元测试夹具用。
    /// </summary>
    private static bool TryResolveLayout(
        SourceProfileBundle? profile,
        int pointerSize,
        out int rangeSize,
        out int startOffset,
        out int lengthOffset,
        out int definitionSize,
        out int typeOffset,
        out int dataOffset,
        out bool dataIsPointer)
    {
        rangeSize = PackedTokenRangePairSize;
        startOffset = PackedRangeStartOffset;
        lengthOffset = PackedRangeLengthOffset;
        typeOffset = 0;
        if (profile is null)
        {
            definitionSize = pointerSize == 4 ? InlineDefinitionSize : PointerDefinitionSize;
            dataOffset = pointerSize == 4 ? InlineDataOffset : PointerDataOffset;
            dataIsPointer = true;
            return true;
        }

        return TryRgctxDefinitionLayout(
            profile,
            pointerSize,
            out definitionSize,
            out typeOffset,
            out dataOffset,
            out dataIsPointer);
    }

    private static bool TryRgctxDefinitionLayout(
        SourceProfileBundle profile,
        int pointerSize,
        out int definitionSize,
        out int typeOffset,
        out int dataOffset,
        out bool dataIsPointer)
    {
        definitionSize = 0;
        typeOffset = 0;
        dataOffset = 0;
        dataIsPointer = false;

        var pointerFromSource = false;
        var foundSource = false;
        foreach (var structure in profile.Layout.Structs.Concat(profile.Registration.Structs))
        {
            if (!structure.Name.Equals("Il2CppRGCTXDefinition", StringComparison.Ordinal))
            {
                continue;
            }

            foundSource = true;
            pointerFromSource = structure.Fields.Any(field =>
                field.Name.Equals("data", StringComparison.Ordinal)
                && field.Type.Contains('*', StringComparison.Ordinal));
            break;
        }

        var compiled = CompiledLayoutLookup.Find(
            profile.CompiledLayouts,
            "Il2CppRGCTXDefinition");
        if (compiled is { Size: > 0 and <= int.MaxValue })
        {
            if (pointerSize == 4 && compiled.Size >= PointerDefinitionSize)
            {
                definitionSize = InlineDefinitionSize;
                typeOffset = 0;
                dataOffset = InlineDataOffset;
                dataIsPointer = foundSource ? pointerFromSource : true;
                return true;
            }

            definitionSize = checked((int)compiled.Size);
            typeOffset = OffsetOf(compiled, "type", 0);
            var fallbackDataOffset = pointerFromSource && pointerSize == 8
                ? PointerDataOffset
                : InlineDataOffset;
            dataOffset = OffsetOf(compiled, "data", fallbackDataOffset);
            dataIsPointer = foundSource
                ? pointerFromSource
                : definitionSize - dataOffset >= 8;
            return definitionSize >= 8 && dataOffset < definitionSize;
        }

        if (!foundSource)
        {
            return false;
        }

        if (pointerFromSource)
        {
            definitionSize = pointerSize == 4 ? InlineDefinitionSize : PointerDefinitionSize;
            dataOffset = pointerSize == 4 ? InlineDataOffset : PointerDataOffset;
            dataIsPointer = true;
            return true;
        }

        definitionSize = InlineDefinitionSize;
        dataOffset = InlineDataOffset;
        dataIsPointer = false;
        return true;
    }

    private static ulong ResolveConstrainedEncodedOffset(SourceProfileBundle? profile)
    {
        if (profile is not null
            && CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppRGCTXConstrainedData") is { } compiled
            && CompiledLayoutLookup.TryOffset(compiled, "__encodedMethodIndex", out var offset)
            && offset > 0)
        {
            return offset;
        }

        return 4;
    }

    private static int OffsetOf(ClangTypeLayout layout, string field, int fallback) =>
        CompiledLayoutLookup.TryOffset(layout, field, out var offset)
        && offset <= int.MaxValue
            ? checked((int)offset)
            : fallback;
}
