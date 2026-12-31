using System.Collections.Immutable;
using System.Buffers.Binary;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Metadata;

public sealed partial class AdaptiveMetadataCodec : IMetadataCodec
{
    private readonly GlobalMetadata _metadata;
    private readonly GlobalMetadataTable _types;
    private readonly GlobalMetadataTable _methods;
    private readonly GlobalMetadataTable _fields;
    private readonly GlobalMetadataTable? _parameters;
    private readonly ParameterTableLayout? _parameterLayout;
    private readonly MethodParameterColumns? _parameterColumns;
    private readonly MetadataMemberModel? _members;
    private readonly string? _memberReadFailureReason;

    public AdaptiveMetadataCodec(GlobalMetadata metadata)
    {
        _metadata = metadata ?? throw new ArgumentNullException(nameof(metadata));
        _types = metadata.GetTable("typeDefinitions");
        _methods = metadata.GetTable("methods");
        _fields = metadata.GetTable("fields");
        _parameters = metadata.TryGetTable("parameters", out var parameterTable)
            ? parameterTable
            : null;

        var typeWidth = DetectWidth(_types, 40, 160, 4);
        var methodWidth = DetectWidth(_methods, 16, 80, 1);
        var fieldWidth = DetectWidth(_fields, 8, 24, 1);
        var typeCount = Count(_types, typeWidth);
        var methodCount = Count(_methods, methodWidth);
        var fieldCount = Count(_fields, fieldWidth);

        if (MetadataMemberReader.TryRead(_metadata, out var parsedMembers, out var memberReadReason))
        {
            if (parsedMembers is not null
                && parsedMembers.Types.Length == typeCount
                && parsedMembers.Methods.Length == methodCount
                && parsedMembers.Fields.Length == fieldCount)
            {
                _members = parsedMembers;
            }
            else
            {
                _memberReadFailureReason = parsedMembers is null
                    ? "成员表读取结果为空"
                    : $"成员数量不一致（types={parsedMembers.Types.Length}/{typeCount}, methods={parsedMembers.Methods.Length}/{methodCount}, fields={parsedMembers.Fields.Length}/{fieldCount}）";
            }
        }
        else
        {
            _memberReadFailureReason = memberReadReason;
        }

        var typeToken = DetectTokenOffset(_types, typeWidth, 0x02);
        var methodToken = DetectTokenOffset(_methods, methodWidth, 0x06);
        var fieldToken = DetectTokenOffset(_fields, fieldWidth, 0x04);
        var methodStart = DetectSpanStart(
            _types,
            typeWidth,
            typeCount,
            methodCount,
            [0, 4, 8, 12, 16, typeToken]);
        var fieldStart = DetectSpanStart(
            _types,
            typeWidth,
            typeCount,
            fieldCount,
            [0, 4, 8, 12, 16, typeToken, methodStart]);

        var declaringTypeOffset = DetectLikelyTypeIndex(_methods, methodWidth, typeCount);
        _parameterLayout = _members is null ? DetectParameterTable() : null;
        _parameterColumns = _parameterLayout is null
            ? null
            : DetectMethodParameterColumns(
                methodWidth,
                methodCount,
                _parameterLayout.Count);
        // MetadataMemberReader 已用「段长 ÷ 条数 = 记录宽」代数解出 v29–v39+（含紧凑 1/2 字节下标列与非 4 字节对齐列）的完整精确布局，
        // 置信度为 Fact；仅在旧版 v24–v28 回退到列启发式探测。
        var exact = _members is not null;
        Layout = new MetadataCodecLayout(
            new MetadataTableLayout(
                typeWidth,
                0,
                4,
                typeToken,
                null,
                methodStart,
                fieldStart,
                exact ? EvidenceConfidence.Fact : Confidence(typeToken, methodStart, fieldStart)),
            new MetadataTableLayout(
                methodWidth,
                0,
                null,
                methodToken,
                declaringTypeOffset,
                null,
                null,
                exact ? EvidenceConfidence.Fact : Confidence(methodToken)),
            new MetadataTableLayout(
                fieldWidth,
                0,
                null,
                fieldToken,
                fieldWidth >= 8 ? 4 : null,
                null,
                null,
                exact ? EvidenceConfidence.Fact : Confidence(fieldToken)));
    }

    public int Version => _metadata.Version;

    public MetadataCodecLayout Layout { get; }

    public void PopulateFactDb(FactDb database)
    {
        ArgumentNullException.ThrowIfNull(database);
        var typeCount = Count(_types, Layout.Types.EntrySize);
        var methodCount = Count(_methods, Layout.Methods.EntrySize);
        var fieldCount = Count(_fields, Layout.Fields.EntrySize);
        var members = _members;
        var failureReason = _memberReadFailureReason;
        if (members is null)
        {
            if (MetadataMemberReader.TryRead(_metadata, out var fallbackMembers, out var fallbackReason)
                && fallbackMembers is not null)
            {
                members = fallbackMembers;
            }
            else if (string.IsNullOrWhiteSpace(failureReason))
            {
                failureReason = fallbackReason;
            }
        }

        var useExactMembers = members is not null
            && members.Types.Length == typeCount
            && members.Methods.Length == methodCount
            && members.Fields.Length == fieldCount;
        if (!useExactMembers)
        {
            if (members is not null && string.IsNullOrWhiteSpace(failureReason))
            {
                failureReason = $"成员数量不一致（types={members.Types.Length}/{typeCount}, methods={members.Methods.Length}/{methodCount}, fields={members.Fields.Length}/{fieldCount}）";
            }

            database.Diagnostics.Warn(
                "METADATA_CODEC_HEURISTIC_FALLBACK",
                $"metadata v{Version} 未采用精确成员读取（{failureReason ?? "未知原因"}），已回退到启发式列扫描。");
        }

        var methodRanges = useExactMembers
            ? members!.Types.Select(t => t.Methods).ToArray()
            : BuildRanges(
                _types,
                Layout.Types.EntrySize,
                typeCount,
                Layout.Types.MethodStartOffset,
                methodCount);
        var fieldRanges = useExactMembers
            ? members!.Types.Select(t => t.Fields).ToArray()
            : BuildRanges(
                _types,
                Layout.Types.EntrySize,
                typeCount,
                Layout.Types.FieldStartOffset,
                fieldCount);
        var methodOwners = Owners(methodRanges, methodCount);
        int?[] parents;
        if (useExactMembers)
        {
            var ownerByByval = new Dictionary<int, int>(typeCount);
            foreach (var type in members!.Types)
            {
                if (type.ByvalTypeIndex >= 0)
                {
                    ownerByByval.TryAdd(type.ByvalTypeIndex, type.Index);
                }
            }

            parents = new int?[typeCount];
            for (var index = 0; index < typeCount; index++)
            {
                var parentTypeIndex = members.Types[index].ParentTypeIndex;
                if (parentTypeIndex >= 0
                    && ownerByByval.TryGetValue(parentTypeIndex, out var parentDefIndex)
                    && parentDefIndex != index)
                {
                    parents[index] = parentDefIndex;
                }
            }
        }
        else
        {
            parents = DetectParents(
                Layout.Types.EntrySize,
                typeCount,
                [
                    Layout.Types.NameIndexOffset,
                    Layout.Types.NamespaceIndexOffset,
                    Layout.Types.TokenOffset,
                    Layout.Types.MethodStartOffset,
                    Layout.Types.FieldStartOffset
                ]);
        }

        var fieldOwners = Owners(fieldRanges, fieldCount);
        IReadOnlyList<MetadataMethodMember> memberMethods = [];
        IReadOnlyDictionary<int, int> declaringTypes = new Dictionary<int, int>();
        if (members is not null)
        {
            memberMethods = members.Methods;
            declaringTypes = members.DeclaringTypes;
            foreach (var parameter in members.GenericParameters)
            {
                database.SetGenericParameterPosition(parameter.Index, parameter.Number);
            }

            // 类型形参的约束（where T : Base, IFoo）：共享实现里对 T 的字段 / 虚调用按约束类的布局编出来。
            var parametersByIndex = members.GenericParameters.ToDictionary(parameter => parameter.Index);
            foreach (var container in members.GenericContainers)
            {
                for (var position = 0; position < container.TypeArgumentCount; position++)
                {
                    if (!parametersByIndex.TryGetValue(container.GenericParameterStart + position, out var parameter))
                    {
                        continue;
                    }

                    database.SetGenericParameterInfo(
                        parameter.Index,
                        container.IsMethod != 0,
                        container.OwnerIndex,
                        position,
                        parameter.Name);

                    database.SetGenericParameterFlags(container.IsMethod != 0, container.OwnerIndex, position, parameter.Flags);

                    if (parameter.ConstraintsCount <= 0)
                    {
                        continue;
                    }

                    var constraints = Enumerable.Range(parameter.ConstraintsStart, parameter.ConstraintsCount)
                        .Where(index => index >= 0 && index < members.GenericParameterConstraints.Length)
                        .Select(index => members.GenericParameterConstraints[index])
                        .ToImmutableArray();
                    if (!constraints.IsEmpty)
                    {
                        database.AddGenericConstraints(container.IsMethod != 0, container.OwnerIndex, parameter.Name, constraints);
                        // 语义层的类型形参键只按位置写（T、T1、T2…，见 TypeParameterKey），真名（TValueUxmlAttributeType）在那里看不到：
                        // 同一份约束再按容器内位置登记一次。键用 `#位置`，不和恰好叫 T1 的真名撞。
                        database.AddGenericConstraints(container.IsMethod != 0, container.OwnerIndex, FactDb.PositionalParameterKey(position), constraints);
                    }
                }
            }
        }

        CustomAttributeCatalog? preV106Attrs = null;
        if (members is not null
            && _metadata.Version >= 29
            && _metadata.Version < 106
            && _metadata.TryGetTable("attributeDataRange", out var attrRangeTable)
            && attrRangeTable is { Size: > 0 })
        {
            preV106Attrs = CustomAttributeCatalog.Read(_metadata, members);
        }

        for (var index = 0; index < typeCount; index++)
        {
            var member = members?.TypeAt(index);
            var name = useExactMembers ? member!.Name : ReadName(_types, Layout.Types, index) ?? $"<type_{index}>";
            var @namespace = useExactMembers
                ? member!.Namespace
                : ReadStringIndex(
                    _types,
                    Layout.Types.EntrySize,
                    index,
                    Layout.Types.NamespaceIndexOffset) ?? string.Empty;
            var token = useExactMembers ? (uint?)member!.Token : ReadToken(_types, Layout.Types, index);
            int? inlineArrayLength = null;
            if (member is not null && members is not null)
            {
                if (members.InlineArrayLengths.TryGetValue(member.ByvalTypeIndex, out var declaredInlineLen)
                    && declaredInlineLen > 0)
                {
                    inlineArrayLength = declaredInlineLen;
                }
                else if (preV106Attrs is not null && member is { IsValueType: true, IsEnum: false, Fields.Count: >= 1 })
                {
                    inlineArrayLength = preV106Attrs.GetInlineArrayLength(index);
                }
            }
            var type = new TypeDefinition(
                index,
                name,
                @namespace,
                string.Empty,
                token,
                parents[index],
                methodRanges[index],
                fieldRanges[index],
                declaringTypes.TryGetValue(index, out var outer) ? outer : null,
                IsValueTypeFlag: member?.IsValueType,
                ParentTypeSpecIndex: member is { ParentTypeIndex: >= 0 } ? member.ParentTypeIndex : null,
                IsInterfaceFlag: member is null ? null : (member.Flags & 0x20) != 0,
                Visibility: member is null ? null : (int)(member.Flags & 0x07),
                VTableMethods: member?.VTableMethods ?? default)
            {
                IsByRefLike = member is not null && _metadata.Version >= 29 ? member.IsByRefLikeBit : null,
                InlineArrayLength = inlineArrayLength,
                IsExplicitLayout = member?.IsExplicitLayout ?? false,
                IsSequentialLayout = member?.IsSequentialLayout ?? false,
                PackingSize = member?.PackingSize ?? 0,
                IsAbstract = member is not null && (member.Flags & 0x80) != 0,
                InterfaceOffsets = member?.InterfaceOffsets ?? default
            };
            database.AddTypeDefinition(Fact(
                type,
                _types,
                Layout.Types,
                index,
                "metadata.type"));
        }

        if (members is not null)
        {
            if (!members.VTableMethodTokens.IsDefaultOrEmpty)
            {
                database.SetVTableMethods(members.VTableMethodTokens, _metadata.Version);
            }

            if (!members.InterfaceOffsetPairs.IsDefaultOrEmpty)
            {
                database.SetInterfaceOffsets(members.InterfaceOffsetPairs);
            }

            _ = database.BindTypeAssembliesFromImages(
                members.Images,
                new EvidenceSet(
                [
                    new EvidenceRef(
                        EvidenceSourceKind.Metadata,
                        EvidenceConfidence.Fact,
                        "metadata.image",
                        "typeDefinitions 属于 metadata 的 image 范围")
                ]));
        }

        Dictionary<int, int> genericArity;
        if (useExactMembers)
        {
            genericArity = new Dictionary<int, int>();
            foreach (var container in members!.GenericContainers)
            {
                if (container.IsMethod != 0 && container.OwnerIndex >= 0 && container.OwnerIndex < methodCount && container.TypeArgumentCount > 0)
                {
                    genericArity[container.OwnerIndex] = container.TypeArgumentCount;
                }
            }
        }
        else
        {
            genericArity = ReadMethodGenericArity(methodCount);
        }

        for (var index = 0; index < methodCount; index++)
        {
            (DefinitionRange Range, ImmutableArray<int> TypeIndices, ImmutableArray<string> Names) parameters;
            ImmutableArray<uint> parameterTokens = default;
            if (useExactMembers)
            {
                var mm = members!.Methods[index];
                if (mm.ParameterCount > 0 && mm.ParameterStart >= 0 && mm.ParameterStart + mm.ParameterCount <= members.Parameters.Length)
                {
                    var pTypes = ImmutableArray.CreateBuilder<int>(mm.ParameterCount);
                    var pNames = ImmutableArray.CreateBuilder<string>(mm.ParameterCount);
                    var pTokens = ImmutableArray.CreateBuilder<uint>(mm.ParameterCount);
                    for (var pSlot = 0; pSlot < mm.ParameterCount; pSlot++)
                    {
                        var p = members.Parameters[mm.ParameterStart + pSlot];
                        pTypes.Add(p.TypeIndex);
                        pNames.Add(string.IsNullOrEmpty(p.Name) ? $"arg{pSlot}" : p.Name);
                        pTokens.Add(p.Token);
                    }

                    parameters = (new DefinitionRange(mm.ParameterStart, mm.ParameterCount), pTypes.MoveToImmutable(), pNames.MoveToImmutable());
                    parameterTokens = pTokens.MoveToImmutable();
                }
                else
                {
                    parameters = (new DefinitionRange(Math.Max(mm.ParameterStart, 0), 0), default, default);
                }
            }
            else
            {
                parameters = ReadParameters(Layout.Methods.EntrySize, index);
            }

            // METHOD_ATTRIBUTE_STATIC = 0x0010，和外壳发射用的是同一位。
            bool? isStatic = index < memberMethods.Count
                ? (memberMethods[index].Flags & 0x0010) != 0
                : null;
            // kInvalidIl2CppMethodSlot = 65535：非虚方法没有 vtable 下标。
            ushort? slot = index < memberMethods.Count
                && memberMethods[index].Slot != ushort.MaxValue
                    ? memberMethods[index].Slot
                    : null;
            var methodName = useExactMembers
                ? members!.Methods[index].Name
                : ReadName(_methods, Layout.Methods, index) ?? $"<method_{index}>";
            var methodToken = useExactMembers
                ? (uint?)members!.Methods[index].Token
                : ReadToken(_methods, Layout.Methods, index);
            var method = new MethodDefinition(
                index,
                methodName,
                methodOwners[index],
                methodToken,
                index < memberMethods.Count ? memberMethods[index].ReturnTypeIndex : null,
                parameters.Range,
                null,
                IsStatic: isStatic,
                ParameterTypeIndices: parameters.TypeIndices,
                ParameterNames: parameters.Names,
                Slot: slot,
                GenericArity: genericArity.GetValueOrDefault(index),
                Access: index < memberMethods.Count ? memberMethods[index].Flags & 0x0007 : null)
            {
                Flags = index < memberMethods.Count ? memberMethods[index].Flags : null,
                ImplementationFlags = index < memberMethods.Count ? memberMethods[index].ImplementationFlags : null,
                ParameterTokens = parameterTokens
            };
            database.AddMethodDefinition(Fact(
                method,
                _methods,
                Layout.Methods,
                index,
                "metadata.method"));
        }

        for (var index = 0; index < fieldCount; index++)
        {
            var field = useExactMembers
                ? new FieldDefinition(
                    index,
                    members!.Fields[index].Name,
                    fieldOwners[index],
                    members.Fields[index].Token,
                    members.Fields[index].TypeIndex,
                    null)
                : new FieldDefinition(
                    index,
                    ReadName(_fields, Layout.Fields, index) ?? $"<field_{index}>",
                    fieldOwners[index],
                    ReadToken(_fields, Layout.Fields, index),
                    ReadCompactIndex(
                        _fields,
                        Layout.Fields.EntrySize,
                        index,
                        Layout.Fields.TypeIndexOffset,
                        Layout.Fields.TokenOffset),
                    null);
            database.AddFieldDefinition(Fact(
                field,
                _fields,
                Layout.Fields,
                index,
                "metadata.field"));
        }
    }

    private ProvenFact<T> Fact<T>(
        T value,
        GlobalMetadataTable table,
        MetadataTableLayout layout,
        int index,
        string rule)
    {
        var start = checked((ulong)(table.Offset + index * layout.EntrySize));
        var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Metadata,
                    layout.Confidence,
                    rule,
                    $"metadata v{Version} 自适应 codec",
                    start,
                    checked(start + (ulong)layout.EntrySize))
            ]);
        return new ProvenFact<T>(value, layout.Confidence, evidence);
    }

    private string? ReadName(
        GlobalMetadataTable table,
        MetadataTableLayout layout,
        int index) =>
        ReadStringIndex(table, layout.EntrySize, index, layout.NameIndexOffset);

    private string? ReadStringIndex(
        GlobalMetadataTable table,
        int width,
        int index,
        int? offset)
    {
        var stringIndex = ReadInt32(table, width, index, offset);
        return stringIndex is null ? null : _metadata.StringAt(stringIndex.Value);
    }

    private uint? ReadToken(
        GlobalMetadataTable table,
        MetadataTableLayout layout,
        int index)
    {
        var value = ReadInt32(table, layout.EntrySize, index, layout.TokenOffset);
        return value is null ? null : unchecked((uint)value.Value);
    }

    private int? ReadInt32(
        GlobalMetadataTable table,
        int width,
        int index,
        int? fieldOffset)
    {
        if (fieldOffset is null || fieldOffset < 0 || fieldOffset + 4 > width)
        {
            return null;
        }

        var offset = checked(table.Offset + index * width + fieldOffset.Value);
        return BinaryPrimitives.ReadInt32LittleEndian(
            _metadata.Data.Span.Slice(offset, 4));
    }

    private int? ReadCompactIndex(
        GlobalMetadataTable table,
        int width,
        int index,
        int? fieldOffset,
        int? nextFieldOffset)
    {
        if (fieldOffset is null || fieldOffset < 0)
        {
            return null;
        }

        var available = (nextFieldOffset ?? width) - fieldOffset.Value;
        var offset = checked(table.Offset + index * width + fieldOffset.Value);
        if (available >= 4 && fieldOffset + 4 <= width)
        {
            return BinaryPrimitives.ReadInt32LittleEndian(_metadata.Data.Span.Slice(offset, 4));
        }

        if (available >= 2 && fieldOffset + 2 <= width)
        {
            var u16 = BinaryPrimitives.ReadUInt16LittleEndian(_metadata.Data.Span.Slice(offset, 2));
            return u16 == ushort.MaxValue ? -1 : u16;
        }

        if (available >= 1 && fieldOffset + 1 <= width)
        {
            var u8 = _metadata.Data.Span[offset];
            return u8 == byte.MaxValue ? -1 : u8;
        }

        return null;
    }

    private static EvidenceConfidence Confidence(params int?[] offsets) =>
        offsets.All(offset => offset is not null)
            ? EvidenceConfidence.Fact
            : EvidenceConfidence.Candidate;
}
