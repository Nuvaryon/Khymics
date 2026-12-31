using System.Collections.Immutable;
using System.Runtime.CompilerServices;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 按版本读全 metadata 的成员表。
///
/// <see cref="AdaptiveMetadataCodec"/> 走的是"探测"：只认反编译要用的那几列，好处是不认版本也
/// 能跑。发射类型外壳要的是另一回事——一个类型有哪些成员、每个成员的标志位与签名，缺一列就少
/// 一个成员，少一个成员就是一份不完整的 <c>.cs</c>。这里按 il2cpp 各版本的记录布局精确读，并
/// 用"记录长度 × 条数 == 段长度"自校验：对不上就整体拒绝，不猜。
///
/// 布局出处：il2cpp 源码 <c>il2cpp-metadata.h</c>（<c>Il2CppTypeDefinition</c> 等）；v38 起表
/// 目录带条数、且部分下标按条数收窄成 1/2 字节（<c>parameterIndexSize</c> 自 v39 起）。
/// </summary>
public static class MetadataMemberReader
{
    private sealed record Layout(
        int TypeIndex,
        int TypeDefinitionIndex,
        int MethodIndex,
        int FieldIndex,
        int ParameterIndex,
        int PropertyIndex,
        int EventIndex,
        int NestedTypeIndex,
        int InterfacesStartIndex,
        int InterfaceOffsetsStartIndex,
        int VTableStartIndex,
        int GenericContainerIndex,
        int GenericParameterIndex);

    /// <summary>
    /// 同一份 metadata 的成员表只读一次。开一次会话有好几处要它（metadata 编解码器、镜像数、泛型实例合成、发射用的几张表、
    /// 转储记录名补全），以前每处各整读一遍（g1 一遍约 1 秒、两百多 MB）。成员表读出来就不再变（全是不可变的数组与字典），
    /// 按 metadata 对象记，对象回收时这一格跟着走。
    /// </summary>
    private static readonly ConditionalWeakTable<GlobalMetadata, ReadOutcome> Outcomes = new();

    private sealed record ReadOutcome(MetadataMemberModel? Model, string Reason);

    public static bool TryRead(
        GlobalMetadata metadata,
        out MetadataMemberModel? model,
        out string reason)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        var outcome = Outcomes.GetValue(
            metadata,
            static key => ReadUncached(key, out var read, out var why) ? new ReadOutcome(read, string.Empty) : new ReadOutcome(null, why));
        model = outcome.Model;
        reason = outcome.Reason;
        return model is not null;
    }

    private static bool ReadUncached(
        GlobalMetadata metadata,
        out MetadataMemberModel? model,
        out string reason)
    {
        model = null;
        var version = metadata.Version;
        if (version < 24)
        {
            reason = $"metadata version {version} 的成员表布局未实现（已实现 24 及以上）。";
            return false;
        }

        var layout = Sizes(metadata, version);
        var types = new List<MetadataTypeMembers>();
        var methods = new List<MetadataMethodMember>();
        var fields = new List<MetadataFieldMember>();
        var parameters = new List<MetadataParameterMember>();
        var properties = new List<MetadataPropertyMember>();
        var events = new List<MetadataEventMember>();
        var containers = new List<MetadataGenericContainer>();
        var genericParameters = new List<MetadataGenericParameter>();
        var images = new List<MetadataImage>();
        try
        {
            if (!Read(metadata, "typeDefinitions", TypeSize(layout, version), (cursor, index) =>
                    types.Add(ReadType(cursor, index, layout, version)), out reason)
                || !Read(metadata, "methods", MethodSize(layout, version), (cursor, index) =>
                    methods.Add(ReadMethod(cursor, index, layout, version)), out reason)
                || !Read(metadata, "fields", 8 + layout.TypeIndex, (cursor, index) =>
                    fields.Add(ReadField(cursor, index, layout)), out reason)
                || !Read(metadata, "parameters", 8 + layout.TypeIndex, (cursor, index) =>
                    parameters.Add(ReadParameter(cursor, index, layout)), out reason)
                || !Read(metadata, "properties", 8 + (2 * layout.MethodIndex) + 4, (cursor, index) =>
                    properties.Add(ReadProperty(cursor, index, layout)), out reason)
                || !Read(
                    metadata,
                    "events",
                    8 + layout.TypeIndex + (3 * layout.MethodIndex),
                    (cursor, index) => events.Add(ReadEvent(cursor, index, layout)),
                    out reason)
                || !Read(metadata, "genericContainers", GenericContainerSize(layout, version),
                    (cursor, index) => containers.Add(ReadContainer(cursor, index, layout, version)), out reason)
                || !Read(metadata, "genericParameters", layout.GenericContainerIndex + 12,
                    (cursor, index) => genericParameters.Add(
                        ReadGenericParameter(cursor, index, layout)), out reason)
                || !Read(metadata, "images", ImageSize(layout, version), (cursor, index) =>
                    images.Add(ReadImage(cursor, index, layout, version)), out reason))
            {
                return false;
            }

            var nested = ReadIndices(metadata, "nestedTypes", layout.TypeDefinitionIndex);
            var interfaces = ReadIndices(metadata, "interfaces", layout.TypeIndex);
            var constraints = ReadIndices(metadata, "genericParameterConstraints", layout.TypeIndex);
            var fieldDefaults = ReadFieldDefaults(metadata, layout);
            var parameterDefaults = ReadDefaults(
                metadata,
                "parameterDefaultValues",
                layout.ParameterIndex,
                layout);
            var defaultData = metadata.TryGetTableSlice(
                "fieldAndParameterDefaultValueData",
                out var blob)
                ? ImmutableArray.Create(blob.ToArray())
                : [];
            var vtableMethods = ReadVTableMethods(metadata);
            var interfaceOffsets = ReadInterfaceOffsets(metadata, layout);
            var inlineArrayLengths = ReadInlineArrayLengths(metadata, layout);
            var assemblyReferences = metadata.ReadAssemblyReferences(images.Count);
            model = new MetadataMemberModel(
                version,
                [.. types],
                [.. methods],
                [.. fields],
                [.. parameters],
                [.. properties],
                [.. events],
                [.. containers],
                [.. genericParameters],
                constraints,
                nested,
                interfaces,
                [.. images],
                fieldDefaults,
                parameterDefaults,
                defaultData)
            {
                VTableMethodTokens = vtableMethods,
                InterfaceOffsetPairs = interfaceOffsets,
                InlineArrayLengths = inlineArrayLengths,
                AssemblyReferences = assemblyReferences
            };
            reason = string.Empty;
            return true;
        }
        catch (Exception exception) when (
            exception is InvalidDataException
                or KeyNotFoundException
                or OverflowException
                or ArgumentOutOfRangeException)
        {
            reason = $"读 metadata 成员表失败：{exception.Message}";
            return false;
        }
    }

    /// <summary>
    /// 下标列有多宽。il2cpp 自 v38 起按条数收窄下标（<c>SetupMetadataIndexSizes</c>：放得进一个
    /// 字节就用一个字节），各版本收窄的列还不一样。
    ///
    /// 只按版本规则算是不够的：同一个大版本里各家引擎改过收窄范围，算错一列后面整条记录全错。
    /// 所以先按规则给出初值，再用"段长 ÷ 条数 = 记录长"这组等式把宽度解出来——记录里除下标之外
    /// 的字段宽度都是定死的，等式里只剩下标这一个未知量。解不出来的表才留用规则值，最后每张表
    /// 仍要过一遍整除校验。
    /// </summary>
    private static Layout Sizes(GlobalMetadata metadata, int version)
    {
        var ifaceOffsetIndex = version >= 104 ? IndexSize(Count(metadata, "interfaceOffsets")) : 4;
        var layout = version < 38
            ? new Layout(4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4)
            : new Layout(
                Pair(metadata) ?? 4,
                IndexSize(Count(metadata, "typeDefinitions")),
                version >= 105 ? IndexSize(Count(metadata, "methods")) : 4,
                version >= 106 ? IndexSize(Count(metadata, "fields")) : 4,
                version >= 39 ? IndexSize(Count(metadata, "parameters")) : 4,
                version >= 104 ? IndexSize(Count(metadata, "properties")) : 4,
                version >= 104 ? IndexSize(Count(metadata, "events")) : 4,
                version >= 104 ? IndexSize(Count(metadata, "nestedTypes")) : 4,
                ifaceOffsetIndex,
                ifaceOffsetIndex,
                4,
                IndexSize(Count(metadata, "genericContainers")),
                version >= 106 ? IndexSize(Count(metadata, "genericParameters")) : 4);

        // fields = { nameIndex(4), typeIndex(tis), token(4) }
        layout = With(layout, Entry(metadata, "fields") - 8, size => layout with { TypeIndex = size });
        if (Pair(metadata) is not (1 or 2 or 4)
            && (Entry(metadata, "fields") - 8) is not (1 or 2 or 4))
        {
            var solvedTypeIndex = (Entry(metadata, "parameters") - 8)
                ?? Entry(metadata, "interfaces")
                ?? Entry(metadata, "genericParameterConstraints")
                ?? (Entry(metadata, "typeInlineArrays") - 4);
            layout = With(layout, solvedTypeIndex, size => layout with { TypeIndex = size });
        }

        // properties = { nameIndex(4), get(mis), set(mis), attrs(4), token(4) }
        layout = With(
            layout,
            Half(Entry(metadata, "properties") - 12),
            size => layout with { MethodIndex = size });
        // genericParameters = { owner(gcis), nameIndex(4), 4×int16 }
        layout = With(
            layout,
            Entry(metadata, "genericParameters") - 12,
            size => layout with { GenericContainerIndex = size });
        // genericContainers：v24–v105 为 { owner(4), argc(4), isMethod(4), start(gpis) }；
        // v106+（Unity 6000.5+）紧凑序列化为 { owner(4), argc(2), isMethod(1), start(gpis) }（总固定宽 7 字节）。
        var containerFixed = version >= 106 ? 7 : 12;
        layout = With(
            layout,
            Entry(metadata, "genericContainers") - containerFixed,
            size => layout with { GenericParameterIndex = size });
        // methods 记录里剩下的未知量只有形参下标宽度：定宽部分是名字 4、token 4、四个 u16 共 8，
        // v31 起还多一个 4。
        var known = 16 + layout.TypeDefinitionIndex + layout.TypeIndex
            + layout.GenericContainerIndex + (version >= 31 ? 4 : 0);
        layout = With(
            layout,
            Entry(metadata, "methods") - known,
            size => layout with { ParameterIndex = size });

        // 若目标版本的 typeDefinitions 记录宽度与标准规则不等，按实际 interfaces / vtableMethods / 其它索引列解耦校验：
        // 避免某版本独立收窄某列时导致整张 typeDefinitions 表被拒。
        if (Entry(metadata, "typeDefinitions") is { } measuredTypeSize
            && TypeSize(layout, version) != measuredTypeSize)
        {
            var decoupledInterfaces = IndexSize(Count(metadata, "interfaces"));
            var decoupledVTable = IndexSize(Count(metadata, "vtableMethods"));
            var candidates = new[]
            {
                layout with { InterfacesStartIndex = decoupledInterfaces },
                layout with { VTableStartIndex = decoupledVTable },
                layout with { InterfacesStartIndex = decoupledInterfaces, VTableStartIndex = decoupledVTable }
            };
            var matched = candidates.Where(c => TypeSize(c, version) == measuredTypeSize).ToArray();
            if (matched.Length == 1)
            {
                layout = matched[0];
            }
            else
            {
                var altField = version >= 106 ? 4 : IndexSize(Count(metadata, "fields"));
                var altMethod = version >= 105 ? 4 : IndexSize(Count(metadata, "methods"));
                var altProp = version >= 104 ? 4 : IndexSize(Count(metadata, "properties"));
                var altEvent = version >= 104 ? 4 : IndexSize(Count(metadata, "events"));
                var altNested = version >= 104 ? 4 : IndexSize(Count(metadata, "nestedTypes"));
                var altIfaceOff = version >= 104 ? 4 : IndexSize(Count(metadata, "interfaceOffsets"));
                var expanded = new List<Layout>
                {
                    layout with { FieldIndex = altField },
                    layout with { MethodIndex = altMethod },
                    layout with { FieldIndex = altField, MethodIndex = altMethod },
                    layout with { PropertyIndex = altProp },
                    layout with { EventIndex = altEvent },
                    layout with { NestedTypeIndex = altNested },
                    layout with { InterfaceOffsetsStartIndex = altIfaceOff },
                    layout with { InterfaceOffsetsStartIndex = altIfaceOff, InterfacesStartIndex = decoupledInterfaces },
                    layout with { InterfaceOffsetsStartIndex = altIfaceOff, VTableStartIndex = decoupledVTable },
                    layout with { InterfaceOffsetsStartIndex = altIfaceOff, InterfacesStartIndex = decoupledInterfaces, VTableStartIndex = decoupledVTable },
                    layout with { PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff },
                    layout with { PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff, InterfacesStartIndex = decoupledInterfaces },
                    layout with { PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff, VTableStartIndex = decoupledVTable },
                    layout with { PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff, InterfacesStartIndex = decoupledInterfaces, VTableStartIndex = decoupledVTable },
                    layout with { FieldIndex = altField, MethodIndex = altMethod, PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff },
                    layout with { FieldIndex = altField, MethodIndex = altMethod, PropertyIndex = altProp, EventIndex = altEvent, NestedTypeIndex = altNested, InterfaceOffsetsStartIndex = altIfaceOff, InterfacesStartIndex = decoupledInterfaces, VTableStartIndex = decoupledVTable }
                };
                var expandedMatched = expanded
                    .Where(c => TypeSize(c, version) == measuredTypeSize)
                    .Distinct()
                    .ToArray();
                if (expandedMatched.Length == 1)
                {
                    layout = expandedMatched[0];
                }
            }
        }

        return layout;
    }

    /// <summary>解出来的宽度只有 1／2／4 才算数，别的说明这张表的布局不是这个形状。</summary>
    private static Layout With(Layout layout, int? solved, Func<int, Layout> apply) =>
        solved is 1 or 2 or 4 ? apply(solved.Value) : layout;

    private static int? Half(int? value) =>
        value is { } number && number % 2 == 0 ? number / 2 : null;

    /// <summary>一条记录多长：段长除以条数。没有条数（旧目录）或除不尽就不作数。</summary>
    private static int? Entry(GlobalMetadata metadata, string table)
    {
        var count = Count(metadata, table);
        var size = Size(metadata, table);
        return count > 0 && size > 0 && size % count == 0 ? size / count : null;
    }

    /// <summary>
    /// <c>Il2CppInterfaceOffsetPair</c> 是 <c>{ 类型下标, int32 偏移 }</c>，它的记录长度直接给出
    /// 类型下标的宽度。
    /// </summary>
    private static int? Pair(GlobalMetadata metadata) =>
        Entry(metadata, "interfaceOffsets") switch
        {
            8 => 4,
            6 => 2,
            5 => 1,
            _ => null
        };

    private static int IndexSize(int count) =>
        count <= byte.MaxValue ? 1 : count <= ushort.MaxValue ? 2 : 4;

    private static int TypeSize(Layout layout, int version) =>
        8
        + (version <= 24 ? 4 : 0) // v24 含 byrefTypeIndex
        + (3 * layout.TypeIndex)
        + (version <= 31 ? 4 : 0)
        + layout.GenericContainerIndex
        + 4
        + layout.FieldIndex
        + layout.MethodIndex
        + layout.EventIndex
        + layout.PropertyIndex
        + layout.NestedTypeIndex
        + layout.InterfacesStartIndex
        + layout.VTableStartIndex
        + layout.InterfaceOffsetsStartIndex
        + 16
        + 8;

    private static int MethodSize(Layout layout, int version) =>
        4
        + layout.TypeDefinitionIndex
        + layout.TypeIndex
        + (version >= 31 ? 4 : 0)
        + layout.ParameterIndex
        + layout.GenericContainerIndex
        + 4
        + 8;

    private static int GenericContainerSize(Layout layout, int version) =>
        (version >= 106 ? 7 : 12) + layout.GenericParameterIndex;

    // v108 (Unity 6000.6+)：invokerIndicesStart(4) + rgctxRangesStart(4) + rgctxRangesCount(4)
    // + staticConstructorStart(TypeDefinitionIndex 窄宽) + staticConstructorCount(4)
    private static int ImageSize(Layout layout, int version) =>
        8 + (2 * layout.TypeDefinitionIndex) + 8 + layout.MethodIndex + 4 + 8
        + (version >= 108 ? 16 + layout.TypeDefinitionIndex : 0);

    private static MetadataTypeMembers ReadType(
        MetadataCursor cursor,
        int index,
        Layout layout,
        int version)
    {
        var name = cursor.String();
        var @namespace = cursor.String();
        var byval = cursor.Index(layout.TypeIndex);
        if (version <= 24)
        {
            cursor.I32(); // byrefTypeIndex (v24)
        }

        var declaring = cursor.Index(layout.TypeIndex);
        var parent = cursor.Index(layout.TypeIndex);
        if (version <= 31)
        {
            cursor.I32();
        }

        var container = cursor.Index(layout.GenericContainerIndex);
        var flags = cursor.U32();
        var fieldStart = cursor.Index(layout.FieldIndex);
        var methodStart = cursor.Index(layout.MethodIndex);
        var eventStart = cursor.Index(layout.EventIndex);
        var propertyStart = cursor.Index(layout.PropertyIndex);
        var nestedStart = cursor.Index(layout.NestedTypeIndex);
        var interfaceStart = cursor.Index(layout.InterfacesStartIndex);
        var vtableStart = cursor.Index(layout.VTableStartIndex);
        var interfaceOffsetStart = cursor.Index(layout.InterfaceOffsetsStartIndex);
        var methodCount = cursor.U16();
        var propertyCount = cursor.U16();
        var fieldCount = cursor.U16();
        var eventCount = cursor.U16();
        var nestedCount = cursor.U16();
        var vtableCount = cursor.U16();
        var interfaceCount = cursor.U16();
        var interfaceOffsetCount = cursor.U16();
        var bitfield = cursor.U32();
        var token = cursor.U32();
        return new MetadataTypeMembers(
            index,
            name,
            @namespace,
            byval,
            declaring,
            parent,
            container,
            flags,
            bitfield,
            token,
            Span(fieldStart, fieldCount),
            Span(methodStart, methodCount),
            Span(eventStart, eventCount),
            Span(propertyStart, propertyCount),
            Span(nestedStart, nestedCount),
            Span(interfaceStart, interfaceCount))
        {
            VTableMethods = Span(vtableStart, vtableCount),
            InterfaceOffsets = Span(interfaceOffsetStart, interfaceOffsetCount)
        };
    }

    /// <summary>
    /// 没有成员时起点是 <c>kInvalidIndex</c>（-1），不是 0。原样传下去会被当成"从头开始的
    /// 一段"，把别的类型的成员算到自己名下。
    /// </summary>
    private static DefinitionRange Span(int start, int count) =>
        start < 0 || count <= 0 ? new DefinitionRange(0, 0) : new DefinitionRange(start, count);

    private static MetadataMethodMember ReadMethod(
        MetadataCursor cursor,
        int index,
        Layout layout,
        int version)
    {
        var name = cursor.String();
        var declaring = cursor.Index(layout.TypeDefinitionIndex);
        var returnType = cursor.Index(layout.TypeIndex);
        if (version >= 31)
        {
            cursor.I32();
        }

        var parameterStart = cursor.Index(layout.ParameterIndex);
        var container = cursor.Index(layout.GenericContainerIndex);
        var token = cursor.U32();
        var flags = cursor.U16();
        var implementation = cursor.U16();
        var slot = cursor.U16();
        var parameterCount = cursor.U16();
        return new MetadataMethodMember(
            index,
            name,
            declaring,
            returnType,
            parameterStart,
            parameterCount,
            container,
            token,
            (ushort)flags,
            (ushort)implementation,
            (ushort)slot);
    }

    private static MetadataFieldMember ReadField(MetadataCursor cursor, int index, Layout layout) =>
        new(index, cursor.String(), cursor.Index(layout.TypeIndex), cursor.U32());

    private static MetadataParameterMember ReadParameter(
        MetadataCursor cursor,
        int index,
        Layout layout)
    {
        var name = cursor.String();
        var token = cursor.U32();
        return new MetadataParameterMember(index, name, cursor.Index(layout.TypeIndex), token);
    }

    private static MetadataPropertyMember ReadProperty(
        MetadataCursor cursor,
        int index,
        Layout layout) =>
        new(
            index,
            cursor.String(),
            cursor.Index(layout.MethodIndex),
            cursor.Index(layout.MethodIndex),
            cursor.U32(),
            cursor.U32());

    private static MetadataEventMember ReadEvent(MetadataCursor cursor, int index, Layout layout) =>
        new(
            index,
            cursor.String(),
            cursor.Index(layout.TypeIndex),
            cursor.Index(layout.MethodIndex),
            cursor.Index(layout.MethodIndex),
            cursor.Index(layout.MethodIndex),
            cursor.U32());

    private static MetadataGenericContainer ReadContainer(
        MetadataCursor cursor,
        int index,
        Layout layout,
        int version) =>
        version >= 106
            ? new(
                index,
                cursor.I32(),
                cursor.U16(),
                cursor.U8(),
                cursor.Index(layout.GenericParameterIndex))
            : new(
                index,
                cursor.I32(),
                cursor.I32(),
                cursor.I32(),
                cursor.Index(layout.GenericParameterIndex));

    private static MetadataGenericParameter ReadGenericParameter(
        MetadataCursor cursor,
        int index,
        Layout layout)
    {
        var owner = cursor.Index(layout.GenericContainerIndex);
        var name = cursor.String();
        return new MetadataGenericParameter(
            index,
            owner,
            name,
            cursor.I16(),
            cursor.I16(),
            cursor.U16(),
            cursor.U16());
    }

    private static MetadataImage ReadImage(MetadataCursor cursor, int index, Layout layout, int version)
    {
        var name = cursor.String();
        var assembly = cursor.I32();
        var typeStart = cursor.Index(layout.TypeDefinitionIndex);
        var typeCount = (int)cursor.U32();
        // exportedTypeStart / exportedTypeCount / entryPointIndex / token，之后是特性区间（见 ImageSize）。
        cursor.Index(layout.TypeDefinitionIndex);
        cursor.U32();
        cursor.Index(layout.MethodIndex);
        cursor.U32();
        var attributeStart = cursor.I32();
        var attributeCount = (int)cursor.U32();
        var rgctxStart = -1;
        var rgctxCount = 0;
        if (version >= 108)
        {
            // v108 (Unity 6000.6+)：invokerIndicesStart(4) + rgctxRangesStart(4) + rgctxRangesCount(4)
            // + staticConstructorStart(TypeDefinitionIndex 窄宽，见 MetadataDeserialization.cpp:194) + staticConstructorCount(4)
            cursor.U32();
            rgctxStart = (int)cursor.U32();
            rgctxCount = (int)cursor.U32();
            cursor.Index(layout.TypeDefinitionIndex);
            cursor.U32();
        }

        return new MetadataImage(index, name, assembly, typeStart, typeCount)
        {
            CustomAttributeStart = attributeStart,
            CustomAttributeCount = attributeCount,
            RgctxRangesStart = rgctxStart,
            RgctxRangesCount = rgctxCount
        };
    }

    /// <summary>
    /// 逐条读一张表。记录长度必须整除段长度，且（v38 起有条数时）与条数相符——这是唯一能在
    /// 不认版本细节的情况下发现"布局猜错了"的判据，宁可整体拒绝也不产出错位的成员表。
    /// </summary>
    private static bool Read(
        GlobalMetadata metadata,
        string table,
        int entrySize,
        Action<MetadataCursor, int> read,
        out string reason)
    {
        reason = string.Empty;
        if (!metadata.TryGetTable(table, out var found) || found is null)
        {
            return true;
        }

        if (entrySize <= 0 || found.Size < 0)
        {
            reason = $"表 {table} 的记录长度算出来是 {entrySize}。";
            return false;
        }

        var declared = Count(metadata, table);
        var count = found.Size / entrySize;
        if (found.Size % entrySize != 0 || (declared > 0 && declared != count))
        {
            var measuredEntry = declared > 0 && found.Size % declared == 0
                ? $"（实测单条 {found.Size / declared}B vs 预期 {entrySize}B）"
                : string.Empty;
            reason = $"表 {table}：段长 {found.Size} 与记录长 {entrySize} 不整除"
                + (declared > 0 ? $"，或条数 {count} 与目录里的 {declared} 不符" : string.Empty)
                + $"{measuredEntry}，按未知布局处理。";
            return false;
        }

        var data = metadata.GetTableSlice(table);
        for (var index = 0; index < count; index++)
        {
            var cursor = new MetadataCursor(metadata, data, index * entrySize);
            read(cursor, index);
        }

        return true;
    }

    /// <summary>
    /// 字段默认值：il2cpp <c>DeserializeFieldDefaultValue</c> 里
    /// <c>FieldIndex</c> 永远是 4 字节（<c>Read&lt;FieldIndex&gt;</c>），
    /// <c>TypeIndex</c> 按条数收窄，<c>dataIndex</c> 永远是 4 字节。
    /// 不能拿 fields 表推出来的 TypeIndex 宽度去反推 FieldIndex——两列的压缩规则不一样。
    /// </summary>
    private static ImmutableDictionary<int, MetadataDefaultValue> ReadFieldDefaults(
        GlobalMetadata metadata,
        Layout layout)
    {
        var defaultDataCount = Count(metadata, "fieldAndParameterDefaultValueData");
        var dataIndexSize = metadata.Version >= 106
            ? IndexSize(defaultDataCount > 0 ? defaultDataCount : Size(metadata, "fieldAndParameterDefaultValueData"))
            : 4;
        var fieldIndexSize = metadata.Version >= 106 ? layout.FieldIndex : 4;
        var entry = Entry(metadata, "fieldDefaultValues");
        if (entry is int size && metadata.Version < 106 && size - 8 is 1 or 2 or 4)
        {
            return ReadDefaults(metadata, "fieldDefaultValues", 4, size - 8, 4);
        }

        return ReadDefaults(metadata, "fieldDefaultValues", fieldIndexSize, layout.TypeIndex, dataIndexSize);
    }

    /// <summary>
    /// 默认值表：<c>{ 成员下标, 类型下标, 数据偏移 }</c>。v31 起同一个成员可能出现多条，取第一条
    /// （il2cpp 自己也是这么用的）。
    /// </summary>
    private static ImmutableDictionary<int, MetadataDefaultValue> ReadDefaults(
        GlobalMetadata metadata,
        string table,
        int memberIndexSize,
        Layout layout)
    {
        var defaultDataCount = Count(metadata, "fieldAndParameterDefaultValueData");
        var dataIndexSize = metadata.Version >= 106
            ? IndexSize(defaultDataCount > 0 ? defaultDataCount : Size(metadata, "fieldAndParameterDefaultValueData"))
            : 4;
        return ReadDefaults(metadata, table, memberIndexSize, layout.TypeIndex, dataIndexSize);
    }

    private static ImmutableDictionary<int, MetadataDefaultValue> ReadDefaults(
        GlobalMetadata metadata,
        string table,
        int memberIndexSize,
        int typeIndexSize,
        int dataIndexSize)
    {
        var entry = Entry(metadata, table) ?? (memberIndexSize + typeIndexSize + dataIndexSize);
        if (entry != memberIndexSize + typeIndexSize + dataIndexSize)
        {
            var inferredMember = entry - typeIndexSize - dataIndexSize;
            if (inferredMember is 1 or 2 or 4)
            {
                memberIndexSize = inferredMember;
            }
            else if (entry - memberIndexSize - typeIndexSize is int inferredData and (1 or 2 or 4))
            {
                dataIndexSize = inferredData;
            }
        }

        if (!metadata.TryGetTable(table, out var found)
            || found is null
            || memberIndexSize is not (1 or 2 or 4)
            || typeIndexSize is not (1 or 2 or 4)
            || dataIndexSize is not (1 or 2 or 4)
            || found.Size < entry
            || found.Size % entry != 0)
        {
            return ImmutableDictionary<int, MetadataDefaultValue>.Empty;
        }

        var data = metadata.GetTableSlice(table);
        var builder = ImmutableDictionary.CreateBuilder<int, MetadataDefaultValue>();
        for (var index = 0; index < found.Size / entry; index++)
        {
            var cursor = new MetadataCursor(metadata, data, index * entry);
            var member = cursor.Index(memberIndexSize);
            var type = cursor.Index(typeIndexSize);
            var offset = cursor.Index(dataIndexSize);
            // dataIndex == -1 是 il2cpp 的 kDefaultValueIndexNull：显式默认 null。
            // 丢掉这条，可选引用形参就没法按源码省略。
            if (member >= 0)
            {
                builder.TryAdd(member, new MetadataDefaultValue(type, offset));
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 纯下标表（嵌套类型、接口、泛型约束）。这类表读错宽度不会报错，只会静悄悄给出一串错下标：
    /// 嵌套类型会看着像顶层类型，各自单独占一个文件。所以目录里有条数时，用"段长 ÷ 条数"定宽，
    /// 不拿别处推出来的宽度硬套。
    /// </summary>
    private static ImmutableArray<int> ReadIndices(
        GlobalMetadata metadata,
        string table,
        int entrySize)
    {
        if (!metadata.TryGetTable(table, out var found) || found is null || found.Size <= 0)
        {
            return [];
        }

        var width = Entry(metadata, table) is int solved and (1 or 2 or 4) ? solved : entrySize;
        if (width <= 0 || found.Size < width)
        {
            return [];
        }

        var data = metadata.GetTableSlice(table);
        var count = found.Size / width;
        var builder = ImmutableArray.CreateBuilder<int>(count);
        for (var index = 0; index < count; index++)
        {
            var cursor = new MetadataCursor(metadata, data, index * width);
            builder.Add(cursor.Index(width));
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<uint> ReadVTableMethods(GlobalMetadata metadata)
    {
        if (!metadata.TryGetTable("vtableMethods", out var found) || found is null || found.Size < 4 || found.Size % 4 != 0)
        {
            return [];
        }

        var data = metadata.GetTableSlice("vtableMethods").Span;
        var count = found.Size / 4;
        var builder = ImmutableArray.CreateBuilder<uint>(count);
        for (var i = 0; i < count; i++)
        {
            builder.Add(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(data[(i * 4)..]));
        }

        return builder.MoveToImmutable();
    }

    private static ImmutableArray<MetadataInterfaceOffset> ReadInterfaceOffsets(GlobalMetadata metadata, Layout layout)
    {
        if (!metadata.TryGetTable("interfaceOffsets", out var found) || found is null || found.Size <= 0)
        {
            return [];
        }

        var entrySize = Entry(metadata, "interfaceOffsets") ?? (layout.TypeIndex + 4);
        var typeIndexSize = entrySize - 4;
        if (typeIndexSize is not (1 or 2 or 4) || found.Size % entrySize != 0)
        {
            return [];
        }

        var data = metadata.GetTableSlice("interfaceOffsets");
        var count = found.Size / entrySize;
        var builder = ImmutableArray.CreateBuilder<MetadataInterfaceOffset>(count);
        for (var i = 0; i < count; i++)
        {
            var cursor = new MetadataCursor(metadata, data, i * entrySize);
            var typeIndex = cursor.Index(typeIndexSize);
            var offset = cursor.I32();
            builder.Add(new MetadataInterfaceOffset(typeIndex, offset));
        }

        return builder.MoveToImmutable();
    }

    /// <summary>
    /// v106+ (Unity 6000.5+) <c>typeInlineArrays</c> 表：每项为
    /// <c>Il2CppInlineArrayLength { TypeIndex typeIndex; int32_t length; }</c>。
    /// </summary>
    private static ImmutableDictionary<int, int> ReadInlineArrayLengths(GlobalMetadata metadata, Layout layout)
    {
        if (!metadata.TryGetTable("typeInlineArrays", out var found) || found is null || found.Size <= 0)
        {
            return ImmutableDictionary<int, int>.Empty;
        }

        var entrySize = Entry(metadata, "typeInlineArrays") ?? (layout.TypeIndex + 4);
        var typeIndexSize = entrySize - 4;
        if (typeIndexSize is not (1 or 2 or 4) || found.Size % entrySize != 0)
        {
            return ImmutableDictionary<int, int>.Empty;
        }

        var data = metadata.GetTableSlice("typeInlineArrays");
        var count = found.Size / entrySize;
        var builder = ImmutableDictionary.CreateBuilder<int, int>();
        for (var i = 0; i < count; i++)
        {
            var cursor = new MetadataCursor(metadata, data, i * entrySize);
            var typeIndex = cursor.Index(typeIndexSize);
            var length = cursor.I32();
            if (typeIndex >= 0 && length > 0)
            {
                builder[typeIndex] = length;
            }
        }

        return builder.ToImmutable();
    }

    private static int Count(GlobalMetadata metadata, string table) =>
        metadata.TryGetTable(table, out var found)
        && found is { ExtraFields.IsEmpty: false }
            ? found.ExtraFields[0]
            : 0;

    private static int Size(GlobalMetadata metadata, string table) =>
        metadata.TryGetTable(table, out var found) && found is not null ? found.Size : 0;

    /// <summary>一条记录上的顺序读。字段顺序就是磁盘顺序，读错一列后面全错，所以只准顺读。</summary>
    private sealed class MetadataCursor(
        GlobalMetadata metadata,
        ReadOnlyMemory<byte> data,
        int offset)
    {
        private int _position = offset;

        public uint U32()
        {
            var value = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(
                data.Span.Slice(_position, 4));
            _position += 4;
            return value;
        }

        public int I32() => unchecked((int)U32());

        public int U8() => data.Span[_position++];

        public int U16()
        {
            var value = System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(
                data.Span.Slice(_position, 2));
            _position += 2;
            return value;
        }

        public int I16() => unchecked((short)U16());

        /// <summary>
        /// 收窄过的下标：一字节的 0xFF 与两字节的 0xFFFF 都是"没有"（il2cpp 的
        /// <c>kInvalidIndex</c> 在收窄后就是全 1），不能当成 255／65535 去查表。
        /// </summary>
        public int Index(int size)
        {
            switch (size)
            {
                case 1:
                    var single = data.Span[_position];
                    _position += 1;
                    return single == byte.MaxValue ? -1 : single;
                case 2:
                    var pair = U16();
                    return pair == ushort.MaxValue ? -1 : pair;
                default:
                    return I32();
            }
        }

        public string String() => metadata.StringAt(I32()) ?? string.Empty;
    }
}
