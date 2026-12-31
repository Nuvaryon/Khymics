using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// 泛型实例方法的入口按 registration 自己列出来，不靠转储。
///
/// <c>MetadataRegistration.genericMethodTable</c> 每项是 <c>{ genericMethodIndex, indices { methodIndex, invokerIndex, adjustorThunkIndex } }</c>：
/// <c>genericMethodIndex</c> 是 <c>methodSpecs</c> 的下标（方法定义 + 类 / 方法的泛型实参表），<c>indices.methodIndex</c> 是
/// <c>CodeRegistration.genericMethodPointers</c> 的下标（libil2cpp <c>GlobalMetadata.cpp</c> 建 genericMethodTable 映射的那段，2020–6000 同一形状）。
/// Il2CppDumper 的 script.json 就是按这张表写出 <c>System.Collections.Generic.List&lt;int&gt;$$Add</c> 这类条目；只有方法表的转储
/// （Unity 6000.0 的 Trench Warfare：五万多条方法、一个泛型实例都没有）缺了它们，调进 <c>GetComponent&lt;T&gt;</c>、<c>Instantiate&lt;T&gt;</c>、
/// 单例 <c>Instance</c> 的调用就全成了 call.unknown。这里照同样的命名合成记录：所有者是带命名空间的泛型定义名加类实参，
/// 实参不带命名空间、基元用关键字、嵌套类型写 <c>Outer.Inner</c>，方法名后接方法实参。转储里已有的地址不重复列。
/// </summary>
public static class GenericMethodPointerCatalog
{
    public static ImmutableArray<ScriptMethodRecord> Synthesize(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        IReadOnlySet<ulong> known,
        GlobalMetadata? metadata = null) =>
        SynthesizeCore(image, facts, naming, knownAddresses: known, knownSites: null, metadata);

    /// <summary>
    /// 按 <c>(Address, Name)</c> 去重合成泛型实例入口：允许与非泛型 CodeGenModule 方法因 LLD ICF 共用同一地址的泛型实例
    /// （如 <c>SqlInt32..ctor(int)</c> 与 <c>Nullable&lt;int&gt;..ctor(int)</c>）同时保留，交由调用点根据隐藏 <c>MethodInfo*</c> 精确消歧。
    /// </summary>
    public static ImmutableArray<ScriptMethodRecord> Synthesize(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        IReadOnlySet<(ulong Address, string Name)> knownSites,
        GlobalMetadata? metadata = null) =>
        SynthesizeCore(image, facts, naming, knownAddresses: null, knownSites: knownSites, metadata);

    private static ImmutableArray<ScriptMethodRecord> SynthesizeCore(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        IReadOnlySet<ulong>? knownAddresses,
        IReadOnlySet<(ulong Address, string Name)>? knownSites,
        GlobalMetadata? metadata)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(naming);
        if (facts.CodeRegistration?.Value.GenericMethodPointers is not { Count: > 0 } pointers
            || facts.MethodSpecs.Count == 0
            || ResolveEntries(image, facts, metadata, pointers.Count) is not { } entries)
        {
            return [];
        }

        var byAddress = new Dictionary<ulong, List<ScriptMethodRecord>>();
        var seen = new HashSet<SynthesizedRecordKey>();
        foreach (var (specIndex, pointerIndex) in entries)
        {
            if (pointerIndex < 0
                || !facts.MethodSpecs.TryGetValue(specIndex, out var spec)
                || !facts.Methods.TryGetValue(spec.Value.MethodDefinitionIndex, out var method)
                || !facts.Types.TryGetValue(method.Value.DeclaringTypeIndex, out var owner))
            {
                continue;
            }

            ulong address;
            try
            {
                address = image.ReadRelocatedPointer(checked(pointers.Address + (ulong)pointerIndex * (ulong)image.PointerSize));
            }
            catch (InvalidDataException)
            {
                continue;
            }

            if (address == 0 || knownAddresses is not null && knownAddresses.Contains(address))
            {
                continue;
            }

            var ownerName = naming.DefinitionName(method.Value.DeclaringTypeIndex, withNamespace: true, withGenerics: false)
                + Arguments(facts, naming, spec.Value.ClassInstIndex);
            var methodName = method.Value.Name + Arguments(facts, naming, spec.Value.MethodInstIndex);
            var fullName = $"{ownerName}$${methodName}";
            if (knownSites is not null && knownSites.Contains((address, fullName)))
            {
                continue;
            }

            var classArguments = InstTypes(facts, spec.Value.ClassInstIndex);
            var methodArguments = InstTypes(facts, spec.Value.MethodInstIndex);
            if (!seen.Add(new SynthesizedRecordKey(address, fullName, method.Value.Index, classArguments, methodArguments)))
            {
                continue;
            }

            var record = new ScriptMethodRecord(
                address,
                fullName,
                string.Empty,
                method.Value.Token,
                owner.Value.AssemblyName)
            {
                MethodDefinitionIndex = method.Value.Index,
                ClassArguments = classArguments,
                MethodArguments = methodArguments,
                SeparatorIndex = ownerName.Length
            };
            if (!byAddress.TryGetValue(address, out var list))
            {
                byAddress[address] = list = [];
            }

            list.Add(record);
        }

        return [.. byAddress.OrderBy(pair => pair.Key).SelectMany(pair => pair.Value)];
    }

    private readonly struct SynthesizedRecordKey(
        ulong address,
        string name,
        int methodDefinitionIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments) : IEquatable<SynthesizedRecordKey>
    {
        private readonly int _hash = ComputeHash(address, name, methodDefinitionIndex, classArguments, methodArguments);

        public ulong Address { get; } = address;
        public string Name { get; } = name;
        public int MethodDefinitionIndex { get; } = methodDefinitionIndex;
        public ImmutableArray<int> ClassArguments { get; } = classArguments;
        public ImmutableArray<int> MethodArguments { get; } = methodArguments;

        public bool Equals(SynthesizedRecordKey other) =>
            Address == other.Address
            && MethodDefinitionIndex == other.MethodDefinitionIndex
            && string.Equals(Name, other.Name, StringComparison.Ordinal)
            && SequenceEquals(ClassArguments, other.ClassArguments)
            && SequenceEquals(MethodArguments, other.MethodArguments);

        public override bool Equals(object? obj) => obj is SynthesizedRecordKey other && Equals(other);

        public override int GetHashCode() => _hash;

        private static bool SequenceEquals(ImmutableArray<int> left, ImmutableArray<int> right)
        {
            var l = left.IsDefault ? ReadOnlySpan<int>.Empty : left.AsSpan();
            var r = right.IsDefault ? ReadOnlySpan<int>.Empty : right.AsSpan();
            return l.SequenceEqual(r);
        }

        private static int ComputeHash(
            ulong address,
            string name,
            int methodDef,
            ImmutableArray<int> classArgs,
            ImmutableArray<int> methodArgs)
        {
            var hc = new HashCode();
            hc.Add(address);
            hc.Add(name, StringComparer.Ordinal);
            hc.Add(methodDef);
            if (!classArgs.IsDefault)
            {
                hc.Add(classArgs.Length);
                foreach (var item in classArgs)
                {
                    hc.Add(item);
                }
            }

            if (!methodArgs.IsDefault)
            {
                hc.Add(methodArgs.Length);
                foreach (var item in methodArgs)
                {
                    hc.Add(item);
                }
            }

            return hc.ToHashCode();
        }
    }

    /// <summary>
    /// 单遍同时完成已有记录的泛型实参回填（<see cref="Annotate"/>）与缺失泛型实例入口的合成（<see cref="Synthesize(IBinaryImage,FactDb,MetadataTypeNaming,IReadOnlySet{ValueTuple{ulong,string}},GlobalMetadata?)"/>），
    /// 避免在大型镜像上对 <c>genericMethodTable</c> 重复扫描与格式化两次。
    /// </summary>
    public static (ImmutableArray<ScriptMethodRecord> AnnotatedRecords, ImmutableArray<ScriptMethodRecord> SynthesizedNewRecords) AnnotateAndSynthesize(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        ImmutableArray<ScriptMethodRecord> records,
        IReadOnlySet<(ulong Address, string Name)> knownSites,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(naming);
        ArgumentNullException.ThrowIfNull(knownSites);

        var allInstances = SynthesizeCore(image, facts, naming, knownAddresses: null, knownSites: null, metadata);
        if (allInstances.IsEmpty)
        {
            return (records, []);
        }

        var uniqueBySite = BuildUniqueSiteMap(allInstances);
        var annotated = ApplyAnnotations(records, uniqueBySite);
        var synthesizedBuilder = ImmutableArray.CreateBuilder<ScriptMethodRecord>();
        foreach (var item in allInstances)
        {
            if (!knownSites.Contains((item.Address, item.Name)))
            {
                synthesizedBuilder.Add(item);
            }
        }

        return (annotated, synthesizedBuilder.ToImmutable());
    }

    /// <summary>
    /// 转储里已有的泛型实例记录补上它是哪个 MethodSpec（方法定义下标、类 / 方法实参的 Il2CppType 下标）。转储只给了名字，
    /// C++ 签名里的形参又常是没代换的 T（<c>System_Nullable_T__o value</c>）：没有实参表就代换不了，<c>AddIfNotNull&lt;int&gt;(…, int? value)</c>
    /// 的形参留成 <c>Nullable&lt;T&gt;</c>，按 16 字节排了两格寄存器。只有方法表的转储里这些实例是合成的，本来就带着实参表——
    /// 完整转储反而少了这份事实。同一地址上按同样的命名规则合成出的名字与转储的名字相同的那一项才认（共享的一份代码对着好几个 MethodSpec）。
    /// </summary>
    public static ImmutableArray<ScriptMethodRecord> Annotate(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        ImmutableArray<ScriptMethodRecord> records,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(naming);
        var allInstances = SynthesizeCore(image, facts, naming, knownAddresses: null, knownSites: null, metadata);
        if (allInstances.IsEmpty)
        {
            return records;
        }

        return ApplyAnnotations(records, BuildUniqueSiteMap(allInstances));
    }

    private static Dictionary<(ulong Address, string Name), ScriptMethodRecord> BuildUniqueSiteMap(
        ImmutableArray<ScriptMethodRecord> allInstances)
    {
        // 若同一地址上多个不同命名空间的同名类型参数（如 UnityEngine.Color 与 System.Drawing.Color）
        // 在去命名空间的 DumperName 上碰撞，仅当分组唯一（或同一 MethodDefinition+实参表完全一致）时才回填，避免静默附错实参索引。
        var map = new Dictionary<(ulong Address, string Name), ScriptMethodRecord>();
        var ambiguous = new HashSet<(ulong Address, string Name)>();
        foreach (var item in allInstances)
        {
            var key = (item.Address, item.Name);
            if (ambiguous.Contains(key))
            {
                continue;
            }

            if (!map.TryGetValue(key, out var first))
            {
                map[key] = item;
                continue;
            }

            if (item.MethodDefinitionIndex != first.MethodDefinitionIndex
                || !item.ClassArguments.SequenceEqual(first.ClassArguments)
                || !item.MethodArguments.SequenceEqual(first.MethodArguments))
            {
                map.Remove(key);
                ambiguous.Add(key);
            }
        }

        return map;
    }

    private static ImmutableArray<ScriptMethodRecord> ApplyAnnotations(
        ImmutableArray<ScriptMethodRecord> records,
        Dictionary<(ulong Address, string Name), ScriptMethodRecord> instances)
    {
        if (instances.Count == 0 || records.IsEmpty)
        {
            return records;
        }

        ImmutableArray<ScriptMethodRecord>.Builder? builder = null;
        for (var index = 0; index < records.Length; index++)
        {
            var record = records[index];
            if (record.MethodDefinitionIndex is null
                && record.Address != 0
                && instances.TryGetValue((record.Address, record.Name), out var instance)
                && (record.Token is null || record.Token == instance.Token))
            {
                builder ??= records.ToBuilder();
                builder[index] = record with
                {
                    MethodDefinitionIndex = instance.MethodDefinitionIndex,
                    ClassArguments = instance.ClassArguments,
                    MethodArguments = instance.MethodArguments
                };
            }
        }

        return builder is null ? records : builder.ToImmutable();
    }

    /// <summary>
    /// 泛型方法定义（metadata 下标）→ 它的引用共享实例入口。实参全是引用类型的实例共用一份代码（IL2CPP 按 System.Object 共享），
    /// 方法体里 T 是不透明的引用。值类型实例是特化体：T 已经是具体的 bool / int，bool 的规范化（<c>&amp; 1</c>、<c>? 1 : 0</c>）
    /// 落在 T 型的值上就成了 ToPointer / FromPointer（sanandreas <c>OptionsWindow.Input&lt;T&gt;.Display</c> 取的是 Input&lt;bool&gt;）；
    /// 完全共享（<c>__Il2CppFullySharedGenericType</c>）的体按不定长的值经地址传 T。导出泛型定义时有这一份就用它。
    /// </summary>
    public static IReadOnlyDictionary<int, ulong> ReferenceSharedEntries(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(naming);
        return SharedEntries(image, facts, argument => IsSharedReference(facts, naming, argument), metadata);
    }

    /// <summary>
    /// 泛型方法定义（metadata 下标）→ 它的完全共享实例入口（实参全是 <c>__Il2CppFullySharedGenericType</c> /
    /// <c>__Il2CppFullySharedGenericStructType</c>）。这一份是编译器给「运行期才知道实参」留的通用实现：T 的每一处用法
    /// （体积、拷贝、装箱、泛型调用）都经 RGCTX 明写出来，反编译出来就是定义本身。没有引用共享体的定义（类型实参里有值类型的，
    /// DOTween <c>TweenerCore&lt;T1, T2, TPlugOptions&gt;</c> 的 TPlugOptions 永远是结构体）取它当方法体，好过随手取一份值特化实例：
    /// 那里 T 已经是具体的结构体，形参类型、寄存器排法、字段布局全是那一个实例的（`new Color(lane0, lane1, …)` 一类半截残留）。
    /// </summary>
    public static IReadOnlyDictionary<int, ulong> FullySharedEntries(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(naming);
        return SharedEntries(image, facts, argument => IsFullySharedPlaceholder(naming, argument), metadata);
    }

    /// <summary>
    /// 混合/部分共享的泛型实例入口（如 <c>Foo&lt;object, __Il2CppFullySharedGenericStructType&gt;</c> 或 <c>Dictionary&lt;int, object&gt;</c>）：
    /// 既无纯引用共享体、也无纯完全共享体时，优先取「全部实参均为引用共享或完全共享占位」的混合完全共享体，
    /// 其次取共享实参数最多的部分共享体，避免直接跌落到随机单一值特化体。
    /// </summary>
    public static IReadOnlyDictionary<int, ulong> PartiallySharedEntries(
        IBinaryImage image,
        FactDb facts,
        MetadataTypeNaming naming,
        GlobalMetadata? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(naming);
        var entriesByDefinition = new Dictionary<int, (int SharedCount, int TotalCount, ulong Address)>();
        if (facts.CodeRegistration?.Value.GenericMethodPointers is not { Count: > 0 } pointers
            || facts.MethodSpecs.Count == 0
            || ResolveEntries(image, facts, metadata, pointers.Count) is not { } entries)
        {
            return new Dictionary<int, ulong>();
        }

        foreach (var (specIndex, pointerIndex) in entries)
        {
            if (pointerIndex < 0
                || !facts.MethodSpecs.TryGetValue(specIndex, out var spec)
                || InstTypes(facts, spec.Value.ClassInstIndex).AddRange(InstTypes(facts, spec.Value.MethodInstIndex)) is not { Length: > 0 } arguments)
            {
                continue;
            }

            var sharedCount = 0;
            foreach (var arg in arguments)
            {
                if (IsSharedReference(facts, naming, arg) || IsFullySharedPlaceholder(naming, arg))
                {
                    sharedCount++;
                }
            }

            if (sharedCount == 0)
            {
                continue;
            }

            var defIndex = spec.Value.MethodDefinitionIndex;
            if (entriesByDefinition.TryGetValue(defIndex, out var current)
                && current.SharedCount >= sharedCount)
            {
                continue;
            }

            try
            {
                if (image.ReadRelocatedPointer(checked(pointers.Address + (ulong)pointerIndex * (ulong)image.PointerSize)) is var address and not 0)
                {
                    entriesByDefinition[defIndex] = (sharedCount, arguments.Length, address);
                }
            }
            catch (InvalidDataException)
            {
            }
        }

        return entriesByDefinition.ToDictionary(pair => pair.Key, pair => pair.Value.Address);
    }

    /// <summary>实参全都满足 <paramref name="shared"/> 的第一份有代码的实例，按方法定义记。</summary>
    private static IReadOnlyDictionary<int, ulong> SharedEntries(
        IBinaryImage image,
        FactDb facts,
        Func<int, bool> shared,
        GlobalMetadata? metadata)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(facts);
        var entriesByDefinition = new Dictionary<int, ulong>();
        if (facts.CodeRegistration?.Value.GenericMethodPointers is not { Count: > 0 } pointers
            || facts.MethodSpecs.Count == 0
            || ResolveEntries(image, facts, metadata, pointers.Count) is not { } entries)
        {
            return entriesByDefinition;
        }

        foreach (var (specIndex, pointerIndex) in entries)
        {
            if (pointerIndex < 0
                || !facts.MethodSpecs.TryGetValue(specIndex, out var spec)
                || entriesByDefinition.ContainsKey(spec.Value.MethodDefinitionIndex)
                || InstTypes(facts, spec.Value.ClassInstIndex).AddRange(InstTypes(facts, spec.Value.MethodInstIndex)) is not { Length: > 0 } arguments
                || !arguments.All(shared))
            {
                continue;
            }

            try
            {
                if (image.ReadRelocatedPointer(checked(pointers.Address + (ulong)pointerIndex * (ulong)image.PointerSize)) is var address and not 0)
                {
                    entriesByDefinition[spec.Value.MethodDefinitionIndex] = address;
                }
            }
            catch (InvalidDataException)
            {
            }
        }

        return entriesByDefinition;
    }

    /// <summary>完全共享的占位实参：<c>__Il2CppFullySharedGenericType</c>，带 struct 约束的形参是 <c>__Il2CppFullySharedGenericStructType</c>。</summary>
    private static bool IsFullySharedPlaceholder(MetadataTypeNaming naming, int typeIndex) =>
        naming.Node(typeIndex) is { ByRef: false, Kind: Il2CppTypeGraph.Class or Il2CppTypeGraph.ValueType } node
        && DumperName(naming, node) is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName;

    private const int StringKind = 0x0E;
    private const int ObjectKind = 0x1C;

    /// <summary>按引用共享的实参：string、object、数组、类，或类的泛型实例（定义不是值类型）。完全共享的占位实参不算。</summary>
    private static bool IsSharedReference(FactDb facts, MetadataTypeNaming naming, int typeIndex) =>
        naming.Node(typeIndex) is { ByRef: false } node
        && node.Kind switch
        {
            StringKind or ObjectKind or Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array => true,
            Il2CppTypeGraph.Class => DumperName(naming, node) is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName),
            Il2CppTypeGraph.GenericInstance => node.TypeDefinitionIndex is { } generic
                && facts.Types.TryGetValue(generic, out var definition)
                && definition.Value.IsValueTypeFlag == false,
            _ => false
        };

    private static List<(int Spec, int Pointer)>? ResolveEntries(
        IBinaryImage image,
        FactDb facts,
        GlobalMetadata? metadata,
        ulong pointerCount)
    {
        if (facts.MetadataRegistration?.Value.GenericMethodTable is { Count: > 0 } table)
        {
            return ReadEntries(image, table, facts.MethodSpecs.Count, pointerCount);
        }

        return metadata is { Version: >= 108 }
            ? ReadEntriesFromMetadata(metadata, facts.MethodSpecs.Count, pointerCount)
            : null;
    }

    /// <summary>
    /// Unity 6000.6（metadata v108）起 <c>genericMethodTable</c> 移入 <c>global-metadata.dat</c> 的
    /// <c>genericMethodFunctionsDefinitions</c> 与 <c>genericMethodFunctionsDefinitionsWithAdjustor</c> 两张压缩表
    /// （见 libil2cpp <c>GlobalMetadata.cpp</c> 与 <c>MetadataDeserialization.cpp</c>）。
    /// </summary>
    private static List<(int Spec, int Pointer)>? ReadEntriesFromMetadata(
        GlobalMetadata metadata,
        int specCount,
        ulong pointerCount)
    {
        var genericMethodSize = IndexSize(specCount);
        var methodPointerSize = IndexSize((int)Math.Min(pointerCount, int.MaxValue));
        var entries = new List<(int Spec, int Pointer)>();
        var readAny = false;

        if (ReadV108Table(metadata, "genericMethodFunctionsDefinitions", genericMethodSize, methodPointerSize, hasAdjustor: false, specCount, pointerCount, entries) is { } firstOk)
        {
            if (!firstOk)
            {
                return null;
            }

            readAny = true;
        }

        if (ReadV108Table(metadata, "genericMethodFunctionsDefinitionsWithAdjustor", genericMethodSize, methodPointerSize, hasAdjustor: true, specCount, pointerCount, entries) is { } secondOk)
        {
            if (!secondOk)
            {
                return null;
            }

            readAny = true;
        }

        return readAny ? entries : null;

        static bool? ReadV108Table(
            GlobalMetadata md,
            string tableName,
            int specIndexSize,
            int ptrIndexSize,
            bool hasAdjustor,
            int maxSpecs,
            ulong maxPointers,
            List<(int Spec, int Pointer)> output)
        {
            if (!md.TryGetTable(tableName, out var table)
                || table is null
                || table.Size <= 0
                || table.ExtraFields.IsDefaultOrEmpty
                || table.ExtraFields[0] <= 0)
            {
                return null;
            }

            var count = table.ExtraFields[0];
            if (table.Size % count != 0)
            {
                return false;
            }

            var stride = table.Size / count;
            var trailing = stride - specIndexSize - ptrIndexSize;
            // 无 adjustor 尾随 invokerIndex (1/2/4B)；带 adjustor 尾随 invokerIndex (1/2/4B) + adjustorThunkIndex (1/2/4B)。
            var validTrailing = hasAdjustor
                ? trailing is 2 or 3 or 4 or 5 or 6 or 8
                : trailing is 1 or 2 or 4;
            if (!validTrailing || !md.TryGetTableSlice(tableName, out var slice) || slice.Length < count * stride)
            {
                return false;
            }

            var span = slice.Span;
            for (var i = 0; i < count; i++)
            {
                var at = i * stride;
                var spec = ReadIndex(span, at, specIndexSize);
                var pointer = ReadIndex(span, at + specIndexSize, ptrIndexSize);
                if (spec < 0 || spec >= maxSpecs || pointer < -1 || (pointer >= 0 && (ulong)pointer >= maxPointers))
                {
                    return false;
                }

                output.Add((spec, pointer));
            }

            return true;
        }

        static int IndexSize(int count) =>
            count <= byte.MaxValue ? 1 : count <= ushort.MaxValue ? 2 : 4;

        static int ReadIndex(ReadOnlySpan<byte> span, int offset, int size) => size switch
        {
            1 => span[offset] == byte.MaxValue ? -1 : span[offset],
            2 => BinaryPrimitives.ReadUInt16LittleEndian(span[offset..]) is var pair && pair == ushort.MaxValue ? -1 : pair,
            _ => BinaryPrimitives.ReadInt32LittleEndian(span[offset..])
        };
    }

    /// <summary>
    /// 表项：<c>{ int32 genericMethodIndex; int32 methodIndex; int32 invokerIndex; int32 adjustorThunkIndex }</c>，16 字节。
    /// 步长与位移按目标自己验：每一项的 spec 下标都在 methodSpecs 里、指针下标都在 genericMethodPointers 里（-1 是没有代码）才认。
    /// </summary>
    private static List<(int Spec, int Pointer)>? ReadEntries(
        IBinaryImage image,
        RegistrationTable table,
        int specCount,
        ulong pointerCount)
    {
        // 同时支持 Unity 2020/v24-27 (12B: genericMethodIndex+methodIndex+invokerIndex)、
        // Unity 2021.2-2022/6000 (16B: 含 adjustorThunkIndex) 以及 64 位对齐变体 (24B)。
        foreach (var (stride, pointerOffset) in new[] { (16, 4), (12, 4), (24, 8) })
        {
            if (table.Count > (ulong)(int.MaxValue / stride))
            {
                return null;
            }

            ReadOnlyMemory<byte> bytes;
            try
            {
                bytes = image.ReadBytes(table.Address, checked((int)table.Count * stride));
            }
            catch (InvalidDataException)
            {
                continue;
            }

            var span = bytes.Span;
            var entries = new List<(int Spec, int Pointer)>((int)table.Count);
            var valid = true;
            for (var index = 0; index < (int)table.Count && valid; index++)
            {
                var spec = image.IsLittleEndian
                    ? BinaryPrimitives.ReadInt32LittleEndian(span[(index * stride)..])
                    : BinaryPrimitives.ReadInt32BigEndian(span[(index * stride)..]);
                var pointer = image.IsLittleEndian
                    ? BinaryPrimitives.ReadInt32LittleEndian(span[(index * stride + pointerOffset)..])
                    : BinaryPrimitives.ReadInt32BigEndian(span[(index * stride + pointerOffset)..]);
                valid = spec >= 0 && spec < specCount && pointer >= -1 && (pointer < 0 || (ulong)pointer < pointerCount);
                entries.Add((spec, pointer));
            }

            if (valid)
            {
                return entries;
            }
        }

        return null;
    }

    private static ImmutableArray<int> InstTypes(FactDb facts, int instIndex) =>
        instIndex >= 0 && facts.GenericInsts.TryGetValue(instIndex, out var inst)
            ? inst.Value.TypeIndices
            : [];

    private static string Arguments(FactDb facts, MetadataTypeNaming naming, int instIndex) =>
        InstTypes(facts, instIndex) is { Length: > 0 } types
            ? "<" + string.Join(", ", types.Select(type => naming.Node(type) is { } node ? DumperName(naming, node) : "object")) + ">"
            : string.Empty;

    /// <summary>Il2CppDumper 写实参的方式：不带命名空间、基元用关键字、嵌套类型 <c>Outer.Inner</c>、泛型实例 <c>Name&lt;实参&gt;</c>。</summary>
    internal static string DumperName(MetadataTypeNaming naming, Il2CppTypeNode node)
    {
        switch (node.Kind)
        {
            case Il2CppTypeGraph.SzArray when node.Element is { } element:
                return DumperName(naming, element) + "[]";
            case Il2CppTypeGraph.Array when node.Element is { } element:
                return DumperName(naming, element) + "[" + new string(',', Math.Max(node.ArrayRank, 1) - 1) + "]";
            case Il2CppTypeGraph.Ptr when node.Element is { } element:
                return DumperName(naming, element) + "*";
            case Il2CppTypeGraph.Class or Il2CppTypeGraph.ValueType when node.TypeDefinitionIndex is { } definition:
                var rendered = naming.Render(node);
                return rendered == naming.DefinitionName(definition, withNamespace: true, withGenerics: true)
                    ? naming.DefinitionName(definition, withNamespace: false, withGenerics: false)
                    : rendered;
            case Il2CppTypeGraph.GenericInstance when node.TypeDefinitionIndex is { } generic:
                return naming.DefinitionName(generic, withNamespace: false, withGenerics: false)
                    + "<" + string.Join(", ", node.Arguments.Select(argument => DumperName(naming, argument))) + ">";
            default:
                return naming.Render(node);
        }
    }
}
