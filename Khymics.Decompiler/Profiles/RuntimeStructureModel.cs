using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

/// <summary>
/// libil2cpp 的一个 C 结构体成员：名字、C 类型、字节位移与存储单元的字节数；位域另带单元内的起始位与位宽（小端，低位在前）。
/// </summary>
public sealed record RuntimeStructureMember(
    string Structure,
    string Name,
    string CType,
    long Offset,
    int Size,
    int BitOffset = 0,
    int BitWidth = 0)
{
    public bool IsBitField => BitWidth > 0;

    public bool IsPointer => CType.Contains('*', StringComparison.Ordinal);

    /// <summary>这个成员在它的存储单元里占的位（非位域就是整个单元）。</summary>
    public ulong UnitMask => IsBitField
        ? (BitWidth >= 64 ? ulong.MaxValue : ((1UL << BitWidth) - 1) << BitOffset)
        : Size >= 8 ? ulong.MaxValue : (1UL << (Size * 8)) - 1;
}

/// <summary>一个运行时结构体的全部成员（按位移排好）。</summary>
public sealed class RuntimeStructure
{
    private readonly Dictionary<string, RuntimeStructureMember> _byName;

    internal RuntimeStructure(string name, long size, IReadOnlyList<RuntimeStructureMember> members)
    {
        Name = name;
        Size = size;
        Members = members;
        _byName = new Dictionary<string, RuntimeStructureMember>(StringComparer.Ordinal);
        foreach (var member in members)
        {
            _byName.TryAdd(RuntimeStructureModel.Normalize(member.Name), member);
        }
    }

    public string Name { get; }

    public long Size { get; }

    public IReadOnlyList<RuntimeStructureMember> Members { get; }

    /// <summary>按名字找成员（<c>castClass</c> / <c>cast_class</c> 两种拼写都认）。</summary>
    public RuntimeStructureMember? Member(string name) =>
        _byName.GetValueOrDefault(RuntimeStructureModel.Normalize(name));

    /// <summary>与 <c>[offset, offset + size)</c> 有重叠的成员。</summary>
    public IEnumerable<RuntimeStructureMember> Covering(long offset, int size)
    {
        foreach (var member in Members)
        {
            if (member.Offset < offset + size && offset < member.Offset + member.Size)
            {
                yield return member;
            }
        }
    }

    /// <summary>正好占 <c>[offset, offset + size)</c> 的非位域成员。</summary>
    public RuntimeStructureMember? At(long offset, int size)
    {
        foreach (var member in Members)
        {
            if (!member.IsBitField && member.Offset == offset && member.Size == size)
            {
                return member;
            }
        }

        return null;
    }
}

/// <summary>
/// 运行时结构的声明式模型：画像里每个 libil2cpp 结构体（<c>Il2CppClass</c>、<c>MethodInfo</c>、<c>Il2CppType</c>、<c>FieldInfo</c>……）
/// 的每个成员都在表里，位移来自实测的编译布局，类型与位宽来自头文件声明。
/// 「某个结构的某个位移上是什么」由这张表回答，而不是由哪条规则用到了哪个位移才去补一个属性。
/// </summary>
public sealed class RuntimeStructureModel
{
    private readonly Dictionary<string, RuntimeStructure> _structures = new(StringComparer.Ordinal);

    private RuntimeStructureModel(long pointerSize)
    {
        PointerSize = pointerSize;
    }

    public long PointerSize { get; }

    public IEnumerable<RuntimeStructure> Structures => _structures.Values;

    public RuntimeStructure? Find(string name) => _structures.GetValueOrDefault(Normalize(name));

    public static RuntimeStructureModel? FromProfile(
        SourceProfileBundle? profile,
        long pointerSize = 8,
        TargetDataModel? dataModel = null)
    {
        if (profile is null || profile.CompiledLayouts.Count == 0)
        {
            return null;
        }

        var effectiveDataModel = dataModel
            ?? (pointerSize == 4 ? TargetDataModel.ILP32 : profile.DataModel ?? TargetDataModel.LP64);
        var longSize = effectiveDataModel == TargetDataModel.LP64 ? 8L : 4L;
        var model = new RuntimeStructureModel(pointerSize);
        var declarations = (profile.Layout?.Structs ?? [])
            .Concat(profile.Registration?.Structs ?? [])
            .ToList();
        var declarationsByName = declarations
            .GroupBy(item => Normalize(item.Name), StringComparer.Ordinal)
            .ToDictionary(group => group.Key, group => group.OrderByDescending(item => item.Fields.Count).First(), StringComparer.Ordinal);
        foreach (var declaration in declarations)
        {
            if (CompiledLayoutLookup.Find(profile.CompiledLayouts, declaration.Name) is not { Size: > 0 and <= int.MaxValue } compiled
                || model._structures.ContainsKey(Normalize(declaration.Name)))
            {
                continue;
            }

            model._structures[Normalize(declaration.Name)] = Build(declaration, declarationsByName, compiled, profile, pointerSize, longSize);
        }

        return model._structures.Count == 0 ? null : model;
    }

    private static RuntimeStructure Build(
        CppStructProfile declaration,
        IReadOnlyDictionary<string, CppStructProfile> declarationsByName,
        ClangTypeLayout compiled,
        SourceProfileBundle profile,
        long pointerSize,
        long longSize)
    {
        var allFields = new List<CppFieldProfile>();
        var visitedBases = new HashSet<string>(StringComparer.Ordinal);
        void CollectFields(CppStructProfile current)
        {
            if (!string.IsNullOrWhiteSpace(current.BaseType)
                && visitedBases.Add(Normalize(current.BaseType))
                && declarationsByName.TryGetValue(Normalize(current.BaseType), out var baseDecl))
            {
                CollectFields(baseDecl);
            }

            allFields.AddRange(current.Fields.OrderBy(field => field.Ordinal));
        }

        visitedBases.Add(Normalize(declaration.Name));
        CollectFields(declaration);

        var located = new List<(CppFieldProfile Field, long Offset)>();
        foreach (var field in allFields)
        {
            if (CompiledLayoutLookup.TryOffset(compiled, field.Name, out var offset) && offset <= int.MaxValue)
            {
                located.Add((field, (long)offset));
            }
        }

        var size = (long)compiled.Size;
        var distinct = located.Select(item => item.Offset).Distinct().Order().ToArray();
        long Gap(long offset)
        {
            var next = Array.BinarySearch(distinct, offset) + 1;
            return (next < distinct.Length ? distinct[next] : size) - offset;
        }

        var members = new List<RuntimeStructureMember>();
        for (var index = 0; index < located.Count; index++)
        {
            var (field, offset) = located[index];
            if (field.BitWidth is not { } bits)
            {
                var declared = SizeOf(field, profile, pointerSize, longSize);
                var gap = Gap(offset);
                // 联合体成员共用一个位移：各按自己声明的大小；认不出大小的按到下一个成员的距离。
                var bytes = declared is { } known && known > 0 ? known : gap;
                members.Add(new RuntimeStructureMember(declaration.Name, field.Name, field.Type, offset, (int)Math.Max(1, bytes)));
                continue;
            }

            // 同一位移上连着的一串位域共用一个存储单元：单元内的起始位按声明次序累加（小端，低位在前）。
            var run = new List<CppFieldProfile> { field };
            while (index + 1 < located.Count && located[index + 1].Offset == offset && located[index + 1].Field.BitWidth is not null)
            {
                run.Add(located[++index].Field);
            }

            var totalBits = run.Sum(item => item.BitWidth!.Value);
            var unit = run.Select(item => SizeOf(item, profile, pointerSize, longSize) ?? 0).DefaultIfEmpty(0).Max();
            unit = Math.Max(unit, (totalBits + 7) / 8);
            unit = Math.Min(Math.Max(1, unit), Math.Max(1, Gap(offset)));
            var bit = 0;
            foreach (var item in run)
            {
                members.Add(new RuntimeStructureMember(declaration.Name, item.Name, item.Type, offset, (int)unit, bit, item.BitWidth!.Value));
                bit += item.BitWidth!.Value;
            }
        }

        return new RuntimeStructure(
            declaration.Name,
            size,
            [.. members.OrderBy(member => member.Offset).ThenBy(member => member.BitOffset)]);
    }

    /// <summary>C 类型的字节数（按目标数据模型）：指针、定宽整数、long、画像里量过的结构体；认不出为空（调用方按成员间距推）。</summary>
    private static long? SizeOf(CppFieldProfile field, SourceProfileBundle profile, long pointerSize, long longSize)
    {
        var type = field.Type.Trim();
        long? element = ElementSize(type, profile, pointerSize, longSize);
        if (element is null)
        {
            return null;
        }

        if (field.ArrayExtent is { Length: > 0 } extent)
        {
            var trimmed = extent.Trim().Trim('[', ']').Trim();
            return long.TryParse(trimmed, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var count) && count > 0
                ? element * count
                : null;
        }

        return element;
    }

    private static long? ElementSize(string type, SourceProfileBundle profile, long pointerSize, long longSize)
    {
        if (type.Contains('*', StringComparison.Ordinal))
        {
            return pointerSize;
        }

        var bare = type
            .Replace("const ", string.Empty, StringComparison.Ordinal)
            .Replace("volatile ", string.Empty, StringComparison.Ordinal)
            .Replace("struct ", string.Empty, StringComparison.Ordinal)
            .Trim();
        if (bare.StartsWith("ALIGN_TYPE", StringComparison.Ordinal) && bare.IndexOf(')') is > 0 and var close)
        {
            bare = bare[(close + 1)..].Trim();
        }

        if (bare is "size_t" or "ssize_t" or "ptrdiff_t" or "intptr_t" or "uintptr_t"
            or "il2cpp_array_size_t" or "Il2CppMethodPointer" or "InvokerMethod" or "Il2CppGCHandle"
            || bare.EndsWith("Handle", StringComparison.Ordinal))
        {
            return pointerSize;
        }

        switch (bare)
        {
            case "long" or "unsigned long" or "signed long" or "long int" or "unsigned long int":
                return longSize;
            case "uint64_t" or "int64_t" or "long long" or "unsigned long long" or "double":
                return 8;
            case "uint32_t" or "int32_t" or "unsigned int" or "int" or "float" or "il2cpp_array_lower_bound_t" or "il2cpp_hresult_t"
                or "Il2CppTypeEnum" or "TypeIndex" or "TypeDefinitionIndex" or "MethodIndex" or "GenericContainerIndex"
                or "StringIndex" or "FieldIndex":
                return 4;
            case "uint16_t" or "int16_t" or "unsigned short" or "short" or "Il2CppChar" or "GenericParameterConstraintIndex":
                return 2;
            case "uint8_t" or "int8_t" or "char" or "unsigned char" or "signed char" or "bool":
                return 1;
        }

        return CompiledLayoutLookup.SizeOf(profile.CompiledLayouts, bare) is { } nested ? nested : null;
    }

    internal static string Normalize(string name) =>
        name.Replace("_", string.Empty, StringComparison.Ordinal).ToLowerInvariant();
}
