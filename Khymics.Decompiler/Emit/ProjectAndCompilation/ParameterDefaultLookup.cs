using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 被调方法每个用户形参有没有默认值。发射时从尾部丢掉与默认值相同的实参，
/// 源码里写的是 <c>HandleGrab(this)</c> 而不是 <c>HandleGrab(this, false)</c>。
/// </summary>
public interface IParameterDefaultLookup
{
    bool TryGetDefaults(
        MethodKey method,
        int argumentCount,
        out ImmutableArray<object?> defaults,
        out ImmutableArray<bool> optional);
}

/// <summary>
/// 被调方法用户形参的名字。out / ref 局部按这个起名：源码里 <c>GetPos(..., out pos)</c>
/// 的局部就叫 <c>pos</c>，不是按类型兜底出来的 <c>vector3</c>。
/// </summary>
public interface IParameterNameLookup
{
    bool TryGetNames(
        MethodKey method,
        int argumentCount,
        out ImmutableArray<string> names);
}

/// <summary>
/// 从 metadata 的 <c>parameterDefaultValues</c> 建表。同一类型、同一名字、同一形参个数
/// 对上多份重载时宁可不省略，避免把该留的实参吃掉。
/// </summary>
public sealed partial class ParameterDefaultLookup : IParameterDefaultLookup, IParameterNameLookup
{
    private readonly Dictionary<LookupKey, Slot[]> _byKey;
    private readonly Dictionary<ScopedLookupKey, Slot[]> _byScopedKey;

    private ParameterDefaultLookup(
        Dictionary<LookupKey, Slot[]> byKey,
        Dictionary<ScopedLookupKey, Slot[]> byScopedKey,
        MetadataMemberModel? model = null,
        MetadataTypeNaming? naming = null)
    {
        _byKey = byKey;
        _byScopedKey = byScopedKey;
        _signatures = model is not null && naming is not null
            ? new Lazy<MethodSignatureIndex>(() => new MethodSignatureIndex(model, naming))
            : null;
    }

    public static ParameterDefaultLookup FromMetadata(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        CustomAttributeCatalog? attributes = null)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(naming);
        var typeAssembly = new Dictionary<int, string>();
        foreach (var image in model.Images)
        {
            var normalized = NormalizeAssembly(image.Name);
            for (var t = image.TypeStart; t < image.TypeStart + image.TypeCount && t < model.Types.Length; t++)
            {
                typeAssembly[t] = normalized;
            }
        }

        var methodArities = new Dictionary<int, int>();
        foreach (var container in model.GenericContainers)
        {
            if (container.IsMethod != 0 && container.OwnerIndex >= 0 && container.TypeArgumentCount > 0)
            {
                methodArities[container.OwnerIndex] = container.TypeArgumentCount;
            }
        }

        var grouped = new Dictionary<LookupKey, List<Slot[]>>();
        var groupedScoped = new Dictionary<ScopedLookupKey, List<Slot[]>>();
        foreach (var method in model.Methods)
        {
            if (method.ParameterCount < 0
                || method.DeclaringTypeIndex < 0
                || method.DeclaringTypeIndex >= model.Types.Length)
            {
                continue;
            }

            var type = model.Types[method.DeclaringTypeIndex];
            var assembly = typeAssembly.GetValueOrDefault(method.DeclaringTypeIndex, string.Empty);
            var genericArity = methodArities.GetValueOrDefault(method.Index, 0);
            var slots = new Slot[method.ParameterCount];
            for (var index = 0; index < method.ParameterCount; index++)
            {
                var parameter = method.ParameterStart + index;
                var hasDefault = naming.TryParameterDefault(parameter, out var value);
                if (!hasDefault
                    && attributes is not null
                    && parameter >= 0
                    && parameter < model.Parameters.Length
                    && model.Parameters[parameter].Token is var paramToken
                    && paramToken != 0)
                {
                    if (attributes.GetParameterDecimalConstant(method.DeclaringTypeIndex, paramToken) is { } dec)
                    {
                        hasDefault = true;
                        value = dec;
                    }
                    else if (attributes.GetParameterDateTimeConstantTicks(method.DeclaringTypeIndex, paramToken) is { } ticks)
                    {
                        hasDefault = true;
                        value = new DateTime(ticks);
                    }
                }

                slots[index] = new Slot(
                    hasDefault,
                    hasDefault ? value : null,
                    ParameterName(model, parameter));
            }

            // 嵌套类型的方法键以外层全名作命名空间（`SanAndreasUnity.UI.OptionsWindow` 里的 `Input`1`），与语义层其余地方的类型键一致；
            // 元数据里它自己的命名空间不是那个。两把键都登记，查形参名 / 默认值时哪种拼法都对得上。
            foreach (var space in NamespacesOf(model, method.DeclaringTypeIndex))
            {
                // 同时按精确泛型定义名（含 `N）和剥除 `N 的简单名登记：精确名区分 Action`1 与 Action`2，避免跨泛型元数撞车；
                // 带程序集与方法泛型元数的精确键（_byScopedKey）确保跨程序集同名类型或 Foo(x) 与 Foo<T>(x) 绝不互相覆盖。
                var exactTypeName = type.Name;
                var simpleTypeName = MetadataTypeNaming.Simple(type.Name);
                void Register(string typeName)
                {
                    var key = new LookupKey(space, typeName, method.Name, method.ParameterCount);
                    if (!grouped.TryGetValue(key, out var overloads))
                    {
                        overloads = [];
                        grouped.Add(key, overloads);
                    }

                    overloads.Add(slots);

                    var scopedKey = new ScopedLookupKey(assembly, space, typeName, method.Name, genericArity, method.ParameterCount);
                    if (!groupedScoped.TryGetValue(scopedKey, out var scopedOverloads))
                    {
                        scopedOverloads = [];
                        groupedScoped.Add(scopedKey, scopedOverloads);
                    }

                    scopedOverloads.Add(slots);
                }

                Register(exactTypeName);
                if (simpleTypeName != exactTypeName)
                {
                    Register(simpleTypeName);
                }
            }
        }

        var unique = new Dictionary<LookupKey, Slot[]>();
        foreach (var (key, overloads) in grouped)
        {
            if (overloads.Count == 1)
            {
                unique[key] = overloads[0];
            }
        }

        var uniqueScoped = new Dictionary<ScopedLookupKey, Slot[]>();
        foreach (var (key, overloads) in groupedScoped)
        {
            if (overloads.Count == 1)
            {
                uniqueScoped[key] = overloads[0];
            }
        }

        return new ParameterDefaultLookup(unique, uniqueScoped, model, naming);
    }

    /// <summary>类型自己的命名空间；嵌套类型再加上外层全名（<c>外层的外层全名.外层名</c>）。</summary>
    private static IEnumerable<string> NamespacesOf(MetadataMemberModel model, int typeIndex)
    {
        var type = model.Types[typeIndex];
        yield return type.Namespace;
        if (model.DeclaringTypes.TryGetValue(typeIndex, out var outer)
            && outer >= 0
            && outer < model.Types.Length
            && NestedFullName(model, outer, 0) is { } nested
            && nested != type.Namespace)
        {
            yield return nested;
        }
    }

    private static string? NestedFullName(MetadataMemberModel model, int typeIndex, int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        var type = model.Types[typeIndex];
        if (model.DeclaringTypes.TryGetValue(typeIndex, out var outer) && outer >= 0 && outer < model.Types.Length)
        {
            return NestedFullName(model, outer, depth + 1) is { } prefix ? $"{prefix}.{type.Name}" : null;
        }

        return string.IsNullOrEmpty(type.Namespace) ? type.Name : $"{type.Namespace}.{type.Name}";
    }

    public bool TryGetDefaults(
        MethodKey method,
        int argumentCount,
        out ImmutableArray<object?> defaults,
        out ImmutableArray<bool> optional)
    {
        defaults = [];
        optional = [];
        var exactType = CompilerGeneratedNames.GenericDefinitionName(method.DeclaringType.Name);
        if (!TryFindSlots(
                method.DeclaringType.Assembly,
                method.DeclaringType.Namespace,
                exactType,
                method.Name,
                method.GenericArity,
                argumentCount,
                out var slots))
        {
            return false;
        }

        defaults = [.. slots.Select(slot => slot.Value)];
        optional = [.. slots.Select(slot => slot.HasValue)];
        return true;
    }

    /// <summary>
    /// 形参名按程序集 + 泛型定义 + 方法泛型元数精确查：优先命中精确键，未指定程序集时再回退全局唯一键。
    /// </summary>
    public bool TryGetNames(
        MethodKey method,
        int argumentCount,
        out ImmutableArray<string> names)
    {
        names = [];
        var exactType = CompilerGeneratedNames.GenericDefinitionName(method.DeclaringType.Name);
        if (!TryFindSlots(
                method.DeclaringType.Assembly,
                method.DeclaringType.Namespace,
                exactType,
                method.Name,
                method.GenericArity,
                argumentCount,
                out var slots))
        {
            return false;
        }

        names = [.. slots.Select(slot => slot.Name)];
        return names.Any(static name => !string.IsNullOrWhiteSpace(name));
    }

    private bool TryFindSlots(
        string assembly,
        string @namespace,
        string exactType,
        string methodName,
        int genericArity,
        int argumentCount,
        out Slot[] slots)
    {
        var normalizedAssembly = NormalizeAssembly(assembly);
        var simpleType = MetadataTypeNaming.Simple(exactType);
        if (!string.IsNullOrEmpty(normalizedAssembly))
        {
            if (_byScopedKey.TryGetValue(
                    new ScopedLookupKey(normalizedAssembly, @namespace, exactType, methodName, genericArity, argumentCount),
                    out slots!)
                && slots.Length == argumentCount)
            {
                return true;
            }

            if (simpleType != exactType
                && _byScopedKey.TryGetValue(
                    new ScopedLookupKey(normalizedAssembly, @namespace, simpleType, methodName, genericArity, argumentCount),
                    out slots!)
                && slots.Length == argumentCount)
            {
                return true;
            }
        }

        if (_byKey.TryGetValue(new LookupKey(@namespace, exactType, methodName, argumentCount), out slots!)
            && slots.Length == argumentCount)
        {
            return true;
        }

        return simpleType != exactType
            && _byKey.TryGetValue(new LookupKey(@namespace, simpleType, methodName, argumentCount), out slots!)
            && slots.Length == argumentCount;
    }

    private static string NormalizeAssembly(string? name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return string.Empty;
        }

        return name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;
    }

    private static string ParameterName(MetadataMemberModel model, int parameter) =>
        parameter >= 0 && parameter < model.Parameters.Length
            ? model.Parameters[parameter].Name ?? string.Empty
            : string.Empty;

    private readonly record struct LookupKey(
        string Namespace,
        string Type,
        string Method,
        int Count);

    private readonly record struct ScopedLookupKey(
        string Assembly,
        string Namespace,
        string Type,
        string Method,
        int GenericArity,
        int Count);

    private readonly record struct Slot(bool HasValue, object? Value, string Name);
}
