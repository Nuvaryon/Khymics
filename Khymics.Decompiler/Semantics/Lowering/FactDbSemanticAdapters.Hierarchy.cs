using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 类型层级：一个类型的全部超类型（含自身），按 metadata 求闭包。
/// <list type="bullet">
/// <item>父类链：<c>Il2CppTypeDefinition.parentIndex</c> 指的 Il2CppType（GENERICINST 带实参）；</item>
/// <item>接口：每一环自己声明的接口（<c>interfacesStart</c> / <c>interfaces_count</c>），接口再带出它的父接口；</item>
/// <item>泛型实例上的超类型把定义里的类型形参（<c>T</c>、<c>T1</c>…，按容器内位置）代换成实参
/// （<c>List&lt;string&gt;</c> 实现 <c>IEnumerable&lt;string&gt;</c>）；</item>
/// <item>数组（ECMA-335 II.14.2 / I.8.9.1）：<c>T[]</c> 是 <c>System.Array</c>，实现 <c>IList</c> / <c>ICollection</c> / <c>IEnumerable</c> /
/// <c>ICloneable</c> 与 <c>IList&lt;T&gt;</c> 一族；引用元素的数组按元素协变。</item>
/// </list>
/// 值类型 / 枚举 / 委托都在父类链上（ValueType、Enum、MulticastDelegate → Delegate），不另加规则。说不清（找不到定义、
/// 形参没有实参）就不下结论，交回原来的父类链判断。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    /// <summary>
    /// 晚绑：typedef 下标 → 它自己声明的接口（Il2CppType 下标）。宿主按 metadata 成员表装上
    /// （<see cref="MetadataTypeMembers.Interfaces"/> 段里的 <c>interfaces</c> 表项）。
    /// </summary>
    public Func<int, ImmutableArray<int>>? DeclaredInterfaces { get; set; }

    /// <summary>
    /// 晚绑：typedef 下标 → 是不是枚举（<c>Il2CppTypeDefinition.bitfield</c> 的 enum 位，<see cref="MetadataTypeMembers.IsEnum"/>）。
    /// 宿主按 metadata 成员表装上；没装、查不到时退回「基类是 System.Enum」——基类列在枚举上会连错（g2 里 DOTween 的
    /// <c>Ease</c> 连成了 Int32），共享泛型调用点上的枚举形参就认不出来（<c>SetEase(tween, 24)</c>，CS1503）。
    /// </summary>
    public Func<int, bool?>? EnumFlags { get; set; }

    /// <summary>
    /// 晚绑：typedef 下标 → 是否为 <c>ref struct</c>（<c>IsByRefLike</c>：v29+ 来自 bitfield bit 16，
    /// v24–v27 来自 <c>[System.Runtime.CompilerServices.IsByRefLikeAttribute]</c>）。
    /// </summary>
    public Func<int, bool?>? ByRefLikeFlags { get; set; }

    /// <summary>查询 <paramref name="type"/> 是否为 <c>ref struct</c>（<c>IsByRefLike</c>）。</summary>
    public bool? IsByRefLike(TypeKey type)
    {
        if (MatchUniqueType(type) is { } def && ByRefLikeFlags?.Invoke(def.Index) is { } flag)
        {
            return flag;
        }

        if (type.Namespace == "System"
            && type.Name is "Span`1" or "ReadOnlySpan`1" or "TypedReference" or "RuntimeArgumentHandle" or "ArgIterator")
        {
            return true;
        }

        return IsValueType(type) is false ? false : null;
    }

    /// <summary>查询 <paramref name="type"/> 是否为 C# 12 <c>[InlineArray(N)]</c> 值类型（v106+ bitfield bit 17 / typeInlineArrays 或特性）。</summary>
    public bool? HasInlineArray(TypeKey type)
    {
        if (MatchUniqueType(type) is { } def)
        {
            return def.InlineArrayLength is > 0;
        }

        return IsValueType(type) is false ? false : null;
    }

    private readonly ConcurrentDictionary<TypeKey, ImmutableArray<TypeKey>?> _supertypes = new();

    private static readonly string[] ArrayInterfaces = ["IList", "ICollection", "IEnumerable", "ICloneable", "IStructuralComparable", "IStructuralEquatable"];

    private static readonly string[] GenericArrayInterfaces = ["IList`1", "ICollection`1", "IEnumerable`1", "IReadOnlyList`1", "IReadOnlyCollection`1"];

    /// <summary>
    /// <paramref name="type"/> 能否赋给 <paramref name="target"/>（隐式引用转换）：按超类型闭包回答；
    /// 闭包求不出时为 <see langword="null"/>。
    /// </summary>
    private bool? AssignableByHierarchy(TypeKey type, TypeKey target)
    {
        if (ManagedArrayType.IsArray(type))
        {
            return ArrayAssignable(type, target);
        }

        if (IsSystemObject(target) && IsInterface(type) is true)
        {
            return true;
        }

        if (Supertypes(type) is not { } supertypes)
        {
            return null;
        }

        return supertypes.Any(super => SameOrVariantInstantiation(super, target)) ? true : null;
    }

    /// <summary>
    /// 几个引用类型的最小公共超类型（汇合到同一个变量里的值该按什么类型看）：
    /// 其中有一个本身就是其余各个的超类型，就是它；否则在各自超类型闭包的交集里取极小元
    /// （交集里没有别的元素能赋给它）。<c>Dog</c>、<c>Cat</c> 都派生自 <c>Animal</c> ⇒ <c>Animal</c>。
    /// 极小元不止一个（<c>Animal</c> 与两者都实现的 <c>IPet</c>）时：若调用方给出使用点上界约束 <paramref name="requiredUpperBounds"/>，
    /// 先过滤出满足全部使用点上界的公共超类型再求极小元（从而精确选出共同接口如 <c>IUseable</c>）；否则取其中唯一的类。
    /// 只剩 <c>object</c>、或某个闭包求不出时返回 <see langword="null"/>，调用方保持原来的退路。
    /// </summary>
    public TypeKey? CommonSupertype(
        IReadOnlyList<TypeKey> types,
        TypeKey? contextDeclaringType = null,
        IReadOnlyList<TypeKey>? requiredUpperBounds = null)
    {
        if (types.Count == 0)
        {
            return null;
        }

        bool SatisfiesUpperBounds(TypeKey item) =>
            requiredUpperBounds is not { Count: > 0 }
            || requiredUpperBounds.All(req =>
                IsSystemObject(req)
                || SameType(item, req)
                || IsAssignableTo(item, req, contextDeclaringType) is true);

        foreach (var candidate in types)
        {
            if (types.All(other => other.Equals(candidate) || IsAssignableTo(other, candidate, contextDeclaringType) is true)
                && SatisfiesUpperBounds(candidate))
            {
                return IsSystemObject(candidate) ? null : candidate;
            }
        }

        List<TypeKey>? shared = null;
        foreach (var type in types)
        {
            if (Supertypes(type) is not { } closure)
            {
                return null;
            }

            shared = shared is null
                ? [.. closure.Where(item => !IsSystemObject(item))]
                : [.. shared.Where(item => closure.Any(other => SameType(other, item)))];
        }

        var candidates = shared!;
        if (requiredUpperBounds is { Count: > 0 })
        {
            var compatible = candidates.Where(SatisfiesUpperBounds).ToList();
            if (compatible.Count > 0)
            {
                candidates = compatible;
            }
        }

        // 极小元：候选交集里没有另一个元素以它为超类型。
        var minimal = candidates
            .Where(item => !candidates.Any(other => !SameType(other, item)
                && Supertypes(other) is { } above
                && above.Any(super => SameType(super, item))))
            .ToList();
        if (minimal.Count == 1)
        {
            return minimal[0];
        }

        var classes = minimal.Where(item => IsInterface(item) is false).ToList();
        return classes.Count == 1 ? classes[0] : null;
    }

    private static bool SameType(TypeKey left, TypeKey right) =>
        SameInstantiation(left, right) && SameInstantiation(right, left);

    private static bool IsSystemObject(TypeKey type) =>
        type.Namespace == "System" && type.Name == "Object" && type.Arguments.IsDefaultOrEmpty;

    /// <summary>
    /// 全部超类型（含自身）。泛型实例按实参代换；找不到定义返回 <see langword="null"/>。
    /// </summary>
    internal ImmutableArray<TypeKey>? Supertypes(TypeKey type) =>
        Supertypes(type, visiting: null);

    private ImmutableArray<TypeKey>? Supertypes(TypeKey type, HashSet<TypeKey>? visiting)
    {
        // 裸类型形参（T / T1 / P / C 等）的约束取决于当前正在分析的方法上下文（SemanticMethodContext.Current），
        // 绝不可写入全局跨方法缓存 `_supertypes`，否则前一个方法的同名形参约束会污染后续所有方法。
        if (IsBareTypeParameter(type) && MatchUniqueType(type) is null)
        {
            return ComputeGenericParameterConstraintSupertypes(type, visiting);
        }

        if (_supertypes.TryGetValue(type, out var cached))
        {
            return cached;
        }

        visiting ??= [];
        if (!visiting.Add(type))
        {
            return null;
        }

        try
        {
            var computed = ComputeSupertypes(type, visiting);
            _supertypes.TryAdd(type, computed);
            return computed;
        }
        finally
        {
            visiting.Remove(type);
        }
    }

    private ImmutableArray<TypeKey>? ComputeGenericParameterConstraintSupertypes(TypeKey type, HashSet<TypeKey>? visiting)
    {
        var constraints = ConstraintTypesOf(type);
        if (constraints.Count == 0)
        {
            return null;
        }

        var collected = new List<TypeKey> { type };
        foreach (var constraintKey in constraints)
        {
            if (!collected.Any(existing => SameInstantiation(existing, constraintKey, requireIdentity: true)))
            {
                collected.Add(constraintKey);
            }

            if (Supertypes(constraintKey, visiting) is { } supers)
            {
                foreach (var super in supers)
                {
                    if (!collected.Any(existing => SameInstantiation(existing, super, requireIdentity: true)))
                    {
                        collected.Add(super);
                    }
                }
            }
        }

        return collected.Count > 1 ? [.. collected] : null;
    }

    private ImmutableArray<TypeKey>? ComputeSupertypes(TypeKey type, HashSet<TypeKey> visiting)
    {
        if (IsBareTypeParameter(type) && MatchUniqueType(type) is null)
        {
            // 若当前上下文方法或其声明类型给类型形参（T / TKey 等）声明了泛型约束（where T : Base, IFoo），
            // 从 FactDb.GenericConstraints 加载约束类型并展开超类型闭包，支持泛型体内的隐式转换与虚派发判定。
            return ComputeGenericParameterConstraintSupertypes(type, visiting);
        }

        type = PrintedGenericTypeKeys.Normalize(type);

        // 构造键（如 `Channel<T>`，名里无 `` `1 ``）先按带实参的键查定义，避免 `type.Definition` 丢掉元数后撞到同名非泛型类（静态类 `Channel`）。
        var definition = (type.IsConstructed ? MatchUniqueType(type) : null)
            ?? MatchUniqueType(type.Definition)
            ?? (type.Name.Contains('<', StringComparison.Ordinal) ? TryParsePrintedGenericDefinition(type) : null);
        if (definition is null)
        {
            return null;
        }

        var arguments = type.Arguments;
        var builder = ImmutableArray.CreateBuilder<TypeKey>();
        builder.Add(type);
        if (ParentOf(definition) is { } parent)
        {
            AddClosure(builder, Substitute(parent, arguments), visiting);
        }

        if (DeclaredInterfaces?.Invoke(definition.Index) is { IsDefaultOrEmpty: false } interfaces)
        {
            foreach (var index in interfaces)
            {
                if (TypeKeyForTypeIndex(index) is { } declared)
                {
                    AddClosure(builder, Substitute(declared, arguments), visiting);
                }
            }
        }

        return builder.ToImmutable();
    }

    private void AddClosure(ImmutableArray<TypeKey>.Builder builder, TypeKey super, HashSet<TypeKey> visiting)
    {
        if (Supertypes(super, visiting) is { } closure)
        {
            foreach (var item in closure)
            {
                if (!builder.Any(seen => SameInstantiation(seen, item, requireIdentity: true)))
                {
                    builder.Add(item);
                }
            }
        }
        else if (!builder.Any(seen => SameInstantiation(seen, super, requireIdentity: true)))
        {
            // 找不到定义的超类型（框架里没导出的那一环）至少它自己算。
            builder.Add(super);
        }
    }

    /// <summary>
    /// 父类：Il2CppType 形式的父类（GENERICINST 带实参）优先，没有再用 typedef 下标。
    /// <c>System.Object</c> 没有父类。
    /// </summary>
    private TypeKey? ParentOf(TypeDefinition definition) =>
        definition.ParentTypeSpecIndex is { } spec && TypeKeyForTypeIndex(spec) is { } instantiated
            ? instantiated
            : TypeKeyFor(definition.ParentTypeIndex);

    /// <summary>
    /// 把定义里的类型形参（<see cref="TypeParameterKey"/> 起的 <c>T</c> / <c>T1</c> …，按容器内位置）换成实参。
    /// 实参不够就原样留着。
    /// </summary>
    private static TypeKey Substitute(TypeKey key, ImmutableArray<TypeKey> arguments, int depth = 0)
    {
        if (depth >= 32 || arguments.IsDefaultOrEmpty)
        {
            return key;
        }

        // 数组元素里的类型形参也要代换（如 `class MyList<T> : IEnumerable<T[]>` -> `IEnumerable<int[]>`）。
        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            var element = key with { Name = key.Name[..^suffix.Length] };
            var substitutedElement = Substitute(element, arguments, depth + 1);
            return substitutedElement.Equals(element)
                ? key
                : substitutedElement with { Name = substitutedElement.Name + suffix };
        }

        if (key.Name.EndsWith("*", StringComparison.Ordinal))
        {
            var element = key with { Name = key.Name[..^1] };
            var substitutedElement = Substitute(element, arguments, depth + 1);
            return substitutedElement.Equals(element)
                ? key
                : substitutedElement with { Name = substitutedElement.Name + "*" };
        }

        if (string.IsNullOrEmpty(key.Assembly)
            && key.Namespace.Length == 0
            && TypeParameterPosition(key.Name) is { } position)
        {
            return position < arguments.Length ? arguments[position] : key;
        }

        if (key.Arguments.IsDefaultOrEmpty)
        {
            return key;
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
        foreach (var argument in key.Arguments)
        {
            builder.Add(Substitute(argument, arguments, depth + 1));
        }

        return key with { GenericArguments = builder.MoveToImmutable() };
    }

    private static int? TypeParameterPosition(string name) =>
        name == "T"
            ? 0
            : name.Length > 1 && name[0] == 'T' && int.TryParse(name.AsSpan(1), out var position) && position > 0
                ? position
                : null;

    private enum GenericParameterVariance : byte
    {
        Invariant = 0,
        Covariant = 1,
        Contravariant = 2
    }

    /// <summary>
    /// 判断 <paramref name="candidate"/> 是否按完全相同实参或合法泛型型变（ECMA-335 II.9.5 / C# <c>out</c> 协变与 <c>in</c> 逆变）
    /// 可隐式赋给 <paramref name="target"/>。值类型实参绝不参与型变（<c>IEnumerable&lt;int&gt;</c> 不可赋给 <c>IEnumerable&lt;object&gt;</c>）。
    /// </summary>
    private bool SameOrVariantInstantiation(TypeKey candidate, TypeKey target)
    {
        if (!TypeKey.SameDefinition(candidate, target) && !SameArrayName(candidate, target))
        {
            return false;
        }

        if (target.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (candidate.Arguments.Length != target.Arguments.Length)
        {
            return false;
        }

        for (var index = 0; index < target.Arguments.Length; index++)
        {
            var srcArg = candidate.Arguments[index];
            var dstArg = target.Arguments[index];
            if (SameInstantiation(srcArg, dstArg))
            {
                continue;
            }

            var variance = VarianceOf(target, index);
            if (variance == GenericParameterVariance.Invariant)
            {
                return false;
            }

            // C# / CLR 泛型型变仅适用于已证引用类型实参（值类型与无 class 约束的开放形参 T 均不可参与型变，避免 CS0266）。
            if (IsValueType(srcArg, null) is not false || IsValueType(dstArg, null) is not false)
            {
                return false;
            }

            if (variance == GenericParameterVariance.Covariant)
            {
                if (IsAssignableTo(srcArg, dstArg) is not true)
                {
                    return false;
                }
            }
            else if (variance == GenericParameterVariance.Contravariant)
            {
                if (IsAssignableTo(dstArg, srcArg) is not true)
                {
                    return false;
                }
            }
        }

        return true;
    }

    private GenericParameterVariance VarianceOf(TypeKey genericType, int index)
    {
        var arity = genericType.Arguments.Length;
        if (arity == 0 || index < 0 || index >= arity)
        {
            return GenericParameterVariance.Invariant;
        }

        // 优先直接从 metadata GenericParameter.Flags（ECMA-335 II.23.1.7 VarianceMask = 0x3：1=Covariant/out, 2=Contravariant/in）读取，
        // 覆盖全部用户自定义及第三方泛型接口/委托，不再依赖静态 BCL 白名单。
        var definition = (genericType.IsConstructed ? MatchUniqueType(genericType) : null)
            ?? MatchUniqueType(genericType.Definition)
            ?? (genericType.Name.Contains('<', StringComparison.Ordinal) ? TryParsePrintedGenericDefinition(genericType) : null);
        if (definition is not null
            && _facts.TryGetTypeGenericParameterFlags(definition.Index, index, out var flags))
        {
            return (flags & 0x3) switch
            {
                1 => GenericParameterVariance.Covariant,
                2 => GenericParameterVariance.Contravariant,
                _ => GenericParameterVariance.Invariant
            };
        }

        var name = genericType.Name;
        var tick = name.IndexOf('`');
        var stem = tick >= 0 ? name[..tick] : name;

        if (genericType.Namespace is "System.Collections.Generic")
        {
            return (stem, arity, index) switch
            {
                ("IEnumerable" or "IEnumerator" or "IReadOnlyCollection" or "IReadOnlyList" or "IAsyncEnumerable" or "IAsyncEnumerator", 1, 0)
                    => GenericParameterVariance.Covariant,
                ("IComparer" or "IEqualityComparer", 1, 0)
                    => GenericParameterVariance.Contravariant,
                _ => GenericParameterVariance.Invariant
            };
        }

        if (genericType.Namespace is "System.Linq")
        {
            return (stem, arity, index) switch
            {
                ("IOrderedQueryable" or "IQueryable", 1, 0) => GenericParameterVariance.Covariant,
                ("IGrouping", 2, 0 or 1) => GenericParameterVariance.Covariant,
                _ => GenericParameterVariance.Invariant
            };
        }

        if (genericType.Namespace is "System")
        {
            return stem switch
            {
                "Action" or "Predicate" or "Comparison" or "IComparable" or "IObserver" or "IProgress"
                    => GenericParameterVariance.Contravariant,
                "IObservable" => GenericParameterVariance.Covariant,
                "Func" => index == arity - 1
                    ? GenericParameterVariance.Covariant
                    : GenericParameterVariance.Contravariant,
                "Converter" when arity == 2 => index == 0
                    ? GenericParameterVariance.Contravariant
                    : GenericParameterVariance.Covariant,
                _ => GenericParameterVariance.Invariant
            };
        }

        return GenericParameterVariance.Invariant;
    }

    /// <summary>
    /// 同一个类型：定义相同，实参逐个相同（目标没写实参时只比定义）。
    /// </summary>
    private static bool SameInstantiation(TypeKey candidate, TypeKey target, bool requireIdentity = false)
    {
        if (!TypeKey.SameDefinition(candidate, target) && !SameArrayName(candidate, target))
        {
            return false;
        }

        // 闭包去重必须保留同名但来自不同程序集的接口及实参，开放定义也不能吞掉闭合实例。
        if (requireIdentity && (candidate.Arguments.Length != target.Arguments.Length
            || !TypeKey.SameAssemblyOrCoreLib(candidate.Assembly, target.Assembly)))
        {
            return false;
        }

        if (target.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (candidate.Arguments.Length != target.Arguments.Length)
        {
            return false;
        }

        for (var index = 0; index < target.Arguments.Length; index++)
        {
            if (!SameInstantiation(candidate.Arguments[index], target.Arguments[index], requireIdentity))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameArrayName(TypeKey left, TypeKey right) =>
        ManagedArrayType.IsArray(left)
        && ManagedArrayType.IsArray(right)
        && string.Equals(left.FullName, right.FullName, StringComparison.Ordinal);

    /// <summary>
    /// 数组：<c>System.Array</c> / <c>object</c> 与非泛型数组接口都成立；同维数组按元素（引用元素协变，值元素须相同）；
    /// <c>IList&lt;U&gt;</c> 一族要元素能赋给 U（值元素须相同）。
    /// </summary>
    private bool? ArrayAssignable(TypeKey array, TypeKey target)
    {
        var rank = ManagedArrayType.RankOf(array.Name);
        var element = array with { Name = array.Name[..^ManagedArrayType.RankSuffix(rank).Length] };
        if (target.Namespace is "System" && target.Name is "Object" or "Array" or "ICloneable"
            || target.Namespace is "System.Collections" && ArrayInterfaces.Contains(target.Name) && target.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (ManagedArrayType.IsArray(target))
        {
            if (ManagedArrayType.RankOf(target.Name) != rank)
            {
                return null;
            }

            var targetElement = target with { Name = target.Name[..^ManagedArrayType.RankSuffix(rank).Length] };
            return ElementAssignable(element, targetElement);
        }

        if (rank == 1
            && target.Namespace is "System.Collections.Generic"
            && GenericArrayInterfaces.Contains(target.Name)
            && target.Arguments.Length == 1)
        {
            return ElementAssignable(element, target.Arguments[0]);
        }

        return null;
    }

    /// <summary>元素：相同即可；引用元素可以协变（ECMA-335 I.8.7.1 数组协变），值类型元素不行。</summary>
    private bool? ElementAssignable(TypeKey element, TypeKey target)
    {
        if (SameInstantiation(element, target))
        {
            return true;
        }

        if (IsValueType(element, null) is not false)
        {
            return null;
        }

        return target.Namespace is "System" && target.Name is "Object"
            ? true
            : AssignableByHierarchy(element, target);
    }
}
