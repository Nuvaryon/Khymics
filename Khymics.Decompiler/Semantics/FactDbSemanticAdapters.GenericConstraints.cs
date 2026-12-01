using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 正在分析的方法（<see cref="Pipeline.DecompilerPipeline"/> 对每个方法设一次，嵌套分析被调方模板时进出各自恢复）。
/// 类型形参 <c>T</c> 的键里只有名字，要靠它找到 <c>T</c> 是哪个方法 / 类型声明的、带什么约束。
/// </summary>
public static class SemanticMethodContext
{
    private static readonly AsyncLocal<MethodKey?> CurrentContext = new();

    public static MethodKey? Current => CurrentContext.Value;

    public static MethodKey? Enter(MethodKey method)
    {
        var previous = CurrentContext.Value;
        CurrentContext.Value = method;
        return previous;
    }

    public static void Leave(MethodKey? previous) => CurrentContext.Value = previous;
}

public sealed partial class FactDbSemanticAdapters
{
    /// <summary>
    /// 键里只有名字的类型形参（<c>T</c>、<c>TValue</c>）：没有程序集、命名空间与类型实参。
    /// </summary>
    internal static bool IsBareTypeParameter(TypeKey key) =>
        string.IsNullOrEmpty(key.Assembly)
        && string.IsNullOrEmpty(key.Namespace)
        && key.Arguments.IsDefaultOrEmpty
        && key.Name.Length > 0
        && !key.Name.Contains('.', StringComparison.Ordinal)
        && !key.Name.Contains('`', StringComparison.Ordinal);

    /// <summary>
    /// 当前方法（先方法自己的泛型容器，再沿声明类型与外层类型）上类型形参 <paramref name="parameter"/> 的类约束：
    /// 唯一的非接口约束类型（<c>where T : GdprConsentWrapper</c>）。共享实现里对 T 的字段读写与虚调用按这个类的布局与
    /// vtable 编出来——IL 的 <c>ldfld</c> / <c>callvirt</c> 写的就是约束类上的成员，T 的实参只能是它的派生。
    /// 没有当前方法、没有类约束、或有两个以上类约束（说不清）时给 null。
    /// </summary>
    public TypeKey? ConstraintClassOf(TypeKey parameter)
    {
        if (!IsBareTypeParameter(parameter) || SemanticMethodContext.Current is not { } method)
        {
            return null;
        }

        var cacheKey = (method, parameter.Name);
        if (_constraintClasses.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        var found = ConstraintClassUncached(method, parameter.Name);
        _constraintClasses[cacheKey] = found;
        return found;
    }

    private readonly ConcurrentDictionary<(MethodKey Method, string Parameter), TypeKey?> _constraintClasses = new();

    /// <inheritdoc cref="IInstanceFieldLookup.HasValueTypeConstraint"/>
    public bool HasValueTypeConstraint(TypeKey parameter)
    {
        if (!IsBareTypeParameter(parameter) || SemanticMethodContext.Current is not { } method)
        {
            return false;
        }

        if (ResolveScopedParameter(parameter, method) is { HasValueTypeConstraint: true })
        {
            return true;
        }

        return HasValueTypeConstraintTransitive(method, parameter.Name, new HashSet<string>(StringComparer.Ordinal));
    }

    private bool HasValueTypeConstraintTransitive(MethodKey method, string parameterName, HashSet<string> visited)
    {
        if (!visited.Add(parameterName))
        {
            return false;
        }

        foreach (var typeIndex in ConstraintIndices(method, parameterName) ?? [])
        {
            if (ResolveType(typeIndex) is TypeConstraint.ManagedReference { Type: { } key })
            {
                if (key.Namespace == "System" && key.Name is "ValueType" or "Enum" && key.Arguments.IsDefaultOrEmpty)
                {
                    return true;
                }

                if (IsBareTypeParameter(key) && HasValueTypeConstraintTransitive(method, key.Name, visited))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 这个方法看得见的所有类型形参的类约束（方法自己的和声明类型链上的）。共享实现里 <c>T</c> 擦成了 object，
    /// 擦掉的基址上读到的字段只能在这些类上（object 自己没有字段）。
    /// </summary>
    public IReadOnlyList<TypeKey> ClassConstraintsInScope(MethodKey method)
    {
        var found = new List<TypeKey>();
        foreach (var definition in MethodDefinitionsFor(method))
        {
            Add(_facts.GenericConstraints(method: true, definition.Index));
        }

        var owner = MatchUniqueType(method.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(method.DeclaringType);
        for (var depth = 0; owner is not null && depth < 8; depth++)
        {
            Add(_facts.GenericConstraints(method: false, owner.Index));
            owner = owner.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var enclosing)
                ? enclosing.Value
                : null;
        }

        return found;

        void Add(IReadOnlyDictionary<string, ImmutableArray<int>>? parameters)
        {
            foreach (var constraints in parameters?.Values ?? [])
            {
                if (UniqueClass(constraints) is { } unique && !found.Contains(unique))
                {
                    found.Add(unique);
                }
            }
        }
    }

    private TypeKey? ConstraintClassUncached(MethodKey method, string parameter)
    {
        TypeKey? found = null;
        var visited = new HashSet<string>(StringComparer.Ordinal);
        CollectClass(parameter);
        return found;

        void CollectClass(string name)
        {
            if (!visited.Add(name))
            {
                return;
            }

            if (ConstraintIndices(method, name) is not { } constraints)
            {
                return;
            }

            if (UniqueClass(constraints) is { } direct)
            {
                if (IsBareTypeParameter(direct))
                {
                    CollectClass(direct.Name);
                    return;
                }

                if (found is null)
                {
                    found = direct;
                }
                else if (!TypeKey.SameDefinition(found.Value, direct))
                {
                    found = null;
                }

                return;
            }

            foreach (var typeIndex in constraints)
            {
                if (ResolveType(typeIndex) is TypeConstraint.ManagedReference { Type: { } key }
                    && IsBareTypeParameter(key))
                {
                    CollectClass(key.Name);
                }
            }
        }
    }

    /// <summary>
    /// 当前方法作用域里类型形参 <paramref name="parameter"/> 的全部约束类型（含传递约束 <c>where T : U where U : C, I</c>，带防环保护）：
    /// 类约束与接口约束（<c>System.Object</c> / <c>System.ValueType</c> 不算）。
    /// C# 里 T 能隐式转换到它的有效基类及其基类与接口、有效接口集里的接口及其基接口（ECMA-334 §10.2.12「涉及类型形参的隐式转换」）。
    /// </summary>
    public IReadOnlyList<TypeKey> ConstraintTypesOf(TypeKey parameter)
    {
        if (!IsBareTypeParameter(parameter) || SemanticMethodContext.Current is not { } method)
        {
            return [];
        }

        var cacheKey = (method, parameter.Name);
        if (_constraintTypes.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        var found = new List<TypeKey>();
        var visited = new HashSet<string>(StringComparer.Ordinal);
        Collect(parameter.Name);

        void Collect(string name)
        {
            if (!visited.Add(name))
            {
                return;
            }

            foreach (var typeIndex in ConstraintIndices(method, name) ?? [])
            {
                if (ResolveType(typeIndex) is TypeConstraint.ManagedReference { Type: { } key }
                    && !(key.Namespace == "System" && key.Name is "Object" or "ValueType" && key.Arguments.IsDefaultOrEmpty))
                {
                    if (!found.Contains(key))
                    {
                        found.Add(key);
                    }

                    if (IsBareTypeParameter(key))
                    {
                        Collect(key.Name);
                    }
                }
            }
        }

        _constraintTypes[cacheKey] = found;
        return found;
    }

    /// <summary>当前方法作用域里类型形参 <paramref name="parameter"/> 的接口约束集合（含传递约束）。</summary>
    public IReadOnlyList<TypeKey> InterfaceConstraintsOf(TypeKey parameter)
    {
        var all = ConstraintTypesOf(parameter);
        if (all.Count == 0)
        {
            return [];
        }

        var result = new List<TypeKey>();
        foreach (var constraint in all)
        {
            if (!IsBareTypeParameter(constraint) && IsInterface(constraint) is true && !result.Contains(constraint))
            {
                result.Add(constraint);
            }
        }

        return result;
    }

    private readonly ConcurrentDictionary<(MethodKey Method, string Parameter), IReadOnlyList<TypeKey>> _constraintTypes = new();

    /// <summary>
    /// 类型形参的约束表（Il2CppType 下标）：
    /// <ul>
    ///   <li>双泛型方法形参（<c>TM</c>/<c>TM1</c>…）严格只查方法容器；</li>
    ///   <li>位置型形参（<c>T</c>/<c>T1</c>…）若宿主类型自身带泛型参数（双泛型 <c>C&lt;T&gt;.M&lt;U&gt;</c>），
    ///       先查类型容器再回退方法容器，杜绝方法形参 <c>MVAR 0</c> 的约束错盖到类形参 <c>VAR 0</c>；</li>
    ///   <li>真实元数据名（如 <c>U</c>、<c>TKey</c>）按 C# 词法作用域先查方法容器再沿类型链向上找。</li>
    /// </ul>
    /// </summary>
    private ImmutableArray<int>? ConstraintIndices(MethodKey method, string parameter)
    {
        var methodSlot = PositionalMethodTypeParameterName(parameter);
        if (methodSlot is { } mSlot)
        {
            var methodPositional = Metadata.FactDb.PositionalParameterKey(mSlot);
            foreach (var definition in MethodDefinitionsFor(method))
            {
                if (Lookup(_facts.GenericConstraints(method: true, definition.Index), methodPositional) is { } constraints)
                {
                    return constraints;
                }
            }

            return null;
        }

        var positionalSlot = TypeParameterSlot(new TypeKey(string.Empty, string.Empty, parameter));
        var positional = positionalSlot is { } slot
            ? Metadata.FactDb.PositionalParameterKey(slot)
            : null;

        var owner = MatchUniqueType(method.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(method.DeclaringType);
        var isPositionalInGenericType = positional is not null
            && (method.DeclaringType.Arity > 0
                || method.DeclaringType.IsConstructed
                || (owner is not null && TypeHasGenericParameters(owner.Index)));

        if (isPositionalInGenericType)
        {
            // 双泛型 C<T>.M<U> 的 T/T1… 明确属于类型级 VAR，先沿声明类型与外层类型链查，避免被 M<U> 的 #0 遮蔽。
            if (LookupTypeChain(owner, positional) is { } typeConstraints)
            {
                return typeConstraints;
            }

            // 声明类型该位置无约束时，不要串到方法级 MVAR（若类是泛型，T 就是类形参，无约束即返回 null）。
            return null;
        }

        // 单层泛型方法或按真实元数据名查：方法自己的类型形参遮住同名的类型级形参（内层作用域）。
        foreach (var definition in MethodDefinitionsFor(method))
        {
            if (Lookup(_facts.GenericConstraints(method: true, definition.Index), positional) is { } constraints)
            {
                return constraints;
            }
        }

        return LookupTypeChain(owner, positional);

        ImmutableArray<int>? LookupTypeChain(TypeDefinition? start, string? posKey)
        {
            var current = start;
            for (var depth = 0; current is not null && depth < 8; depth++)
            {
                if (Lookup(_facts.GenericConstraints(method: false, current.Index), posKey) is { } constraints)
                {
                    return constraints;
                }

                current = current.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var enclosing)
                    ? enclosing.Value
                    : null;
            }

            return null;
        }

        ImmutableArray<int>? Lookup(IReadOnlyDictionary<string, ImmutableArray<int>>? parameters, string? posKey) =>
            parameters is null
                ? null
                : posKey is not null && parameters.TryGetValue(posKey, out var byPosition)
                    ? byPosition
                    : parameters.TryGetValue(parameter, out var byName)
                        ? byName
                        : null;
    }

    private IEnumerable<MethodDefinition> MethodDefinitionsFor(MethodKey method)
    {
        if ((MatchUniqueType(method.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(method.DeclaringType)) is not { } owner)
        {
            yield break;
        }

        for (var index = owner.Methods.Start; index < owner.Methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var candidate)
                && (method.Token is { } token ? candidate.Value.Token == token : candidate.Value.Name == method.Name))
            {
                yield return candidate.Value;
            }
        }
    }

    /// <summary>约束里唯一的类（接口、<c>System.Object</c>、<c>System.ValueType</c> 不算）。</summary>
    private TypeKey? UniqueClass(ImmutableArray<int> constraints)
    {
        TypeKey? found = null;
        foreach (var typeIndex in constraints)
        {
            if (ResolveType(typeIndex) is not TypeConstraint.ManagedReference { Type: { } key }
                || key.Namespace == "System" && key.Name is "Object" or "ValueType" && key.Arguments.IsDefaultOrEmpty
                || IsInterfaceKey(key))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = key;
        }

        return found;
    }

    private bool IsInterfaceKey(TypeKey key) =>
        (MatchUniqueType(key with { GenericArguments = [] }) ?? MatchUniqueType(key))?.IsInterfaceFlag == true;

    /// <inheritdoc />
    public ScopedGenericParameter? ResolveScopedParameter(TypeKey parameter, MethodKey? scope = null)
    {
        if (!IsBareTypeParameter(parameter))
        {
            return null;
        }

        var method = scope ?? SemanticMethodContext.Current;
        if (method is not { } activeMethod)
        {
            return null;
        }

        var methodSlot = PositionalMethodTypeParameterName(parameter.Name);
        if (methodSlot is { } mSlot)
        {
            foreach (var candidate in MethodParametersOf(activeMethod))
            {
                if (candidate.Position == mSlot)
                {
                    return candidate;
                }
            }

            return null;
        }

        var positionalSlot = TypeParameterSlot(parameter);
        var owner = MatchUniqueType(activeMethod.DeclaringType with { GenericArguments = [] })
            ?? MatchUniqueType(activeMethod.DeclaringType);
        var isPositionalInGenericType = positionalSlot is not null
            && (activeMethod.DeclaringType.Arity > 0
                || activeMethod.DeclaringType.IsConstructed
                || (owner is not null && TypeHasGenericParameters(owner.Index)));

        if (isPositionalInGenericType)
        {
            foreach (var candidate in TypeParametersOf(activeMethod.DeclaringType))
            {
                if (candidate.Position == positionalSlot!.Value)
                {
                    return candidate;
                }
            }

            return null;
        }

        // 先按方法作用域查找（内层遮蔽外层），再沿类型嵌套链查找。
        var methodParams = MethodParametersOf(activeMethod);
        foreach (var candidate in methodParams)
        {
            if (string.Equals(candidate.Name, parameter.Name, StringComparison.Ordinal)
                || (positionalSlot is { } ps && candidate.Position == ps))
            {
                return candidate;
            }
        }

        foreach (var candidate in TypeParametersOf(activeMethod.DeclaringType))
        {
            if (string.Equals(candidate.Name, parameter.Name, StringComparison.Ordinal)
                || (positionalSlot is { } ps && candidate.Position == ps))
            {
                return candidate;
            }
        }

        return null;
    }

    /// <inheritdoc />
    public ImmutableArray<ScopedGenericParameter> TypeParametersOf(TypeKey genericType)
    {
        var owner = MatchUniqueType(genericType with { GenericArguments = [] }) ?? MatchUniqueType(genericType);
        if (owner is null)
        {
            return [];
        }

        var ownerKey = DeclaringTypeKey(owner);
        var matches = new List<ScopedGenericParameter>();
        var seenPositions = new HashSet<int>();
        var current = owner;
        for (var depth = 0; current is not null && depth < 8; depth++)
        {
            var currentKey = DeclaringTypeKey(current);
            foreach (var (globalIndex, info) in _facts.GenericParameters)
            {
                if (info.IsMethod || info.OwnerIndex != current.Index || !seenPositions.Add(info.Position))
                {
                    continue;
                }

                var flags = _facts.TryGetGenericParameterFlags(isMethod: false, current.Index, info.Position, out var rawFlags)
                    ? (GenericParameterConstraintFlags)rawFlags
                    : GenericParameterConstraintFlags.None;
                var constraints = ResolveConstraintKeys(isMethod: false, current.Index, info.Position, info.Name);
                matches.Add(new ScopedGenericParameter(
                    GenericParameterOwnerKind.EnclosingType,
                    info.Position,
                    info.Name,
                    globalIndex,
                    currentKey,
                    OwnerMethod: null,
                    flags,
                    constraints));
            }

            current = current.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var enclosing)
                ? enclosing.Value
                : null;
        }

        if (matches.Count == 0 && _facts.GenericConstraints(method: false, owner.Index) is { Count: > 0 } fallback)
        {
            foreach (var (key, indices) in fallback)
            {
                if (!key.StartsWith('#') || !int.TryParse(key.AsSpan(1), out var pos) || !seenPositions.Add(pos))
                {
                    continue;
                }

                var flags = _facts.TryGetGenericParameterFlags(isMethod: false, owner.Index, pos, out var rawFlags)
                    ? (GenericParameterConstraintFlags)rawFlags
                    : GenericParameterConstraintFlags.None;
                matches.Add(new ScopedGenericParameter(
                    GenericParameterOwnerKind.EnclosingType,
                    pos,
                    pos == 0 ? "T" : $"T{pos}",
                    null,
                    ownerKey,
                    null,
                    flags,
                    ResolveConstraintTypeKeys(indices)));
            }
        }

        return [.. matches.OrderBy(p => p.Position)];
    }

    /// <inheritdoc />
    public ImmutableArray<ScopedGenericParameter> MethodParametersOf(MethodKey method)
    {
        var matches = new List<ScopedGenericParameter>();
        var seenPositions = new HashSet<int>();
        foreach (var definition in MethodDefinitionsFor(method))
        {
            foreach (var (globalIndex, info) in _facts.GenericParameters)
            {
                if (!info.IsMethod || info.OwnerIndex != definition.Index || !seenPositions.Add(info.Position))
                {
                    continue;
                }

                var flags = _facts.TryGetGenericParameterFlags(isMethod: true, definition.Index, info.Position, out var rawFlags)
                    ? (GenericParameterConstraintFlags)rawFlags
                    : GenericParameterConstraintFlags.None;
                var constraints = ResolveConstraintKeys(isMethod: true, definition.Index, info.Position, info.Name);
                matches.Add(new ScopedGenericParameter(
                    GenericParameterOwnerKind.EnclosingMethod,
                    info.Position,
                    info.Name,
                    globalIndex,
                    method.DeclaringType,
                    method,
                    flags,
                    constraints));
            }

            if (matches.Count == 0 && _facts.GenericConstraints(method: true, definition.Index) is { Count: > 0 } fallback)
            {
                foreach (var (key, indices) in fallback)
                {
                    if (!key.StartsWith('#') || !int.TryParse(key.AsSpan(1), out var pos) || !seenPositions.Add(pos))
                    {
                        continue;
                    }

                    var flags = _facts.TryGetGenericParameterFlags(isMethod: true, definition.Index, pos, out var rawFlags)
                        ? (GenericParameterConstraintFlags)rawFlags
                        : GenericParameterConstraintFlags.None;
                    matches.Add(new ScopedGenericParameter(
                        GenericParameterOwnerKind.EnclosingMethod,
                        pos,
                        pos == 0 ? "T" : $"T{pos}",
                        null,
                        method.DeclaringType,
                        method,
                        flags,
                        ResolveConstraintTypeKeys(indices)));
                }
            }
        }

        return [.. matches.OrderBy(p => p.Position)];
    }

    /// <inheritdoc />
    public bool SatisfiesConstraint(ScopedGenericParameter parameter, TypeKey candidateArgument, TypeKey? context = null)
    {
        // 裸类型形参实参：若当前作用域能解析，按传递约束核验；无法解析时放行以避免误杀开放泛型转发。
        if (IsBareTypeParameter(candidateArgument))
        {
            if (ResolveScopedParameter(candidateArgument) is not { } argParam)
            {
                return true;
            }

            if (parameter.HasValueTypeConstraint && !argParam.HasValueTypeConstraint)
            {
                return false;
            }

            if (parameter.HasReferenceTypeConstraint && argParam.HasValueTypeConstraint)
            {
                return false;
            }

            if (parameter.HasDefaultConstructorConstraint
                && !argParam.HasDefaultConstructorConstraint
                && !argParam.HasValueTypeConstraint)
            {
                return false;
            }

            return true;
        }

        var isValueType = IsValueType(candidateArgument, context);
        var isNullableValue = candidateArgument.Namespace == "System"
            && (candidateArgument.Name == "Nullable`1" || candidateArgument.Name == "Nullable");

        // ECMA-334 §15.2.5: where T : struct 要求非可空值类型（排除引用类型与 Nullable<T>）。
        if (parameter.HasValueTypeConstraint)
        {
            if (isNullableValue || isValueType is false)
            {
                return false;
            }
        }

        // ECMA-334 §15.2.5: where T : class 要求引用类型（排除值类型）。
        if (parameter.HasReferenceTypeConstraint && isValueType is true)
        {
            return false;
        }

        // ECMA-334 §15.2.5: where T : new() 要求非抽象、非接口且有公有无参构造器（值类型天然满足）。
        if (parameter.HasDefaultConstructorConstraint && isValueType is false)
        {
            if (IsInterface(candidateArgument) is true)
            {
                return false;
            }

            if (MatchUniqueType(candidateArgument with { GenericArguments = [] }) is { } def)
            {
                if (def.IsAbstract)
                {
                    return false;
                }

                var hasDefaultCtor = false;
                for (var m = def.Methods.Start; m < def.Methods.End; m++)
                {
                    if (_facts.Methods.TryGetValue(m, out var mFact)
                        && mFact.Value.Name == ".ctor"
                        && mFact.Value.IsStatic != true
                        && mFact.Value.Parameters.Count == 0)
                    {
                        hasDefaultCtor = true;
                        break;
                    }
                }

                if (def.Methods.End > def.Methods.Start && !hasDefaultCtor)
                {
                    return false;
                }
            }
        }

        // 检查显式基类与接口约束（跳过 System.ValueType — 已由 struct 标志覆盖；跳过未定型的裸形参约束）。
        foreach (var constraint in parameter.Constraints)
        {
            if (IsBareTypeParameter(constraint))
            {
                continue;
            }

            if (constraint.Namespace == "System" && constraint.Name == "ValueType" && constraint.Arguments.IsDefaultOrEmpty)
            {
                if (isValueType is false)
                {
                    return false;
                }

                continue;
            }

            if (constraint.Namespace == "System" && constraint.Name == "Object" && constraint.Arguments.IsDefaultOrEmpty)
            {
                continue;
            }

            if (IsAssignableTo(candidateArgument, constraint, context) is false)
            {
                return false;
            }
        }

        return true;
    }

    /// <inheritdoc />
    public bool SatisfiesTypeArguments(TypeKey genericType, ImmutableArray<TypeKey> arguments, TypeKey? context = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        var parameters = TypeParametersOf(genericType);
        if (parameters.IsEmpty)
        {
            // 特殊兜底：System.Nullable<T> 的 where T : struct（即使 FactDb 缺泛型标志也能拦截 Nullable<object>）。
            if (genericType.Namespace == "System" && genericType.Name is "Nullable`1" or "Nullable" && arguments.Length == 1)
            {
                var synthetic = new ScopedGenericParameter(
                    GenericParameterOwnerKind.EnclosingType,
                    0,
                    "T",
                    Flags: GenericParameterConstraintFlags.NotNullableValueTypeConstraint);
                return SatisfiesConstraint(synthetic, arguments[0], context);
            }

            return true;
        }

        for (var i = 0; i < parameters.Length && i < arguments.Length; i++)
        {
            if (!SatisfiesConstraint(parameters[i], arguments[i], context))
            {
                return false;
            }
        }

        return true;
    }

    /// <inheritdoc />
    public bool SatisfiesMethodTypeArguments(MethodKey method, ImmutableArray<TypeKey> arguments, TypeKey? context = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        var parameters = MethodParametersOf(method);
        for (var i = 0; i < parameters.Length && i < arguments.Length; i++)
        {
            if (!SatisfiesConstraint(parameters[i], arguments[i], context))
            {
                return false;
            }
        }

        return true;
    }

    private ImmutableArray<TypeKey> ResolveConstraintKeys(bool isMethod, int ownerIndex, int position, string name)
    {
        var map = _facts.GenericConstraints(isMethod, ownerIndex);
        if (map is null)
        {
            return [];
        }

        if (map.TryGetValue(Metadata.FactDb.PositionalParameterKey(position), out var byPos))
        {
            return ResolveConstraintTypeKeys(byPos);
        }

        return map.TryGetValue(name, out var byName)
            ? ResolveConstraintTypeKeys(byName)
            : [];
    }

    private ImmutableArray<TypeKey> ResolveConstraintTypeKeys(ImmutableArray<int> typeIndices)
    {
        if (typeIndices.IsDefaultOrEmpty)
        {
            return [];
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(typeIndices.Length);
        foreach (var index in typeIndices)
        {
            if (ResolveType(index) is TypeConstraint.ManagedReference { Type: { } key }
                && !builder.Contains(key))
            {
                builder.Add(key);
            }
        }

        return builder.ToImmutable();
    }
}
