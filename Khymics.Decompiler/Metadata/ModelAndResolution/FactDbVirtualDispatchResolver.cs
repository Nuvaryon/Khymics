using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 用 <see cref="FactDb"/> 把「接口全名 + interface slot」解析成方法事实。
///
/// IL2CPP 的接口方法 slot 就是方法在该接口 <c>methods</c> 表里的声明顺序（0,1,2…），
/// 与 dump.cs 的 <c>Slot:</c> 注释一致；因此定位方式是「接口类型的方法范围起点 + slot」。
/// 全名可能在多个程序集里撞名，撞名就诚实放弃（返回 null），绝不猜一个。
/// </summary>
public sealed class FactDbVirtualDispatchResolver : IVirtualDispatchResolver, INamedMethodResolver
{
    private readonly FactDb _facts;
    private readonly ILookup<string, TypeDefinition> _typesByFullName;
    private readonly ILookup<string, TypeDefinition> _typesByName;
    private readonly ILookup<int, MethodDefinition> _methodsBySlot;
    private readonly Func<int, TypeConstraint>? _typeFromIndex;
    private readonly Func<int, ImmutableArray<int>, ImmutableArray<int>, TypeConstraint>? _instantiatedTypeFromIndex;
    private Dictionary<ulong, DispatchMethodInfo>? _methodsByAddress;

    public FactDbVirtualDispatchResolver(
        FactDb facts,
        InterfaceDispatchFacts? dispatchLayout = null,
        Func<int, TypeConstraint>? typeFromIndex = null,
        DelegateInvokeFacts? delegateLayout = null,
        IInstanceFieldLookup? instanceFields = null,
        Func<int, ImmutableArray<int>, ImmutableArray<int>, TypeConstraint>? instantiatedTypeFromIndex = null)
    {
        _facts = facts ?? throw new ArgumentNullException(nameof(facts));
        var types = facts.Types.Values.Select(fact => fact.Value).ToArray();
        _typesByFullName = types.ToLookup(NestedName, StringComparer.Ordinal);
        _typesByName = types.ToLookup(type => type.Name, StringComparer.Ordinal);
        _methodsBySlot = facts.Methods.Values
            .Select(fact => fact.Value)
            .Where(method => method.Slot is not null && method.IsStatic != true)
            .ToLookup(method => (int)method.Slot!.Value);
        DispatchLayout = dispatchLayout;
        DelegateLayout = delegateLayout;
        InstanceFields = instanceFields;
        _typeFromIndex = typeFromIndex;
        _instantiatedTypeFromIndex = instantiatedTypeFromIndex;
    }

    public InterfaceDispatchFacts? DispatchLayout { get; }

    public DelegateInvokeFacts? DelegateLayout { get; }

    public IInstanceFieldLookup? InstanceFields { get; }

    public DispatchMethodInfo? ResolveInterfaceMethod(string interfaceFullName, int slot) =>
        ResolveInterfaceMethod(interfaceFullName, slot, null);

    public DispatchMethodInfo? ResolveInterfaceMethod(TypeKey interfaceType, int slot)
    {
        if (slot < 0)
        {
            return null;
        }

        var candidates = TypesFor(interfaceType);
        if (candidates.Length == 0 || candidates.Any(type => type.IsInterfaceFlag != true))
        {
            return null;
        }

        var interfaceArgs = ResolveTypeArgumentIndices(interfaceType);
        return candidates.Length == 1
            ? InfoAtInterfaceSlot(candidates[0], slot, interfaceArgs)
            : AgreeInterfaceSlot(candidates, slot, interfaceArgs);
    }

    public DispatchMethodInfo? ResolveInterfaceMethodOnType(
        TypeKey receiverType,
        TypeKey interfaceType,
        int interfaceSlot)
    {
        if (interfaceSlot < 0)
        {
            return null;
        }

        if (!_facts.InterfaceOffsetPairs.IsDefaultOrEmpty)
        {
            var receiverCandidates = TypesFor(receiverType);
            var interfaceCandidates = TypesFor(interfaceType)
                .Where(type => type.IsInterfaceFlag == true)
                .ToArray();
            if (receiverCandidates.Length == 1 && interfaceCandidates.Length == 1)
            {
                var receiver = receiverCandidates[0];
                var iface = interfaceCandidates[0];
                var receiverArgs = ResolveTypeArgumentIndices(receiverType);
                var normalizedIface = NormalizeInterfaceTypeKey(interfaceType);
                var interfaceArgs = ResolveTypeArgumentIndices(normalizedIface);
                if (TryFindInterfaceVTableOffset(receiver, iface, receiverArgs, normalizedIface.Arguments, interfaceArgs) is { } vtableOffset)
                {
                    var vtableSlot = checked(vtableOffset + interfaceSlot);
                    if (TryResolveFromVTableTable(receiver, vtableSlot, receiverArgs, ownOnly: false) is { } vtableResolved)
                    {
                        return vtableResolved;
                    }

                    if (ResolveAlongBaseChain(receiver, vtableSlot, receiverArgs) is { } chainResolved)
                    {
                        return chainResolved;
                    }
                }
            }
        }

        return ResolveInterfaceMethod(interfaceType, interfaceSlot);
    }

    private int? TryFindInterfaceVTableOffset(
        TypeDefinition receiver,
        TypeDefinition iface,
        ImmutableArray<int> receiverArgs,
        ImmutableArray<TypeKey> expectedInterfaceArgKeys,
        ImmutableArray<int> interfaceArgs)
    {
        var pairs = _facts.InterfaceOffsetPairs;
        if (pairs.IsDefaultOrEmpty)
        {
            return null;
        }

        var seen = new HashSet<int>();
        var classArguments = receiverArgs;
        for (var type = receiver; type is not null && seen.Add(type.Index); type = NextBaseType(type, classArguments, out classArguments))
        {
            if (type.InterfaceOffsets.Count <= 0 || type.InterfaceOffsets.Start < 0)
            {
                continue;
            }

            var end = Math.Min(pairs.Length, type.InterfaceOffsets.Start + type.InterfaceOffsets.Count);
            for (var index = type.InterfaceOffsets.Start; index < end; index++)
            {
                var pair = pairs[index];
                if (!_facts.TypeModels.TryGetValue(pair.InterfaceTypeIndex, out var ifaceModelFact))
                {
                    continue;
                }

                var model = ifaceModelFact.Value;
                var defIndex = model.TypeDefinitionIndex ?? model.GenericDefinitionIndex;
                if (defIndex != iface.Index)
                {
                    continue;
                }

                if (!expectedInterfaceArgKeys.IsDefaultOrEmpty)
                {
                    if (model.Kind != 0x15
                        || model.GenericArgumentTypeIndices.IsDefaultOrEmpty
                        || model.GenericArgumentTypeIndices.Length != expectedInterfaceArgKeys.Length)
                    {
                        continue;
                    }

                    var allMatch = true;
                    for (var argIndex = 0; argIndex < expectedInterfaceArgKeys.Length; argIndex++)
                    {
                        if (!TypeModelMatchesKey(
                            model.GenericArgumentTypeIndices[argIndex],
                            expectedInterfaceArgKeys[argIndex],
                            classArguments,
                            depth: 0))
                        {
                            allMatch = false;
                            break;
                        }
                    }

                    if (!allMatch)
                    {
                        continue;
                    }
                }
                else if (!interfaceArgs.IsDefaultOrEmpty && model.Kind == 0x15 && !model.GenericArgumentTypeIndices.IsDefaultOrEmpty)
                {
                    var instantiatedArgs = SubstituteInterfaceArguments(model.GenericArgumentTypeIndices, classArguments);
                    if (!instantiatedArgs.SequenceEqual(interfaceArgs))
                    {
                        continue;
                    }
                }

                return pair.Offset;
            }
        }

        return null;
    }

    private bool TypeModelMatchesKey(
        int typeModelIndex,
        TypeKey expectedKey,
        ImmutableArray<int> classArguments,
        int depth)
    {
        if (depth > 8
            || !_facts.TypeModels.TryGetValue(typeModelIndex, out var modelFact)
            || !modelFact.CanRewrite)
        {
            return false;
        }

        var model = modelFact.Value;
        var modifierDepth = 0;
        while (model.Kind is 0x1F or 0x20 && model.ElementTypeIndex is { } innerIndex && modifierDepth++ < 8)
        {
            if (!_facts.TypeModels.TryGetValue(innerIndex, out modelFact) || !modelFact.CanRewrite)
            {
                return false;
            }

            model = modelFact.Value;
        }

        if (model.Kind == 0x13
            && !classArguments.IsDefaultOrEmpty
            && TypeParameterPosition(model) is { } pos
            && pos >= 0
            && pos < classArguments.Length
            && classArguments[pos] != typeModelIndex)
        {
            return TypeModelMatchesKey(classArguments[pos], expectedKey, ImmutableArray<int>.Empty, depth + 1);
        }

        expectedKey = NormalizeInterfaceTypeKey(expectedKey);
        if (TryStripTrailingArray(expectedKey.Name, out var elementName, out var arrayKind, out var arrayRank))
        {
            if (model.ElementTypeIndex is not { } elemModelIndex)
            {
                return false;
            }

            var kindMatches = model.Kind == arrayKind
                ? (arrayKind == 0x1D || model.ArrayRank == arrayRank)
                : (arrayKind == 0x14 && arrayRank == 1 && model.Kind == 0x1D);
            if (!kindMatches)
            {
                return false;
            }

            var elemKey = expectedKey with { Name = elementName };
            return TypeModelMatchesKey(elemModelIndex, elemKey, classArguments, depth + 1);
        }

        if (!expectedKey.Arguments.IsDefaultOrEmpty)
        {
            if (model.Kind != 0x15
                || (model.GenericDefinitionIndex ?? model.TypeDefinitionIndex) is not { } genDefIndex
                || model.GenericArgumentTypeIndices.IsDefaultOrEmpty
                || model.GenericArgumentTypeIndices.Length != expectedKey.Arguments.Length)
            {
                return false;
            }

            var expectedDefs = TypesFor(expectedKey);
            if (!expectedDefs.Any(d => d.Index == genDefIndex))
            {
                return false;
            }

            for (var i = 0; i < expectedKey.Arguments.Length; i++)
            {
                if (!TypeModelMatchesKey(model.GenericArgumentTypeIndices[i], expectedKey.Arguments[i], classArguments, depth + 1))
                {
                    return false;
                }
            }

            return true;
        }

        if (PrimitiveKindForKey(expectedKey) is { } primitiveKind)
        {
            if (model.Kind == primitiveKind)
            {
                return true;
            }

            if (model.Kind is 0x11 or 0x12 && model.TypeDefinitionIndex is { } primDefIndex)
            {
                return TypesFor(expectedKey).Any(d => d.Index == primDefIndex);
            }

            return false;
        }

        if (model.Kind is 0x11 or 0x12 && model.TypeDefinitionIndex is { } defIndex)
        {
            return TypesFor(expectedKey).Any(d => d.Index == defIndex);
        }

        return false;
    }

    private ImmutableArray<int> SubstituteInterfaceArguments(
        ImmutableArray<int> rawArgs,
        ImmutableArray<int> classArguments)
    {
        if (classArguments.IsDefaultOrEmpty || rawArgs.IsDefaultOrEmpty)
        {
            return rawArgs;
        }

        var builder = ImmutableArray.CreateBuilder<int>(rawArgs.Length);
        foreach (var argIndex in rawArgs)
        {
            if (_facts.TypeModels.TryGetValue(argIndex, out var argModel)
                && argModel.Value.Kind == 0x13
                && TypeParameterPosition(argModel.Value) is { } pos
                && pos >= 0
                && pos < classArguments.Length)
            {
                builder.Add(classArguments[pos]);
            }
            else
            {
                builder.Add(argIndex);
            }
        }

        return builder.ToImmutable();
    }

    public DispatchMethodInfo? ResolveInterfaceMethod(
        string interfaceFullName,
        int slot,
        TypeKey? contextDeclaringType) =>
        ResolveInterfaceMethod(interfaceFullName, slot, contextDeclaringType, assembly: null);

    public DispatchMethodInfo? ResolveInterfaceMethod(
        string interfaceFullName,
        int slot,
        TypeKey? contextDeclaringType,
        string? assembly)
    {
        if (string.IsNullOrWhiteSpace(interfaceFullName) || slot < 0)
        {
            return null;
        }

        var candidates = FindInterfaceTypes(interfaceFullName, contextDeclaringType);
        if (!string.IsNullOrWhiteSpace(assembly))
        {
            var filtered = candidates
                .Where(type => SameAssemblyName(type.AssemblyName, assembly))
                .ToArray();
            // 程序集写法对不上（mscorlib / mscorlib.dll）时不要把候选清成空，
            // 交给后面的同槽共识；过滤后仍有多个也走共识。
            if (filtered.Length > 0)
            {
                candidates = filtered;
            }
        }

        if (candidates.Length == 0)
        {
            return null;
        }

        if (candidates.Length == 1)
        {
            return InfoAtInterfaceSlot(candidates[0], slot);
        }

        // 同全名落在多个 image（mscorlib / netstandard 的 IList`1）。
        // 槽上的方法名、形参个数、静态位一致才认，否则不猜。
        return AgreeInterfaceSlot(candidates, slot);
    }

    public DispatchMethodInfo? MethodAt(ulong nativeAddress)
    {
        _methodsByAddress ??= BuildMethodsByAddress();
        return _methodsByAddress.TryGetValue(nativeAddress, out var method) ? method : null;
    }

    private Dictionary<ulong, DispatchMethodInfo> BuildMethodsByAddress()
    {
        var grouped = new Dictionary<ulong, List<MethodDefinition>>();
        foreach (var fact in _facts.Methods.Values)
        {
            if (fact.Value.NativeAddress is not { } address || address == 0)
            {
                continue;
            }

            if (!grouped.TryGetValue(address, out var list))
            {
                list = [];
                grouped[address] = list;
            }

            list.Add(fact.Value);
        }

        var unique = new Dictionary<ulong, DispatchMethodInfo>();
        foreach (var (address, methods) in grouped)
        {
            if (methods.Count != 1
                || !_facts.Types.TryGetValue(methods[0].DeclaringTypeIndex, out var declaring))
            {
                continue;
            }

            unique[address] = BuildInfo(declaring.Value, methods[0]);
        }

        return unique;
    }

    public IReadOnlyList<DispatchMethodInfo> ResolveNamedMethods(string metadataMethodName)
    {
        if (!TryParseUsageName(metadataMethodName, out var assembly, out var fullName, out var methodName))
        {
            return [];
        }

        var types = _typesByFullName[fullName].ToArray();
        if (types.Length == 0)
        {
            // 嵌套类型的命名空间是空的，按名字建的索引里没有 `外层.嵌套` 这把键（usage 写的是 `Cysharp.Threading.Tasks.UniTask.WhenAllPromise`2`）：
            // 按嵌套名找、外层全名对得上的那个。
            types = NestedTypes(fullName);
        }

        if (types.Length == 0 && TypeKeyFromFullName(assembly, fullName) is { } parsedKey)
        {
            // 结构化 TypeKey 归一化（如 `List<int>` -> `List`1`、`Outer<T>.Inner` -> `Outer`1.Inner`），
            // 避免因打印形泛型语法与元数据反引号名不一致而漏解。
            types = TypesFor(parsedKey);
        }

        if (!string.IsNullOrEmpty(assembly))
        {
            types = types
                .Where(type => SameAssemblyName(type.AssemblyName, assembly))
                .ToArray();
        }

        if (types.Length != 1)
        {
            return [];
        }

        var type = types[0];
        var matches = new List<DispatchMethodInfo>();
        for (var slot = 0; slot < type.Methods.Count; slot++)
        {
            var methodIndex = type.Methods.Start + slot;
            if (!_facts.Methods.TryGetValue(methodIndex, out var methodFact)
                || !string.Equals(methodFact.Value.Name, methodName, StringComparison.Ordinal))
            {
                continue;
            }

            var method = methodFact.Value;
            matches.Add(BuildInfo(type, method));
        }

        // 名字带着方法定义 token（RGCTX 槽里的 MethodSpec 指定的就是这一个）：同名重载里只取它。
        if (matches.Count > 1
            && UsageToken(metadataMethodName) is { } token
            && matches.Where(match => match.Method.Token == token).ToList() is [_] exact)
        {
            return exact;
        }

        // 名字带着泛型元数后缀（例如 `::To`3` 或 `::Instantiate`1`）：按元数据泛型参数个数精确过滤，
        // 避免 16 个非泛型重载（如 DOTween.To(DOGetter<Color2>, ...)）与泛型重载（DOTween.To<T1, T2, TPlugOptions>）互相抢位。
        if (matches.Count > 1
            && UsageGenericArity(metadataMethodName) is { } genericArity
            && matches.Where(match => match.Method.GenericArity == genericArity).ToList() is { Count: > 0 } byArity)
        {
            return byArity;
        }

        return matches;
    }

    /// <summary>全名 <c>外层全名.嵌套名</c>（可以嵌好几层）的嵌套类型：嵌套名相同、声明类型一路对得上外层的全名。</summary>
    private TypeDefinition[] NestedTypes(string fullName)
    {
        var dot = fullName.LastIndexOf('.');
        if (dot <= 0)
        {
            return [];
        }

        var outer = fullName[..dot];
        return _typesByName[fullName[(dot + 1)..]]
            .Where(type => type.DeclaringTypeIndex is { } declaring
                && _facts.Types.TryGetValue(declaring, out var parent)
                && (FullName(parent.Value) == outer || parent.Value.DeclaringTypeIndex is not null && NestedName(parent.Value) == outer))
            .ToArray();
    }

    /// <summary>嵌套类型连同外层的全名（<c>Ns.Outer.Inner</c>）。用显式栈+环检测防止畸形嵌套元数据时栈溢出。</summary>
    private string NestedName(TypeDefinition type)
    {
        if (type.DeclaringTypeIndex is null)
        {
            return FullName(type);
        }

        var parts = new List<string>(4);
        var visited = new HashSet<int>();
        var current = type;
        while (visited.Add(current.Index) && parts.Count < 32)
        {
            if (current.DeclaringTypeIndex is { } declaring
                && _facts.Types.TryGetValue(declaring, out var parent)
                && !visited.Contains(parent.Value.Index))
            {
                parts.Add(current.Name);
                current = parent.Value;
                continue;
            }

            parts.Add(FullName(current));
            parts.Reverse();
            return string.Join(".", parts);
        }

        parts.Add(FullName(current));
        parts.Reverse();
        return string.Join(".", parts);
    }

    public IReadOnlyList<DispatchMethodInfo> ResolveSimple(string typeName, string methodName)
    {
        if (string.IsNullOrWhiteSpace(typeName) || string.IsNullOrWhiteSpace(methodName))
        {
            return [];
        }

        var found = new List<DispatchMethodInfo>();
        foreach (var type in _typesByName[typeName])
        {
            for (var slot = 0; slot < type.Methods.Count; slot++)
            {
                var methodIndex = type.Methods.Start + slot;
                if (!_facts.Methods.TryGetValue(methodIndex, out var methodFact)
                    || !string.Equals(methodFact.Value.Name, methodName, StringComparison.Ordinal))
                {
                    continue;
                }

                found.Add(BuildInfo(type, methodFact.Value));
            }
        }

        return found;
    }

    /// <summary>
    /// 接收者静态类型的基类链上这个槽是哪个方法。链上没有这个槽就不解——以前到派生类里找「唯一同槽同名」的实现
    /// （接收者类型定宽了时的猜测，11-19 删掉）。
    /// </summary>
    public DispatchMethodInfo? ResolveVirtualMethod(TypeKey receiverType, int vtableSlot)
    {
        if (vtableSlot is < 0 or >= ushort.MaxValue)
        {
            return null;
        }

        // 类型形参 T 上的虚调用：共享实现按 T 的类约束的 vtable 编（callvirt 写的就是约束类上的方法）。
        if (InstanceFields?.ConstraintClassOf(receiverType) is { } constraint)
        {
            receiverType = constraint;
        }

        // 普通 object、以及丢掉命名空间的 Object：Object 自己的槽（Equals / Finalize / GetHashCode / ToString）在任何
        // vtable 前缀上都成立，再往后的槽不认。2020–6000 的 vtable 前缀都是这样。
        if (IsBareObject(receiverType))
        {
            return ResolveAlongBaseChain(SystemObjectRoot(), vtableSlot);
        }

        var roots = TypesFor(receiverType);
        if (roots.Length == 0)
        {
            return null;
        }

        // 接口类型的接收者（含 mscorlib + netstandard 同时声明的双重接口如 IList<T> / IEnumerable<T> / IDisposable）：
        // 接口方法走 interfaceOffsets，直接按 vtable 槽调的只能是 System.Object 的虚方法（`list.ToString()` 槽 3）。
        // 只要所有候选根均为接口，一律走 SystemObjectRoot，绝不按接口方法表把 slot 3 错解成 IList<T>.Insert。
        if (roots.All(root => root.IsInterfaceFlag == true))
        {
            return ResolveAlongBaseChain(SystemObjectRoot(), vtableSlot);
        }

        var receiverArgs = ResolveTypeArgumentIndices(receiverType);
        if (roots.Length == 1)
        {
            return ResolveAlongBaseChain(roots[0], vtableSlot, receiverArgs);
        }

        // mscorlib 和 netstandard 各有一份 System.Type。槽上的方法名和形参个数
        // 一致才认，避免两份类型定义把虚调用留成 call.indirect。
        DispatchMethodInfo? agreed = null;
        foreach (var root in roots)
        {
            var info = ResolveAlongBaseChain(root, vtableSlot, receiverArgs);
            if (info is null)
            {
                continue;
            }

            if (agreed is not null
                && (!string.Equals(agreed.Name, info.Name, StringComparison.Ordinal)
                    || agreed.ParameterCount != info.ParameterCount))
            {
                return null;
            }

            agreed ??= info;
        }

        return agreed;
    }

    public DispatchMethodInfo? ResolveVirtualMethodAlongChain(TypeKey receiverType, int vtableSlot) =>
        ResolveVirtualMethod(receiverType, vtableSlot);

    /// <inheritdoc cref="IVirtualDispatchResolver.ResolveVirtualMethodOnOwnChain"/>
    public DispatchMethodInfo? ResolveVirtualMethodOnOwnChain(TypeKey receiverType, int vtableSlot)
    {
        if (vtableSlot is < 0 or >= ushort.MaxValue)
        {
            return null;
        }

        if (InstanceFields?.ConstraintClassOf(receiverType) is { } constraint)
        {
            receiverType = constraint;
        }

        return TypesFor(receiverType) is [var root]
            ? ResolveAlongBaseChain(root, vtableSlot, ResolveTypeArgumentIndices(receiverType))
            : null;
    }

    private readonly Lock _lazyIndexGate = new();
    private TypeDefinition? _systemObject;
    private bool _systemObjectResolved;

    private TypeDefinition? SystemObjectRoot()
    {
        if (Volatile.Read(ref _systemObjectResolved))
        {
            return _systemObject;
        }

        lock (_lazyIndexGate)
        {
            if (!_systemObjectResolved)
            {
                var matches = _typesByFullName["System.Object"].ToArray();
                _systemObject = matches.Length == 1
                    ? matches[0]
                    : matches.FirstOrDefault(t =>
                        string.Equals(t.AssemblyName, "mscorlib.dll", StringComparison.OrdinalIgnoreCase)
                        || string.Equals(t.AssemblyName, "System.Private.CoreLib.dll", StringComparison.OrdinalIgnoreCase))
                      ?? matches.FirstOrDefault(t => t.Methods.Count > 0);
                Volatile.Write(ref _systemObjectResolved, true);
            }

            return _systemObject;
        }
    }

    /// <summary>
    /// 从 <paramref name="root"/> 起解析 <paramref name="vtableSlot"/>：
    /// 优先查 <paramref name="root"/> 自己的 <c>vtableMethods[vtableSlot]</c>（精确处理 C# 9 协变返回覆写：
    /// 派生覆写有新 Slot 但 vtable 槽位表里已覆写基类槽号），再沿基类链从近到远查 <c>MethodDefinition.Slot</c> 与基类 vtable 表。
    /// 全程携带并传播 <paramref name="initialClassArguments"/>，保证闭合泛型（如 <c>VolumeParameter&lt;Color&gt;.set_value</c>）的 HFA ABI 准确。
    /// </summary>
    private DispatchMethodInfo? ResolveAlongBaseChain(
        TypeDefinition? root,
        int vtableSlot,
        ImmutableArray<int> initialClassArguments = default)
    {
        if (root is null)
        {
            return null;
        }

        var startArgs = initialClassArguments.IsDefault ? ImmutableArray<int>.Empty : initialClassArguments;

        // 先查 root 自身的 vtableMethods[vtableSlot]（C# 9 协变返回覆写 / 显式实现时，Derived.VTableMethods[baseSlot] 指向 Derived.Override，
        // 若先按 MethodDefinition.Slot 沿基类链找，会被 Base.Method 的旧 Slot 遮蔽）。
        if (TryResolveFromVTableTable(root, vtableSlot, startArgs, ownOnly: true) is { } ownVTable)
        {
            return ownVTable;
        }

        var seen = new HashSet<int>();
        var classArguments = startArgs;
        for (var type = root; type is not null && seen.Add(type.Index); type = NextBaseType(type, classArguments, out classArguments))
        {
            DispatchMethodInfo? found = null;
            for (var offset = 0; offset < type.Methods.Count; offset++)
            {
                var methodIndex = type.Methods.Start + offset;
                if (!_facts.Methods.TryGetValue(methodIndex, out var methodFact)
                    || methodFact.Value.IsStatic == true
                    || methodFact.Value.Slot != vtableSlot)
                {
                    continue;
                }

                if (found is not null)
                {
                    return null;
                }

                found = BuildInfo(type, methodFact.Value, classArguments);
            }

            if (found is not null)
            {
                return found;
            }
        }

        // 基类链上未按 MethodDefinition.Slot 直接命中时，再沿基类链解码 vtableMethods 表。
        return TryResolveFromVTableTable(root, vtableSlot, startArgs, ownOnly: false);
    }

    private DispatchMethodInfo? TryResolveFromVTableTable(
        TypeDefinition root,
        int vtableSlot,
        ImmutableArray<int> initialClassArguments = default,
        bool ownOnly = false)
    {
        var tokens = _facts.VTableMethodTokens;
        if (tokens.IsDefaultOrEmpty)
        {
            return null;
        }

        var startArgs = initialClassArguments.IsDefault ? ImmutableArray<int>.Empty : initialClassArguments;
        // 预先构建沿继承链各祖先的实例化类实参映射，使 VTable 槽指向祖先类方法时仍能保留闭合泛型实参。
        var argsByType = new Dictionary<int, ImmutableArray<int>>();
        {
            var chainSeen = new HashSet<int>();
            var curArgs = startArgs;
            for (var cur = root; cur is not null && chainSeen.Add(cur.Index); cur = NextBaseType(cur, curArgs, out curArgs))
            {
                argsByType[cur.Index] = curArgs;
            }
        }

        var seen = new HashSet<int>();
        var classArguments = startArgs;
        for (var type = root; type is not null && seen.Add(type.Index); type = ownOnly ? null : NextBaseType(type, classArguments, out classArguments))
        {
            if (vtableSlot < 0
                || vtableSlot >= type.VTableMethods.Count
                || type.VTableMethods.Start < 0
                || type.VTableMethods.Start + vtableSlot >= tokens.Length)
            {
                continue;
            }

            var encoded = tokens[type.VTableMethods.Start + vtableSlot];
            if (encoded == 0 || encoded == uint.MaxValue)
            {
                continue;
            }

            if (RgctxBinder.DecodedConstrainedMethod(unchecked((int)encoded), _facts.MetadataVersion) is not var (usage, index))
            {
                continue;
            }

            if (usage == MetadataUsageKind.Method
                && _facts.Methods.TryGetValue(index, out var methodFact)
                && _facts.Types.TryGetValue(methodFact.Value.DeclaringTypeIndex, out var declaringFact))
            {
                var args = argsByType.TryGetValue(declaringFact.Value.Index, out var inheritedArgs)
                    ? inheritedArgs
                    : declaringFact.Value.Index == type.Index
                        ? classArguments
                        : ImmutableArray<int>.Empty;
                return BuildInfo(declaringFact.Value, methodFact.Value, args);
            }

            if (usage == MetadataUsageKind.GenericMethod
                && _facts.MethodSpecs.TryGetValue(index, out var specFact)
                && _facts.Methods.TryGetValue(specFact.Value.MethodDefinitionIndex, out var specMethodFact)
                && _facts.Types.TryGetValue(specMethodFact.Value.DeclaringTypeIndex, out var specDeclaringFact))
            {
                var specClassArgs = specFact.Value.ClassInstIndex >= 0
                    && _facts.GenericInsts.TryGetValue(specFact.Value.ClassInstIndex, out var classInstFact)
                        ? classInstFact.Value.TypeIndices
                        : argsByType.TryGetValue(specDeclaringFact.Value.Index, out var inheritedArgs)
                            ? inheritedArgs
                            : ImmutableArray<int>.Empty;
                var specMethodArgs = specFact.Value.MethodInstIndex >= 0
                    && _facts.GenericInsts.TryGetValue(specFact.Value.MethodInstIndex, out var methodInstFact)
                        ? methodInstFact.Value.TypeIndices
                        : ImmutableArray<int>.Empty;
                return BuildInfo(specDeclaringFact.Value, specMethodFact.Value, specClassArgs, specMethodArgs);
            }
        }

        return null;
    }

    private ImmutableArray<int> ResolveTypeArgumentIndices(TypeKey key)
    {
        var normalized = NormalizeInterfaceTypeKey(key);
        if (normalized.Arguments.IsDefaultOrEmpty)
        {
            return ImmutableArray<int>.Empty;
        }

        var builder = ImmutableArray.CreateBuilder<int>(normalized.Arguments.Length);
        foreach (var argument in normalized.Arguments)
        {
            if (FindTypeModelIndexForKey(argument) is not { } typeIndex)
            {
                return ImmutableArray<int>.Empty;
            }

            builder.Add(typeIndex);
        }

        return builder.MoveToImmutable();
    }

    private Dictionary<int, int>? _typeModelByDefIndex;
    private Dictionary<byte, int>? _typeModelByPrimitiveKind;
    private Dictionary<(byte Kind, int ElementTypeIndex, int Rank), int>? _typeModelByArray;
    private Dictionary<int, List<int>>? _typeModelByGeneric;

    private int? FindTypeModelIndexForKey(TypeKey key, int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        key = NormalizeInterfaceTypeKey(key);
        EnsureTypeModelIndexes();

        if (TryStripTrailingArray(key.Name, out var elementName, out var arrayKind, out var arrayRank))
        {
            var elementKey = key with { Name = elementName };
            if (FindTypeModelIndexForKey(elementKey, depth + 1) is not { } elementIndex)
            {
                return null;
            }

            if (_typeModelByArray!.TryGetValue((arrayKind, elementIndex, arrayRank), out var arrayModelIndex))
            {
                return arrayModelIndex;
            }

            if (arrayKind == 0x14 && arrayRank == 1 && _typeModelByArray.TryGetValue((0x1D, elementIndex, 0), out var szModelIndex))
            {
                return szModelIndex;
            }

            return null;
        }

        if (key.IsConstructed)
        {
            var genericDefs = TypesFor(key);
            if (genericDefs.Length != 1
                || !_typeModelByGeneric!.TryGetValue(genericDefs[0].Index, out var candidates))
            {
                return null;
            }

            var resolvedArgs = ImmutableArray.CreateBuilder<int>(key.Arguments.Length);
            foreach (var arg in key.Arguments)
            {
                if (FindTypeModelIndexForKey(arg, depth + 1) is not { } argIndex)
                {
                    return null;
                }

                resolvedArgs.Add(argIndex);
            }

            var expectedArgs = resolvedArgs.MoveToImmutable();
            foreach (var candidateIndex in candidates)
            {
                if (_facts.TypeModels.TryGetValue(candidateIndex, out var modelFact)
                    && modelFact.Value.GenericArgumentTypeIndices.AsSpan().SequenceEqual(expectedArgs.AsSpan()))
                {
                    return candidateIndex;
                }
            }

            return null;
        }

        if (PrimitiveKindForKey(key) is { } pk && _typeModelByPrimitiveKind!.TryGetValue(pk, out var pIndex))
        {
            return pIndex;
        }

        var matches = TypesFor(key);
        if (matches.Length != 1)
        {
            return null;
        }

        return _typeModelByDefIndex!.TryGetValue(matches[0].Index, out var defModelIndex)
            ? defModelIndex
            : null;
    }

    private static byte? PrimitiveKindForKey(TypeKey key)
    {
        if (key.Namespace == "System")
        {
            return key.Name switch
            {
                "Boolean" => (byte?)0x02,
                "Char" => (byte?)0x03,
                "SByte" => (byte?)0x04,
                "Byte" => (byte?)0x05,
                "Int16" => (byte?)0x06,
                "UInt16" => (byte?)0x07,
                "Int32" => (byte?)0x08,
                "UInt32" => (byte?)0x09,
                "Int64" => (byte?)0x0A,
                "UInt64" => (byte?)0x0B,
                "Single" => (byte?)0x0C,
                "Double" => (byte?)0x0D,
                "String" => (byte?)0x0E,
                "IntPtr" => (byte?)0x18,
                "UIntPtr" => (byte?)0x19,
                "Object" => (byte?)0x1C,
                _ => null
            };
        }

        if (string.IsNullOrEmpty(key.Namespace))
        {
            return key.Name switch
            {
                "bool" => (byte?)0x02,
                "char" => (byte?)0x03,
                "sbyte" => (byte?)0x04,
                "byte" => (byte?)0x05,
                "short" => (byte?)0x06,
                "ushort" => (byte?)0x07,
                "int" => (byte?)0x08,
                "uint" => (byte?)0x09,
                "long" => (byte?)0x0A,
                "ulong" => (byte?)0x0B,
                "float" => (byte?)0x0C,
                "double" => (byte?)0x0D,
                "string" => (byte?)0x0E,
                "nint" => (byte?)0x18,
                "nuint" => (byte?)0x19,
                "object" => (byte?)0x1C,
                _ => null
            };
        }

        return null;
    }

    internal static TypeKey NormalizeInterfaceTypeKey(TypeKey key) =>
        NormalizeInterfaceTypeKey(key, depth: 0);

    private static TypeKey NormalizeInterfaceTypeKey(TypeKey key, int depth)
    {
        if (depth > 8 || key.IsConstructed)
        {
            return key;
        }

        if (key.Name.EndsWith('?') && key.Name.Length > 1)
        {
            var inner = NormalizeInterfaceTypeKey(key with { Name = key.Name[..^1].TrimEnd() }, depth + 1);
            if (string.IsNullOrEmpty(inner.Namespace) && PrimitiveSystemTypeName(inner.Name) is { } sysName)
            {
                inner = new TypeKey("System.Private.CoreLib", "System", sysName);
            }

            return new TypeKey(string.Empty, "System", "Nullable`1", [inner]);
        }

        if (TryStripTrailingArray(key.Name, out var elemName, out _, out _))
        {
            var suffix = key.Name[elemName.Length..];
            var unnormalizedElem = key with { Name = elemName };
            var normalizedElem = NormalizeInterfaceTypeKey(unnormalizedElem, depth + 1);
            return normalizedElem == unnormalizedElem
                ? key
                : normalizedElem with { Name = normalizedElem.Name + suffix };
        }

        if (!TrySplitTrailingPrintedArguments(key.Name, out var head, out var argumentText))
        {
            return key;
        }

        var arguments = ImmutableArray.CreateBuilder<TypeKey>();
        foreach (var part in SplitTopLevelPrintedArguments(argumentText))
        {
            if (ParsePrintedArgumentTypeKey(part.Trim(), depth + 1) is not { } argument)
            {
                return key;
            }

            arguments.Add(argument);
        }

        return arguments.Count > 0
            ? new TypeKey(key.Assembly, key.Namespace, head, arguments.ToImmutable())
            : key;
    }

    private static TypeKey? ParsePrintedArgumentTypeKey(string printed, int depth)
    {
        if (depth > 8 || printed.Length == 0)
        {
            return null;
        }

        if (printed.EndsWith('?') && printed.Length > 1)
        {
            return ParsePrintedArgumentTypeKey(printed[..^1].TrimEnd(), depth + 1) is { } inner
                ? new TypeKey(string.Empty, "System", "Nullable`1", [inner])
                : null;
        }

        if (TryStripTrailingArray(printed, out var elementPrinted, out _, out _))
        {
            var suffix = printed[elementPrinted.Length..];
            return ParsePrintedArgumentTypeKey(elementPrinted.TrimEnd(), depth + 1) is { } elemKey
                ? elemKey with { Name = elemKey.Name + suffix }
                : null;
        }

        if (PrimitiveSystemTypeName(printed) is { } primitiveName)
        {
            return new TypeKey("System.Private.CoreLib", "System", primitiveName);
        }

        if (TrySplitTrailingPrintedArguments(printed, out var head, out var argumentText))
        {
            var arguments = ImmutableArray.CreateBuilder<TypeKey>();
            foreach (var part in SplitTopLevelPrintedArguments(argumentText))
            {
                if (ParsePrintedArgumentTypeKey(part.Trim(), depth + 1) is not { } argument)
                {
                    return null;
                }

                arguments.Add(argument);
            }

            if (arguments.Count == 0)
            {
                return null;
            }

            var dot = LastTopLevelDot(head);
            var ns = dot >= 0 ? head[..dot] : string.Empty;
            var name = dot >= 0 ? head[(dot + 1)..] : head;
            return new TypeKey(string.Empty, ns, name, arguments.ToImmutable());
        }

        var plainDot = LastTopLevelDot(printed);
        return new TypeKey(
            string.Empty,
            plainDot >= 0 ? printed[..plainDot] : string.Empty,
            plainDot >= 0 ? printed[(plainDot + 1)..] : printed);
    }

    private static string? PrimitiveSystemTypeName(string printed) => printed switch
    {
        "object" or "Object" => "Object",
        "string" or "String" => "String",
        "bool" or "Boolean" => "Boolean",
        "byte" or "Byte" => "Byte",
        "sbyte" or "SByte" => "SByte",
        "char" or "Char" => "Char",
        "short" or "Int16" => "Int16",
        "ushort" or "UInt16" => "UInt16",
        "int" or "Int32" => "Int32",
        "uint" or "UInt32" => "UInt32",
        "long" or "Int64" => "Int64",
        "ulong" or "UInt64" => "UInt64",
        "float" or "Single" => "Single",
        "double" or "Double" => "Double",
        "nint" or "IntPtr" => "IntPtr",
        "nuint" or "UIntPtr" => "UIntPtr",
        _ => null
    };

    private static bool TrySplitTrailingPrintedArguments(string name, out string head, out string arguments)
    {
        head = string.Empty;
        arguments = string.Empty;
        if (name.Length < 3 || name[^1] != '>')
        {
            return false;
        }

        var depth = 0;
        var bracketDepth = 0;
        for (var index = name.Length - 1; index >= 0; index--)
        {
            var ch = name[index];
            if (ch == ']')
            {
                bracketDepth++;
                continue;
            }

            if (ch == '[')
            {
                if (bracketDepth > 0)
                {
                    bracketDepth--;
                }

                continue;
            }

            if (bracketDepth > 0)
            {
                continue;
            }

            if (ch == '>')
            {
                depth++;
                continue;
            }

            if (ch != '<')
            {
                continue;
            }

            depth--;
            if (depth != 0)
            {
                continue;
            }

            head = name[..index];
            arguments = name[(index + 1)..^1];
            return head.Length > 0 && arguments.Length > 0;
        }

        return false;
    }

    private static IEnumerable<string> SplitTopLevelPrintedArguments(string text)
    {
        var depth = 0;
        var bracketDepth = 0;
        var start = 0;
        for (var index = 0; index < text.Length; index++)
        {
            switch (text[index])
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    if (depth > 0)
                    {
                        depth--;
                    }
                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    if (bracketDepth > 0)
                    {
                        bracketDepth--;
                    }
                    break;
                case ',' when depth == 0 && bracketDepth == 0:
                    yield return text[start..index];
                    start = index + 1;
                    break;
            }
        }

        yield return text[start..];
    }

    private static bool TryStripTrailingArray(string name, out string elementName, out byte arrayKind, out int rank)
    {
        elementName = string.Empty;
        arrayKind = 0;
        rank = 0;
        if (string.IsNullOrEmpty(name) || !name.EndsWith(']'))
        {
            return false;
        }

        var open = name.LastIndexOf('[');
        if (open <= 0)
        {
            return false;
        }

        var commas = 0;
        var hasWhitespaceOnly = true;
        for (var i = open + 1; i < name.Length - 1; i++)
        {
            if (name[i] == ',')
            {
                commas++;
                hasWhitespaceOnly = false;
                continue;
            }

            if (char.IsWhiteSpace(name[i]))
            {
                continue;
            }

            return false;
        }

        if (commas == 0 && hasWhitespaceOnly)
        {
            elementName = name[..open];
            arrayKind = 0x1D;
            rank = 0;
            return true;
        }

        elementName = name[..open];
        arrayKind = 0x14;
        rank = commas + 1;
        return true;
    }

    private void EnsureTypeModelIndexes()
    {
        if (Volatile.Read(ref _typeModelByDefIndex) is not null)
        {
            return;
        }

        lock (_lazyIndexGate)
        {
            if (_typeModelByDefIndex is not null)
            {
                return;
            }

            var byDef = new Dictionary<int, int>();
            var byPrim = new Dictionary<byte, int>();
            var byArray = new Dictionary<(byte Kind, int ElementTypeIndex, int Rank), int>();
            var byGeneric = new Dictionary<int, List<int>>();
            foreach (var modelFact in _facts.TypeModels.Values)
            {
                if (!modelFact.CanRewrite || modelFact.Value.ByRef)
                {
                    continue;
                }

                var model = modelFact.Value;
                if (model.Kind is 0x11 or 0x12 && model.TypeDefinitionIndex is { } defIndex)
                {
                    byDef.TryAdd(defIndex, model.Index);
                }
                else if (model.Kind is (>= 0x02 and <= 0x0E) or 0x18 or 0x19 or 0x1C)
                {
                    byPrim.TryAdd(model.Kind, model.Index);
                }
                else if (model.Kind is 0x1D or 0x14 && model.ElementTypeIndex is { } elemIndex)
                {
                    var rank = model.Kind == 0x1D ? 0 : model.ArrayRank;
                    byArray.TryAdd((model.Kind, elemIndex, rank), model.Index);
                }
                else if (model.Kind == 0x15 && model.GenericDefinitionIndex is { } genDefIndex)
                {
                    if (!byGeneric.TryGetValue(genDefIndex, out var list))
                    {
                        list = [];
                        byGeneric[genDefIndex] = list;
                    }

                    list.Add(model.Index);
                }
            }

            _typeModelByPrimitiveKind = byPrim;
            _typeModelByArray = byArray;
            _typeModelByGeneric = byGeneric;
            Volatile.Write(ref _typeModelByDefIndex, byDef);
        }
    }

    /// <summary>
    /// 2020–6000：<c>class Foo : Bar&lt;T&gt;</c> 时 DetectParents 对不上 GENERICINST 的
    /// byval，<see cref="TypeDefinition.ParentTypeIndex"/> 是空的。虚方法槽记在泛型定义上
    /// （<c>PostProcessingComponent&lt;T&gt;.Init</c>、<c>VolumeParameter&lt;Color&gt;.set_value</c>），要从
    /// <see cref="TypeDefinition.ParentTypeSpecIndex"/>（<c>parentIndex</c> → types 表）
    /// 走到 <c>Il2CppGenericClass</c> 的定义，并把每一跳的类泛型实参代换并继续沿继承链传播，
    /// 避免在 AAPCS64 下把闭合为值类型/HFA 的形参（如 <c>Color</c>）按未代换的 <c>!0</c> 误当成通用寄存器实参。
    /// </summary>
    private TypeDefinition? NextBaseType(
        TypeDefinition type,
        ImmutableArray<int> currentArguments,
        out ImmutableArray<int> parentArguments)
    {
        parentArguments = ImmutableArray<int>.Empty;
        if (type.ParentTypeIndex is { } parent
            && _facts.Types.TryGetValue(parent, out var typedef))
        {
            return typedef.Value;
        }

        if (TryParentFromTypeSpec(type.ParentTypeSpecIndex, currentArguments, out var fromSpec, out parentArguments)
            || (type.ParentTypeSpecIndex is null
                && type.ParentTypeIndex is { } legacySpec
                && !_facts.Types.ContainsKey(legacySpec)
                && TryParentFromTypeSpec(legacySpec, currentArguments, out fromSpec, out parentArguments)))
        {
            return fromSpec;
        }

        // ECMA-335：所有非接口类都直接或间接继承自 System.Object。
        // 在 IL2CPP 元数据中，直接继承 System.Object 的类（如 List<T>、Dictionary<K,V> 及多数 POCO）的 parentIndex
        // 指向原始编码 IL2CPP_TYPE_OBJECT（不带 TypeDefinitionIndex），因此沿基类链走完仍未访问 System.Object 时
        // 补回 System.Object，使继承自 Object 的 Equals / Finalize / GetHashCode / ToString 槽位得以解析。
        if (type.IsInterfaceFlag != true
            && SystemObjectRoot() is { } systemObject
            && systemObject.Index != type.Index)
        {
            return systemObject;
        }

        return null;
    }

    private TypeDefinition? ResolveParentDefinition(TypeDefinition type) =>
        NextBaseType(type, ImmutableArray<int>.Empty, out _);

    private bool TryParentFromTypeSpec(
        int? spec,
        ImmutableArray<int> currentArguments,
        out TypeDefinition parent,
        out ImmutableArray<int> parentArguments)
    {
        parent = default!;
        parentArguments = ImmutableArray<int>.Empty;
        if (spec is not { } index || !_facts.TypeModels.TryGetValue(index, out var model))
        {
            return false;
        }

        var definition = model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex;
        if (definition is not { } found || !_facts.Types.TryGetValue(found, out var generic))
        {
            return false;
        }

        parent = generic.Value;
        var rawArgs = model.Value.GenericArgumentTypeIndices;
        if (!rawArgs.IsDefaultOrEmpty)
        {
            if (currentArguments.IsDefaultOrEmpty)
            {
                parentArguments = rawArgs;
            }
            else
            {
                var composed = ImmutableArray.CreateBuilder<int>(rawArgs.Length);
                foreach (var argIndex in rawArgs)
                {
                    if (_facts.TypeModels.TryGetValue(argIndex, out var argModel)
                        && argModel.Value.Kind == 0x13
                        && TypeParameterPosition(argModel.Value) is { } pos
                        && pos >= 0
                        && pos < currentArguments.Length)
                    {
                        composed.Add(currentArguments[pos]);
                    }
                    else
                    {
                        composed.Add(argIndex);
                    }
                }

                parentArguments = composed.ToImmutable();
            }
        }

        return true;
    }

    private int? TypeParameterPosition(TypeModel model)
    {
        if (model.GenericParameterIndex is not { } global)
        {
            return 0;
        }

        if (_facts.GenericParameterPositions.TryGetValue(global, out var position))
        {
            return position;
        }

        return global < 16 ? global : null;
    }

    private TypeDefinition? DefinitionFromTypeSpec(int? spec) =>
        TryParentFromTypeSpec(spec, ImmutableArray<int>.Empty, out var parent, out _) ? parent : null;

    /// <summary>
    /// 只带简单名 <c>Object</c>，或就是 <c>System.Object</c>。vtable 前缀上的槽
    /// 可以认；再往派生类猜就不认。
    /// </summary>
    private static bool IsBareObject(TypeKey type) =>
        string.Equals(type.Name, "Object", StringComparison.Ordinal)
        && type.Namespace is "System" or "";

    public bool? IsDeclaredOnBase(MethodKey caller, MethodKey callee)
    {
        if (Owner(caller) is not { } root || Owner(callee) is not { } target) return null;
        if (root.Index == target.Index || target.IsInterfaceFlag == true) return false;
        var seen = new HashSet<int> { root.Index };
        for (var parent = ResolveParentDefinition(root); parent is not null && seen.Add(parent.Index);
             parent = ResolveParentDefinition(parent))
        {
            if (parent.Index == target.Index) return true;
            if (parent.Namespace == "System" && parent.Name == "Object") return false;
        }
        return null;

        TypeDefinition? Owner(MethodKey key)
        {
            // Shared instantiations can spell the same nested type with an
            // escaped name. Assembly and method token survive that change.
            if (key.Token is > 0 && !string.IsNullOrEmpty(key.DeclaringType.Assembly))
            {
                TypeDefinition? owner = null;
                foreach (var definition in _facts.FindMethods(key.Token, key.Name))
                {
                    if (!definition.CanRewrite || !_facts.Types.TryGetValue(definition.Value.DeclaringTypeIndex, out var type)
                        || !type.CanRewrite || string.IsNullOrEmpty(type.Value.AssemblyName)
                        || !SameAssemblyName(type.Value.AssemblyName, key.DeclaringType.Assembly)) continue;
                    if (owner is not null) return null;
                    owner = type.Value;
                }
                if (owner is not null) return owner;
            }
            return TypesFor(key.DeclaringType) is [var match] ? match : null;
        }
    }

    public bool TypeDeclaresInstanceMethod(TypeKey type, string name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        var types = TypesFor(type);
        if (types.Length != 1)
        {
            return false;
        }

        var declaring = types[0];
        for (var offset = 0; offset < declaring.Methods.Count; offset++)
        {
            var methodIndex = declaring.Methods.Start + offset;
            if (_facts.Methods.TryGetValue(methodIndex, out var method)
                && method.CanRewrite
                && method.Value.IsStatic != true
                && string.Equals(method.Value.Name, name, StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    public bool IsVirtualInstanceMethod(TypeKey type, string name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        var types = TypesFor(type);
        if (types.Length != 1)
        {
            return false;
        }

        var declaring = types[0];
        if (declaring.IsInterfaceFlag == true)
        {
            return false;
        }

        for (var offset = 0; offset < declaring.Methods.Count; offset++)
        {
            var methodIndex = declaring.Methods.Start + offset;
            if (_facts.Methods.TryGetValue(methodIndex, out var method)
                && method.CanRewrite
                && method.Value.IsStatic != true
                && method.Value.Slot is not null
                && string.Equals(method.Value.Name, name, StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    private TypeDefinition[] TypesFor(TypeKey key)
    {
        // 嵌套类型（如 Dictionary<string, int>.Enumerator 或 Outer<T>.Inner<U>）：
        // 先按嵌套外层全名精确匹配（把外层 `<...>` 转成对应反引号元数），避免落入 _typesByName["Enumerator"] 与 50+ 枚举器碰撞。
        var fullName = key.FullName;
        var nestedMatches = NestedGenericTypes(key);
        if (nestedMatches.Length > 0)
        {
            return ByAssembly(key, nestedMatches);
        }

        // 带实参的键（<c>Command&lt;T&gt;</c>）说的是那个元数的泛型定义 <c>Command`1</c>：先按它找。按光名字找会撞上同名的非泛型类型
        // （另一个叫 Command 的枚举），虚调用就按那个类型的 vtable 数槽。嵌套类型的形参继承外层、名字没有反引号，找不到再照原名。
        if (!key.Arguments.IsDefaultOrEmpty && key.Name.IndexOf('`') < 0 && key.Name.IndexOf('<') < 0)
        {
            var definition = key with { Name = key.Name + "`" + key.Arguments.Length.ToString(System.Globalization.CultureInfo.InvariantCulture), GenericArguments = [] };
            var defined = _typesByFullName[definition.FullName].ToArray();
            if (defined.Length == 0 && string.IsNullOrEmpty(key.Namespace))
            {
                defined = _typesByName[definition.Name].ToArray();
            }

            if (defined.Length > 0)
            {
                return ByAssembly(key, defined);
            }
        }

        var matches = _typesByFullName[fullName].ToArray();
        if (matches.Length == 0 && NestedTypes(fullName) is { Length: > 0 } nested)
        {
            matches = nested;
        }

        if (matches.Length == 0)
        {
            // 共享实例的打印形（<c>Singleton&lt;object&gt;</c>、<c>Dictionary&lt;object, object&gt;</c>）：定义名是 <c>Name`N</c>，
            // N 是顶层实参个数。
            if (GenericDefinitionName(key.Name) is { } definitionName)
            {
                var definition = key with { Name = definitionName, GenericArguments = [] };
                matches = _typesByFullName[definition.FullName].ToArray();
                if (matches.Length == 0)
                {
                    matches = NestedTypes(definition.FullName);
                }

                if (matches.Length == 0)
                {
                    matches = _typesByName[definitionName].ToArray();
                }
            }
        }

        if (matches.Length == 0)
        {
            // script / 泛型实例经常只带简单名（<c>AdsMgr</c>），metadata 里却是 <c>KNC.AdsMgr</c>。
            // 仅当调用方未给出明确外层/命名空间或简单名在整库中唯一（非 50 个同名 Enumerator）时才按简单名回退。
            var bySimpleName = _typesByName[key.Name].ToArray();
            if (string.IsNullOrEmpty(key.Namespace) || bySimpleName.Length == 1)
            {
                matches = bySimpleName;
            }
        }

        return ByAssembly(key, matches);
    }

    private TypeDefinition[] NestedGenericTypes(TypeKey key)
    {
        var ns = key.Namespace ?? string.Empty;
        if (string.IsNullOrEmpty(ns))
        {
            return [];
        }

        // 处理 Namespace 中含打印泛型外层的情况（如 ("System.Collections.Generic.Dictionary<string, int>", "Enumerator")
        // 或 ("Outer<T>", "Inner<U>")）：将各层 `<a, b>` 规范化为反引号元数 `N 再走 NestedTypes。
        var normalizedOuter = NormalizePrintedGenericsInPath(ns);
        var normalizedName = GenericDefinitionName(key.Name) ?? key.Name;
        if (string.Equals(normalizedOuter, ns, StringComparison.Ordinal)
            && string.Equals(normalizedName, key.Name, StringComparison.Ordinal))
        {
            return [];
        }

        var direct = NestedTypes($"{normalizedOuter}.{normalizedName}");
        if (direct.Length > 0)
        {
            return direct;
        }

        // 外层可能是未带命名空间的短名（如 "Dictionary<string, int>" -> "Dictionary`2"）：匹配外层短名与内层名。
        if (!normalizedOuter.Contains('.', StringComparison.Ordinal))
        {
            return _typesByName[normalizedName]
                .Where(type => type.DeclaringTypeIndex is { } declaring
                    && _facts.Types.TryGetValue(declaring, out var parent)
                    && string.Equals(parent.Value.Name, normalizedOuter, StringComparison.Ordinal))
                .ToArray();
        }

        return [];
    }

    private static string NormalizePrintedGenericsInPath(string path)
    {
        if (!path.Contains('<', StringComparison.Ordinal))
        {
            return path;
        }

        var sb = new System.Text.StringBuilder(path.Length);
        var i = 0;
        while (i < path.Length)
        {
            if (path[i] == '<' && i > 0 && path[i - 1] != '.')
            {
                var depth = 0;
                var bracketDepth = 0;
                var arity = 1;
                var j = i;
                for (; j < path.Length; j++)
                {
                    var ch = path[j];
                    if (ch == '<')
                    {
                        depth++;
                    }
                    else if (ch == '>')
                    {
                        depth--;
                        if (depth == 0)
                        {
                            break;
                        }
                    }
                    else if (ch == '[')
                    {
                        bracketDepth++;
                    }
                    else if (ch == ']' && bracketDepth > 0)
                    {
                        bracketDepth--;
                    }
                    else if (ch == ',' && depth == 1 && bracketDepth == 0)
                    {
                        arity++;
                    }
                }

                if (j < path.Length && depth == 0)
                {
                    sb.Append('`').Append(arity);
                    i = j + 1;
                    continue;
                }
            }

            sb.Append(path[i]);
            i++;
        }

        return sb.ToString();
    }

    private static TypeDefinition[] ByAssembly(TypeKey key, TypeDefinition[] matches)
    {
        if (!string.IsNullOrEmpty(key.Assembly) && matches.Length > 1)
        {
            var assembled = matches
                .Where(type =>
                    string.IsNullOrEmpty(type.AssemblyName)
                    || SameAssemblyName(type.AssemblyName, key.Assembly))
                .ToArray();
            if (assembled.Length > 0)
            {
                matches = assembled;
            }
        }

        return matches;
    }

    /// <summary>打印形的泛型实例名 <c>Name&lt;a, b&lt;c&gt;&gt;</c> → 定义名 <c>Name`2</c>；不是这种形状时为空。</summary>
    private static string? GenericDefinitionName(string? name)
    {
        if (string.IsNullOrEmpty(name) || name[^1] != '>' || name.IndexOf('<') is not (var open and > 0))
        {
            return null;
        }

        var depth = 0;
        var arity = 1;
        for (var index = open + 1; index < name.Length - 1; index++)
        {
            switch (name[index])
            {
                case '<' or '[':
                    depth++;
                    break;
                case '>' or ']':
                    depth--;
                    break;
                case ',' when depth == 0:
                    arity++;
                    break;
            }
        }

        return depth == 0 ? name[..open] + "`" + arity.ToString(System.Globalization.CultureInfo.InvariantCulture) : null;
    }

    /// <summary>
    /// usage 名是 <c>metadata.method:{Assembly}:{FullName}::{Name}`{arity}</c>。
    /// 程序集空时前面是 <c>metadata.method::FullName::Name</c>。
    /// </summary>
    public static bool TryParseUsageName(
        string name,
        out string assembly,
        out string fullName,
        out string methodName)
    {
        assembly = "";
        fullName = "";
        methodName = "";
        const string prefix = "metadata.method:";
        if (string.IsNullOrWhiteSpace(name)
            || !name.StartsWith(prefix, StringComparison.Ordinal))
        {
            return false;
        }

        var payload = name[prefix.Length..];
        var separator = payload.LastIndexOf("::", StringComparison.Ordinal);
        if (separator <= 0)
        {
            return false;
        }

        var typePart = payload[..separator];
        var methodPart = payload[(separator + 2)..];
        var tick = methodPart.IndexOf('`');
        if (tick >= 0)
        {
            methodPart = methodPart[..tick];
        }

        var token = methodPart.IndexOf('[');
        if (token >= 0)
        {
            methodPart = methodPart[..token];
        }

        if (string.IsNullOrWhiteSpace(methodPart))
        {
            return false;
        }

        var colon = typePart.IndexOf(':');
        if (colon < 0)
        {
            fullName = typePart;
        }
        else
        {
            assembly = typePart[..colon];
            fullName = typePart[(colon + 1)..];
        }

        if (string.IsNullOrWhiteSpace(fullName))
        {
            return false;
        }

        methodName = methodPart;
        return true;
    }

    /// <summary>方法 usage 名末尾的 <c>[0x06……]</c>（方法定义 token）；没有就是 null。</summary>
    private static uint? UsageToken(string name)
    {
        var open = name.LastIndexOf("[0x", StringComparison.Ordinal);
        return open > 0
            && name.EndsWith("]", StringComparison.Ordinal)
            && uint.TryParse(name.AsSpan(open + 3, name.Length - open - 4), System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var token)
                ? token
                : null;
    }

    /// <summary>方法 usage 名中的泛型元数后缀（<c>::Name`N</c>，如 <c>::To`3</c> → 3）；没有反引号后缀时返回 null。</summary>
    private static int? UsageGenericArity(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator < 0)
        {
            return null;
        }

        var methodPart = name.AsSpan(separator + 2);
        var tokenStart = methodPart.IndexOf('[');
        if (tokenStart >= 0)
        {
            methodPart = methodPart[..tokenStart];
        }

        var tick = methodPart.LastIndexOf('`');
        return tick > 0
            && int.TryParse(methodPart[(tick + 1)..], System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var arity)
                ? arity
                : null;
    }

    /// <summary>
    /// usage 名是 <c>metadata.type:{Assembly}:{FullName}</c>。程序集空时是
    /// <c>metadata.type::FullName</c>。
    /// </summary>
    public static bool TryParseTypeUsageName(
        string name,
        out string assembly,
        out string fullName)
    {
        assembly = "";
        fullName = "";
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        // TypeHandle / 发射层会把 TypeInfo 收成 `typeof:T`，和
        // `metadata.type:` 是同一种 usage。2020–6000 都是 ldtoken 形状。
        // 完整写法是 `typeof:{Assembly}:{FullName}`，短写法是 `typeof:UnityEngine.Vector3`。
        const string typeofPrefix = "typeof:";
        const string prefix = "metadata.type:";
        string payload;
        if (name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            payload = name[typeofPrefix.Length..];
        }
        else if (name.StartsWith(prefix, StringComparison.Ordinal))
        {
            payload = name[prefix.Length..];
        }
        else
        {
            return false;
        }
        var colon = payload.IndexOf(':');
        if (colon < 0)
        {
            fullName = payload;
        }
        else
        {
            assembly = payload[..colon];
            fullName = payload[(colon + 1)..];
        }

        return !string.IsNullOrWhiteSpace(fullName);
    }

    public static TypeKey? TypeKeyFromFullName(string assembly, string fullName)
    {
        if (string.IsNullOrWhiteSpace(fullName))
        {
            return null;
        }

        // 命名空间与名字之间是尖括号外的最后一个点：`System.Collections.Generic.List<Outer.Inner>` 的实参里也有点，
        // 在那里劈开会得到命名空间 `System.Collections.Generic.List<Outer`、名字 `Inner>`。
        var separator = LastTopLevelDot(fullName);
        return separator < 0
            ? new TypeKey(assembly, "", fullName)
            : new TypeKey(assembly, fullName[..separator], fullName[(separator + 1)..]);
    }

    private static int LastTopLevelDot(string fullName)
    {
        var depth = 0;
        for (var index = fullName.Length - 1; index >= 0; index--)
        {
            switch (fullName[index])
            {
                case '>':
                    depth++;
                    break;
                case '<':
                    depth--;
                    break;
                case '.' when depth == 0:
                    return index;
            }
        }

        return -1;
    }

    internal static string StripGenericArguments(string name)
    {
        var open = name.IndexOf('<');
        if (open < 0)
        {
            return name;
        }

        var builder = new System.Text.StringBuilder(name.Length);
        var depth = 0;
        foreach (var ch in name)
        {
            if (ch == '<')
            {
                depth++;
                continue;
            }

            if (ch == '>')
            {
                if (depth > 0)
                {
                    depth--;
                }

                continue;
            }

            if (depth == 0)
            {
                builder.Append(ch);
            }
        }

        return builder.ToString();
    }

    private TypeDefinition[] FindInterfaceTypes(string query, TypeKey? context)
    {
        query = StripGenericArguments(query);
        var exact = _typesByFullName[query].ToArray();
        if (exact.Length == 1)
        {
            return exact;
        }

        // 同全名多个 image（mscorlib / netstandard 的 IList`1）不要再做模糊
        // 扫描。嵌套短名（多个 IFoo）仍按外层类型收窄。
        if (exact.Length > 1)
        {
            if (context is { } owner)
            {
                var owned = exact.Where(type => SharesOwner(type, owner)).ToArray();
                if (owned.Length == 1)
                {
                    return owned;
                }
            }

            return exact;
        }

        var matches = new List<TypeDefinition>();
        foreach (var fact in _facts.Types.Values)
        {
            if (!fact.CanRewrite || !TypeNameMatches(fact.Value, query))
            {
                continue;
            }

            matches.Add(fact.Value);
        }

        if (matches.Count <= 1)
        {
            return matches.ToArray();
        }

        if (context is not { } key)
        {
            return [];
        }

        var related = matches.Where(type => SharesOwner(type, key)).ToArray();
        return related.Length == 1 ? related : [];
    }

    private bool TypeNameMatches(TypeDefinition type, string query)
    {
        if (string.Equals(FullName(type), query, StringComparison.Ordinal)
            || string.Equals(type.Name, query, StringComparison.Ordinal))
        {
            return true;
        }

        var qualified = QualifiedName(type);
        return string.Equals(qualified, query, StringComparison.Ordinal)
            || type.Name.EndsWith("." + query, StringComparison.Ordinal)
            || qualified.EndsWith("." + query, StringComparison.Ordinal);
    }

    private string QualifiedName(TypeDefinition type, HashSet<int>? visited = null, int depth = 0)
    {
        if (depth >= 32
            || type.DeclaringTypeIndex is not { } outer
            || !_facts.Types.TryGetValue(outer, out var owner)
            || !owner.CanRewrite)
        {
            return FullName(type);
        }

        visited ??= [];
        if (!visited.Add(type.Index) || visited.Contains(owner.Value.Index))
        {
            return FullName(type);
        }

        var parent = QualifiedName(owner.Value, visited, depth + 1);
        if (type.Name.StartsWith(parent + ".", StringComparison.Ordinal)
            || type.Name.StartsWith(owner.Value.Name + ".", StringComparison.Ordinal))
        {
            return FullName(type);
        }

        return parent + "." + type.Name;
    }

    private bool SharesOwner(TypeDefinition type, TypeKey context)
    {
        var typeMarks = OwnerMarks(type);
        typeMarks.ExceptWith(SimpleNameMarks(type.Name));
        return typeMarks.Overlaps(ContextMarks(context));
    }

    private HashSet<string> OwnerMarks(TypeDefinition type)
    {
        var marks = new HashSet<string>(StringComparer.Ordinal);
        var current = type;
        for (var depth = 0; depth < 8; depth++)
        {
            AddNameMarks(marks, current.Name);
            if (!string.IsNullOrEmpty(current.Namespace))
            {
                marks.Add(current.Namespace);
            }

            marks.Add(QualifiedName(current));
            if (current.DeclaringTypeIndex is not { } outer
                || !_facts.Types.TryGetValue(outer, out var owner)
                || !owner.CanRewrite)
            {
                break;
            }

            current = owner.Value;
        }

        return marks;
    }

    private static HashSet<string> ContextMarks(TypeKey key)
    {
        var marks = new HashSet<string>(StringComparer.Ordinal);
        AddNameMarks(marks, key.Name);
        if (!string.IsNullOrEmpty(key.Namespace))
        {
            marks.Add(key.Namespace);
        }

        if (!string.IsNullOrEmpty(key.FullName))
        {
            marks.Add(key.FullName);
        }

        return marks;
    }

    private static void AddNameMarks(HashSet<string> marks, string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return;
        }

        marks.Add(name);
        foreach (var part in name.Split('.'))
        {
            if (!string.IsNullOrEmpty(part))
            {
                marks.Add(part);
            }
        }
    }

    private static HashSet<string> SimpleNameMarks(string? name)
    {
        var marks = new HashSet<string>(StringComparer.Ordinal);
        if (string.IsNullOrEmpty(name))
        {
            return marks;
        }

        marks.Add(name);
        var simple = name.Contains('.', StringComparison.Ordinal)
            ? name[(name.LastIndexOf('.') + 1)..]
            : name;
        marks.Add(simple);
        return marks;
    }

    /// <summary>
    /// metadata image 名有时带 <c>.dll</c>，usage 槽或 script 里可能不带。
    /// 2020–6000 都是这个拼法差异，不是某个游戏特有。
    /// </summary>
    internal static bool SameAssemblyName(string? left, string? right)
    {
        if (string.IsNullOrEmpty(left) || string.IsNullOrEmpty(right))
        {
            return string.IsNullOrEmpty(left) && string.IsNullOrEmpty(right);
        }

        return string.Equals(left, right, StringComparison.Ordinal)
            || string.Equals(TrimDll(left), TrimDll(right), StringComparison.OrdinalIgnoreCase);
    }

    private static string TrimDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name[..^4] : name;

    private DispatchMethodInfo? AgreeInterfaceSlot(
        TypeDefinition[] candidates,
        int slot,
        ImmutableArray<int> classArguments = default)
    {
        DispatchMethodInfo? agreed = null;
        foreach (var type in candidates)
        {
            if (InfoAtInterfaceSlot(type, slot, classArguments) is not { } info)
            {
                return null;
            }

            if (agreed is null)
            {
                agreed = info;
                continue;
            }

            if (!string.Equals(agreed.Name, info.Name, StringComparison.Ordinal)
                || agreed.ParameterCount != info.ParameterCount
                || agreed.IsStatic is not null
                    && info.IsStatic is not null
                    && agreed.IsStatic != info.IsStatic)
            {
                return null;
            }
        }

        return agreed;
    }

    private DispatchMethodInfo? InfoAtInterfaceSlot(
        TypeDefinition type,
        int slot,
        ImmutableArray<int> classArguments = default)
    {
        return MethodAtInterfaceSlot(type, slot) is { } method
            ? BuildInfo(type, method, classArguments)
            : null;
    }

    /// <summary>
    /// 接口 slot 是该接口方法表里的实例虚槽。优先用 metadata 的 <c>slot</c> 字段（严格排除静态方法/.cctor/C# 11 静态抽象方法）；
    /// 对不上再按该接口内非静态实例方法的顺序索引 <paramref name="slot"/>（绝不能直接用 <c>methods.Start + slot</c> 被前置静态方法顶偏）。
    /// </summary>
    private MethodDefinition? MethodAtInterfaceSlot(TypeDefinition type, int slot)
    {
        MethodDefinition? bySlot = null;
        var hits = 0;
        for (var offset = 0; offset < type.Methods.Count; offset++)
        {
            var methodIndex = type.Methods.Start + offset;
            if (!_facts.Methods.TryGetValue(methodIndex, out var methodFact)
                || methodFact.Value.IsStatic == true
                || methodFact.Value.Slot != slot)
            {
                continue;
            }

            hits++;
            bySlot = methodFact.Value;
        }

        if (hits == 1)
        {
            return bySlot;
        }

        if (hits > 1 || slot < 0 || slot >= type.Methods.Count)
        {
            return null;
        }

        var instanceOrdinal = 0;
        for (var offset = 0; offset < type.Methods.Count; offset++)
        {
            var methodIndex = type.Methods.Start + offset;
            if (!_facts.Methods.TryGetValue(methodIndex, out var methodFact)
                || methodFact.Value.IsStatic == true
                || methodFact.Value.Name == ".cctor")
            {
                continue;
            }

            if (instanceOrdinal == slot)
            {
                return methodFact.Value;
            }

            instanceOrdinal++;
        }

        return null;
    }

    private static string FullName(TypeDefinition type) =>
        string.IsNullOrEmpty(type.Namespace) ? type.Name : $"{type.Namespace}.{type.Name}";

    /// <summary>嵌套类型以外层全名作命名空间（<c>UniTask`1.Awaiter</c>、<c>List`1.Enumerator</c>），与语义层其余地方的类型键一致；自己的命名空间是空的。</summary>
    private MethodKey BuildKey(TypeDefinition declaring, MethodDefinition method) =>
        new(
            new TypeKey(
                declaring.AssemblyName,
                declaring.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var parent) ? NestedName(parent.Value) : declaring.Namespace,
                declaring.Name),
            method.Name,
            method.Token,
            method.GenericArity);

    private DispatchMethodInfo BuildInfo(
        TypeDefinition declaring,
        MethodDefinition method,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default)
    {
        var parameterCount = !method.ParameterTypeIndices.IsDefaultOrEmpty
            ? method.ParameterTypeIndices.Length
            : method.Parameters.Count;
        var returnType = DeclaredReturnType(method, classArguments, methodArguments);
        return new DispatchMethodInfo(
            BuildKey(declaring, method),
            method.Name,
            parameterCount,
            ReturnsVoid: IsVoid(returnType),
            DeclaredParameterTypes(method, classArguments, methodArguments),
            method.IsStatic,
            returnType);
    }

    private TypeConstraint ResolveSlotType(
        int typeIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments = default)
    {
        if ((!classArguments.IsDefaultOrEmpty || !methodArguments.IsDefaultOrEmpty) && _instantiatedTypeFromIndex is not null)
        {
            var instantiated = _instantiatedTypeFromIndex(
                typeIndex,
                classArguments.IsDefault ? ImmutableArray<int>.Empty : classArguments,
                methodArguments.IsDefault ? ImmutableArray<int>.Empty : methodArguments);
            if (instantiated is TypeConstraint.ManagedReference { Type: null })
            {
                return new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System", "Object"),
                    instantiated.Evidence);
            }

            if (instantiated is not (TypeConstraint.Unknown or TypeConstraint.Conflict))
            {
                return instantiated;
            }
        }

        return _typeFromIndex!(typeIndex);
    }

    private ImmutableArray<TypeConstraint> DeclaredParameterTypes(
        MethodDefinition method,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default)
    {
        if (method.ParameterTypeIndices.IsDefaultOrEmpty || _typeFromIndex is null)
        {
            return [];
        }

        var builder = ImmutableArray.CreateBuilder<TypeConstraint>(method.ParameterTypeIndices.Length);
        foreach (var index in method.ParameterTypeIndices)
        {
            var type = ResolveSlotType(index, classArguments, methodArguments);
            if (type is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                return [];
            }

            builder.Add(type);
        }

        return builder.ToImmutable();
    }

    private TypeConstraint? DeclaredReturnType(
        MethodDefinition method,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default)
    {
        if (method.ReturnTypeIndex is not { } index || _typeFromIndex is null)
        {
            return null;
        }

        var type = ResolveSlotType(index, classArguments, methodArguments);
        return type is TypeConstraint.Unknown or TypeConstraint.Conflict ? null : type;
    }

    private static bool IsVoid(TypeConstraint? type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Void"
        };
}
