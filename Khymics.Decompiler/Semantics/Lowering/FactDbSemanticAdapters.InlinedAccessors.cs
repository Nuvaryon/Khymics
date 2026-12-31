using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 内联访问器折回的两道闸（见 <see cref="IInlinedAccessorPolicy"/>）。
///
/// 可访问性按 metadata 的 <c>FieldAttributes</c> 访问位（ECMA-335 II.23.1.5，il2cpp-tabledefs.h）
/// 对照 C# 规则：private 只在声明类型及其嵌套类型里；internal 同程序集；protected 在派生类型
/// （及其嵌套类型）里、且实例接收者是该派生类型。访问器本体由会话提升出语义 IR 后核验形状。
/// </summary>
/// <summary>Tier-0 快速访问器预审结论（<see cref="IFastAccessorInspector"/>）。</summary>
public enum FastAccessorVerdict
{
    Unknown = 0,
    Rejected = 1,
    ConfirmedIdentity = 2,
    ConfirmedField = 3
}

/// <summary>Tier-0 访问器查询类别。</summary>
public enum FastAccessorQueryKind
{
    TrivialGetter,
    TrivialSetter,
    ParameterGetter,
    WrappingFactory,
    Forwarder,
    ShortOverload
}

/// <summary>Tier-0 访问器快速预审结果。</summary>
public readonly record struct FastAccessorResult(FastAccessorVerdict Verdict, FieldKey? Field = null);

/// <summary>
/// Tier-0 原生机器码访问器快速预审接口：在触发全管线语义提升（<c>AccessorBodyLifter</c>）前，
/// 于微秒级内快速否决不可能为平凡访问器/转发器的复杂体，或直接证实单指令恒等/字段 getter。
/// </summary>
public interface IFastAccessorInspector
{
    FastAccessorResult Inspect(
        MethodKey accessor,
        FastAccessorQueryKind kind,
        IInstanceFieldLookup? fieldLookup = null,
        TypeKey? expectedDeclaringType = null,
        string? expectedFieldName = null,
        bool isStatic = false);
}

public sealed partial class FactDbSemanticAdapters : IInlinedAccessorPolicy
{
    private const int FieldAccessFamilyAndAssembly = 0x0002;
    private const int FieldAccessAssembly = 0x0003;
    private const int FieldAccessFamily = 0x0004;
    private const int FieldAccessFamilyOrAssembly = 0x0005;

    // TYPE_ATTRIBUTE_VISIBILITY_MASK 的取值（ECMA-335 II.23.1.15）。
    private const int TypeNotPublic = 0;
    private const int TypePublic = 1;
    private const int TypeNestedPublic = 2;
    private const int TypeNestedPrivate = 3;
    private const int TypeNestedFamily = 4;
    private const int TypeNestedAssembly = 5;
    private const int TypeNestedFamilyAndAssembly = 6;
    private const int TypeNestedFamilyOrAssembly = 7;

    private static readonly bool s_traceAccessors =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_ACCESSORS") == "1";

    private readonly ConcurrentDictionary<MethodKey, bool> _trivialAccessors = new();
    private readonly AsyncLocal<ImmutableHashSet<MethodKey>> _verifyingAccessors = new();
    private readonly ConcurrentDictionary<(MethodKey Accessor, bool Setter), FieldKey?> _accessedFields = new();
    private readonly ConcurrentDictionary<(int Type, string Field, bool Setter), MethodKey?> _verifiedAccessors = new();
    private readonly AsyncLocal<ImmutableHashSet<(int Type, string Field, bool Setter)>> _searchingAccessors = new();
    private readonly ConcurrentDictionary<int, ImmutableArray<MethodDefinition>> _extensionMethods = new();
    private IReadOnlyDictionary<int, ImmutableArray<MethodDefinition>>? _staticMethodsByFirstParam;
    private readonly ConcurrentDictionary<(uint Token, string Forwarder, string Callee), ImmutableArray<int>?> _forwardedSources = new();
    private readonly ConcurrentDictionary<(MethodKey Callee, int Arguments, int Site), ImmutableArray<InlinedOverload>> _shortOverloads = new();
    private readonly ConcurrentDictionary<(MethodKey Overload, MethodKey Callee), ImmutableArray<SemanticExpression>?> _overloadTails = new();

    private bool TryEnterVerifyingAccessor(MethodKey accessor, out ImmutableHashSet<MethodKey> previous)
    {
        previous = _verifyingAccessors.Value ?? ImmutableHashSet<MethodKey>.Empty;
        if (previous.Contains(accessor))
        {
            return false;
        }

        _verifyingAccessors.Value = previous.Add(accessor);
        return true;
    }

    private void LeaveVerifyingAccessor(ImmutableHashSet<MethodKey> previous) =>
        _verifyingAccessors.Value = previous;

    /// <summary>System.Object 的成员：返回类型对得上（string ToString、int GetHashCode）也不是访问器，不必提升。</summary>
    private static readonly HashSet<string> s_objectMembers = new(StringComparer.Ordinal)
    {
        "ToString", "GetHashCode", "GetType", "Equals", "Finalize", "MemberwiseClone", ".ctor", ".cctor"
    };

    /// <summary>
    /// 提升访问器本体（只要语义 IR）的回调，会话装好管道之后挂上。为空时不核验本体，
    /// 照旧按配对结果折回（单元测试、诊断命令没有会话）。
    /// </summary>
    public Func<MethodKey, SemanticMethod?>? AccessorBodyLifter { get; set; }

    /// <summary>
    /// 提升访问器结构化本体的按需回调（仅在纯变换 setter 语义体含内联分支/向量归一化，需借助结构化还原如 <c>Vector3.normalized</c> 时调用）。
    /// </summary>
    public Func<MethodKey, Structuring.StructuredMethod?>? StructuredAccessorBodyLifter { get; set; }

    /// <summary>
    /// Tier-0 原生机器码快速访问器预审器（<see cref="IFastAccessorInspector"/>）；为空时全部回退至 <see cref="AccessorBodyLifter"/>。
    /// </summary>
    public IFastAccessorInspector? FastAccessorInspector { get; set; }

    public bool CanAccessFieldDirectly(FieldKey field, TypeKey context, TypeConstraint? receiverType)
    {
        if (MatchUniqueType(context) is not { } site)
        {
            return false;
        }

        // 带 token 的键优先按 token 解析（嵌套类型键可能只带短名，按名字匹配可能撞上同名类型而失败）。
        FieldDefinition? definition = field.Token is { } token
            ? OutliningFieldByToken(field.DeclaringType.Assembly, token)
            : null;
        TypeDefinition? owner = null;
        if (definition is not null
            && string.Equals(definition.Name, field.Name, StringComparison.Ordinal)
            && _facts.Types.TryGetValue(definition.DeclaringTypeIndex, out var ownerFact))
        {
            owner = ownerFact.Value;
        }
        else
        {
            owner = MatchUniqueType(field.DeclaringType);
            if (owner is null)
            {
                var scoped = TypesMatching(field.DeclaringType, context);
                if (scoped.Length == 1)
                {
                    owner = scoped[0];
                }
            }

            definition = owner is not null ? FieldNamed(owner, field.Name) : null;
        }

        if (owner is null || definition is null || FieldAccess(definition) is not { } mask)
        {
            return false;
        }

        return CanAccessMember(owner, mask, IsStaticField(definition), site, receiverType);
    }

    /// <summary>方法的访问位与字段的同值（ECMA-335 II.23.1.10 / II.23.1.5），判法相同。查不到事实时照旧写调用。</summary>
    public bool CanCallDirectly(MethodKey callee, TypeKey context, TypeConstraint? receiverType) =>
        MethodDefinitionOf(callee) is not { Access: { } mask } method
        || !_facts.Types.TryGetValue(method.DeclaringTypeIndex, out var owner)
        || MatchUniqueType(context) is not { } site
        || CanAccessMember(owner.Value, mask, method.IsStatic == true, site, receiverType);

    private bool CanAccessMember(TypeDefinition owner, int mask, bool isStatic, TypeDefinition site, TypeConstraint? receiverType)
    {
        // 声明类型与它的嵌套类型（显示类、状态机、手写内部类）里任何访问级别都可见。
        var enclosing = EnclosingTypes(site);
        if (enclosing.Any(type => type.Index == owner.Index))
        {
            return true;
        }

        var sameAssembly = SameAssemblyName(owner.AssemblyName, site.AssemblyName);
        // 接收者的约束只管实例成员；protected 静态成员在派生类型里直接可见。
        bool Derived() => enclosing.Any(type =>
            IsAssignableTo(DefinitionKey(type), DefinitionKey(owner)) == true
            && (isStatic || ReceiverWithin(receiverType, type)));
        var member = mask switch
        {
            FieldAccessAssembly => sameAssembly,
            FieldAccessFamilyAndAssembly => sameAssembly && Derived(),
            FieldAccessFamily => Derived(),
            FieldAccessFamilyOrAssembly => sameAssembly || Derived(),
            FieldAttributePublic => true,
            _ => false
        };
        return member && TypeAccessible(owner, site, enclosing);
    }

    /// <summary>
    /// 成员的可访问域还要与声明类型（及其各层外层）的可访问域相交（C# 规范 §7.5.3）：私有嵌套类里的公开字段
    /// （<c>private static class HelperHolder { public static T Helper; }</c>）只在外层类型里写得出来。
    /// 沿外层链逐层看可见性位：private 要使用处在外层类型里，protected 要在外层类型或它的派生类型里（外层自己也算），
    /// internal 要同程序集。可见性位或程序集名缺失的不设限（照旧）。
    /// </summary>
    private bool TypeAccessible(TypeDefinition owner, TypeDefinition site, List<TypeDefinition> enclosing)
    {
        var sameAssembly = string.IsNullOrEmpty(owner.AssemblyName)
            || string.IsNullOrEmpty(site.AssemblyName)
            || SameAssemblyName(owner.AssemblyName, site.AssemblyName);
        return EnclosingTypes(owner).All(type =>
        {
            var container = type.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var fact)
                ? fact.Value
                : null;
            bool Within() => container is not null && enclosing.Any(item => item.Index == container.Index);
            bool Derived() => container is not null
                && enclosing.Any(item => IsAssignableTo(DefinitionKey(item), DefinitionKey(container)) == true);
            return type.Visibility switch
            {
                TypeNotPublic or TypeNestedAssembly => sameAssembly,
                TypeNestedPrivate => Within(),
                TypeNestedFamily => Derived(),
                TypeNestedFamilyAndAssembly => sameAssembly && Derived(),
                TypeNestedFamilyOrAssembly => sameAssembly || Derived(),
                _ => true
            };
        });
    }

    /// <summary>声明类型及各层外层都是公开的（可见性位缺失的不设限）：公开字段在哪儿都写得出来。</summary>
    private bool PubliclyVisible(TypeDefinition type) =>
        EnclosingTypes(type).All(item => item.Visibility is null or TypePublic or TypeNestedPublic);

    /// <summary>
    /// 见 <see cref="IInlinedAccessorPolicy.FindForwarder"/>。候选按层找：callee 的声明类型、各层外层、同程序集的扩展方法；
    /// 一层里几个都转发（<c>NetworkReader.ReadByte()</c> 与扩展的 <c>ReadByte(this NetworkReader)</c>）时语义一样，取 token 小的。
    /// 静态转发方法把 callee 的接收者当形参收（扩展方法），接收者是值类型时那是一份拷贝、不是同一颗，不认。
    /// </summary>
    public InlinedForwarder? FindForwarder(MethodKey callee, bool calleeIsStatic, int arguments, TypeConstraint returnType, CallDispatch dispatch, TypeKey context)
    {
        if (AccessorBodyLifter is null
            || callee.DeclaringType.IsConstructed
            || MethodDefinitionOf(callee) is not { } definition
            || !_facts.Types.TryGetValue(definition.DeclaringTypeIndex, out var ownerFact)
            || MatchUniqueType(context) is not { } site)
        {
            return null;
        }

        var owner = ownerFact.Value;
        var byReference = owner.IsValueTypeFlag != true;
        // 非虚方法直接调、虚分派一个意思；虚方法要同样分派（base.M() 与 this.M() 不是一回事）。
        CallDispatch? required = definition.Slot is null ? null : dispatch;
        var hosts = EnclosingTypes(owner)
            .Select(host => Range(host.Methods).ToImmutableArray())
            .Append(ExtensionMethodsOf(owner).ToImmutableArray());
        foreach (var candidates in hosts)
        {
            InlinedForwarder? best = null;
            uint? bestToken = null;
            foreach (var method in candidates)
            {
                // 转发方法的形参恰好是那次调用的各个值：静态的还要收接收者，实例的 this 就是接收者。
                var isStatic = method.IsStatic == true;
                var values = isStatic && !calleeIsStatic ? arguments + 1 : arguments;
                if (method.GenericArity != 0
                    || method.Slot is not null
                    || method.Access is not { } access
                    || method.Parameters.Count != values
                    || (isStatic ? !calleeIsStatic && !byReference : method.DeclaringTypeIndex != owner.Index)
                    || !SameReturnType(method, returnType)
                    || !_facts.Types.TryGetValue(method.DeclaringTypeIndex, out var host)
                    || !CanAccessMember(host.Value, access, isStatic, site, null)
                    || method.Token is { } token && bestToken is { } known && token >= known)
                {
                    continue;
                }

                var forwarder = new MethodKey(DefinitionKey(host.Value), method.Name, method.Token);
                if (ForwardedSourcesOf(forwarder, callee, calleeIsStatic, values, required) is { } sources)
                {
                    best = new InlinedForwarder(forwarder, isStatic, sources);
                    bestToken = method.Token;
                }
            }

            if (best is not null)
            {
                return best;
            }
        }

        return null;
    }

    /// <summary>
    /// 见 <see cref="IInlinedAccessorPolicy.FindShortOverloads"/>。只在被调方法自己的声明类型里找（默认实参的重载都写在一起），按两头与使用处缓存。
    /// </summary>
    public ImmutableArray<InlinedOverload> FindShortOverloads(MethodKey callee, bool calleeIsStatic, int arguments, TypeKey context)
    {
        if (AccessorBodyLifter is null
            || callee.DeclaringType.IsConstructed
            || callee.GenericArity != 0
            || MethodDefinitionOf(callee) is not { } definition
            || !_facts.Types.TryGetValue(definition.DeclaringTypeIndex, out var ownerFact)
            || MatchUniqueType(context) is not { } site)
        {
            return [];
        }

        var key = (callee, arguments, site.Index);
        if (_shortOverloads.TryGetValue(key, out var known))
        {
            return known;
        }

        var owner = ownerFact.Value;
        var found = new List<InlinedOverload>();
        foreach (var method in Range(owner.Methods))
        {
            if (!string.Equals(method.Name, callee.Name, StringComparison.Ordinal)
                || method.Token == definition.Token
                || method.GenericArity != 0
                || (method.IsStatic == true) != calleeIsStatic
                || method.Parameters.Count >= arguments
                || method.Access is not { } access
                || !CanAccessMember(owner, access, calleeIsStatic, site, null))
            {
                continue;
            }

            var overload = new MethodKey(DefinitionKey(owner), method.Name, method.Token);
            if (OverloadTailOf(overload, callee, calleeIsStatic, method.Parameters.Count) is { } tail)
            {
                found.Add(new InlinedOverload(
                    overload,
                    method.Parameters.Count,
                    tail,
                    method.ParameterTypeIndices.IsDefault ? default : [.. method.ParameterTypeIndices.Select(index => ResolveType(index))]));
            }
        }

        var result = found.OrderBy(overload => overload.Parameters).ToImmutableArray();
        _shortOverloads.TryAdd(key, result);
        return result;
    }

    /// <summary>较短重载本体补上的固定尾部（<see cref="InlinedAccessorBodies.OverloadTail"/>）；与使用处无关，按两头缓存。</summary>
    private ImmutableArray<SemanticExpression>? OverloadTailOf(MethodKey overload, MethodKey callee, bool calleeIsStatic, int parameters)
    {
        var key = (overload, callee);
        if (_overloadTails.TryGetValue(key, out var known))
        {
            return known;
        }

        if (FastAccessorInspector?.Inspect(overload, FastAccessorQueryKind.ShortOverload, this).Verdict == FastAccessorVerdict.Rejected)
        {
            _overloadTails.TryAdd(key, null);
            return null;
        }

        var body = LiftOverload(overload);
        var tail = body is null ? null : InlinedAccessorBodies.OverloadTail(body, callee, calleeIsStatic, parameters);
        if (body is not null)
        {
            _overloadTails.TryAdd((overload, callee), tail);
        }

        if (s_traceAccessors)
        {
            Console.Error.WriteLine(
                $"[overload] {overload.DeclaringType.Name}::{overload.Name}/{parameters} → {callee.Name} "
                + (body is null ? "no-body" : tail is { } values ? $"tail {values.Length}" : "not-forwarder"));
            if (body is not null && tail is null)
            {
                Console.Error.WriteLine(SemanticDump.Render(body));
            }
        }

        return tail;
    }

    private SemanticMethod? LiftOverload(MethodKey overload)
    {
        if (AccessorBodyLifter is not { } lift || !TryEnterVerifyingAccessor(overload, out var prevVerifying))
        {
            return null;
        }

        try
        {
            return lift(overload);
        }
        catch (Exception exception) when (
            exception is KeyNotFoundException
                or InvalidDataException
                or NotSupportedException
                or InvalidOperationException)
        {
            return null;
        }
        finally
        {
            LeaveVerifyingAccessor(prevVerifying);
        }
    }

    private IEnumerable<MethodDefinition> Range(DefinitionRange methods)
    {
        for (var index = methods.Start; index < methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var method))
            {
                yield return method.Value;
            }
        }
    }

    /// <summary>
    /// 返回类型先粗筛一道（只为少提升几个本体，判据是本体核验）：两边都归得了类时要同类——void、几位的整数（含 bool / 枚举）、
    /// 几位的浮点、同名的值类型、引用、托管引用（byref）、原生指针。引用类型双方均已知具体类型且双向均不可赋时直接排除。
    /// </summary>
    private bool SameReturnType(MethodDefinition method, TypeConstraint returnType)
    {
        if (method.ReturnTypeIndex is not { } index)
        {
            return true;
        }

        var declaredType = ResolveType(index);
        if (ReturnCategory(declaredType) is not { } declared
            || ReturnCategory(returnType) is not { } actual)
        {
            return true;
        }

        if (!string.Equals(declared, actual, StringComparison.Ordinal))
        {
            return false;
        }

        if (declaredType is TypeConstraint.ManagedReference { Type: { } declaredRef }
            && returnType is TypeConstraint.ManagedReference { Type: { } actualRef }
            && !TypeKey.SameDefinition(declaredRef, actualRef)
            && IsAssignableTo(actualRef, declaredRef) is false
            && IsAssignableTo(declaredRef, actualRef) is false)
        {
            return false;
        }

        return true;
    }

    private static string? ReturnCategory(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } => "void",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } } => "int1",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" or "SByte" } } => "int8",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => "int16",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" } } => "int32",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" or "UInt64" } } => "int64",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } => "float32",
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } => "float64",
            TypeConstraint.ManagedValue { Type: { } value } => "value " + value.Name.Split('`', '<')[0],
            TypeConstraint.Integer integer => $"int{integer.Width}",
            TypeConstraint.Enum { Underlying.Width: var width } => $"int{width}",
            TypeConstraint.Float number => $"float{number.Width}",
            TypeConstraint.ManagedReference => "ref",
            TypeConstraint.ManagedByRef => "byref",
            TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => "ptr",
            _ => null
        };

    /// <summary>同程序集里头一个形参就是 <paramref name="owner"/> 的静态扩展方法（有自定义特性目录时按 <c>[ExtensionAttribute]</c> 精确筛，避免把 <c>File.Exists(string)</c> / <c>Profiler.GetRuntimeMemorySizeLong(Object)</c> 等普通静态工具误当扩展方法全量反编译）。按类型缓存。</summary>
    private ImmutableArray<MethodDefinition> ExtensionMethodsOf(TypeDefinition owner)
    {
        if (_extensionMethods.TryGetValue(owner.Index, out var known))
        {
            return known;
        }

        var staticByFirst = _staticMethodsByFirstParam ?? BuildStaticMethodsByFirstParam();
        var found = ImmutableArray.CreateBuilder<MethodDefinition>();
        if (staticByFirst.TryGetValue(owner.Index, out var candidates))
        {
            var attributes = CustomAttributes;
            foreach (var method in candidates)
            {
                if (!_facts.Types.TryGetValue(method.DeclaringTypeIndex, out var host)
                    || !SameAssemblyName(host.Value.AssemblyName, owner.AssemblyName))
                {
                    continue;
                }

                if (attributes is not null
                    && (method.Token is not { } token
                        || !attributes.IsExtensionMethod(method.DeclaringTypeIndex, token)))
                {
                    continue;
                }

                found.Add(method);
            }
        }

        var result = found.ToImmutable();
        _extensionMethods.TryAdd(owner.Index, result);
        return result;
    }

    private IReadOnlyDictionary<int, ImmutableArray<MethodDefinition>> BuildStaticMethodsByFirstParam()
    {
        var index = new Dictionary<int, List<MethodDefinition>>();
        foreach (var fact in _facts.Methods.Values)
        {
            var method = fact.Value;
            if (method.IsStatic != true
                || method.ParameterTypeIndices is not { IsDefaultOrEmpty: false } types
                || !_facts.TypeModels.TryGetValue(types[0], out var first))
            {
                continue;
            }

            var firstTypeIndex = first.Value.TypeDefinitionIndex
                ?? (first.Value.Kind == 0x15 ? first.Value.GenericDefinitionIndex : null);
            if (firstTypeIndex is not { } resolvedFirstTypeIndex
                || !_facts.Types.TryGetValue(method.DeclaringTypeIndex, out var host)
                || host.Value.IsValueTypeFlag == true)
            {
                continue;
            }

            if (!index.TryGetValue(resolvedFirstTypeIndex, out var list))
            {
                list = [];
                index[resolvedFirstTypeIndex] = list;
            }

            list.Add(method);
        }

        IReadOnlyDictionary<int, ImmutableArray<MethodDefinition>> snapshot =
            index.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray());
        return Interlocked.CompareExchange(ref _staticMethodsByFirstParam, snapshot, null) ?? snapshot;
    }

    /// <summary>转发方法本体里各形参的来处（<see cref="InlinedAccessorBodies.ForwardedSources"/>）；提升不了或不是转发为 null。按两头缓存。</summary>
    private ImmutableArray<int>? ForwardedSourcesOf(MethodKey forwarder, MethodKey callee, bool calleeIsStatic, int parameters, CallDispatch? dispatch)
    {
        var key = (forwarder.Token ?? 0, $"{forwarder.DeclaringType.FullName}::{forwarder.Name}", $"{callee}<{string.Join(",", callee.Arguments)}>/{dispatch}");
        if (_forwardedSources.TryGetValue(key, out var known))
        {
            return known;
        }

        if (FastAccessorInspector?.Inspect(forwarder, FastAccessorQueryKind.Forwarder, this).Verdict == FastAccessorVerdict.Rejected)
        {
            _forwardedSources.TryAdd(key, null);
            return null;
        }

        if (AccessorBodyLifter is not { } lift || !TryEnterVerifyingAccessor(forwarder, out var prevVerifying))
        {
            return null;
        }

        try
        {
            SemanticMethod? body;
            try
            {
                body = lift(forwarder);
            }
            catch (Exception exception) when (
                exception is KeyNotFoundException
                    or InvalidDataException
                    or NotSupportedException
                    or InvalidOperationException)
            {
                body = null;
            }

            var sources = body is null ? null : InlinedAccessorBodies.ForwardedSources(body, callee, calleeIsStatic, parameters, dispatch);
            _forwardedSources.TryAdd(key, sources);
            if (s_traceAccessors)
            {
                Console.Error.WriteLine(
                    $"[forwarder] {forwarder.DeclaringType.Name}::{forwarder.Name} → {callee.DeclaringType.Name}::{callee.Name} "
                    + (body is null ? "no-body" : sources is { } found ? $"[{string.Join(",", found)}]" : "not-forwarder"));
            }

            return sources;
        }
        finally
        {
            LeaveVerifyingAccessor(prevVerifying);
        }
    }

    /// <summary>键对上的方法定义（按 token；调用目标解出来的键都带 token）。</summary>
    private MethodDefinition? MethodDefinitionOf(MethodKey key) =>
        key.Token is { } token && MatchUniqueType(key.DeclaringType) is { } type
            ? Range(type.Methods).FirstOrDefault(method => method.Token == token)
            : null;

    public bool IsTrivialAccessor(MethodKey accessor, FieldKey field, bool setter)
    {
        if (AccessorBodyLifter is not { } lift)
        {
            return true;
        }

        if (_trivialAccessors.TryGetValue(accessor, out var known))
        {
            return known;
        }

        if (FastAccessorInspector is { } fastInspector)
        {
            var fast = fastInspector.Inspect(
                accessor,
                setter ? FastAccessorQueryKind.TrivialSetter : FastAccessorQueryKind.TrivialGetter,
                this,
                field.DeclaringType,
                field.Name,
                isStatic: false);
            if (fast.Verdict == FastAccessorVerdict.Rejected)
            {
                _trivialAccessors.TryAdd(accessor, false);
                return false;
            }

            if (fast.Verdict == FastAccessorVerdict.ConfirmedField)
            {
                _trivialAccessors.TryAdd(accessor, true);
                return true;
            }
        }

        // 正在核验它自己（本体里又碰到同一字段）：这次不折，也不缓存。
        if (!TryEnterVerifyingAccessor(accessor, out var prevVerifying))
        {
            return false;
        }

        try
        {
            SemanticMethod? body;
            try
            {
                body = lift(accessor);
            }
            catch (Exception exception) when (
                exception is KeyNotFoundException
                    or InvalidDataException
                    or NotSupportedException
                    or InvalidOperationException)
            {
                body = null;
            }

            var verdict = body is not null
                && (setter
                    ? InlinedAccessorBodies.IsTrivialSetter(body, field.Name)
                    : InlinedAccessorBodies.IsTrivialGetter(body, field.Name));
            _trivialAccessors.TryAdd(accessor, verdict);
            if (s_traceAccessors)
            {
                Console.Error.WriteLine(
                    $"[accessor] {accessor.DeclaringType.FullName}::{accessor.Name} ← {field.DeclaringType.Name}.{field.Name} "
                    + $"{(setter ? "set" : "get")} {(body is null ? "no-body" : verdict ? "trivial" : "non-trivial")}"
                    + $" slot={AccessorSlot(accessor)?.ToString() ?? "-"}");
                if (body is not null && !verdict)
                {
                    Console.Error.WriteLine(SemanticDump.Render(body));
                }
            }

            return verdict;
        }
        finally
        {
            LeaveVerifyingAccessor(prevVerifying);
        }
    }

    private readonly ConcurrentDictionary<(int Type, string Field, bool Factory), MethodKey?> _parameterAccessors = new();
    private readonly AsyncLocal<ImmutableHashSet<(int Type, string Field, bool Factory)>> _parameterAccessorCycle = new();
    private readonly ConcurrentDictionary<(int Type, string Field, bool IsStatic, int Site), ImmutableArray<InlinedTransformingSetter>> _transformingSetters = new();
    private readonly AsyncLocal<ImmutableHashSet<(int Type, string Field, bool IsStatic, int Site)>> _transformingSetterCycle = new();
    private readonly ConcurrentDictionary<(MethodKey Method, string Field), SemanticExpression?> _transformingSetterTemplates = new();

    /// <inheritdoc cref="IInlinedAccessorPolicy.FindTransformingSetters"/>
    public ImmutableArray<InlinedTransformingSetter> FindTransformingSetters(FieldKey field, bool isStatic, TypeKey context)
    {
        if (AccessorBodyLifter is null
            || string.IsNullOrEmpty(field.Name)
            || field.Name.Contains("k__BackingField", StringComparison.Ordinal)
            || (MatchUniqueType(field.DeclaringType)
                ?? (LooksGeneric(field.DeclaringType) ? TryParsePrintedGenericDefinition(field.DeclaringType) : null)) is not { } type
            || FieldNamed(type, field.Name) is not { } definition
            || IsStaticField(definition) != isStatic
            || FieldAccess(definition) == FieldAttributePublic && PubliclyVisible(type)
            || MatchUniqueType(context) is not { } site)
        {
            return [];
        }

        var cacheKey = (type.Index, field.Name, isStatic, site.Index);
        if (_transformingSetters.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        // 防止递归提升自身。
        var activeSetters = _transformingSetterCycle.Value ?? ImmutableHashSet<(int Type, string Field, bool IsStatic, int Site)>.Empty;
        if (activeSetters.Contains(cacheKey))
        {
            return [];
        }

        _transformingSetterCycle.Value = activeSetters.Add(cacheKey);
        try
        {
            var found = ImmutableArray.CreateBuilder<InlinedTransformingSetter>();
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var fact))
                {
                    continue;
                }

                var method = fact.Value;
                var stem = SetterStem(method.Name);
                if (method.IsStatic is { } known && known != isStatic
                    || method.GenericArity != 0
                    || method.Parameters.Count != 1
                    || s_objectMembers.Contains(method.Name)
                    || !method.Name.StartsWith("set_", StringComparison.Ordinal)
                        && !(stem is not null && GetterNameMatches(stem, field.Name))
                    || method.Access is not { } access
                    || !CanAccessMember(type, access, isStatic, site, receiverType: null))
                {
                    continue;
                }

                var accessor = new MethodKey(DefinitionKey(type), method.Name, method.Token);
                var templateKey = (accessor, field.Name);
                if (!_transformingSetterTemplates.TryGetValue(templateKey, out var template))
                {
                    var body = LiftOverload(accessor);
                    template = body is null ? null : InlinedAccessorBodies.TransformingSetterTemplate(body, field.Name);
                    if (template is null
                        && body is not null
                        && body.Blocks.Count <= 16
                        && StructuredAccessorBodyLifter is { } liftStructured
                        && TryEnterVerifyingAccessor(accessor, out var prevVerifying))
                    {
                        try
                        {
                            var structured = liftStructured(accessor);
                            if (structured is not null)
                            {
                                template = InlinedAccessorBodies.TransformingSetterTemplate(structured, field.Name);
                            }
                        }
                        catch (Exception exception) when (
                            exception is KeyNotFoundException
                                or InvalidDataException
                                or NotSupportedException
                                or InvalidOperationException)
                        {
                            template = null;
                        }
                        finally
                        {
                            LeaveVerifyingAccessor(prevVerifying);
                        }
                    }

                    _transformingSetterTemplates.TryAdd(templateKey, template);
                }

                if (template is not null)
                {
                    var paramType = !method.ParameterTypeIndices.IsDefaultOrEmpty
                        ? ResolveType(method.ParameterTypeIndices[0])
                        : template.Type;
                    found.Add(new InlinedTransformingSetter(accessor, template, paramType));
                }
            }

            var result = found.ToImmutable();
            _transformingSetters.TryAdd(cacheKey, result);
            return result;
        }
        finally
        {
            _transformingSetterCycle.Value = activeSetters;
        }
    }

    /// <inheritdoc cref="IInlinedAccessorPolicy.FindParameterGetter"/>
    public MethodKey? FindParameterGetter(FieldKey field) => FindParameterAccessor(field, factory: false);

    /// <inheritdoc cref="IInlinedAccessorPolicy.FindWrappingFactory"/>
    public MethodKey? FindWrappingFactory(FieldKey field) => FindParameterAccessor(field, factory: true);

    /// <summary>
    /// 声明类型（及读取时的同程序集静态扩展类）上的单形参静态方法逐个提升：读——形参是声明类型、返回字段类型、本体 <c>return p0.f</c>（单字段结构体的恒等也是：
    /// <c>op_Implicit(LayerMask)</c> 编出来就是 <c>return mask</c>；扩展方法如 <c>TweenExtensions.IsActive(Tween t) =&gt; t.active</c>）；
    /// 写——声明类型是只有这一个实例字段的结构体，形参是字段类型、返回声明类型、本体原样返回形参。
    /// 优先公开可见的访问器，同级取 token 小的。
    /// </summary>
    private MethodKey? FindParameterAccessor(FieldKey field, bool factory)
    {
        if (AccessorBodyLifter is not { } lift
            || MatchUniqueType(field.DeclaringType) is not { } type
            || FieldNamed(type, field.Name) is not { } definition
            || IsStaticField(definition))
        {
            return null;
        }

        var key = (type.Index, field.Name, factory);
        if (_parameterAccessors.TryGetValue(key, out var known))
        {
            return known;
        }

        // 候选的本体里又碰到同一个字段：这次不折。
        var activeParamAccessors = _parameterAccessorCycle.Value ?? ImmutableHashSet<(int Type, string Field, bool Factory)>.Empty;
        if (activeParamAccessors.Contains(key))
        {
            return null;
        }

        _parameterAccessorCycle.Value = activeParamAccessors.Add(key);
        try
        {
            // 只有这一个实例字段的结构体：读它就是把整颗值换个类型看、写它就是写整颗值，两种访问器编出来都可以是恒等。
            var wrapper = ValueTypeInstanceFields(DefinitionKey(type)) is [_];
            if (factory && !wrapper)
            {
                _parameterAccessors.TryAdd(key, null);
                return null;
            }

            IEnumerable<MethodDefinition> candidates = Range(type.Methods);
            if (!factory)
            {
                candidates = candidates.Concat(
                    ExtensionMethodsOf(type)
                        .Where(method => method.DeclaringTypeIndex != type.Index)
                        .OrderByDescending(method =>
                            method.Access == FieldAttributePublic
                            && _facts.Types.TryGetValue(method.DeclaringTypeIndex, out var hostFact)
                            && PubliclyVisible(hostFact.Value))
                        .ThenBy(method => method.Token ?? uint.MaxValue));
            }

            foreach (var method in candidates)
            {
                if (method is not { IsStatic: true, GenericArity: 0, ParameterTypeIndices: { IsDefaultOrEmpty: false, Length: 1 } parameters }
                    || !_facts.Types.TryGetValue(method.DeclaringTypeIndex, out var hostFact)
                    || (factory
                        ? !SameFieldParameterType(definition, method) || !IsOwnType(method.ReturnTypeIndex, type)
                        : !IsOwnType(parameters[0], type) || !SameFieldReturnType(definition, method)))
                {
                    continue;
                }

                var host = hostFact.Value;
                var accessor = new MethodKey(DefinitionKey(host), method.Name, method.Token);
                if (FastAccessorInspector is { } fastParamInspector)
                {
                    var fast = fastParamInspector.Inspect(
                        accessor,
                        factory ? FastAccessorQueryKind.WrappingFactory : FastAccessorQueryKind.ParameterGetter,
                        this,
                        DefinitionKey(type),
                        field.Name,
                        isStatic: true);
                    if (fast.Verdict == FastAccessorVerdict.Rejected)
                    {
                        continue;
                    }

                    if (fast.Verdict == FastAccessorVerdict.ConfirmedIdentity)
                    {
                        if (wrapper && host.Index == type.Index)
                        {
                            _parameterAccessors.TryAdd(key, accessor);
                            return accessor;
                        }

                        continue;
                    }

                    if (fast.Verdict == FastAccessorVerdict.ConfirmedField && !factory)
                    {
                        _parameterAccessors.TryAdd(key, accessor);
                        return accessor;
                    }
                }

                if (!TryEnterVerifyingAccessor(accessor, out var prevVerifying))
                {
                    continue;
                }

                SemanticMethod? body;
                try
                {
                    try
                    {
                        body = lift(accessor);
                    }
                    catch (Exception exception) when (
                        exception is KeyNotFoundException
                            or InvalidDataException
                            or NotSupportedException
                            or InvalidOperationException)
                    {
                        body = null;
                    }
                }
                finally
                {
                    LeaveVerifyingAccessor(prevVerifying);
                }

                var verified = body is not null
                    && (InlinedAccessorBodies.ReturnsItsParameter(body)
                        ? wrapper && host.Index == type.Index
                        : InlinedAccessorBodies.ParameterGetterField(body) is { } read
                            && string.Equals(read.Name, field.Name, StringComparison.Ordinal));
                if (s_traceAccessors)
                {
                    Console.Error.WriteLine(
                        $"[accessor-parameter] {host.Name}::{method.Name} {(factory ? "factory" : "get")} {field.Name} → {(body is null ? "no-body" : verified ? "yes" : "no")}");
                    if (body is not null && !verified)
                    {
                        Console.Error.WriteLine(SemanticDump.Render(body));
                    }
                }

                if (verified)
                {
                    _parameterAccessors.TryAdd(key, accessor);
                    return accessor;
                }
            }

            _parameterAccessors.TryAdd(key, null);
            return null;
        }
        finally
        {
            _parameterAccessorCycle.Value = activeParamAccessors;
        }
    }

    /// <summary>类型下标解出来就是 <paramref name="type"/> 自己（值类型或类）。</summary>
    private bool IsOwnType(int? typeIndex, TypeDefinition type) =>
        typeIndex is { } index
        && ResolveType(index) switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            _ => (TypeKey?)null
        } is { } resolved
        && TypeKey.SameDefinition(resolved, DefinitionKey(type));

    public MethodKey? FindTrivialAccessor(FieldKey field, bool isStatic, bool setter)
    {
        // 自动属性的后备字段与名字配对一致不折：发射端本来就把它写成属性名。
        if (AccessorBodyLifter is null
            || string.IsNullOrEmpty(field.Name)
            || field.Name.Contains("k__BackingField", StringComparison.Ordinal)
            || (MatchUniqueType(field.DeclaringType)
                ?? (LooksGeneric(field.DeclaringType) ? TryParsePrintedGenericDefinition(field.DeclaringType) : null)) is not { } type)
        {
            return null;
        }

        var key = (type.Index, field.Name, setter);
        if (_verifiedAccessors.TryGetValue(key, out var known))
        {
            return known;
        }

        // 正在找它（候选的本体里又读写了同一字段）：这次不折，也不缓存。
        var searching = _searchingAccessors.Value ?? ImmutableHashSet<(int Type, string Field, bool Setter)>.Empty;
        if (searching.Contains(key))
        {
            return null;
        }

        _searchingAccessors.Value = searching.Add(key);
        try
        {
            var found = SearchTrivialAccessor(type, field.Name, isStatic, setter);
            _verifiedAccessors.TryAdd(key, found);
            if (s_traceAccessors)
            {
                Console.Error.WriteLine(
                    $"[accessor-search] {type.Name}.{field.Name} {(isStatic ? "static " : string.Empty)}{(setter ? "set" : "get")}"
                    + $" @{field.DeclaringType.FullName}/{field.DeclaringType.Arguments.Length}"
                    + $" → {(found is { } method ? method.Name : "-")}");
            }

            return found;
        }
        finally
        {
            _searchingAccessors.Value = searching;
        }
    }

    /// <summary>
    /// 声明类型上同静态性、签名对得上的方法逐个提升，留下本体恰好读写这个字段的。
    /// 几个都是时语义一样，按非虚优先（虚的那个可能被派生类型改写）、再按名字对得上，同级取 token 小的。
    /// 静态字段在声明类型上找不到时再由内向外找各层外层：私有嵌套类的字段由外层的静态方法转出去
    /// （<c>public static T GetInstance() =&gt; HelperHolder.Helper;</c>）。
    /// </summary>
    private MethodKey? SearchTrivialAccessor(TypeDefinition type, string fieldName, bool isStatic, bool setter)
    {
        // 公开字段（外层也都公开）在哪儿都写得出来：使用处的类型认不出（闸门因此放行）时也不找。
        if (FieldNamed(type, fieldName) is not { } definition
            || IsStaticField(definition) != isStatic
            || FieldAccess(definition) == FieldAttributePublic && PubliclyVisible(type))
        {
            return null;
        }

        foreach (var host in isStatic ? EnclosingTypes(type) : [type])
        {
            if (SearchTrivialAccessor(host, type, definition, isStatic, setter) is { } found)
            {
                return found;
            }
        }

        return null;
    }

    private MethodKey? SearchTrivialAccessor(TypeDefinition host, TypeDefinition type, FieldDefinition definition, bool isStatic, bool setter)
    {
        var fieldName = definition.Name;
        MethodKey? best = null;
        var bestRank = -1;
        for (var index = host.Methods.Start; index < host.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var fact))
            {
                continue;
            }

            // 静态与否不知道（BCL 的方法表常没这一位）的也提升：本体自己会说（静态字段只认静态本体读）。
            var method = fact.Value;
            if (method.IsStatic is { } known && known != isStatic
                || method.GenericArity != 0
                || s_objectMembers.Contains(method.Name)
                // setter 不按返回类型筛：链式 setter 写完返回 this（config.enableUserPrivacyDialog(true)），本体核验认它。
                || (setter
                    ? method.Parameters.Count != 1 || !SameFieldParameterType(definition, method)
                    : method.Parameters.Count != 0 || !SameFieldReturnType(definition, method) && !ReturnsSupertypeOfField(definition, method)))
            {
                continue;
            }

            var stem = setter ? SetterStem(method.Name) : GetterStem(method.Name);
            var rank = (method.Slot is null ? 2 : 0) + (stem is not null && GetterNameMatches(stem, fieldName) ? 1 : 0);
            if (rank <= bestRank)
            {
                continue;
            }

            var accessor = new MethodKey(
                DeclaringTypeKey(host),
                method.Name,
                method.Token);
            // 静态本体读写的 T.f 要是这个字段自己的类型（同名字段别的类型也可能有）。
            if (AccessedField(accessor, setter, isStatic) is not { } accessed
                || !string.Equals(accessed.Name, fieldName, StringComparison.Ordinal)
                || isStatic && !TypeKey.SameDefinition(accessed.DeclaringType, DefinitionKey(type))
                    && MatchUniqueType(accessed.DeclaringType)?.Index != type.Index)
            {
                continue;
            }

            best = accessor;
            bestRank = rank;
        }

        return best;
    }

    /// <summary>
    /// getter 返回的是字段类型的基类 / 接口（<c>StringComparer Ordinal =&gt; s_ordinal</c>，字段是 OrdinalComparer）：
    /// 两边都是引用类型、字段类型能赋给返回类型。本体照样要核验恰好读这个字段。
    /// </summary>
    private bool ReturnsSupertypeOfField(FieldDefinition field, MethodDefinition method) =>
        field.TypeIndex is { } fieldIndex
        && method.ReturnTypeIndex is { } returnIndex
        && ResolveType(fieldIndex) is TypeConstraint.ManagedReference { Type: { } fieldType }
        && ResolveType(returnIndex) is TypeConstraint.ManagedReference { Type: { } returnType }
        && IsAssignableTo(fieldType, returnType) == true;

    /// <summary>访问器本体恰好读（setter：写）的那个字段；提升不了、或不止一次读写时为 null。按访问器缓存。</summary>
    private FieldKey? AccessedField(MethodKey accessor, bool setter, bool isStatic = false)
    {
        if (_accessedFields.TryGetValue((accessor, setter), out var known))
        {
            return known;
        }

        if (FastAccessorInspector is { } fastInspector)
        {
            var fast = fastInspector.Inspect(
                accessor,
                setter ? FastAccessorQueryKind.TrivialSetter : FastAccessorQueryKind.TrivialGetter,
                this,
                accessor.DeclaringType,
                expectedFieldName: null,
                isStatic: isStatic);
            if (fast.Verdict == FastAccessorVerdict.Rejected)
            {
                _accessedFields.TryAdd((accessor, setter), null);
                return null;
            }

            if (fast.Verdict == FastAccessorVerdict.ConfirmedField && fast.Field is { } confirmedField)
            {
                _accessedFields.TryAdd((accessor, setter), confirmedField);
                return confirmedField;
            }
        }

        if (AccessorBodyLifter is not { } lift || !TryEnterVerifyingAccessor(accessor, out var prevVerifying))
        {
            return null;
        }

        try
        {
            SemanticMethod? body;
            try
            {
                body = lift(accessor);
            }
            catch (Exception exception) when (
                exception is KeyNotFoundException
                    or InvalidDataException
                    or NotSupportedException
                    or InvalidOperationException)
            {
                body = null;
            }

            var field = body is null
                ? null
                : setter
                    ? InlinedAccessorBodies.TrivialSetterField(body)
                    : InlinedAccessorBodies.TrivialGetterField(body);
            _accessedFields.TryAdd((accessor, setter), field);
            if (s_traceAccessors)
            {
                Console.Error.WriteLine(
                    $"[accessor-body] {accessor.DeclaringType.Name}::{accessor.Name} {(setter ? "set" : "get")} → "
                    + (body is null ? "no-body" : field is { } accessed ? accessed.Name : "not-trivial"));
                if (body is not null && field is null)
                {
                    Console.Error.WriteLine(SemanticDump.Render(body));
                }
            }

            return field;
        }
        finally
        {
            LeaveVerifyingAccessor(prevVerifying);
        }
    }

    private FieldDefinition? FieldNamed(TypeDefinition type, string fieldName)
    {
        for (var index = type.Fields.Start; index < type.Fields.End; index++)
        {
            if (_facts.Fields.TryGetValue(index, out var field)
                && string.Equals(field.Value.Name, fieldName, StringComparison.Ordinal))
            {
                return field.Value;
            }
        }

        return null;
    }

    private ushort? AccessorSlot(MethodKey accessor)
    {
        if (MatchUniqueType(accessor.DeclaringType) is not { } type)
        {
            return null;
        }

        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var method)
                && method.Value.Token == accessor.Token
                && string.Equals(method.Value.Name, accessor.Name, StringComparison.Ordinal))
            {
                return method.Value.Slot;
            }
        }

        return null;
    }

    private List<TypeDefinition> EnclosingTypes(TypeDefinition site)
    {
        var chain = new List<TypeDefinition> { site };
        var seen = new HashSet<int> { site.Index };
        var current = site;
        while (current.DeclaringTypeIndex is { } outer
            && seen.Add(outer)
            && _facts.Types.TryGetValue(outer, out var fact))
        {
            current = fact.Value;
            chain.Add(current);
        }

        return chain;
    }

    /// <summary>
    /// protected 实例访问（C# 规范 §7.5.4）：接收者的静态类型必须是访问发生的那个派生类型或其派生。
    /// 接收者类型不明时不认。
    /// </summary>
    private bool ReceiverWithin(TypeConstraint? receiverType, TypeDefinition site) =>
        receiverType is TypeConstraint.ManagedReference { Type: { } receiver }
        && IsAssignableTo(receiver, DefinitionKey(site)) == true;

    private static TypeKey DefinitionKey(TypeDefinition type) =>
        new(type.AssemblyName, type.Namespace ?? string.Empty, type.Name);

    private static bool SameAssemblyName(string? left, string? right) =>
        !string.IsNullOrEmpty(left)
        && !string.IsNullOrEmpty(right)
        && string.Equals(StripDll(left), StripDll(right), StringComparison.OrdinalIgnoreCase);

    private static string StripDll(string? name) =>
        name is null
            ? string.Empty
            : name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
                ? name[..^4]
                : name;
}
