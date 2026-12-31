using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 反内联的外部事实：访问掩码、类型嵌套 / 继承 / 程序集关系来自 global-metadata；候选方法的代码地址
/// 来自同一二进制（script.json 的地址表是 methodPointers / genericMethodPointers 按实例化展开的结果）；
/// 模板体由本会话惰性提升、按地址缓存。会话构造完管道之后再 <see cref="Attach"/>。
/// </summary>
internal sealed class CalleeTemplateResolver : ICalleeOutliningFacts
{
    private const int MaxCandidateBytes = 640;
    private const int MaxMemberBodyBytes = 1024;
    private const int MaxLiftBytes = 2048;
    private const int MaxCandidates = 16;

    /// <summary>候选声明类型的上限（成员声明类型、外层、嵌在里面的类型合计）：嵌套类型多的类（一堆状态机 / 显示类）不逐个枚举到底。</summary>
    private const int MaxNestedOwners = 32;
    private const int MaxNesting = 2;

    // ECMA-335 II.23.1.10 MethodAttributes / II.23.1.11 MethodImplAttributes / II.23.1.15 TypeAttributes
    private const int MethodAccessMask = 0x0007;
    private const int MethodStatic = 0x0010;
    private const int MethodFinal = 0x0020;
    private const int MethodVirtual = 0x0040;
    private const int MethodAbstract = 0x0400;
    private const int MethodRtSpecialName = 0x1000;
    private const int ImplAggressiveInlining = 0x0100;
    private const uint TypeSealed = 0x0100;
    private const int FieldAccessMask = 0x0007;
    private const int FieldInitOnly = 0x0020;
    private const int FieldStatic = 0x0010;

    private readonly FactDbSemanticAdapters _adapters;
    private readonly FactDb _facts;
    private readonly MetadataMemberModel? _model;
    private readonly IMethodBoundaryProvider _boundaries;
    private readonly Dictionary<(string Image, uint Token), List<ScriptMethodRecord>> _records = [];
    // 按 token 分开记：FieldKey 的相等把「一边没有 token」算作同一个字段，带 token 解出来的结果不能让同名、没带 token 的键捡走
    // （声明类型的键只有短名时，那可能是另一个同名嵌套类型的字段）。
    private readonly Dictionary<(TypeKey Owner, string Name, uint? Token), OutliningMember?> _fields = [];
    private readonly Dictionary<MethodKey, OutliningMember?> _methods = [];
    private readonly Dictionary<MethodKey, int?> _callerTypes = [];
    private readonly ConcurrentDictionary<ulong, SemanticMethod?> _bodies;
    private readonly ConcurrentDictionary<ulong, Structuring.StructuredStatement.Block?> _structuredBodies;
    private readonly Dictionary<ulong, ScriptMethodRecord> _byAddress = [];
    private readonly Dictionary<int, ImmutableArray<OutliningMember>?> _pure = [];
    private readonly Dictionary<(int Caller, string Trigger, string Receiver), IReadOnlyList<OutliningCandidate>> _candidates = [];
    private Dictionary<(string Assembly, string Namespace), List<TypeDefinition>>? _typesByAssemblyAndNamespace;
    private readonly HashSet<ulong> _lifting = [];
    private readonly bool _modelMatches;
    private readonly Dictionary<string, ImmutableHashSet<string>> _friendAssembliesByImage = new(StringComparer.OrdinalIgnoreCase);
    private readonly INativeStubInspector _stubInspector;
    private NativeDecompilerSession? _session;

    public CalleeTemplateResolver(
        FactDbSemanticAdapters adapters,
        MetadataMemberModel? model,
        IMethodBoundaryProvider boundaries,
        IEnumerable<ScriptMethodRecord> records,
        ConcurrentDictionary<ulong, SemanticMethod?>? sharedBodies = null,
        ConcurrentDictionary<ulong, Structuring.StructuredStatement.Block?>? sharedStructuredBodies = null)
    {
        _adapters = adapters;
        _facts = adapters.OutliningFacts;
        _model = model;
        _boundaries = boundaries;
        _bodies = sharedBodies ?? new();
        _structuredBodies = sharedStructuredBodies ?? new();
        if (model is not null && adapters.CustomAttributes is { } attributes)
        {
            foreach (var (imageIndex, friends) in attributes.GetInternalsVisibleTo())
            {
                if (imageIndex >= 0 && imageIndex < model.Images.Length && !friends.IsEmpty)
                {
                    _friendAssembliesByImage[TrimDll(model.Images[imageIndex].Name)] = friends;
                }
            }
        }
        foreach (var record in records)
        {
            if (record.Address == 0 || record.Token is not { } token)
            {
                continue;
            }

            var key = (TrimDll(record.ImageName), token);
            if (!_records.TryGetValue(key, out var list))
            {
                _records[key] = list = [];
            }

            list.Add(record);
        }

        // 成员表与事实库按同一张 metadata 表编号；抽查名字，对不上就不用标志位（不触发）。
        _modelMatches = model is not null
            && model.Methods.Length > 0
            && _facts.Methods.TryGetValue(model.Methods.Length / 2, out var probe)
            && string.Equals(probe.Value.Name, model.Methods[model.Methods.Length / 2].Name, StringComparison.Ordinal);
        _stubInspector = adapters.AbiDescriptor.Architecture == TargetArchitecture.Arm64
            ? Arm64NativeStubInspector.Instance
            : new DecodedNativeStubInspector(adapters.AbiDescriptor);
    }

    private static readonly int TraceLevel =
        int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_TRACE_OUTLINE"), out var level) ? level : 0;

    internal int ActiveNestingCount => _lifting.Count;

    public void Attach(NativeDecompilerSession session) =>
        _session = session ?? throw new ArgumentNullException(nameof(session));

    // ---- 成员定位 ----

    public OutliningMember? ResolveField(FieldKey field)
    {
        var cacheKey = (field.DeclaringType, field.Name, field.Token);
        if (_fields.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        OutliningMember? result = null;
        OutliningMember Member(TypeDefinition definition, FieldDefinition found)
        {
            var model = found.TypeIndex is { } typeIndex ? _adapters.OutliningTypeModel(typeIndex) : null;
            return new OutliningMember(
                definition.Index,
                found.Index,
                false,
                model is null ? -1 : model.Attributes & FieldAccessMask,
                found.Name,
                IsInitOnly: model is not null && (model.Attributes & FieldInitOnly) != 0);
        }

        // 键上的 token 就是字段的身份：声明类型的键按名字说不清是哪个类型（同名的嵌套类型）时也找得到。
        if (field.Token is { } exactToken
            && _adapters.OutliningFieldByToken(field.DeclaringType.Assembly, exactToken) is { } exact
            && string.Equals(exact.Name, field.Name, StringComparison.Ordinal)
            && _adapters.OutliningTypeAt(exact.DeclaringTypeIndex) is { } declaring)
        {
            result = Member(declaring, exact);
        }
        else if (_adapters.OutliningType(field.DeclaringType) is { } owner)
        {
            foreach (var type in TypeChain(owner.Index))
            {
                if (_adapters.OutliningTypeAt(type) is not { } definition)
                {
                    break;
                }

                for (var index = definition.Fields.Start; index < definition.Fields.End && result is null; index++)
                {
                    if (!_facts.Fields.TryGetValue(index, out var fact)
                        || !string.Equals(fact.Value.Name, field.Name, StringComparison.Ordinal)
                        || (field.Token is { } token && fact.Value.Token is { } own && own != token))
                    {
                        continue;
                    }

                    result = Member(definition, fact.Value);
                }

                if (result is not null)
                {
                    break;
                }
            }
        }

        _fields[cacheKey] = result;
        return result;
    }

    public OutliningMember? ResolveMethod(MethodKey method)
    {
        if (_methods.TryGetValue(method, out var cached))
        {
            return cached;
        }

        var definition = FindMethodDefinition(method);
        OutliningMember? result = null;
        if (definition is not null)
        {
            var access = _modelMatches && definition.Index < _model!.Methods.Length
                ? _model.Methods[definition.Index].Flags & MethodAccessMask
                : -1;
            result = new OutliningMember(definition.DeclaringTypeIndex, definition.Index, true, access, definition.Name, definition.Slot);
        }

        _methods[method] = result;
        return result;
    }

    private MethodDefinition? FindMethodDefinition(MethodKey method)
    {
        if (method.Token is { } token && !string.IsNullOrEmpty(method.Name))
        {
            var matches = _facts.FindMethods(token, method.Name)
                .Select(fact => fact.Value)
                .Where(definition => string.IsNullOrEmpty(method.DeclaringType.Assembly)
                    || SameAssembly(_adapters.OutliningAssembly(definition.DeclaringTypeIndex), method.DeclaringType.Assembly))
                .ToArray();
            if (matches.Length == 1)
            {
                return matches[0];
            }
        }

        // 没有 token（getter 映射等折叠新造的调用）：声明类型上同名方法唯一才算。
        if (_adapters.OutliningType(method.DeclaringType) is not { } owner)
        {
            return null;
        }

        MethodDefinition? found = null;
        for (var index = owner.Methods.Start; index < owner.Methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var fact)
                && string.Equals(fact.Value.Name, method.Name, StringComparison.Ordinal))
            {
                if (found is not null)
                {
                    return null;
                }

                found = fact.Value;
            }
        }

        return found;
    }

    // ---- ECMA-335 II.8.5.3.2 可访问性 ----

    public bool? IsAccessible(MethodKey caller, OutliningMember member) =>
        CallerType(caller) is { } type ? AccessibleFrom(type, member) : null;

    public bool? IsTypeAccessible(MethodKey caller, TypeKey type) =>
        CallerType(caller) is { } site && _adapters.OutliningType(type) is { } definition
            ? TypeAccessibleFrom(site, definition.Index)
            : null;

    public bool? IsWritable(MethodKey caller, OutliningMember member) =>
        member.IsInitOnly && !(caller.Name is ".ctor" or ".cctor" && CallerType(caller) == member.DeclaringType)
            ? false
            : IsAccessible(caller, member);

    private bool? AccessibleFrom(int type, OutliningMember member)
    {
        if (member.AccessMask < 0)
        {
            return null;
        }

        var target = member.DeclaringType;
        var accessible = member.AccessMask switch
        {
            6 => true,
            0 or 1 => SameOrNested(type, target),
            2 => SameOrNested(type, target) || (Family(type, target) && SameAssembly(type, target)),
            3 => SameOrNested(type, target) || SameAssembly(type, target),
            4 => Family(type, target),
            5 => Family(type, target) || SameAssembly(type, target),
            _ => (bool?)null
        };
        return accessible == true ? TypeAccessibleFrom(type, target) : accessible;
    }

    /// <summary>
    /// 成员再公开，声明它的类型（或包住它的某一层）访问不到也用不了：<c>Yodo1JSON.Parser.Parse</c> 的 Parser 是 private 嵌套类。
    /// 最外层是 internal（可见性位 0）的，别的程序集也用不了（System 的 <c>SystemNetworkCredential</c>）；程序集名缺失的不设限。
    /// </summary>
    private bool TypeAccessibleFrom(int type, int target)
    {
        var seen = new HashSet<int>();
        for (int? current = target; current is { } index && seen.Add(index); current = _adapters.OutliningTypeAt(index)?.DeclaringTypeIndex)
        {
            if (_adapters.OutliningTypeAt(index) is { DeclaringTypeIndex: null, Visibility: 0 }
                && OtherAssembly(type, index))
            {
                return false;
            }

            if (_adapters.OutliningTypeAt(index) is { DeclaringTypeIndex: { } outer, Visibility: var visibility }
                && visibility switch
                {
                    3 => !SameOrNested(type, outer),
                    4 => !Family(type, outer),
                    5 => !SameAssembly(type, index),
                    6 => !(Family(type, outer) && SameAssembly(type, index)),
                    7 => !(Family(type, outer) || SameAssembly(type, index)),
                    _ => false
                })
            {
                return false;
            }
        }

        return true;
    }

    public bool IsStrictSubclass(MethodKey caller, int typeIndex) =>
        CallerType(caller) is { } type
        && type != typeIndex
        && TypeChain(type).Skip(1).Contains(typeIndex);

    public bool IsNearestBaseImplementation(MethodKey caller, OutliningMember candidate)
    {
        if (CallerType(caller) is not { } type)
        {
            return false;
        }

        foreach (var index in TypeChain(type).Skip(1))
        {
            if (index == candidate.DeclaringType)
            {
                return true;
            }

            if (_adapters.OutliningTypeAt(index) is not { } definition)
            {
                return false;
            }

            for (var method = definition.Methods.Start; method < definition.Methods.End; method++)
            {
                if (_facts.Methods.TryGetValue(method, out var fact)
                    && string.Equals(fact.Value.Name, candidate.Name, StringComparison.Ordinal)
                    && (fact.Value.Slot is null || candidate.Slot is null || fact.Value.Slot == candidate.Slot))
                {
                    // 中间类型自己声明了同名方法（覆写或隐藏）：base.M() 会先落到它。
                    return false;
                }
            }
        }

        return false;
    }

    private int? CallerType(MethodKey caller)
    {
        if (_callerTypes.TryGetValue(caller, out var cached))
        {
            return cached;
        }

        var result = FindMethodDefinition(caller)?.DeclaringTypeIndex
            ?? _adapters.OutliningType(caller.DeclaringType)?.Index;
        _callerTypes[caller] = result;
        return result;
    }

    /// <summary>C 是 D 本身，或嵌套在 D 里（任意层）。</summary>
    private bool SameOrNested(int type, int target)
    {
        var seen = new HashSet<int>();
        for (int? current = type; current is { } index && seen.Add(index); current = _adapters.OutliningTypeAt(index)?.DeclaringTypeIndex)
        {
            if (index == target)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>C 或包住 C 的某一层类型就是 D 或派生自 D。</summary>
    private bool Family(int type, int target)
    {
        var seen = new HashSet<int>();
        for (int? current = type; current is { } index && seen.Add(index); current = _adapters.OutliningTypeAt(index)?.DeclaringTypeIndex)
        {
            if (TypeChain(index).Contains(target))
            {
                return true;
            }
        }

        return false;
    }

    private bool SameAssembly(int type, int target) =>
        CanAccessInternals(_adapters.OutliningAssembly(type), _adapters.OutliningAssembly(target));

    private bool OtherAssembly(int type, int target) =>
        _adapters.OutliningAssembly(type) is { Length: > 0 } left
        && _adapters.OutliningAssembly(target) is { Length: > 0 } right
        && !CanAccessInternals(left, right);

    private bool CanAccessInternals(string callerAssembly, string targetAssembly)
    {
        if (SameAssembly(callerAssembly, targetAssembly))
        {
            return true;
        }

        return !string.IsNullOrEmpty(callerAssembly)
            && !string.IsNullOrEmpty(targetAssembly)
            && _friendAssembliesByImage.TryGetValue(TrimDll(targetAssembly), out var friends)
            && FriendAssemblies.Grants(friends, callerAssembly);
    }

    private static bool SameAssembly(string left, string right) =>
        !string.IsNullOrEmpty(left)
        && !string.IsNullOrEmpty(right)
        && string.Equals(TrimDll(left), TrimDll(right), StringComparison.OrdinalIgnoreCase);

    private static string TrimDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name[..^4] : name;

    /// <summary>
    /// 访问不到的静态字段（internal 的类型或成员）被内联进来时，那个访问器不一定在字段的声明类型上：
    /// <c>CredentialCache.DefaultCredentials</c> 的体是 <c>return SystemNetworkCredential.defaultCredential;</c>，
    /// SystemNetworkCredential 是 internal，公开的访问器在同一程序集的另一个类型上（g3 VoodooWebProxy 的 CS0122）。
    /// 同一镜像里找无参的静态方法（Candidate 再要求从调用方访问得到），返回类型是字段的类型、它的某个基类（不含 object）或这些类型实现的接口；
    /// 体是不是读这个字段由随后的 TouchOf 与模板比对决定，这里只按签名收窄。
    /// </summary>
    private IEnumerable<OutliningCandidate> CrossTypeAccessors(MethodKey caller, OutliningMember trigger)
    {
        if (_model is null
            || trigger.Index < 0
            || trigger.Index >= _model.Fields.Length
            || _adapters.OutliningTypeModel(_model.Fields[trigger.Index].TypeIndex) is not { TypeDefinitionIndex: { } fieldType }
            || _model.Images.FirstOrDefault(image => trigger.DeclaringType >= image.TypeStart && trigger.DeclaringType < image.TypeStart + image.TypeCount) is not { } image)
        {
            yield break;
        }

        var accepted = new HashSet<int>();
        foreach (var type in TypeChain(fieldType))
        {
            if (_model.TypeAt(type) is not { } members || members is { Namespace: "System", Name: "Object" })
            {
                continue;
            }

            accepted.Add(type);
            for (var slot = members.Interfaces.Start; slot < members.Interfaces.End && slot < _model.InterfaceTypeIndices.Length; slot++)
            {
                if (_adapters.OutliningTypeModel(_model.InterfaceTypeIndices[slot]) is { TypeDefinitionIndex: { } implemented })
                {
                    accepted.Add(implemented);
                }
            }
        }

        for (var type = image.TypeStart; type < image.TypeStart + image.TypeCount; type++)
        {
            if (type == trigger.DeclaringType || _adapters.OutliningTypeAt(type) is not { } definition)
            {
                continue;
            }

            for (var index = definition.Methods.Start; index < definition.Methods.End && index < _model.Methods.Length; index++)
            {
                var method = _model.Methods[index];
                if ((method.Flags & MethodStatic) != 0
                    && method.ParameterCount == 0
                    && _adapters.OutliningTypeModel(method.ReturnTypeIndex) is { TypeDefinitionIndex: { } returned }
                    && accepted.Contains(returned)
                    && Candidate(caller, definition, index, null, returning: true) is { IsOverridable: false } candidate)
                {
                    yield return candidate;
                }
            }
        }
    }

    /// <summary>自己 + 基类链（泛型基类经 GENERICINST 落回定义）。</summary>
    private List<int> TypeChain(int type)
    {
        var chain = new List<int>();
        var seen = new HashSet<int>();
        int? current = type;
        while (current is { } index && seen.Add(index) && _adapters.OutliningTypeAt(index) is { } definition)
        {
            chain.Add(index);
            current = definition.ParentTypeIndex;
            if (current is null
                && definition.ParentTypeSpecIndex is { } spec
                && _adapters.OutliningTypeModel(spec) is { } model)
            {
                current = model.TypeDefinitionIndex ?? model.GenericDefinitionIndex;
            }
        }

        return chain;
    }

    // ---- 候选 ----

    public IReadOnlyList<OutliningCandidate> Candidates(
        MethodKey caller,
        OutliningMember trigger,
        SemanticExpression? receiver)
    {
        if (!_modelMatches || CallerType(caller) is not { } callerType)
        {
            return [];
        }

        var receiverType = ReceiverType(receiver);
        var key = (callerType, trigger.Identity, receiverType?.ToString() + "|" + string.Join(",", receiverType?.Arguments.Select(argument => argument.ToString()) ?? []));
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var result = new List<OutliningCandidate>();
        foreach (var definition in CandidateOwners(trigger, receiverType))
        {
            for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
            {
                if (Candidate(caller, definition, index, receiverType) is { } candidate)
                {
                    result.Add(candidate);
                }
            }
        }

        var ordered = result
            .Select(candidate => (Candidate: candidate, Touch: TouchOf(candidate, trigger)))
            .Where(item => item.Touch != CandidateTouch.No)
            .OrderByDescending(item => item.Touch)
            .ThenByDescending(item => item.Candidate.AggressiveInlining)
            .ThenBy(item => item.Candidate.CodeBytes)
            .ThenBy(item => item.Candidate.Member.Index)
            .Select(item => item.Candidate)
            .Take(MaxCandidates)
            .ToArray();
        _candidates[key] = ordered;
        if (TraceLevel >= 2)
        {
            Console.Error.WriteLine(
                $"[outline] 候选集 {trigger.Name}（接收者 {receiverType?.ToString() ?? "-"}<{string.Join(",", receiverType?.Arguments.Select(argument => argument.Name) ?? [])}>）：{ordered.Length} 个");
        }

        return ordered;
    }

    /// <inheritdoc cref="ICalleeOutliningFacts.ReturningMethods"/>
    public IReadOnlyList<OutliningCandidate> ReturningMethods(MethodKey caller, OutliningMember trigger, SemanticExpression? receiver)
    {
        if (!_modelMatches || CallerType(caller) is not { } callerType)
        {
            return [];
        }

        var receiverType = ReceiverType(receiver);
        var key = (callerType, "returning:" + trigger.Identity, receiverType?.ToString() + "|" + string.Join(",", receiverType?.Arguments.Select(argument => argument.ToString()) ?? []));
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var result = new List<OutliningCandidate>();
        foreach (var definition in CandidateOwners(trigger, receiverType))
        {
            for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
            {
                // 字段和方法分表编号，仅排除作为触发点的方法本身。
                if ((!trigger.IsMethod || index != trigger.Index)
                    && Candidate(caller, definition, index, receiverType, returning: true) is { IsOverridable: false } candidate)
                {
                    result.Add(candidate);
                }
            }
        }

        IEnumerable<OutliningCandidate> Ordered(IEnumerable<OutliningCandidate> candidates) => candidates
            .Select(candidate => (Candidate: candidate, Touch: TouchOf(candidate, trigger)))
            .Where(item => item.Touch != CandidateTouch.No)
            .OrderByDescending(item => item.Touch)
            .ThenBy(item => item.Candidate.CodeBytes)
            .ThenBy(item => item.Candidate.Member.Index)
            .Select(item => item.Candidate);

        var ordered = Ordered(result);
        // 别的程序集里访问不到的静态字段，导出放宽不了，源码只能经那个程序集里某个公开的访问器读到（见 CrossTypeAccessors）；
        // 排在声明类型自己的候选后面。
        if (!trigger.IsMethod && receiverType is null && IsAccessible(caller, trigger) == false && OtherAssembly(callerType, trigger.DeclaringType))
        {
            ordered = ordered.Concat(Ordered(CrossTypeAccessors(caller, trigger)));
        }

        var taken = ordered.Take(MaxCandidates).ToArray();
        _candidates[key] = taken;
        if (TraceLevel >= 2)
        {
            Console.Error.WriteLine(
                $"[outline] 有返回值的候选集 {trigger.Name}：{taken.Length} 个（{string.Join(", ", taken.Select(candidate => candidate.Method.DeclaringType.Name + "." + candidate.Method.Name))}）");
        }

        return taken;
    }

    /// <summary>
    /// 候选方法的声明类型：成员声明类型，加上接收者静态类型到它的那段继承链，成员都要从那里访问得到。
    /// 虚方法再往上走：调到的是覆写，内联进来的方法体在声明这个槽的基类上（<c>UpdateBase.Dispose</c> 里的 <c>OnDispose()</c>，调用方按接收者定成了 <c>Effect.OnDispose</c>）。
    /// </summary>
    private IEnumerable<TypeDefinition> CandidateOwners(OutliningMember trigger, TypeKey? receiverType)
    {
        var types = new List<int> { trigger.DeclaringType };
        var nestedOwners = new HashSet<int>();
        // 包住成员声明类型的那几层：私有嵌套类型的成员只有外层的方法碰得到（<c>Yodo1JSON.Deserialize</c> 里的 <c>Parser.Parse</c>）。
        for (var outer = _adapters.OutliningTypeAt(trigger.DeclaringType)?.DeclaringTypeIndex; outer is { } index && !types.Contains(index); outer = _adapters.OutliningTypeAt(index)?.DeclaringTypeIndex)
        {
            types.Add(index);
        }

        // 嵌在成员声明类型里面的类型：私有成员的可访问域是声明类型的整段程序文本，嵌套类型也在其中（C# 规范「可访问域」）——
        // `UniTask<T>.Awaiter.GetResult` 读的是外层 `UniTask<T>` 的私有字段 source / result / token，内联进调用方之后触发点落在外层的成员上。
        if (_model is { } model)
        {
            for (var next = 0; next < types.Count && types.Count < MaxNestedOwners; next++)
            {
                if (next > 0 && !nestedOwners.Contains(types[next]) || model.TypeAt(types[next]) is not { } outerType)
                {
                    continue;
                }

                for (var entry = outerType.NestedTypes.Start; entry < outerType.NestedTypes.End && types.Count < MaxNestedOwners; entry++)
                {
                    if (entry >= 0 && entry < model.NestedTypeIndices.Length && model.NestedTypeIndices[entry] is var nested && !types.Contains(nested))
                    {
                        types.Add(nested);
                        nestedOwners.Add(nested);
                    }
                }
            }
        }

        if (receiverType is { } static_ && _adapters.OutliningType(static_) is { } receiverDefinition)
        {
            foreach (var type in TypeChain(receiverDefinition.Index))
            {
                if (type == trigger.DeclaringType)
                {
                    break;
                }

                types.Add(type);
            }
        }

        foreach (var type in types.Distinct())
        {
            // 候选的体要碰得到触发成员：成员从候选的声明类型必须可访问。
            if (_adapters.OutliningTypeAt(type) is { } definition && AccessibleFrom(type, trigger) == true)
            {
                yield return definition;
            }
        }

        if (trigger is not { IsMethod: true, Slot: { } slot })
        {
            yield break;
        }

        foreach (var type in TypeChain(trigger.DeclaringType).Skip(1))
        {
            if (_adapters.OutliningTypeAt(type) is not { } parent
                || !Enumerable.Range(parent.Methods.Start, Math.Max(parent.Methods.End - parent.Methods.Start, 0))
                    .Any(index => _facts.Methods.TryGetValue(index, out var fact) && fact.Value.Slot == slot && fact.Value.Name == trigger.Name))
            {
                yield break;
            }

            yield return parent;
        }
    }

    internal enum CandidateTouch
    {
        No,
        Unknown,
        Direct,
        // 入口处的 x0（实例方法的 this、静态方法的第一个实参）上的读写：同一位移经别的基址读（委托对象的 `[x8, #0x40]`）只是 Direct。
        Receiver
    }

    /// <summary>
    /// 候选的机器码碰不碰触发成员：字段按位移扫读写和取址，方法按目标扫 <c>bl</c> / <c>b</c>。扫一遍指令，不用提升候选。
    /// 上限要在这之后才截：小方法多于上限的类（BattleManager），先按体积截断会把真正碰这个成员的候选截掉，模板再对也比不到（<c>StopSound</c> 的体留在了调用方）。
    /// 字段扫不到就是没碰（泛型类的布局按实参变，不算）。方法扫不到说明不了什么：泛型方法的实例、经寄存器的调用都不在这张目标表里，只是排在后面。
    /// </summary>
    private CandidateTouch TouchOf(OutliningCandidate candidate, OutliningMember trigger)
    {
        if (_session is null
            || _adapters.OutliningTypeAt(trigger.DeclaringType) is not { } owner
            || _model?.TypeAt(trigger.DeclaringType) is not { GenericContainerIndex: < 0 })
        {
            return CandidateTouch.Unknown;
        }

        HashSet<ulong>? targets = null;
        var offset = 0L;
        if (trigger.IsMethod)
        {
            if (trigger.Index >= _model.Methods.Length
                || !_records.TryGetValue((TrimDll(owner.AssemblyName), _model.Methods[trigger.Index].Token), out var records))
            {
                return CandidateTouch.Unknown;
            }

            targets = records.Select(record => record.Address).ToHashSet();
        }
        else if (_facts.Fields.TryGetValue(trigger.Index, out var field) && field.Value.Offset is { } known and >= 0)
        {
            offset = known;
        }
        else
        {
            return CandidateTouch.Unknown;
        }

        var objectHeaderBytes = checked((int)((_adapters as IRuntimeStructureFacts)?.RuntimeLayout?.ObjectHeaderSize
            ?? _adapters.AbiDescriptor.Abi.ObjectHeaderBytes));
        return _stubInspector.ClassifyFieldOrCallTouch(
            _session,
            candidate,
            offset,
            objectHeaderBytes,
            targets);
    }

    /// <inheritdoc cref="ICalleeOutliningFacts.BaseType"/>
    public TypeKey? BaseType(TypeKey type) =>
        _adapters.OutliningType(type) is { } definition && TypeChain(definition.Index) is [_, var parent, ..]
            ? _adapters.OutliningTypeKey(parent)
            : null;

    /// <inheritdoc cref="ICalleeOutliningFacts.Constructors"/>
    public IReadOnlyList<OutliningCandidate> Constructors(MethodKey caller, TypeKey type)
    {
        if (!_modelMatches
            || CallerType(caller) is not { } callerType
            || _adapters.OutliningType(type) is not { } definition)
        {
            return [];
        }

        var key = (callerType, "ctor:" + definition.Index.ToString(System.Globalization.CultureInfo.InvariantCulture),
            type.ToString() + "|" + string.Join(",", type.Arguments.Select(argument => argument.ToString())));
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var result = new List<OutliningCandidate>();
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (Candidate(caller, definition, index, type, constructor: true) is { } candidate)
            {
                result.Add(candidate);
            }
        }

        // 体大的先试：写得多的构造更具体（空的默认构造留到最后）。
        var ordered = result.OrderByDescending(candidate => candidate.CodeBytes).ToArray();
        _candidates[key] = ordered;
        return ordered;
    }

    public IReadOnlyList<OutliningCandidate> StaticFunctions(MethodKey caller, TypeKey type)
    {
        if (!_modelMatches
            || CallerType(caller) is not { } callerType
            || _adapters.OutliningType(type) is not { } definition)
        {
            return [];
        }

        var key = (callerType, "static:" + definition.Index.ToString(System.Globalization.CultureInfo.InvariantCulture), type.ToString());
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var result = new List<OutliningCandidate>();
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            // 与转发包装同一套筛选：有返回值的静态方法，可访问、没有 ref 形参、体量小。
            if (Candidate(caller, definition, index, null, forwarder: true) is { } candidate)
            {
                result.Add(candidate);
            }
        }

        _candidates[key] = result;
        return result;
    }

    public MethodKey? NamedGetter(MethodKey caller, OutliningMember field, TypeKey owner)
    {
        if (!_modelMatches || CallerType(caller) is null || field.IsMethod || _adapters.OutliningTypeAt(field.DeclaringType) is not { } definition)
        {
            return null;
        }

        static string Plain(string name) =>
            (name.StartsWith("m_", StringComparison.Ordinal) ? name[2..] : name.TrimStart('_')).ToLowerInvariant();

        var plain = Plain(field.Name);
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (index < _model!.Methods.Length
                && _facts.Methods.TryGetValue(index, out var fact)
                && fact.Value.Parameters.Count == 0
                && fact.Value.Name.StartsWith("get_", StringComparison.Ordinal)
                && Plain(fact.Value.Name[4..]) == plain
                && IsAccessible(caller, new OutliningMember(definition.Index, index, true, _model.Methods[index].Flags & MethodAccessMask, fact.Value.Name)) == true)
            {
                return new MethodKey(owner, fact.Value.Name, fact.Value.Token);
            }
        }

        return null;
    }

    public bool IsAbstractType(TypeKey type) =>
        _modelMatches
        && _adapters.OutliningType(type) is { } definition
        && _model!.TypeAt(definition.Index) is { } model
        && (model.Flags & 0x80) != 0;

    public IReadOnlyList<ImmutableArray<string>> DeclaredConstructorParameters(MethodKey caller, TypeKey type)
    {
        if (!_modelMatches || CallerType(caller) is null || _adapters.OutliningType(type) is not { } definition)
        {
            return [];
        }

        var result = new List<ImmutableArray<string>>();
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (index >= _model!.Methods.Length || !_facts.Methods.TryGetValue(index, out var fact))
            {
                continue;
            }

            var flags = _model.Methods[index].Flags;
            if (fact.Value.Name == ".ctor"
                && (flags & MethodStatic) == 0
                && !fact.Value.ParameterNames.IsDefaultOrEmpty
                && IsAccessible(caller, new OutliningMember(definition.Index, index, true, flags & MethodAccessMask, fact.Value.Name)) == true)
            {
                result.Add(fact.Value.ParameterNames);
            }
        }

        return result;
    }

    public OutliningCandidate? IdentityGetter(MethodKey caller, TypeKey owner, TypeKey result)
    {
        if (!_modelMatches || CallerType(caller) is null || _adapters.OutliningType(owner) is not { } definition)
        {
            return null;
        }

        if (_session is null)
        {
            return null;
        }

        OutliningCandidate? found = null;
        for (var index = Math.Max(0, definition.Methods.Start); index < definition.Methods.End; index++)
        {
            // 体是一条纯 ret（x0 / 首参寄存器原样带回，返回的就是 this）。
            if (Candidate(caller, definition, index, null, returning: true) is { IsStatic: false, IsOverridable: false } candidate
                && _stubInspector.IsIdentityReturnStub(_session, candidate)
                && _facts.Methods.TryGetValue(index, out var fact)
                && fact.Value.Parameters.Count == 0
                && fact.Value.ReturnTypeIndex is { } returned
                && _adapters.OutliningTypeModel(returned) is { TypeDefinitionIndex: { } returnedDefinition }
                && _adapters.OutliningTypeKey(returnedDefinition) is { } key
                && TypeKey.SameDefinition(key, result))
            {
                if (found is not null)
                {
                    return null;
                }

                found = candidate;
            }
        }

        return found;
    }

    public IReadOnlyList<OutliningCandidate> ValueMethods(MethodKey caller, TypeKey type)
    {
        if (!_modelMatches
            || CallerType(caller) is not { } callerType
            || _adapters.OutliningType(type) is not { } definition
            || _adapters.IsValueType(type) != true)
        {
            return [];
        }

        var key = (callerType, "value:" + definition.Index.ToString(System.Globalization.CultureInfo.InvariantCulture), type.ToString());
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var result = new List<OutliningCandidate>();
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (Candidate(caller, definition, index, null, forwarder: false, valueMethod: true) is { } candidate)
            {
                result.Add(candidate);
            }
        }

        _candidates[key] = result;
        return result;
    }

    /// <inheritdoc />
    public bool MayBeValueFunctionTemplate(OutliningCandidate candidate)
    {
        if (!_modelMatches
            || candidate.Member.Index < 0
            || !_facts.Methods.TryGetValue(candidate.Member.Index, out var fact))
        {
            return true;
        }

        var def = fact.Value;
        if (def.ReturnTypeIndex is not { } retIndex || _adapters.OutliningTypeModel(retIndex) is not { } retModel)
        {
            return false;
        }

        // ValueFunctionTemplates.Extract 仅接受返回 float/double 或全同宽浮点字段值类型（Vector2/3/4/Quaternion/Color/Matrix4x4 等）的方法；
        // 直接排除 ToString/Equals/GetHashCode/op_Equality 等返回 bool/int/string/object/class 的方法，避免白白执行完整语义提升。
        var floatLikeReturn = retModel.Kind is 0x0C or 0x0D;
        if (!floatLikeReturn)
        {
            if (retModel.Kind == 0x11
                && retModel.TypeDefinitionIndex is { } retDef
                && _adapters.OutliningTypeKey(retDef) is { } retKey)
            {
                floatLikeReturn = Structuring.ValueFunctionTemplates.FloatFields(retKey, _adapters) is not null;
            }
        }

        if (!floatLikeReturn)
        {
            return false;
        }

        // 含引用/字符串/数组/byref 形参的方法无法仅靠浮点算术与值字段读构成纯值模板。
        if (!def.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            foreach (var pIdx in def.ParameterTypeIndices)
            {
                if (_adapters.OutliningTypeModel(pIdx) is { } pModel
                    && (pModel.ByRef || pModel.Kind is 0x0E or 0x0F or 0x10 or 0x12 or 0x14 or 0x1C or 0x1D))
                {
                    return false;
                }
            }
        }

        if (_session is null)
        {
            return true;
        }

        return _stubInspector.MayBeSingleBlockValueFunction(_session, candidate);
    }

    /// <inheritdoc />
    public bool MatchesMetadataReturnType(OutliningCandidate candidate, TypeKey expectedValueType)
    {
        if (!_modelMatches
            || candidate.Member.Index < 0
            || !_facts.Methods.TryGetValue(candidate.Member.Index, out var fact)
            || fact.Value.ReturnTypeIndex is not { } retIndex
            || _adapters.OutliningTypeModel(retIndex) is not { } retModel)
        {
            return true;
        }

        // 开放泛型参数 VAR (0x13) / MVAR (0x1E) 在实例化后可能匹配目标值类型，保守放行。
        if (retModel.Kind is 0x13 or 0x1E)
        {
            return true;
        }

        var defIndex = retModel.Kind == 0x15
            ? retModel.GenericDefinitionIndex ?? retModel.TypeDefinitionIndex
            : retModel.Kind == 0x11
                ? retModel.TypeDefinitionIndex
                : null;
        if (defIndex is not { } def || _adapters.OutliningTypeKey(def) is not { } retKey)
        {
            return false;
        }

        return TypeKey.SameDefinition(retKey, expectedValueType);
    }

    /// <inheritdoc />
    public bool IsMetadataReturnCompatible(OutliningCandidate candidate, TypeConstraint expectedType)
    {
        if (expectedType is TypeConstraint.Unknown
                or TypeConstraint.Conflict
                or TypeConstraint.NativePointer
                or TypeConstraint.ManagedByRef
            || !_modelMatches
            || candidate.Member.Index < 0
            || !_facts.Methods.TryGetValue(candidate.Member.Index, out var fact)
            || fact.Value.ReturnTypeIndex is not { } retIndex
            || _adapters.OutliningTypeModel(retIndex) is not { } retModel)
        {
            return true;
        }

        // 剥离 CMOD_REQD (0x1F) / CMOD_OPT (0x20)
        for (var hops = 0; hops < 8 && retModel.Kind is 0x1F or 0x20 && retModel.ElementTypeIndex is { } inner && _adapters.OutliningTypeModel(inner) is { } next; hops++)
        {
            retModel = next;
        }

        // 开放泛型参数或 ref 返回保守放行。
        if (retModel.ByRef || retModel.Kind is 0x13 or 0x1E)
        {
            return true;
        }

        switch (expectedType)
        {
            case TypeConstraint.ManagedValue { Type: var expectedVal } when !FactDbSemanticAdapters.IsPrimitiveValueType(expectedVal):
            {
                var defIndex = retModel.Kind == 0x15
                    ? retModel.GenericDefinitionIndex ?? retModel.TypeDefinitionIndex
                    : retModel.Kind == 0x11
                        ? retModel.TypeDefinitionIndex
                        : null;
                return defIndex is { } def
                    && _adapters.OutliningTypeKey(def) is { } retKey
                    && TypeKey.SameDefinition(retKey, expectedVal);
            }
            case TypeConstraint.Float:
                return retModel.Kind is 0x0C or 0x0D or 0x11 or 0x15;
            case TypeConstraint.Integer { Width: 1 }:
                return retModel.Kind is not (0x01 or 0x0C or 0x0D or 0x0E or 0x12 or 0x14 or 0x1D);
            case TypeConstraint.ManagedReference { Type: { FullName: "System.String" } }:
                return retModel.Kind is 0x0E or 0x12 or 0x15 or 0x1C;
            default:
                return true;
        }
    }

    public IReadOnlyList<OutliningCandidate> Forwarders(MethodKey caller, OutliningMember trigger)
    {
        if (!_modelMatches
            || !trigger.IsMethod
            || CallerType(caller) is null
            || _adapters.OutliningTypeAt(trigger.DeclaringType) is not { } definition)
        {
            return [];
        }

        var result = new List<OutliningCandidate>();
        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (index != trigger.Index && Candidate(caller, definition, index, null, forwarder: true) is { } candidate)
            {
                result.Add(candidate);
            }
        }

        return result;
    }

    public IReadOnlyList<OutliningCandidate> PublicWrappers(MethodKey caller, OutliningMember trigger)
    {
        if (!_modelMatches
            || !trigger.IsMethod
            || CallerType(caller) is not { } callerType
            || _adapters.OutliningTypeAt(trigger.DeclaringType) is not { } owner
            || !_facts.Methods.TryGetValue(trigger.Index, out var invoked))
        {
            return [];
        }

        var key = (callerType, "wrappers:" + trigger.Identity, string.Empty);
        if (_candidates.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var arity = invoked.Value.Parameters.Count + (invoked.Value.IsStatic == true ? 0 : 1);
        var invokedReturnsVoid = ReturnsVoid(invoked.Value);
        var plain = trigger.Name.StartsWith("Internal_", StringComparison.Ordinal)
            ? trigger.Name["Internal_".Length..]
            : null;
        HashSet<ulong>? triggerTargets = null;
        if (_session is not null
            && trigger.Index < _model!.Methods.Length
            && _records.TryGetValue((TrimDll(owner.AssemblyName), _model.Methods[trigger.Index].Token), out var triggerRecords)
            && triggerRecords.Count > 0)
        {
            triggerTargets = triggerRecords.Select(record => record.Address).ToHashSet();
        }

        var sameNamespaceTypes = TypesInAssemblyNamespace(owner.AssemblyName ?? string.Empty, owner.Namespace ?? string.Empty);
        var result = new List<(OutliningCandidate Candidate, bool SameOwner, bool DirectTouch)>();
        foreach (var definition in sameNamespaceTypes)
        {
            var sameOwner = definition.Index == owner.Index;
            for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
            {
                if (index == trigger.Index
                    || !_facts.Methods.TryGetValue(index, out var fact)
                    || fact.Value.Parameters.Count + (fact.Value.IsStatic == true ? 0 : 1) != arity
                    || !sameOwner && fact.Value.IsStatic != true
                    || ReturnsVoid(fact.Value) != invokedReturnsVoid
                    || (!invokedReturnsVoid && !MetadataReturnTypesCompatible(invoked.Value.ReturnTypeIndex, fact.Value.ReturnTypeIndex)))
                {
                    continue;
                }

                // 跨类型的静态公开包装（如 NetworkWriterExtensions.WriteUInt(this NetworkWriter, uint)）
                // 形参列表必须至少包含一个与被调方法接收者（实例方法）或任一形参（静态方法）大类兼容的形参，
                // 避免把同命名空间内完全无关的静态工具方法（如 SortingLayer / GL / LightmapSettings）纳入候选。
                if (!sameOwner && !CrossTypeWrapperParametersCompatible(owner, invoked.Value, fact.Value))
                {
                    continue;
                }

                if (Candidate(caller, definition, index, null, wrapper: true) is not { } candidate)
                {
                    continue;
                }

                var isPlainInternalAlias = sameOwner
                    && plain is not null
                    && string.Equals(fact.Value.Name, plain, StringComparison.Ordinal);
                var directTouch = false;
                if (!isPlainInternalAlias && triggerTargets is not null)
                {
                    if (!WrapperMayCallTrigger(candidate, triggerTargets, out directTouch))
                    {
                        continue;
                    }
                }

                result.Add((candidate, sameOwner, directTouch || isPlainInternalAlias));
            }
        }

        var ordered = result
            .OrderByDescending(item => item.DirectTouch)
            .ThenByDescending(item => item.SameOwner)
            .ThenBy(item => item.Candidate.CodeBytes)
            .ThenBy(item => item.Candidate.Member.Index)
            .Select(item => item.Candidate)
            .ToArray();
        _candidates[key] = ordered;
        return ordered;
    }

    private List<TypeDefinition> TypesInAssemblyNamespace(string assemblyName, string @namespace)
    {
        if (_typesByAssemblyAndNamespace is null)
        {
            var map = new Dictionary<(string Assembly, string Namespace), List<TypeDefinition>>();
            foreach (var fact in _facts.Types.Values)
            {
                var def = fact.Value;
                var mapKey = (def.AssemblyName ?? string.Empty, def.Namespace ?? string.Empty);
                if (!map.TryGetValue(mapKey, out var list))
                {
                    list = [];
                    map[mapKey] = list;
                }

                list.Add(def);
            }

            _typesByAssemblyAndNamespace = map;
        }

        return _typesByAssemblyAndNamespace.TryGetValue((assemblyName, @namespace), out var found)
            ? found
            : [];
    }

    private TypeModel? PeelTypeModifiers(int? typeIndex)
    {
        if (typeIndex is not { } index || _adapters.OutliningTypeModel(index) is not { } model)
        {
            return null;
        }

        for (var hops = 0; hops < 8 && model.Kind is 0x1F or 0x20 && model.ElementTypeIndex is { } inner && _adapters.OutliningTypeModel(inner) is { } next; hops++)
        {
            model = next;
        }

        return model;
    }

    /// <summary>元数据层面的 O(1) 返回类型粗筛：仅排除可证明大类互斥的返回类型（开放泛型/byref 保守放行）。</summary>
    private bool MetadataReturnTypesCompatible(int? invokedReturnIndex, int? candidateReturnIndex)
    {
        var left = PeelTypeModifiers(invokedReturnIndex);
        var right = PeelTypeModifiers(candidateReturnIndex);
        if (left is null || right is null)
        {
            return true;
        }

        if (left.ByRef || right.ByRef || left.Kind is 0x13 or 0x1E || right.Kind is 0x13 or 0x1E)
        {
            return true;
        }

        if (left.Kind == 0x11 && right.Kind == 0x11 && !IsEnumModel(left) && !IsEnumModel(right))
        {
            return left.TypeDefinitionIndex is null
                || right.TypeDefinitionIndex is null
                || left.TypeDefinitionIndex == right.TypeDefinitionIndex;
        }

        var leftGroup = CoarseKindGroup(left);
        var rightGroup = CoarseKindGroup(right);
        return leftGroup == rightGroup || leftGroup == 0 || rightGroup == 0;

        bool IsEnumModel(TypeModel model) =>
            model.Kind == 0x11
            && model.TypeDefinitionIndex is { } defIdx
            && _facts.Types.TryGetValue(defIdx, out var typeFact)
            && typeFact.Value.ParentTypeIndex is { } parentIdx
            && _facts.Types.TryGetValue(parentIdx, out var parentFact)
            && parentFact.Value.Namespace == "System"
            && parentFact.Value.Name == "Enum";

        int CoarseKindGroup(TypeModel model) => model.Kind switch
        {
            0x01 => 1, // void
            >= 0x02 and <= 0x0B or 0x18 or 0x19 => 2, // bool/char/integers/nint/nuint
            0x0C or 0x0D => 3, // float/double
            0x0E or 0x12 or 0x14 or 0x1C or 0x1D => 4, // string/class/object/arrays
            0x11 => IsEnumModel(model) ? 2 : 5, // enum -> int group; struct -> struct group
            0x0F or 0x1B => 6, // pointers
            _ => 0 // generic inst (0x15) / unknown -> conservative
        };
    }

    /// <summary>跨类型静态公开包装的形参兼容性粗筛：候选的静态形参中必须至少有一个能承接被调方法的接收者或某个实参。</summary>
    private bool CrossTypeWrapperParametersCompatible(TypeDefinition owner, MethodDefinition invoked, MethodDefinition candidate)
    {
        if (candidate.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            return false;
        }

        if (invoked.IsStatic != true)
        {
            foreach (var paramIndex in candidate.ParameterTypeIndices)
            {
                var model = PeelTypeModifiers(paramIndex);
                if (model is null || model.Kind is 0x13 or 0x1E or 0x1C)
                {
                    return true;
                }

                if (model.TypeDefinitionIndex == owner.Index || model.GenericDefinitionIndex == owner.Index)
                {
                    return true;
                }
            }

            return false;
        }

        if (invoked.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            return true;
        }

        foreach (var candParamIndex in candidate.ParameterTypeIndices)
        {
            foreach (var invParamIndex in invoked.ParameterTypeIndices)
            {
                if (MetadataReturnTypesCompatible(invParamIndex, candParamIndex))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 公开包装（<see cref="StructuredInlinedValueMethodPass.PublicWrapper"/> / <c>RewriteTransformingPublicWrappers</c>）
    /// 必须在机器码层面实际调用 <paramref name="triggerTargets"/>（直接 B/BL、1 跳 B/ADRP+ADD+BR veneer 桩、或间接 BLR/BR）。
    /// 对绝不触及目标且无间接调用的无关方法在 O(1) 字节扫描阶段即排除，避免无谓全量提升整个命名空间的数百个静态方法。
    /// </summary>
    private bool WrapperMayCallTrigger(OutliningCandidate candidate, HashSet<ulong> triggerTargets, out bool directTouch)
    {
        if (_session is null)
        {
            directTouch = false;
            return true;
        }

        return _stubInspector.MayCallAnyTarget(_session, candidate, _byAddress, triggerTargets, out directTouch);
    }

    /// <param name="forwarder">
    /// 转发包装（<see cref="Forwarders"/>）：只要有返回值的静态方法；重载由调用点按实参类型定，不按同名同元数排除。
    /// </param>
    /// <param name="wrapper">公开包装（<see cref="PublicWrappers"/>）：有没有返回值都行，覆写不覆写都行。</param>
    private OutliningCandidate? Candidate(
        MethodKey caller,
        TypeDefinition owner,
        int index,
        TypeKey? receiverType,
        bool forwarder = false,
        bool constructor = false,
        bool valueMethod = false,
        bool returning = false,
        bool wrapper = false)
    {
        if (index >= _model!.Methods.Length
            || !_facts.Methods.TryGetValue(index, out var fact))
        {
            return null;
        }

        var metadata = _model.Methods[index];
        var flags = metadata.Flags;
        // 构造函数（RTSpecialName 的实例 .ctor）只作内联构造的候选；别的候选里一律不要特殊名方法。
        if ((constructor
                ? (flags & MethodRtSpecialName) == 0 || (flags & (MethodStatic | MethodAbstract)) != 0
                    || !string.Equals(fact.Value.Name, ".ctor", StringComparison.Ordinal)
                : (flags & (MethodRtSpecialName | MethodAbstract)) != 0)
            || (metadata.GenericContainerIndex >= 0 || fact.Value.GenericArity > 0)
                && !(!forwarder && !constructor && !valueMethod && !returning && !wrapper && IsInferableGenericStatic(metadata, fact.Value))
            || !wrapper && (returning
                ? ReturnsVoid(fact.Value)
                : valueMethod
                ? (flags & (MethodStatic | MethodVirtual)) != 0 || ReturnsVoid(fact.Value) || fact.Value.Parameters.Count == 0
                : forwarder ? (flags & MethodStatic) == 0 || ReturnsVoid(fact.Value) : !ReturnsVoid(fact.Value)))
        {
            return null;
        }

        var member = new OutliningMember(owner.Index, index, true, flags & MethodAccessMask, fact.Value.Name, fact.Value.Slot);
        var ownerType = _model.TypeAt(owner.Index);
        var overridable = (flags & MethodVirtual) != 0
            && (flags & MethodFinal) == 0
            && (ownerType is null || (ownerType.Flags & TypeSealed) == 0);
        // 可覆写的方法只会写成 base.M()（由 IsNearestBaseImplementation 把关），不经接收者类型决议。
        // 公开包装（wrapper: true）经体核验后可以转发含 ref/out/in 形参的内部调用（如 Quaternion.ToAngleAxis）。
        if (IsAccessible(caller, member) != true
            || (!wrapper && HasByRefParameter(fact.Value))
            || !forwarder && !valueMethod && !wrapper && HiddenByDerivedType(owner, fact.Value, overridable ? null : receiverType))
        {
            return null;
        }

        if (TraceLevel >= 3 && SelectRecord(owner, metadata.Token, receiverType) is null)
        {
            Console.Error.WriteLine($"[outline]   {fact.Value.Name}：选不出实例化");
        }

        if (SelectRecord(owner, metadata.Token, receiverType) is not { } record
            || !_boundaries.TryGetMethod(record.Address, out var boundary)
            || boundary.StartAddress != record.Address
            || boundary.Size > MaxCandidateBytes)
        {
            return null;
        }

        _byAddress[record.Address] = record;

        var declaring = receiverType is { IsConstructed: true } constructed
            && TypeKey.SameDefinition(constructed, _adapters.OutliningTypeKey(owner.Index) ?? constructed)
                ? constructed
                : _adapters.OutliningTypeKey(owner.Index) ?? record.Method.DeclaringType;
        return new OutliningCandidate(
            new MethodKey(declaring, fact.Value.Name, fact.Value.Token),
            member,
            record.Address,
            (flags & MethodStatic) != 0,
            overridable,
            (metadata.ImplementationFlags & ImplAggressiveInlining) != 0,
            checked((int)boundary.Size),
            default,
            !forwarder && HasSameArityOverload(owner, fact.Value));
    }

    /// <summary>声明类型上有同名同元数的重载：写成 <c>recv.M(args)</c> 后决议到谁要看实参的静态类型，匹配完才知道。</summary>
    private bool HasSameArityOverload(TypeDefinition owner, MethodDefinition method)
    {
        for (var index = owner.Methods.Start; index < owner.Methods.End; index++)
        {
            if (index != method.Index
                && _facts.Methods.TryGetValue(index, out var other)
                && string.Equals(other.Value.Name, method.Name, StringComparison.Ordinal)
                && other.Value.Parameters.Count == method.Parameters.Count)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 写成 <c>recv.M(args)</c> 后 C# 重载决议可能落到别的方法：接收者静态类型到声明类型之间的派生类型里又声明了同名方法（隐藏 / 覆写）。保守起见不写回。
    /// </summary>
    private bool HiddenByDerivedType(TypeDefinition owner, MethodDefinition method, TypeKey? receiverType)
    {
        if (receiverType is not { } receiver || _adapters.OutliningType(receiver) is not { } start)
        {
            return false;
        }

        foreach (var type in TypeChain(start.Index))
        {
            if (type == owner.Index)
            {
                return false;
            }

            if (_adapters.OutliningTypeAt(type) is not { } derived)
            {
                return true;
            }

            for (var index = derived.Methods.Start; index < derived.Methods.End; index++)
            {
                if (_facts.Methods.TryGetValue(index, out var other)
                    && string.Equals(other.Value.Name, method.Name, StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>按区域比对写回的只有无返回值的方法（IL2CPP_TYPE_VOID = 0x01）；有返回值的只走转发包装。</summary>
    private bool ReturnsVoid(MethodDefinition method) =>
        method.ReturnTypeIndex is { } returnType
        && _adapters.OutliningTypeModel(returnType) is { Kind: 0x01 };

    /// <summary>
    /// 泛型的静态方法、每个类型形参都直接是某个形参的类型（<c>ThrowArgumentNullException&lt;T&gt;(T value, string paramName)</c>）：
    /// 写回成调用时不用写类型实参，C# 从实参推得出。模板取它的引用共享体（<see cref="SelectRecord"/>）：内联进调用方的那一份
    /// 在实参是引用类型时与引用共享体逐句相同；实参是值类型的特化体自然比不上模板。
    /// </summary>
    private bool IsInferableGenericStatic(MetadataMethodMember metadata, MethodDefinition method)
    {
        if ((metadata.Flags & MethodStatic) == 0 || method.GenericArity <= 0 || method.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            return false;
        }

        var positions = new HashSet<int>();
        foreach (var typeIndex in method.ParameterTypeIndices)
        {
            if (_adapters.OutliningTypeModel(typeIndex) is { Kind: 0x1E, ByRef: false, GenericParameterIndex: { } parameter }
                && _facts.GenericParameterPositions.TryGetValue(parameter, out var position))
            {
                positions.Add(position);
            }
        }

        return positions.Count == method.GenericArity;
    }

    private bool HasByRefParameter(MethodDefinition method) =>
        !method.ParameterTypeIndices.IsDefaultOrEmpty
        && method.ParameterTypeIndices.Any(typeIndex =>
            _adapters.OutliningTypeModel(typeIndex) is { } model && (model.ByRef || model.Kind == 0x10));

    /// <summary>
    /// 接收者的静态类型。IR 上常是不带实参的 <c>List`1</c>；接收者是字段时按元数据的字段类型补上实参。
    /// </summary>
    private TypeKey? ReceiverType(SemanticExpression? receiver)
    {
        var key = receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => type,
            TypeConstraint.ManagedValue value => value.Type,
            TypeConstraint.ManagedByRef { Type: { } type } => type,
            _ => (TypeKey?)null
        };
        if (key is { IsConstructed: true })
        {
            return key;
        }

        if (receiver is SemanticExpression.Field field
            && ResolveField(field.Key) is { } member
            && _facts.Fields.TryGetValue(member.Index, out var definition)
            && definition.Value.TypeIndex is { } typeIndex
            && _adapters.OutliningTypeKeyForTypeIndex(typeIndex) is { IsConstructed: true } declared)
        {
            return declared;
        }

        return key;
    }

    // ---- 实例化选择 ----

    /// <summary>
    /// 候选方法在二进制里的那份代码。非泛型：唯一一份。泛型：值类型实参取确切实例化；引用类型实参
    /// 取共享实例化（实参全是 object 的那份）；实参不明时也只取共享那份。2022.2+ 完全共享
    /// （<c>__Il2CppFullySharedGenericType</c>）按运行时类大小寻址，与内联副本对不上，不取。
    /// </summary>
    private ScriptMethodRecord? SelectRecord(TypeDefinition owner, uint token, TypeKey? receiverType)
    {
        var image = TrimDll(_adapters.OutliningAssembly(owner.Index));
        if (!_records.TryGetValue((image, token), out var records) || records.Count == 0)
        {
            return null;
        }

        if (!IsGenericType(owner))
        {
            // 非泛型类型上的泛型方法有好几份实例：优先取引用共享（全 object），无引用共享（如 where T : struct 值类型约束）时退回首个非完全共享体。
            if (records.Count == 1)
            {
                return records[0];
            }

            return records.FirstOrDefault(record =>
                       MethodInstantiationArguments(record.Name) is { Count: > 0 } arguments
                       && arguments.All(argument => argument == "object"))
                   ?? records.FirstOrDefault(record => !IsFullySharedRecord(record));
        }

        IReadOnlyList<IReadOnlyList<string>>? wanted = null;
        if (receiverType is { IsConstructed: true } constructed)
        {
            var spellings = new List<IReadOnlyList<string>>();
            foreach (var argument in constructed.Arguments)
            {
                if (Spellings(argument, 0) is not { } options)
                {
                    spellings = null;
                    break;
                }

                spellings.Add(options);
            }

            wanted = spellings;
            if (TraceLevel >= 3)
            {
                Console.Error.WriteLine(
                    $"[outline]   实例化 {owner.Name} 要 [{(wanted is null ? "?" : string.Join("; ", wanted.Select(options => string.Join("|", options))))}]，有 {string.Join(" ", records.Select(record => string.Join(",", InstantiationArguments(record.Name) ?? [])).Take(6))} …");
            }
        }

        ScriptMethodRecord? fallback = null;
        ScriptMethodRecord? valueTypeFallback = null;
        foreach (var record in records)
        {
            if (InstantiationArguments(record.Name) is not { } arguments)
            {
                continue;
            }

            var methodArgs = MethodInstantiationArguments(record.Name);
            var methodIsGeneric = methodArgs is { Count: > 0 };
            var methodIsRefShared = !methodIsGeneric || methodArgs!.All(argument => argument == "object");

            if (wanted is null)
            {
                if (arguments.All(argument => argument == "object"))
                {
                    if (methodIsRefShared)
                    {
                        return record;
                    }

                    fallback ??= record;
                }
                else if (!IsFullySharedRecord(record)
                         && !arguments.Any(argument => argument.Contains("__Il2CppFullySharedGeneric", StringComparison.Ordinal)))
                {
                    valueTypeFallback ??= record;
                }

                continue;
            }

            if (arguments.Count == wanted.Count
                && arguments.Select((argument, position) => wanted[position].Contains(argument)).All(match => match))
            {
                // 双重泛型 C<T>.M<U>：类型实参对齐后，优先取方法级引用共享实例（U = object），不随意拿值特化体替代。
                if (methodIsRefShared)
                {
                    return record;
                }

                fallback ??= record;
            }
        }

        return fallback ?? valueTypeFallback;
    }

    private static bool IsFullySharedRecord(ScriptMethodRecord record) =>
        record.Name.Contains("__Il2CppFullySharedGeneric", StringComparison.Ordinal);

    /// <summary>
    /// 实参在 il2cpp 共享规则下的拼法（与 script.json 的实例化名同一套）：引用类型共享成 object；
    /// 枚举共享成同底层类型的 <c>XxxEnum</c>；基元用 C# 关键字；其余值类型照写（嵌套写 <c>外层.内层</c>）。
    /// </summary>
    private List<string>? Spellings(TypeKey argument, int depth)
    {
        if (depth > 4 || _adapters.OutliningType(argument) is not { } definition)
        {
            return null;
        }

        // 值类型 / 枚举按 Il2CppTypeDefinition.bitfield 的 valuetype / enum 位判（元数据标志）。
        var flags = _model?.TypeAt(definition.Index);
        var isValueType = flags?.IsValueType ?? _adapters.OutliningIsValueType(definition);
        if (!isValueType)
        {
            return ["object"];
        }

        if (flags?.IsEnum ?? _adapters.OutliningIsEnum(definition))
        {
            return EnumUnderlying(definition) is { } underlying
                ? [underlying + "Enum", SimpleName(definition)]
                : null;
        }

        if (definition.Namespace == "System" && Keyword(definition.Name) is { } keyword)
        {
            return [keyword];
        }

        var name = SimpleName(definition);
        if (!IsGenericType(definition))
        {
            return [name];
        }

        if (argument.Arguments.Length == 0)
        {
            return null;
        }

        var inner = new List<string>();
        foreach (var nested in argument.Arguments)
        {
            if (Spellings(nested, depth + 1) is not [var first, ..])
            {
                return null;
            }

            inner.Add(first);
        }

        return [name + "<" + string.Join(", ", inner) + ">"];
    }

    /// <summary>
    /// 这个类型定义是不是泛型的：元数据里它有没有泛型容器（<c>Il2CppTypeDefinition.genericContainerIndex</c>）。
    /// 嵌在泛型类型里的类型自己的名字不带元数（<c>UniTask`1.Awaiter</c>、<c>Dictionary`2.Enumerator</c>），可它带着外层的形参、
    /// 每组实参各有一份代码，script 名把实参写在最里层名字后面（<c>UniTask.Awaiter&lt;bool&gt;$$GetResult</c>）。没有模型时才退回看名字。
    /// </summary>
    private bool IsGenericType(TypeDefinition definition) =>
        _model?.TypeAt(definition.Index) is { } metadata
            ? metadata.GenericContainerIndex >= 0
            : definition.Name.Contains('`', StringComparison.Ordinal);

    private string SimpleName(TypeDefinition definition)
    {
        var name = StripArity(definition.Name);
        var seen = new HashSet<int> { definition.Index };
        var current = definition.DeclaringTypeIndex;
        while (current is { } outer && seen.Add(outer) && _adapters.OutliningTypeAt(outer) is { } parent)
        {
            name = StripArity(parent.Name) + "." + name;
            current = parent.DeclaringTypeIndex;
        }

        return name;
    }

    private static string StripArity(string name)
    {
        var tick = name.IndexOf('`');
        return tick > 0 ? name[..tick] : name;
    }

    /// <summary>枚举的底层类型：它唯一的实例字段的元素类型（ECMA-335 II.14.3）。</summary>
    private string? EnumUnderlying(TypeDefinition definition)
    {
        for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
        {
            if (_facts.Fields.TryGetValue(index, out var field)
                && field.Value.TypeIndex is { } typeIndex
                && _adapters.OutliningTypeModel(typeIndex) is { } model
                && (model.Attributes & FieldStatic) == 0)
            {
                return model.Kind switch
                {
                    0x04 => "SByte",
                    0x05 => "Byte",
                    0x06 => "Int16",
                    0x07 => "UInt16",
                    0x08 => "Int32",
                    0x09 => "UInt32",
                    0x0A => "Int64",
                    0x0B => "UInt64",
                    _ => null
                };
            }
        }

        return null;
    }

    private static string? Keyword(string name) => name switch
    {
        "Boolean" => "bool",
        "Char" => "char",
        "SByte" => "sbyte",
        "Byte" => "byte",
        "Int16" => "short",
        "UInt16" => "ushort",
        "Int32" => "int",
        "UInt32" => "uint",
        "Int64" => "long",
        "UInt64" => "ulong",
        "Single" => "float",
        "Double" => "double",
        "IntPtr" or "UIntPtr" or "Decimal" => name,
        _ => null
    };

    /// <summary>实例记录名里方法名后面那组 <c>&lt;…&gt;</c>（泛型方法的实参）；没有为 null，按顶层逗号切（支持嵌套泛型）。</summary>
    internal static IReadOnlyList<string>? MethodInstantiationArguments(string scriptName)
    {
        if (!ScriptMethodNames.TrySplitTypeAndMethod(scriptName, out _, out var methodPart) || !methodPart.EndsWith('>'))
        {
            return null;
        }

        return SplitTrailingBalancedArguments(methodPart);
    }

    internal static IReadOnlyList<string>? InstantiationArguments(string scriptName)
    {
        var owner = ScriptMethodNames.TrySplitTypeAndMethod(scriptName, out var ownerPart, out _) ? ownerPart : scriptName;
        return SplitTrailingBalancedArguments(owner);
    }

    private static IReadOnlyList<string>? SplitTrailingBalancedArguments(string segment)
    {
        if (!segment.EndsWith('>'))
        {
            return null;
        }

        var depth = 0;
        var open = -1;
        for (var index = segment.Length - 1; index >= 0; index--)
        {
            if (segment[index] == '>')
            {
                depth++;
            }
            else if (segment[index] == '<' && --depth == 0)
            {
                open = index;
                break;
            }
        }

        if (open <= 0)
        {
            return null;
        }

        var prefixDepth = 0;
        for (var index = 0; index < open; index++)
        {
            if (segment[index] == '<')
            {
                prefixDepth++;
            }
            else if (segment[index] == '>')
            {
                prefixDepth--;
                if (prefixDepth < 0)
                {
                    return null;
                }
            }
        }

        if (prefixDepth != 0)
        {
            return null;
        }

        var result = new List<string>();
        var start = open + 1;
        depth = 0;
        for (var index = start; index < segment.Length - 1; index++)
        {
            switch (segment[index])
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    depth--;
                    break;
                case ',' when depth == 0:
                    result.Add(segment[start..index].Trim());
                    start = index + 1;
                    break;
            }
        }

        result.Add(segment[start..^1].Trim());
        return result;
    }

    // ---- 模板体 ----

    public SemanticMethod? Body(OutliningCandidate candidate)
    {
        if (!_byAddress.TryGetValue(candidate.Address, out var record) || Lift(record, out _) is not { } body)
        {
            return null;
        }

        // 提升出的体要与元数据签名一致（静态性、形参个数），否则写回的调用对不上声明。
        var declared = _facts.Methods.TryGetValue(candidate.Member.Index, out var fact)
            ? fact.Value.Parameters.Count
            : -1;
        return body.IsStatic == candidate.IsStatic
            && body.Parameters.Count(parameter => parameter.Index >= 0) == declared
                ? body
                : null;
    }

    /// <inheritdoc cref="ICalleeOutliningFacts.MemberBody"/>
    public SemanticMethod? MemberBody(OutliningMember method) =>
        method.IsMethod
        && _modelMatches
        && _session is { NestedLiftDepth: 0 }
        && method.Index < _model!.Methods.Length
        && _adapters.OutliningTypeAt(method.DeclaringType) is { } owner
        && SelectRecord(owner, _model.Methods[method.Index].Token, null) is { } record
        && _boundaries.TryGetMethod(record.Address, out var boundary)
        && boundary.StartAddress == record.Address
        && boundary.Size <= MaxMemberBodyBytes
            ? Lift(record, out _)
            : null;

    internal const int MaxCachedBodyEntries = 4096;

    private sealed class LruTracker
    {
        private readonly Lock _gate = new();
        private readonly Dictionary<ulong, LinkedListNode<ulong>> _nodes = [];
        private readonly LinkedList<ulong> _order = new();

        public void Record<TValue>(ConcurrentDictionary<ulong, TValue> cache, ulong key, TValue value)
        {
            lock (_gate)
            {
                if (_nodes.TryGetValue(key, out var existing))
                {
                    _order.Remove(existing);
                    _order.AddLast(existing);
                }
                else
                {
                    var node = _order.AddLast(key);
                    _nodes[key] = node;
                }

                cache[key] = value;

                while (_nodes.Count > MaxCachedBodyEntries && _order.First is { } oldest)
                {
                    _order.RemoveFirst();
                    _nodes.Remove(oldest.Value);
                    cache.TryRemove(oldest.Value, out _);
                }
            }
        }

        public void Touch(ulong key)
        {
            lock (_gate)
            {
                if (_nodes.TryGetValue(key, out var existing) && existing.Next is not null)
                {
                    _order.Remove(existing);
                    _order.AddLast(existing);
                }
            }
        }
    }

    private static readonly ConditionalWeakTable<object, LruTracker> s_bodyTrackers = new();

    internal static bool TryGetBounded<TValue>(ConcurrentDictionary<ulong, TValue> cache, ulong key, out TValue value)
    {
        if (cache.TryGetValue(key, out value!))
        {
            s_bodyTrackers.GetOrCreateValue(cache).Touch(key);
            return true;
        }

        return false;
    }

    internal static void SetBounded<TValue>(ConcurrentDictionary<ulong, TValue> cache, ulong key, TValue value) =>
        s_bodyTrackers.GetOrCreateValue(cache).Record(cache, key, value);

    /// <inheritdoc cref="ICalleeOutliningFacts.StructuredBody"/>
    public Structuring.StructuredStatement.Block? StructuredBody(OutliningCandidate candidate)
    {
        if (_session is null || !_byAddress.TryGetValue(candidate.Address, out var record))
        {
            return null;
        }

        if (TryGetBounded(_structuredBodies, record.Address, out var cached))
        {
            return cached;
        }

        // 优先复用已缓存（或本次提升并缓存）的 SemanticMethod 直接结构化，避免把整条
        // Disassembly + SSA + Specialize(最高252轮) + Unmerge + Semantic(405趟) + Emit 完整重跑 2~3 遍。
        var semantic = Lift(record, out var transient);
        if (semantic is null)
        {
            if (!transient)
            {
                SetBounded(_structuredBodies, record.Address, null);
            }

            return null;
        }

        if (_lifting.Contains(record.Address) || _session.NestedLiftDepth >= MaxNesting)
        {
            return null;
        }

        var token = _session.ActiveCancellation;
        token.ThrowIfCancellationRequested();
        _lifting.Add(record.Address);
        try
        {
            var structuredBody = _session.StructureSemanticRecord(record, semantic, token);
            SetBounded(_structuredBodies, record.Address, structuredBody);
            return structuredBody;
        }
        catch (Exception exception) when (
            exception is KeyNotFoundException
                or InvalidDataException
                or NotSupportedException
                or ArgumentException
                or OverflowException)
        {
            SetBounded(_structuredBodies, record.Address, null);
            return null;
        }
        catch (InvalidOperationException)
        {
            return null;
        }
        finally
        {
            _lifting.Remove(record.Address);
        }
    }

    /// <param name="transient">这次给不出体只是因为正在提升（递归）或嵌套太深，以后再问可能拿得到。</param>
    private SemanticMethod? Lift(ScriptMethodRecord record, out bool transient)
    {
        transient = false;
        if (_session is null)
        {
            return null;
        }

        if (TryGetBounded(_bodies, record.Address, out var cached))
        {
            return cached;
        }

        if (!_boundaries.TryGetMethod(record.Address, out var boundary)
            || boundary.StartAddress != record.Address
            || boundary.Size > MaxLiftBytes)
        {
            SetBounded(_bodies, record.Address, null);
            return null;
        }

        if (_lifting.Contains(record.Address) || _session.NestedLiftDepth >= MaxNesting)
        {
            transient = true;
            return null;
        }

        var token = _session.ActiveCancellation;
        token.ThrowIfCancellationRequested();
        _lifting.Add(record.Address);
        try
        {
            var body = _session.AnalyzeSemanticRecord(record, token);
            SetBounded(_bodies, record.Address, body);
            return body;
        }
        catch (Exception exception) when (
            exception is KeyNotFoundException
                or InvalidDataException
                or NotSupportedException
                or ArgumentException
                or OverflowException)
        {
            SetBounded(_bodies, record.Address, null);
            return null;
        }
        catch (InvalidOperationException)
        {
            transient = true;
            return null;
        }
        finally
        {
            _lifting.Remove(record.Address);
        }
    }

    /// <summary>“读任何地方”：不是只以 this 为基址的叶子读取器，任何写都可能改变它的值。</summary>
    private static readonly OutliningMember Everywhere = new(-1, -1, false, 6, "*");

    public ImmutableArray<OutliningMember>? PureReads(SemanticExpression.Call invocation)
    {
        if (invocation.Method is not { } method || ResolveMethod(method) is not { } member)
        {
            return null;
        }

        if (_pure.TryGetValue(member.Index, out var cached))
        {
            return cached;
        }

        // 判据是被调方法自己的机器码：叶子读取器（只有读与寄存器运算）。只以 this 为基址时，
        // 读到的范围保守地取声明类型链上的全部字段；否则当作读任何地方。
        ImmutableArray<OutliningMember>? result = null;
        if (_session is not null
            && _adapters.OutliningTypeAt(member.DeclaringType) is { } owner
            && _model is not null
            && _modelMatches
            && member.Index < _model.Methods.Length
            && _model.Methods[member.Index].GenericContainerIndex < 0
            && SelectRecord(owner, _model.Methods[member.Index].Token, receiverType: null) is { } record
            && _session.IsLeafReader(record.Address, out var receiverOnly, out var reads))
        {
            result = receiverOnly ? FieldsRead(owner.Index, reads) : [Everywhere];
        }

        _pure[member.Index] = result;
        if (TraceLevel >= 2)
        {
            Console.Error.WriteLine(
                $"[outline] 纯读取 {method}: {(result is { } footprint ? string.Join(",", footprint.Select(read => read.Name)) : "否")}");
        }

        return result;
    }

    /// <summary>
    /// 叶子读取器按位移读到的字段：声明类型链上偏移落在 [位移, 位移 + 宽度) 里的实例字段。
    /// 有一次读对不上任何已知偏移的字段，就退回整条类型链的全部字段（保守）。
    /// </summary>
    private ImmutableArray<OutliningMember> FieldsRead(int type, List<(long Offset, int Width)> reads)
    {
        var all = FieldsOfChain(type);
        if (reads.Count == 0)
        {
            return all;
        }

        var result = ImmutableArray.CreateBuilder<OutliningMember>();
        foreach (var (offset, width) in reads)
        {
            var hit = false;
            foreach (var member in all)
            {
                if (_facts.Fields.TryGetValue(member.Index, out var fact)
                    && fact.Value.Offset is { } fieldOffset
                    && fieldOffset >= offset
                    && fieldOffset < offset + width
                    && !IsStaticFieldModel(fact.Value))
                {
                    result.Add(member);
                    hit = true;
                }
            }

            if (!hit)
            {
                return all;
            }
        }

        return result.Distinct().ToImmutableArray();
    }

    private bool IsStaticFieldModel(FieldDefinition field) =>
        field.TypeIndex is { } typeIndex
        && _adapters.OutliningTypeModel(typeIndex) is { } model
        && (model.Attributes & FieldStatic) != 0;

    private ImmutableArray<OutliningMember> FieldsOfChain(int type)
    {
        var fields = ImmutableArray.CreateBuilder<OutliningMember>();
        foreach (var index in TypeChain(type))
        {
            if (_adapters.OutliningTypeAt(index) is not { } definition)
            {
                continue;
            }

            for (var field = definition.Fields.Start; field < definition.Fields.End; field++)
            {
                if (_facts.Fields.TryGetValue(field, out var fact))
                {
                    fields.Add(new OutliningMember(index, field, false, -1, fact.Value.Name));
                }
            }
        }

        return fields.Count == 0 ? [Everywhere] : fields.ToImmutable();
    }

    internal interface INativeStubInspector
    {
        bool IsIdentityReturnStub(NativeDecompilerSession session, OutliningCandidate candidate);

        CandidateTouch ClassifyFieldOrCallTouch(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            long offset,
            int objectHeaderBytes,
            HashSet<ulong>? targets);

        bool MayBeSingleBlockValueFunction(NativeDecompilerSession session, OutliningCandidate candidate);

        bool MayCallAnyTarget(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            IReadOnlyDictionary<ulong, ScriptMethodRecord> byAddress,
            HashSet<ulong> triggerTargets,
            out bool directTouch);
    }

    private sealed class Arm64NativeStubInspector : INativeStubInspector
    {
        private const uint ReturnInstruction = 0xD65F03C0;

        public static Arm64NativeStubInspector Instance { get; } = new();

        public bool IsIdentityReturnStub(NativeDecompilerSession session, OutliningCandidate candidate) =>
            candidate.CodeBytes == 4
            && session.TryReadCode(candidate.Address, out var only)
            && only == ReturnInstruction;

        public CandidateTouch ClassifyFieldOrCallTouch(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            long offset,
            int objectHeaderBytes,
            HashSet<ulong>? targets)
        {
            var touched = CandidateTouch.No;
            var receiverLive = true;
            for (var at = candidate.Address; at < candidate.Address + (ulong)candidate.CodeBytes; at += 4)
            {
                if (!session.TryReadCode(at, out var word))
                {
                    return CandidateTouch.Unknown;
                }

                if (targets is not null)
                {
                    if ((word & 0x7C000000) == 0x14000000
                        && targets.Contains(unchecked(at + (ulong)((long)((int)(word & 0x3FFFFFF) << 6 >> 6) * 4))))
                    {
                        return CandidateTouch.Direct;
                    }
                }
                else if (Arm64MemoryOperand.TryRange(word, out var start, out var width)
                    && (offset >= start && offset < start + width
                        || offset - objectHeaderBytes >= start && offset - objectHeaderBytes < start + width))
                {
                    if (receiverLive && (word >> 5 & 0x1F) == 0)
                    {
                        return CandidateTouch.Receiver;
                    }

                    touched = CandidateTouch.Direct;
                }

                receiverLive &= !WritesX0(word);
            }

            return targets is null ? touched : CandidateTouch.Unknown;
        }

        public bool MayBeSingleBlockValueFunction(NativeDecompilerSession session, OutliningCandidate candidate)
        {
            var start = candidate.Address;
            var end = start + (ulong)candidate.CodeBytes;
            for (var offset = 0; offset + 4 <= candidate.CodeBytes; offset += 4)
            {
                var pc = start + (ulong)offset;
                if (!session.TryReadCode(pc, out var insn))
                {
                    return true;
                }

                if ((insn & 0xFFFFFC1Fu) == 0xD61F0000u)
                {
                    return false;
                }

                long relBytes = 0;
                var isCondBranch = false;
                if ((insn & 0xFF000010u) == 0x54000000u)
                {
                    relBytes = SignExtend((insn >> 5) & 0x7FFFFu, 19) << 2;
                    isCondBranch = true;
                }
                else if ((insn & 0x7E000000u) == 0x34000000u)
                {
                    relBytes = SignExtend((insn >> 5) & 0x7FFFFu, 19) << 2;
                    isCondBranch = true;
                }
                else if ((insn & 0x7E000000u) == 0x36000000u)
                {
                    relBytes = SignExtend((insn >> 5) & 0x3FFFu, 14) << 2;
                    isCondBranch = true;
                }
                else if ((insn & 0xFC000000u) == 0x14000000u)
                {
                    relBytes = SignExtend(insn & 0x3FFFFFFu, 26) << 2;
                    var target = unchecked((ulong)((long)pc + relBytes));
                    if (target >= start && target < end)
                    {
                        return false;
                    }

                    continue;
                }

                if (isCondBranch)
                {
                    if (relBytes < 8 || relBytes > 24)
                    {
                        return false;
                    }

                    var hasBlInGuard = false;
                    for (var probe = pc + 4; probe < unchecked((ulong)((long)pc + relBytes)) && probe + 4 <= end; probe += 4)
                    {
                        if (session.TryReadCode(probe, out var inner) && (inner & 0xFC000000u) == 0x94000000u)
                        {
                            hasBlInGuard = true;
                            break;
                        }
                    }

                    if (!hasBlInGuard)
                    {
                        return false;
                    }
                }
            }

            return true;

            static long SignExtend(uint value, int bits)
            {
                var shift = 64 - bits;
                return ((long)value << shift) >> shift;
            }
        }

        public bool MayCallAnyTarget(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            IReadOnlyDictionary<ulong, ScriptMethodRecord> byAddress,
            HashSet<ulong> triggerTargets,
            out bool directTouch)
        {
            directTouch = false;
            var end = candidate.Address + (ulong)candidate.CodeBytes;
            var hasIndirect = false;
            for (var at = candidate.Address; at < end; at += 4)
            {
                if (!session.TryReadCode(at, out var word))
                {
                    return true;
                }

                if ((word & 0x7C000000u) == 0x14000000u)
                {
                    var target = unchecked(at + (ulong)((long)((int)(word & 0x03FFFFFFu) << 6 >> 6) * 4));
                    if (triggerTargets.Contains(target))
                    {
                        directTouch = true;
                        return true;
                    }

                    if ((target < candidate.Address || target >= end)
                        && !byAddress.ContainsKey(target)
                        && TryResolveVeneerTarget(session, target, out var veneerTarget)
                        && triggerTargets.Contains(veneerTarget))
                    {
                        directTouch = true;
                        return true;
                    }

                    continue;
                }

                if ((word & 0xFFFFFC1Fu) == 0xD63F0000u || (word & 0xFFFFFC1Fu) == 0xD61F0000u)
                {
                    hasIndirect = true;
                }
            }

            return hasIndirect;
        }

        private static bool TryResolveVeneerTarget(NativeDecompilerSession session, ulong address, out ulong target)
        {
            target = 0;
            if (!session.TryReadCode(address, out var w0))
            {
                return false;
            }

            if ((w0 & 0xFC000000u) == 0x14000000u)
            {
                target = unchecked(address + (ulong)((long)((int)(w0 & 0x03FFFFFFu) << 6 >> 6) * 4));
                return true;
            }

            if ((w0 & 0x9F000000u) == 0x90000000u
                && session.TryReadCode(address + 4, out var w1)
                && session.TryReadCode(address + 8, out var w2)
                && (w1 & 0xFFC00000u) == 0x91000000u
                && (w2 & 0xFFFFFC1Fu) == 0xD61F0000u)
            {
                var rd = w0 & 0x1Fu;
                var rn1 = (w1 >> 5) & 0x1Fu;
                var rd1 = w1 & 0x1Fu;
                var rn2 = (w2 >> 5) & 0x1Fu;
                if (rd == rn1 && rd == rd1 && rd == rn2)
                {
                    var immlo = (w0 >> 29) & 0x3u;
                    var immhi = (w0 >> 5) & 0x7FFFFu;
                    var pageOffset = ((long)((int)((immhi << 2) | immlo) << 11 >> 11)) << 12;
                    var pageBase = (address & ~0xFFFUL) + unchecked((ulong)pageOffset);
                    var imm12 = (ulong)((w1 >> 10) & 0xFFFu);
                    target = unchecked(pageBase + imm12);
                    return true;
                }
            }

            return false;
        }

        private static bool WritesX0(uint word)
        {
            if ((word & 0x7C000000) == 0x14000000 || (word & 0xFFFFFC1F) == 0xD63F0000)
            {
                return (word & 0x80000000) != 0 || (word & 0xFFFFFC1F) == 0xD63F0000;
            }

            if ((word & 0x0A000000) == 0x08000000)
            {
                var load = (word >> 22 & 1) == 1;
                return load && ((word & 0x1F) == 0 || (word & 0x3A000000) == 0x28000000 && (word >> 10 & 0x1F) == 0);
            }

            if ((word & 0x1C000000) == 0x14000000 || (word & 0x1C000000) == 0x10000000 && (word & 0x1F) == 31)
            {
                return false;
            }

            return (word & 0x1F) == 0;
        }
    }

    private sealed class DecodedNativeStubInspector(
        TargetAbiDescriptor abiDescriptor) : INativeStubInspector
    {
        private readonly string? _firstArgRegister = abiDescriptor.CallArgumentRegisters.FirstOrDefault();

        public bool IsIdentityReturnStub(NativeDecompilerSession session, OutliningCandidate candidate)
        {
            if (candidate.CodeBytes <= 0 || candidate.CodeBytes > 8)
            {
                return false;
            }

            if (session.TryReadCodeBytes(candidate.Address, candidate.CodeBytes) is not { } bytes)
            {
                return false;
            }

            var instructions = session.InstructionDecoder.Decode(bytes.Span, candidate.Address).Instructions;
            if (instructions.Length != 1)
            {
                return false;
            }

            var classifier = MachineAnalysisBackendRegistry.TryGetFlowClassifier(session.BinaryImage.Architecture);
            return classifier?.Classify(instructions[0]) == MachineFlowKind.Return;
        }

        public CandidateTouch ClassifyFieldOrCallTouch(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            long offset,
            int objectHeaderBytes,
            HashSet<ulong>? targets)
        {
            if (candidate.CodeBytes <= 0 || session.TryReadCodeBytes(candidate.Address, candidate.CodeBytes) is not { } bytes)
            {
                return CandidateTouch.Unknown;
            }

            var instructions = session.InstructionDecoder.Decode(bytes.Span, candidate.Address).Instructions;
            var classifier = MachineAnalysisBackendRegistry.TryGetFlowClassifier(session.BinaryImage.Architecture);
            var touched = CandidateTouch.No;
            var receiverLive = _firstArgRegister is not null;
            foreach (var instruction in instructions)
            {
                var flow = classifier?.Classify(instruction) ?? MachineFlowKind.Normal;
                if (targets is not null)
                {
                    if (flow is MachineFlowKind.DirectCall or MachineFlowKind.DirectBranch
                        && (classifier?.GetTarget(instruction) ?? instruction.BranchTarget) is { } target
                        && targets.Contains(target))
                    {
                        return CandidateTouch.Direct;
                    }
                }
                else
                {
                    foreach (var operand in instruction.Operands)
                    {
                        if (operand.Memory is not { } memory)
                        {
                            continue;
                        }

                        var disp = memory.Displacement;
                        var width = Math.Max(1, abiDescriptor.PointerSize);
                        if ((offset >= disp && offset < disp + width)
                            || (offset - objectHeaderBytes >= disp && offset - objectHeaderBytes < disp + width))
                        {
                            var baseCanon = memory.Base is { } reg
                                ? abiDescriptor.CanonicalArgumentRegister(reg.CanonicalName)
                                : null;
                            if (receiverLive && string.Equals(baseCanon, _firstArgRegister, StringComparison.OrdinalIgnoreCase))
                            {
                                return CandidateTouch.Receiver;
                            }

                            touched = CandidateTouch.Direct;
                        }
                    }
                }

                if (flow is MachineFlowKind.DirectCall or MachineFlowKind.IndirectCall)
                {
                    receiverLive = false;
                }
                else if (instruction.Operands.Length > 0
                    && instruction.Operands[0].Register is { } written
                    && string.Equals(
                        abiDescriptor.CanonicalArgumentRegister(written.CanonicalName),
                        _firstArgRegister,
                        StringComparison.OrdinalIgnoreCase))
                {
                    receiverLive = false;
                }
            }

            return targets is null ? touched : CandidateTouch.Unknown;
        }

        public bool MayBeSingleBlockValueFunction(NativeDecompilerSession session, OutliningCandidate candidate)
        {
            if (candidate.CodeBytes <= 0 || session.TryReadCodeBytes(candidate.Address, candidate.CodeBytes) is not { } bytes)
            {
                return true;
            }

            var instructions = session.InstructionDecoder.Decode(bytes.Span, candidate.Address).Instructions;
            var classifier = MachineAnalysisBackendRegistry.TryGetFlowClassifier(session.BinaryImage.Architecture);
            if (classifier is null)
            {
                return true;
            }

            var start = candidate.Address;
            var end = start + (ulong)candidate.CodeBytes;
            foreach (var instruction in instructions)
            {
                var flow = classifier.Classify(instruction);
                if (flow == MachineFlowKind.IndirectBranch)
                {
                    return false;
                }

                if (flow == MachineFlowKind.Conditional)
                {
                    var target = classifier.GetTarget(instruction) ?? instruction.BranchTarget;
                    if (target is not { } dst || dst <= instruction.Address || dst - instruction.Address > 32)
                    {
                        return false;
                    }
                }
                else if (flow == MachineFlowKind.DirectBranch)
                {
                    var target = classifier.GetTarget(instruction) ?? instruction.BranchTarget;
                    if (target is { } dst && dst >= start && dst < end)
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        public bool MayCallAnyTarget(
            NativeDecompilerSession session,
            OutliningCandidate candidate,
            IReadOnlyDictionary<ulong, ScriptMethodRecord> byAddress,
            HashSet<ulong> triggerTargets,
            out bool directTouch)
        {
            directTouch = false;
            if (candidate.CodeBytes <= 0 || session.TryReadCodeBytes(candidate.Address, candidate.CodeBytes) is not { } bytes)
            {
                return true;
            }

            var instructions = session.InstructionDecoder.Decode(bytes.Span, candidate.Address).Instructions;
            var classifier = MachineAnalysisBackendRegistry.TryGetFlowClassifier(session.BinaryImage.Architecture);
            if (classifier is null)
            {
                return true;
            }

            var hasIndirect = false;
            foreach (var instruction in instructions)
            {
                var flow = classifier.Classify(instruction);
                if (flow is MachineFlowKind.DirectCall or MachineFlowKind.DirectBranch)
                {
                    var target = classifier.GetTarget(instruction) ?? instruction.BranchTarget;
                    if (target is { } resolved && triggerTargets.Contains(resolved))
                    {
                        directTouch = true;
                        return true;
                    }
                }
                else if (flow is MachineFlowKind.IndirectCall or MachineFlowKind.IndirectBranch)
                {
                    hasIndirect = true;
                }
            }

            return hasIndirect;
        }
    }
}
