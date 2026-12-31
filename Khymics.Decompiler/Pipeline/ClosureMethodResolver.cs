using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按 usage 名找回闭包方法并分析出语义 IR。会话构造完管道之后再 <see cref="Attach"/>，
/// 避免构造期循环依赖。
/// </summary>
internal interface INestedStateMachineLookup
{
    TypeKey? TryFindNestedStateMachine(MethodKey hostMethod, bool expectAsync, IInstanceFieldLookup? fields);
}

internal sealed class ClosureMethodResolver : IClosureMethodResolver, IClosureSwitchLookup, INestedStateMachineLookup
{
    private NativeDecompilerSession? _session;
    private readonly AsyncLocal<ImmutableHashSet<ulong>?> _analyzing = new();
    private readonly ConcurrentDictionary<string, SemanticMethod?> _cache = new(StringComparer.Ordinal);
    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, Structuring.ISwitchStructureProvider> _closureSwitches = new();
    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, Disassembly.JumpTableRegistry> _closureRegistries = new();
    private readonly AsyncLocal<ImmutableStack<List<ClosureSwitchHelper.CapturedJumpTableSnapshot>>?> _capturingSwitches = new();

    public void CaptureCurrentSwitchProvider(SemanticMethod method, Structuring.ISwitchStructureProvider? switches)
    {
        if (_capturingSwitches.Value is { IsEmpty: false } stack)
        {
            var sourceRegistry = ClosureSwitchHelper.ExtractRegistry(switches);
            var snapshot = ClosureSwitchHelper.SnapshotRegistryForMethod(method, sourceRegistry);
            if (snapshot is not null || switches is not null)
            {
                stack.Peek().Add(new ClosureSwitchHelper.CapturedJumpTableSnapshot(method, snapshot, sourceRegistry, switches));
            }
        }
    }

    public Structuring.ISwitchStructureProvider? GetClosureSwitchProvider(SemanticMethod closureMethod) =>
        _closureSwitches.TryGetValue(closureMethod, out var provider) ? provider : null;

    public Disassembly.JumpTableRegistry? GetClosureJumpTableRegistry(SemanticMethod closureMethod) =>
        _closureRegistries.TryGetValue(closureMethod, out var registry) ? registry : null;

    public void Attach(NativeDecompilerSession session) =>
        _session = session ?? throw new ArgumentNullException(nameof(session));

    /// <summary>正在分析的方法（script 名），最内层在栈顶：泛型宿主按它的实例挑闭包 / 状态机的那一份实例。</summary>
    private readonly AsyncLocal<ImmutableStack<string>?> _hosts = new();

    internal void EnterHost(string scriptName) =>
        _hosts.Value = (_hosts.Value ?? ImmutableStack<string>.Empty).Push(scriptName);

    internal void ExitHost()
    {
        if (_hosts.Value is { IsEmpty: false } stack)
        {
            _hosts.Value = stack.Pop();
        }
    }

    private bool TryPeekHost(out string host)
    {
        if (_hosts.Value is { IsEmpty: false } stack)
        {
            host = stack.Peek();
            return true;
        }

        host = string.Empty;
        return false;
    }

    private static readonly bool s_trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLOSURE") == "1";

    private static void Trace(string message)
    {
        if (s_trace)
        {
            Console.Error.WriteLine("[closure] " + message);
        }
    }

    private sealed record CachedClosureRecord(
        SemanticMethod? Semantic,
        Disassembly.JumpTableRegistry? Registry,
        Structuring.ISwitchStructureProvider? Switch);

    private const int MaxNativeInlinableBlocks = 24;
    private readonly ConcurrentDictionary<(ulong Address, string Return), SemanticMethod?> _natives = new();
    private readonly ConcurrentDictionary<(ulong Address, uint Token, string Name), CachedClosureRecord> _recordCache = new();
    private readonly ConcurrentDictionary<ulong, byte> _nonInlinableNativeAddresses = new();

    public SemanticMethod? ResolveNativeFunction(ulong address) => ResolveNativeFunction(address, null);

    public SemanticMethod? ResolveNativeFloatLanes(ulong address, int laneCount)
    {
        if (_session is null || laneCount is < 2 or > 4 || _nonInlinableNativeAddresses.ContainsKey(address))
        {
            return null;
        }

        var key = (address, $"lanes:{laneCount}");
        if (_natives.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var active = _analyzing.Value ?? ImmutableHashSet<ulong>.Empty;
        if (active.Contains(address))
        {
            return null;
        }

        _analyzing.Value = active.Add(address);
        try
        {
            var semantic = _session.AnalyzeNativeFloatLanes(address, laneCount, _session.ActiveCancellation);
            if (semantic is not null && semantic.Blocks.Count > MaxNativeInlinableBlocks)
            {
                _nonInlinableNativeAddresses.TryAdd(address, 1);
            }

            _natives[key] = semantic;
            return semantic;
        }
        catch (Exception exception) when (exception is
            InvalidDataException
            or KeyNotFoundException
            or NotSupportedException
            or ArgumentException
            or InvalidOperationException
            or OverflowException)
        {
            Trace($"原生多浮点函数 0x{address:X} ({laneCount} lanes) 分析失败：{exception.GetType().Name}: {exception.Message}");
            _natives[key] = null;
            return null;
        }
        finally
        {
            _analyzing.Value = active;
        }
    }

    public SemanticMethod? ResolveNativeFunction(ulong address, TypeConstraint? returnType)
    {
        if (_session is null || _nonInlinableNativeAddresses.ContainsKey(address))
        {
            return null;
        }

        var key = (address, returnType is null or TypeConstraint.Unknown ? "" : SemanticDump.Type(returnType));
        if (_natives.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var active = _analyzing.Value ?? ImmutableHashSet<ulong>.Empty;
        if (active.Contains(address))
        {
            return null;
        }

        _analyzing.Value = active.Add(address);
        try
        {
            var semantic = _session.AnalyzeNativeFunction(address, returnType, _session.ActiveCancellation);
            if (semantic is not null && semantic.Blocks.Count > MaxNativeInlinableBlocks)
            {
                _nonInlinableNativeAddresses.TryAdd(address, 1);
            }

            _natives[key] = semantic;
            return semantic;
        }
        catch (Exception exception) when (exception is
            InvalidDataException
            or KeyNotFoundException
            or NotSupportedException
            or ArgumentException
            or InvalidOperationException
            or OverflowException)
        {
            Trace($"原生函数 0x{address:X} 分析失败：{exception.GetType().Name}: {exception.Message}");
            _natives[key] = null;
            return null;
        }
        finally
        {
            _analyzing.Value = active;
        }
    }

    public SemanticMethod? ResolveClosure(string metadataMethodUsage, TypeKey enclosingType)
    {
        if (_session is null || string.IsNullOrWhiteSpace(metadataMethodUsage))
        {
            return null;
        }

        // 同一个 usage 名（命名空间 + 编译器类型名）可能在几个外层类型里各有一个（Benchmark01.<Start>d__10 与
        // Benchmark01_UGUI.<Start>d__10）：缓存要连外层类型、宿主类型及当前宿主方法泛型签名一起作键，否则后来的宿主会拿到别人的 MoveNext。
        var hostType = ResolveEnclosingHostType(enclosingType);
        var hostMethod = SemanticMethodContext.Current;
        var instance = TryPeekHost(out var host) ? Instantiation(host) : "";
        var hostSigKey = hostMethod is { } hm
            ? $"{hm.DeclaringType.FullName}::{hm.Name}`{hm.Arguments.Length}"
            : string.Empty;
        var cacheKey = metadataMethodUsage + "|" + enclosingType + "|" + hostType + "|" + instance + "|" + hostSigKey;
        if (_cache.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        if (!FactDbVirtualDispatchResolver.TryParseUsageName(
                metadataMethodUsage,
                out _,
                out var fullName,
                out var methodName))
        {
            _cache[cacheKey] = null;
            return null;
        }

        var typeName = fullName.Contains('.', StringComparison.Ordinal)
            ? fullName[(fullName.LastIndexOf('.') + 1)..]
            : fullName;
        var ordinal = CompilerGeneratedNames.ClosureOrdinal(methodName);
        // 从状态机 / 显示类的 MoveNext 里解析闭包时，顺着嵌套声明链还原到真正的非编译器宿主类型，
        // 避免直接置空导致不同外层类型里的同名 `<Start>d__10` / `<>c__DisplayClass0_0` 互相串绑。
        string? enclosing = IsCompilerGeneratedTypeName(hostType.Name) ? null : hostType.Name;

        // 1) ECMA-335 元数据嵌套声明链 + Token 精确解析（优先于纯字符串匹配，天然支持混淆重命名显示类/状态机及同名嵌套类型消歧）。
        var matches = TryResolveViaMetadataTokens(fullName, typeName, methodName, ordinal, enclosingType, hostType);

        // 2) usage 里的类型是全路径（`PlayerManager.<>c__DisplayClass25_0`），script 名就是 `全路径$$方法名`。
        if (matches.Length == 0)
        {
            var exact = CompilerGeneratedNames.Normalize(fullName + "$$" + methodName);
            matches = _session.Methods
                .Where(record => string.Equals(CompilerGeneratedNames.Normalize(record.Name), exact, StringComparison.Ordinal))
                .ToArray();
        }

        // 泛型闭包 / 泛型局部函数：usage 带着全路径与元数（`Outer.<>c__DisplayClass32_1`2::<M>b__1`），
        // script 名里是实参表（`Outer.<>c__DisplayClass32_1<T1, T2>$$<M>b__1`）。
        if (matches.Length != 1)
        {
            var fullDefinition = CompilerGeneratedNames.Normalize(
                StripArity(fullName) + "$$" + StripArity(methodName));
            var definitionMatches = _session.Methods
                .Where(record => string.Equals(
                    CompilerGeneratedNames.Normalize(WithoutInstantiation(record.Name)),
                    fullDefinition,
                    StringComparison.Ordinal))
                .ToArray();
            if (definitionMatches.Length > 0 && (matches.Length == 0 || definitionMatches.Length < matches.Length))
            {
                matches = definitionMatches;
            }
        }

        // 编译器类型嵌在宿主类型里：script 名是「宿主全名.编译器类型$$方法」，先按这个整名对。
        if (matches.Length == 0 && !string.IsNullOrEmpty(enclosing))
        {
            var nested = CompilerGeneratedNames.Normalize(
                EnclosingFullName(hostType) + "." + typeName + "$$" + methodName);
            var nestedMatches = _session.Methods
                .Where(record => string.Equals(CompilerGeneratedNames.Normalize(record.Name), nested, StringComparison.Ordinal))
                .ToArray();
            if (nestedMatches.Length == 1)
            {
                matches = nestedMatches;
            }
        }

        if (matches.Length == 0)
        {
            matches = _session.Methods
                .Where(record => MatchesClosure(record.Name, typeName, methodName, ordinal, enclosing))
                .ToArray();
        }

        if (matches.Length == 0)
        {
            matches = _session.Methods
                .Where(record => MatchesClosure(record.Name, typeName, methodName, ordinal, enclosing: null))
                .ToArray();
        }

        if (matches.Length > 1)
        {
            matches = DistinctClosureInstances(matches);
        }

        // 只有方法表的转储里编译器类型的 script 名不带外层类型（`<SpawnEnemySoldier>d__13$$MoveNext`）：两个宿主各有一个同名状态机时
        // 名字分不开。metadata 里嵌套类型记着外层类型，按入口地址找回方法定义，留下声明类型嵌在这个宿主里的那个。
        if (matches.Length > 1)
        {
            var hosted = matches
                .Where(record => _session.Adapters.EnclosingTypeOfMethodAt(record.Address) is { } outer
                    && (TypeKey.SameDefinition(outer, hostType)
                        || TypeKey.SameDefinition(ResolveEnclosingHostType(outer), hostType)
                        || TypeKey.SameDefinition(outer, enclosingType)
                        || _session.Adapters.IsNestedInType(outer, hostType)
                        || _session.Adapters.IsNestedInType(outer, enclosingType)))
                .ToArray();
            if (hosted.Length > 0 && hosted.Length < matches.Length)
            {
                matches = hosted;
            }
        }

        // 同一个闭包 / 状态机的几份泛型实例（`<ReturnSelf>d__2<object>` 与 `<…__Il2CppFullySharedGenericType>`）：
        // Roslyn 把方法级类型参数搬到编译器生成的类型上，宿主实例的实参就是它的实参，按宿主挑那一份。
        if (matches.Length > 1
            && SameInstance([.. matches.Select(record => record.Name)], GenericDefinition(fullName, methodName), instance) is { } pick)
        {
            matches = [matches[pick]];
        }

        if (matches.Length != 1)
        {
            Trace($"闭包 {metadataMethodUsage} 匹配到 {matches.Length} 个方法，不解析：{string.Join(" | ", matches.Take(6).Select(record => record.Name))}；宿主实例 {instance}");
            _cache[cacheKey] = null;
            return null;
        }

        var recordKey = (matches[0].Address, matches[0].Token ?? 0u, matches[0].Name);
        SemanticMethod? semantic;
        Disassembly.JumpTableRegistry? capturedRegistry;
        Structuring.ISwitchStructureProvider? normalizedSwitch;
        if (_recordCache.TryGetValue(recordKey, out var cachedRecord))
        {
            (semantic, capturedRegistry, normalizedSwitch) = cachedRecord;
        }
        else
        {
            var active = _analyzing.Value ?? ImmutableHashSet<ulong>.Empty;
            if (active.Contains(matches[0].Address))
            {
                // 正在分析中（递归）：这次给不出体，但不能把失败缓存住——外层分析完之后再问就能拿到。
                Trace($"闭包 {metadataMethodUsage} 正在分析中，暂不解析");
                return null;
            }

            _analyzing.Value = active.Add(matches[0].Address);
            var prevSwitchStack = _capturingSwitches.Value ?? ImmutableStack<List<ClosureSwitchHelper.CapturedJumpTableSnapshot>>.Empty;
            var capturedSnapshots = new List<ClosureSwitchHelper.CapturedJumpTableSnapshot>();
            _capturingSwitches.Value = prevSwitchStack.Push(capturedSnapshots);
            try
            {
                semantic = _session.AnalyzeSemanticRecord(matches[0], _session.ActiveCancellation, forClosureInlining: true);
                capturedRegistry = null;
                normalizedSwitch = null;
                if (semantic is not null && semantic.Blocks.Count > MaxNativeInlinableBlocks)
                {
                    _nonInlinableNativeAddresses.TryAdd(matches[0].Address, 1);
                }

                if (semantic is not null && capturedSnapshots.Count > 0)
                {
                    capturedRegistry = ClosureSwitchHelper.BuildVerifiedSnapshot(
                        capturedSnapshots,
                        semantic,
                        out _,
                        out var fallbackProvider);
                    normalizedSwitch = capturedRegistry is not null
                        ? ClosureSwitchHelper.WrapNormalizing(new Structuring.JumpTableSwitchProvider(capturedRegistry))
                        : ClosureSwitchHelper.WrapNormalizing(fallbackProvider);
                }

                _recordCache[recordKey] = new CachedClosureRecord(semantic, capturedRegistry, normalizedSwitch);
            }
            catch (Exception exception) when (exception is
                InvalidDataException
                or KeyNotFoundException
                or NotSupportedException
                or ArgumentException
                or InvalidOperationException
                or OverflowException)
            {
                Trace($"闭包 {metadataMethodUsage} ({matches[0].Name} @ 0x{matches[0].Address:X}) 分析失败：{exception.GetType().Name}: {exception.Message}");
                _cache[cacheKey] = null;
                return null;
            }
            finally
            {
                _capturingSwitches.Value = prevSwitchStack;
                _analyzing.Value = active;
            }
        }

        if (semantic is not null)
        {
            if (normalizedSwitch is not null)
            {
                _closureSwitches.AddOrUpdate(semantic, normalizedSwitch);
            }

            if (capturedRegistry is not null)
            {
                _closureRegistries.AddOrUpdate(semantic, capturedRegistry);
            }
        }

        if (semantic is not null && hostMethod is { } activeHost)
        {
            semantic = SubstituteHostTypeParameters(semantic, activeHost);
            if (normalizedSwitch is not null)
            {
                _closureSwitches.AddOrUpdate(semantic, normalizedSwitch);
            }

            if (capturedRegistry is not null)
            {
                _closureRegistries.AddOrUpdate(semantic, capturedRegistry);
            }
        }

        if (semantic is not null)
        {
            _cache[cacheKey] = semantic;
        }
        return semantic;
    }

    private ScriptMethodRecord[] TryResolveViaMetadataTokens(
        string fullName,
        string typeName,
        string methodName,
        string ordinal,
        TypeKey enclosingType,
        TypeKey hostType)
    {
        if (_session is null)
        {
            return [];
        }

        var adapters = _session.Adapters;
        var facts = adapters.OutliningFacts;
        var enclosingDef = adapters.ResolveCompilerOrUserTypeDefinition(enclosingType);
        var hostDef = adapters.ResolveCompilerOrUserTypeDefinition(hostType);
        if (enclosingDef is null && hostDef is null)
        {
            return [];
        }

        var strippedType = StripArity(typeName);
        var strippedFull = StripArity(fullName).Replace('+', '.').Replace('/', '.');
        var strippedMethod = StripArity(methodName);
        var candidateTypes = new List<TypeDefinition>();

        foreach (var typeFact in facts.Types.Values)
        {
            var td = typeFact.Value;
            var matchesScope = td.Index == enclosingDef?.Index
                || IsTransitivelyNestedIn(facts, td, enclosingDef?.Index, hostDef?.Index);
            if (!matchesScope)
            {
                continue;
            }

            var tdSimple = StripArity(CompilerGeneratedNames.NestedSimpleName(td.Name));
            if (!CompilerGeneratedNames.Same(tdSimple, strippedType))
            {
                continue;
            }

            if (adapters.OutliningTypeKey(td.Index) is { } tdKey)
            {
                var tdFull = EnclosingFullName(PrintedGenericTypeKeys.Normalize(tdKey) with { GenericArguments = [] });
                if (CompilerGeneratedNames.Same(StripArity(tdFull), strippedFull))
                {
                    candidateTypes.Clear();
                    candidateTypes.Add(td);
                    break;
                }
            }

            candidateTypes.Add(td);
        }

        if (candidateTypes.Count != 1)
        {
            return [];
        }

        var targetType = candidateTypes[0];
        var matchedTokens = new HashSet<uint>();
        var matchedIndices = new HashSet<int>();
        for (var mIdx = targetType.Methods.Start; mIdx < targetType.Methods.End; mIdx++)
        {
            if (!facts.Methods.TryGetValue(mIdx, out var mFact))
            {
                continue;
            }

            var mName = StripArity(mFact.Value.Name);
            var isMatch = CompilerGeneratedNames.Same(mName, strippedMethod)
                || mName.EndsWith("." + strippedMethod, StringComparison.Ordinal)
                || (!string.IsNullOrEmpty(ordinal) && CompilerGeneratedNames.Same(CompilerGeneratedNames.ClosureOrdinal(mName), ordinal));
            if (!isMatch)
            {
                continue;
            }

            matchedIndices.Add(mIdx);
            if (mFact.Value.Token is { } tok and not 0)
            {
                matchedTokens.Add(tok);
            }
        }

        if (matchedIndices.Count != 1)
        {
            return [];
        }

        return _session.Methods
            .Where(record =>
                (record.MethodDefinitionIndex is { } defIdx && matchedIndices.Contains(defIdx))
                || (record.MethodDefinitionIndex is null
                    && record.Token is { } tok and not 0
                    && matchedTokens.Contains(tok)
                    && (string.IsNullOrEmpty(targetType.AssemblyName)
                        || TypeKey.SameAssemblyOrCoreLib(record.ImageName, targetType.AssemblyName))))
            .ToArray();
    }

    private static bool IsTransitivelyNestedIn(FactDb facts, TypeDefinition candidate, int? enclosingIdx, int? hostIdx)
    {
        var current = candidate;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 8 && current.DeclaringTypeIndex is { } parentIdx && seen.Add(current.Index); depth++)
        {
            if (parentIdx == enclosingIdx || parentIdx == hostIdx)
            {
                return true;
            }

            if (!facts.Types.TryGetValue(parentIdx, out var parentFact))
            {
                break;
            }

            current = parentFact.Value;
        }

        return false;
    }

    private SemanticMethod SubstituteHostTypeParameters(SemanticMethod method, MethodKey hostMethod)
    {
        if (_session is null
            || !_session.Adapters.TryMapStateMachineTypeParameters(
                method.Method.DeclaringType,
                hostMethod,
                out var map)
            || map.Count == 0)
        {
            return method;
        }

        TypeKey MapKey(TypeKey key)
        {
            if (FactDbSemanticAdapters.IsBareTypeParameter(key) && map.TryGetValue(key.Name, out var mapped))
            {
                return mapped;
            }

            if (string.IsNullOrEmpty(key.Assembly)
                && string.IsNullOrEmpty(key.Namespace)
                && key.Arguments.IsDefaultOrEmpty
                && key.Name.IndexOf('[') is > 0 and var bracketIdx)
            {
                var stem = key.Name[..bracketIdx];
                var suffix = key.Name[bracketIdx..];
                if (map.TryGetValue(stem, out var mappedElem))
                {
                    return mappedElem with { Name = mappedElem.Name + suffix };
                }
            }

            if (key.Arguments.IsDefaultOrEmpty)
            {
                return key;
            }

            var changed = false;
            var args = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
            foreach (var arg in key.Arguments)
            {
                var nextArg = MapKey(arg);
                changed |= nextArg != arg;
                args.Add(nextArg);
            }

            return changed ? key with { GenericArguments = args.ToImmutable() } : key;
        }

        TypeConstraint MapConstraint(TypeConstraint constraint) =>
            constraint switch
            {
                TypeConstraint.ManagedReference { Type: { } mrType } mr => mr with { Type = MapKey(mrType) },
                TypeConstraint.ManagedValue mv => mv with { Type = MapKey(mv.Type) },
                TypeConstraint.ManagedByRef { Type: { } mbrType } mbr => mbr with { Type = MapKey(mbrType) },
                TypeConstraint.Enum en => en with { Type = MapKey(en.Type) },
                TypeConstraint.NativePointer { Pointee: { } pt } np => np with { Pointee = MapConstraint(pt) },
                _ => constraint
            };

        SemanticExpression RewriteExpr(SemanticExpression expr) =>
            expr switch
            {
                SemanticExpression.Local loc => loc with { Type = MapConstraint(loc.Type) },
                SemanticExpression.Parameter p => p with { Type = MapConstraint(p.Type) },
                SemanticExpression.Constant c => c with { Type = MapConstraint(c.Type) },
                SemanticExpression.Field f => f with
                {
                    Key = f.Key with { DeclaringType = MapKey(f.Key.DeclaringType) },
                    Type = MapConstraint(f.Type)
                },
                SemanticExpression.Call call => call with
                {
                    Method = call.Method is { } m
                        ? m with
                        {
                            DeclaringType = MapKey(m.DeclaringType),
                            GenericArguments = m.Arguments.IsDefaultOrEmpty
                                ? m.Arguments
                                : [.. m.Arguments.Select(MapKey)]
                        }
                        : null,
                    Type = MapConstraint(call.Type),
                    ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty
                        ? call.ParameterTypes
                        : [.. call.ParameterTypes.Select(MapConstraint)]
                },
                SemanticExpression.NewObject created => created with
                {
                    ObjectType = MapKey(created.ObjectType),
                    Type = MapConstraint(created.Type),
                    ParameterTypes = created.ParameterTypes.IsDefaultOrEmpty
                        ? created.ParameterTypes
                        : [.. created.ParameterTypes.Select(MapConstraint)]
                },
                SemanticExpression.Unary u => u with { Type = MapConstraint(u.Type) },
                SemanticExpression.Binary b => b with { Type = MapConstraint(b.Type) },
                SemanticExpression.RuntimeIntrinsic ri => ri with { Type = MapConstraint(ri.Type) },
                _ => expr
            };

        var anyChanged = false;
        var rebuiltBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var stmt in block.Statements)
            {
                var nextStmt = SemanticExpressionMap.Map(stmt, RewriteExpr);
                blockChanged |= !ReferenceEquals(nextStmt, stmt);
                stmts.Add(nextStmt);
            }

            anyChanged |= blockChanged;
            rebuiltBlocks.Add(blockChanged ? block with { Statements = stmts.ToImmutable() } : block);
        }

        if (!anyChanged)
        {
            return method;
        }

        var mappedParams = method.Parameters
            .Select(p => p with { Type = MapConstraint(p.Type) })
            .ToImmutableArray();
        var rebuilt = new SemanticMethod(
            method.Method,
            method.IsStatic,
            MapConstraint(method.ReturnType),
            mappedParams)
        {
            EntryBlockId = method.EntryBlockId
        };
        rebuilt.CopyMetadataFrom(method, copyDiagnostics: true);
        foreach (var b in rebuiltBlocks)
        {
            rebuilt.AddBlock(b);
        }

        return rebuilt;
    }

    internal TypeKey ResolveEnclosingHostType(TypeKey type)
    {
        if (_session is not null)
        {
            var current = _session.Adapters.ResolveCompilerOrUserTypeDefinition(type);
            if (current is not null
                && (IsCompilerGeneratedTypeName(type.Name)
                    || (_session.Adapters.CustomAttributes?.IsCompilerGenerated(current.Index) == true && current.DeclaringTypeIndex is not null)))
            {
                var seen = new HashSet<int>();
                for (var depth = 0; depth < 8 && current is { DeclaringTypeIndex: { } parentIdx } && seen.Add(current.Index); depth++)
                {
                    if (_session.Adapters.OutliningTypeAt(parentIdx) is not { } parentDef)
                    {
                        break;
                    }

                    current = parentDef;
                    var parentCompilerGenerated = IsCompilerGeneratedTypeName(parentDef.Name)
                        || (_session.Adapters.CustomAttributes?.IsCompilerGenerated(parentDef.Index) == true && parentDef.DeclaringTypeIndex is not null);
                    if (!parentCompilerGenerated
                        && _session.Adapters.OutliningTypeKey(parentDef.Index) is { } hostKey)
                    {
                        return hostKey;
                    }
                }
            }
        }

        if (!IsCompilerGeneratedTypeName(type.Name))
        {
            return type;
        }

        // 无 metadata 嵌套表时，按 `<` 前的嵌套分隔符（`Outer+<>c__DisplayClass0_0` / `Outer.<Start>d__10`）回退提取宿主名。
        var normalized = type.Name.Replace('+', '.').Replace('/', '.');
        var markerAt = normalized.IndexOf('<');
        if (markerAt > 1)
        {
            var dot = normalized.LastIndexOf('.', markerAt - 1);
            if (dot > 0)
            {
                var outerName = normalized[..dot];
                if (!IsCompilerGeneratedTypeName(outerName))
                {
                    return new TypeKey(type.Assembly, type.Namespace, outerName);
                }
            }
        }

        return type;
    }

    private static bool IsCompilerGeneratedTypeName(string name) =>
        DisplayClassLambdaFolding.IsStateMachineName(name)
        || DisplayClassLambdaFolding.IsDisplayClassName(name);

    /// <summary>
    /// script 名里的泛型实参段，按出现顺序连起来：跟在标识符字符后面的 <c>&lt;…&gt;</c>（括号配平）。
    /// 编译器名里打头的 <c>&lt;Name&gt;</c>（<c>.&lt;ReturnSelf&gt;d__2</c>、<c>$$&lt;M&gt;b__0</c>）前面不是标识符字符，不算。
    /// </summary>
    internal static string Instantiation(string scriptName) => string.Concat(InstantiationSpans(scriptName).Select(span => scriptName[span.Start..span.End]));

    // 转储和注册表可能各记录一次同一个实例，只有编译器名称的转义不同。
    // 地址还会被不同方法或泛型实例共享，仅凭地址去重会串绑闭包。
    internal static ScriptMethodRecord[] DistinctClosureInstances(ScriptMethodRecord[] records)
    {
        var result = new List<ScriptMethodRecord>(records.Length);
        foreach (var group in records.GroupBy(record =>
            (record.ImageName, record.Address, record.Token, Name: CompilerGeneratedNames.Normalize(record.Name))))
        {
            if (group.Key.Token is null or 0
                || group.Count() != 2
                || group.First().MethodDefinitionIndex.HasValue == group.Last().MethodDefinitionIndex.HasValue)
            {
                result.AddRange(group);
                continue;
            }

            result.Add(group.Single(record => record.MethodDefinitionIndex.HasValue));
        }
        return [.. result];
    }

    /// <summary>
    /// 候选里 usage 那个泛型方法（<paramref name="definition"/>，见 <see cref="GenericDefinition"/>）的几份实例：去掉实例段后
    /// 同一个全名、至少两份时，实例段与宿主相同的那一个的下标；不止一个或没有就是 null。
    /// 按名字的模糊匹配还会带进同类型里别的闭包，先按定义筛掉。
    /// </summary>
    internal static int? SameInstance(IReadOnlyList<string> names, string definition, string instance)
    {
        // 转储里的 script 名可能是规整过的（`__c__DisplayClass43_1`），usage 还是原样（`<>c__DisplayClass43_1`）。
        definition = CompilerGeneratedNames.Normalize(definition);
        var instances = names
            .Select((name, index) => (Name: name, Index: index))
            .Where(pair => CompilerGeneratedNames.Normalize(SimpleKey(WithoutInstantiation(pair.Name))) == definition)
            .ToArray();
        if (instances.Length == 1)
        {
            return instances[0].Index;
        }

        if (instances.Length < 2
            || instances.Select(pair => CompilerGeneratedNames.Normalize(WithoutInstantiation(pair.Name))).Distinct(StringComparer.Ordinal).Count() != 1)
        {
            return null;
        }

        var hits = instances.Where(pair => Instantiation(pair.Name) == instance).ToArray();
        if (hits is [var hit])
        {
            return hit.Index;
        }

        // 非泛型宿主里的泛型局部函数 / 闭包（例如 `void M() { void Local<T>() { ... } }`）：
        // 宿主没有类型实参，局部函数本身既有共享引用实例（`<object>`）也有完全共享实例（`<__Il2CppFullySharedGenericType>`）。
        // 优先取纯引用共享实例（无 FGS 盒装/memcpy 协议噪声），其次取唯一的非 FGS 实例。
        if (string.IsNullOrEmpty(instance))
        {
            var objectShared = instances.Where(pair => IsPureObjectInstantiation(Instantiation(pair.Name))).ToArray();
            if (objectShared is [var sharedHit])
            {
                return sharedHit.Index;
            }

            var nonFgs = instances.Where(pair => !Instantiation(pair.Name).Contains("__Il2CppFullySharedGenericType", StringComparison.Ordinal)).ToArray();
            if (nonFgs is [var nonFgsHit])
            {
                return nonFgsHit.Index;
            }
        }

        return null;
    }

    private static string StripArity(string text) =>
        System.Text.RegularExpressions.Regex.Replace(text, @"`\d+", "");

    private static bool IsPureObjectInstantiation(string instantiation)
    {
        if (instantiation.Length < 3 || instantiation[0] != '<' || instantiation[^1] != '>')
        {
            return false;
        }

        foreach (var part in instantiation[1..^1].Split(','))
        {
            if (!string.Equals(part.Trim(), "object", StringComparison.Ordinal))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// usage 里的泛型定义（<c>Outer.&lt;&gt;c__DisplayClass15_0`1</c> 与 <c>&lt;M&gt;b__0`0</c>）：去掉元数标记，只留最内层类型名与方法名
    /// ——状态机的 usage 不带中间那层嵌套类型（<c>Outer.&lt;M&gt;d__2`1</c>，script 名里是 <c>Outer.Inner.&lt;M&gt;d__2&lt;object&gt;</c>）。
    /// </summary>
    internal static string GenericDefinition(string fullName, string methodName) =>
        SimpleKey(StripArity(fullName) + "$$" + StripArity(methodName));

    private static string SimpleKey(string scriptName)
    {
        if (ScriptMethodNames.TrySplitTypeAndMethod(scriptName, out var type, out var methodName)
            && type.Length > 0)
        {
            return type[(type.LastIndexOf('.') + 1)..] + "$$" + methodName;
        }

        var separator = scriptName.IndexOf("$$", StringComparison.Ordinal);
        var fallbackType = separator < 0 ? scriptName : scriptName[..separator];
        var fallbackMethod = separator < 0 ? "" : scriptName[separator..];
        return fallbackType[(fallbackType.LastIndexOf('.') + 1)..] + fallbackMethod;
    }

    private static string WithoutInstantiation(string scriptName)
    {
        var builder = new System.Text.StringBuilder(scriptName.Length);
        var next = 0;
        foreach (var (start, end) in InstantiationSpans(scriptName))
        {
            builder.Append(scriptName, next, start - next);
            next = end;
        }

        return builder.Append(scriptName, next, scriptName.Length - next).ToString();
    }

    private static IEnumerable<(int Start, int End)> InstantiationSpans(string scriptName)
    {
        for (var index = 1; index < scriptName.Length; index++)
        {
            if (scriptName[index] != '<'
                || !(char.IsLetterOrDigit(scriptName[index - 1]) || scriptName[index - 1] == '_'))
            {
                continue;
            }

            var depth = 0;
            var end = index;
            for (; end < scriptName.Length; end++)
            {
                depth += scriptName[end] switch { '<' => 1, '>' => -1, _ => 0 };
                if (depth == 0)
                {
                    break;
                }
            }

            if (end >= scriptName.Length)
            {
                yield break;
            }

            yield return (index, end + 1);
            index = end;
        }
    }

    /// <summary>宿主类型的全名（命名空间 + 名字，嵌套分隔符统一成点）。</summary>
    private static string EnclosingFullName(TypeKey type)
    {
        var name = type.Name.Replace('+', '.').Replace('/', '.');
        return string.IsNullOrEmpty(type.Namespace) ? name : type.Namespace + "." + name;
    }

    private static bool MatchesClosure(
        string scriptName,
        string typeName,
        string methodName,
        string ordinal,
        string? enclosing)
    {
        if (string.IsNullOrEmpty(scriptName))
        {
            return false;
        }

        var typeOk = HasTypeMarker(scriptName, typeName);
        if (!typeOk)
        {
            return false;
        }

        if (!string.IsNullOrEmpty(enclosing)
            && !CompilerGeneratedNames.ScriptMentionsEnclosing(scriptName, enclosing))
        {
            return false;
        }

        var marker = "$$" + methodName;
        if (scriptName.EndsWith(marker, StringComparison.Ordinal)
            || CompilerGeneratedNames.Normalize(scriptName)
                .EndsWith("$$" + CompilerGeneratedNames.Normalize(methodName), StringComparison.Ordinal))
        {
            return true;
        }

        return !string.IsNullOrEmpty(ordinal)
            && (scriptName.Contains("$$" + ordinal, StringComparison.Ordinal)
                || CompilerGeneratedNames.ContainsNormalized(scriptName, ordinal));
    }

    private static bool HasTypeMarker(string scriptName, string typeName) =>
        CompilerGeneratedNames.ScriptMentionsType(scriptName, typeName);

    public TypeKey? TryFindNestedStateMachine(MethodKey hostMethod, bool expectAsync, IInstanceFieldLookup? fields)
    {
        if (_session is null || string.IsNullOrEmpty(hostMethod.Name))
        {
            return null;
        }

        var adapters = _session.Adapters;
        var facts = adapters.OutliningFacts;
        var hostDef = adapters.ResolveCompilerOrUserTypeDefinition(hostMethod.DeclaringType);
        if (hostDef is null)
        {
            return null;
        }

        var rawMethodName = StripArity(hostMethod.Name);
        var dot = rawMethodName.LastIndexOf('.');
        var simpleMethodName = dot >= 0 ? rawMethodName[(dot + 1)..] : rawMethodName;
        var expectedPrefix = CompilerGeneratedNames.Normalize("<" + simpleMethodName + ">d__");
        var expectedBare = CompilerGeneratedNames.Normalize("<<" + simpleMethodName + ">d");

        var matches = new List<TypeKey>();
        foreach (var typeFact in facts.Types.Values)
        {
            var td = typeFact.Value;
            if (td.DeclaringTypeIndex != hostDef.Index)
            {
                continue;
            }

            var tdSimple = StripArity(CompilerGeneratedNames.NestedSimpleName(td.Name));
            if (!DisplayClassLambdaFolding.IsStateMachineName(tdSimple))
            {
                continue;
            }

            var normSimple = CompilerGeneratedNames.Normalize(tdSimple);
            var nameMatches = false;
            if (normSimple.StartsWith(expectedPrefix, StringComparison.Ordinal))
            {
                var suffix = normSimple[expectedPrefix.Length..];
                nameMatches = suffix.Length > 0 && suffix.All(char.IsDigit);
            }
            else if (string.Equals(normSimple, expectedBare, StringComparison.Ordinal))
            {
                nameMatches = true;
            }

            if (!nameMatches || adapters.OutliningTypeKey(td.Index) is not { } tdKey)
            {
                continue;
            }

            if (fields is not null)
            {
                var hasBuilder = AsyncStateMachineFolding.HasBuilderField(fields, tdKey, hostMethod.DeclaringType);
                if (hasBuilder != expectAsync)
                {
                    continue;
                }
            }

            matches.Add(tdKey);
        }

        return matches.Count == 1 ? matches[0] : null;
    }
}
