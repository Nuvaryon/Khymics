using System.Collections.Immutable;
using System.IO;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// Owns the immutable facts and native decoder required to analyze methods from one
/// IL2CPP image. Reference source is deliberately absent from this production path.
/// </summary>
public sealed class NativeDecompilerSession : IDisposable
{
    private readonly IBinaryImage _image;
    private readonly BinaryTargetComponents _target;
    private readonly TargetAbi _abi;
    private readonly TargetAbiSpec _abiSpec;
    private readonly IMachineAnalysisBackend _backend;
    private readonly IUnwindReader _unwindReader;
    private readonly GlobalMetadata _metadata;
    private readonly FactDb _facts;
    private readonly MethodBoundaryMap _boundaries;
    private readonly ScriptMethodRecord[] _allMethods;
    private readonly ImmutableArray<ScriptMethodRecord> _synthesizedRecords;
    private readonly HashSet<ulong> _validStarts;
    private ImmutableArray<ScriptMethodRecord> _imageMethods;
    private IReadOnlyDictionary<ulong, ImmutableArray<ScriptMethodRecord>> _recordsByAddress;
    private IReadOnlyDictionary<ulong, ScriptMethodRecord> _methodsByAddress;
    private IReadOnlyDictionary<uint, ScriptMethodRecord> _methodsByToken;
    private readonly IReadOnlyDictionary<ulong, IReadOnlyList<(string Image, uint Token)>> _scriptTargets;
    private readonly Dictionary<(string Image, uint Token), MethodDefinition> _methodsByImageToken;
    private readonly System.Collections.Concurrent.ConcurrentDictionary<ulong, Disassembly.EmptyRetCallKind> _emptyRetKinds = new();
    private readonly IInstructionDecoder _decoder;
    private readonly DecompilerPipeline _pipeline;
    private readonly ControlFlowGraphOptions _graphOptions;
    private readonly ControlFlowGraphOptions _voidGraphOptions;
    private readonly IEnumMemberNamer? _enumMembers;
    private readonly MetadataMemberModel? _metadataMembers;
    private readonly ImmutableDictionary<int, ImmutableHashSet<string>>? _friendAssemblies;
    private readonly Dictionary<(string Assembly, uint Token), int> _metadataMethodByToken = [];
    private readonly IParameterDefaultLookup? _parameterDefaults;
    private readonly ClosureMethodResolver _closures;
    private readonly CalleeTemplateResolver _callees;
    private readonly FactDbSemanticAdapters _adapters;
    private readonly SharedExportBundle _shared;
    private bool _disposed;

    /// <summary>本会话（含其并行 worker）的特化撤回队列，与其它并发会话彻底隔离。</summary>
    public System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)> SpecializationWithdrawals =>
        _shared.SpecializationWithdrawals;

    private sealed record SharedExportBundle(
        Il2CppRuntimeLayout? RuntimeLayout,
        HelperAddressBindingTable HelperBindings,
        ImmutableArray<ScriptMethodRecord> ScriptMethods,
        ScriptSignatureTypeModel.SharedIndex SignatureIndex,
        TypeKey? UnityMathfType,
        PltImportedSymbolResolver ImportedSymbols,
        IReadOnlyDictionary<ulong, (ImmutableArray<int> Class, ImmutableArray<int> Method)> InstanceArguments,
        InterfaceDispatchFacts? DispatchLayout,
        DelegateInvokeFacts? DelegateLayout,
        IReadOnlyDictionary<ulong, string> PltSymbols,
        IReadOnlyDictionary<ulong, ScriptMethodRecord> BranchThunks,
        IExceptionRegionProvider ExceptionRegions,
        NoReturnAnalysisResult NoReturn,
        FieldRvaTable? FieldRva,
        ulong? DefaultsAddress,
        (IEnumMemberNamer? Enums, IParameterDefaultLookup? Defaults, CSharpShellUsings? Usings, MetadataMemberModel? Members, CustomAttributeCatalog? Attributes) MetadataTables,
        IReadOnlyDictionary<(string Image, uint Token), ulong[]> InstantiationAddresses,
        IReadOnlyDictionary<ulong, ulong> NativeFunctions,
        IMethodCloneRecognizer MethodClones,
        System.Collections.Concurrent.ConcurrentDictionary<ulong, SemanticMethod?> CalleeBodies,
        System.Collections.Concurrent.ConcurrentDictionary<ulong, StructuredStatement.Block?> CalleeStructuredBodies,
        System.Collections.Concurrent.ConcurrentDictionary<ulong, ValueFunctionTemplate?> ValueFunctionTemplates,
        System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)> SpecializationWithdrawals,
        FastAccessorInspector FastAccessorInspector,
        NativeCalleeSummarizer CalleeSummarizer);

    public NativeDecompilerSession(
        string elfPath,
        string metadataPath,
        string? scriptJsonPath,
        string imageName = "Assembly-CSharp.dll",
        int maximumMethodBytes = 64 * 1024,
        string? sourceProfilePath = null,
        ulong? codeRegistrationAddress = null,
        ulong? metadataRegistrationAddress = null,
        string? runtimeFactEvidencePath = null,
        bool allowEmptyImage = false)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(elfPath);
        ArgumentException.ThrowIfNullOrWhiteSpace(metadataPath);
        ArgumentException.ThrowIfNullOrWhiteSpace(imageName);

        var hasScriptJson = !string.IsNullOrWhiteSpace(scriptJsonPath)
            && !string.Equals(scriptJsonPath, "none", StringComparison.OrdinalIgnoreCase);

        _image = BinaryImageLoader.Load(elfPath);
        _target = BinaryTargetFactory.Create(_image);
        if (_target.Decoder is null || _target.MachineAnalysisBackend is null)
        {
            _target.Dispose();
            throw new NotSupportedException(
                _target.UnsupportedIsaReason
                ?? $"目标架构 {_image.Architecture}（{_image.Format}）暂不支持原生反编译。");
        }

        _abi = _target.Abi;
        _abiSpec = _target.AbiSpec;
        _backend = _target.MachineAnalysisBackend;
        _decoder = _target.Decoder;
        _unwindReader = _target.UnwindReader;
        var metadata = GlobalMetadata.Load(metadataPath);
        _metadata = metadata;
        var facts = new FactDb();
        _facts = facts;
        var codec = MetadataCodecFactory.Create(metadata);
        codec.PopulateFactDb(facts);
        var initialMemberModel = MetadataMemberReader.TryRead(metadata, out var parsedMembers, out _)
            ? parsedMembers
            : null;
        ImmutableArray<ScriptMethodRecord> scriptMethods = [];
        ImmutableArray<ScriptStringRecord> scriptStrings = [];
        if (hasScriptJson)
        {
            scriptMethods = ScriptMethodCatalog.ReadInFileOrder(scriptJsonPath!);
            // 只有方法表的转储里嵌套类型的记录名不带外层与命名空间：按 metadata 补成完整转储的写法（ScriptMethodNames）。
            if (initialMemberModel is not null)
            {
                scriptMethods = ScriptMethodNames.Qualify(scriptMethods, initialMemberModel);
            }

            scriptStrings = ScriptMethodCatalog.ReadStringsInFileOrder(scriptJsonPath!);
        }

        var autoSelectProfile = string.Equals(sourceProfilePath, "auto", StringComparison.OrdinalIgnoreCase)
            || (!hasScriptJson && string.IsNullOrWhiteSpace(sourceProfilePath)
                && !codeRegistrationAddress.HasValue && !metadataRegistrationAddress.HasValue);

        var helperBindings = LoadHelperBindings(
            elfPath,
            metadataPath,
            hasScriptJson ? scriptJsonPath! : string.Empty,
            autoSelectProfile ? "auto" : sourceProfilePath,
            codeRegistrationAddress,
            metadataRegistrationAddress,
            runtimeFactEvidencePath,
            imageName,
            _image,
            _decoder,
            _abi,
            _abiSpec,
            metadata,
            initialMemberModel,
            facts,
            scriptMethods,
            scriptStrings,
            codec,
            out var runtimeLayout,
            out var precomputedDefaultsAddress,
            out var precomputedAttributes);
        // 无 script.json 时，直接由 ELF + global-metadata.dat + CodeRegistration.codeGenModules 独立发现全部托管方法与 adjustor thunk。
        // 4 维画像指纹对账已在 BindRegistrationAndHelpers 内全镜像扫描之前一次性完成，此处无需二次重建与二次扫描。
        IReadOnlyDictionary<ulong, ScriptMethodRecord> adjustorThunks;
        if (!hasScriptJson)
        {
            var discovered = NativeMethodCatalog.Synthesize(_image, metadata, facts);
            scriptMethods = discovered.Methods;
            adjustorThunks = discovered.AdjustorThunks;
        }
        else
        {
            adjustorThunks = NativeMethodCatalog.ReadAdjustorThunks(_image, facts, scriptMethods);
        }

        var allMethods = scriptMethods
            .Where(record => record.Address != 0)
            .OrderBy(record => record.Address)
            .ThenBy(record => record.ImageName, StringComparer.Ordinal)
            .ThenBy(record => record.Name, StringComparer.Ordinal)
            .ThenBy(record => record.Token)
            .ToArray();
        var methods = allMethods
            .Where(record => string.Equals(
                record.ImageName,
                imageName,
                StringComparison.Ordinal))
            .OrderBy(record => record.Address)
            .ThenBy(record => record.Name, StringComparer.Ordinal)
            .ToArray();
        if (methods.Length == 0 && hasScriptJson && !allowEmptyImage)
        {
            throw new InvalidDataException(
                $"script.json 中没有 {imageName} 的非零方法地址。");
        }

        // 单遍完成已有泛型实例实参回填（Annotate）与缺失泛型实例入口合成（Synthesize），避免重复扫描 genericMethodTable。
        ImmutableArray<ScriptMethodRecord> synthesizedRecords = [];
        if (Environment.GetEnvironmentVariable("IL2CPP_DISABLE_GENERIC_POINTERS") != "1"
            && AnnotateAndSynthesizeGenericInstances(metadata, initialMemberModel, facts, _image, scriptMethods, allMethods) is var (annotated, synthesized))
        {
            if (!ReferenceEquals(annotated.AsMemory(), scriptMethods.AsMemory()) && annotated != scriptMethods)
            {
                var bySite = annotated
                    .Where(record => record.MethodDefinitionIndex is not null)
                    .GroupBy(record => (record.Address, record.Name, record.ImageName, record.Token))
                    .ToDictionary(group => group.Key, group => group.First());
                ScriptMethodRecord Annotated(ScriptMethodRecord record) =>
                    record.MethodDefinitionIndex is null && bySite.TryGetValue((record.Address, record.Name, record.ImageName, record.Token), out var known) ? known : record;
                scriptMethods = annotated;
                allMethods = [.. allMethods.Select(Annotated)];
                methods = [.. methods.Select(Annotated)];
            }

            if (!synthesized.IsEmpty)
            {
                synthesizedRecords = synthesized;
                scriptMethods = scriptMethods.AddRange(synthesized);
                allMethods =
                [
                    .. allMethods.Concat(synthesized)
                        .OrderBy(record => record.Address)
                        .ThenBy(record => record.ImageName, StringComparer.Ordinal)
                        .ThenBy(record => record.Name, StringComparer.Ordinal)
                        .ThenBy(record => record.Token)
                ];
            }
        }
        // 方法边界与按地址 / token 的索引在补上泛型实例之后再建：只有方法表的转储（trench、sanandreas）里泛型类型的方法、
        // 泛型方法只以实例存在，以前它们只进了调用目标表，导出时这些方法一律成了「本二进制里没有机器码」，
        // 切边界时它们的起点也不在，前一个方法的范围一直伸到下一个转储里有的方法。转储里已有的地址与 token 照旧优先。
        // 先按"下一个方法起点"切、不设上限，再用 .eh_frame 的 FDE 收紧；只有 FDE 缺失的方法才套
        // maximumMethodBytes 的保险。以前上限先套在这里，超过 64 KB 的方法（几百个内联 List.Add 的
        // 初始化方法）后半截不在分析范围里，跳过去的条件分支全成了"缺少目标块"。
        var unwindEnds = _unwindReader.ReadFunctionBounds(_image);
        var boundaries = ClampToUnwind(
            ScriptMethodCatalog.BuildBoundaries(
                _image,
                allMethods,
                int.MaxValue),
            unwindEnds,
            maximumMethodBytes);
        _boundaries = new MethodBoundaryMap(boundaries);
        var validStarts = boundaries
            .Select(boundary => boundary.StartAddress)
            .ToHashSet();
        _allMethods = allMethods;
        _synthesizedRecords = synthesizedRecords;
        _validStarts = validStarts;
        var (imageMethods, recordsByAddress, byAddress, byToken) = BuildImageMethodMaps(allMethods, synthesizedRecords, validStarts, imageName);
        if (byAddress.Count == 0 && !allowEmptyImage)
        {
            _target.Dispose();
            throw new InvalidDataException(
                hasScriptJson
                    ? $"script.json 中没有 {imageName} 的有效方法边界。"
                    : $"未能在 {imageName} 中独立发现任何有效方法地址（请确认已提供匹配的 source profile 或 registration 地址）。");
        }

        _imageMethods = imageMethods;
        _recordsByAddress = recordsByAddress;
        _methodsByAddress = byAddress;
        _methodsByToken = byToken;

        // 入口地址 → 那份代码是哪个值特化泛型实例：同址只有一种实参说法、无完全共享占位且至少含一个具体值类型实参时才记。
        // 只有 1 个引用类型实例化（如 List<MyClass>.Add）仍是引用共享体，绝不可强行具体化为 MyClass。
        var instanceArguments = allMethods
            .Where(record => !record.ClassArguments.IsDefaultOrEmpty || !record.MethodArguments.IsDefaultOrEmpty)
            .GroupBy(record => record.Address)
            .Where(group => group.Select(record => (string.Join(",", record.ClassArguments), string.Join(",", record.MethodArguments))).Distinct().Count() == 1)
            .Select(group => (Address: group.Key, Record: group.First()))
            .Where(entry => HasValueSpecializedArgument(facts, entry.Record.ClassArguments, entry.Record.MethodArguments))
            .ToDictionary(entry => entry.Address, entry => (entry.Record.ClassArguments, entry.Record.MethodArguments));

        // 全镜像脚本地址表（Address ≠ 0）：一个地址可对应多个方法（thunk / 共享泛型）。
        // 与流水线自身的调用解析同源，供语义适配器解析调用目标用。
        var scriptTargets = allMethods
            .GroupBy(record => record.Address)
            .ToDictionary(
                group => group.Key,
                group => (IReadOnlyList<(string Image, uint Token)>)group
                    .Select(record => (record.ImageName, record.Token is { } token ? (uint)token : 0u))
                    .Where(item => item.Item2 != 0)
                    .ToList());
        _scriptTargets = scriptTargets;
        _methodsByImageToken = BuildMethodsByImageToken(facts);
        _nativeFunctions = unwindEnds;
        var fieldRva = FieldRvaTable.TryLoad(metadata);
        var abiDescriptor = TargetAbiDescriptor.For(_abi);
        var adapters = new FactDbSemanticAdapters(
            facts,
            stringLiterals: index =>
                MetadataFactProviders.StringLiteral(metadata, index),
            gotTargets: slot =>
                _image.TryGetRelocationTarget(slot, out var target) ? target : null,
            runtimeLayout: runtimeLayout,
            readCode: ReadInstruction,
            fieldRva: fieldRva,
            scriptTargets: address =>
                scriptTargets.TryGetValue(address, out var records) ? records : null,
            functionEnd: NativeFunctionEnd,
            instanceArguments: address =>
                instanceArguments.TryGetValue(address, out var instance) ? instance : null,
            abiDescriptor: abiDescriptor,
            abiClassifier: _target.AbiClassifier,
            instructionDecoder: _decoder);
        adapters.TargetCanonicalizer = address => VeneerResolver.ResolveTarget(_image, address);
        adapters.ExecutableTargetValidator = address => VeneerResolver.IsValidExecutableTarget(_image, address);
        _adapters = adapters;
        var dispatchLayout = runtimeLayout?.InterfaceDispatch is { } dispatch
            ? new InterfaceDispatchFacts(
                dispatch.InterfaceOffsetsCount,
                dispatch.InterfaceOffsets,
                dispatch.Vtable,
                dispatch.InterfaceOffsetPairSize)
            : null;
        var delegateLayout = runtimeLayout?.DelegateInvoke is { } invoke
            ? new DelegateInvokeFacts(
                invoke.InvokeImpl,
                invoke.Method,
                invoke.InvokeImplThis,
                invoke.MethodPtr,
                invoke.Target)
            : null;
        var signatureIndex = ScriptSignatureTypeModel.CreateSharedIndex(facts, scriptMethods);
        var typeModel = new ScriptSignatureTypeModel(
            facts,
            adapters,
            signatureIndex,
            _abiSpec);
        var pltSymbols = PltImportedSymbolResolver.ExpandVeneerAliases(
            _image,
            PltImportedSymbolResolver.MergeExportedAbiSymbols(_image, ElfPltSymbols.FromImage(_image)));
        var exceptionRegions = _target.ExceptionRegionProvider ?? _backend.CreateExceptionRegionProvider(_image);
        var noReturn = _backend.AnalyzeNoReturn(_image, _unwindReader, exceptionRegions, importStubs: pltSymbols);
        pltSymbols = PltImportedSymbolResolver.ExpandVeneerAliases(_image, ReconcilePltSymbolsWithNoReturn(pltSymbols, noReturn));
        var calleeSummarizer = new NativeCalleeSummarizer(_image, _abi.Architecture);
        helperBindings = SeedPltHelperBindings(helperBindings, pltSymbols);
        // 全程序 helper 识别：导出 C API 的体锚定 VM 实现，托管代码调到的无符号 codegen 包装按体形状继承操作，
        // metadata 懒初始化按"调用点传 usage 槽地址"认。一个地址定一次名，整个镜像生效。
        if (Environment.GetEnvironmentVariable("IL2CPP_DISABLE_HELPER_BINDER") != "1")
        {
            var delegateTypeCache = new Dictionary<TypeKey, bool>();
            bool IsDelegateType(TypeKey declaringType)
            {
                if (delegateTypeCache.TryGetValue(declaringType, out var cached))
                {
                    return cached;
                }

                var isDelegate = adapters.MetadataDelegateInvoke(declaringType) is not null;
                delegateTypeCache[declaringType] = isDelegate;
                return isDelegate;
            }

            var beginInvokeEntries = new HashSet<ulong>();
            var endInvokeEntries = new HashSet<ulong>();
            foreach (var record in allMethods)
            {
                if (record.Address == 0)
                {
                    continue;
                }

                var isBegin = record.Name.EndsWith("$$BeginInvoke", StringComparison.Ordinal);
                var isEnd = !isBegin && record.Name.EndsWith("$$EndInvoke", StringComparison.Ordinal);
                if (!isBegin && !isEnd)
                {
                    continue;
                }

                if (!IsDelegateType(record.Method.DeclaringType))
                {
                    continue;
                }

                if (isBegin)
                {
                    beginInvokeEntries.Add(record.Address);
                }
                else
                {
                    endInvokeEntries.Add(record.Address);
                }
            }

            helperBindings = HelperWrapperBinder.Extend(
                _image,
                helperBindings,
                _boundaries,
                new HelperWrapperBinder.Options(
                    pltSymbols,
                    slot => adapters.FindUsageAt(slot) is not null,
                    DescribeUsageSlot: adapters.DescribeUsageSlot,
                    CoreLibAssembly: adapters.CoreLibAssemblyName(),
                    RuntimeLayout: runtimeLayout,
                    DelegateBeginInvokeEntries: beginInvokeEntries,
                    DelegateEndInvokeEntries: endInvokeEntries));
        }
        // 通用跨架构小型原生被调方摘要器：让 helper 查找自动穿透无参尾跳转包装桩（b/jmp target）。
        helperBindings = PropagateCanonicalHelperTargets(helperBindings, calleeSummarizer)
            .WithCanonicalResolver(calleeSummarizer.ResolveCanonicalTarget);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_HELPERS") == "1")
        {
            foreach (var address in helperBindings.Addresses.OrderBy(address => address))
            {
                if (helperBindings.TryGetFact(address, out var bound, out var proof))
                {
                    Console.Error.WriteLine(
                        $"[helper] 0x{address:X} {bound.Operation.CanonicalName()} {bound.DisplayName}"
                        + $" map=[{string.Join(",", bound.ArgumentMap.IsDefault ? [] : bound.ArgumentMap)}]"
                        + (bound.ManagedType is { } managed ? $" type={managed.FullName}" : string.Empty)
                        + $" :: {string.Join(" | ", proof.Items.Select(item => item.Note))}");
                }
            }
        }

        var branchThunks = new Dictionary<ulong, ScriptMethodRecord>(
            ScriptBranchThunks.FromImage(_image, scriptMethods));
        foreach (var (thunkAddress, targetRecord) in adjustorThunks)
        {
            branchThunks.TryAdd(thunkAddress, targetRecord);
        }

        var methodClones = _target.CreateMethodCloneRecognizer(
            scriptMethods,
            address => helperBindings.TryGetFact(address, out _, out _),
            record => DescribeMethodSignatureForClone(record, _facts),
            unwindEnds);
        var unityMathfType = LibmMathBindings.UnityMathfFrom(scriptMethods);
        var importedSymbols = new PltImportedSymbolResolver(_image, pltSymbols);
        adapters.CallResolver = new ScriptCallTargetResolver(
            scriptMethods,
            typeModel,
            new ElfPltMathCallResolver(
                pltSymbols,
                adapters,
                unityMathfType,
                _abiSpec,
                image: _image),
            branchThunks,
            methodClones,
            isAccessibleClone: IsAccessibleHeuristicClone,
            image: _image,
            abiSpec: _abiSpec);
        var dispatchResolver = new FactDbVirtualDispatchResolver(
            facts,
            dispatchLayout,
            adapters.TypeFromIndex,
            delegateLayout,
            adapters,
            (typeIndex, classArgs, methodArgs) => adapters.ResolveInstantiatedType(typeIndex, classArgs, methodArgs, EvidenceSet.Empty));
        var delegateSignatures = new ScriptDelegateSignatures(scriptMethods, adapters.MetadataDelegateInvoke);
        var managedRegisterBound = new ManagedEntryRegisterBound(
            scriptMethods,
            typeModel,
            adapters,
            adapters,
            helperBindings,
            _image,
            delegateSignatures,
            delegateLayout?.InvokeImpl,
            _abiSpec,
            _target.AbiClassifier,
            dispatchResolver);
        var resolvers = adapters.ResolverSet with
        {
            Calls = adapters.CallResolver,
            Constants = new ElfConstantMemoryReader(_image),
            ImportedSymbols = importedSymbols,
            EntryUses = ElfEntryRegisterUse.ForImage(
                _image,
                _decoder,
                managedRegisterBound.TryBound,
                managedRegisterBound.TryDelegateIndirectBound,
                _backend,
                _unwindReader),
            EntryStackArguments = new ElfEntryStackArgumentUse(
                _image,
                _decoder,
                exceptionRegions,
                noReturn.Functions,
                incomingStackSize: managedRegisterBound.TryIncomingStackSize,
                abi: abiDescriptor,
                flowClassifier: _backend.FlowClassifier)
        };
        // 不返回的 helper 会让 il2cpp 的隐式检查分支在机器 CFG 里留下一条假的 fallthrough
        // 边；假边会制造出第二个函数出口，后支配关系随之失效，整个方法就没法结构化。
        adapters.DefaultsAddress = precomputedDefaultsAddress ?? (runtimeLayout?.DefaultsCorlib is { } corlib
            ? Il2CppDefaultsLocator.Find(_image, _decoder, corlib)
            : null);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RUNTIME") == "1")
        {
            Console.Error.WriteLine($"[runtime] il2cpp_defaults = {(adapters.DefaultsAddress is { } found ? "0x" + found.ToString("X") : "未找到")}");
        }
        var jumpTables = new JumpTableRegistry();
        var boundHelpers = helperBindings;
        var noReturnTargets = BuildEffectiveNoReturnTargets(noReturn, pltSymbols, boundHelpers);
        var nativeBodies = new ImageNativeBodyResolver(_image, _decoder, _boundaries, noReturnTargets);
        _graphOptions = new ControlFlowGraphOptions
        {
            Image = _image,
            NoReturnTargets = noReturnTargets,
            ExceptionRegions = exceptionRegions,
            OutlinedThunks = _backend.CreateOutlinedThunkResolver(_image, _decoder),
            CallClones = _backend.CreateCallCloneResolver(
                _image,
                _decoder,
                _boundaries,
                address => boundHelpers.TryGetFact(address, out _, out _),
                noReturnTargets,
                _unwindReader),
            JumpTables = _backend.CreateJumpTableResolver(_image),
            JumpTableRegistry = jumpTables
        };
        _voidGraphOptions = _graphOptions with { ReturnsVoid = true };
        var passThrough = FirstArgumentReturn.ForImage(_image, _decoder, _graphOptions.NoReturnTargets);
        adapters.ReturnsFirstArgument = passThrough.Holds;
        _closures = new ClosureMethodResolver();
        var metadataTables = TryCreateMetadataTables(metadata, initialMemberModel, precomputedAttributes, facts, _image);
        adapters.CustomAttributes = metadataTables.Attributes;
        // 每个类型自己声明的接口、枚举位与 IsByRefLike（ref struct）：子类型判定与运行时布局要用。
        if (metadataTables.Members is { } members)
        {
            _metadataMembers = members;
            var attributes = metadataTables.Attributes;
            _friendAssemblies = attributes?.GetInternalsVisibleTo();
            foreach (var imageEntry in members.Images)
            {
                for (var typeIdx = imageEntry.TypeStart; typeIdx < imageEntry.TypeStart + imageEntry.TypeCount; typeIdx++)
                {
                    if (members.TypeAt(typeIdx) is not { } typeMember)
                    {
                        continue;
                    }

                    for (var m = Math.Max(typeMember.Methods.Start, 0); m < typeMember.Methods.End && m < members.Methods.Length; m++)
                    {
                        var methodMember = members.Methods[m];
                        if (methodMember.Token != 0)
                        {
                            _metadataMethodByToken.TryAdd((imageEntry.Name, methodMember.Token), methodMember.Index);
                        }
                    }
                }
            }
            adapters.DeclaredInterfaces = index => DeclaredInterfaceTypes(members, index);
            adapters.EnumFlags = index => members.TypeAt(index)?.IsEnum;
            adapters.ByRefLikeFlags = index => attributes?.IsByRefLike(index)
                ?? (members.TypeAt(index) is { } td && metadata.Version >= 29 ? td.IsByRefLikeBit : null);
        }

        // 反内联的模板来源：访问掩码与候选来自元数据，模板体由本会话惰性提升并经线程安全缓存供并行 worker 共享，避免每核重复提升 Vector3/Quaternion 等高频模板。
        var sharedCalleeBodies = new System.Collections.Concurrent.ConcurrentDictionary<ulong, SemanticMethod?>();
        var sharedCalleeStructuredBodies = new System.Collections.Concurrent.ConcurrentDictionary<ulong, StructuredStatement.Block?>();
        var sharedValueTemplates = new System.Collections.Concurrent.ConcurrentDictionary<ulong, ValueFunctionTemplate?>();
        _sharedCalleeBodies = sharedCalleeBodies;
        _callees = new CalleeTemplateResolver(adapters, metadataTables.Members, _boundaries, allMethods, sharedCalleeBodies, sharedCalleeStructuredBodies);
        _enumMembers = metadataTables.Enums;
        _parameterDefaults = metadataTables.Defaults;
        adapters.InternalCallNames = new InternalCallNames(new ElfConstantMemoryReader(_image), dispatchResolver, adapters.AbiDescriptor.PointerSize).At;
        // 交给直接调用的帧对象碰得到多远：被调方机器码的范围（ElfPointerExtent），不小于签名说的对象大小（DeclaredArgumentObjects）。
        var machineExtents = ElfPointerExtent.ForImage(_image, _backend, abiDescriptor);
        var declaredObjects = new DeclaredArgumentObjects(scriptMethods, typeModel, adapters, adapters, _abiSpec, _target.AbiClassifier);
        Analysis.PointerExtent? ArgumentExtent(ulong target, string register)
        {
            if (machineExtents.Extent(target, register) is not { } found)
            {
                return null;
            }

            return declaredObjects.Bytes(target, register) is { } floor && floor > found.Bytes
                ? found with { Bytes = floor }
                : found;
        }

        var withdrawals = new System.Collections.Concurrent.ConcurrentQueue<(MethodKey Method, int Specialized, int Plain)>();
        IMachineAnalysisStage machineStage = _abi.Architecture == TargetArchitecture.Arm64
            ? new Arm64MachineAnalysisStage(_decoder)
            : new DefaultMachineAnalysisStage(_backend);
        _pipeline = new DecompilerPipeline(
            machineStage,
            new DefaultSsaAnalysisStage(entryUses: resolvers.EntryUses, pointerExtents: ArgumentExtent),
            new DefaultSemanticAnalysisStage(
                typeModel,
                resolvers,
                helperBindings,
                dispatchResolver,
                adapters,
                _closures,
                delegateSignatures,
                jumpTables,
                _callees)
            {
                NativeBodies = nativeBodies.BodyOf,
                NativeFlows = nativeBodies.FlowOf
            },
            new DefaultStructuringStage(new StructuringOptions
            {
                SwitchProvider = new JumpTableSwitchProvider(jumpTables),
                FieldLookup = adapters,
                Enums = _enumMembers,
                Constructors = adapters,
                DispatchResolver = dispatchResolver,
                Functions = new ValueFunctionTemplates(_callees, adapters, adapters, sharedValueTemplates),
                Callees = _callees
            }),
            new CSharpEmitter(
                _enumMembers,
                _parameterDefaults,
                metadataTables.Usings,
                adapters),
            withdrawals);
        _closures.Attach(this);
        // 内联访问器折回前要核验访问器本体：按 (镜像, token) 找回脚本地址，只提升语义 IR。
        // 泛型访问器各实例化的 IL 相同，挑 ABI 最简单的那个提升（见 AccessorInstantiationRank）。
        _accessorRecords = allMethods
            .Where(record => record.Token is not null and not 0)
            .GroupBy(record => (StripDll(record.ImageName), record.Token!.Value))
            .ToDictionary(group => group.Key, group => group.MinBy(AccessorInstantiationRank)!);
        var fastAccessorInspector = new FastAccessorInspector(
            ReadInstruction,
            _accessorRecords,
            _boundaries,
            helperBindings,
            allMethods,
            abiDescriptor.Architecture,
            MaxAccessorBytes,
            readBytes: (addr, size) => _image.TryReadBytes(addr, size, out var mem) ? mem : null);
        adapters.AccessorBodyLifter = AnalyzeAccessorSemantic;
        adapters.StructuredAccessorBodyLifter = AnalyzeAccessorStructured;
        adapters.FastAccessorInspector = fastAccessorInspector;
        adapters.InstructionReader = ReadInstruction;
        // script.json 的地址表按实例化展开：同一 (镜像, token) 的每个已编译实例化各占一条。
        var instantiationAddresses = allMethods
            .Where(record => record.Address != 0 && record.Token is not null and not 0)
            .GroupBy(record => (StripDll(record.ImageName), record.Token!.Value))
            .ToDictionary(group => group.Key, group => group.Select(record => record.Address).Distinct().ToArray());
        adapters.InstantiationAddresses = instantiationAddresses;
        _callees.Attach(this);
        _shared = new SharedExportBundle(
            runtimeLayout,
            helperBindings,
            scriptMethods,
            signatureIndex,
            unityMathfType,
            importedSymbols,
            instanceArguments,
            dispatchLayout,
            delegateLayout,
            pltSymbols,
            branchThunks,
            exceptionRegions,
            noReturn,
            fieldRva,
            adapters.DefaultsAddress,
            metadataTables,
            instantiationAddresses,
            unwindEnds,
            methodClones,
            sharedCalleeBodies,
            sharedCalleeStructuredBodies,
            sharedValueTemplates,
            withdrawals,
            fastAccessorInspector,
            calleeSummarizer);
    }

    /// <summary>
    /// 创建共享不可变事实（ELF、Metadata、FactDb、边界、辅助函数绑定）但拥有独立线程私有解码器与流水线的并行工作会话。
    /// 零磁盘 IO、零重复指纹/元数据解析，使多核按根类型并行导出完全无数据竞争。
    /// </summary>
    /// <summary>在多线程并行导出启动前预热跨工作线程共享的只读克隆索引，避免工作线程在单方法时间预算内排队等待建索引。</summary>
    public void WarmupSharedIndexes()
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        _shared.MethodClones.Warmup();
        _shared.SignatureIndex.Warmup();
        _adapters.WarmupSharedIndexes();
        _adapters.WarmupCodeIdentity();
    }

    public NativeDecompilerSession CreateParallelWorker()
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        return new NativeDecompilerSession(this);
    }

    private NativeDecompilerSession(NativeDecompilerSession parent)
    {
        _image = parent._image;
        _abi = parent._abi;
        _abiSpec = parent._abiSpec;
        _target = BinaryTargetFactory.Create(_image, _abi);
        _backend = _target.MachineAnalysisBackend!;
        _decoder = _target.Decoder!;
        _unwindReader = _target.UnwindReader;
        _metadata = parent._metadata;
        _facts = parent._facts;
        _boundaries = parent._boundaries;
        _allMethods = parent._allMethods;
        _synthesizedRecords = parent._synthesizedRecords;
        _validStarts = parent._validStarts;
        _imageMethods = parent._imageMethods;
        _recordsByAddress = parent._recordsByAddress;
        _methodsByAddress = parent._methodsByAddress;
        _methodsByToken = parent._methodsByToken;
        _scriptTargets = parent._scriptTargets;
        _methodsByImageToken = parent._methodsByImageToken;
        _emptyRetKinds = parent._emptyRetKinds;
        _metadataMembers = parent._metadataMembers;
        _friendAssemblies = parent._friendAssemblies;
        _metadataMethodByToken = parent._metadataMethodByToken;
        _enumMembers = parent._enumMembers;
        _parameterDefaults = parent._parameterDefaults;
        _accessorRecords = parent._accessorRecords;
        _shared = parent._shared;
        _nativeFunctions = parent._nativeFunctions;

        var s = _shared;
        var abiDescriptor = TargetAbiDescriptor.For(_abi);
        var adapters = new FactDbSemanticAdapters(
            _facts,
            stringLiterals: index => MetadataFactProviders.StringLiteral(_metadata, index),
            gotTargets: slot => _image.TryGetRelocationTarget(slot, out var target) ? target : null,
            runtimeLayout: s.RuntimeLayout,
            readCode: ReadInstruction,
            fieldRva: s.FieldRva,
            scriptTargets: address => _scriptTargets.TryGetValue(address, out var records) ? records : null,
            functionEnd: NativeFunctionEnd,
            instanceArguments: address => s.InstanceArguments.TryGetValue(address, out var instance) ? instance : null,
            abiDescriptor: abiDescriptor,
            abiClassifier: _target.AbiClassifier,
            instructionDecoder: _decoder);
        adapters.TargetCanonicalizer = address => VeneerResolver.ResolveTarget(_image, address);
        adapters.ExecutableTargetValidator = address => VeneerResolver.IsValidExecutableTarget(_image, address);
        _adapters = adapters;

        var typeModel = new ScriptSignatureTypeModel(_facts, adapters, s.SignatureIndex, _abiSpec);
        var boundHelpers = s.HelperBindings;
        adapters.CallResolver = new ScriptCallTargetResolver(
            s.ScriptMethods,
            typeModel,
            new ElfPltMathCallResolver(
                s.PltSymbols,
                adapters,
                s.UnityMathfType,
                _abiSpec,
                image: _image),
            s.BranchThunks,
            s.MethodClones,
            isAccessibleClone: IsAccessibleHeuristicClone,
            image: _image,
            abiSpec: _abiSpec);

        var dispatchResolver = new FactDbVirtualDispatchResolver(
            _facts,
            s.DispatchLayout,
            adapters.TypeFromIndex,
            s.DelegateLayout,
            adapters,
            (typeIndex, classArgs, methodArgs) => adapters.ResolveInstantiatedType(typeIndex, classArgs, methodArgs, EvidenceSet.Empty));
        var delegateSignatures = new ScriptDelegateSignatures(s.ScriptMethods, adapters.MetadataDelegateInvoke);
        var managedRegisterBound = new ManagedEntryRegisterBound(
            s.ScriptMethods,
            typeModel,
            adapters,
            adapters,
            boundHelpers,
            _image,
            delegateSignatures,
            s.DelegateLayout?.InvokeImpl,
            _abiSpec,
            _target.AbiClassifier,
            dispatchResolver);
        var resolvers = adapters.ResolverSet with
        {
            Calls = adapters.CallResolver,
            Constants = new ElfConstantMemoryReader(_image),
            ImportedSymbols = s.ImportedSymbols,
            EntryUses = ElfEntryRegisterUse.ForImage(
                _image,
                _decoder,
                managedRegisterBound.TryBound,
                managedRegisterBound.TryDelegateIndirectBound,
                _backend,
                _unwindReader),
            EntryStackArguments = new ElfEntryStackArgumentUse(
                _image,
                _decoder,
                s.ExceptionRegions,
                s.NoReturn.Functions,
                incomingStackSize: managedRegisterBound.TryIncomingStackSize,
                abi: abiDescriptor,
                flowClassifier: _backend.FlowClassifier)
        };
        adapters.DefaultsAddress = s.DefaultsAddress;
        var jumpTables = new JumpTableRegistry();
        var noReturnTargets = BuildEffectiveNoReturnTargets(s.NoReturn, s.PltSymbols, boundHelpers);
        var nativeBodies = new ImageNativeBodyResolver(_image, _decoder, _boundaries, noReturnTargets);
        _graphOptions = new ControlFlowGraphOptions
        {
            Image = _image,
            NoReturnTargets = noReturnTargets,
            ExceptionRegions = s.ExceptionRegions,
            OutlinedThunks = _backend.CreateOutlinedThunkResolver(_image, _decoder),
            CallClones = _backend.CreateCallCloneResolver(
                _image,
                _decoder,
                _boundaries,
                address => boundHelpers.TryGetFact(address, out _, out _),
                noReturnTargets,
                _unwindReader),
            JumpTables = _backend.CreateJumpTableResolver(_image),
            JumpTableRegistry = jumpTables
        };
        _voidGraphOptions = _graphOptions with { ReturnsVoid = true };
        var passThrough = FirstArgumentReturn.ForImage(_image, _decoder, _graphOptions.NoReturnTargets);
        adapters.ReturnsFirstArgument = passThrough.Holds;
        _closures = new ClosureMethodResolver();
        adapters.CustomAttributes = s.MetadataTables.Attributes;
        if (s.MetadataTables.Members is { } members)
        {
            var attributes = s.MetadataTables.Attributes;
            adapters.DeclaredInterfaces = index => DeclaredInterfaceTypes(members, index);
            adapters.EnumFlags = index => members.TypeAt(index)?.IsEnum;
            adapters.ByRefLikeFlags = index => attributes?.IsByRefLike(index)
                ?? (members.TypeAt(index) is { } td && _metadata.Version >= 29 ? td.IsByRefLikeBit : null);
        }

        _sharedCalleeBodies = s.CalleeBodies;
        _callees = new CalleeTemplateResolver(adapters, s.MetadataTables.Members, _boundaries, _allMethods, s.CalleeBodies, s.CalleeStructuredBodies);
        adapters.InternalCallNames = new InternalCallNames(new ElfConstantMemoryReader(_image), dispatchResolver, adapters.AbiDescriptor.PointerSize).At;
        var machineExtents = ElfPointerExtent.ForImage(_image, _backend, abiDescriptor);
        var declaredObjects = new DeclaredArgumentObjects(s.ScriptMethods, typeModel, adapters, adapters, _abiSpec, _target.AbiClassifier);
        Analysis.PointerExtent? ArgumentExtent(ulong target, string register)
        {
            if (machineExtents.Extent(target, register) is not { } found)
            {
                return null;
            }

            return declaredObjects.Bytes(target, register) is { } floor && floor > found.Bytes
                ? found with { Bytes = floor }
                : found;
        }

        IMachineAnalysisStage machineStage = _abi.Architecture == TargetArchitecture.Arm64
            ? new Arm64MachineAnalysisStage(_decoder)
            : new DefaultMachineAnalysisStage(_backend);
        _pipeline = new DecompilerPipeline(
            machineStage,
            new DefaultSsaAnalysisStage(entryUses: resolvers.EntryUses, pointerExtents: ArgumentExtent),
            new DefaultSemanticAnalysisStage(
                typeModel,
                resolvers,
                boundHelpers,
                dispatchResolver,
                adapters,
                _closures,
                delegateSignatures,
                jumpTables,
                _callees)
            {
                NativeBodies = nativeBodies.BodyOf,
                NativeFlows = nativeBodies.FlowOf
            },
            new DefaultStructuringStage(new StructuringOptions
            {
                SwitchProvider = new JumpTableSwitchProvider(jumpTables),
                FieldLookup = adapters,
                Enums = _enumMembers,
                Constructors = adapters,
                DispatchResolver = dispatchResolver,
                Functions = new ValueFunctionTemplates(_callees, adapters, adapters, s.ValueFunctionTemplates),
                Callees = _callees
            }),
            new CSharpEmitter(
                _enumMembers,
                _parameterDefaults,
                s.MetadataTables.Usings,
                adapters),
            s.SpecializationWithdrawals);
        _closures.Attach(this);
        adapters.AccessorBodyLifter = AnalyzeAccessorSemantic;
        adapters.StructuredAccessorBodyLifter = AnalyzeAccessorStructured;
        adapters.FastAccessorInspector = s.FastAccessorInspector;
        adapters.InstructionReader = ReadInstruction;
        adapters.InstantiationAddresses = s.InstantiationAddresses;
        _callees.Attach(this);
    }

    private const int MaxAccessorBytes = 2048;
    private const int MaxSharedAccessorBodies = 4096;
    private const int MaxNestedLiftDepth = 2;

    private readonly Dictionary<(string Image, uint Token), ScriptMethodRecord> _accessorRecords;
    private readonly System.Collections.Concurrent.ConcurrentDictionary<ulong, SemanticMethod?> _sharedCalleeBodies;
    private readonly HashSet<ulong> _liftingAccessors = [];

    /// <summary>当前会话正在进行的嵌套被调模板/访问器提升总深度（统一限制，防止深度 3–5 递归风暴）。</summary>
    internal int NestedLiftDepth => _liftingAccessors.Count + _callees.ActiveNestingCount;

    /// <summary>
    /// 访问器（可能在 UnityEngine.CoreModule 这类别的镜像里）的语义 IR。只用于核验
    /// <c>return this.f</c> 形状；找不到地址或不是方法起点时返回 null。
    /// </summary>
    private readonly AsyncLocal<CancellationToken> _activeCancellation = new();

    /// <summary>当前正在执行的分析调用链上的取消令牌，供递归被调模板/访问器分析继承时间预算。</summary>
    internal CancellationToken ActiveCancellation => _activeCancellation.Value;

    private SemanticMethod? AnalyzeAccessorSemantic(MethodKey accessor)
    {
        if (accessor.Token is not { } token
            || !_accessorRecords.TryGetValue((StripDll(accessor.DeclaringType.Assembly), token), out var record)
            || !_boundaries.TryGetMethod(record.Address, out var boundary)
            || boundary.StartAddress != record.Address
            || boundary.Size > MaxAccessorBytes)
        {
            return null;
        }

        if (_sharedCalleeBodies.TryGetValue(record.Address, out var cached))
        {
            return cached;
        }

        if (_liftingAccessors.Contains(record.Address) || NestedLiftDepth >= MaxNestedLiftDepth)
        {
            return null;
        }

        var tokenToUse = _activeCancellation.Value;
        tokenToUse.ThrowIfCancellationRequested();
        _liftingAccessors.Add(record.Address);
        try
        {
            // 非泛型具体小访问器（get_X / set_X / 转发器）无运行时泛型特化需求，跳过 Specialize 避免在核验几十个小 getter 时白耗时间。
            var specializeAccessor = !record.ClassArguments.IsDefaultOrEmpty
                || !record.MethodArguments.IsDefaultOrEmpty
                || record.Name.Contains('<', StringComparison.Ordinal)
                || record.Name.Contains('`', StringComparison.Ordinal);
            var body = Analyze(record, tokenToUse, structure: false, specialize: specializeAccessor).Unit.Semantic;
            if (_sharedCalleeBodies.Count < MaxSharedAccessorBodies)
            {
                _sharedCalleeBodies[record.Address] = body;
            }

            return body;
        }
        finally
        {
            _liftingAccessors.Remove(record.Address);
        }
    }

    private Structuring.StructuredMethod? AnalyzeAccessorStructured(MethodKey accessor)
    {
        if (accessor.Token is not { } token
            || !_accessorRecords.TryGetValue((StripDll(accessor.DeclaringType.Assembly), token), out var record)
            || !_boundaries.TryGetMethod(record.Address, out var boundary)
            || boundary.StartAddress != record.Address
            || boundary.Size > MaxAccessorBytes)
        {
            return null;
        }

        var semantic = AnalyzeAccessorSemantic(accessor);
        if (semantic is null)
        {
            return null;
        }

        if (_liftingAccessors.Contains(record.Address) || NestedLiftDepth >= MaxNestedLiftDepth)
        {
            return null;
        }

        var tokenToUse = _activeCancellation.Value;
        tokenToUse.ThrowIfCancellationRequested();
        _liftingAccessors.Add(record.Address);
        _closures.EnterHost(record.Name);
        using var instance = _adapters.AnalyzingInstance(record.ClassArguments, record.MethodArguments);
        try
        {
            using var emitHooks = EnterEmitHooksScope();
            return _pipeline.StructureSemantic(semantic, tokenToUse);
        }
        finally
        {
            _closures.ExitHost();
            _liftingAccessors.Remove(record.Address);
        }
    }

    private static readonly HashSet<string> s_scalarTypeArguments = new(StringComparer.Ordinal)
    {
        "bool", "byte", "sbyte", "short", "ushort", "int", "uint", "long", "ulong", "float", "double", "char"
    };

    /// <summary>
    /// 实例化的类型实参全是标量（<c>Nullable&lt;float&gt;</c>）时排 0：结果就在一个 W / X / S 寄存器里，本体提升出来是一句
    /// <c>return this.f</c>。全是标量或引用（<c>object</c> / <c>string</c>，共享实现常认不出字段名）排 1，其余排 2
    /// （<c>Nullable&lt;BigInteger&gt;</c> 的结果拆在 x0:x1 两个寄存器里）。非泛型只有一条记录，排名无所谓。
    /// </summary>
    private static int AccessorInstantiationRank(ScriptMethodRecord record)
    {
        var owner = ScriptMethodNames.TrySplitTypeAndMethod(record.Name, out var ownerPart, out _, record.SeparatorIndex)
            ? ownerPart
            : record.Name;
        var open = owner.IndexOf('<');
        if (open < 0 || !owner.EndsWith('>'))
        {
            return 0;
        }

        var arguments = owner[(open + 1)..^1].Split(',', StringSplitOptions.TrimEntries);
        return arguments.All(s_scalarTypeArguments.Contains)
            ? 0
            : arguments.All(argument => s_scalarTypeArguments.Contains(argument) || argument is "object" or "string")
                ? 1
                : 2;
    }

    private static string StripDll(string? name) =>
        name is null
            ? string.Empty
            : name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
                ? name[..^4]
                : name;

    public GlobalMetadata Metadata => _metadata;

    public MetadataMemberModel? MetadataMembers => _metadataMembers;

    public CustomAttributeCatalog? CustomAttributes => _adapters.CustomAttributes;

    public ImmutableDictionary<int, ImmutableHashSet<string>>? FriendAssemblyMap => _friendAssemblies;

    /// <summary>
    /// 在多程序集导出中复用同一份 ELF、metadata、FactDb 与 helper 绑定，按需毫秒级切换当前导出镜像的方法索引。
    /// </summary>
    public bool SelectImage(string imageName)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(imageName);
        var (imageMethods, recordsByAddress, byAddress, byToken) = BuildImageMethodMaps(_allMethods, _synthesizedRecords, _validStarts, imageName);
        _imageMethods = imageMethods;
        _recordsByAddress = recordsByAddress;
        _methodsByAddress = byAddress;
        _methodsByToken = byToken;
        return byAddress.Count > 0;
    }

    internal static (
        ImmutableArray<ScriptMethodRecord> ImageMethods,
        Dictionary<ulong, ImmutableArray<ScriptMethodRecord>> RecordsByAddress,
        Dictionary<ulong, ScriptMethodRecord> ByAddress,
        Dictionary<uint, ScriptMethodRecord> ByToken) BuildImageMethodMaps(
        ScriptMethodRecord[] allMethods,
        ImmutableArray<ScriptMethodRecord> synthesizedRecords,
        HashSet<ulong> validStarts,
        string imageName)
    {
        var seenRecords = new HashSet<(ulong Address, string Name, uint Token)>();
        var list = new List<ScriptMethodRecord>();
        foreach (var record in allMethods.Concat(synthesizedRecords))
        {
            if (string.Equals(record.ImageName, imageName, StringComparison.OrdinalIgnoreCase)
                && validStarts.Contains(record.Address)
                && seenRecords.Add((record.Address, record.Name, record.Token ?? 0u)))
            {
                list.Add(record);
            }
        }

        var ordered = list
            .OrderBy(record => record.Address)
            .ThenBy(RankRecord)
            .ThenBy(record => record.Token ?? uint.MaxValue)
            .ThenBy(record => record.Name, StringComparer.Ordinal)
            .ToImmutableArray();

        var recordsByAddress = ordered
            .GroupBy(method => method.Address)
            .ToDictionary(group => group.Key, group => group.ToImmutableArray());

        var byAddress = recordsByAddress
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);

        var byToken = ordered
            .Where(method => method.Token is not null and not 0)
            .GroupBy(method => method.Token!.Value)
            .ToDictionary(group => group.Key, group => group.MinBy(RankRecord)!);

        return (ordered, recordsByAddress, byAddress, byToken);
    }

    /// <summary>
    /// 同一地址或同一 token 下多个 ICF/泛型记录的确定性排序键（与输入顺序无关）：
    /// 非泛型/非合成 &gt; 纯引用共享 <c>&lt;object&gt;</c> &gt; 值特化非 FGS &gt; 部分共享 &gt; 完全共享；有签名优先于无签名；token 升序；名字字典序。
    /// </summary>
    private static (int SharingTier, int SignatureTier, uint Token, string Name) RankRecord(ScriptMethodRecord record)
    {
        var hasFgs = record.Name.Contains("__Il2CppFullySharedGeneric", StringComparison.Ordinal);
        var hasGenerics = record.Name.Contains('<', StringComparison.Ordinal)
            || !record.ClassArguments.IsDefaultOrEmpty
            || !record.MethodArguments.IsDefaultOrEmpty;
        int sharingTier;
        if (!hasGenerics && !hasFgs)
        {
            sharingTier = 0;
        }
        else if (!hasFgs)
        {
            var args = CalleeTemplateResolver.InstantiationArguments(record.Name);
            var methodArgs = CalleeTemplateResolver.MethodInstantiationArguments(record.Name);
            var isRefShared = (args is null || args.All(a => a == "object"))
                && (methodArgs is null || methodArgs.All(a => a == "object"));
            sharingTier = isRefShared ? 1 : 2;
        }
        else
        {
            var args = CalleeTemplateResolver.InstantiationArguments(record.Name);
            var isPureFgs = args is not null && args.All(a => a.Contains("__Il2CppFullySharedGeneric", StringComparison.Ordinal));
            sharingTier = isPureFgs ? 4 : 3;
        }

        var signatureTier = string.IsNullOrEmpty(record.Signature) ? 1 : 0;
        return (sharingTier, signatureTier, record.Token ?? uint.MaxValue, record.Name);
    }

    /// <summary>当前镜像中保留完整 ICF 身份的全部方法记录。</summary>
    public IEnumerable<ScriptMethodRecord> Methods => _imageMethods;

    /// <summary>这个入口地址上的代表方法记录（诊断与兼容性用）。</summary>
    public ScriptMethodRecord? RecordAt(ulong address) =>
        _methodsByAddress.GetValueOrDefault(address);

    /// <summary>这个入口地址上全部 ICF 折叠合并的方法记录（按确定性优先级排序）。</summary>
    public IReadOnlyList<ScriptMethodRecord> RecordsAt(ulong address) =>
        _recordsByAddress.TryGetValue(address, out var list) ? list : [];

    public ScriptMethodRecord? RecordForBody(ulong address, MetadataMethodMember method) =>
        SelectBodyRecord(RecordsAt(address), method.Index, method.Token);

    // RecordsAt already restricts candidates to the selected image and ranks generic instances.
    internal static ScriptMethodRecord? SelectBodyRecord(
        IReadOnlyList<ScriptMethodRecord> candidates, int definitionIndex, uint token)
    {
        ScriptMethodRecord? byToken = null;
        foreach (var candidate in candidates)
        {
            if (candidate.Token is { } explicitToken and not 0 && explicitToken != token)
            {
                continue;
            }

            if (candidate.MethodDefinitionIndex == definitionIndex)
            {
                return candidate;
            }

            if (candidate.MethodDefinitionIndex is null && token != 0 && candidate.Token == token)
            {
                byToken ??= candidate;
            }
        }

        return byToken;
    }

    /// <summary>按 <see cref="MethodKey"/> 精确查找其对应的方法记录（保留 ICF 同址兄弟记录的独立身份）。</summary>
    public ScriptMethodRecord? RecordFor(MethodKey method)
    {
        foreach (var record in _imageMethods)
        {
            if (record.Method == method)
            {
                return record;
            }
        }

        if (method.Token is { } token and not 0)
        {
            var record = _methodsByToken.GetValueOrDefault(token);
            if (record is not null && string.Equals(StripDll(record.ImageName),
                    StripDll(method.DeclaringType.Assembly), StringComparison.OrdinalIgnoreCase))
            {
                return record;
            }
        }

        return null;
    }

    public MethodAnalysisResult AnalyzeRecord(
        ScriptMethodRecord record,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(record);
        ObjectDisposedException.ThrowIf(_disposed, this);
        return Analyze(record, cancellationToken);
    }

    /// <summary>
    /// 导出时每个方法定义（metadata 下标）取哪份机器码当方法体。metadata 的方法下标是全程序唯一的，地址这一侧
    /// （script.json 与 registration 绑定）只覆盖目标镜像，按 token join 两边都不会错位。泛型定义有引用共享的实例时取它
    /// （<see cref="GenericMethodPointerCatalog.ReferenceSharedEntries"/>）：按 token 先到的是地址最小的实例，常是值类型特化体，
    /// T 已经是具体的 bool / int。没有引用共享体的取完全共享体（<see cref="GenericMethodPointerCatalog.FullySharedEntries"/>）。
    /// </summary>
    public IReadOnlyDictionary<int, ulong> MethodBodyAddresses(MetadataMemberModel model, MetadataTypeNaming naming)
    {
        ArgumentNullException.ThrowIfNull(model);
        ArgumentNullException.ThrowIfNull(naming);
        // 必须按 (镜像名, Token) 联合索引，杜绝跨程序集 ECMA-335 0x06xxxxxx Token 串绑；
        // 遍历保留完整 ICF 身份的 _imageMethods（按 RankRecord 确定性选址），避免同址孪生记录因地址去重丢失。
        var byImageToken = new Dictionary<(string Image, uint Token), ulong>();
        foreach (var record in _imageMethods.OrderBy(RankRecord))
        {
            if (record.Token is { } token and not 0)
            {
                byImageToken.TryAdd((StripDll(record.ImageName).ToUpperInvariant(), token), record.Address);
            }
        }

        var referenceShared = GenericMethodPointerCatalog.ReferenceSharedEntries(_image, _facts, naming, _metadata);
        var fullyShared = GenericMethodPointerCatalog.FullySharedEntries(_image, _facts, naming, _metadata);
        var partiallyShared = GenericMethodPointerCatalog.PartiallySharedEntries(_image, _facts, naming, _metadata);
        var addresses = new Dictionary<int, ulong>(model.Methods.Length);
        foreach (var method in model.Methods)
        {
            var bound = _facts.Methods.TryGetValue(method.Index, out var fact)
                ? fact.Value.NativeAddress ?? 0
                : 0;
            var declaringAssembly = _facts.Types.TryGetValue(method.DeclaringTypeIndex, out var declaringType)
                ? StripDll(declaringType.Value.AssemblyName).ToUpperInvariant()
                : string.Empty;
            var fallbackByToken = !string.IsNullOrEmpty(declaringAssembly)
                ? byImageToken.GetValueOrDefault((declaringAssembly, method.Token))
                : 0UL;
            // 泛型定义的方法体按「离开放定义多近」取：
            // 1) 纯引用共享体（T 全是不透明引用）；
            // 2) 纯完全共享体（T 的每处用法都经 RGCTX 明写）；
            // 3) 混合/部分共享体（如 Foo<object, __Il2CppFullySharedGenericStruct> 或 Dictionary<int, object>）；
            // 4) 同程序集绑定的原生入口 / 值特化体（经 AnalyzingInstance 还原为开放定义视图）。
            addresses[method.Index] = referenceShared.TryGetValue(method.Index, out var shared) && _methodsByAddress.ContainsKey(shared)
                ? shared
                : fullyShared.TryGetValue(method.Index, out var full) && _methodsByAddress.ContainsKey(full)
                    ? full
                    : partiallyShared.TryGetValue(method.Index, out var partial) && _methodsByAddress.ContainsKey(partial)
                        ? partial
                        : bound != 0
                            ? bound
                            : fallbackByToken;
        }

        return addresses;
    }

    private static bool HasValueSpecializedArgument(
        FactDb facts,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments)
    {
        var anyValue = false;
        foreach (var typeIndex in (classArguments.IsDefault ? ImmutableArray<int>.Empty : classArguments)
                     .Concat(methodArguments.IsDefault ? ImmutableArray<int>.Empty : methodArguments))
        {
            if (!facts.TypeModels.TryGetValue(typeIndex, out var modelFact) || !modelFact.CanRewrite)
            {
                return false;
            }

            var model = modelFact.Value;
            if (model.Kind is 0x13 or 0x1E)
            {
                return false;
            }

            var defIndex = model.Kind == 0x15
                ? model.GenericDefinitionIndex ?? model.TypeDefinitionIndex
                : model.TypeDefinitionIndex;
            if (defIndex is { } def && facts.Types.TryGetValue(def, out var typeFact))
            {
                if (typeFact.Value.Name is FullySharedGenericAbi.AnyTypeName
                    or FullySharedGenericAbi.StructTypeName
                    or FullySharedGenericAbi.AnyTypedefName)
                {
                    return false;
                }

                if (typeFact.Value.IsValueTypeFlag == true
                    || (typeFact.Value.ParentTypeIndex is { } parent
                        && facts.Types.TryGetValue(parent, out var pFact)
                        && pFact.Value.Namespace == "System"
                        && pFact.Value.Name is "ValueType" or "Enum"))
                {
                    anyValue = true;
                }
            }
            else if (model.Kind is (>= 0x02 and <= 0x0D) or 0x16 or 0x18 or 0x19)
            {
                anyValue = true;
            }
        }

        return anyValue;
    }

    /// <summary>本会话认下的全部事实。产物里一处符号没还原出来，答案只在这里。</summary>
    public FactDb Facts => _facts;

    /// <summary>语义适配器（诊断命令用：按偏移/按类型查字段、查用法等）。</summary>
    public FactDbSemanticAdapters Adapters => _adapters;

    /// <summary>目标 ELF 镜像（兼容旧调用方；非 ELF 镜像时请改用 <see cref="BinaryImage"/>）。</summary>
    public ElfImage Image => _image as ElfImage
        ?? throw new NotSupportedException($"当前镜像格式为 {_image.Format}，非 ELF；请改用 BinaryImage。");

    /// <summary>多格式二进制镜像抽象（ELF / PE / Mach-O）。</summary>
    public IBinaryImage BinaryImage => _image;

    internal IInstructionDecoder InstructionDecoder => _decoder;

    /// <summary>目标 ABI（架构、指针宽度、字节序、调用约定）。</summary>
    public TargetAbi TargetAbi => _abi;

    /// <summary>
    /// 枚举值→成员名。按类型导出时方法体走 <see cref="CSharpEmitter.EmitBody"/>，
    /// 必须把同一份表传进去，否则全量产物仍是 <c>(Enum)15</c>。
    /// </summary>
    public IEnumMemberNamer? EnumMembers => _enumMembers;

    /// <summary>
    /// 形参默认值。按类型导出时方法体走 <see cref="CSharpEmitter.EmitBody"/>，
    /// 必须把同一份表传进去，否则尾部默认实参仍会全写出来。
    /// </summary>
    public IParameterDefaultLookup? ParameterDefaults => _parameterDefaults;

    public MethodAnalysisResult AnalyzeAddress(
        ulong address,
        CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        if (!_methodsByAddress.TryGetValue(address, out var method)
            || !_boundaries.TryGetMethod(address, out var boundary)
            || boundary.StartAddress != address)
        {
            throw new KeyNotFoundException(
                $"0x{address:X} 不是已知方法起始地址。");
        }

        return Analyze(method, cancellationToken);
    }

    /// <summary>
    /// 不在 script.json 里的小原生函数（il2cpp 描出去的 <c>FinallyHelper</c> 析构之类）的语义 IR：边界取 <c>.eh_frame</c>
    /// 的 FDE，没有 metadata 签名，实参就是入口的 x0…x7 live-in。只给调用点内联用，体积大的、分析失败的都不给。
    /// </summary>
    internal SemanticMethod? AnalyzeNativeFunction(ulong address, CancellationToken cancellationToken = default) =>
        AnalyzeNativeFunction(address, null, cancellationToken);

    /// <param name="returnType">
    /// 没有签名的函数，<c>ret</c> 按这个类型的 ABI 寄存器取值；为空时照旧按 x0。调用点读 v0 的（il2cpp 给跨编译单元内联准备的
    /// <c>_inline</c> 小方法留在调用方单元里的本地副本，<c>Vector3.magnitude</c> 的 s0）要按浮点取，否则返回的是 x0 里剩下的东西。
    /// </param>
    internal SemanticMethod? AnalyzeNativeFunction(ulong address, TypeConstraint? returnType, CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        address = _shared.CalleeSummarizer.ResolveCanonicalTarget(address);
        if (_methodsByAddress.ContainsKey(address))
        {
            return null;
        }

        _nativeFunctions ??= _unwindReader.ReadFunctionBounds(_image);
        if (!_nativeFunctions.TryGetValue(address, out var end) || end <= address || end - address > MaximumNativeFunctionBytes)
        {
            if (_shared.CalleeSummarizer.Summarize(address) is
                {
                    Kind: NativeCalleeBehaviorKind.PureLeaf or NativeCalleeBehaviorKind.ConstantReturn or NativeCalleeBehaviorKind.NoOp,
                    InstructionCount: > 0 and <= 32
                } leafSummary)
            {
                end = address + (ulong)(leafSummary.InstructionCount * 4);
            }
            else
            {
                return null;
            }
        }

        var bytes = _image.ReadBytes(address, checked((int)(end - address)));
        var key = new MethodKey(
            new TypeKey(string.Empty, string.Empty, "<native>"),
            returnType is null ? $"sub_{address:X}" : $"sub_{address:X}_{SemanticDump.Type(returnType)}");
        using var _ = _adapters.ReturningNative(address, returnType);
        return _pipeline.Analyze(
            new MethodAnalysisRequest(
                key,
                address,
                bytes,
                _abi,
                new MachineAnalysisContext(_boundaries, _graphOptions, ReadInstruction, ClassifyEmptyRetCallee)),
            cancellationToken,
            structure: false).Unit.Semantic;
    }

    internal SemanticMethod? AnalyzeNativeFloatLanes(ulong address, int laneCount, CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        address = _shared.CalleeSummarizer.ResolveCanonicalTarget(address);
        if (laneCount is < 2 or > 4 || _methodsByAddress.ContainsKey(address))
        {
            return null;
        }

        _nativeFunctions ??= _unwindReader.ReadFunctionBounds(_image);
        if (!_nativeFunctions.TryGetValue(address, out var end) || end <= address || end - address > MaximumNativeFunctionBytes)
        {
            if (_shared.CalleeSummarizer.Summarize(address) is
                {
                    Kind: NativeCalleeBehaviorKind.PureLeaf or NativeCalleeBehaviorKind.ConstantReturn or NativeCalleeBehaviorKind.NoOp,
                    InstructionCount: > 0 and <= 32
                } leafSummary)
            {
                end = address + (ulong)(leafSummary.InstructionCount * 4);
            }
            else
            {
                return null;
            }
        }

        var bytes = _image.ReadBytes(address, checked((int)(end - address)));
        var key = new MethodKey(
            new TypeKey(string.Empty, string.Empty, "<native>"),
            $"sub_{address:X}_f{laneCount}");
        using var _ = _adapters.ReturningNativeFloatLanes(address, laneCount);
        return _pipeline.Analyze(
            new MethodAnalysisRequest(
                key,
                address,
                bytes,
                _abi,
                new MachineAnalysisContext(_boundaries, _graphOptions, ReadInstruction, ClassifyEmptyRetCallee)),
            cancellationToken,
            structure: false).Unit.Semantic;
    }

    /// <summary>原生函数内联的体积上限：2048 条指令（覆盖大型 C++ FinallyHelper/Fault 捕获清理桩及 _inline 本地副本；实际准入由 NativeCalleeInlining 按块数/语句数严格门禁）。</summary>
    private const ulong MaximumNativeFunctionBytes = 8192;

    private IReadOnlyDictionary<ulong, ulong>? _nativeFunctions;

    /// <summary>按展开表（<see cref="IUnwindReader"/>）取函数终点：起点恰好是某条 FDE/PData/CompactUnwind 起点时有，不然为 null。</summary>
    private ulong? NativeFunctionEnd(ulong address)
    {
        _nativeFunctions ??= _unwindReader.ReadFunctionBounds(_image);
        return _nativeFunctions.TryGetValue(address, out var end) && end > address ? end : null;
    }

    /// <summary>
    /// 闭包 / 状态机的 MoveNext 只需要语义 IR。再跑一遍结构化会在 jump table
    /// 上穷举切边，把宿主方法的反编译拖死；折叠进宿主之后会再结构一次。
    /// </summary>
    internal SemanticMethod? AnalyzeSemantic(
        ulong address,
        CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        if (!_methodsByAddress.TryGetValue(address, out var method)
            || !_boundaries.TryGetMethod(address, out var boundary)
            || boundary.StartAddress != address)
        {
            throw new KeyNotFoundException(
                $"0x{address:X} 不是已知方法起始地址。");
        }

        return Analyze(method, cancellationToken, structure: false).Unit.Semantic;
    }

    /// <summary>
    /// 叶子读取器：从入口到第一条 <c>ret</c> 只有读内存与寄存器运算——没有写内存、没有调用、
    /// 没有分支（按 AArch64 指令语义判，不看名字）。<paramref name="receiverOnly"/>：所有读都以
    /// 入口的 x0（this）为基址、没有经过读出来的指针。
    /// </summary>
    internal bool TryReadCode(ulong address, out uint word) => _image.TryReadUInt32(address, out word);

    internal ReadOnlyMemory<byte>? TryReadCodeBytes(ulong address, int size)
    {
        if (size <= 0 || !_image.IsReadableVirtualAddress(address))
        {
            return null;
        }

        try
        {
            var bytes = _image.ReadBytes(address, size);
            return bytes.Length > 0 ? bytes : null;
        }
        catch (Exception ex) when (ex is InvalidDataException or ArgumentOutOfRangeException or OverflowException)
        {
            return null;
        }
    }

    internal Structuring.StructuredStatement.Block? AnalyzeStructuredRecord(ScriptMethodRecord record, CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        var effective = cancellationToken.CanBeCanceled ? cancellationToken : _activeCancellation.Value;
        effective.ThrowIfCancellationRequested();
        return Analyze(record, effective).Unit.Structured?.Body;
    }

    internal Structuring.StructuredStatement.Block? StructureSemanticRecord(
        ScriptMethodRecord record,
        SemanticMethod semanticMethod,
        CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        using var emitHooks = EnterEmitHooksScope();
        var effective = cancellationToken.CanBeCanceled ? cancellationToken : _activeCancellation.Value;
        effective.ThrowIfCancellationRequested();
        _closures.EnterHost(record.Name);
        using var instance = _adapters.AnalyzingInstance(record.ClassArguments, record.MethodArguments);
        var previousCancellation = _activeCancellation.Value;
        if (effective.CanBeCanceled)
        {
            _activeCancellation.Value = effective;
        }

        try
        {
            return _pipeline.StructureSemantic(semanticMethod, effective).Body;
        }
        finally
        {
            _activeCancellation.Value = previousCancellation;
            _closures.ExitHost();
        }
    }

    internal bool IsLeafReader(ulong address, out bool receiverOnly) =>
        IsLeafReader(address, out receiverOnly, out _);

    /// <param name="reads">以 this 为基址的每次读：位移与字节宽度（<paramref name="receiverOnly"/> 时有效）。</param>
    internal bool IsLeafReader(ulong address, out bool receiverOnly, out List<(long Offset, int Width)> reads)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        receiverOnly = false;
        reads = [];
        if (_abi.Architecture != TargetArchitecture.Arm64
            || !_boundaries.TryGetMethod(address, out var boundary)
            || boundary.StartAddress != address)
        {
            return false;
        }

        var bytes = _image.ReadBytes(address, checked((int)Math.Min(boundary.Size, 64UL)));
        var decoded = _decoder.Decode(bytes.Span, address);
        var receiver = new HashSet<int> { 0 };
        var direct = true;
        foreach (var instruction in decoded.Instructions)
        {
            var mnemonic = instruction.NormalizedMnemonic;
            if (mnemonic == "ret")
            {
                receiverOnly = direct;
                return true;
            }

            var isLoad = LeafLoads.Contains(mnemonic);
            if (!isLoad && !LeafArithmetic.Contains(mnemonic))
            {
                return false;
            }

            if (isLoad)
            {
                foreach (var operand in instruction.Operands)
                {
                    if (operand.Memory is not { } memory)
                    {
                        continue;
                    }

                    if (memory.WriteBack || memory.PostIndexed)
                    {
                        return false;
                    }

                    if (memory.Base is not { Class: RegisterClass.GeneralPurpose } baseRegister
                        || !receiver.Contains(baseRegister.Index)
                        || memory.Index is not null)
                    {
                        direct = false;
                    }
                    else
                    {
                        reads.Add((memory.Displacement, LoadWidth(mnemonic, instruction.Operands)));
                    }
                }
            }

            // 写进寄存器的值不再是入口的 this。
            var written = isLoad && mnemonic.StartsWith("ldp", StringComparison.Ordinal) ? 2 : 1;
            foreach (var operand in instruction.Operands.Take(written))
            {
                if (operand.Register is { Class: RegisterClass.GeneralPurpose } target)
                {
                    receiver.Remove(target.Index);
                }
            }
        }

        return false;
    }

    /// <summary>读指令访问的字节数（AArch64：b/h/sw 后缀定宽，其余按目标寄存器宽度；ldp 两倍）。</summary>
    private static int LoadWidth(string mnemonic, ImmutableArray<Operand> operands)
    {
        var register = operands.FirstOrDefault(operand => operand.Register is not null)?.Register;
        var registerBytes = register is { Width: > 0 } ? register.Width / 8 : 8;
        return mnemonic switch
        {
            "ldrb" or "ldrsb" or "ldurb" or "ldursb" => 1,
            "ldrh" or "ldrsh" or "ldurh" or "ldursh" => 2,
            "ldrsw" or "ldursw" => 4,
            "ldpsw" => 8,
            "ldp" => 2 * registerBytes,
            _ => registerBytes
        };
    }

    private static readonly HashSet<string> LeafLoads = new(StringComparer.Ordinal)
    {
        "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw",
        "ldur", "ldurb", "ldurh", "ldursb", "ldursh", "ldursw",
        "ldp", "ldpsw"
    };

    private static readonly HashSet<string> LeafArithmetic = new(StringComparer.Ordinal)
    {
        "mov", "movz", "movn", "movk", "add", "sub", "and", "orr", "eor", "eon", "orn", "bic",
        "lsl", "lsr", "asr", "ror", "ubfx", "sbfx", "ubfiz", "sbfiz", "bfi", "bfxil",
        "sxtb", "sxth", "sxtw", "uxtb", "uxth", "cmp", "cmn", "tst", "cset", "csetm", "csel",
        "csinc", "csinv", "csneg", "cinc", "cneg", "neg", "mvn", "mul", "madd", "msub",
        "fmov", "fcvt", "fcvtzs", "fcvtzu", "scvtf", "ucvtf", "fadd", "fsub", "fmul",
        "fneg", "fabs", "fcmp", "fcsel", "nop"
    };

    /// <summary>
    /// 任意镜像里一个方法（含泛型实例化）的语义 IR：反内联拿被调方法自己的体当模板。
    /// 只要语义 IR，不结构化。
    /// </summary>
    internal SemanticMethod? AnalyzeSemanticRecord(
        ScriptMethodRecord record,
        CancellationToken cancellationToken = default,
        bool forClosureInlining = false)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        var effective = cancellationToken.CanBeCanceled ? cancellationToken : _activeCancellation.Value;
        effective.ThrowIfCancellationRequested();
        return Analyze(record, effective, structure: false, forClosureInlining: forClosureInlining).Unit.Semantic;
    }

    /// <summary>
    /// 发射层的静态查询钩子（继承链）是线程局部的：在哪个线程上分析、随后也在哪个线程上发射，
    /// 每次分析前装一次，保证发射时能查到本镜像的 metadata。
    /// </summary>
    private uint? ReadInstruction(ulong address)
    {
        var original = Disassembly.TailUnmerging.OriginalAddress(address);
        if (original == 0 || !_image.IsReadableVirtualAddress(original))
        {
            return null;
        }

        try
        {
            // 拆尾拷贝出来的指令占的是镜像之外的地址：指令字在它的原地址上。
            return _image.TryReadUInt32(original, out var word) ? word : null;
        }
        catch (Exception ex) when (ex is InvalidDataException or ArgumentOutOfRangeException or OverflowException)
        {
            return null;
        }
    }

    private static Dictionary<(string Image, uint Token), MethodDefinition> BuildMethodsByImageToken(FactDb facts)
    {
        var map = new Dictionary<(string Image, uint Token), MethodDefinition>();
        foreach (var typeFact in facts.Types.Values)
        {
            var type = typeFact.Value;
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (facts.Methods.TryGetValue(index, out var methodFact) && methodFact.Value.Token is { } token and not 0)
                {
                    map.TryAdd((type.AssemblyName, token), methodFact.Value);
                }
            }
        }

        return map;
    }

    private Disassembly.EmptyRetCallKind ClassifyEmptyRetCallee(ulong address) =>
        _emptyRetKinds.GetOrAdd(address, ClassifyEmptyRetUncached);

    private Disassembly.EmptyRetCallKind ClassifyEmptyRetUncached(ulong address)
    {
        // 仅当镜像中该单条 ret 地址唯一对应一个非 void 的静态值类型转换/工厂方法
        // （例如 SceneHandle.op_Implicit(SceneHandle) -> int、TimeSpan.FromTicks(long) -> TimeSpan），
        // 才保留单寄存器恒等调用边。排除实例方法（如 System.String.Clone()，链接器 ICF 常与 C++ 运行时 ret 桩同址）。
        if (!_scriptTargets.TryGetValue(address, out var targets)
            || targets.Count != 1
            || !_methodsByImageToken.TryGetValue(targets[0], out var method)
            || method.GenericArity > 0
            || method.IsStatic != true
            || method.ReturnTypeIndex is not { } returnIndex
            || method.ParameterTypeIndices.IsDefaultOrEmpty
            || method.ParameterTypeIndices.Length != 1)
        {
            return Disassembly.EmptyRetCallKind.Void;
        }

        var returnType = _adapters.TypeFromIndex(returnIndex);
        if (returnType is TypeConstraint.Unknown or TypeConstraint.Conflict
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } })
        {
            return Disassembly.EmptyRetCallKind.Void;
        }

        var argType = _adapters.TypeFromIndex(method.ParameterTypeIndices[0]);
        var involvesCustomValue =
            (returnType is TypeConstraint.ManagedValue { Type: var retVal } && !FactDbSemanticAdapters.IsPrimitiveValueType(retVal))
            || (argType is TypeConstraint.ManagedValue { Type: var argVal } && !FactDbSemanticAdapters.IsPrimitiveValueType(argVal));
        if (!involvesCustomValue)
        {
            return Disassembly.EmptyRetCallKind.Void;
        }

        var retClass = SingleRegisterEmptyRetClass(returnType);
        var argClass = SingleRegisterEmptyRetClass(argType);
        return retClass != Disassembly.EmptyRetCallKind.Void && retClass == argClass
            ? retClass
            : Disassembly.EmptyRetCallKind.Void;
    }

    private Disassembly.EmptyRetCallKind SingleRegisterEmptyRetClass(TypeConstraint type)
    {
        switch (type)
        {
            case TypeConstraint.Float { Width: 32 or 64 }:
                return Disassembly.EmptyRetCallKind.IdentityFp;
            case TypeConstraint.Integer { Width: <= 64 }:
            case TypeConstraint.Enum:
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
                return Disassembly.EmptyRetCallKind.IdentityGp;
            case TypeConstraint.ManagedValue { Type: var valueKey }:
            {
                var lookup = (IInstanceFieldLookup)_adapters;
                if (lookup.UnboxedInstanceSize(valueKey) is not (> 0 and <= 8))
                {
                    return Disassembly.EmptyRetCallKind.Void;
                }

                if (lookup.ValueTypeInstanceFields(valueKey) is { IsDefaultOrEmpty: false } fields
                    && fields.All(field => field.Type is TypeConstraint.Float))
                {
                    return fields.Length == 1
                        ? Disassembly.EmptyRetCallKind.IdentityFp
                        : Disassembly.EmptyRetCallKind.Void;
                }

                return Disassembly.EmptyRetCallKind.IdentityGp;
            }
            default:
                return Disassembly.EmptyRetCallKind.Void;
        }
    }

    private CSharpCoercionHooks? _coercionHooks;

    private CSharpCoercionHooks BuildCoercionHooks()
    {
        if (_coercionHooks is not null)
        {
            return _coercionHooks;
        }

        // 用弱引用包装会话，彻底避免 AsyncLocal 钩子跨线程强引用钉留 1GB+ 会话图；
        // 且一旦会话被 Dispose，钩子立即返回空/默认而不返回过时数据。
        var weak = new WeakReference<NativeDecompilerSession>(this);
        NativeDecompilerSession? Live() =>
            weak.TryGetTarget(out var target) && !target._disposed ? target : null;

        return _coercionHooks = new CSharpCoercionHooks(
            TypeHierarchy: (from, to) => Live()?._adapters.IsAssignableTo(from, to),
            CommonSupertype: types => Live()?._adapters.CommonSupertype(types),
            // 注意：BuildCoercionHooks 在构造期早于 _enumMembers 初始化就会被首次调用并缓存，
            // 必须始终动态委托给 Live()?._enumMembers，绝不能在构造当下把 null 锁死进缓存。
            IsEnumType: key => Live()?._enumMembers?.IsEnum(key) == true,
            IsValueType: key => Live()?._adapters.IsValueType(key),
            // 枚举（value__）和基元（m_value）不是这种结构体：它们接到数值上是强转，字段名不能写进 C#。
            SoleField: key =>
            {
                if (Live()?._adapters is not { } adapters)
                {
                    return null;
                }

                return adapters.IsValueType(key) == true
                    && !FactDbSemanticAdapters.IsPrimitiveValueType(key)
                    && ((IInstanceFieldLookup)adapters).CompleteUnboxedInstanceFields(key) is [var (_, sole)]
                    && sole.Key.Name != "value__"
                        ? (sole.Key.Name, sole.Type)
                        : null;
            },
            // 0x0006 = FieldAttributes.Public（ECMA-335 II.23.1.5）
            IsSoleFieldPublic: (owner, fieldName) => Live()?._adapters.FieldAccessMask(owner, fieldName) == 6,
            IsSoleFieldWritable: (owner, fieldName) => Live()?._adapters is { } adapters
                && adapters.FieldAccessMask(owner, fieldName) == 6
                && adapters.IsInitOnly(new FieldKey(owner, fieldName)) != true,
            HasUserNumericConversion: owner => Live()?._adapters.HasAnyUserConversionOperator(owner) == true,
            MatchingUnionField: (owner, sourceType) =>
            {
                if (Live()?._adapters is not { } adapters
                    || adapters.IsValueType(owner) != true
                    || FactDbSemanticAdapters.IsPrimitiveValueType(owner))
                {
                    return null;
                }

                var fields = ((IInstanceFieldLookup)adapters).CompleteUnboxedInstanceFields(owner);
                if (fields is null || fields.Count < 2 || fields.Any(entry => entry.Offset != 0))
                {
                    return null;
                }

                var wanted = CSharpTypeRenderer.RenderName(sourceType);
                (string Name, TypeConstraint Type)? matched = null;
                foreach (var (_, field) in fields)
                {
                    if (adapters.FieldAccessMask(owner, field.Key.Name) != 6)
                    {
                        continue;
                    }

                    // metadata 的 ELEMENT_TYPE_I (0x18 = IntPtr/nint) 与 ELEMENT_TYPE_U (0x19 = UIntPtr/nuint)
                    // 在 IR 中暂降为 64 位整数，按真实 C# 类型名区分为 "nint"/"nuint"，避免与 long/ulong 字段撞车（如 jvalue.j vs jvalue.l）。
                    var fieldTypeName = adapters.FieldMetadataTypeKind(owner, field.Key.Name) switch
                    {
                        0x18 => "nint",
                        0x19 => "nuint",
                        _ => CSharpTypeRenderer.RenderName(field.Type),
                    };
                    if (fieldTypeName != wanted)
                    {
                        continue;
                    }

                    if (matched is not null)
                    {
                        return null;
                    }

                    matched = (field.Key.Name, field.Type);
                }

                return matched;
            },
            FieldType: key => Live()?._adapters.FindInstanceFieldByName(key.DeclaringType, key.Name)?.Type,
            ReturnType: key => Live()?._adapters.MethodReturnType(key),
            HasUserConversion: (from, to) => Live()?._parameterDefaults is ParameterDefaultLookup lookup
                ? lookup.GetUserConversion(from, to)
                : null,
            IsGenericParameter: key => Live()?._parameterDefaults is IMethodSignatureLookup sigs
                ? sigs.IsGenericParameter(key)
                : null,
            IsEmptyStruct: key =>
            {
                if (Live()?._adapters is not { } adapters)
                {
                    return false;
                }

                static bool HasZeroLeafFields(FactDbSemanticAdapters ad, TypeKey candidate, int depth)
                {
                    if (depth > 4 || ad.IsValueType(candidate) != true || FactDbSemanticAdapters.IsPrimitiveValueType(candidate))
                    {
                        return false;
                    }

                    if (((IInstanceFieldLookup)ad).CompleteUnboxedInstanceFields(candidate) is not { } fields)
                    {
                        return false;
                    }

                    if (fields.Count == 0)
                    {
                        return true;
                    }

                    foreach (var (_, f) in fields)
                    {
                        if (f.Key.Name == "value__"
                            || f.Type is not TypeConstraint.ManagedValue { Type: var nested }
                            || !HasZeroLeafFields(ad, nested, depth + 1))
                        {
                            return false;
                        }
                    }

                    return true;
                }

                return HasZeroLeafFields(adapters, key, 0);
            },
            FirstFieldName: key => Live()?._adapters is { } adapters
                && adapters.IsValueType(key) == true
                && !FactDbSemanticAdapters.IsPrimitiveValueType(key)
                    ? ((IInstanceFieldLookup)adapters).FindInstanceField(key, 0)?.Key.Name
                    : null);
    }

    /// <summary>
    /// 为无转储模式下的 <see cref="ScriptMethodClones"/> 提供来自 <c>global-metadata.dat</c> 的精确签名形状
    /// （返回类型、包含隐藏 <c>this</c> 在内的 C++ 实参个数、是否含指针/引用形参、是否静态），
    /// 避免无 <c>script.json</c> 时 <c>Signature == ""</c> 导致同构克隆消歧整体失效（如 Unity 6000
    /// <c>Vector3.Normalize(in Vector3)</c> 与 <c>Vector3.get_normalized()</c>）。
    /// </summary>
    private static (string ReturnType, int ParamCount, bool HasPointerParam, bool IsStatic)? DescribeMethodSignatureForClone(
        ScriptMethodRecord record,
        FactDb facts)
    {
        if (record.MethodDefinitionIndex is not { } methodIndex
            || !facts.Methods.TryGetValue(methodIndex, out var methodFact))
        {
            return null;
        }

        var def = methodFact.Value;
        var isStatic = def.IsStatic ?? false;
        var retType = def.ReturnTypeIndex is { } retIdx
            ? FormatCloneTypeFromFacts(facts, retIdx, depth: 0)
            : "void";
        var managedParams = def.ParameterTypeIndices.IsDefault ? 0 : def.ParameterTypeIndices.Length;
        var paramCount = isStatic ? managedParams : managedParams + 1;
        var hasPointer = !isStatic;
        if (!hasPointer && !def.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            foreach (var pIdx in def.ParameterTypeIndices)
            {
                if (IsPointerOrReferenceInFacts(facts, pIdx, depth: 0))
                {
                    hasPointer = true;
                    break;
                }
            }
        }

        return (retType, paramCount, hasPointer, isStatic);

        static bool IsPointerOrReferenceInFacts(FactDb db, int typeIndex, int depth)
        {
            if (depth >= 8 || !db.TypeModels.TryGetValue(typeIndex, out var modelFact))
            {
                return false;
            }

            var tm = modelFact.Value;
            if (tm.ByRef)
            {
                return true;
            }

            if (tm.Kind is 0x1F or 0x20 && tm.ElementTypeIndex is { } modElem && modElem != typeIndex)
            {
                return IsPointerOrReferenceInFacts(db, modElem, depth + 1);
            }

            return tm.Kind switch
            {
                0x0E or 0x0F or 0x12 or 0x14 or 0x1C or 0x1D => true,
                0x15 when tm.GenericDefinitionIndex is { } gDef && db.Types.TryGetValue(gDef, out var gType) =>
                    !IsValueTypeInFacts(db, gType.Value),
                _ => false
            };
        }

        static bool IsValueTypeInFacts(FactDb db, TypeDefinition td) =>
            td.ParentTypeIndex is { } parentIdx
            && db.Types.TryGetValue(parentIdx, out var parentFact)
            && parentFact.Value.Namespace == "System"
            && parentFact.Value.Name is "ValueType" or "Enum";

        static string TypeDefFullName(FactDb db, int defIdx) =>
            db.Types.TryGetValue(defIdx, out var tf)
                ? (string.IsNullOrEmpty(tf.Value.Namespace) ? tf.Value.Name : $"{tf.Value.Namespace}.{tf.Value.Name}")
                : $"def#{defIdx}";

        static string FormatCloneTypeFromFacts(FactDb db, int typeIndex, int depth)
        {
            if (depth >= 8 || !db.TypeModels.TryGetValue(typeIndex, out var modelFact))
            {
                return $"type#{typeIndex}";
            }

            var tm = modelFact.Value;
            if (tm.Kind is 0x1F or 0x20 && tm.ElementTypeIndex is { } modElem && modElem != typeIndex)
            {
                var inner = FormatCloneTypeFromFacts(db, modElem, depth + 1);
                return tm.ByRef ? $"{inner}*" : inner;
            }

            var core = tm.Kind switch
            {
                0x01 => "void",
                0x02 => "i1:Unsigned",
                0x03 => "i16:Unsigned",
                0x04 => "i8:Signed",
                0x05 => "i8:Unsigned",
                0x06 => "i16:Signed",
                0x07 => "i16:Unsigned",
                0x08 => "i32:Signed",
                0x09 => "i32:Unsigned",
                0x0A => "i64:Signed",
                0x0B => "i64:Unsigned",
                0x0C => "f32",
                0x0D => "f64",
                0x0E => "System.String",
                0x18 => "i64:Signed",
                0x19 => "i64:Unsigned",
                0x1C => "System.Object",
                0x11 or 0x12 when tm.TypeDefinitionIndex is { } defIdx => TypeDefFullName(db, defIdx),
                0x15 when tm.GenericDefinitionIndex is { } gDef => tm.GenericArgumentTypeIndices.IsDefaultOrEmpty
                    ? TypeDefFullName(db, gDef)
                    : $"{TypeDefFullName(db, gDef)}<{string.Join(",", tm.GenericArgumentTypeIndices.Select(a => FormatCloneTypeFromFacts(db, a, depth + 1)))}>",
                0x1D or 0x14 when tm.ElementTypeIndex is { } elemIdx && elemIdx != typeIndex =>
                    $"{FormatCloneTypeFromFacts(db, elemIdx, depth + 1)}[]",
                0x0F when tm.ElementTypeIndex is { } ptrIdx && ptrIdx != typeIndex =>
                    $"{FormatCloneTypeFromFacts(db, ptrIdx, depth + 1)}*",
                _ => $"type#{typeIndex}"
            };

            return tm.ByRef ? $"{core}*" : core;
        }
    }

    /// <summary>
    /// 启发式跨编译单元副本匹配（<see cref="ScriptMethodClones"/>）的 ECMA-335 跨程序集可见性守卫：
    /// 另一程序集里非 public 且未通过 <c>[InternalsVisibleTo]</c> 授权给调用方程序集的类型/方法
    /// （例如 <c>UnityEngine.UIElements.ComputedTransitionUtils.ConvertTransitionTime</c>）绝不可能被调用方直接调用，
    /// 拒绝该误绑并交回内联/降层分析。
    /// </summary>
    private bool IsAccessibleHeuristicClone(string callerAssembly, ScriptMethodRecord candidate)
    {
        if (string.IsNullOrEmpty(callerAssembly)
            || string.IsNullOrEmpty(candidate.ImageName)
            || string.Equals(callerAssembly, candidate.ImageName, StringComparison.OrdinalIgnoreCase)
            || _metadataMembers is not { } model)
        {
            return true;
        }

        int methodIndex;
        if (candidate.MethodDefinitionIndex is { } defIndex && defIndex >= 0 && defIndex < model.Methods.Length)
        {
            methodIndex = defIndex;
        }
        else if (candidate.Token is { } token && token != 0 && _metadataMethodByToken.TryGetValue((candidate.ImageName, token), out var lookedUp))
        {
            methodIndex = lookedUp;
        }
        else
        {
            return true;
        }

        var method = model.Methods[methodIndex];
        var methodAccess = method.Flags & 0x07;
        // 0x01=Private, 0x02=FamANDAssem, 0x03=Assembly(internal)
        if (methodAccess == 0x01)
        {
            return false;
        }

        var isInternal = methodAccess is 0x02 or 0x03;
        var currentType = method.DeclaringTypeIndex;
        for (var depth = 0; depth < 16 && model.TypeAt(currentType) is { } type; depth++)
        {
            var vis = type.Flags & 0x07;
            // 0x00=NotPublic(internal), 0x01=Public, 0x02=NestedPublic, 0x03=NestedPrivate,
            // 0x04=NestedFamily, 0x05=NestedAssembly(internal), 0x06=NestedFamANDAssem, 0x07=NestedFamORAssem
            if (vis == 0x03)
            {
                return false;
            }

            if (vis is 0x00 or 0x05 or 0x06)
            {
                isInternal = true;
            }

            if (!model.DeclaringTypes.TryGetValue(currentType, out var outer) || outer == currentType)
            {
                break;
            }

            currentType = outer;
        }

        if (!isInternal)
        {
            return true;
        }

        if (_friendAssemblies is not null)
        {
            var callerStem = callerAssembly.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
                ? callerAssembly[..^4]
                : callerAssembly;
            foreach (var imageEntry in model.Images)
            {
                if (string.Equals(imageEntry.Name, candidate.ImageName, StringComparison.OrdinalIgnoreCase))
                {
                    return _friendAssemblies.TryGetValue(imageEntry.Index, out var friends)
                        && FriendAssemblies.Grants(friends, callerStem);
                }
            }
        }

        return false;
    }

    private void AttachEmitHooks()
    {
        var weak = new WeakReference<NativeDecompilerSession>(this);
        NativeDecompilerSession? Live() =>
            weak.TryGetTarget(out var target) && !target._disposed ? target : null;

        var hooks = BuildCoercionHooks();
        CSharpCoercion.TypeHierarchy = hooks.TypeHierarchy;
        CSharpCoercion.CommonSupertype = hooks.CommonSupertype;
        CSharpCoercion.IsEnumType = hooks.IsEnumType;
        CSharpCoercion.IsValueType = hooks.IsValueType;
        CSharpCoercion.SoleField = hooks.SoleField;
        CSharpCoercion.IsSoleFieldPublic = hooks.IsSoleFieldPublic;
        CSharpCoercion.IsSoleFieldWritable = hooks.IsSoleFieldWritable;
        CSharpCoercion.HasUserNumericConversion = hooks.HasUserNumericConversion;
        CSharpCoercion.MatchingUnionField = hooks.MatchingUnionField;
        CSharpCoercion.FieldType = hooks.FieldType;
        CSharpCoercion.ReturnType = hooks.ReturnType;
        CSharpCoercion.HasUserConversion = hooks.HasUserConversion;
        CSharpCoercion.IsGenericParameter = hooks.IsGenericParameter;
        DeclaredMemberCollector.IsStaticType = key => Live()?._parameterDefaults is IMethodSignatureLookup sigs && sigs.IsStaticType(key);
        CSharpNames.OwnGenericArity = fullName => Live()?._adapters.OwnGenericArity(fullName);
        CSharpNames.OwnArityChain = (ns, name, arity) => Live()?._adapters.OwnArityChain(ns, name, arity);
        CSharpNames.AnonymousTypeProperties = (type, arity) => Live()?._adapters.AnonymousTypeProperties(type, arity);
        s_emitHooksOwner.Value = weak;
    }

    /// <summary>
    /// 为并行导出工作线程绑定独立的 <see cref="AsyncLocal{T}"/> 发射钩子作用域，离开时自动还原。
    /// </summary>
    public IDisposable EnterEmitHooksScope()
    {
        var prevOwner = s_emitHooksOwner.Value;
        var prevArity = CSharpNames.OwnGenericArity;
        var prevChain = CSharpNames.OwnArityChain;
        var prevAnon = CSharpNames.AnonymousTypeProperties;
        var prevStaticType = DeclaredMemberCollector.IsStaticType;
        var coercionScope = CSharpCoercion.EnterScope(BuildCoercionHooks());
        var weak = new WeakReference<NativeDecompilerSession>(this);
        NativeDecompilerSession? Live() =>
            weak.TryGetTarget(out var target) && !target._disposed ? target : null;
        DeclaredMemberCollector.IsStaticType = key => Live()?._parameterDefaults is IMethodSignatureLookup sigs && sigs.IsStaticType(key);
        CSharpNames.OwnGenericArity = fullName => Live()?._adapters.OwnGenericArity(fullName);
        CSharpNames.OwnArityChain = (ns, name, arity) => Live()?._adapters.OwnArityChain(ns, name, arity);
        CSharpNames.AnonymousTypeProperties = (type, arity) => Live()?._adapters.AnonymousTypeProperties(type, arity);
        s_emitHooksOwner.Value = weak;
        return new EmitHooksScope(coercionScope, prevOwner, prevArity, prevChain, prevAnon, prevStaticType);
    }

    private sealed class EmitHooksScope(
        IDisposable coercionScope,
        WeakReference<NativeDecompilerSession>? prevOwner,
        Func<string, int?>? prevArity,
        Func<string, string, int, int[]?>? prevChain,
        Func<TypeKey, int, ImmutableArray<string>?>? prevAnon,
        Func<TypeKey, bool>? prevStaticType) : IDisposable
    {
        public void Dispose()
        {
            coercionScope.Dispose();
            DeclaredMemberCollector.IsStaticType = prevStaticType;
            CSharpNames.OwnGenericArity = prevArity;
            CSharpNames.OwnArityChain = prevChain;
            CSharpNames.AnonymousTypeProperties = prevAnon;
            s_emitHooksOwner.Value = prevOwner;
        }
    }

    /// <summary>
    /// 当前执行上下文上的发射钩子是哪个会话装的（弱引用 + AsyncLocal）：跨并行工作线程安全且不钉留整套事实图。
    /// </summary>
    private static readonly AsyncLocal<WeakReference<NativeDecompilerSession>?> s_emitHooksOwner = new();

    private static void DetachEmitHooks()
    {
        CSharpCoercion.TypeHierarchy = null;
        CSharpCoercion.CommonSupertype = null;
        CSharpCoercion.IsEnumType = null;
        CSharpCoercion.IsValueType = null;
        CSharpCoercion.SoleField = null;
        CSharpCoercion.IsSoleFieldPublic = null;
        CSharpCoercion.IsSoleFieldWritable = null;
        CSharpCoercion.HasUserNumericConversion = null;
        CSharpCoercion.MatchingUnionField = null;
        CSharpCoercion.FieldType = null;
        CSharpCoercion.ReturnType = null;
        CSharpCoercion.HasUserConversion = null;
        CSharpCoercion.IsGenericParameter = null;
        DeclaredMemberCollector.IsStaticType = null;
        CSharpNames.OwnGenericArity = null;
        CSharpNames.OwnArityChain = null;
        CSharpNames.AnonymousTypeProperties = null;
        s_emitHooksOwner.Value = null;
    }

    private MethodAnalysisResult Analyze(
        ScriptMethodRecord method,
        CancellationToken cancellationToken,
        bool structure = true,
        bool specialize = true,
        bool forClosureInlining = false)
    {
        using var emitHooks = EnterEmitHooksScope();
        if (!_boundaries.TryGetMethod(method.Address, out var boundary)
            || boundary.StartAddress != method.Address)
        {
            throw new KeyNotFoundException(
                $"0x{method.Address:X} 不是已知方法起始地址。");
        }

        var bytes = _image.ReadBytes(
            boundary.StartAddress,
            checked((int)boundary.Size));
        // 闭包 / 状态机按宿主的泛型实例挑那一份（ClosureMethodResolver），分析期间宿主在栈顶。
        _closures.EnterHost(method.Name);
        // 值特化的实例体：布局按它的实参算（FactDbSemanticAdapters.BodyInstance）。
        using var instance = _adapters.AnalyzingInstance(method.ClassArguments, method.MethodArguments);
        var previousCancellation = _activeCancellation.Value;
        if (cancellationToken.CanBeCanceled)
        {
            _activeCancellation.Value = cancellationToken;
        }

        try
        {
            var graphOptions = _adapters.HasProvenVoidReturn(method.Address, method.Method)
                ? _voidGraphOptions
                : _graphOptions;
            return _pipeline.Analyze(
                new MethodAnalysisRequest(
                    method.Method,
                    method.Address,
                    bytes,
                    _abi,
                    new MachineAnalysisContext(_boundaries, graphOptions, ReadInstruction, ClassifyEmptyRetCallee),
                    Export: structure) { ForClosureInlining = forClosureInlining },
                cancellationToken,
                structure,
                specialize);
        }
        finally
        {
            _activeCancellation.Value = previousCancellation;
            _closures.ExitHost();
        }
    }

    public MethodAnalysisResult AnalyzeToken(
        uint token,
        CancellationToken cancellationToken = default)
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        if (!_methodsByToken.TryGetValue(token, out var method))
        {
            throw new KeyNotFoundException(
                $"0x{token:X8} 不是已知方法 token。");
        }

        return Analyze(method, cancellationToken);
    }

    /// <summary>
    /// script.json 只给方法起点，终点是"下一个方法的起点"推出来的，遇到起点缺失就会
    /// 一路延伸，把后面几个函数一起吞进分析范围——那些代码从本方法入口当然不可达，于是
    /// 被误报成"逻辑不完整"。<c>.eh_frame</c> 的 FDE 是编译器写下的函数真实边界，用它
    /// 收紧。只收紧、不放宽：FDE 缺失或反而更长时保持原样。
    /// </summary>
    private static ImmutableArray<MethodBoundary> ClampToUnwind(
        ImmutableArray<MethodBoundary> boundaries,
        IReadOnlyDictionary<ulong, ulong> unwindEnds,
        int maximumMethodBytes)
    {
        return boundaries
            .Select(boundary =>
            {
                if (unwindEnds.TryGetValue(boundary.StartAddress, out var end)
                    && end > boundary.StartAddress
                    && end < boundary.EndAddress)
                {
                    return boundary with { EndAddress = end };
                }

                // 没有展开边界可对账时才套体积上限：起点缺失会让"下一个方法起点"一路延伸。
                var capped = checked(boundary.StartAddress + (ulong)maximumMethodBytes);
                return !unwindEnds.ContainsKey(boundary.StartAddress) && capped < boundary.EndAddress
                    ? boundary with { EndAddress = capped }
                    : boundary;
            })
            .ToImmutableArray();
    }

    private static HelperAddressBindingTable LoadHelperBindings(
        string elfPath,
        string metadataPath,
        string scriptJsonPath,
        string? sourceProfilePath,
        ulong? codeRegistrationAddress,
        ulong? metadataRegistrationAddress,
        string? runtimeFactEvidencePath,
        string imageName,
        IBinaryImage image,
        IInstructionDecoder? decoder,
        TargetAbi abi,
        TargetAbiSpec abiSpec,
        GlobalMetadata metadata,
        MetadataMemberModel? memberModel,
        FactDb facts,
        IReadOnlyList<ScriptMethodRecord> scriptMethods,
        IReadOnlyList<ScriptStringRecord> scriptStrings,
        IMetadataCodec codec,
        out Il2CppRuntimeLayout? runtimeLayout,
        out ulong? defaultsAddress,
        out CustomAttributeCatalog? customAttributes)
    {
        runtimeLayout = null;
        defaultsAddress = null;
        customAttributes = null;
        var explicitAuto = string.Equals(sourceProfilePath, "auto", StringComparison.OrdinalIgnoreCase);
        var anyProfileInput = !string.IsNullOrWhiteSpace(sourceProfilePath)
            || codeRegistrationAddress.HasValue
            || metadataRegistrationAddress.HasValue
            || !string.IsNullOrWhiteSpace(runtimeFactEvidencePath);
        if (!anyProfileInput)
        {
            return new HelperAddressBindingTable();
        }

        if (codeRegistrationAddress.HasValue != metadataRegistrationAddress.HasValue)
        {
            throw new ArgumentException(
                "两个 registration 地址必须同时显式提供或同时省略。");
        }

        var imageCount = memberModel?.Images.Length ?? ImageCount(metadata);
        SourceProfileBundle rawProfile;
        if (explicitAuto || string.IsNullOrWhiteSpace(sourceProfilePath))
        {
            var auto = SourceProfileCatalog.SelectBest(
                image,
                metadata,
                facts.Types.Count,
                imageCount,
                scriptMethods.Select(record => record.Address));
            if (auto is null)
            {
                if (!explicitAuto)
                {
                    throw new ArgumentException("必须提供 source profile 或在默认画像目录中放置 *.profile.json。");
                }

                facts.Diagnostics.Warn("PROFILE_AUTO", "未找到默认 source profile 目录，将以无画像模式继续。");
                return new HelperAddressBindingTable();
            }

            rawProfile = auto.Profile;
            sourceProfilePath = auto.Path;
            facts.Diagnostics.Info("PROFILE_AUTO", auto.Summary);
            Console.Error.WriteLine("[profile] " + auto.Summary);
        }
        else
        {
            rawProfile = SourceProfileJson.Deserialize<SourceProfileBundle>(
                File.ReadAllText(sourceProfilePath));
            if (!string.Equals(rawProfile.Schema, SourceProfileSchemas.Bundle, StringComparison.Ordinal)
                || !string.Equals(
                    SourceProfileJson.WithContentHash(rawProfile).ContentHash,
                    rawProfile.ContentHash,
                    StringComparison.OrdinalIgnoreCase))
            {
                throw new InvalidDataException("source profile schema 或内容哈希无效。");
            }
        }

        var exactSource = rawProfile.MetadataVersion == metadata.Version;
        var profile = PortableRegistrationLayout.Attach(rawProfile, abiSpec);
        // 运行时结构（Il2CppClass / MethodInfo）跟的是源码画像与目标 ABI，不是 metadata 文件版本。
        runtimeLayout = Il2CppRuntimeLayout.FromProfile(profile, image.PointerSize, abi);
        if (runtimeLayout is not null)
        {
            runtimeLayout = runtimeLayout with { PointerSize = image.PointerSize };
        }

        try
        {
            return BindRegistrationAndHelpers(
                elfPath,
                metadataPath,
                scriptJsonPath,
                ref sourceProfilePath,
                codeRegistrationAddress,
                metadataRegistrationAddress,
                runtimeFactEvidencePath,
                imageName,
                image,
                decoder,
                abi,
                abiSpec,
                metadata,
                memberModel,
                imageCount,
                facts,
                scriptMethods,
                scriptStrings,
                codec,
                rawProfile,
                ref profile,
                ref exactSource,
                ref runtimeLayout,
                out defaultsAddress,
                out customAttributes);
        }
        catch (InvalidDataException exception)
        {
            facts.Diagnostics.Warn(
                "REGISTRATION_BIND",
                exception.Message);
            return HelperSymbolBinder.Bind(image, profile);
        }
    }

    private static HelperAddressBindingTable BindRegistrationAndHelpers(
        string elfPath,
        string metadataPath,
        string scriptJsonPath,
        ref string? sourceProfilePath,
        ulong? codeRegistrationAddress,
        ulong? metadataRegistrationAddress,
        string? runtimeFactEvidencePath,
        string imageName,
        IBinaryImage image,
        IInstructionDecoder? decoder,
        TargetAbi abi,
        TargetAbiSpec abiSpec,
        GlobalMetadata metadata,
        MetadataMemberModel? memberModel,
        int imageCount,
        FactDb facts,
        IReadOnlyList<ScriptMethodRecord> scriptMethods,
        IReadOnlyList<ScriptStringRecord> scriptStrings,
        IMetadataCodec codec,
        SourceProfileBundle rawProfile,
        ref SourceProfileBundle profile,
        ref bool exactSource,
        ref Il2CppRuntimeLayout? runtimeLayout,
        out ulong? defaultsAddress,
        out CustomAttributeCatalog? customAttributes)
    {
        defaultsAddress = null;
        customAttributes = null;
        var reader = new RegistrationReader(
            image,
            profile,
            exactSource
                ? EvidenceConfidence.Fact
                : EvidenceConfidence.Candidate);
        ProvenFact<CodeRegistration> code;
        ProvenFact<MetadataRegistration> registration;
        if (codeRegistrationAddress.HasValue)
        {
            code = reader.ReadCodeRegistration(codeRegistrationAddress.Value);
            registration = reader.ReadMetadataRegistration(
                metadataRegistrationAddress!.Value);
        }
        else
        {
            var discovered = RegistrationDiscovery.Discover(
                image,
                profile,
                facts.Types.Count,
                exactSource
                    ? EvidenceConfidence.Fact
                    : EvidenceConfidence.Candidate);
            code = discovered.Code;
            registration = discovered.Metadata;
        }
        var graphValid = reader.ValidatePointerGraph(
            code.Value,
            registration.Value,
            out var failures);
        if (!graphValid)
        {
            throw new InvalidDataException(
                $"source profile 未通过目标 registration 验收：{string.Join("; ", failures)}");
        }

        // 在触发任何全镜像扫描（MetadataUsageSlotScanner / TypeModelBinder / MethodSpecBinder / RgctxBinder）之前，
        // 先直接从 scriptMethods 或 CodeRegistration.codeGenModules 提取有序方法起点完成 4 维运行时画像对账，
        // 确保 250 MB+ 镜像永远只做单次扫描。
        if (!string.IsNullOrEmpty(sourceProfilePath)
            && Environment.GetEnvironmentVariable("IL2CPP_KEEP_PROFILE") != "1")
        {
            var methodAddresses = CollectSortedMethodAddressesForFingerprint(image, reader, code.Value, scriptMethods);
            if (methodAddresses.Length > 0)
            {
                var observedCctor = ProfileFingerprint.ObservedClassInitOffset(image, methodAddresses);
                var observedIfaceCount = ProfileFingerprint.ObservedInterfaceOffsetsCount(image, methodAddresses);
                var observedDepth = ProfileFingerprint.ObservedTypeHierarchyDepth(image, methodAddresses);
                bool? observedRgctxPtr = null;
                if (code.Value.CodeGenModules is { Count: > 0 } modules)
                {
                    var probeReader = new RegistrationReader(image, profile, EvidenceConfidence.Candidate);
                    observedRgctxPtr = ProfileFingerprint.ObservedRgctxUsesDataPointer(image, probeReader, modules);
                }

                var reconciled = ProfileFingerprint.Reconcile(
                    rawProfile,
                    sourceProfilePath,
                    observedCctor,
                    metadata.Version,
                    observedIfaceCount,
                    observedDepth,
                    observedRgctxPtr,
                    targetAbi: abi);
                if (!ReferenceEquals(reconciled.Profile, rawProfile))
                {
                    var candidateProfile = PortableRegistrationLayout.Attach(reconciled.Profile, abiSpec);
                    var candidateExact = candidateProfile.MetadataVersion == metadata.Version;
                    var candidateReader = new RegistrationReader(
                        image,
                        candidateProfile,
                        candidateExact ? EvidenceConfidence.Fact : EvidenceConfidence.Candidate);
                    ProvenFact<CodeRegistration>? candidateCode = null;
                    ProvenFact<MetadataRegistration>? candidateReg = null;
                    try
                    {
                        if (code.Value.Address != 0 && registration.Value.Address != 0)
                        {
                            var reReadCode = candidateReader.ReadCodeRegistration(code.Value.Address);
                            var reReadReg = candidateReader.ReadMetadataRegistration(registration.Value.Address);
                            if (candidateReader.ValidatePointerGraph(reReadCode.Value, reReadReg.Value, out _))
                            {
                                candidateCode = reReadCode;
                                candidateReg = reReadReg;
                            }
                        }

                        if (candidateCode is null || candidateReg is null)
                        {
                            var rediscovered = RegistrationDiscovery.Discover(
                                image,
                                candidateProfile,
                                facts.Types.Count,
                                candidateExact ? EvidenceConfidence.Fact : EvidenceConfidence.Candidate);
                            if (candidateReader.ValidatePointerGraph(rediscovered.Code.Value, rediscovered.Metadata.Value, out _))
                            {
                                candidateCode = rediscovered.Code;
                                candidateReg = rediscovered.Metadata;
                            }
                        }
                    }
                    catch (InvalidDataException)
                    {
                        candidateCode = null;
                        candidateReg = null;
                    }

                    if (candidateCode is not null && candidateReg is not null)
                    {
                        rawProfile = reconciled.Profile;
                        sourceProfilePath = reconciled.Path;
                        profile = candidateProfile;
                        exactSource = candidateExact;
                        reader = candidateReader;
                        code = candidateCode;
                        registration = candidateReg;
                        var updatedLayout = Il2CppRuntimeLayout.FromProfile(profile, image.PointerSize, abi);
                        if (updatedLayout is not null)
                        {
                            runtimeLayout = updatedLayout with { PointerSize = image.PointerSize };
                        }

                        if (reconciled.Note is { } note)
                        {
                            facts.Diagnostics.Warn("PROFILE_FINGERPRINT", note);
                            Console.Error.WriteLine("[profile] " + note);
                        }
                    }
                }
            }
        }

        defaultsAddress = runtimeLayout?.DefaultsCorlib is { } corlib && decoder is not null
            ? Il2CppDefaultsLocator.Find(image, decoder, corlib)
            : null;

        // 先验来自哪个 Unity 版本只决定“怎么找到候选”；能不能当事实用，由目标自身的
        // 不变量说了算。全部成立就换成纯目标侧证据升格，否则保持 Candidate。
        var acceptance = TargetRegistrationAcceptance.Evaluate(
            metadata,
            code.Value,
            registration.Value,
            graphValid,
            facts.Types.Count,
            imageCount);
        var prior = $"{profile.UnityVersion}/md{profile.MetadataVersion}";
        code = TargetRegistrationAcceptance.Promote(code, acceptance, prior);
        registration = TargetRegistrationAcceptance.Promote(registration, acceptance, prior);
        if (code.Confidence != (exactSource ? EvidenceConfidence.Fact : EvidenceConfidence.Candidate))
        {
            reader = new RegistrationReader(image, profile, code.Confidence);
        }

        facts.SetCodeRegistration(code);
        facts.SetMetadataRegistration(registration);
        TryBind(facts, "REGISTRATION_METHODS", () =>
        {
            var methodBindings = scriptMethods.Count > 0
                ? RegistrationMethodBinder.Bind(
                    image,
                    reader,
                    code,
                    facts,
                    scriptMethods)
                : RegistrationMethodBinder.BindFromMetadata(
                    image,
                    reader,
                    code,
                    facts);
            if (methodBindings.ModulesExactlyMatched <= 0
                || methodBindings.MethodsBound <= 0
                || !methodBindings.ContainsModule(imageName))
            {
                facts.Diagnostics.Warn(
                    "REGISTRATION_METHODS",
                    $"{imageName} 的 CodeGenModule 与{(scriptMethods.Count > 0 ? " script " : " metadata ")}方法未完全对齐；"
                    + $"已读 {methodBindings.ModulesRead} 个模块、绑定 {methodBindings.MethodsBound} 个指针。"
                    + string.Join(
                        " ",
                        methodBindings.Diagnostics.Where(item =>
                            item.StartsWith(imageName, StringComparison.Ordinal))));
            }
        });
        TryBind(
            facts,
            "REGISTRATION_FIELD_OFFSETS",
            () => RegistrationMethodBinder.BindFieldOffsets(image, registration, facts));
        TryBind(
            facts,
            "REGISTRATION_TYPE_SIZES",
            () => RegistrationMethodBinder.BindTypeDefinitionSizes(
                image,
                registration,
                facts));
        TryBind(
            facts,
            "REGISTRATION_USAGE",
            () => RegistrationMetadataUsageBinder.Bind(image, metadata, registration, facts));
        TryBind(
            facts,
            "REGISTRATION_STRINGS",
            () => RegistrationMetadataUsageBinder.BindStringLiterals(
                image,
                metadata,
                registration,
                facts,
                scriptStrings.Select(item => (item.Address, item.Value))));
        var excludedDefaultsSlot = defaultsAddress;
        TryBind(
            facts,
            "METADATA_USAGE_SLOTS",
            () => MetadataUsageSlotScanner.Bind(
                image,
                metadata,
                registration,
                facts,
                codec,
                MetadataUsageSlotScanner.ResolveFieldRefEntrySize(metadata),
                excludedDefaultsSlot));
        TryBind(
            facts,
            "METHOD_SPEC",
            () => MethodSpecBinder.Bind(image, registration, facts, metadata));
        TryBind(
            facts,
            "TYPE_MODEL",
            () => TypeModelBinder.Bind(image, registration, facts));
        TryBind(
            facts,
            "GENERIC_INST",
            () => GenericInstBinder.Bind(image, registration, facts));
        CustomAttributeCatalog? builtAttributes = null;
        TryBind(
            facts,
            "INSTANCE_FIELD_LAYOUT",
            () =>
            {
                builtAttributes = memberModel is not null
                    ? CustomAttributeCatalog.Read(
                        metadata,
                        memberModel,
                        facts.MetadataRegistration?.Value.Types is { Count: > 0 } types
                            ? new Il2CppTypeGraph(image, types, memberModel.Types.Length)
                            : null)
                    : null;
                InstanceFieldLayoutBinder.Bind(
                    facts,
                    image.PointerSize,
                    image.PointerSize * 2,
                    builtAttributes);
            });
        customAttributes = builtAttributes;
        var boundProfile = profile;
        TryBind(facts, "RGCTX", () => RgctxBinder.Bind(image, facts, boundProfile, metadata));
        var configuration = new BenchmarkGameConfiguration(
            "native",
            elfPath,
            metadataPath,
            scriptJsonPath,
            ReferenceSourceRoot: string.Empty,
            SourceProfilePath: sourceProfilePath,
            CodeRegistrationAddress: codeRegistrationAddress,
            MetadataRegistrationAddress: metadataRegistrationAddress,
            RuntimeFactEvidencePath: runtimeFactEvidencePath);
        var symbols = HelperSymbolBinder.Bind(image, profile);
        if (!exactSource && !string.IsNullOrWhiteSpace(runtimeFactEvidencePath))
        {
            facts.Diagnostics.Warn(
                "HELPER_RUNTIME_FACTS",
                "目标派生 registration 已通过，但 metadata 版本不精确；忽略 runtime-facts 文件。");
            return symbols;
        }

        if (string.IsNullOrWhiteSpace(runtimeFactEvidencePath))
        {
            return symbols;
        }

        return MergeHelperBindings(
            LayeredBenchmarkRunner.LoadRuntimeHelperBindings(
                configuration,
                profile,
                image),
            symbols);
    }

    private static ulong[] CollectSortedMethodAddressesForFingerprint(
        IBinaryImage image,
        RegistrationReader reader,
        CodeRegistration code,
        IReadOnlyList<ScriptMethodRecord> scriptMethods)
    {
        if (scriptMethods.Count > 0)
        {
            return scriptMethods
                .Select(record => record.Address)
                .Where(address => address != 0)
                .Distinct()
                .Order()
                .ToArray();
        }

        if (code.CodeGenModules is not { Count: > 0 } modules)
        {
            return [];
        }

        var seen = new HashSet<ulong>();
        var pointerSize = (ulong)image.PointerSize;
        var moduleCount = (int)Math.Min(modules.Count, 4096UL);
        for (var m = 0; m < moduleCount; m++)
        {
            try
            {
                var modAddr = image.ReadRelocatedPointer(checked(modules.Address + (ulong)m * pointerSize));
                if (modAddr == 0)
                {
                    continue;
                }

                var module = reader.ReadCodeGenModule(modAddr).Value;
                var ptrCount = (int)Math.Min(module.MethodPointers.Count, 1_000_000UL);
                var baseAddr = module.MethodPointers.Address;
                for (var i = 0; i < ptrCount; i++)
                {
                    var ptr = image.ReadRelocatedPointer(checked(baseAddr + (ulong)i * pointerSize));
                    if (ptr != 0)
                    {
                        seen.Add(ptr);
                    }
                }
            }
            catch (Exception ex) when (ex is InvalidDataException or OverflowException or ArgumentOutOfRangeException)
            {
            }
        }

        if (seen.Count == 0)
        {
            return [];
        }

        var sorted = seen.ToArray();
        Array.Sort(sorted);
        return sorted;
    }

    private static ImmutableHashSet<ulong> BuildEffectiveNoReturnTargets(
        NoReturnAnalysisResult noReturn,
        IReadOnlyDictionary<ulong, string> pltSymbols,
        HelperAddressBindingTable helperBindings)
    {
        var baseSet = noReturn.Addresses;
        ImmutableHashSet<ulong>.Builder? builder = null;
        foreach (var (addr, sym) in pltSymbols)
        {
            if (NoReturnAnalysis.AbiNoReturnImports.Contains(sym) && !baseSet.Contains(addr))
            {
                builder ??= baseSet.ToBuilder();
                builder.Add(addr);
            }
        }

        foreach (var addr in helperBindings.Addresses)
        {
            if (helperBindings.TryGetFact(addr, out var bound, out _)
                && bound.Effects.HasFlag(HelperEffect.NoReturn)
                && !baseSet.Contains(addr))
            {
                builder ??= baseSet.ToBuilder();
                builder.Add(addr);
            }
        }

        return builder is null ? baseSet : builder.ToImmutable();
    }

    private static IReadOnlyDictionary<ulong, string> ReconcilePltSymbolsWithNoReturn(
        IReadOnlyDictionary<ulong, string> pltSymbols,
        NoReturnAnalysisResult noReturn)
    {
        if (pltSymbols.Count == 0 || noReturn.Functions.IsEmpty)
        {
            return pltSymbols;
        }

        var hasExplicitStackChkFail = pltSymbols.Any(kv =>
            kv.Value == "__stack_chk_fail" && noReturn.Functions.ContainsKey(kv.Key));
        Dictionary<ulong, string>? patched = null;
        foreach (var (stubAddr, symName) in pltSymbols)
        {
            if (!noReturn.Functions.TryGetValue(stubAddr, out var proof)
                || proof == NoReturnProof.AbiNoReturnImport
                || NoReturnAnalysis.AbiNoReturnImports.Contains(symName))
            {
                continue;
            }

            // A PLT stub proven NoReturn by FdeTailCallTrap / NoReachableReturn cannot be a returning
            // memory/math libc routine (e.g. libanort.so poisoning __stack_chk_fail's PLT slot as "memset").
            patched ??= new Dictionary<ulong, string>(pltSymbols);
            patched[stubAddr] = hasExplicitStackChkFail ? "abort" : "__stack_chk_fail";
        }

        return patched ?? pltSymbols;
    }

    private static HelperAddressBindingTable SeedPltHelperBindings(
        HelperAddressBindingTable existing,
        IReadOnlyDictionary<ulong, string> pltSymbols)
    {
        if (pltSymbols.Count == 0)
        {
            return existing;
        }

        List<HelperAddressBinding>? added = null;
        foreach (var (address, symbol) in pltSymbols)
        {
            if (address == 0
                || string.IsNullOrEmpty(symbol)
                || existing.TryGetFact(address, out _, out _)
                || HelperOperationMap.FromName(symbol) is not { } operation)
            {
                continue;
            }

            added ??= [];
            var identity = new HelperIdentity(operation, symbol, HelperOperationMap.DefaultEffects(operation));
            var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    "helper.plt",
                    $"plt {symbol} = {operation.CanonicalName()}",
                    AddressStart: address,
                    AddressEnd: address)
            ]);
            added.Add(new HelperAddressBinding(address, identity, EvidenceConfidence.Fact, evidence));
        }

        return added is null
            ? existing
            : MergeHelperBindings(existing, new HelperAddressBindingTable(added));
    }

    private static HelperAddressBindingTable PropagateCanonicalHelperTargets(
        HelperAddressBindingTable existing,
        NativeCalleeSummarizer summarizer)
    {
        List<HelperAddressBinding>? added = null;
        var seenCanon = new HashSet<ulong>();
        foreach (var address in existing.Addresses)
        {
            if (address == 0)
            {
                continue;
            }

            var canonical = summarizer.ResolveCanonicalTarget(address);
            if (canonical == 0
                || canonical == address
                || existing.TryGetFact(canonical, out _, out _)
                || !seenCanon.Add(canonical))
            {
                continue;
            }

            foreach (var binding in existing.GetBindings(address))
            {
                added ??= [];
                added.Add(new HelperAddressBinding(canonical, binding.Identity, binding.Confidence, binding.Evidence));
            }
        }

        return added is null
            ? existing
            : MergeHelperBindings(existing, new HelperAddressBindingTable(added));
    }

    private static void TryBind(FactDb facts, string code, Action action)
    {
        try
        {
            action();
        }
        catch (Exception exception) when (
            exception is InvalidDataException
                or OverflowException
                or ArgumentOutOfRangeException)
        {
            facts.Diagnostics.Warn(code, exception.Message);
        }
    }

    private static int ImageCount(GlobalMetadata metadata) =>
        MetadataMemberReader.TryRead(metadata, out var members, out _)
            && members is not null
            ? members.Images.Length
            : 0;

    private static HelperAddressBindingTable MergeHelperBindings(
        HelperAddressBindingTable left,
        HelperAddressBindingTable right)
    {
        var merged = new List<HelperAddressBinding>();
        foreach (var address in left.Addresses.Concat(right.Addresses).Distinct())
        {
            merged.AddRange(left.GetBindings(address));
            merged.AddRange(right.GetBindings(address));
        }

        return new HelperAddressBindingTable(merged);
    }

    /// <summary>typedef 下标 → 它在 <c>interfaces</c> 表里那一段（Il2CppType 下标）。</summary>
    private static ImmutableArray<int> DeclaredInterfaceTypes(MetadataMemberModel members, int typeDefinitionIndex)
    {
        if (typeDefinitionIndex < 0 || typeDefinitionIndex >= members.Types.Length)
        {
            return [];
        }

        var range = members.Types[typeDefinitionIndex].Interfaces;
        var builder = ImmutableArray.CreateBuilder<int>();
        for (var slot = range.Start; slot < range.End; slot++)
        {
            if (slot >= 0 && slot < members.InterfaceTypeIndices.Length)
            {
                builder.Add(members.InterfaceTypeIndices[slot]);
            }
        }

        return builder.ToImmutable();
    }

    private static (ImmutableArray<ScriptMethodRecord> Annotated, ImmutableArray<ScriptMethodRecord> Synthesized) AnnotateAndSynthesizeGenericInstances(
        GlobalMetadata metadata,
        MetadataMemberModel? preloadedModel,
        FactDb facts,
        IBinaryImage image,
        ImmutableArray<ScriptMethodRecord> records,
        IReadOnlyList<ScriptMethodRecord> known)
    {
        var model = preloadedModel ?? (MetadataMemberReader.TryRead(metadata, out var loaded, out _) ? loaded : null);
        if (facts.MetadataRegistration?.Value.Types is not { Count: > 0 } types
            || model is null)
        {
            return (records, []);
        }

        var naming = new MetadataTypeNaming(model, new Il2CppTypeGraph(image, types, model.Types.Length));
        return GenericMethodPointerCatalog.AnnotateAndSynthesize(
            image,
            facts,
            naming,
            records,
            known.Select(record => (record.Address, record.Name)).ToHashSet(),
            metadata);
    }

    private static (IEnumMemberNamer? Enums, IParameterDefaultLookup? Defaults, CSharpShellUsings? Usings, MetadataMemberModel? Members, CustomAttributeCatalog? Attributes) TryCreateMetadataTables(
        GlobalMetadata metadata,
        MetadataMemberModel? preloadedModel,
        CustomAttributeCatalog? preloadedAttributes,
        FactDb facts,
        IBinaryImage image)
    {
        var model = preloadedModel ?? (MetadataMemberReader.TryRead(metadata, out var loaded, out _) ? loaded : null);
        if (model is null)
        {
            return (null, null, null, null, null);
        }

        var types = facts.MetadataRegistration?.Value.Types;
        var graph = types is { Count: > 0 }
            ? new Il2CppTypeGraph(image, types.Value, model.Types.Length)
            : null;
        var naming = new MetadataTypeNaming(model, graph);
        var attributes = preloadedAttributes ?? CustomAttributeCatalog.Read(metadata, model, graph);
        var explicitOffsets = BuildExplicitFieldOffsets(model, facts, image.PointerSize);
        var fixedSizes = ImmutableDictionary.CreateBuilder<int, int>();
        var header = image.PointerSize * 2;
        foreach (var type in model.Types)
        {
            if (type.IsValueType && type.Name.EndsWith("e__FixedBuffer", StringComparison.Ordinal)
                && model.DeclaringTypes.ContainsKey(type.Index)
                && facts.Types.TryGetValue(type.Index, out var fact) && fact.CanRewrite
                && fact.Value.InstanceSize is { } size && size > header)
            {
                fixedSizes[type.Index] = size - header;
            }
        }
        if (!explicitOffsets.IsEmpty || fixedSizes.Count > 0)
        {
            model = model with { ExplicitFieldOffsets = explicitOffsets, FixedBufferSizes = fixedSizes.ToImmutable() };
        }

        return (
            EnumMemberNamer.FromMetadata(model, naming, attributes.GetFlagsEnums()),
            ParameterDefaultLookup.FromMetadata(model, naming, attributes),
            new CSharpShellUsings(model, naming),
            model,
            attributes);
    }

    private static ImmutableDictionary<int, int> BuildExplicitFieldOffsets(
        MetadataMemberModel model,
        FactDb facts,
        int pointerSize)
    {
        var objectHeader = 2 * pointerSize;
        var builder = ImmutableDictionary.CreateBuilder<int, int>();
        foreach (var type in model.Types)
        {
            if (!type.IsExplicitLayout)
            {
                continue;
            }

            var end = Math.Min(type.Fields.End, model.Fields.Length);
            for (var index = Math.Max(type.Fields.Start, 0); index < end; index++)
            {
                if (!facts.Fields.TryGetValue(index, out var fieldFact)
                    || !fieldFact.CanRewrite
                    || fieldFact.Value.Offset is not { } rawOffset
                    || Il2CppFieldOffsets.IsThreadLocalStatic(rawOffset))
                {
                    continue;
                }

                var relative = type.IsValueType ? rawOffset - objectHeader : rawOffset;
                if (relative >= 0)
                {
                    builder[index] = relative;
                }
            }
        }

        return builder.ToImmutable();
    }

    public void Dispose()
    {
        if (_disposed)
        {
            return;
        }

        _target.Dispose();
        if (s_emitHooksOwner.Value is { } weak && weak.TryGetTarget(out var owner) && ReferenceEquals(owner, this))
        {
            DetachEmitHooks();
        }

        _disposed = true;
    }
}
