using System.Collections.Immutable;
using System.Diagnostics;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SemanticLoweringSession
{
    private readonly SsaMethod _source;
    private readonly TargetAbiDescriptor _abi;
    private readonly ISemanticTypeModel _typeModel;
    private readonly SemanticResolverSet _resolvers;
    private readonly HelperAddressBindingTable _helperBindings;
    private readonly JumpTableRegistry? _jumpTables;
    private readonly SemanticMethodModel _methodModel;
    private readonly Dictionary<SsaValueId, SemanticExpression> _knownValues = [];
    private readonly Dictionary<SsaValueId, SemanticExpression.Local> _locals = [];

    /// <summary>被调用破坏、只承载"未定义"的寄存器值；它们不该出现在后续实参里。</summary>
    private readonly HashSet<SsaValueId> _clobbered = [];
    private readonly ImmutableHashSet<SsaValueId> _usedValues;
    private readonly ImmutableHashSet<SsaValueId> _definedValues;
    private readonly Dictionary<(BlockId Source, BlockId Target), ImmutableArray<PhiEdgeCopy>>
        _phiCopies;
    private readonly Dictionary<(BlockId Source, BlockId Target), int> _phiEdgeBlocks;
    private readonly HashSet<(BlockId Source, BlockId Target)> _exceptionEdges;

    /// <summary>元数据给出的托管类型，已沿拷贝与 φ 铺开；见 <see cref="InferManagedTypes"/>。</summary>
    private readonly Dictionary<SsaValueId, TypeConstraint> _inferred = [];
    private readonly (SsaMethod? Method, IReadOnlyDictionary<SsaValueId, TypeConstraint>? Hints) _previousValueTypeHints;
    private int _nextSyntheticLocal;

    public SemanticLoweringSession(
        SsaMethod source,
        ISemanticTypeModel typeModel,
        SemanticResolverSet resolvers,
        HelperAddressBindingTable helperBindings,
        JumpTableRegistry? jumpTables = null)
    {
        _source = source;
        _abi = TargetAbiDescriptor.For(source.Abi);
        _typeModel = typeModel;
        _resolvers = resolvers;
        _helperBindings = helperBindings;
        _jumpTables = jumpTables;
        _methodModel = FullySharedGenericAbi.WithPrivateReturnBuffer(source, typeModel.DescribeMethod(source));
        var usedInputs = source.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(UsedInputs)
            .ToImmutableHashSet();
        _definedValues = source.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(operation => operation.Outputs)
            .ToImmutableHashSet();
        // 调用之后读到的 v1..v3 是它返回值的元素（见 LateHfaReturnElementFolding）：哪怕 v0 紧接着被覆盖、没人读，也得有那颗结果局部好接。
        _usedValues = usedInputs.Union(usedInputs
            .Where(id => !_definedValues.Contains(id)
                && source.Values.TryGetValue(id, out var value)
                && VectorRegisterNumber(value.Variable) is >= 1 and <= 3)
            .Select(KilledBy)
            .Where(call => call is { Opcode: MachineOpcode.Call })
            .SelectMany(call => call!.Outputs.Where(output => source.Values.TryGetValue(output, out var carried) && VectorRegisterNumber(carried.Variable) == 0)));
        _nextSyntheticLocal = source.Values.Keys.Select(id => id.Id).DefaultIfEmpty(-1).Max() + 1;
        _phiCopies = BuildPhiCopies(source);
        _exceptionEdges = source.Blocks.Values
            .SelectMany(block => block.Edges.IsDefaultOrEmpty
                ? Enumerable.Empty<(BlockId, BlockId)>()
                : block.Edges
                    .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception
                        && edge.Target.HasValue)
                    .Select(edge => (block.Id, edge.Target!.Value)))
            .ToHashSet();
        var nextBlock = source.Blocks.Keys.Select(id => id.Id).DefaultIfEmpty(-1).Max() + 1;

        // 异常边不给边块：真机上从抛出点到落地点之间不执行任何指令，边上放拷贝等于凭空造出
        // 一段不存在的代码，还会把落地点从纯蹦床撑成有内容的块，折叠与 try 合并都因此做不成。
        // 这些拷贝改为下沉到抛出点之前，见 LowerBlock。
        _phiEdgeBlocks = _phiCopies.Keys
            .Where(edge => !_exceptionEdges.Contains(edge))
            .OrderBy(edge => edge.Source.Id)
            .ThenBy(edge => edge.Target.Id)
            .ToDictionary(edge => edge, _ => nextBlock++);
        BuildCoalescing();
        if (_resolvers.Fields is FactDbSemanticAdapters snapshotAdapters)
        {
            _previousValueTypeHints = snapshotAdapters.SnapshotValueTypeHints();
        }

        try
        {
            InferManagedTypes();

            // 字段解析是逐条查询的，看不到整方法的类型传播结果。把它接上：接收者的声明类型
            // 于是能从"this / 形参 / 字段读 / 调用返回"这条链上直接取，而不是退化成
            // "全程序同偏移唯一字段"这种弱证据。按栈保存并在 Lower() 结束/异常时恢复。
            if (_resolvers.Fields is FactDbSemanticAdapters adapters)
            {
                adapters.InstallValueTypeHints(_source, _inferred);
            }
        }
        catch
        {
            if (_resolvers.Fields is FactDbSemanticAdapters rollbackAdapters)
            {
                rollbackAdapters.RestoreValueTypeHints(_source, _previousValueTypeHints);
            }

            throw;
        }
    }

    private IEnumerable<SsaValueId> UsedInputs(SsaOperation operation)
    {
        if (operation.Opcode == MachineOpcode.Return)
        {
            if (IsVoid(_methodModel.ReturnType)
                || _methodModel.ReturnsThroughSharedBuffer)
            {
                return [];
            }

            return ReturnInputIndices(_methodModel.ReturnType)
                .Where(index => index < operation.Inputs.Length)
                .Select(index => operation.Inputs[index]);
        }

        return operation.Inputs.Concat(operation.PhiInputs.Select(input => input.Value));
    }

    public SemanticMethod Lower()
    {
        try
        {
            return LowerCore();
        }
        finally
        {
            if (_resolvers.Fields is FactDbSemanticAdapters adapters)
            {
                adapters.RestoreValueTypeHints(_source, _previousValueTypeHints);
            }
        }
    }

    private SemanticMethod LowerCore()
    {
        var parameters = _methodModel.Parameters
            .OrderBy(parameter => parameter.Index)
            .Select(CreateParameter)
            .ToImmutableArray();
        BindReceiver();
        BindRuntimeMethod();
        BindSharedGenericReturn();
        BindStructureReturn();

        var result = new SemanticMethod(
            _source.Method,
            _methodModel.IsStatic,
            _methodModel.ReturnType,
            parameters)
        {
            EntryBlockId = _source.EntryBlock.Id,
            Abi = _source.Abi,
            IsFullySharedGeneric = _methodModel.IsFullySharedGeneric
                || FullySharedGenericAbi.IsFullySharedGenericMethod(_source.Method)
        };
        foreach (var edge in _source.Blocks.Values.SelectMany(block => block.Edges))
        {
            if (edge.Kind == ControlFlowEdgeKind.Exception
                && edge.Target is { } target
                && edge.IsCleanupOnly is { } isCleanup)
            {
                var actionOffset = edge.ExceptionActionOffset ?? 0UL;
                if (!result.LandingPads.TryGetValue(target.Id, out var existing) || (existing.IsCleanupOnly && !isCleanup))
                {
                    result.LandingPads[target.Id] = new LandingPadMetadata(isCleanup, actionOffset);
                }
            }
        }

        // IL2CPP_TRACE_PHASES=1：每千块打一条累计耗时。若每千块成本递增，说明块间有全局
        // 依赖（越后越慢的 O(N²)）；若平稳，则是单块常数大。巨型方法的 152s 属于哪种，
        // 实测一次就知道。
        var progressClock = Stopwatch.StartNew();
        var loweredBlocks = 0;
        foreach (var block in _source.Blocks.Values.OrderBy(block => block.Id.Id))
        {
            result.AddBlock(LowerBlock(block));
            if (++loweredBlocks % 1000 == 0
                && Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1")
            {
                Console.Error.WriteLine(
                    $"[lower-progress] {loweredBlocks} blocks {progressClock.ElapsedMilliseconds}ms");
                Console.Error.Flush();
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1")
        {
            Console.Error.WriteLine(
                $"[lower-phase] blocks-loop {progressClock.ElapsedMilliseconds}ms edges={_phiEdgeBlocks.Count}");
            Console.Error.Flush();
            progressClock.Restart();
        }

        foreach (var edge in _phiEdgeBlocks.OrderBy(item => item.Value))
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            EmitPhiCopies(edge.Key.Source, edge.Key.Target, statements);
            var evidence = _phiCopies[edge.Key]
                .Aggregate(
                    EvidenceSet.Empty,
                    (current, copy) => current.Union(copy.Evidence));
            statements.Add(new SemanticStatement.Branch(edge.Key.Target.Id, evidence));
            result.AddBlock(new SemanticBlock(edge.Value, statements.ToImmutable()));
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1")
        {
            Console.Error.WriteLine($"[lower-phase] phi-edges {progressClock.ElapsedMilliseconds}ms");
            Console.Error.Flush();
            progressClock.Restart();
        }

        foreach (var diagnostic in _source.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        var expanded = ExpandReplicatedVectorStores(result);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1"
            && (_broadcastProved > 0 || _broadcastMissed > 0))
        {
            // 归因用：这个方法的"lane 一致"判定证出来多少、查了多少。证不出来的那些
            // 还留在 `load.compound_part` 里，要按链的形状继续补判据（不是补脚本形状）。
            Console.Error.WriteLine(
                $"[lane-fact] {_source.Method} 落地事实={_broadcastProved}"
                + $" 折 lane={_laneFolded} 内存事实={_memoryFactsStored}/{_memoryFactsUsed}"
                + $" 查={_broadcastMissed}");
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1")
        {
            Console.Error.WriteLine($"[lower-phase] expand-vector-stores {progressClock.ElapsedMilliseconds}ms");
            Console.Error.Flush();
        }

        // 隐藏实参排到了入口栈上（用户实参把 x0–x7 占满）：从那一格读出来的就是 MethodInfo* / il2cppRetVal。
        return IncomingStackArgumentFolding.BindHiddenArguments(
            expanded,
            _methodModel.RuntimeMethodStackOffset,
            _methodModel.SharedGenericReturnStackOffset);
    }

    /// <summary>
    /// 多通道立即数赋给局部之后，<c>str q</c> 的实参只是那个局部。
    /// 定义是 <c>lane_splat</c> 时，存出去的是每一条 lane 都相同的向量。
    /// </summary>
    private static SemanticMethod ExpandReplicatedVectorStores(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound" or "store.unknown"
                    } store)
                {
                    var arguments = store.Arguments.ToBuilder();
                    var storeChanged = false;
                    for (var argument = 0; argument < arguments.Count; argument++)
                    {
                        // φ 合流会让这个局部在别的块再赋一次。全局单赋值表因此丢掉定义，
                        // 但这次存储看见的仍是本块里刚写上的多通道广播。
                        var reached = SemanticDefinitions.Reaching(
                            arguments[argument],
                            method,
                            block,
                            index);
                        if (ReplicatedVector(reached) is { } vector)
                        {
                            arguments[argument] = vector;
                            storeChanged = true;
                        }
                    }

                    if (storeChanged)
                    {
                        changed = true;
                        statements.Add(store with { Arguments = arguments.ToImmutable() });
                        continue;
                    }
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? ReplicatedVector(SemanticExpression value)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var scalar],
                Type: TypeConstraint.Float { Width: var width }
            }
            || width < 64)
        {
            return null;
        }

        var lanes = width >= 128 ? 4 : 2;
        scalar = FloatLane(scalar);
        if (scalar.Type is not TypeConstraint.Float { Width: <= 32 })
        {
            return null;
        }

        var name = lanes == 2 ? "Vector2" : "Vector4";
        var key = new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", name);
        var components = ImmutableArray.CreateBuilder<SemanticExpression>(lanes);
        for (var lane = 0; lane < lanes; lane++)
        {
            components.Add(scalar);
        }

        return new SemanticExpression.NewObject(
            key,
            components.ToImmutable(),
            new TypeConstraint.ManagedValue(key, value.Evidence),
            value.Evidence);
    }

    private SemanticExpression.Parameter CreateParameter(SemanticParameterModel parameter)
    {
        var evidence = parameter.SourceValue is { } sourceId
            && _source.Values.TryGetValue(sourceId, out var value)
                ? value.Evidence
                : EvidenceSet.Empty;
        var view = CSharpView(parameter.Type);
        if (parameter.Type is TypeConstraint.ManagedByRef byRef)
        {
            // C# 视角下形参就是被引用的变量；签名里的 byref 记在证据里，整宽零偏移的读写据此收回成对形参本身的读写。
            evidence = ByRefParameterAccessFolding.Tag(evidence, byRef.Direction);
        }

        var expression = new SemanticExpression.Parameter(
            parameter.Index,
            string.IsNullOrWhiteSpace(parameter.Name)
                ? $"arg{parameter.Index}"
                : parameter.Name,
            view,
            evidence);
        // 绑定要落在合流代表上：ValueCore 取值时先做 Representative(id) 再查 _knownValues；
        // 分量寄存器若与别的版本合流过，只绑原始 id 会查不到。
        if (parameter.SourceValue is { } id)
        {
            _knownValues[Representative(id)] = expression;
            // 整颗占一颗寄存器的形参：入口时那颗寄存器里的值就是它（多寄存器的结构体各寄存器只是它的一部分，不公布）。
            if (parameter.ComponentValues.IsDefaultOrEmpty || parameter.ComponentValues.Length == 1)
            {
                Analysis.Origins.OriginScope.BindEntry(_source, id, expression);
            }
        }

        // struct/HFA 参数散在多个寄存器上。首寄存器仍是整颗值（<c>scale * 0.75f</c>
        // 的家在 v0）；后几个 lane 必须是 <c>load.compound_part</c>，否则
        // <c>a.y - b.y</c> 会被收成整颗相减。
        if (!parameter.ComponentValues.IsDefault)
        {
            var count = HfaValuePacking.HomogeneousCount(expression.Type, _resolvers.Abi);
            var element = HfaValuePacking.ElementType(
                expression.Type,
                _resolvers.Abi,
                evidence);
            // 9–16 字节的非 HFA 值类型占两个通用寄存器：第二个是 8 字节高位字 `load.register_lane(v, 1)`，
            // 字段折叠按偏移 8 拆回字段；不能也绑成整颗值。
            var twoRegisters = count <= 1
                && parameter.ComponentValues.Length == 2
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(_resolvers.Abi?.TryClassifyValueTypeReturn(expression.Type));
            for (var index = 0; index < parameter.ComponentValues.Length; index++)
            {
                var component = parameter.ComponentValues[index];
                _knownValues[Representative(component)] = index > 0 && index < count
                    ? HfaValuePacking.CompoundPart(expression, index, element, evidence)
                    : count <= 1 && index == 1 && SecondRegister(expression, evidence) is { } second
                        ? second
                        : twoRegisters && index == 1
                            ? RegisterLanes.LoadLane(expression, 1, evidence)
                            : expression;
            }
        }

        // 方法体里的形参按值用（<c>out Hit x</c> 的 <c>x</c> 是 Hit），签名仍要保留
        // byref，否则外壳写成值形参，源码里的 <c>out</c> 就对不上。
        return TypeConstraintShape.Same(view, parameter.Type)
            ? expression
            : expression with { Type = parameter.Type };
    }

    /// <summary>
    /// 9–16 字节、不是 HFA 的结构体按值占 x(n):x(n+1) 两个通用寄存器（AAPCS64）。第二个寄存器装的是 [8, 16)：
    /// 那一段里只有一个从偏移 8 开始的字段（其余是填充）时，它就是那个字段（<c>ValueTuple&lt;引用, 枚举&gt;</c> 的 Item2）；
    /// 字段跨了两个寄存器（<c>Nullable&lt;Vector3&gt;</c> 的 value 从偏移 4 起）时，它是这颗值的第 1 条 8 字节 lane，不是整颗值。
    /// </summary>
    private SemanticExpression? SecondRegister(SemanticExpression parameter, EvidenceSet evidence)
    {
        if (parameter.Type is not TypeConstraint.ManagedValue { Type: var structure }
            || _resolvers.Fields is not { } fields)
        {
            return null;
        }

        if (fields.FindInstanceField(structure, 8, _source.Method.DeclaringType) is { } second
            && Enumerable.Range(9, 7).All(offset =>
                fields.FindInstanceField(structure, offset, _source.Method.DeclaringType) is not { } other || FieldKey.TokenCompatibleEquals(other.Key, second.Key)))
        {
            return new SemanticExpression.Field(second.Key, parameter, false, second.Type, evidence);
        }

        // 和别处的两寄存器值同一种写法（<see cref="RegisterLanes"/>）：按寄存器字读字段的那几趟（截成 32 位是偏移 8 的字段、
        // 右移 32 位是偏移 12 的）认的是它。以前这里另写成 8 字节的 load.compound_part，那几趟不认，`s.StartIndex + startIndex`
        // 留成 `(int)(load.compound_part(s, 1) + startIndex)`（Newtonsoft StringReferenceExtensions.IndexOf）。
        return RegisterLanes.LoadLane(parameter, 1, evidence);
    }

    /// <summary>
    /// C# 里 <c>out T x</c> 的 <c>x</c> 是被引用的那个变量，不是指针。语义层按变量本身的类型用它，调用点再靠
    /// <see cref="TypeConstraint.ManagedByRef"/> 补 <c>out</c>/<c>ref</c>。被引用的是引用类型（类、接口、数组、字符串）时
    /// 那个变量是一个引用：以前一律当值，<c>out object result</c> 成了 <c>val Object</c>，<c>str xzr, [x3]</c> 写的空引用
    /// 认不成 null，写出 <c>result = 0L</c>。判不出是不是值类型（类型形参、事实不足）时照旧当值。
    /// </summary>
    private TypeConstraint CSharpView(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedByRef { Type: { } key } byRef)
        {
            return type;
        }

        if (ByRefParameterAccessFolding.TryPrimitiveView(key, byRef.Evidence) is { } primitive)
        {
            return primitive;
        }

        return IsReferenceTypeKey(key)
            ? new TypeConstraint.ManagedReference(key, byRef.Evidence)
            : new TypeConstraint.ManagedValue(key, byRef.Evidence);
    }

    private bool IsReferenceTypeKey(TypeKey key) =>
        ManagedArrayType.IsArray(key)
        || _resolvers.Fields is IInstanceFieldLookup lookup
            && lookup.IsValueType(key, _source.Method.DeclaringType) is false;

    private void BindReceiver()
    {
        if (_methodModel.ReceiverValue is not { } receiverId)
        {
            return;
        }

        var evidence = _source.Values.TryGetValue(receiverId, out var value)
            ? value.Evidence
            : EvidenceSet.Empty;
        // 接收者的类型是宿主类型本身，不是它所在寄存器的宽度。之前取 SSA 值的整数类型，
        // 一旦 this 流进算术表达式就会渲染出 `8L + this` 这种编译不过的东西。
        // 共享实例的体就是泛型定义的体：键上的实参全是占位，占位不带位置（第几个形参认不出），接收者按定义自己的类型形参写，
        // 经它查到的字段类型才分得清 TKey / TValue。
        var declaring = (_resolvers.Fields as IRuntimeStructureFacts)?.OwnClassView(_source.Method.DeclaringType) ?? _source.Method.DeclaringType;
        var receiver = new SemanticExpression.Parameter(
            -1,
            "this",
            new TypeConstraint.ManagedReference(declaring, evidence),
            evidence);
        _knownValues[receiverId] = receiver;
        Analysis.Origins.OriginScope.BindEntry(_source, receiverId, receiver);
    }

    /// <summary>
    /// 隐藏的 <c>const MethodInfo* method</c> 不是 C# 形参，但 codegen 用它取
    /// <c>klass / rgctx_data</c>。绑成 <c>runtime.methodinfo</c> 之后，没对上字段的
    /// load 也不会把基址渲成 <c>default(object)</c>。
    /// </summary>
    private void BindRuntimeMethod()
    {
        if (_methodModel.RuntimeMethodValue is not { } methodId)
        {
            return;
        }

        var evidence = _source.Values.TryGetValue(methodId, out var value)
            ? value.Evidence
            : EvidenceSet.Empty;
        var id = Representative(methodId);
        if (_knownValues.ContainsKey(id))
        {
            return;
        }

        var type = new TypeKey("mscorlib", "System.Reflection", "MethodInfo");
        var runtimeMethod = new SemanticExpression.RuntimeIntrinsic(
            "runtime.methodinfo",
            [],
            new TypeConstraint.ManagedReference(type, evidence),
            evidence);
        _knownValues[id] = runtimeMethod;
        Analysis.Origins.OriginScope.BindEntry(_source, methodId, runtimeMethod);
    }

    /// <summary>
    /// 完整泛型共享的 <c>il2cppRetVal</c> 是调用方准备的字节缓冲，不是 MethodInfo。
    /// 绑出来之后，<c>memcpy</c> 的目的地才不会被标成 <c>runtime.methodinfo</c>。
    /// </summary>
    private void BindSharedGenericReturn()
    {
        if (_methodModel.SharedGenericReturnValue is not { } returnId)
        {
            return;
        }

        var evidence = _source.Values.TryGetValue(returnId, out var value)
            ? value.Evidence
            : EvidenceSet.Empty;
        var id = Representative(returnId);
        if (_knownValues.ContainsKey(id))
        {
            return;
        }

        _knownValues[id] = new SemanticExpression.RuntimeIntrinsic(
            "runtime.shared_return",
            [],
            new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
            evidence);
    }

    /// <summary>
    /// 本方法的 AAPCS64 sret 槽是入口 <c>x8</c>。绑成返回类型的局部之后，
    /// <c>store.unknown(v, x8, off)</c> 才是往返回值上写，<c>ret</c> 时 x8 里
    /// 的 Count / 草稿不再被当成 <c>load.compound</c> 的基址。
    /// </summary>
    private void BindStructureReturn()
    {
        if (_methodModel.StructureReturnValue is not { } returnId)
        {
            return;
        }

        var evidence = _source.Values.TryGetValue(returnId, out var value)
            ? value.Evidence
            : EvidenceSet.Empty;
        var id = Representative(returnId);
        if (_knownValues.ContainsKey(id))
        {
            return;
        }

        _knownValues[id] = new SemanticExpression.Local(
            id.Id,
            null,
            _methodModel.ReturnType,
            evidence);
    }

    /// <summary>正在降层的块：多维数组分配要回头找同块里写进 dims 数组的几条 store。</summary>
    private SsaBlock? _currentBlock;

    private SemanticBlock LowerBlock(SsaBlock block)
    {
        _currentBlock = block;
        // 「这一格里存着某个 lane 一致的标量」沿控制流成立，不是沿块号：块按编号降层，上一块写进去的可能是另一条互斥分支上的值
        // （Car.FixedUpdate：一条路 `this.rocketBleedRefSpeed = magnitude`，另一条路读同一字段，读到的成了那颗 magnitude，
        // `Mathf.Max(rocketBleedRefSpeed, 1f)` 写成 `Mathf.Max(0f, 1f)`）。只接各前驱出口时都一样的事实：前驱都已降层、都是正常边，
        // 同一格在每条路上都还是同一颗值（PsoTracer.OnGUI：溅出的那次写支配着隔了几次分支的读回）。
        _slotBroadcasts.Clear();
        foreach (var (key, value) in AgreedPredecessorBroadcasts(block))
        {
            _slotBroadcasts[key] = value;
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        var exceptionTargets = ExceptionTargets(block);
        var throwIndex = exceptionTargets.IsEmpty ? -1 : ThrowSiteIndex(block);
        var sunk = exceptionTargets.IsEmpty;
        for (var index = 0; index < block.Operations.Length; index++)
        {
            var operation = block.Operations[index];
            if (operation.Opcode == MachineOpcode.Phi)
            {
                continue;
            }

            // 异常边上的 φ 拷贝落在抛出点之前。若某条异常 φ 拷贝写的目标代表恰是抛出点自身的输入，
            // 或在正常路径后继中依然活跃（例如重试循环 / 合并后寄存器冲突），必须先暂存旧值：
            // 抛出点读暂存值，正常返回后再恢复，绝不静默覆写调用实参或正常路径活变量！
            if (index == throwIndex)
            {
                var savedCollisions = SaveExceptionPhiCollisions(block, exceptionTargets, throwIndex, operation, statements);
                SinkExceptionPhiCopies(block, exceptionTargets, statements, operation);
                sunk = true;

                List<(SsaValueId Rep, SemanticExpression? Previous)>? overridden = null;
                if (savedCollisions is { Count: > 0 })
                {
                    overridden = new List<(SsaValueId, SemanticExpression?)>(savedCollisions.Count);
                    foreach (var (rep, temp, _) in savedCollisions)
                    {
                        overridden.Add((rep, _knownValues.GetValueOrDefault(rep)));
                        _knownValues[rep] = temp;
                    }
                }

                LowerOperation(block, operation, statements);

                if (overridden is not null)
                {
                    foreach (var (rep, prev) in overridden)
                    {
                        if (prev is null)
                        {
                            _knownValues.Remove(rep);
                        }
                        else
                        {
                            _knownValues[rep] = prev;
                        }
                    }

                    foreach (var (_, temp, restoreTarget) in savedCollisions!)
                    {
                        if (restoreTarget is not null)
                        {
                            statements.Add(new SemanticStatement.Assign(restoreTarget, temp, operation.Evidence));
                        }
                    }
                }

                continue;
            }

            LowerOperation(block, operation, statements);
        }

        // 没有可下沉的落脚点（块里没有操作，或只剩 φ）。这种块本来就抛不出来，但 φ 输入不能
        // 凭空丢掉，照旧在块末补齐。
        if (!sunk)
        {
            SinkExceptionPhiCopies(block, exceptionTargets, statements, throwSite: null);
        }

        if (!HasTerminator(statements))
        {
            var successors = SuccessorTargets(block);
            if (successors.Length == 1)
            {
                statements.Add(new SemanticStatement.Branch(
                    RedirectTarget(block.Id, successors[0]).Id,
                    EdgeEvidence(block)));
            }
            else if (successors.Length > 1)
            {
                statements.Add(new SemanticStatement.IndirectBranch(
                    new SemanticExpression.Unknown(
                        "无显式终结符的 SSA 块存在多个后继",
                        null,
                        new TypeConstraint.NativePointer(
                            null,
                            MemoryRegion.UnknownHeap,
                            EdgeEvidence(block)),
                        EdgeEvidence(block)),
                    EdgeEvidence(block)));
            }
            else if (EndsInProvenNoReturnCall(block))
            {
                // 块以一个已证不返回的调用收尾：这里不是"漏了终结符"，而是控制流
                // 到此为止。写成显式的抛出，既不伪造 return，也让方法只剩真正的出口。
                statements.Add(SyntheticNoreturn.CreateTerminator(block.Id.Id, EdgeEvidence(block)));
            }
        }

        _exitBroadcasts[block.Id] = new Dictionary<(string Base, long Offset), SlotBroadcastEntry>(_slotBroadcasts);
        return new SemanticBlock(
            block.Id.Id,
            statements.ToImmutable(),
            block.Edges
                .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception
                    && edge.Target.HasValue)
                // 异常边不再走 φ 边块重定向：它的拷贝已经下沉到抛出点之前，边直接指向真落地点，
                // 落地点因此保持原样（多为一条跳往公共处理器的蹦床），折叠与 try 合并才做得成。
                .Select(edge => RedirectTarget(block.Id, edge.Target!.Value).Id)
                .Distinct()
                .Order()
                .ToImmutableArray());
    }

    private static bool EndsInProvenNoReturnCall(SsaBlock block) =>
        block.Operations.LastOrDefault() is { } last
        && last.Attributes?.TryGetValue("noreturn", out var flag) == true
        && string.Equals(flag, "true", StringComparison.Ordinal);

    private static bool HasTerminator(
        ImmutableArray<SemanticStatement>.Builder statements) =>
        statements.Count > 0
        && statements[^1] is SemanticStatement.Return
            or SemanticStatement.Throw
            or SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch;

    private static ImmutableArray<BlockId> SuccessorTargets(SsaBlock block) =>
        (!block.Edges.IsDefault
            ? block.Edges
                .Where(edge =>
                    edge.Target is not null
                    && edge.Kind != ControlFlowEdgeKind.Exception)
                .Select(edge => edge.Target!.Value)
            : block.Successors)
        .Distinct()
        .OrderBy(target => target.Id)
        .ToImmutableArray();

    private List<(SsaValueId Rep, SemanticExpression.Local Temp, SemanticExpression? RestoreTarget)>? SaveExceptionPhiCollisions(
        SsaBlock block,
        ImmutableArray<BlockId> exceptionTargets,
        int throwIndex,
        SsaOperation throwSite,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var clobberedByCall = throwSite.Outputs.ToHashSet();
        var writtenReps = new HashSet<SsaValueId>();
        foreach (var target in exceptionTargets)
        {
            if (!_phiCopies.TryGetValue((block.Id, target), out var copies))
            {
                continue;
            }

            foreach (var copy in copies)
            {
                if (clobberedByCall.Contains(copy.Source))
                {
                    continue;
                }

                var srcRep = Representative(copy.Source);
                var tgtRep = Representative(copy.Target);
                if (srcRep != tgtRep)
                {
                    writtenReps.Add(tgtRep);
                }
            }
        }

        if (writtenReps.Count == 0)
        {
            return null;
        }

        var inputReps = throwSite.Inputs.Select(Representative).ToHashSet();
        var outputReps = throwSite.Outputs.Select(Representative).ToHashSet();
        var liveIn = Liveness().LiveIn;
        var normalLiveReps = new HashSet<SsaValueId>();
        foreach (var succ in SuccessorTargets(block))
        {
            if (liveIn.TryGetValue(succ, out var live))
            {
                foreach (var value in live)
                {
                    normalLiveReps.Add(Representative(value));
                }
            }

            // 沿正常边 (block -> succ) 流入 succ 中 φ 的值在 block 正常出口依然活跃，
            // 即使它不在 liveIn[succ] 中（φ 实参属于边活跃），也必须免于被异常 φ 拷贝静默踩掉！
            if (_source.Blocks.TryGetValue(succ, out var succBlock))
            {
                foreach (var op in succBlock.Operations)
                {
                    if (op.Opcode != MachineOpcode.Phi)
                    {
                        break;
                    }

                    foreach (var phiInput in op.PhiInputs)
                    {
                        if (phiInput.Predecessor == block.Id)
                        {
                            normalLiveReps.Add(Representative(phiInput.Value));
                        }
                    }
                }
            }
        }

        // 本块在 throwIndex 之后的操作（如无正常后继块里的 `return x;`）读到的值，
        // 若未被 throwSite 自身或中间操作重新定义，在正常返回后依然需要保留原值！
        var definedAfterThrow = new HashSet<SsaValueId>(outputReps);
        for (var afterIndex = throwIndex + 1; afterIndex < block.Operations.Length; afterIndex++)
        {
            var afterOp = block.Operations[afterIndex];
            foreach (var input in afterOp.Inputs)
            {
                var rep = Representative(input);
                if (!definedAfterThrow.Contains(rep))
                {
                    normalLiveReps.Add(rep);
                }
            }

            foreach (var output in afterOp.Outputs)
            {
                definedAfterThrow.Add(Representative(output));
            }
        }

        List<(SsaValueId, SemanticExpression.Local, SemanticExpression?)>? saved = null;
        foreach (var rep in writtenReps)
        {
            var usedByThrowSite = inputReps.Contains(rep);
            var liveOnNormal = normalLiveReps.Contains(rep) && !outputReps.Contains(rep);
            if (!usedByThrowSite && !liveOnNormal)
            {
                continue;
            }

            var current = Value(rep);
            var tempId = _nextSyntheticLocal++;
            var temp = new SemanticExpression.Local(tempId, $"exc_save_{tempId}", current.Type, throwSite.Evidence);
            statements.Add(new SemanticStatement.Assign(temp, current, throwSite.Evidence));
            // 只有可赋值的局部或普通形参才能作为恢复左值，绝不发射 `this = exc_save` 或 `0 = exc_save`。
            var restoreTarget = liveOnNormal && IsAssignableExceptionRestoreTarget(current) ? current : null;
            (saved ??= []).Add((rep, temp, restoreTarget));
        }

        return saved;
    }

    private static bool IsAssignableExceptionRestoreTarget(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Parameter { Index: >= 0 };

    private void SinkExceptionPhiCopies(
        SsaBlock block,
        ImmutableArray<BlockId> exceptionTargets,
        ImmutableArray<SemanticStatement>.Builder statements,
        SsaOperation? throwSite)
    {
        if (exceptionTargets.Length <= 1)
        {
            foreach (var target in exceptionTargets)
            {
                EmitPhiCopies(block.Id, target, statements, throwSite);
            }

            return;
        }

        // 多异常目标同时下沉时合并成同一批并行 φ 拷贝统一串行化，防止先发射的目标覆盖后一个目标要读的源！
        var combined = ImmutableArray.CreateBuilder<PhiEdgeCopy>();
        var seenPairs = new HashSet<(SsaValueId SourceRep, SsaValueId TargetRep)>();
        foreach (var target in exceptionTargets)
        {
            if (!_phiCopies.TryGetValue((block.Id, target), out var targetCopies))
            {
                continue;
            }

            foreach (var copy in targetCopies)
            {
                var pair = (Representative(copy.Source), Representative(copy.Target));
                if (pair.Item1 != pair.Item2 && seenPairs.Add(pair))
                {
                    combined.Add(copy);
                }
            }
        }

        EmitPhiCopyList(combined.ToImmutable(), statements, throwSite);
    }

    /// <summary>
    /// 本块的抛出点在操作序列里的下标：最后一次调用。异常边只连给以调用收尾的块
    /// （见 <c>ControlFlowGraphBuilder.ExceptionEdges</c>），所以正常情况下必有一次调用；
    /// 万一没有，退回末条操作，宁可保守也不把拷贝落到调用之后。
    /// </summary>
    private static int ThrowSiteIndex(SsaBlock block)
    {
        for (var index = block.Operations.Length - 1; index >= 0; index--)
        {
            if (block.Operations[index].Opcode is MachineOpcode.Call
                or MachineOpcode.TailCall)
            {
                return index;
            }
        }

        return block.Operations.Length - 1;
    }

    /// <summary>本块抛出时可能到达的落地点，按块号定序好让下沉的拷贝顺序稳定。</summary>
    private ImmutableArray<BlockId> ExceptionTargets(SsaBlock block) =>
        block.Edges.IsDefaultOrEmpty
            ? []
            : [.. block.Edges
                .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception
                    && edge.Target.HasValue)
                .Select(edge => edge.Target!.Value)
                .Distinct()
                .OrderBy(target => target.Id)];

    /// <summary>
    /// 跳转表的边同样会带 φ 拷贝：MiniJSON 的 <c>case ':'</c> 直接跳进共用的返回块，返回值的 φ 在这条边上是 COLON（5）。
    /// 降层给这条边建了边块，可 <c>br</c> 的后继只登记在跳转表里、语句里没有，别的边经 <see cref="RedirectTarget"/> 改指边块，
    /// 这里不跟着改的话结构化按表直接跳进汇合块，边块上的拷贝整段丢掉（这一臂返回的成了汇合值的初值 0）。
    /// 把这张表里有边块的目标改成那个边块；表按 <c>br</c> 指令地址登记，证据里认不出唯一一张表时不动。
    /// </summary>
    private void RedirectJumpTableEdges(BlockId source, EvidenceSet evidence)
    {
        if (_jumpTables is null)
        {
            return;
        }

        var remap = _phiEdgeBlocks
            .Where(edge => edge.Key.Source == source)
            .ToDictionary(edge => edge.Key.Target.Id, edge => edge.Value);
        var addresses = evidence.Items
            .Select(item => item.AddressStart)
            .OfType<ulong>()
            .Where(address => _jumpTables.TryGet(address, out _))
            .Distinct()
            .ToArray();
        if (remap.Count > 0 && addresses is [var address])
        {
            _jumpTables.RemapCases(address, remap);
        }
    }

    private BlockId RedirectTarget(BlockId source, BlockId target) =>
        _phiEdgeBlocks.TryGetValue((source, target), out var edgeBlock)
            ? new BlockId(edgeBlock)
            : target;

    private static EvidenceSet EdgeEvidence(SsaBlock block) =>
        block.Operations.LastOrDefault()?.Evidence ?? EvidenceSet.Empty;

    private Dictionary<
        (BlockId Source, BlockId Target),
        ImmutableArray<PhiEdgeCopy>> BuildPhiCopies(SsaMethod source)
    {
        var result = new Dictionary<
            (BlockId Source, BlockId Target),
            List<PhiEdgeCopy>>();
        foreach (var block in source.Blocks.Values)
        {
            foreach (var operation in block.Operations.Where(operation =>
                         operation.Opcode == MachineOpcode.Phi
                         && operation.Outputs.Length == 1))
            {
                foreach (var input in operation.PhiInputs)
                {
                    var edge = (input.Predecessor, block.Id);
                    if (!result.TryGetValue(edge, out var copies))
                    {
                        copies = [];
                        result[edge] = copies;
                    }

                    copies.Add(new PhiEdgeCopy(
                        operation.Outputs[0],
                        input.Value,
                        _nextSyntheticLocal++,
                        operation.Evidence));
                }
            }
        }

        return result.ToDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableArray());
    }

    private void EmitPhiCopies(
        BlockId sourceBlock,
        BlockId targetBlock,
        ImmutableArray<SemanticStatement>.Builder statements,
        SsaOperation? throwSite = null)
    {
        if (!_phiCopies.TryGetValue((sourceBlock, targetBlock), out var copies))
        {
            return;
        }

        EmitPhiCopyList(copies, statements, throwSite);
    }

    private void EmitPhiCopyList(
        ImmutableArray<PhiEdgeCopy> copies,
        ImmutableArray<SemanticStatement>.Builder statements,
        SsaOperation? throwSite = null)
    {
        // 已经合并成同一个变量的拷贝写出来就是 `x = x`。
        copies = copies
            .Where(copy => Representative(copy.Source) != Representative(copy.Target))
            .ToImmutableArray();

        // 源就是抛出那次调用自己的输出时，这个值在异常路径上并不存在：调用抛了就没有返回值，
        // Itanium ABI 下落地点入口的 x0/x1 是异常指针与选择子，其余 caller-saved 被破坏。
        // 不能把它写成 Unknown 再流进后续语句——那是凭空造值，每个会抛的调用都会污染整库。
        if (throwSite is not null)
        {
            var clobbered = throwSite.Outputs.ToHashSet();
            copies = copies
                .Where(copy => !clobbered.Contains(copy.Source))
                .ToImmutableArray();
        }

        if (copies.Length == 0)
        {
            return;
        }

        // φ 是并行赋值：所有读发生在所有写之前，所以一般要经临时量。但只有某个目标同时
        // 又是另一条拷贝的源时，顺序才真的有影响；这条边上不冲突时直接写目标，省掉一半语句。
        // 按合并之后的变量比：两个不同的 SSA 值合并进同一个变量时，写一个就是改了另一个。
        var sources = copies.Select(copy => Representative(copy.Source)).ToHashSet();
        if (!copies.Any(copy => sources.Contains(Representative(copy.Target))))
        {
            foreach (var copy in copies)
            {
                var direct = Value(copy.Source);
                // φ 边上的搬运也把"lane 一致"事实带过去：目标局部之后会被读 lane，
                // 事实不跟着走就查不到（合成临时量同理，见下）。
                var directTarget = ValueWithType(copy.Target, direct.Type);
                if (directTarget is SemanticExpression.Local directLocal)
                {
                    RecordLocalBroadcast(directLocal.Id, direct);
                }

                statements.Add(new SemanticStatement.Assign(
                    directTarget,
                    (CarriesVectorElsewhere(copy) ? null : LeadingHfaElement(directTarget, direct)) ?? direct,
                    copy.Evidence) { IsPhiTransfer = true });
            }

            return;
        }

        var temporaries = new List<(PhiEdgeCopy Copy, SemanticExpression.Local Temp)>();
        foreach (var copy in copies)
        {
            var source = Value(copy.Source);
            var temporary = new SemanticExpression.Local(
                copy.TemporaryId,
                $"phi_tmp_{copy.TemporaryId}",
                source.Type,
                copy.Evidence);
            RecordLocalBroadcast(copy.TemporaryId, source);
            statements.Add(new SemanticStatement.Assign(
                temporary,
                source,
                copy.Evidence) { IsPhiTransfer = true });
            temporaries.Add((copy, temporary));
        }

        foreach (var (copy, temporary) in temporaries)
        {
            // φ 目标的类型必须能容下流进来的值。SSA 值只带寄存器宽度，若某条边送进来的
            // 是托管引用（例如 this），仍按 long 声明目标就会写出编译不过的赋值。
            var phiTarget = ValueWithType(copy.Target, temporary.Type);
            statements.Add(new SemanticStatement.Assign(
                phiTarget,
                (CarriesVectorElsewhere(copy) ? null : LeadingHfaElement(phiTarget, temporary)) ?? temporary,
                copy.Evidence) { IsPhiTransfer = true });
        }
    }

    /// <summary>
    /// φ 边上把一颗整颗 HFA 值（降层约定：首个 lane 的寄存器代表整颗值，v0 定成 Vector3）搬进按元素宽定成浮点的 φ 变量：
    /// 这个变量是 v0 寄存器，别的路上它只装一个分量。寄存器层面搬过去的只有 v0 = 第 0 个元素，其余元素在 v1..v3 自己的 φ 里。
    /// 写成第 0 个元素；不然后面的打包趟按整值的那一侧把整张 φ 网改成 Vector3，标量那几处（<c>x / v0</c>、<c>(float)i</c>）
    /// 跟着成了 <c>float / Vector3</c>、<c>new Vector3(i, 0, 0)</c>（g3 WaveformGenerator.Generate）。
    /// </summary>
    private SemanticExpression? LeadingHfaElement(SemanticExpression target, SemanticExpression value)
    {
        if (target is not SemanticExpression.Local { Type: TypeConstraint.Float { Width: var scalarBits } }
            || value.Type is not TypeConstraint.ManagedValue { Type: var owner } managed
            || _resolvers.Abi?.TryClassifyValueTypeReturn(managed) is not { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var kind }
            || (kind == Disassembly.Aapcs64TypeKind.Float64 ? 64 : 32) != scalarBits
            || _resolvers.Fields is not IInstanceFieldLookup fields)
        {
            return null;
        }

        return InstanceOffsetFields.Resolve(owner, 0, value, fields, null, value.Evidence) is { Type: TypeConstraint.Float { Width: var first } } field
               && first == scalarBits
            ? field
            : null;
    }

    private Dictionary<SsaValueId, SsaOperation>? _phisByOutput;

    /// <summary>
    /// 这个 φ 变量按指令装的就不只一个分量，整颗 HFA 不能只搬第 0 个元素（φ 网的类型——标量 float——是推断出来的，寄存器宽度和读法按指令）：
    /// 另一条入边是比一个元素宽、又不是整条寄存器默认宽度的值（<c>fadd v3.2s</c> 定义的 64 位），或整条 q 宽的浮点运算（<c>.4s</c>）；
    /// 或者 φ 的结果（顺着后面的 φ）被按多条 lane 读（<see cref="ReadAsVector"/>）。调用结果、φ、q 读的宽度是寄存器默认宽度，说明不了什么。
    /// g2 RopeVisual.UpdateRope 的位置 x、y 用 `.2s` 一起算，只搬 x 之后两条 lane 成了 x + y；sa VehicleDamage.DamageApplication 的
    /// 二维差向量只剩 `.x`，`.y` 读成了 `vector2_2.x.y`。
    /// </summary>
    /// <remarks>
    /// 只看这颗 φ 自己的入边。11-20 试过按相等网的来源看：DOTween PathPlugin.SetOrientation 的 <c>x4 /= localScale.x; y4 /= localScale.y</c>
    /// 成了 <c>vector3_6 = x4 / localScale</c>（y 分量丢了），撤回。
    /// </remarks>
    private bool CarriesVectorElsewhere(PhiEdgeCopy copy)
    {
        _phisByOutput ??= _source.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation => operation.Opcode == MachineOpcode.Phi && operation.Outputs.Length == 1)
            .GroupBy(operation => operation.Outputs[0])
            .ToDictionary(group => group.Key, group => group.First());
        if (!_phisByOutput.TryGetValue(copy.Target, out var phi))
        {
            return false;
        }

        var element = Value(copy.Source).Type is TypeConstraint.ManagedValue managed
            && _resolvers.Abi?.TryClassifyValueTypeReturn(managed) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var kind }
                ? kind == Disassembly.Aapcs64TypeKind.Float64 ? 64 : 32
                : 0;
        return element > 0
            && (phi.PhiInputs.Any(input => input.Value != copy.Source
                    && _source.Values.TryGetValue(input.Value, out var other)
                    && (other.Width > element && other.Width < 128
                        || other.Width == 128
                            && Definition(input.Value) is { Opcode: MachineOpcode.FloatAdd or MachineOpcode.FloatSubtract or MachineOpcode.FloatNegate or MachineOpcode.FloatMultiply or MachineOpcode.FloatDivide }))
                || ReadAsVector(copy.Target, element, []));
    }

    /// <summary>
    /// 这颗向量寄存器值被按多条 lane 读：直接用处的操作数里它以多 lane 的排列（<c>v3.2s</c>、<c>.4s</c>、<c>.16b</c> 整寄存器搬）、
    /// 第 1 条以后的元素（<c>v3.s[1]</c>）或宽于一个元素的标量视图（元素是 float 时的 <c>d3</c>，<c>q3</c>）出现；流进别的 φ 就看那个 φ 的用处。
    /// </summary>
    private bool ReadAsVector(SsaValueId value, int element, HashSet<SsaValueId> seen)
    {
        if (!seen.Add(value)
            || !_source.Values.TryGetValue(value, out var held)
            || held.Variable is not ['v', .. var digits]
            || !int.TryParse(digits, out var number))
        {
            return false;
        }

        var views = new System.Text.RegularExpressions.Regex(
            $@"\b(?:v{number}\.(\d+)[bhsd](?!\w)|v{number}\.[bhsd]\[(\d+)\]|([dq]){number}(?!\w))");
        foreach (var consumer in ConsumersOf(value) ?? [])
        {
            if (consumer.Opcode == MachineOpcode.Phi)
            {
                if (consumer.Outputs.Length == 1 && ReadAsVector(consumer.Outputs[0], element, seen))
                {
                    return true;
                }

                continue;
            }

            if (consumer.Attributes?.GetValueOrDefault("operand-text") is not { } text)
            {
                continue;
            }

            foreach (System.Text.RegularExpressions.Match view in views.Matches(text))
            {
                if (view.Groups[1].Success && SafeNumerics.TryParseAsciiInt32(view.Groups[1].Value, out var lanes) && lanes >= 2
                    || view.Groups[2].Success && SafeNumerics.TryParseAsciiInt32(view.Groups[2].Value, out var elemIdx) && elemIdx >= 1
                    || view.Groups[3].Success && (view.Groups[3].Value == "q" || element == 32))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private sealed record PhiEdgeCopy(
        SsaValueId Target,
        SsaValueId Source,
        int TemporaryId,
        EvidenceSet Evidence);

    private void LowerOperation(
        SsaBlock block,
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        switch (operation.Opcode)
        {
            case MachineOpcode.Nop:
            case MachineOpcode.Opaque when operation.Attributes?.ContainsKey("memory.fence") == true:
                if (operation.Attributes?.TryGetValue("memory.fence", out var fenceKind) == true)
                {
                    if (fenceKind == "clrex")
                    {
                        // clrex 仅清除本地独占监视器（ARMv8 LL/SC 失败路径），并非 Thread.MemoryBarrier()。
                        return;
                    }

                    var operandText = operation.Attributes.GetValueOrDefault("operand-text") ?? string.Empty;
                    var kind = fenceKind switch
                    {
                        "acquire" => MemoryFenceKind.Acquire,
                        "release" => MemoryFenceKind.Release,
                        _ when operandText.Contains("ishld", StringComparison.OrdinalIgnoreCase)
                            || operandText.Contains("ld", StringComparison.OrdinalIgnoreCase) => MemoryFenceKind.Acquire,
                        _ when operandText.Contains("ishst", StringComparison.OrdinalIgnoreCase)
                            || operandText.Contains("st", StringComparison.OrdinalIgnoreCase) => MemoryFenceKind.Release,
                        _ => MemoryFenceKind.Full
                    };
                    statements.Add(new SemanticStatement.MemoryFence(kind, operation.Evidence));
                }

                return;
            case MachineOpcode.Return:
                statements.Add(new SemanticStatement.Return(
                    ReturnValue(operation),
                    operation.Evidence));
                return;
            case MachineOpcode.Branch:
                LowerBranch(block, operation, statements);
                return;
            case MachineOpcode.ConditionalBranch:
                LowerConditionalBranch(block, operation, statements);
                return;
            case MachineOpcode.IndirectBranch:
                // 低位掩码等已证明索引域的表没有独立守卫。直接保留读表时的 SSA 索引，避免将跳转地址当作选择子。
                if (_jumpTables is not null && _jumpTables.TryGet(operation.Address, out var table)
                    && table.BoundedIndexLoad is { } loadAddress
                    && block.Operations.FirstOrDefault(op => op.Address == loadAddress && op.Opcode == MachineOpcode.Load)
                        is { Inputs: [_, var index] } load)
                {
                    var selector = Value(index);
                    var label = new SemanticExpression.Constant(0, new TypeConstraint.Integer(
                        32, Signedness.Signed, load.Evidence), load.Evidence);
                    _jumpTables.Add(table with { SparseLabel = label });
                    statements.Add(new SemanticStatement.IndirectBranch(selector, operation.Evidence));
                    RedirectJumpTableEdges(block.Id, operation.Evidence);
                    return;
                }

                var targetIndex = operation.Attributes?.TryGetValue(
                    "target-input-index",
                    out var targetIndexText) == true
                    && int.TryParse(
                        targetIndexText,
                        NumberStyles.None,
                        CultureInfo.InvariantCulture,
                        out var parsedTargetIndex)
                        ? parsedTargetIndex
                        : -1;
                statements.Add(new SemanticStatement.IndirectBranch(
                    targetIndex >= 0 && targetIndex < operation.Inputs.Length
                        ? Value(operation.Inputs[targetIndex])
                        : Unknown(operation, "间接分支缺少目标值"),
                    operation.Evidence));
                RedirectJumpTableEdges(block.Id, operation.Evidence);
                return;
            case MachineOpcode.Load when operation.Outputs.Length > 1:
                if (TryEmitWritebackScalarLoad(operation, statements)
                    || TryEmitWritebackPairLoad(operation, statements))
                {
                    return;
                }

                EmitCompoundLoad(operation, statements);
                return;
            case MachineOpcode.Store:
                LowerStore(operation, statements);
                EmitStoreWriteBack(operation, statements);
                return;
            case MachineOpcode.Call:
            case MachineOpcode.TailCall:
                LowerCall(operation, statements);
                // 被调方可能改写对象字段；若本次调用带栈派生指针或栈地址已逃逸，则栈槽事实也必须一并作废。
                ForgetHeapBroadcasts(operation);
                return;
        }

        var expression = LowerExpression(operation);
        EmitResult(operation, expression, statements, MustEvaluate(operation.Opcode));
    }

    private void EmitCompoundLoad(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var quadPair = IsQuadRegisterPair(operation);

        // ldp/ldnp 取值类型元素：地址仍是 arr + i * element_size，只是一次
        // 搬两档寄存器。先收成 arr[i]，再按 compound_part 拆 lane；整段
        // 走 load.compound(地址) 的话数组和下标都会丢。
        if (TryLowerArrayElementViaScaledProduct(operation, out var element)
            || TryLowerArrayElementViaAddress(operation, out element))
        {
            var elementToken = new SemanticExpression.Local(
                _nextSyntheticLocal++,
                "load_result",
                element.Type,
                operation.Evidence);
            statements.Add(new SemanticStatement.Assign(
                elementToken,
                element,
                operation.Evidence));
            // 从帧槽/地址读回来的整颗：当初存进去的是"每条 lane 同值"的标量时事实跟着回来。
            NoteSlotReload(operation, elementToken);
            if (quadPair)
            {
                EmitQuadLanes(operation, elementToken, 0, statements);
                return;
            }

            EmitCompoundParts(operation, elementToken, statements);
            return;
        }

        // ldp q0, q1, [x, #off]：两个各 16 字节、彼此独立的 lane，等价于 ldr q0, [x, #off];
        // ldr q1, [x, #off+16]。按 compound_part 拆会被当成 HFA 的 4 字节分量 / 按布局序的
        // 第 0、1 个字段——而 q lane 盖住的是两个 8 字节字段，那种拆法直接给出错字段。
        if (quadPair && TryQuadPairAddress(operation, out var address, out var displacement))
        {
            EmitQuadLanes(operation, address, displacement, statements);
            return;
        }

        var tokenType = new TypeConstraint.ManagedReference(null, operation.Evidence);
        var token = new SemanticExpression.Local(
            _nextSyntheticLocal++,
            "load_result",
            tokenType,
            operation.Evidence);
        // 令牌按指令本身的总宽记访问宽度：ldp x 两路是 16 字节，ldp w / ldp s 是 8。
        statements.Add(new SemanticStatement.Assign(
            token,
            new SemanticExpression.RuntimeIntrinsic(
                "load.compound",
                Inputs(operation),
                tokenType,
                operation.Evidence)
            {
                AccessWidth = AccessSize(operation)
            },
            operation.Evidence));
        EmitCompoundParts(operation, token, statements);
    }

    /// <summary>两个输出、总宽 32 字节、非写回的成对 load：<c>ldp qN, qM</c>。</summary>
    private static bool IsQuadRegisterPair(SsaOperation operation) =>
        operation.Outputs.Length == 2
        && operation.Attributes is { } attributes
        && attributes.GetValueOrDefault("pair") == "true"
        && attributes.GetValueOrDefault("writeback") != "true"
        && TryAttributeInt(operation, "size", out var size)
        && size == 32;

    private bool TryQuadPairAddress(
        SsaOperation operation,
        out SemanticExpression address,
        out long displacement)
    {
        address = null!;
        displacement = 0;
        if (!TryAttributeInt(operation, "addressInput", out var addressInput)
            || addressInput < 0
            || addressInput >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var attributeDisplacement))
        {
            return false;
        }

        address = Value(operation.Inputs[addressInput]);
        displacement = attributeDisplacement;
        return true;
    }

    /// <summary>
    /// 把一对 q 寄存器各自发成 <c>load.compound(base, off)</c> / <c>load.compound(base, off + 16)</c>。
    /// <paramref name="source"/> 可以是地址，也可以是已经收成的整颗元素值（那时按值内偏移读）。
    /// </summary>
    private void EmitQuadLanes(
        SsaOperation operation,
        SemanticExpression source,
        long displacement,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        for (var index = 0; index < operation.Outputs.Length; index++)
        {
            var type = _source.Values.TryGetValue(operation.Outputs[index], out var output)
                ? output.Type
                : new TypeConstraint.Unknown(operation.Evidence);
            statements.Add(new SemanticStatement.Assign(
                ValueWithType(operation.Outputs[index], type),
                new SemanticExpression.RuntimeIntrinsic(
                    "load.compound",
                    [
                        source,
                        new SemanticExpression.Constant(
                            displacement + 16L * index,
                            new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
                            operation.Evidence)
                    ],
                    type,
                    operation.Evidence)
                {
                    AccessWidth = 16
                },
                operation.Evidence));
        }
    }

    private void EmitCompoundParts(
        SsaOperation operation,
        SemanticExpression token,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        // 每个 lane 的字节数：`ldp s0, s1` 是 8 / 2 = 4。SSA 定型经寄存器复用会把别处的 Vector3 传到这枚 s 寄存器上，
        // 而 4 字节的 lane 装不下 12 字节的 HFA；按 lane 宽把它压回 float，后面的字段折叠才不会把 lane 0 当整颗。
        var laneBytes = operation.Outputs.Length > 0 ? AccessSize(operation) / operation.Outputs.Length : 0;
        for (var index = 0; index < operation.Outputs.Length; index++)
        {
            var type = _source.Values.TryGetValue(operation.Outputs[index], out var output)
                ? output.Type
                : new TypeConstraint.Unknown(operation.Evidence);
            // ldp w 的两路在 SSA 里是 32 位通用寄存器，类型却是 Unknown。
            // 不标成整数的话，槽转发会按 q 寄存器的 16 字节去对齐，第二路就撞上旁边那颗向量。
            if (type is TypeConstraint.Unknown
                && output is { Width: 32, Variable: { Length: >= 2 } name }
                && name[0] is 'x' or 'w'
                && char.IsDigit(name[1]))
            {
                type = new TypeConstraint.Integer(32, Signedness.Unknown, operation.Evidence);
            }

            // 目标局部经 φ 合并 / 元数据推断可能已带着别处的 Vector3；按 lane 宽压回。
            // （没定型的 lane 保持 Unknown：整体把 s 寄存器 lane 定成 float 会打乱 HFA 字段整颗写回的打包。）
            var target = ValueWithType(operation.Outputs[index], type);
            if (laneBytes > 0
                && target is SemanticExpression.Local { Type: TypeConstraint.ManagedValue managed } lane
                && _resolvers.Abi?.Classify(managed) is { } layout
                && layout.Size > laneBytes)
            {
                target = lane with
                {
                    Type = layout.IsHomogeneousFloatingAggregate && laneBytes is 4 or 8
                        ? new TypeConstraint.Float(laneBytes * 8, operation.Evidence)
                        : new TypeConstraint.Unknown(operation.Evidence)
                };
                type = target.Type;
            }

            // 宽访存按 lane 铺开之前先问一句：这条链是不是**每条 lane 同值**（splat 链）？
            // 是的话第 k 条 lane 就是那个标量——不用造 `load.compound_part`，
            // 也不该把它的类型按 lane 宽压成 float（int 向量的 lane 不是 float）。
            // 判据与降层 lane 兜底分支共用 `TryBroadcastValue`（只看定义链 + mnemonic），
            // 与脚本、类型名、Unity 版本无关。
            statements.Add(new SemanticStatement.Assign(
                target,
                FoldLaneRead(token)
                    ?? new SemanticExpression.RuntimeIntrinsic(
                        LoadUnknownTrace.Name("EmitCompoundParts", "load.compound_part"),
                        [
                            token,
                            new SemanticExpression.Constant(
                                index,
                                new TypeConstraint.Integer(
                                    32,
                                    Signedness.Signed,
                                    operation.Evidence),
                                operation.Evidence)
                        ],
                        type,
                        operation.Evidence)
                    {
                        // lane 的宽度取自指令本身（ldp d8, d9 每条 8 字节）；类型还没定的 lane 也知道自己盖住哪几个字节。
                        AccessWidth = laneBytes > 0 ? laneBytes : 0
                    },
                operation.Evidence));
        }
    }

    /// <summary>
    /// 单值 writeback load（如 <c>ldr x21,[x20,#0x28]!</c>）在机器层有两个输出：加载的值
    /// 与更新后的基址。它没有 pair 属性，却因为多输出被并进 compound，白白跳过了字段解析——
    /// 产物里于是出现 <c>load.compound_part(load.compound(this,40),0)</c> 这种本该是
    /// <c>this._field</c> 的读。这里把值那半按普通 load 解析成字段/数组访问，把更新后的基址
    /// 表达成 <c>base+offset</c>（通常只被随后的 GC 写屏障用到，由
    /// <see cref="WritebackFolding"/> 删掉屏障后再走死局部清理）。
    /// </summary>
    private bool TryEmitWritebackScalarLoad(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        if (operation.Outputs.Length != 2
            || operation.Attributes is null
            || operation.Attributes.GetValueOrDefault("writeback") != "true"
            || operation.Attributes.GetValueOrDefault("pair") == "true")
        {
            return false;
        }

        // 输出顺序由 lift 固定：先目标寄存器（加载值），再 writeback 的基址寄存器。
        var valueOutput = operation.Outputs[0];
        var addressOutput = operation.Outputs[1];
        var valueType = _source.Values.TryGetValue(valueOutput, out var valueMachine)
            ? valueMachine.Type
            : OutputType(operation);
        statements.Add(new SemanticStatement.Assign(
            ValueWithType(valueOutput, valueType),
            WrapVectorSplat(operation, WithLoadExtension(operation, LowerLoad(operation))),
            operation.Evidence));

        EmitWritebackAddress(operation, addressOutput, statements);
        return true;
    }

    /// <summary>
    /// 写回 load 的第二个结果：更新后的基址，写成 <c>arm64.address_writeback(base, step)</c>（支持立即数与寄存器后变址步长）。
    /// </summary>
    private void EmitWritebackAddress(
        SsaOperation operation,
        SsaValueId addressOutput,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var addressIndex = operation.Attributes.TryGetValue("addressInput", out var addressText)
            && int.TryParse(
                addressText,
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out var parsedAddress)
                ? parsedAddress
                : -1;
        SemanticExpression stepExpression;
        if (operation.Attributes.TryGetValue("post-index-reg-input", out var regIndexText)
            && int.TryParse(regIndexText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var regIndex)
            && regIndex >= 0
            && regIndex < operation.Inputs.Length)
        {
            stepExpression = Value(operation.Inputs[regIndex]);
        }
        else
        {
            var offset = operation.Attributes.TryGetValue("writeback-offset", out var offsetText)
                && long.TryParse(
                    offsetText,
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out var parsedOffset)
                    ? parsedOffset
                    : 0;
            stepExpression = new SemanticExpression.Constant(
                offset,
                new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
                operation.Evidence);
        }

        // 回写的是更新后的基址，类型跟基址寄存器走；OutputType 是第一个输出（载入的值）的类型——
        // `ldr s1, [x9], #4` 那样载入浮点时会把地址定成 f32，HFA 打包随后把 x9 当成 float、把载入折成 x9 本身
        // （内联的 Mathf.Max(params float[]) 写成 `num4 = num; num = (long)(num + 4f)`，DecalShadow.WorldRadius）。
        var addressType = _source.Values.TryGetValue(addressOutput, out var addressMachine)
            ? addressMachine.Type
            : new TypeConstraint.Unknown(operation.Evidence);
        SemanticExpression addressExpression = addressIndex >= 0
            && addressIndex < operation.Inputs.Length
            ? new SemanticExpression.RuntimeIntrinsic(
                "arm64.address_writeback",
                [
                    Value(operation.Inputs[addressIndex]),
                    stepExpression
                ],
                addressType,
                operation.Evidence)
            : Unknown(operation, "writeback 基址缺少地址输入");
        statements.Add(new SemanticStatement.Assign(
            Value(addressOutput),
            addressExpression,
            operation.Evidence));
    }

    /// <summary>
    /// 写回的成对读（<c>ldp q1, q0, [x21], #0x20</c>：逐颗搬 32 字节的数组元素、游标后移）：三个输出是两路数据和更新后的基址。
    /// 按通用的 compound 路径拆，基址会被当成第 2 条 lane（<c>load.compound_part(load_result, 2)</c>），游标认不出来，读也解不成元素。
    /// 数据两路按不写回的成对读降层（后变址的位移是 0、前变址的已在 displacement 里，数据地址不变），基址与单值写回读一样单独给出。
    /// </summary>
    private bool TryEmitWritebackPairLoad(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        if (operation.Outputs.Length != 3
            || operation.Attributes is not { } attributes
            || attributes.GetValueOrDefault("writeback") != "true"
            || attributes.GetValueOrDefault("pair") != "true")
        {
            return false;
        }

        EmitCompoundLoad(
            operation with
            {
                Outputs = operation.Outputs.RemoveAt(2),
                Attributes = attributes.Remove("writeback")
            },
            statements);
        EmitWritebackAddress(operation, operation.Outputs[2], statements);
        return true;
    }

    private void EmitStoreWriteBack(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        if (operation.Outputs.Length == 0)
        {
            return;
        }

        var addressIndex = operation.Attributes?.TryGetValue(
            "addressInput",
            out var addressText) == true
            && int.TryParse(
                addressText,
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out var parsedAddress)
                ? parsedAddress
                : -1;
        SemanticExpression stepExpression;
        if (operation.Attributes?.TryGetValue("post-index-reg-input", out var regIndexText) == true
            && int.TryParse(regIndexText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var regIndex)
            && regIndex >= 0
            && regIndex < operation.Inputs.Length)
        {
            stepExpression = Value(operation.Inputs[regIndex]);
        }
        else
        {
            var offset = operation.Attributes?.TryGetValue(
                "writeback-offset",
                out var offsetText) == true
                && long.TryParse(
                    offsetText,
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out var parsedOffset)
                    ? parsedOffset
                    : 0;
            stepExpression = new SemanticExpression.Constant(
                offset,
                new TypeConstraint.Integer(
                    64,
                    Signedness.Signed,
                    operation.Evidence),
                operation.Evidence);
        }

        var arguments = addressIndex >= 0 && addressIndex < operation.Inputs.Length
            ? ImmutableArray.Create<SemanticExpression>(
                Value(operation.Inputs[addressIndex]),
                stepExpression)
            : Inputs(operation);
        EmitResult(
            operation,
            new SemanticExpression.RuntimeIntrinsic(
                "arm64.store_writeback",
                arguments,
                OutputType(operation),
                operation.Evidence),
            statements,
            preserveWhenUnused: false);
    }

    private SemanticExpression? ReturnValue(SsaOperation operation)
    {
        if (IsVoid(_methodModel.ReturnType)
            || _methodModel.ReturnsThroughSharedBuffer)
        {
            return null;
        }

        Aapcs64Type? acceptedReturn = null;
        if (_methodModel.ReturnType is TypeConstraint.ManagedValue managed
            && !IsVoid(managed))
        {
            acceptedReturn = _resolvers.Abi?.TryClassifyValueTypeReturn(managed);
            if (acceptedReturn is null)
            {
                return new SemanticExpression.Unknown(
                    "托管值类型缺少已验收的 AAPCS64 size/HFA 返回分类",
                    operation.Evidence.Items
                        .Select(item => item.AddressStart)
                        .FirstOrDefault(address => address.HasValue),
                    _methodModel.ReturnType,
                    operation.Evidence);
            }
        }

        if ((_resolvers.Fields as FactDbSemanticAdapters)?.NativeReturnFloatLanes(_source.EntryAddress) is { } nativeFloatLanes and >= 2 and <= 4)
        {
            var laneIndices = HomogeneousReturnLaneIndices();
            var lanes = ImmutableArray.CreateBuilder<SemanticExpression>(nativeFloatLanes);
            for (var i = 0; i < nativeFloatLanes; i++)
            {
                var inputIndex = laneIndices[i];
                lanes.Add(inputIndex < operation.Inputs.Length
                    ? Value(operation.Inputs[inputIndex])
                    : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, operation.Evidence), operation.Evidence));
            }

            return new SemanticExpression.RuntimeIntrinsic(
                "abi.return_lanes",
                lanes.ToImmutable(),
                new TypeConstraint.Unknown(operation.Evidence),
                operation.Evidence);
        }

        if (IsMethodIndirectStructureReturn())
        {
            // sret：入口 x8 才是结果槽。ret 快照里的 x8 经常已被 clang 拿去装 Count。
            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound",
                [StructureReturnSlot(operation.Evidence)],
                _methodModel.ReturnType,
                operation.Evidence);
        }

        var index = ReturnInputIndex(_methodModel.ReturnType, acceptedReturn);
        if (index >= operation.Inputs.Length)
        {
            return new SemanticExpression.Unknown(
                "非 void 返回缺少 ABI 返回值",
                operation.Evidence.Items
                    .Select(item => item.AddressStart)
                    .FirstOrDefault(address => address.HasValue),
                _methodModel.ReturnType,
                operation.Evidence);
        }

        var first = Value(operation.Inputs[index]);

        if (TryPackHomogeneousReturn(operation, acceptedReturn, first, operation.Inputs[index]) is { } packed)
        {
            return packed;
        }

        if (TryPackTwoRegisterReturn(operation, acceptedReturn, first, operation.Inputs[index]) is { } twoLanes)
        {
            return twoLanes;
        }

        var value = ValueWithType(operation.Inputs[index], _methodModel.ReturnType);
        // ARM64（ARM ARM C1.2.4）：返回 64 位整数时若 x0 来自 32 位 W 寄存器写，硬件已清零高 32 位，
        // 必须显式零扩展，防止有符号 32 位负值经 C# 符号扩展污染高 32 位。
        if (_methodModel.ReturnType is TypeConstraint.Integer { Width: 64 })
        {
            value = ZeroExtend32BitRegisterWrite(operation.Inputs[index], value, operation.Evidence);
        }

        return SameStorageType(value.Type, _methodModel.ReturnType)
            ? value
            : new SemanticExpression.RuntimeIntrinsic(
                "abi.return_cast",
                [value],
                _methodModel.ReturnType,
                operation.Evidence);
    }

    /// <summary>
    /// 返回快照是 <c>x0,v0,x8,v1,v2,v3</c>。HFA 的家在 v0，后几个 lane 从下标 3 起。
    /// 已经是整颗值就不再拆（<c>inside / magnitude</c> 那种）；三个分量都是占位时
    /// 不要发明 <c>new T(0,0,0)</c>。
    /// </summary>
    private SemanticExpression? TryPackHomogeneousReturn(
        SsaOperation operation,
        Aapcs64Type? accepted,
        SemanticExpression first,
        SsaValueId firstId)
    {
        var abi = _resolvers.Abi;
        var count = accepted is { IsHomogeneousFloatingAggregate: true }
            ? accepted.HomogeneousElementCount
            : HfaValuePacking.HomogeneousCount(_methodModel.ReturnType, abi);
        if (count <= 1)
        {
            return null;
        }

        // ret 快照里 v0 的机器值只有一条 lane 宽（`fmov s0, s8`：一次 S 寄存器写，拷贝传播成 s8 的 φ）：它装不下整颗 HFA，
        // 哪怕语义层把汇合的局部定成了返回类型（Vector3JsonConverter.ReadJson 的三颗 float 曾只剩第一颗被当成整个返回值）。
        // 整颗值只来自整个向量寄存器（调用结果、q 寄存器读）。
        var singleLane = _source.Values.TryGetValue(firstId, out var machine)
            && machine.Width > 0
            && HfaValuePacking.ElementType(_methodModel.ReturnType, abi, operation.Evidence) is TypeConstraint.Float { Width: var laneBits }
            && machine.Width <= laneBits;
        if (!singleLane && HfaValuePacking.IsPackedValue(first, _methodModel.ReturnType))
        {
            var packedLanes = new SemanticExpression[count];
            var packedIndices = HomogeneousReturnLaneIndices();
            for (var offset = 0; offset < count; offset++)
            {
                var index = packedIndices[offset];
                packedLanes[offset] = index < operation.Inputs.Length
                    ? Value(operation.Inputs[index])
                    : first;
            }

            var layout = _resolvers.Fields as IValueTypePartLookup;
            return HfaValuePacking.ComponentwiseReturn(first, packedLanes, _methodModel.ReturnType, abi, operation.Evidence, layout)
                ?? HfaValuePacking.TryReplacePackedReturnLanes(
                    first,
                    packedLanes,
                    _methodModel.ReturnType,
                    abi,
                    operation.Evidence,
                    layout)
                ?? first;
        }

        var evidence = operation.Evidence;
        var element = HfaValuePacking.ElementType(_methodModel.ReturnType, abi, evidence);
        var parts = new SemanticExpression[count];
        var lanes = HomogeneousReturnLaneIndices();
        var hasPendingCallLane = false;
        for (var offset = 0; offset < count; offset++)
        {
            var index = lanes[offset];
            if (index < operation.Inputs.Length)
            {
                var laneInput = Value(operation.Inputs[index]);
                if (IsPendingUnresolvedCallLane(operation.Inputs[index], laneInput))
                {
                    parts[offset] = laneInput with { Type = element };
                    hasPendingCallLane = true;
                }
                else
                {
                    parts[offset] = HfaValuePacking.ReplacePlaceholder(laneInput, element, evidence);
                }
            }
            else
            {
                parts[offset] = HfaValuePacking.Zero(element, evidence);
            }
        }

        if ((!hasPendingCallLane && parts.All(HfaValuePacking.IsPlaceholderComponent))
            || HfaValuePacking.Create(_methodModel.ReturnType, parts, evidence) is not { } packed)
        {
            return null;
        }

        return packed;
    }

    /// <summary>
    /// 9–16 字节的非 HFA 值类型：AAPCS64 把它当两个 8 字节 lane 放进 <c>x0</c>、<c>x1</c>
    /// （ret 快照下标 0 和 6）。x0 已经是整颗值（栈槽整读）就不再拆；否则按 lane
    /// 记成 <c>insert.register_lane</c>，后面的字段折叠按偏移拆回去。
    /// </summary>
    private Dictionary<SsaValueId, SsaOperation>? _definingOperations;

    private bool IsPairLoadOrPartialPhiLane(
        SsaValueId valueId,
        TypeConstraint returnType,
        HashSet<SsaValueId>? visited = null)
    {
        _definingOperations ??= _source.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(op => op.Outputs.Select(output => (output, op)))
            .GroupBy(pair => pair.output)
            .ToDictionary(group => group.Key, group => group.First().op);

        var current = valueId;
        for (var depth = 0; depth < 8; depth++)
        {
            if (!_definingOperations.TryGetValue(current, out var defining))
            {
                return false;
            }

            if (defining is { Opcode: MachineOpcode.Load, Outputs.Length: > 1 })
            {
                return true;
            }

            if (defining is { Opcode: MachineOpcode.Phi, PhiInputs.IsDefaultOrEmpty: false })
            {
                visited ??= new HashSet<SsaValueId>();
                if (!visited.Add(current))
                {
                    return false;
                }

                foreach (var phiInput in defining.PhiInputs)
                {
                    var armExpr = Value(phiInput.Value);
                    if (!SameStorageType(armExpr.Type, returnType)
                        || IsPairLoadOrPartialPhiLane(phiInput.Value, returnType, visited))
                    {
                        return true;
                    }
                }

                return false;
            }

            if (defining is { Opcode: MachineOpcode.Copy, Inputs.Length: >= 1 })
            {
                current = defining.Inputs[0];
                continue;
            }

            return false;
        }

        return false;
    }

    private SemanticExpression? TryPackTwoRegisterReturn(
        SsaOperation operation,
        Aapcs64Type? accepted,
        SemanticExpression first,
        SsaValueId firstId)
    {
        if (!ValueTypeAbiLayout.IsTwoRegisterAggregate(accepted))
        {
            return null;
        }

        var returnType = _methodModel.ReturnType;
        // 成对加载（`ldp x0, x1, [addr]`）的首输出，或至少有一条来路仅携带低 8 字节原始位型的 φ 节点
        // （如 Vector3Int 一臂返回静态零值、另一臂用 arm64.bfi(x, y, 32, 32) 拼低字并在 x1 放 z），
        // 即使 φ 整体被标成返回类型，也不能直接当作整颗返回值而丢弃 x1（高 8 字节 lane）。
        if (!IsPairLoadOrPartialPhiLane(firstId, returnType) && SameStorageType(first.Type, returnType))
        {
            return first;
        }

        var evidence = operation.Evidence;
        var second = TwoRegisterReturnSecondLaneIndex < operation.Inputs.Length
            ? Value(operation.Inputs[TwoRegisterReturnSecondLaneIndex])
            : new SemanticExpression.Unknown(
                "缺少 x1 lane",
                EvidenceAddress(evidence),
                new TypeConstraint.Integer(64, Signedness.Unknown, evidence),
                evidence);
        var seed = new SemanticExpression.RuntimeIntrinsic(
            "Default",
            [],
            returnType,
            evidence);
        return RegisterLanes.InsertLane(
            RegisterLanes.InsertLane(seed, 0, first, evidence),
            1,
            second,
            evidence);
    }

    /// <summary>与 <see cref="Arm64LiftSemantics"/> 的 ret 输入顺序一致：x1 在 v3 之后。</summary>
    private const int TwoRegisterReturnSecondLaneIndex = 6;

    private static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Void"
        };

    private SemanticExpression StructureReturnSlot(EvidenceSet evidence)
    {
        if (_methodModel.StructureReturnValue is { } id)
        {
            return Value(id);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "runtime.structure_return",
            [],
            _methodModel.ReturnType,
            evidence);
    }

    private bool IsMethodIndirectStructureReturn()
    {
        if (_methodModel.StructureReturnValue is not null)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABI") == "1")
            {
                Console.Error.WriteLine(
                    $"[abi-ret] {_source.Method} sret-value={_methodModel.StructureReturnValue} -> indirect");
            }

            return true;
        }

        var classified = _methodModel.ReturnType is TypeConstraint.ManagedValue managed
            && !IsVoid(managed)
                ? _resolvers.Abi?.TryClassifyValueTypeReturn(managed)
                : null;
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABI") == "1")
        {
            Console.Error.WriteLine(
                $"[abi-ret] {_source.Method} ret={_methodModel.ReturnType}"
                + $" classified={Describe(classified)}"
                + $" size={DescribeSize(_methodModel.ReturnType)} -> indirect={ValueTypeAbiLayout.IsIndirectStructureReturn(classified)}");
        }

        return ValueTypeAbiLayout.IsIndirectStructureReturn(classified);
    }

    private static string Describe(Aapcs64Type? type) =>
        type is { } layout
            ? $"{layout.Kind}/size={layout.Size}/hfa={layout.IsHomogeneousFloatingAggregate}"
            : "null";

    private string DescribeSize(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { } key }
            || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return "-";
        }

        var size = lookup.UnboxedInstanceSize(key);
        var first = lookup.FindInstanceField(key, 0);
        var identity = _resolvers.Fields is FactDbSemanticAdapters adapters
            ? " " + adapters.DescribeKey(key)
            : string.Empty;
        return $"{size}/{first?.Key.ToString() ?? "-"}{identity}";
    }

    private int ReturnInputIndex(TypeConstraint type, Aapcs64Type? accepted = null)
    {
        if (ValueTypeAbiLayout.IsIndirectStructureReturn(accepted))
        {
            return 2;
        }

        if (IsHomogeneousReturn(type, accepted))
        {
            return 1;
        }

        if (type is TypeConstraint.Float)
        {
            return 1;
        }

        return 0;
    }

    private IEnumerable<int> ReturnInputIndices(TypeConstraint type)
    {
        if ((_resolvers.Fields as FactDbSemanticAdapters)?.NativeReturnFloatLanes(_source.EntryAddress) is { } nativeFloatLanes and >= 2 and <= 4)
        {
            return HomogeneousReturnLaneIndices().Take(nativeFloatLanes);
        }

        var accepted = type is TypeConstraint.ManagedValue managed && !IsVoid(managed)
            ? _resolvers.Abi?.TryClassifyValueTypeReturn(managed)
            : null;
        var first = ReturnInputIndex(type, accepted);
        if (ValueTypeAbiLayout.IsTwoRegisterAggregate(accepted))
        {
            return [first, TwoRegisterReturnSecondLaneIndex];
        }

        if (!IsHomogeneousReturn(type, accepted))
        {
            return [first];
        }

        var count = accepted is { IsHomogeneousFloatingAggregate: true }
            ? accepted.HomogeneousElementCount
            : HfaValuePacking.HomogeneousCount(type, _resolvers.Abi);
        return HomogeneousReturnLaneIndices().Take(Math.Max(1, count));
    }

    private bool IsHomogeneousReturn(TypeConstraint type, Aapcs64Type? accepted) =>
        accepted is { IsHomogeneousFloatingAggregate: true }
        || type is TypeConstraint.ManagedValue managed
            && !IsVoid(managed)
            && _resolvers.Abi?.Classify(managed) is { IsHomogeneousFloatingAggregate: true };

    /// <summary>
    /// 与 <see cref="Arm64LiftSemantics"/> 的 ret 输入顺序一致：v0=1，v1=3，v2=4，v3=5。
    /// </summary>
    private static int[] HomogeneousReturnLaneIndices() => [1, 3, 4, 5];

    private static bool SameStorageType(
        TypeConstraint left,
        TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer first, TypeConstraint.Integer second) =>
                first.Width == second.Width
                && first.Signedness == second.Signedness,
            (TypeConstraint.Float first, TypeConstraint.Float second) =>
                first.Width == second.Width,
            (TypeConstraint.ManagedReference first, TypeConstraint.ManagedReference second) =>
                first.Type == second.Type,
            (TypeConstraint.ManagedValue first, TypeConstraint.ManagedValue second) =>
                first.Type == second.Type,
            (TypeConstraint.ManagedByRef first, TypeConstraint.ManagedByRef second) =>
                first.Type == second.Type,
            (TypeConstraint.Enum first, TypeConstraint.Enum second) =>
                first.Type == second.Type,
            (TypeConstraint.NativePointer, TypeConstraint.NativePointer) => true,
            _ => false
        };

    private void LowerBranch(
        SsaBlock block,
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var edgeTarget = block.Edges.IsDefault
            ? null
            : block.Edges
                .FirstOrDefault(edge =>
                    edge.Target is not null
                    && edge.Kind is ControlFlowEdgeKind.Direct
                        or ControlFlowEdgeKind.FallThrough)
                ?.Target;
        var target = edgeTarget
            ?? (block.Successors.Length > 0 ? block.Successors[0] : (BlockId?)null);
        if (target is { } destination)
        {
            statements.Add(new SemanticStatement.Branch(
                RedirectTarget(block.Id, destination).Id,
                operation.Evidence));
            return;
        }

        statements.Add(new SemanticStatement.Expression(
            Unknown(operation, "直接分支缺少目标块"),
            operation.Evidence));
    }

    private void LowerConditionalBranch(
        SsaBlock block,
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var trueTarget = block.Edges.IsDefault
            ? null
            : block.Edges.FirstOrDefault(edge =>
                edge.Kind == ControlFlowEdgeKind.True && edge.Target is not null)?.Target;
        var falseTarget = block.Edges.IsDefault
            ? null
            : block.Edges.FirstOrDefault(edge =>
                edge.Kind == ControlFlowEdgeKind.False && edge.Target is not null)?.Target;
        if (trueTarget is null && block.Successors.Length >= 2)
        {
            trueTarget = block.Successors[0];
            falseTarget = block.Successors[1];
        }

        if (operation.Inputs.Length > 0
            && trueTarget is { } whenTrue
            && falseTarget is { } whenFalse)
        {
            statements.Add(new SemanticStatement.ConditionalBranch(
                BranchCondition(operation),
                RedirectTarget(block.Id, whenTrue).Id,
                RedirectTarget(block.Id, whenFalse).Id,
                operation.Evidence));
            return;
        }

        statements.Add(new SemanticStatement.Expression(
            Unknown(operation, "条件分支缺少条件或目标块"),
            operation.Evidence));
    }

    private SemanticExpression BranchCondition(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic", string.Empty)
            ?? string.Empty;
        var boolean = new TypeConstraint.Integer(
            1,
            Signedness.Unsigned,
            operation.Evidence);
        if (mnemonic is "cbz" or "cbnz" && operation.Inputs.Length > 0)
        {
            var operand = Value(operation.Inputs[0]);
            // `cbz w0` 只看低 32 位。寄存器里是比 4 字节宽的结构体（打包的小结构体，sa WorldSystemParams { uint worldSize; ushort numAreasPerAxis }）时
            // 那是开头 4 个字节，不是整颗值等于 default：先截到 32 位，语义层按截断投到字段上。枚举不截（见 IsWiderPackedStruct）。
            if (IsWiderPackedStruct(operand.Type)
                && operation.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is ['w' or 'W', >= '0' and <= '9', ..])
            {
                operand = new SemanticExpression.Unary(
                    "truncate",
                    operand,
                    new TypeConstraint.Integer(32, Signedness.Unsigned, operation.Evidence),
                    operation.Evidence);
            }

            return new SemanticExpression.Binary(
                mnemonic == "cbz" ? "==" : "!=",
                operand,
                new SemanticExpression.Constant(0UL, operand.Type, operation.Evidence),
                boolean,
                operation.Evidence);
        }

        if (mnemonic is "tbz" or "tbnz")
        {
            return new SemanticExpression.RuntimeIntrinsic(
                $"arm64.{mnemonic}",
                Inputs(operation),
                boolean,
                operation.Evidence);
        }

        if (mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal))
        {
            var condition = operation.Attributes?.GetValueOrDefault("condition", "unknown")
                ?? "unknown";
            return new SemanticExpression.RuntimeIntrinsic(
                $"arm64.condition.{condition}",
                Inputs(operation),
                boolean,
                operation.Evidence);
        }

        var value = Value(operation.Inputs[0]);
        return value.Type is TypeConstraint.Integer { Width: 1 }
            ? value
            : new SemanticExpression.Binary(
                "!=",
                value,
                new SemanticExpression.Constant(0UL, value.Type, operation.Evidence),
                boolean,
                operation.Evidence);
    }

}
