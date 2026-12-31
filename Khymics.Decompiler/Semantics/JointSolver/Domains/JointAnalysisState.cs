using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>语义层线性地址抽象（统一固定栈帧、动态 alloca 链、堆对象、数组与静态字段块）。</summary>
public enum LinearAddressKind
{
    Unknown = 0,
    StaticFrame = 1,
    DynamicAlloca = 2,
    HeapObject = 3,
    StaticFields = 4
}

/// <summary>表达式的线性地址解：(分区种类, 站点/根编号, 字节位移, 元素类型)。</summary>
public readonly record struct LinearAddress(
    LinearAddressKind Kind,
    int RootId,
    long Offset,
    TypeKey? ElementType = null)
{
    public bool IsFrame => Kind == LinearAddressKind.StaticFrame;

    public bool IsAlloca => Kind == LinearAddressKind.DynamicAlloca;
}

/// <summary>语义层识别出的单个动态栈分配站点（<c>alloca_i = base - align16(sizeof(T))</c>）。</summary>
public sealed record SemanticAllocaSite(
    int SiteId,
    int LocalId,
    TypeKey ElementType,
    SemanticExpression SizeExpression,
    int? ParentAllocaSiteId);

/// <summary>
/// 显式方法级分析上下文（零 <c>[ThreadStatic]</c>）：在一次 <see cref="UnifiedJointSolver.Solve"/> 期间承载
/// 线性地址格、动态 alloca 站点、实时 <see cref="BytePartitionedMemorySsa"/> 与元数据查询接口。
/// </summary>
public sealed class JointAnalysisState
{
    private readonly Dictionary<int, LinearAddress> _localAddresses = [];
    private readonly Dictionary<int, SymAddr> _localSymAddresses = [];
    private readonly HashSet<int> _runtimePointers = [];
    private readonly Dictionary<TypeKey, int> _staticRoots = [];
    private readonly Dictionary<int, SemanticAllocaSite> _allocasByLocal = [];
    private readonly Dictionary<int, SemanticAllocaSite> _allocasBySite = [];
    private int _nextDynamicPartitionId = 1;
    private readonly Dictionary<int, SemanticExpression> _singleDefinitions;
    private readonly Dictionary<int, List<SemanticExpression>> _allDefinitions;
    private readonly Dictionary<int, int> _definitionCounts;
    private readonly HashSet<int> _byRefWrites;

    private JointAnalysisState(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa,
        Dictionary<int, SemanticExpression> singleDefinitions,
        Dictionary<int, List<SemanticExpression>> allDefinitions,
        Dictionary<int, int> definitionCounts,
        HashSet<int> byRefWrites)
    {
        Method = method;
        Fields = fields;
        Abi = abi;
        AbiDescriptor = TargetAbiDescriptor.For(method.Abi);
        MemorySsa = memorySsa;
        _singleDefinitions = singleDefinitions;
        _allDefinitions = allDefinitions;
        _definitionCounts = definitionCounts;
        _byRefWrites = byRefWrites;
    }

    public SemanticMethod Method { get; }

    public IInstanceFieldLookup? Fields { get; }

    public IAbiLayoutClassifier? Abi { get; }

    public TargetAbiDescriptor AbiDescriptor { get; }

    public BytePartitionedMemorySsa? MemorySsa { get; }

    public IReadOnlyDictionary<int, LinearAddress> LocalAddresses => _localAddresses;

    public IReadOnlyDictionary<int, SymAddr> LocalSymAddresses => _localSymAddresses;

    public IReadOnlyDictionary<int, SemanticAllocaSite> AllocasBySite => _allocasBySite;

    public IReadOnlyDictionary<int, SemanticAllocaSite> AllocasByLocal => _allocasByLocal;

    public IReadOnlyDictionary<int, SemanticExpression> SingleDefinitions => _singleDefinitions;

    public IReadOnlyDictionary<int, List<SemanticExpression>> AllDefinitions => _allDefinitions;

    public int DefinitionCount(int localId) => _definitionCounts.GetValueOrDefault(localId);

    public bool IsByRefWritten(int localId) => _byRefWrites.Contains(localId);

    public static JointAnalysisState Build(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var singleDefs = new Dictionary<int, SemanticExpression>();
        var allDefs = new Dictionary<int, List<SemanticExpression>>();
        var defCounts = new Dictionary<int, int>();

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    var count = defCounts.GetValueOrDefault(target.Id) + 1;
                    defCounts[target.Id] = count;
                    if (!allDefs.TryGetValue(target.Id, out var list))
                    {
                        allDefs[target.Id] = list = [];
                    }

                    list.Add(value);
                    if (count == 1)
                    {
                        singleDefs[target.Id] = value;
                    }
                    else
                    {
                        singleDefs.Remove(target.Id);
                    }
                }
            }
        }

        // ref/out 的隐式写入也能改变地址。即使所有显式赋值都相同，也不能将实参和赋入值视为同一对象。
        var byRef = SemanticDefinitions.ByRefArguments(method);
        foreach (var id in byRef)
        {
            singleDefs.Remove(id);
        }

        var state = new JointAnalysisState(method, fields, abi, memorySsa, singleDefs, allDefs, defCounts, byRef);
        state.CollectRuntimePointers();
        state.SolveLinearAddresses();
        state.SolveSymbolicAddresses();
        return state;
    }

    public bool TryLookupLocalSymAddr(SemanticExpression? expression, out SymAddr address)
    {
        address = default!;
        if (expression is null)
        {
            return false;
        }

        var peeled = PeelAddressCasts(expression);
        return peeled is SemanticExpression.Local loc && _localSymAddresses.TryGetValue(loc.Id, out address!);
    }

    public bool TryGetSsaValueId(SemanticExpression.Local local, out SsaValueId ssaId)
    {
        if (Analysis.Origins.OriginScope.TryValue(local, out _, out ssaId))
        {
            return true;
        }

        if (local.SsaIdentity != 0)
        {
            var rawId = unchecked((int)((uint)local.SsaIdentity - 1));
            if (rawId >= 0)
            {
                ssaId = new SsaValueId(rawId);
                return true;
            }
        }

        if (Analysis.Origins.OriginScope.Current is null && DefinitionCount(local.Id) <= 1)
        {
            ssaId = new SsaValueId(local.Id);
            return true;
        }

        ssaId = default;
        return false;
    }

    public bool TryGetMemorySsaAddress(SemanticExpression? expression, out PartitionedAddress address)
    {
        address = default;
        if (MemorySsa is null || expression is null)
        {
            return false;
        }

        var peeled = PeelAddressCasts(expression);
        return peeled is SemanticExpression.Local local
            && TryGetSsaValueId(local, out var ssaId)
            && MemorySsa.TryGetAddress(ssaId, out address);
    }

    public bool HasEscapedFrameOverlap(long start, int width)
    {
        if (MemorySsa?.StackAnalysis is not { } stack)
        {
            return false;
        }

        var end = start + Math.Max(1, width);
        foreach (var range in stack.EscapeRanges)
        {
            if (start < range.End && range.Start < end)
            {
                return true;
            }
        }

        return false;
    }

    public bool HasDynamicAllocaUnknownOrFenceClobber(int allocaLocalId)
    {
        if (MemorySsa is null)
        {
            return false;
        }

        var local = FindLocalExpression(allocaLocalId);
        if (local is null || !TryGetMemorySsaAddress(local, out var partAddr)
            || partAddr.Partition.Kind != MemoryPartitionKind.DynamicAlloca)
        {
            return false;
        }

        foreach (var blockAccesses in MemorySsa.AccessesByBlock.Values)
        {
            foreach (var access in blockAccesses)
            {
                if (access.Partition != partAddr.Partition)
                {
                    continue;
                }

                if (access.Kind == PartitionAccessKind.FenceClobber)
                {
                    return true;
                }

                if (access.Kind is PartitionAccessKind.Load or PartitionAccessKind.Store
                    && (access.Interval.IsUnknown || access.Interval.Start != 0))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private SemanticExpression.Local? FindLocalExpression(int localId)
    {
        foreach (var block in Method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local local && local.Id == localId)
                    {
                        return local;
                    }
                }
            }
        }

        return null;
    }

    // 类型约束只能描述关联的托管类型。任一到达定义可能是运行时指针时，禁止以此约束推测堆对象。
    private void CollectRuntimePointers()
    {
        Dictionary<int, List<int>>? copies = null;
        foreach (var (id, values) in _allDefinitions)
        {
            foreach (var value in values)
            {
                var source = PeelAddressCasts(value);
                if (source is SemanticExpression.Local local)
                {
                    copies ??= [];
                    if (!copies.TryGetValue(local.Id, out var users))
                    {
                        copies[local.Id] = users = [];
                    }
                    users.Add(id);
                }
                else if (source is SemanticExpression.RuntimeIntrinsic srcIntr
                    && (RuntimeStructureQueries.IsKlassPointer(srcIntr, _singleDefinitions)
                        || RuntimeStructureQueries.IsMethodInfoOperand(srcIntr, _singleDefinitions)
                        || (Fields is IStaticFieldLookup { StaticFieldsDisplacement: { } disp }
                            && RuntimeStructureQueries.IsStaticFieldsPointer(srcIntr, disp, _singleDefinitions)
                            && (srcIntr.Arguments.Length == 0 || TryResolveStaticOwnerFromMetadata(srcIntr.Arguments[0]) is null))))
                {
                    _runtimePointers.Add(id);
                }
            }
        }
        if (copies is null || _runtimePointers.Count == 0)
        {
            return;
        }

        var pending = new Queue<int>(_runtimePointers);
        while (pending.TryDequeue(out var source))
        {
            if (!copies.TryGetValue(source, out var users))
            {
                continue;
            }
            foreach (var user in users)
            {
                if (_runtimePointers.Add(user))
                {
                    pending.Enqueue(user);
                }
            }
        }
    }

    /// <summary>尝试将任意语义表达式解析到规范 <see cref="LinearAddress"/>（支持固定栈帧与任意深度链式 DynamicAlloca）。</summary>
    public bool TryResolveAddress(SemanticExpression? expression, out LinearAddress address)
    {
        address = default;
        if (expression is null)
        {
            return false;
        }

        expression = PeelAddressCasts(expression);
        if (UnifiedMemoryFacts.TryLostStackPointer(expression, out var lostSpOffset))
        {
            address = new LinearAddress(LinearAddressKind.StaticFrame, 0, lostSpOffset);
            return true;
        }

        switch (expression)
        {
            case SemanticExpression.Local local when _localAddresses.TryGetValue(local.Id, out address):
                return true;

            case SemanticExpression.Local local when _runtimePointers.Contains(local.Id):
                return false;

            // 写入前的 SSA 分区不再能代表 ref/out 的当前值，包括只有一次显式赋值的局部。
            case SemanticExpression.Local local when _byRefWrites.Contains(local.Id):
                if (local.Type is not TypeConstraint.ManagedReference reference)
                {
                    return false;
                }
                address = new LinearAddress(LinearAddressKind.HeapObject, local.Id, 0, reference.Type);
                return true;

            case SemanticExpression.Local local when DefinitionCount(local.Id) == 0 && IsStackPointerName(local.PreferredName):
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            // 帧指针（x29/fp/rbp）未从 sp 推导时具有独立根编号（-1），绝不混同于 sp+0 的 StaticFrame(0, 0)。
            case SemanticExpression.Local local when DefinitionCount(local.Id) == 0 && IsFramePointerName(local.PreferredName):
                address = new LinearAddress(LinearAddressKind.StaticFrame, -1, 0);
                return true;

            case SemanticExpression.Local local when MemorySsa is not null
                && DefinitionCount(local.Id) <= 1
                && TryGetSsaValueId(local, out var ssaId)
                && MemorySsa.TryGetAddress(ssaId, out var memAddr)
                && memAddr.HasConstantOffset
                && TryFromPartitionedAddress(memAddr, local.Type, out address):
                return true;

            case SemanticExpression.Unknown unknown when IsStackPointerUnknown(unknown):
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            case SemanticExpression.Unknown unknown when IsFramePointerUnknown(unknown):
                address = new LinearAddress(LinearAddressKind.StaticFrame, -1, 0);
                return true;

            case SemanticExpression.RuntimeIntrinsic intrinsic
                when string.Equals(intrinsic.Name, $"{AbiDescriptor.StackPointerRegister}#0", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(intrinsic.Name, "sp#0", StringComparison.OrdinalIgnoreCase):
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            case SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.LoadCompound, Arguments: [var staticMetaExpr, _] } load
                when Fields is IStaticFieldLookup { StaticFieldsDisplacement: { } staticDisp }
                    && (load.AccessWidth == 0 || load.AccessWidth == AbiDescriptor.PointerSize)
                    && RuntimeStructureQueries.IsStaticFieldsPointer(load, staticDisp, _singleDefinitions)
                    && TryResolveStaticOwnerFromMetadata(staticMetaExpr) is { } staticOwner:
                // 负编号与按 SSA 值编号的分区分离。哈希值本身不能充当类型身份。
                if (!_staticRoots.TryGetValue(staticOwner, out var root))
                {
                    _staticRoots.Add(staticOwner, root = -1 - _staticRoots.Count);
                }
                address = new LinearAddress(LinearAddressKind.StaticFields, root, 0, staticOwner);
                return true;

            case SemanticExpression.Parameter param
                when (param.Type is TypeConstraint.ManagedReference && !ByRefParameterAccessFolding.IsByRef(param))
                    || param.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
                    || (param.Type is TypeConstraint.Integer { Width: var pw } && pw == AbiDescriptor.PointerSize * 8):
            {
                var refType = param.Type is TypeConstraint.ManagedReference { Type: var rt } && !ByRefParameterAccessFolding.IsByRef(param)
                    ? rt
                    : null;
                address = new LinearAddress(LinearAddressKind.HeapObject, param.Index >= -1 ? -param.Index - 3 : -2, 0, refType);
                return true;
            }

            case SemanticExpression.Local local when DefinitionCount(local.Id) == 0
                && !IsStackPointerName(local.PreferredName)
                && !IsFramePointerName(local.PreferredName)
                && (local.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
                    || (local.Type is TypeConstraint.Integer { Width: var lw } && lw == AbiDescriptor.PointerSize * 8)):
            {
                var localRefType = local.Type is TypeConstraint.ManagedReference { Type: var lrt } ? lrt : null;
                address = new LinearAddress(LinearAddressKind.HeapObject, local.Id, 0, localRefType);
                return true;
            }

            case SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var rhs } bin:
                return TryShift(lhs, rhs, bin.Operator == "-", out address)
                    || bin.Operator == "+" && TryShift(rhs, lhs, false, out address);

            case SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                Arguments: [var origin, var delta, ..] }:
                return TryShift(origin, delta, false, out address);

            case SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd or SemanticIntrinsicKind.PtrSubtract,
                Arguments: [var origin, var delta] } ptr:
                return TryShift(origin, delta, ptr.Kind == SemanticIntrinsicKind.PtrSubtract, out address)
                    || ptr.Kind == SemanticIntrinsicKind.PtrAdd && TryShift(delta, origin, false, out address);

            default:
                return false;
        }
    }

    private TypeKey? TryResolveStaticOwnerFromMetadata(SemanticExpression expr, int depth = 0)
    {
        if (depth > 4)
        {
            return null;
        }

        if (RuntimeStructureQueries.TypeInfoOwner(expr, _singleDefinitions) is { } direct)
        {
            return direct;
        }

        var peeled = PeelAddressCasts(expr);
        if (peeled is SemanticExpression.Local loc
            && !_byRefWrites.Contains(loc.Id)
            && _allDefinitions.TryGetValue(loc.Id, out var defs)
            && defs.Count > 1)
        {
            TypeKey? agreed = null;
            foreach (var rhs in defs)
            {
                if (PeelAddressCasts(rhs) is SemanticExpression.Local self && self.Id == loc.Id)
                {
                    continue;
                }

                if (TryResolveStaticOwnerFromMetadata(rhs, depth + 1) is not { } armOwner)
                {
                    return null;
                }

                if (agreed is { } prev && !prev.Equals(armOwner))
                {
                    return null;
                }

                agreed = armOwner;
            }

            return agreed;
        }

        return null;
    }

    private bool TryShift(SemanticExpression origin, SemanticExpression delta, bool subtract, out LinearAddress address)
    {
        address = default;
        if (!SymbolicAddressLattice.TryEvaluateConstantInt64(delta, _singleDefinitions, out var bytes)
            || !TryResolveAddress(origin, out var root))
        {
            return false;
        }
        var offset = subtract ? (Int128)root.Offset - bytes : (Int128)root.Offset + bytes;
        if (offset < long.MinValue || offset > long.MaxValue)
        {
            return false;
        }
        address = root with { Offset = (long)offset };
        return true;
    }

    /// <summary>
    /// 若表达式是对某个开放泛型类型 <c>T</c> 的对齐栈尺寸（<c>(sizeof(T) + 15) &amp; ~15</c> 或 <c>(sizeof(T) + 15) &amp; 0x1FFFFFFF0</c>），
    /// 提取出对应的元素类型 <c>T</c> 与原始 <c>sizeof(T)</c> 表达式。
    /// </summary>
    public bool TryExtractAlignedSizeOf(
        SemanticExpression expression,
        out TypeKey elementType,
        out SemanticExpression rawSize)
    {
        var visited = new HashSet<int>();
        return TryExtractAlignedSizeOfCore(expression, visited, out elementType, out rawSize);
    }

    /// <summary>判断 <paramref name="expr"/> 是否直接表示 <c>sizeof(T)</c>（剥除整数宽窄转换与单定义局部）。</summary>
    public bool TryExtractRawSizeOf(
        SemanticExpression expression,
        out TypeKey elementType,
        out SemanticExpression sizeNode)
    {
        var visited = new HashSet<int>();
        return TryExtractRawSizeOfCore(expression, visited, out elementType, out sizeNode);
    }

    private static bool TryFromPartitionedAddress(PartitionedAddress memAddr, TypeConstraint localType, out LinearAddress address)
    {
        TypeKey? element = localType switch
        {
            TypeConstraint.ManagedReference { Type: var r } => r,
            TypeConstraint.ManagedByRef { Type: var b } => b,
            TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
            _ => null
        };

        switch (memAddr.Partition.Kind)
        {
            case MemoryPartitionKind.StaticFrame:
                address = new LinearAddress(LinearAddressKind.StaticFrame, memAddr.Partition.RootId, memAddr.Offset, element);
                return true;
            case MemoryPartitionKind.HeapObject:
                address = new LinearAddress(LinearAddressKind.HeapObject, memAddr.Partition.RootId, memAddr.Offset, element);
                return true;
            case MemoryPartitionKind.StaticFields:
                address = new LinearAddress(LinearAddressKind.StaticFields, memAddr.Partition.RootId, memAddr.Offset, element);
                return true;
            default:
                address = default;
                return false;
        }
    }

    private void SolveLinearAddresses()
    {
        // 只在定义发布新地址时唤醒使用者。等待中的引用不能先按独立堆对象传播，
        // 否则逆序拷贝会在其真实定义到达之前固化错误的根。
        var users = new Dictionary<int, List<int>>();
        var pending = new Queue<int>();
        var queued = new HashSet<int>();
        foreach (var (id, values) in _allDefinitions)
        {
            if (_byRefWrites.Contains(id) || _runtimePointers.Contains(id))
            {
                continue;
            }
            if (TryPublish(id, values))
            {
                continue;
            }
            foreach (var rhs in values)
            {
                foreach (var read in SemanticExpressionWalk.Evaluated(rhs))
                {
                    if (read is not SemanticExpression.Local local || local.Id == id
                        || !_allDefinitions.ContainsKey(local.Id) || _localAddresses.ContainsKey(local.Id))
                    {
                        continue;
                    }
                    if (!users.TryGetValue(local.Id, out var list))
                    {
                        users[local.Id] = list = [];
                    }
                    list.Add(id);
                }
            }
        }
        while (pending.TryDequeue(out var id))
        {
            queued.Remove(id);
            if (!_localAddresses.ContainsKey(id))
            {
                TryPublish(id, _allDefinitions[id]);
            }
        }

        bool TryPublish(int id, List<SemanticExpression> values)
        {
            LinearAddress? agreed = null;
            foreach (var rhs in values)
            {
                var source = PeelAddressCasts(rhs);
                if (source is SemanticExpression.Local self && self.Id == id)
                {
                    continue;
                }
                if (!TryResolveAddress(source, out var candidate)
                    && !(values.Count == 1 && TryPublishAlloca(id, source, out candidate))
                    && !TryLegacyFrame(id, source, out candidate))
                {
                    // 有独立结果的引用可作为根。拷贝和指针计算必须继续等待其源。
                    if (values.Count != 1 || source.Type is not TypeConstraint.ManagedReference result
                        || source is not (SemanticExpression.NewObject or SemanticExpression.NewArray
                            or SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement))
                    {
                        agreed = null;
                        break;
                    }
                    candidate = new LinearAddress(LinearAddressKind.HeapObject, id, 0, result.Type);
                }
                if (agreed is { } previous && previous != candidate)
                {
                    agreed = null;
                    break;
                }
                agreed = candidate;
            }
            if (agreed is not { } address
                && !(values.Count > 1 && TryPublishConditionalAllocaPhi(id, values, out address)))
            {
                return false;
            }
            _localAddresses.Add(id, address);
            if (users.Remove(id, out var dependents))
            {
                foreach (var user in dependents)
                {
                    if (queued.Add(user))
                    {
                        pending.Enqueue(user);
                    }
                }
            }
            return true;
        }
    }

    private void SolveSymbolicAddresses()
    {
        foreach (var (id, linear) in _localAddresses)
        {
            if (linear.Kind != LinearAddressKind.Unknown)
            {
                _localSymAddresses[id] = SymbolicAddressLattice.FromLinearAddress(linear);
            }
        }

        // 单调不动点汇合跨分支同值 SymAddr（如 `StaticFields(T) + off`、`Param(i) + off`、`FrameCanonical + c + s*iv`）
        var changed = true;
        for (var round = 0; changed && round < 4; round++)
        {
            changed = false;
            foreach (var (id, values) in _allDefinitions)
            {
                if (_localSymAddresses.ContainsKey(id) || _byRefWrites.Contains(id) || _runtimePointers.Contains(id))
                {
                    continue;
                }

                SymAddr? agreed = null;
                var failed = false;
                foreach (var rhs in values)
                {
                    var peeled = PeelAddressCasts(rhs);
                    if (peeled is SemanticExpression.Local self && self.Id == id)
                    {
                        continue;
                    }

                    if (EvaluationEffects.AnyObservable(rhs)
                        || !SymbolicAddressLattice.TryEvaluate(rhs, this, out var arm)
                        || arm.Root is null)
                    {
                        failed = true;
                        break;
                    }

                    if (agreed is not null && !agreed.SameAddress(arm))
                    {
                        failed = true;
                        break;
                    }

                    agreed = arm;
                }

                if (!failed && agreed is not null)
                {
                    _localSymAddresses[id] = agreed;
                    changed = true;
                }
            }
        }
    }

    private bool TryPublishConditionalAllocaPhi(int id, List<SemanticExpression> values, out LinearAddress address)
    {
        address = default;
        var sawNonSelf = false;
        var sawDynamicArm = false;
        LinearAddress? firstArm = null;
        var sawDistinctPartitions = false;

        foreach (var rhs in values)
        {
            var source = PeelAddressCasts(rhs);
            if (source is SemanticExpression.Local self && self.Id == id)
            {
                continue;
            }

            sawNonSelf = true;
            if (TryResolveAddress(source, out var resolved) && (resolved.IsFrame || resolved.IsAlloca))
            {
                if (resolved.IsAlloca)
                {
                    sawDynamicArm = true;
                }

                if (firstArm is { } prev && (prev.Kind != resolved.Kind || prev.RootId != resolved.RootId || prev.Offset != resolved.Offset))
                {
                    sawDistinctPartitions = true;
                }

                firstArm ??= resolved;
                continue;
            }

            var (origin, size) = source switch
            {
                SemanticExpression.Binary { Operator: "-" } binary => (binary.Left, binary.Right),
                SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrSubtract, Arguments: [var lhs, var rhsSize] } => (lhs, rhsSize),
                _ => (null, null)
            };
            if (origin is not null
                && size is not null
                && TryResolveAddress(origin, out var parent)
                && (parent.IsFrame || parent.IsAlloca)
                && (TryExtractAlignedSizeOf(size, out _, out _) || IsAlignedDynamicStackDecrementSize(size)))
            {
                sawDynamicArm = true;
                sawDistinctPartitions = true;
                continue;
            }

            if ((SemanticConstants.TryInt64(source, out var zeroConst) && zeroConst == 0)
                || source is SemanticExpression.Constant { Value: null }
                || source is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.DefaultValue, Arguments: [] })
            {
                // ECMA-335 localloc(0) / stackalloc T[0] 的零长度分支产出空指针 0 / Default()，
                // 与另一条动态栈递减臂汇合时仍属于独立的 DynamicAlloca 分区，绝不能回退淘汰 StaticFrame(0)。
                sawDistinctPartitions = true;
                continue;
            }

            return false;
        }

        if (!sawNonSelf || !sawDynamicArm || !sawDistinctPartitions)
        {
            return false;
        }

        var siteId = _nextDynamicPartitionId++;
        address = new LinearAddress(LinearAddressKind.DynamicAlloca, siteId, 0, null);
        return true;
    }

    private HashSet<int>? _legacyFrameEligibleLocals;

    private bool TryLegacyFrame(int id, SemanticExpression source, out LinearAddress address)
    {
        address = default;
        if (!UnifiedMemoryFacts.TryLostStackPointer(source, out var lostOffset)
            || lostOffset >= 0
            || (lostOffset & 15) != 0)
        {
            return false;
        }

        _legacyFrameEligibleLocals ??= BuildLegacyFrameEligibleLocals();
        if (_legacyFrameEligibleLocals.Contains(id))
        {
            address = new LinearAddress(LinearAddressKind.StaticFrame, 0, lostOffset);
            return true;
        }

        return false;
    }

    private HashSet<int> BuildLegacyFrameEligibleLocals()
    {
        var usedAsBase = new HashSet<int>();
        var namedSpOrFp = new HashSet<int>();
        foreach (var block in Method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && (IsStackPointerName(target.PreferredName) || IsFramePointerName(target.PreferredName)))
                {
                    namedSpOrFp.Add(target.Id);
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Arguments: { Length: >= 2 } storeArgs })
                {
                    for (var i = 1; i < storeArgs.Length; i++)
                    {
                        foreach (var n in SemanticExpressionWalk.All(storeArgs[i]))
                        {
                            if (n is SemanticExpression.Local loc)
                            {
                                usedAsBase.Add(loc.Id);
                            }
                        }
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs })
                    {
                        foreach (var a in lArgs)
                        {
                            foreach (var n in SemanticExpressionWalk.All(a))
                            {
                                if (n is SemanticExpression.Local loc)
                                {
                                    usedAsBase.Add(loc.Id);
                                }
                            }
                        }
                    }
                }

                if (stmt is SemanticStatement.Assign { Value: var rhs }
                    && PeelAddressCasts(rhs) is SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var delta })
                {
                    if (PeelAddressCasts(lhs) is SemanticExpression.Local baseLoc
                        && (SemanticConstants.TryInt64(delta, out _) || TryExtractAlignedSizeOf(delta, out _, out _)))
                    {
                        usedAsBase.Add(baseLoc.Id);
                    }
                    else if (PeelAddressCasts(delta) is SemanticExpression.Local rBaseLoc
                        && SemanticConstants.TryInt64(lhs, out _))
                    {
                        usedAsBase.Add(rBaseLoc.Id);
                    }
                }
            }
        }

        usedAsBase.UnionWith(namedSpOrFp);
        return usedAsBase;
    }

    private bool TryPublishAlloca(int id, SemanticExpression source, out LinearAddress address)
    {
        address = default;
        var (origin, size) = source switch
        {
            SemanticExpression.Binary { Operator: "-" } binary => (binary.Left, binary.Right),
            SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrSubtract, Arguments: [var lhs, var rhs] } => (lhs, rhs),
            _ => (null, null)
        };
        if (size is null || origin is null)
        {
            return false;
        }

        if (TryExtractAlignedSizeOf(size, out var type, out var rawSize))
        {
            if (TryResolveAddress(origin, out var parent)
                ? !(parent.IsFrame || parent.IsAlloca && parent.Offset == 0)
                : !SemanticAbi.IsUndefinedLocal(PeelAddressCasts(origin)) || !HasTypedAllocationChain(id, type))
            {
                return false;
            }
            var siteId = _nextDynamicPartitionId++;
            var site = new SemanticAllocaSite(siteId, id, type, rawSize, parent.IsAlloca ? parent.RootId : null);
            _allocasByLocal.Add(id, site);
            _allocasBySite.Add(siteId, site);
            address = new LinearAddress(LinearAddressKind.DynamicAlloca, siteId, 0, type);
            return true;
        }

        // ECMA-335 localloc（C# stackalloc）：运行期动态字节数对齐递减 `sp_new = origin - ((bytes + 15) & ~15)`。
        // 将其归入独立的 DynamicAlloca 分区（不登记为单值 SemanticAllocaSite），使动态栈缓冲与上方固定 StaticFrame 槽彻底解耦。
        if (TryResolveAddress(origin, out var locAllocParent)
            && (locAllocParent.IsFrame || locAllocParent.IsAlloca)
            && IsAlignedDynamicStackDecrementSize(size))
        {
            var siteId = _nextDynamicPartitionId++;
            address = new LinearAddress(LinearAddressKind.DynamicAlloca, siteId, 0, null);
            return true;
        }

        return false;
    }

    private bool IsAlignedDynamicStackDecrementSize(SemanticExpression expression)
    {
        if (SemanticConstants.TryConstantInt64(expression, out _))
        {
            return false;
        }

        var cur = PeelIntCasts(expression);
        if (cur is SemanticExpression.Local local && _singleDefinitions.TryGetValue(local.Id, out var def))
        {
            cur = PeelIntCasts(def);
        }

        if (cur is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return false;
        }

        return (SemanticConstants.TryInt64(right, out var rightMask) && IsStackAlignmentMask(rightMask))
            || (SemanticConstants.TryInt64(left, out var leftMask) && IsStackAlignmentMask(leftMask));
    }

    private bool HasTypedAllocationChain(int id, TypeKey type)
    {
        // 已丢失基址的旧 IR：两段连续的泛型空间都必须有与分配类型一致的整块写入。
        // 只发布两个动态站点，不能把未知基址本身泄漏为 sp。
        var writes = new HashSet<(int Local, TypeKey Type)>();
        var children = new List<(int Local, TypeKey Type)>();
        foreach (var block in Method.Blocks)
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && DefinitionCount(target.Id) == 1 && !_byRefWrites.Contains(target.Id)
                && PeelAddressCasts(value) is SemanticExpression.Binary { Operator: "-", Left: var left, Right: var size }
                && PeelAddressCasts(left) is SemanticExpression.Local root && root.Id == id
                && TryExtractAlignedSizeOf(size, out var nextType, out _))
            {
                children.Add((target.Id, nextType));
            }
            if (statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic
                    { Kind: SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove or SemanticIntrinsicKind.CallMemset,
                      Arguments: [var destination, _, var count] } }
                && PeelAddressCasts(destination) is SemanticExpression.Local buffer
                && TryExtractRawSizeOf(count, out var writtenType, out _))
            {
                writes.Add((buffer.Id, writtenType));
            }
        }
        return writes.Contains((id, type)) && children.Exists(writes.Contains);
    }

    private bool TryExtractAlignedSizeOfCore(
        SemanticExpression expression,
        HashSet<int> visited,
        out TypeKey elementType,
        out SemanticExpression rawSize)
    {
        elementType = default;
        rawSize = expression;
        expression = PeelIntCasts(expression);

        if (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && _singleDefinitions.TryGetValue(local.Id, out var def))
        {
            return TryExtractAlignedSizeOfCore(def, visited, out elementType, out rawSize);
        }

        // 形态：(size + 15) & mask  或  mask & (size + 15)
        if (expression is SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            SemanticExpression? sumSide = null;
            long alignment = 0;
            if (SemanticConstants.TryInt64(right, out var rightMask) && IsStackAlignmentMask(rightMask))
            {
                sumSide = left;
                alignment = rightMask & -rightMask;
            }
            else if (SemanticConstants.TryInt64(left, out var leftMask) && IsStackAlignmentMask(leftMask))
            {
                sumSide = right;
                alignment = leftMask & -leftMask;
            }

            if (sumSide is not null)
            {
                sumSide = PeelIntCasts(sumSide);
                if (sumSide is SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b })
                {
                    SemanticExpression? inner = null;
                    if (SemanticConstants.TryInt64(b, out var rb) && rb == alignment - 1)
                    {
                        inner = a;
                    }
                    else if (SemanticConstants.TryInt64(a, out var la) && la == alignment - 1)
                    {
                        inner = b;
                    }

                    if (inner is not null && TryExtractRawSizeOfCore(inner, [.. visited], out elementType, out rawSize))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private bool TryExtractRawSizeOfCore(
        SemanticExpression expression,
        HashSet<int> visited,
        out TypeKey elementType,
        out SemanticExpression sizeNode)
    {
        elementType = default;
        sizeNode = expression;
        expression = PeelIntCasts(expression);

        if (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && _singleDefinitions.TryGetValue(local.Id, out var def))
        {
            return TryExtractRawSizeOfCore(def, visited, out elementType, out sizeNode);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.SizeOf } sizeofIntrinsic)
        {
            if (sizeofIntrinsic.Arguments is [SemanticExpression.RuntimeIntrinsic typeArg]
                && TryTypeKeyFromTypeToken(typeArg, out elementType))
            {
                sizeNode = sizeofIntrinsic;
                return true;
            }

            if (sizeofIntrinsic.Type is TypeConstraint.ManagedValue { Type: var directType }
                && !string.IsNullOrEmpty(directType.Name))
            {
                elementType = directType;
                sizeNode = sizeofIntrinsic;
                return true;
            }
        }

        return false;
    }

    private static bool TryTypeKeyFromTypeToken(SemanticExpression.RuntimeIntrinsic meta, out TypeKey type)
    {
        if (meta.Type is TypeConstraint.ManagedValue { Type: var valType } && !string.IsNullOrEmpty(valType.Name))
        {
            type = valType;
            return true;
        }

        if (meta.Type is TypeConstraint.ManagedReference { Type: { } refType }
            && !string.IsNullOrEmpty(refType.Name)
            && !(refType.Namespace == "System" && refType.Name == "Type"))
        {
            type = refType;
            return true;
        }

        string? raw = null;
        if (meta.Name.StartsWith("metadata.type:", StringComparison.Ordinal))
        {
            raw = meta.Name["metadata.type:".Length..].Trim();
        }
        else if (meta.Name.StartsWith("typeof:", StringComparison.Ordinal))
        {
            raw = meta.Name["typeof:".Length..].Trim();
        }

        if (!string.IsNullOrEmpty(raw))
        {
            return TryParseTokenString(raw, out type);
        }

        type = default;
        return false;
    }

    private static bool TryParseTokenString(string raw, out TypeKey type)
    {
        raw = raw.Trim();
        if (raw.Length == 0)
        {
            type = default;
            return false;
        }

        // 先按顶层 ':' 拆出程序集前缀（例如 "Assembly.dll:Ns.Box`1<System.Int32>"）
        var assembly = string.Empty;
        var body = raw;
        var depth = 0;
        for (var i = 0; i < raw.Length; i++)
        {
            switch (raw[i])
            {
                case '<' or '[':
                    depth++;
                    break;
                case '>' or ']':
                    depth = Math.Max(0, depth - 1);
                    break;
                case ':' when depth == 0:
                    assembly = raw[..i].Trim();
                    body = raw[(i + 1)..].Trim();
                    i = raw.Length;
                    break;
            }
        }

        // 若末尾带泛型实参列表 <...>，从外层剥出并递归解析每个实参
        ImmutableArray<TypeKey> args = default;
        var head = body;
        if (body.Length >= 3 && body[^1] == '>')
        {
            var angleDepth = 0;
            for (var i = body.Length - 1; i >= 0; i--)
            {
                if (body[i] == '>')
                {
                    angleDepth++;
                }
                else if (body[i] == '<')
                {
                    angleDepth--;
                    if (angleDepth == 0)
                    {
                        var candidateHead = body[..i].Trim();
                        var argText = body[(i + 1)..^1];
                        if (candidateHead.Length > 0 && argText.Length > 0)
                        {
                            var argList = ImmutableArray.CreateBuilder<TypeKey>();
                            var parsedAll = true;
                            foreach (var part in SplitTopLevelTypeArguments(argText))
                            {
                                if (TryParseTokenString(part, out var argKey))
                                {
                                    argList.Add(argKey);
                                }
                                else
                                {
                                    parsedAll = false;
                                    break;
                                }
                            }

                            if (parsedAll && argList.Count > 0)
                            {
                                head = candidateHead;
                                args = argList.ToImmutable();
                            }
                        }

                        break;
                    }
                }
            }
        }

        // 只在头部的顶层 '.' 拆分命名空间与类型名（兼容嵌套类型 '/' 与泛型 arity '`1'）
        var dot = head.LastIndexOf('.');
        var ns = dot > 0 ? head[..dot] : string.Empty;
        var name = dot > 0 ? head[(dot + 1)..] : head;
        type = new TypeKey(assembly, ns, name, args);
        return true;
    }

    private static IEnumerable<string> SplitTopLevelTypeArguments(string text)
    {
        var depth = 0;
        var start = 0;
        for (var i = 0; i < text.Length; i++)
        {
            switch (text[i])
            {
                case '<' or '[':
                    depth++;
                    break;
                case '>' or ']':
                    depth = Math.Max(0, depth - 1);
                    break;
                case ',' when depth == 0:
                    yield return text[start..i];
                    start = i + 1;
                    break;
            }
        }

        yield return text[start..];
    }

    public static bool IsStackAlignmentMask(long mask) =>
        mask is -16L or -8L or -32L
            or 0x1_FFFF_FFF0L // 8589934576L（ARM64 ubfiz/and 33-bit mask）
            or 0xFFFF_FFF0L
            or 0x7FFF_FFF0L
            or unchecked((long)0xFFFF_FFFF_FFFF_FFF0UL);

    public bool IsSymAddrUnmodifiedAtUse(
        SemanticExpression rootAddrExpr,
        SymAddr symAddr,
        (int Block, int Index)? useSite)
    {
        HashSet<int>? mutableDeps = null;
        void CollectMutableDeps(SemanticExpression? expr)
        {
            if (expr is null)
            {
                return;
            }

            foreach (var n in SemanticExpressionWalk.All(expr))
            {
                if (n is SemanticExpression.Local loc
                    && _allDefinitions.TryGetValue(loc.Id, out var defs)
                    && defs.Count > 1)
                {
                    (mutableDeps ??= []).Add(loc.Id);
                }
            }
        }

        CollectMutableDeps(symAddr.Root?.Anchor);
        if (!symAddr.Terms.IsDefaultOrEmpty)
        {
            foreach (var term in symAddr.Terms)
            {
                CollectMutableDeps(term.Variable.CanonicalExpr);
            }
        }

        if (mutableDeps is null || mutableDeps.Count == 0)
        {
            return true;
        }

        // 若地址表达式在当前使用点是内联展开的（没有经由多定义缓存局部跨块搬运），则依赖变量在当前点即时求值，天然有效。
        int? cachedAddrLocalId = null;
        foreach (var n in SemanticExpressionWalk.All(rootAddrExpr))
        {
            if (n is SemanticExpression.Local loc
                && _localSymAddresses.ContainsKey(loc.Id)
                && !mutableDeps.Contains(loc.Id))
            {
                cachedAddrLocalId = loc.Id;
                break;
            }
        }

        if (cachedAddrLocalId is not { } targetAddrLocal)
        {
            return true;
        }

        if (useSite is not (var useBlockId, var useStmtIdx))
        {
            return false;
        }

        var blockMap = Method.Blocks.ToDictionary(b => b.Id);
        if (!blockMap.TryGetValue(useBlockId, out var startBlock))
        {
            return false;
        }

        var cfg = SemanticCfg.Build(Method);
        var visited = new HashSet<int>();
        var queue = new Queue<(int BlockId, int MaxExclusive)>();
        queue.Enqueue((useBlockId, Math.Min(useStmtIdx, startBlock.Statements.Length)));

        while (queue.Count > 0)
        {
            var (curBlkId, maxExcl) = queue.Dequeue();
            if (!blockMap.TryGetValue(curBlkId, out var curBlk))
            {
                return false;
            }

            var hitAddrDef = false;
            for (var i = maxExcl - 1; i >= 0; i--)
            {
                var st = curBlk.Statements[i];
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLoc }
                    && assignedLoc.Id == targetAddrLocal)
                {
                    hitAddrDef = true;
                    break;
                }

                if (SemanticVariableWrites.Of(st).Locals.Overlaps(mutableDeps))
                {
                    return false;
                }
            }

            if (hitAddrDef)
            {
                continue;
            }

            if (curBlkId == Method.EntryBlockId)
            {
                return false;
            }

            var preds = cfg.PredecessorsOf(curBlkId, includeExceptions: true);
            if (preds.IsDefaultOrEmpty)
            {
                return false;
            }

            foreach (var pId in preds)
            {
                if (visited.Add(pId) && blockMap.TryGetValue(pId, out var pBlk))
                {
                    queue.Enqueue((pId, pBlk.Statements.Length));
                }
            }
        }

        return true;
    }

    public static SemanticExpression PeelAddressCasts(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "bit_cast" or "to_pointer" or "from_pointer",
                Operand: var inner
            })
        {
            current = inner;
        }

        return current;
    }

    public static SemanticExpression PeelIntCasts(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                Operand: var inner
            })
        {
            current = inner;
        }

        return current;
    }

    private bool IsStackPointerName(string? name) =>
        AbiDescriptor.IsStackPointerRegister(name)
        || string.Equals(name, $"{AbiDescriptor.StackPointerRegister}#0", StringComparison.OrdinalIgnoreCase);

    private bool IsFramePointerName(string? name) =>
        !string.IsNullOrWhiteSpace(name)
        && (string.Equals(name, AbiDescriptor.FramePointerRegister, StringComparison.OrdinalIgnoreCase)
            || (AbiDescriptor.Architecture == TargetArchitecture.Arm64
                && (string.Equals(name, "x29", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(name, "fp", StringComparison.OrdinalIgnoreCase))));

    private bool IsStackPointerUnknown(SemanticExpression.Unknown unknown) =>
        SemanticAbi.TryGetEntryRegister(unknown, out var register) && IsStackPointerName(register);

    private bool IsFramePointerUnknown(SemanticExpression.Unknown unknown) =>
        SemanticAbi.TryGetEntryRegister(unknown, out var register) && IsFramePointerName(register);
}
