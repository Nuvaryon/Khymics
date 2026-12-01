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
    private readonly Dictionary<int, SemanticAllocaSite> _allocasByLocal = [];
    private readonly Dictionary<int, SemanticAllocaSite> _allocasBySite = [];
    private readonly Dictionary<int, SemanticExpression> _singleDefinitions;
    private readonly Dictionary<int, int> _definitionCounts;

    private JointAnalysisState(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa,
        Dictionary<int, SemanticExpression> singleDefinitions,
        Dictionary<int, int> definitionCounts)
    {
        Method = method;
        Fields = fields;
        Abi = abi;
        MemorySsa = memorySsa;
        _singleDefinitions = singleDefinitions;
        _definitionCounts = definitionCounts;
    }

    public SemanticMethod Method { get; }

    public IInstanceFieldLookup? Fields { get; }

    public IAbiLayoutClassifier? Abi { get; }

    public BytePartitionedMemorySsa? MemorySsa { get; }

    public IReadOnlyDictionary<int, LinearAddress> LocalAddresses => _localAddresses;

    public IReadOnlyDictionary<int, SemanticAllocaSite> AllocasBySite => _allocasBySite;

    public IReadOnlyDictionary<int, SemanticAllocaSite> AllocasByLocal => _allocasByLocal;

    public IReadOnlyDictionary<int, SemanticExpression> SingleDefinitions => _singleDefinitions;

    public int DefinitionCount(int localId) => _definitionCounts.GetValueOrDefault(localId);

    public static JointAnalysisState Build(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var singleDefs = new Dictionary<int, SemanticExpression>();
        var defCounts = new Dictionary<int, int>();
        var multi = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    var count = defCounts.GetValueOrDefault(target.Id) + 1;
                    defCounts[target.Id] = count;
                    if (count == 1)
                    {
                        singleDefs[target.Id] = value;
                    }
                    else
                    {
                        singleDefs.Remove(target.Id);
                        multi.Add(target.Id);
                    }
                }
            }
        }

        var state = new JointAnalysisState(method, fields, abi, memorySsa, singleDefs, defCounts);
        state.SolveLinearAddresses();
        return state;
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

        switch (expression)
        {
            case SemanticExpression.Local local when _localAddresses.TryGetValue(local.Id, out address):
                return true;

            case SemanticExpression.Local local when IsStackPointerName(local.PreferredName):
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            case SemanticExpression.Unknown unknown when IsStackPointerUnknown(unknown):
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            case SemanticExpression.RuntimeIntrinsic { Name: "sp#0" }:
                address = new LinearAddress(LinearAddressKind.StaticFrame, 0, 0);
                return true;

            case SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var rhs } bin:
                if (TryResolveAddress(lhs, out var lhsAddr) && SemanticConstants.TryInt64(rhs, out var delta))
                {
                    address = lhsAddr with { Offset = lhsAddr.Offset + (bin.Operator == "+" ? delta : -delta) };
                    return true;
                }

                if (bin.Operator == "+"
                    && TryResolveAddress(rhs, out var rhsAddr)
                    && SemanticConstants.TryInt64(lhs, out var lhsDelta))
                {
                    address = rhsAddr with { Offset = rhsAddr.Offset + lhsDelta };
                    return true;
                }

                return false;

            case SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrAdd or SemanticIntrinsicKind.PtrSubtract, Arguments: [var lhs, var rhs] } ptr:
                if (TryResolveAddress(lhs, out var ptrBase) && SemanticConstants.TryInt64(rhs, out var ptrDelta))
                {
                    address = ptrBase with
                    {
                        Offset = ptrBase.Offset + (ptr.Kind == SemanticIntrinsicKind.PtrAdd ? ptrDelta : -ptrDelta)
                    };
                    return true;
                }

                return false;

            default:
                return false;
        }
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

    private void SolveLinearAddresses()
    {
        var nextAllocaId = 1;

        // 单调不动点：传播 StaticFrame 偏移链与任意深度的 DynamicAlloca 链（如 __f__AnonymousType0.ToString 的 9 层链）
        for (var round = 0; round < 16; round++)
        {
            var changed = false;
            foreach (var (localId, rhs) in _singleDefinitions)
            {
                if (_localAddresses.ContainsKey(localId))
                {
                    continue;
                }

                var peeled = PeelAddressCasts(rhs);

                // 1. 直接线性位移：base ± const
                if (TryResolveAddress(peeled, out var resolved))
                {
                    _localAddresses[localId] = resolved;
                    changed = true;
                    continue;
                }

                // 2. 动态栈分配：base - aligned(sizeof(T))
                if (peeled is SemanticExpression.Binary { Operator: "-", Left: var baseExpr, Right: var sizeExpr }
                    || peeled is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.PtrSubtract, Arguments: [var baseExpr2, var sizeExpr2] }
                        && (baseExpr = baseExpr2) is not null
                        && (sizeExpr = sizeExpr2) is not null)
                {
                    if (TryExtractAlignedSizeOf(sizeExpr, out var elemType, out var rawSize)
                        && IsAllocaChainAnchor(baseExpr, out var parentSiteId))
                    {
                        var siteId = nextAllocaId++;
                        var site = new SemanticAllocaSite(siteId, localId, elemType, rawSize, parentSiteId);
                        _allocasByLocal[localId] = site;
                        _allocasBySite[siteId] = site;
                        _localAddresses[localId] = new LinearAddress(LinearAddressKind.DynamicAlloca, siteId, 0, elemType);
                        changed = true;
                    }
                }
            }

            if (!changed)
            {
                break;
            }
        }
    }

    private bool IsAllocaChainAnchor(SemanticExpression baseExpr, out int? parentSiteId)
    {
        parentSiteId = null;
        baseExpr = PeelAddressCasts(baseExpr);

        if (TryResolveAddress(baseExpr, out var resolved))
        {
            if (resolved.Kind == LinearAddressKind.StaticFrame)
            {
                return true;
            }

            if (resolved.Kind == LinearAddressKind.DynamicAlloca && resolved.Offset == 0)
            {
                parentSiteId = resolved.RootId;
                return true;
            }
        }

        // 未定义局部值（例如 SSA 未绑定 sp 入口锚点，在发射前仍是零定义的 Local，发射后打印为 Unknown("未定义局部值 N")）作为首层 alloca 基址
        if (baseExpr is SemanticExpression.Local undefBase && DefinitionCount(undefBase.Id) == 0)
        {
            return true;
        }

        if (baseExpr is SemanticExpression.Unknown unknown
            && (IsStackPointerUnknown(unknown)
                || unknown.Reason.Contains("未定义局部值", StringComparison.Ordinal)))
        {
            return true;
        }

        return false;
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
            if (SemanticConstants.TryInt64(right, out var rightMask) && IsStackAlignmentMask(rightMask))
            {
                sumSide = left;
            }
            else if (SemanticConstants.TryInt64(left, out var leftMask) && IsStackAlignmentMask(leftMask))
            {
                sumSide = right;
            }

            if (sumSide is not null)
            {
                sumSide = PeelIntCasts(sumSide);
                if (sumSide is SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b })
                {
                    SemanticExpression? inner = null;
                    if (SemanticConstants.TryInt64(b, out var rb) && rb is 15 or 7 or 31)
                    {
                        inner = a;
                    }
                    else if (SemanticConstants.TryInt64(a, out var la) && la is 15 or 7 or 31)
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
            var dot = raw.LastIndexOf('.');
            type = dot > 0
                ? new TypeKey(string.Empty, raw[..dot], raw[(dot + 1)..])
                : new TypeKey(string.Empty, string.Empty, raw);
            return true;
        }

        type = default;
        return false;
    }

    public static bool IsStackAlignmentMask(long mask) =>
        mask is -16L or -8L or -32L
            or 0x1_FFFF_FFF0L // 8589934576L（ARM64 ubfiz/and 33-bit mask）
            or 0xFFFF_FFF0L
            or 0x7FFF_FFF0L
            or unchecked((long)0xFFFF_FFFF_FFFF_FFF0UL);

    public static SemanticExpression PeelAddressCasts(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "bit_cast",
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

    private static bool IsStackPointerName(string? name) =>
        string.Equals(name, "sp", StringComparison.OrdinalIgnoreCase)
        || string.Equals(name, "sp#0", StringComparison.OrdinalIgnoreCase)
        || string.Equals(name, "x29", StringComparison.OrdinalIgnoreCase);

    private static bool IsStackPointerUnknown(SemanticExpression.Unknown unknown) =>
        unknown.Reason.Contains("sp#0", StringComparison.OrdinalIgnoreCase)
        || unknown.Reason.Contains("live-in sp", StringComparison.OrdinalIgnoreCase);
}
