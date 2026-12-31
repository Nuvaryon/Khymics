using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 统一符号地址根种类（<c>SPEC.md §3.3.1</c>）。
/// </summary>
public enum SymRootKind : byte
{
    FrameCanonical = 0,
    AllocaBlock = 1,
    Param = 2,
    LocalObject = 3,
    ArrayData = 4,
    SpanData = 5,
    NativeBuffer = 6,
    StaticFields = 7,
    Rodata = 8,
    MetadataSlot = 9,
}

/// <summary>
/// 规范化的符号地址根（支持值相等与跨分支单调 <c>Join</c>）。
/// </summary>
public sealed record SymRoot(
    SymRootKind Kind,
    int Id = 0,
    ulong VirtualAddress = 0,
    TypeKey? Type = null,
    SemanticExpression? Anchor = null,
    int HeaderBytes = 0,
    int Rank = 1)
{
    public static SymRoot FrameCanonical { get; } = new(SymRootKind.FrameCanonical, 0);

    public static SymRoot Alloca(int siteId, TypeKey? elemType = null) =>
        new(SymRootKind.AllocaBlock, siteId, 0, elemType);

    public static SymRoot Parameter(int paramIndex, TypeKey? type = null, SemanticExpression? anchor = null) =>
        new(SymRootKind.Param, paramIndex, 0, type, anchor);

    public static SymRoot Object(int localId, TypeKey? objType = null, SemanticExpression? anchor = null) =>
        new(SymRootKind.LocalObject, localId, 0, objType, anchor);

    public static SymRoot Array(SemanticExpression arrayExpr, TypeKey elemType, int headerBytes, int rank = 1) =>
        new(SymRootKind.ArrayData, StableAnchorId(arrayExpr), 0, elemType, arrayExpr, headerBytes, rank);

    public static SymRoot Span(SemanticExpression? ownerExpr, TypeKey elemType) =>
        new(SymRootKind.SpanData, ownerExpr is null ? 0 : StableAnchorId(ownerExpr), 0, elemType, ownerExpr);

    public static SymRoot Native(SemanticExpression ownerExpr, TypeKey elemType) =>
        new(SymRootKind.NativeBuffer, StableAnchorId(ownerExpr), 0, elemType, ownerExpr);

    public static SymRoot Static(TypeKey ownerType, ulong slotVa = 0) =>
        new(SymRootKind.StaticFields, 0, slotVa, ownerType);

    public static SymRoot Rodata(ulong virtualAddress) =>
        new(SymRootKind.Rodata, 0, virtualAddress);

    public static SymRoot MetadataSlot(ulong slotVa, TypeKey? resolvedType = null) =>
        new(SymRootKind.MetadataSlot, 0, slotVa, resolvedType);

    private static int StableAnchorId(SemanticExpression expr) => expr switch
    {
        SemanticExpression.Local loc => loc.Id,
        SemanticExpression.Parameter p => -1000 - p.Index,
        _ => 0
    };

    public bool SameRoot(SymRoot? other)
    {
        if (ReferenceEquals(this, other))
        {
            return true;
        }

        if (other is null || Kind != other.Kind || Id != other.Id || VirtualAddress != other.VirtualAddress
            || HeaderBytes != other.HeaderBytes || Rank != other.Rank)
        {
            return false;
        }

        if (Type.HasValue != other.Type.HasValue)
        {
            return false;
        }

        if (Type is { } t1 && other.Type is { } t2 && !t1.Equals(t2))
        {
            return false;
        }

        if (Kind is SymRootKind.FrameCanonical or SymRootKind.AllocaBlock or SymRootKind.Param
            or SymRootKind.StaticFields or SymRootKind.Rodata or SymRootKind.MetadataSlot)
        {
            return true;
        }

        if (Id != 0)
        {
            return true;
        }

        return Anchor is not null && other.Anchor is not null
            && SemanticDefinitions.StructurallyEqual(Anchor, other.Anchor);
    }
}

/// <summary>
/// 符号线性项中的下标原子：既可以是剥离位宽扩展包装后的规范标量表达式，也可以是自然循环上的递推链（SCEV AddRec <c>{Base, +, Step}_L</c>）。
/// </summary>
public sealed record SymIndexVar(
    SemanticExpression CanonicalExpr,
    bool IsAddRec = false,
    int LoopHeaderId = -1,
    long AddRecStartConst = 0,
    long AddRecStep = 0)
{
    public string CanonicalKey { get; } = BuildKey(CanonicalExpr, IsAddRec, LoopHeaderId, AddRecStartConst, AddRecStep);

    private static string BuildKey(
        SemanticExpression expr,
        bool isAddRec,
        int loopHeader,
        long start,
        long step)
    {
        var head = expr switch
        {
            SemanticExpression.Local loc => $"L:{loc.Id}",
            SemanticExpression.Parameter p => $"P:{p.Index}",
            SemanticExpression.Field { IsStatic: true, Key: var fk } => $"SF:{fk.DeclaringType.FullName}.{fk.Name}",
            SemanticExpression.Field { IsStatic: false, Key: var fk, Receiver: SemanticExpression.Local rLoc } => $"F:L{rLoc.Id}.{fk.Name}",
            SemanticExpression.Field { IsStatic: false, Key: var fk, Receiver: SemanticExpression.Parameter rParam } => $"F:P{rParam.Index}.{fk.Name}",
            _ => $"E:{SemanticDump.Expression(expr)}"
        };
        return isAddRec ? $"{head}@loop{loopHeader}[{start},+{step}]" : head;
    }

    public bool SameVar(SymIndexVar other) =>
        string.Equals(CanonicalKey, other.CanonicalKey, StringComparison.Ordinal);
}

/// <summary>符号地址中的单条线性项 <c>Stride * Variable</c>（<c>Stride != 0</c>）。</summary>
public readonly record struct SymScaledTerm(long Stride, SymIndexVar Variable);

/// <summary>
/// 第一域符号仿射与 SCEV 地址元素：
/// <c>SymAddr = Root + Displacement + Σ_{k=1}^m Stride_k * Variable_k</c>（<c>m &lt;= 4</c>）。
/// 当 <see cref="Root"/> 为 <see langword="null"/> 时表示纯整数/偏移仿射表达式。
/// </summary>
public sealed record SymAddr(
    SymRoot? Root,
    long Displacement,
    ImmutableArray<SymScaledTerm> Terms,
    int KnownAlignment = 1)
{
    public const int MaxLinearTerms = 4;

    public static SymAddr ZeroScalar { get; } = new(null, 0, [], KnownAlignment: 64);

    public static SymAddr ConstantScalar(long value) =>
        new(null, value, [], KnownAlignment: ComputeConstantAlignment(value));

    public static SymAddr FromRoot(SymRoot root, long displacement = 0, int alignment = 1) =>
        new(root, displacement, [], KnownAlignment: Math.Max(1, alignment));

    public bool IsConstantOffsetFromRoot => Root is not null && Terms.IsDefaultOrEmpty;

    public bool IsPureConstantScalar => Root is null && Terms.IsDefaultOrEmpty;

    public bool SameAddress(SymAddr? other)
    {
        if (ReferenceEquals(this, other))
        {
            return true;
        }

        if (other is null || Displacement != other.Displacement)
        {
            return false;
        }

        if ((Root is null) != (other.Root is null))
        {
            return false;
        }

        if (Root is not null && !Root.SameRoot(other.Root))
        {
            return false;
        }

        var a = Terms.IsDefault ? [] : Terms;
        var b = other.Terms.IsDefault ? [] : other.Terms;
        if (a.Length != b.Length)
        {
            return false;
        }

        for (var i = 0; i < a.Length; i++)
        {
            if (a[i].Stride != b[i].Stride || !a[i].Variable.SameVar(b[i].Variable))
            {
                return false;
            }
        }

        return true;
    }

    public bool TryConstantDifference(SymAddr other, out long byteDelta)
    {
        byteDelta = 0;
        if ((Root is null) != (other.Root is null))
        {
            return false;
        }

        if (Root is not null && !Root.SameRoot(other.Root))
        {
            return false;
        }

        var a = Terms.IsDefault ? [] : Terms;
        var b = other.Terms.IsDefault ? [] : other.Terms;
        if (a.Length != b.Length)
        {
            return false;
        }

        for (var i = 0; i < a.Length; i++)
        {
            if (a[i].Stride != b[i].Stride || !a[i].Variable.SameVar(b[i].Variable))
            {
                return false;
            }
        }

        var diff = (Int128)Displacement - other.Displacement;
        if (diff < long.MinValue || diff > long.MaxValue)
        {
            return false;
        }

        byteDelta = (long)diff;
        return true;
    }

    internal static int ComputeConstantAlignment(long value)
    {
        if (value == 0)
        {
            return 64;
        }

        var bit = value & -value;
        return bit is > 0 and <= 64 ? (int)bit : 64;
    }
}

/// <summary>
/// 符号地址单调格单元：<c>Unreachable (⊥) ⊏ Exact(SymAddr) ⊏ Top (⊤)</c>。
/// </summary>
public readonly record struct SymAddrCell(SymAddr? Address, bool IsReachable, bool IsTop)
{
    public static SymAddrCell Bottom { get; } = new(null, IsReachable: false, IsTop: false);

    public static SymAddrCell Top { get; } = new(null, IsReachable: true, IsTop: true);

    public static SymAddrCell Exact(SymAddr addr) => new(addr, IsReachable: true, IsTop: false);

    public bool HasExactAddress => IsReachable && !IsTop && Address is not null;

    public static SymAddrCell Join(in SymAddrCell left, in SymAddrCell right)
    {
        if (!left.IsReachable)
        {
            return right;
        }

        if (!right.IsReachable)
        {
            return left;
        }

        if (left.IsTop || right.IsTop || left.Address is null || right.Address is null)
        {
            return Top;
        }

        return left.Address.SameAddress(right.Address) ? left : Top;
    }
}

/// <summary>
/// <c>Span&lt;T&gt;</c> / <c>ReadOnlySpan&lt;T&gt;</c> 双字段代数表示 <c>(Ptr, Length)</c>（<c>SPEC.md §3.3.2 #4</c>）。
/// </summary>
public sealed record SymSpanValue(
    SymAddr Pointer,
    SemanticExpression? Length,
    TypeKey ElementType,
    bool IsReadOnly);

/// <summary>
/// 统一符号地址与 SCEV 代数求解引擎（Domain 1）：
/// <list type="number">
/// <item>仿射闭包（<c>Add</c>、<c>Sub</c> 同根相消、<c>Scale</c>、对齐掩码 <c>&amp; ~15</c> 与低位或 <c>| imm</c>、非字面零折叠）；</item>
/// <item>欧几里得向下整除（Euclidean Floor Division）循环归纳游标投影，根治结构体数组中间字段停靠及负位移访问残留；</item>
/// <item>多维数组下标多项式因式分解（<c>T[,]</c>, <c>T[,,]</c>, <c>T[,,,]</c>）；</item>
/// <item><c>Span&lt;T&gt;</c> / <c>ReadOnlySpan&lt;T&gt;</c> 双字段代数、跨分支 <c>StaticFields(T) + off</c> 汇合、分裂 <c>adrp</c> 4K 页恢复与 <c>.rodata</c> 常量表提升。</item>
/// </list>
/// </summary>
public static partial class SymbolicAddressLattice
{
    /// <summary>
    /// 欧几里得向下整除（<c>divisor &gt; 0</c>）：
    /// 严格保证 <c>dividend == Quotient * divisor + Remainder</c> 且 <c>0 &lt;= Remainder &lt; divisor</c>（含负被除数！）。
    /// </summary>
    public static (long Quotient, long Remainder) EuclideanDivRem(long dividend, long divisor)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(divisor);
        var q = dividend / divisor;
        var r = dividend % divisor;
        if (r < 0)
        {
            q--;
            r += divisor;
        }

        return (q, r);
    }

    public static SymAddr? Add(SymAddr? left, SymAddr? right)
    {
        if (left is null || right is null)
        {
            return null;
        }

        if (left.Root is not null && right.Root is not null)
        {
            return null;
        }

        var sumDisp = (Int128)left.Displacement + right.Displacement;
        if (sumDisp < long.MinValue || sumDisp > long.MaxValue)
        {
            return null;
        }

        var root = left.Root ?? right.Root;
        var merged = MergeLinearTerms(left.Terms, right.Terms, negateRight: false);
        if (merged is null)
        {
            return null;
        }

        var align = GreatestCommonPowerOfTwo(left.KnownAlignment, right.KnownAlignment);
        return new SymAddr(root, (long)sumDisp, merged.Value, align);
    }

    public static SymAddr? Sub(SymAddr? left, SymAddr? right)
    {
        if (left is null || right is null)
        {
            return null;
        }

        SymRoot? resultRoot;
        if (left.Root is not null && right.Root is not null)
        {
            // 同根相减消去基址，退化为纯标量字节差（如指针差循环边界 `(endPtr - curPtr) >> shift`）！
            if (!left.Root.SameRoot(right.Root))
            {
                return null;
            }

            resultRoot = null;
        }
        else if (right.Root is not null)
        {
            return null;
        }
        else
        {
            resultRoot = left.Root;
        }

        var diffDisp = (Int128)left.Displacement - right.Displacement;
        if (diffDisp < long.MinValue || diffDisp > long.MaxValue)
        {
            return null;
        }

        var merged = MergeLinearTerms(left.Terms, right.Terms, negateRight: true);
        if (merged is null)
        {
            return null;
        }

        var align = GreatestCommonPowerOfTwo(left.KnownAlignment, right.KnownAlignment);
        return new SymAddr(resultRoot, (long)diffDisp, merged.Value, align);
    }

    public static SymAddr? Scale(SymAddr? scalar, long factor)
    {
        if (scalar is null || scalar.Root is not null)
        {
            return null;
        }

        if (factor == 0)
        {
            return SymAddr.ZeroScalar;
        }

        var scaledDisp = (Int128)scalar.Displacement * factor;
        if (scaledDisp < long.MinValue || scaledDisp > long.MaxValue)
        {
            return null;
        }

        if (scalar.Terms.IsDefaultOrEmpty)
        {
            return SymAddr.ConstantScalar((long)scaledDisp);
        }

        var builder = ImmutableArray.CreateBuilder<SymScaledTerm>(scalar.Terms.Length);
        foreach (var term in scalar.Terms)
        {
            var nextStride = (Int128)term.Stride * factor;
            if (nextStride < long.MinValue || nextStride > long.MaxValue)
            {
                return null;
            }

            if (nextStride != 0)
            {
                builder.Add(new SymScaledTerm((long)nextStride, term.Variable));
            }
        }

        var factorAlign = SymAddr.ComputeConstantAlignment(factor);
        var align = (int)Math.Min(64L, (long)scalar.KnownAlignment * factorAlign);
        return new SymAddr(null, (long)scaledDisp, builder.ToImmutable(), Math.Max(1, align));
    }

    private static ImmutableArray<SymScaledTerm>? MergeLinearTerms(
        ImmutableArray<SymScaledTerm> left,
        ImmutableArray<SymScaledTerm> right,
        bool negateRight)
    {
        var a = left.IsDefault ? [] : left;
        var b = right.IsDefault ? [] : right;
        if (a.Length == 0 && b.Length == 0)
        {
            return [];
        }

        var map = new Dictionary<string, (long Stride, SymIndexVar Var)>(StringComparer.Ordinal);
        foreach (var t in a)
        {
            map[t.Variable.CanonicalKey] = (t.Stride, t.Variable);
        }

        foreach (var t in b)
        {
            var delta = negateRight ? -(Int128)t.Stride : t.Stride;
            if (map.TryGetValue(t.Variable.CanonicalKey, out var existing))
            {
                var combined = (Int128)existing.Stride + delta;
                if (combined < long.MinValue || combined > long.MaxValue)
                {
                    return null;
                }

                if (combined == 0)
                {
                    map.Remove(t.Variable.CanonicalKey);
                }
                else
                {
                    map[t.Variable.CanonicalKey] = ((long)combined, existing.Var);
                }
            }
            else if (delta != 0)
            {
                if (delta < long.MinValue || delta > long.MaxValue)
                {
                    return null;
                }

                map[t.Variable.CanonicalKey] = ((long)delta, t.Variable);
            }
        }

        if (map.Count > SymAddr.MaxLinearTerms)
        {
            return null;
        }

        return [.. map.OrderBy(kv => kv.Key, StringComparer.Ordinal).Select(kv => new SymScaledTerm(kv.Value.Stride, kv.Value.Var))];
    }

    private static int GreatestCommonPowerOfTwo(int a, int b)
    {
        var pa = a > 0 ? (a & -a) : 1;
        var pb = b > 0 ? (b & -b) : 1;
        return Math.Max(1, Math.Min(pa, pb));
    }

    /// <summary>
    /// 代数折叠编译期可证为精确整数常量的表达式（包括非字面默认位移 <c>(long)(int)Default(i32) &lt;&lt; 3 == 0L</c>、<c>x - x == 0</c> 等）。
    /// </summary>
    public static bool TryEvaluateConstantInt64(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression>? singleDefs,
        out long value,
        int depth = 0)
    {
        value = 0;
        if (expression is null || depth > 12)
        {
            return false;
        }

        if (SemanticConstants.TryInt64(expression, out value))
        {
            return true;
        }

        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true } defIntr
                when defIntr.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.NativePointer
                    or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Int64" or "UInt64" or "Int16" or "UInt16" or "Byte" or "SByte" or "Boolean" or "IntPtr" or "UIntPtr" } }:
                value = 0;
                return true;

            case SemanticExpression.Local loc when singleDefs is not null
                && singleDefs.TryGetValue(loc.Id, out var def)
                && !ReferenceEquals(def, expression):
                return TryEvaluateConstantInt64(def, singleDefs, out value, depth + 1);

            case SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" or "zext" or "sext" or "trunc",
                Operand: var inner,
                Type: var uType
            } unary:
            {
                if (!TryEvaluateConstantInt64(inner, singleDefs, out var innerVal, depth + 1))
                {
                    return false;
                }

                if (uType is TypeConstraint.Integer { Width: > 0 and < 64 and var bits, Signedness: var sign })
                {
                    var mask = (1UL << bits) - 1UL;
                    var masked = unchecked((ulong)innerVal) & mask;
                    if ((unary.Operator is "sign_extend" or "sext" || sign == Signedness.Signed)
                        && (masked & (1UL << (bits - 1))) != 0)
                    {
                        value = unchecked((long)(masked | ~mask));
                    }
                    else
                    {
                        value = unchecked((long)masked);
                    }

                    return true;
                }

                value = innerVal;
                return true;
            }

            case SemanticExpression.Unary { Operator: "-", Operand: var negInner }:
                if (TryEvaluateConstantInt64(negInner, singleDefs, out var negVal, depth + 1))
                {
                    value = unchecked(-negVal);
                    return true;
                }
                return false;

            case SemanticExpression.Unary { Operator: "~", Operand: var notInner }:
                if (TryEvaluateConstantInt64(notInner, singleDefs, out var notVal, depth + 1))
                {
                    value = ~notVal;
                    return true;
                }
                return false;

            case SemanticExpression.Binary bin:
            {
                var hasLeft = TryEvaluateConstantInt64(bin.Left, singleDefs, out var lv, depth + 1);
                var hasRight = TryEvaluateConstantInt64(bin.Right, singleDefs, out var rv, depth + 1);
                if (bin.Operator is "*" && ((hasLeft && lv == 0 && !EvaluationEffects.AnyObservable(bin.Right))
                    || (hasRight && rv == 0 && !EvaluationEffects.AnyObservable(bin.Left))))
                {
                    value = 0;
                    return true;
                }

                if (bin.Operator is "&" && ((hasLeft && lv == 0 && !EvaluationEffects.AnyObservable(bin.Right))
                    || (hasRight && rv == 0 && !EvaluationEffects.AnyObservable(bin.Left))))
                {
                    value = 0;
                    return true;
                }

                if (bin.Operator is "<<" or ">>" or ">>>" or ">>u" or "lsr" or "asr"
                    && hasLeft && lv == 0 && !EvaluationEffects.AnyObservable(bin.Right))
                {
                    value = 0;
                    return true;
                }

                if (!hasLeft || !hasRight)
                {
                    return false;
                }

                switch (bin.Operator)
                {
                    case "+" or "add":
                        value = unchecked(lv + rv);
                        return true;
                    case "-" or "sub":
                        value = unchecked(lv - rv);
                        return true;
                    case "*" or "mul":
                        value = unchecked(lv * rv);
                        return true;
                    case "&" or "and":
                        value = lv & rv;
                        return true;
                    case "|" or "or":
                        value = lv | rv;
                        return true;
                    case "^" or "xor":
                        value = lv ^ rv;
                        return true;
                    case "<<" when rv is >= 0 and < 64:
                        value = lv << (int)rv;
                        return true;
                    case ">>" or "asr" when rv is >= 0 and < 64:
                        value = lv >> (int)rv;
                        return true;
                    case ">>>" or ">>u" or "lsr" when rv is >= 0 and < 64:
                        value = unchecked((long)((ulong)lv >> (int)rv));
                        return true;
                    default:
                        return false;
                }
            }

            default:
                return false;
        }
    }

    /// <summary>
    /// 剥除下标上的 32-&gt;64 位地址抬宽包装（<c>sign_extend</c>、<c>zero_extend</c>、<c>&amp; 0xFFFFFFFF</c>、<c>(long)idx</c>）。
    /// </summary>
    public static SemanticExpression CanonicalizeIndexScalar(SemanticExpression expr, int pointerSize = 8)
    {
        var cur = expr;
        for (var depth = 0; depth < 6; depth++)
        {
            if (cur is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "zext" or "sext" or "cast",
                    Type: TypeConstraint.Integer { Width: 32 or 64 },
                    Operand: { Type: TypeConstraint.Integer { Width: 32 } or TypeConstraint.Enum } inner32
                })
            {
                cur = inner32;
                continue;
            }

            if (pointerSize == 8
                && cur is SemanticExpression.Binary { Operator: "&" or "and" } maskBin)
            {
                if (SemanticConstants.TryInt64(maskBin.Right, out var rm) && rm == 0xFFFFFFFFL
                    && maskBin.Left.Type is TypeConstraint.Integer or TypeConstraint.Enum)
                {
                    cur = maskBin.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(maskBin.Left, out var lm) && lm == 0xFFFFFFFFL
                    && maskBin.Right.Type is TypeConstraint.Integer or TypeConstraint.Enum)
                {
                    cur = maskBin.Right;
                    continue;
                }
            }

            break;
        }

        return cur;
    }

    /// <summary>
    /// 将任意表达式求值为第一域 <see cref="SymAddr"/>（融合 <see cref="JointAnalysisState"/> 的固定栈帧/动态 Alloca/静态存储/参数根）。
    /// </summary>
    public static bool TryEvaluate(
        SemanticExpression? expression,
        JointAnalysisState state,
        out SymAddr address,
        int depth = 0)
    {
        address = default!;
        if (expression is null || depth > 24)
        {
            return false;
        }

        if (TryEvaluateConstantInt64(expression, state.SingleDefinitions, out var constScalar))
        {
            address = SymAddr.ConstantScalar(constScalar);
            return true;
        }

        var peeled = JointAnalysisState.PeelAddressCasts(expression);

        if (state.TryLookupLocalSymAddr(peeled, out var cachedSym))
        {
            address = cachedSym;
            return true;
        }

        switch (peeled)
        {
            case SemanticExpression.Parameter param:
            {
                TypeKey? pType = param.Type switch
                {
                    TypeConstraint.ManagedReference { Type: var r } => r,
                    TypeConstraint.ManagedByRef { Type: var b } => b,
                    TypeConstraint.ManagedValue { Type: var v } => v,
                    TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var pv } } => pv,
                    _ => null
                };
                address = SymAddr.FromRoot(SymRoot.Parameter(param.Index, pType, param), 0, alignment: 1);
                return true;
            }

            case SemanticExpression.Local loc when loc.Type is TypeConstraint.ManagedReference { Type: { } mRefKey }
                && ManagedArrayType.IsArray(mRefKey)
                && ManagedArrayType.TryElement(loc.Type, out var arrElemConstraint)
                && !(state.SingleDefinitions.TryGetValue(loc.Id, out var arrPtrDef)
                    && JointAnalysisState.PeelAddressCasts(arrPtrDef) is SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" }
                        or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback }):
            {
                var elemKey = ExtractConstraintTypeKey(arrElemConstraint);
                var ptrBytes = state.AbiDescriptor.PointerSize;
                var rank = Math.Max(1, ManagedArrayType.RankOf(mRefKey.Name));
                var hdrBytes = rank == 1 ? ManagedArrayType.LayoutFor(ptrBytes).VectorOffset : 0;
                address = SymAddr.FromRoot(SymRoot.Array(loc, elemKey, hdrBytes, rank), 0, alignment: 8);
                return true;
            }

            case SemanticExpression.Local loc when state.SingleDefinitions.TryGetValue(loc.Id, out var def)
                && !state.IsByRefWritten(loc.Id)
                && (!EvaluationEffects.AnyObservable(def)
                    || (JointAnalysisState.PeelAddressCasts(def) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [_, var dSfOffArg] }
                        && state.Fields is IStaticFieldLookup { StaticFieldsDisplacement: { } sfDispDef }
                        && TryEvaluateConstantInt64(dSfOffArg, state.SingleDefinitions, out var dSfOff)
                        && dSfOff == sfDispDef))
                && def is not (SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Call):
            {
                if (TryEvaluate(def, state, out address, depth + 1))
                {
                    return true;
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic klassToken
                when TryExtractTypeTokenKey(klassToken, out var tokenTypeKey):
            {
                address = SymAddr.FromRoot(SymRoot.MetadataSlot(0, tokenTypeKey), 0, alignment: 8);
                return true;
            }

            case SemanticExpression.Binary { Operator: "+" or "add", Left: var addL, Right: var addR }:
            {
                if (TryEvaluateOperandOrScalarIndex(addL, state, depth + 1, out var la)
                    && TryEvaluateOperandOrScalarIndex(addR, state, depth + 1, out var ra)
                    && Add(la, ra) is { } sum)
                {
                    address = sum;
                    return true;
                }

                break;
            }

            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var subL, Right: var subR }:
            {
                if (TryEvaluateOperandOrScalarIndex(subL, state, depth + 1, out var la)
                    && TryEvaluateOperandOrScalarIndex(subR, state, depth + 1, out var ra)
                    && Sub(la, ra) is { } diff)
                {
                    address = diff;
                    return true;
                }

                break;
            }

            case SemanticExpression.Binary { Operator: "<<", Left: var shL, Right: var shR }
                when TryEvaluateConstantInt64(shR, state.SingleDefinitions, out var shAmt) && shAmt is >= 0 and <= 16:
            {
                if (TryEvaluateOperandOrScalarIndex(shL, state, depth + 1, out var inner)
                    && Scale(inner, 1L << (int)shAmt) is { } scaled)
                {
                    address = scaled;
                    return true;
                }

                break;
            }

            case SemanticExpression.Binary { Operator: "*" or "mul", Left: var mulL, Right: var mulR }:
            {
                if (TryEvaluateConstantInt64(mulR, state.SingleDefinitions, out var factorR)
                    && TryEvaluateOperandOrScalarIndex(mulL, state, depth + 1, out var baseL)
                    && Scale(baseL, factorR) is { } scaledR)
                {
                    address = scaledR;
                    return true;
                }

                if (TryEvaluateConstantInt64(mulL, state.SingleDefinitions, out var factorL)
                    && TryEvaluateOperandOrScalarIndex(mulR, state, depth + 1, out var baseR)
                    && Scale(baseR, factorL) is { } scaledL)
                {
                    address = scaledL;
                    return true;
                }

                break;
            }

            case SemanticExpression.Binary { Operator: "|" or "or", Left: var orL, Right: var orR }:
            {
                if (TryFoldAlignedLowBitOr(orL, orR, state, depth + 1, out address)
                    || TryFoldAlignedLowBitOr(orR, orL, state, depth + 1, out address))
                {
                    return true;
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.sbfiz" or "arm64.ubfiz",
                Arguments: [var bfSrc, var lsbArg, var widthArg]
            } when TryEvaluateConstantInt64(lsbArg, state.SingleDefinitions, out var lsb)
                && lsb is >= 0 and <= 16
                && TryEvaluateConstantInt64(widthArg, state.SingleDefinitions, out var widthBits)
                && widthBits == 32:
            {
                if (TryEvaluateOperandOrScalarIndex(bfSrc, state, depth + 1, out var inner)
                    && Scale(inner, 1L << (int)lsb) is { } scaled)
                {
                    address = scaled;
                    return true;
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                Arguments: [var pBase, var pDelta]
            }:
            {
                if (TryEvaluateOperandOrScalarIndex(pBase, state, depth + 1, out var la)
                    && TryEvaluateOperandOrScalarIndex(pDelta, state, depth + 1, out var ra)
                    && Add(la, ra) is { } sum)
                {
                    address = sum;
                    return true;
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.subtract" or "arm64.sub",
                Arguments: [var psBase, var psDelta]
            }:
            {
                if (TryEvaluateOperandOrScalarIndex(psBase, state, depth + 1, out var la)
                    && TryEvaluateOperandOrScalarIndex(psDelta, state, depth + 1, out var ra)
                    && Sub(la, ra) is { } diff)
                {
                    address = diff;
                    return true;
                }

                break;
            }

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var sfKlass, var sfOffArg]
            } sfLoad when state.Fields is IStaticFieldLookup { StaticFieldsDisplacement: { } sfDisp } sfLookup
                && TryEvaluateConstantInt64(sfOffArg, state.SingleDefinitions, out var sfOff)
                && sfOff == sfDisp:
            {
                if (RuntimeStructureQueries.TryStaticStorageOwner(sfLoad, state.SingleDefinitions, sfLookup, state.Method.Method.DeclaringType) is { } directStaticOwner)
                {
                    address = SymAddr.FromRoot(SymRoot.Static(directStaticOwner), 0, alignment: 8);
                    return true;
                }

                var peeledSlot = RuntimeStructureQueries.PeelTypeInfoSlot(sfKlass, state.SingleDefinitions);
                var unwrappedKlass = peeledSlot is SemanticExpression.Local kl && state.SingleDefinitions.TryGetValue(kl.Id, out var kd)
                    ? JointAnalysisState.PeelAddressCasts(kd)
                    : JointAnalysisState.PeelAddressCasts(peeledSlot);
                if (TryExtractTypeTokenKey(unwrappedKlass, out var staticOwnerKey, allowSlotAddress: true)
                    || (TryEvaluate(sfKlass, state, out var klassSym, depth + 1)
                        && klassSym is { IsConstantOffsetFromRoot: true, Displacement: 0, Root: { Kind: SymRootKind.MetadataSlot, Type: { } slotTypeKey } }
                        && (staticOwnerKey = slotTypeKey) != default))
                {
                    address = SymAddr.FromRoot(SymRoot.Static(staticOwnerKey), 0, alignment: 8);
                    return true;
                }

                break;
            }
        }

        if (state.TryResolveAddress(expression, out var linear) && linear.Kind != LinearAddressKind.Unknown)
        {
            address = FromLinearAddress(linear);
            return true;
        }

        return false;
    }

    private static bool TryExtractTypeTokenKey(SemanticExpression expr, out TypeKey typeKey, bool allowSlotAddress = false)
    {
        typeKey = default;
        if (expr is not SemanticExpression.RuntimeIntrinsic klassIntr
            || klassIntr.MarksReference
            || (!allowSlotAddress && klassIntr.IsSlotAddress))
        {
            return false;
        }

        if (BoxingFacts.TypeOf(klassIntr) is { } boxedKey)
        {
            typeKey = boxedKey;
            return true;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(klassIntr.Name, out var asm, out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(asm, fullName) is { } parsedKey
            && !klassIntr.Arguments.Any(EvaluationEffects.AnyObservable))
        {
            typeKey = parsedKey;
            return true;
        }

        if (klassIntr.UsageType is { } usageKey && !klassIntr.Arguments.Any(EvaluationEffects.AnyObservable))
        {
            typeKey = usageKey;
            return true;
        }

        return false;
    }

    private static TypeKey ExtractConstraintTypeKey(TypeConstraint constraint) => constraint switch
    {
        TypeConstraint.ManagedValue { Type: var vt } => vt,
        TypeConstraint.ManagedReference { Type: { } rt } => rt,
        TypeConstraint.Enum { Type: var et } => et,
        TypeConstraint.Float { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Single"),
        TypeConstraint.Float { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Double"),
        TypeConstraint.Integer { Width: 1 } => new TypeKey("mscorlib.dll", "System", "Boolean"),
        TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "SByte"),
        TypeConstraint.Integer { Width: 8 } => new TypeKey("mscorlib.dll", "System", "Byte"),
        TypeConstraint.Integer { Width: 16, IsCharacter: true } => new TypeKey("mscorlib.dll", "System", "Char"),
        TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int16"),
        TypeConstraint.Integer { Width: 16 } => new TypeKey("mscorlib.dll", "System", "UInt16"),
        TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt32"),
        TypeConstraint.Integer { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Int32"),
        TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt64"),
        TypeConstraint.Integer { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Int64"),
        _ => new TypeKey("mscorlib.dll", "System", "Object")
    };

    private static bool TryFoldAlignedLowBitOr(
        SemanticExpression baseCandidate,
        SemanticExpression immCandidate,
        JointAnalysisState state,
        int depth,
        out SymAddr folded)
    {
        folded = default!;
        if (!TryEvaluateConstantInt64(immCandidate, state.SingleDefinitions, out var imm)
            || imm < 0
            || imm >= 64
            || !TryEvaluate(baseCandidate, state, out var baseAddr, depth))
        {
            return false;
        }

        var align = baseAddr.KnownAlignment;
        if (align <= imm || (baseAddr.Displacement & imm) != 0)
        {
            return false;
        }

        foreach (var term in baseAddr.Terms)
        {
            if ((term.Stride & imm) != 0)
            {
                return false;
            }
        }

        folded = baseAddr with
        {
            Displacement = baseAddr.Displacement | imm,
            KnownAlignment = GreatestCommonPowerOfTwo(align, SymAddr.ComputeConstantAlignment(imm))
        };
        return true;
    }

    private static bool TryEvaluateOperandOrScalarIndex(
        SemanticExpression operand,
        JointAnalysisState state,
        int depth,
        out SymAddr result)
    {
        if (TryEvaluate(operand, state, out result, depth))
        {
            // 当标量整数形参（如 `int top`）作为加法/移位的偏移量而非指针基址时，若其位宽 < 指针宽度，视作标量下标而非指针根！
            if (result.Root is { Kind: SymRootKind.Param }
                && operand.Type is TypeConstraint.Integer { Width: > 0 and < 64 } or TypeConstraint.Enum)
            {
                var canon = CanonicalizeIndexScalar(operand, state.AbiDescriptor.PointerSize);
                result = new SymAddr(null, 0, [new SymScaledTerm(1, new SymIndexVar(canon))], KnownAlignment: 1);
            }

            return true;
        }

        if (!EvaluationEffects.AnyObservable(operand)
            && operand.Type is TypeConstraint.Integer or TypeConstraint.Enum)
        {
            var canon = CanonicalizeIndexScalar(operand, state.AbiDescriptor.PointerSize);
            result = new SymAddr(null, 0, [new SymScaledTerm(1, new SymIndexVar(canon))], KnownAlignment: 1);
            return true;
        }

        result = default!;
        return false;
    }

    public static SymAddr FromLinearAddress(LinearAddress linear)
    {
        var root = linear.Kind switch
        {
            LinearAddressKind.StaticFrame => linear.RootId == 0
                ? SymRoot.FrameCanonical
                : new SymRoot(SymRootKind.FrameCanonical, linear.RootId),
            LinearAddressKind.DynamicAlloca => SymRoot.Alloca(linear.RootId, linear.ElementType),
            LinearAddressKind.HeapObject => SymRoot.Object(linear.RootId, linear.ElementType),
            LinearAddressKind.StaticFields => SymRoot.Static(linear.ElementType ?? default),
            _ => SymRoot.FrameCanonical
        };

        var baseAlign = linear.Kind is LinearAddressKind.StaticFrame or LinearAddressKind.DynamicAlloca ? 16 : 8;
        var dispAlign = SymAddr.ComputeConstantAlignment(linear.Offset);
        return SymAddr.FromRoot(root, linear.Offset, GreatestCommonPowerOfTwo(baseAlign, dispAlign));
    }

    /// <summary>
    /// 投影结构体/标量数组归纳游标访存 <c>*(p + accessDisp)</c>（<c>SPEC.md §3.3.2 #2</c>）：
    /// 给定相对于数组数据区起点（<c>arr + headerBytes</c>）的初始停靠偏移 <paramref name="parkedOffsetFromData"/>、
    /// 循环计数器初值 <paramref name="counterStart"/>、元素字节步长 <paramref name="elementBytes"/> 以及当前访存位移 <paramref name="accessDisp"/>，
    /// 使用欧几里得向下整除唯一分解为 <c>(IndexDelta, IntraElementByteOffset)</c>，其中：
    /// <list type="bullet">
    /// <item>元素下标为 <c>counter + IndexDelta</c>（即 <c>(counter - counterStart) + q</c>）；</item>
    /// <item>元素内字节偏移严格落在 <c>[0, elementBytes)</c>。</item>
    /// </list>
    /// </summary>
    public static (long IndexDelta, int IntraElementOffset) ProjectCursorAccess(
        long parkedOffsetFromData,
        long accessDisp,
        long counterStart,
        int elementBytes,
        int pointerStepsAheadOfCounter = 0)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(elementBytes);
        var totalFromData = parkedOffsetFromData + accessDisp + (long)pointerStepsAheadOfCounter * elementBytes;
        var (q, r) = EuclideanDivRem(totalFromData, elementBytes);
        return (q - counterStart, (int)r);
    }

    /// <summary>
    /// 分裂 <c>adrp</c> 4K 页基址恢复（取代旧 <c>UsagePageRecovery.cs</c>，<c>SPEC.md §3.3.2 #7</c>）：
    /// 当跨间接跳转/尾合并导致页寄存器退化为未绑定 <c>Default</c> 局部且出现 <c>load.unknown(base, pageOff)</c>（<c>0 &lt;= pageOff &lt; 0x1000</c>）时，
    /// 收集当前方法内全部 4K 对齐常量页基址 <c>P &gt;= 0x1000</c>；当且仅当唯一页 <c>P + pageOff</c> 命中只读/GOT 有效字时恢复其常量地址。
    /// </summary>
    public static (SemanticMethod Method, int Folded) RecoverSplitAdrpPageLoads(
        SemanticMethod method,
        IConstantMemoryReader? constants,
        int pointerSize = 8)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (constants is null)
        {
            return (method, 0);
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var pages = new HashSet<long>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Constant c
                        && SemanticConstants.TryInt64(c, out var val)
                        && val >= 0x1000
                        && (val & 0xFFFL) == 0)
                    {
                        pages.Add(val);
                    }
                }
            }
        }

        if (pages.Count == 0)
        {
            return (method, 0);
        }

        bool IsUnboundDefaultPageBase(SemanticExpression baseExpr)
        {
            var cur = JointAnalysisState.PeelAddressCasts(baseExpr);
            if (cur.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
            {
                return false;
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
            {
                return true;
            }

            if (cur is SemanticExpression.Local loc
                && singleDefs.TryGetValue(loc.Id, out var def)
                && JointAnalysisState.PeelAddressCasts(def) is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
            {
                return true;
            }

            return false;
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: [var baseArg, var offArg]
                        } load
                        || !SemanticConstants.TryInt64(offArg, out var pageOff)
                        || pageOff is < 0 or >= 0x1000
                        || !IsUnboundDefaultPageBase(baseArg))
                    {
                        return expr;
                    }

                    var readWidth = load.AccessWidth is 1 or 2 or 4 or 8 ? load.AccessWidth : pointerSize;
                    long? uniquePage = null;
                    byte[]? uniqueBytes = null;
                    foreach (var page in pages)
                    {
                        var va = unchecked((ulong)(page + pageOff));
                        if (constants.TryRead(va, readWidth, out var data) && data.Length >= readWidth)
                        {
                            if (uniquePage is not null)
                            {
                                uniquePage = null;
                                uniqueBytes = null;
                                break;
                            }

                            uniquePage = page;
                            uniqueBytes = data;
                        }
                    }

                    if (uniquePage is not { } resolvedPage || uniqueBytes is null)
                    {
                        return expr;
                    }

                    var resolvedVa = unchecked((ulong)(resolvedPage + pageOff));
                    ulong rawBits = 0;
                    if (readWidth == 8 && constants.TryReadPointer(resolvedVa, out var ptrTarget))
                    {
                        rawBits = ptrTarget;
                    }
                    else
                    {
                        for (var b = 0; b < readWidth; b++)
                        {
                            rawBits |= (ulong)uniqueBytes[b] << (b * 8);
                        }
                    }

                    if (BitSliceAlgebra.TryMaterializeConstantBits(rawBits, readWidth, load.Type, load.Evidence, out var materialized))
                    {
                        folded++;
                        return materialized;
                    }

                    var pageConst = new SemanticExpression.Constant(
                        resolvedPage,
                        new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, load.Evidence),
                        load.Evidence);
                    folded++;
                    return load with { Arguments = [pageConst, offArg] };
                });

                if (folded != before || !ReferenceEquals(next, stmt))
                {
                    changed = true;
                }

                stmts.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// <c>.rodata</c> 只读标量与有界索引查找表（LUT）常量提升（<c>SPEC.md §3.3.2 #5</c>）：
    /// <list type="number">
    /// <item>直接常量地址读取 <c>*(va + c0)</c> 直接物化为对应标量字面量；</item>
    /// <item>有界索引查找表读取 <c>*(va + c0 + stride * idx)</c>（支配分支证明 <c>(uint)idx &lt; N</c>，<c>2 &lt;= N &lt;= 256</c>）提升为类型化常量数组下标 <c>(new T[] { ... })[idx]</c>。</item>
    /// </list>
    /// </summary>
    public static (SemanticMethod Method, int Folded) LiftRodataConstantLoads(
        SemanticMethod method,
        IConstantMemoryReader? constants,
        int pointerSize = 8,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (constants is null)
        {
            return (method, 0);
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var rawLoadDefs = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        var rawAssignCounts = new Dictionary<int, int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var tVal })
            {
                rawAssignCounts[tLoc.Id] = rawAssignCounts.GetValueOrDefault(tLoc.Id) + 1;
                if (tVal is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Operation: null, StructureReturn: null } ldIntr)
                {
                    rawLoadDefs[tLoc.Id] = ldIntr;
                }
            }
        }

        foreach (var id in rawLoadDefs.Keys.ToArray())
        {
            if (rawAssignCounts.GetValueOrDefault(id) != 1)
            {
                rawLoadDefs.Remove(id);
            }
        }

        var upperBounds = CollectDominatingUnsignedIndexBounds(method, singleDefs);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var usages = fields as IUsageAddressLookup;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments.Length: 1 or 2,
                            Operation: null,
                            StructureReturn: null
                        } load
                        || FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                    {
                        return expr;
                    }

                    // 2-level relocated `.data.rel.ro` metadata usage-slot LUT (`*(*(tableVa + idx * ptrSize))`, e.g. string switch tables!)
                    if (usages is not null
                        && (load.Arguments.Length == 1 || (TryEvaluateConstantInt64(load.Arguments[1], singleDefs, out var outerZero) && outerZero == 0)))
                    {
                        var innerCandidate = load.Arguments[0] is SemanticExpression.Local innerLoc
                            && (singleDefs.TryGetValue(innerLoc.Id, out var innerDef)
                                ? innerDef
                                : rawLoadDefs.TryGetValue(innerLoc.Id, out var rawInnerLd) ? rawInnerLd : null) is { } resolvedInner
                            ? resolvedInner
                            : load.Arguments[0];
                        if (innerCandidate is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown",
                                Arguments.Length: 1 or 2,
                                Operation: null,
                                StructureReturn: null
                            } innerLoad
                            && !FrameByteIntervals.IsVolatileOrAcquireLoad(innerLoad)
                            && TryDecomposeRodataAddress(innerLoad.Arguments, singleDefs, pointerSize, out var ptrTableVa, out var ptrStride, out var ptrIdxExpr)
                            && ptrIdxExpr is not null
                            && ptrStride == pointerSize
                            && TryLookupIndexBound(upperBounds, block.Id, ptrIdxExpr, out var ptrTableLen)
                            && ptrTableLen is >= 2 and <= 256)
                        {
                            var strItems = ImmutableArray.CreateBuilder<SemanticExpression>(ptrTableLen);
                            var strTypeKey = new TypeKey(coreLib, "System", "String");
                            var strConstraint = new TypeConstraint.ManagedReference(strTypeKey, load.Evidence);
                            var allStrings = true;
                            for (var ti = 0; ti < ptrTableLen; ti++)
                            {
                                var entryVa = ptrTableVa + (ulong)(ti * pointerSize);
                                if (!constants.TryReadPointer(entryVa, pointerSize, out var slotVa)
                                    || slotVa == 0
                                    || usages.FindUsageAt(slotVa) is not { Kind: MetadataUsageKind.StringLiteral, Constant: string sVal })
                                {
                                    allStrings = false;
                                    break;
                                }

                                strItems.Add(new SemanticExpression.Constant(sVal, strConstraint, load.Evidence));
                            }

                            if (allStrings)
                            {
                                var strArrKey = strTypeKey with { Name = "String[]" };
                                var strArrConstraint = new TypeConstraint.ManagedReference(strArrKey, load.Evidence);
                                var i32 = new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence);
                                var strArr = new SemanticExpression.NewArray(
                                    strTypeKey,
                                    new SemanticExpression.Constant(ptrTableLen, i32, load.Evidence),
                                    strArrConstraint,
                                    load.Evidence)
                                {
                                    Elements = strItems.MoveToImmutable()
                                };
                                folded++;
                                return new SemanticExpression.ArrayElement(strArr, ptrIdxExpr, strConstraint, load.Evidence);
                            }
                        }
                    }

                    var elemBytes = load.AccessWidth is 1 or 2 or 4 or 8
                        ? load.AccessWidth
                        : UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? 0;
                    if (elemBytes is not (1 or 2 or 4 or 8))
                    {
                        return expr;
                    }

                    if (!TryDecomposeRodataAddress(load.Arguments, singleDefs, pointerSize, out var baseVa, out var stride, out var indexExpr))
                    {
                        return expr;
                    }

                    if (indexExpr is null)
                    {
                        if (!constants.TryRead(baseVa, elemBytes, out var scalarBuf) || scalarBuf.Length < elemBytes)
                        {
                            return expr;
                        }

                        ulong bits = 0;
                        for (var b = 0; b < elemBytes; b++)
                        {
                            bits |= (ulong)scalarBuf[b] << (b * 8);
                        }

                        // Do not fold an un-relocated 0 pointer slot if `.rela.dyn` has a non-zero target at `baseVa`!
                        if (elemBytes == pointerSize && bits == 0
                            && constants.TryReadPointer(baseVa, pointerSize, out var relocScalar) && relocScalar != 0)
                        {
                            return expr;
                        }

                        if (BitSliceAlgebra.TryMaterializeConstantBits(bits, elemBytes, load.Type, load.Evidence, out var scalarConst))
                        {
                            folded++;
                            return scalarConst;
                        }

                        return expr;
                    }

                    if (stride != elemBytes
                        || !TryLookupIndexBound(upperBounds, block.Id, indexExpr, out var tableLen)
                        || tableLen is < 2 or > 256)
                    {
                        return expr;
                    }

                    var totalBytes = tableLen * elemBytes;
                    if (!constants.TryRead(baseVa, totalBytes, out var rawTable) || rawTable.Length < totalBytes)
                    {
                        return expr;
                    }

                    // Guard against `.data.rel.ro` pointer tables whose raw file bytes are 0 while `.rela.dyn` holds relocated pointers!
                    if (elemBytes == pointerSize && rawTable.All(b => b == 0)
                        && constants.TryReadPointer(baseVa, pointerSize, out var relocFirst) && relocFirst != 0)
                    {
                        return expr;
                    }

                    if (!TryBuildTypedConstantLutElementRead(rawTable, tableLen, elemBytes, load.Type, indexExpr, coreLib, load.Evidence, out var lutRead))
                    {
                        return expr;
                    }

                    folded++;
                    return lutRead;
                });

                if (folded != before || !ReferenceEquals(next, stmt))
                {
                    changed = true;
                }

                stmts.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool TryDecomposeRodataAddress(
        ImmutableArray<SemanticExpression> loadArgs,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize,
        out ulong baseVa,
        out long stride,
        out SemanticExpression? indexExpr)
    {
        baseVa = 0;
        stride = 0;
        indexExpr = null;

        long extraDisp = 0;
        if (loadArgs.Length == 2 && !TryEvaluateConstantInt64(loadArgs[1], singleDefs, out extraDisp))
        {
            // 第二实参本身是缩放下标 `load.unknown(rodataBase, idx << 2)`
            if (TryEvaluateConstantInt64(loadArgs[0], singleDefs, out var directBase) && directBase >= 0x1000)
            {
                if (TryDecomposeScaledIndexTerm(loadArgs[1], singleDefs, pointerSize, out stride, out indexExpr, out var innerConst))
                {
                    baseVa = unchecked((ulong)(directBase + innerConst));
                    return true;
                }
            }

            return false;
        }

        if (TryEvaluateConstantInt64(loadArgs[0], singleDefs, out var constAddr))
        {
            var finalAddr = unchecked(constAddr + extraDisp);
            if (finalAddr < 0x1000)
            {
                return false;
            }

            baseVa = unchecked((ulong)finalAddr);
            return true;
        }

        var peeled = JointAnalysisState.PeelAddressCasts(loadArgs[0]);
        if (peeled is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def))
        {
            peeled = JointAnalysisState.PeelAddressCasts(def);
        }

        SemanticExpression? addLeft = null;
        SemanticExpression? addRight = null;
        if (peeled is SemanticExpression.Binary { Operator: "+" or "add", Left: var bLhs, Right: var bRhs })
        {
            addLeft = bLhs;
            addRight = bRhs;
        }
        else if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var iLhs, var iRhs] })
        {
            addLeft = iLhs;
            addRight = iRhs;
        }

        if (addLeft is { } lhs && addRight is { } rhs)
        {
            if (TryEvaluateConstantInt64(lhs, singleDefs, out var cLeft) && cLeft >= 0x1000
                && TryDecomposeScaledIndexTerm(rhs, singleDefs, pointerSize, out stride, out indexExpr, out var rConst))
            {
                baseVa = unchecked((ulong)(cLeft + rConst + extraDisp));
                return true;
            }

            if (TryEvaluateConstantInt64(rhs, singleDefs, out var cRight) && cRight >= 0x1000
                && TryDecomposeScaledIndexTerm(lhs, singleDefs, pointerSize, out stride, out indexExpr, out var lConst))
            {
                baseVa = unchecked((ulong)(cRight + lConst + extraDisp));
                return true;
            }
        }

        return false;
    }

    private static bool TryDecomposeScaledIndexTerm(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int pointerSize,
        out long stride,
        out SemanticExpression? indexExpr,
        out long constOffset)
    {
        stride = 1;
        indexExpr = null;
        constOffset = 0;

        var cur = JointAnalysisState.PeelAddressCasts(expr);
        if (cur is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def)
            && cur.Type is TypeConstraint.Integer && !EvaluationEffects.AnyObservable(def)
            && def is SemanticExpression.Binary { Operator: "<<" or "*" or "+" })
        {
            cur = JointAnalysisState.PeelAddressCasts(def);
        }

        if (cur is SemanticExpression.Binary { Operator: "<<", Left: var shL, Right: var shR }
            && TryEvaluateConstantInt64(shR, singleDefs, out var shAmt) && shAmt is >= 0 and <= 3)
        {
            stride = 1L << (int)shAmt;
            var shLInner = shL is SemanticExpression.Local shLoc && singleDefs.TryGetValue(shLoc.Id, out var shDef) && !EvaluationEffects.AnyObservable(shDef)
                ? shDef
                : shL;
            indexExpr = CanonicalizeIndexScalar(shLInner, pointerSize);
            return true;
        }

        if (cur is SemanticExpression.Binary { Operator: "*", Left: var mL, Right: var mR })
        {
            if (TryEvaluateConstantInt64(mR, singleDefs, out var fR) && fR is 1 or 2 or 4 or 8)
            {
                stride = fR;
                var mLInner = mL is SemanticExpression.Local mlLoc && singleDefs.TryGetValue(mlLoc.Id, out var mlDef) && !EvaluationEffects.AnyObservable(mlDef)
                    ? mlDef
                    : mL;
                indexExpr = CanonicalizeIndexScalar(mLInner, pointerSize);
                return true;
            }

            if (TryEvaluateConstantInt64(mL, singleDefs, out var fL) && fL is 1 or 2 or 4 or 8)
            {
                stride = fL;
                var mRInner = mR is SemanticExpression.Local mrLoc && singleDefs.TryGetValue(mrLoc.Id, out var mrDef) && !EvaluationEffects.AnyObservable(mrDef)
                    ? mrDef
                    : mR;
                indexExpr = CanonicalizeIndexScalar(mRInner, pointerSize);
                return true;
            }
        }

        if (cur.Type is TypeConstraint.Integer or TypeConstraint.Enum && !EvaluationEffects.AnyObservable(cur))
        {
            stride = 1;
            indexExpr = CanonicalizeIndexScalar(cur, pointerSize);
            return true;
        }

        return false;
    }

    private static Dictionary<(int BlockId, string VarKey), int> CollectDominatingUnsignedIndexBounds(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        var result = new Dictionary<(int BlockId, string VarKey), int>();
        if (method.Blocks.Count < 2)
        {
            return result;
        }

        var doms = SemanticDominators.Compute(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var nonNegativeProven = new HashSet<(int BlockId, string VarKey)>();
        var signedUpperBounds = new Dictionary<(int BlockId, string VarKey), int>();

        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock)
            {
                continue;
            }

            if (TryExtractUnsignedUpperBound(branch.Condition, singleDefs, out var varKey, out var bound, out var boundedTargetIsTrue))
            {
                var guardedEntry = boundedTargetIsTrue ? branch.TrueBlock : branch.FalseBlock;
                var otherEntry = boundedTargetIsTrue ? branch.FalseBlock : branch.TrueBlock;
                if (blocksById.ContainsKey(guardedEntry))
                {
                    foreach (var candidate in method.Blocks)
                    {
                        if (doms.Dominates(guardedEntry, candidate.Id) && !doms.Dominates(otherEntry, candidate.Id))
                        {
                            var key = (candidate.Id, varKey);
                            if (!result.TryGetValue(key, out var existing) || bound < existing)
                            {
                                result[key] = bound;
                            }
                        }
                    }
                }

                continue;
            }

            if (TryExtractSignedRangeFact(branch.Condition, singleDefs, out var sVarKey, out var isNonNegCheck, out var sExclUpper, out var sTrueTarget))
            {
                var guardedEntry = sTrueTarget ? branch.TrueBlock : branch.FalseBlock;
                var otherEntry = sTrueTarget ? branch.FalseBlock : branch.TrueBlock;
                if (blocksById.ContainsKey(guardedEntry))
                {
                    foreach (var candidate in method.Blocks)
                    {
                        if (doms.Dominates(guardedEntry, candidate.Id) && !doms.Dominates(otherEntry, candidate.Id))
                        {
                            var key = (candidate.Id, sVarKey);
                            if (isNonNegCheck)
                            {
                                nonNegativeProven.Add(key);
                            }
                            else if (!signedUpperBounds.TryGetValue(key, out var existing) || sExclUpper < existing)
                            {
                                signedUpperBounds[key] = sExclUpper;
                            }
                        }
                    }
                }
            }
        }

        foreach (var (key, sBound) in signedUpperBounds)
        {
            if (nonNegativeProven.Contains(key) && (!result.TryGetValue(key, out var existing) || sBound < existing))
            {
                result[key] = sBound;
            }
        }

        return result;

        static bool TryExtractSignedRangeFact(
            SemanticExpression cond,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out string key,
            out bool isNonNeg,
            out int exclUpper,
            out bool holdsOnTrue)
        {
            key = string.Empty;
            isNonNeg = false;
            exclUpper = 0;
            holdsOnTrue = false;
            var neg = false;
            var cur = cond;
            while (cur is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
            {
                neg = !neg;
                cur = inner;
            }

            if (cur is not SemanticExpression.Binary cmp || cmp.Operator.EndsWith('u'))
            {
                return false;
            }

            if (!TryEvaluateConstantInt64(cmp.Right, defs, out var rhs))
            {
                return false;
            }

            var isUnsignedCmp = cmp.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                || cmp.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
            var lhsScalar = cmp.Left is SemanticExpression.Local cmpLoc && defs.TryGetValue(cmpLoc.Id, out var cmpDef)
                && !EvaluationEffects.AnyObservable(cmpDef)
                    ? cmpDef
                    : cmp.Left;
            key = new SymIndexVar(CanonicalizeIndexScalar(lhsScalar)).CanonicalKey;
            switch (cmp.Operator)
            {
                case ">=" when rhs == 0:
                    isNonNeg = true;
                    holdsOnTrue = !neg;
                    return true;
                case "<" when rhs == 0:
                    isNonNeg = true;
                    holdsOnTrue = neg;
                    return true;
                case ">" when rhs == -1:
                    isNonNeg = true;
                    holdsOnTrue = !neg;
                    return true;
                case "<=" when rhs == -1:
                    isNonNeg = true;
                    holdsOnTrue = neg;
                    return true;
                case "<" when rhs is >= 1 and <= 256:
                    exclUpper = (int)rhs;
                    isNonNeg = isUnsignedCmp;
                    holdsOnTrue = !neg;
                    return true;
                case "<=" when rhs is >= 0 and < 256:
                    exclUpper = (int)rhs + 1;
                    isNonNeg = isUnsignedCmp;
                    holdsOnTrue = !neg;
                    return true;
                case ">=" when rhs is >= 1 and <= 256:
                    exclUpper = (int)rhs;
                    isNonNeg = isUnsignedCmp;
                    holdsOnTrue = neg;
                    return true;
                case ">" when rhs is >= 0 and < 256:
                    exclUpper = (int)rhs + 1;
                    isNonNeg = isUnsignedCmp;
                    holdsOnTrue = neg;
                    return true;
                default:
                    return false;
            }
        }
    }

    private static bool TryExtractUnsignedUpperBound(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out string varKey,
        out int exclusiveUpperBound,
        out bool boundedWhenTrue)
    {
        varKey = string.Empty;
        exclusiveUpperBound = 0;
        boundedWhenTrue = false;

        var negated = false;
        var cur = condition;
        while (cur is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            negated = !negated;
            cur = inner;
        }

        if (cur is not SemanticExpression.Binary cmp)
        {
            return false;
        }

        if (!cmp.Operator.EndsWith('u')
            && cmp.Left.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            && cmp.Right.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned })
        {
            return false;
        }

        var op = cmp.Operator.TrimEnd('u');
        if (TryEvaluateConstantInt64(cmp.Right, singleDefs, out var rightBound) && rightBound is >= 1 and <= 256)
        {
            var idx = CanonicalizeIndexScalar(cmp.Left);
            varKey = new SymIndexVar(idx).CanonicalKey;
            switch (op)
            {
                case "<":
                    exclusiveUpperBound = (int)rightBound;
                    boundedWhenTrue = !negated;
                    return true;
                case "<=":
                    if (rightBound >= 256) return false;
                    exclusiveUpperBound = (int)rightBound + 1;
                    boundedWhenTrue = !negated;
                    return true;
                case ">=":
                    exclusiveUpperBound = (int)rightBound;
                    boundedWhenTrue = negated;
                    return true;
                case ">":
                    if (rightBound >= 256) return false;
                    exclusiveUpperBound = (int)rightBound + 1;
                    boundedWhenTrue = negated;
                    return true;
            }
        }

        return false;
    }

    private static bool TryLookupIndexBound(
        Dictionary<(int BlockId, string VarKey), int> bounds,
        int blockId,
        SemanticExpression indexExpr,
        out int length)
    {
        var key = new SymIndexVar(CanonicalizeIndexScalar(indexExpr)).CanonicalKey;
        return bounds.TryGetValue((blockId, key), out length);
    }

    private static bool TryBuildTypedConstantLutElementRead(
        byte[] rawBytes,
        int count,
        int elemBytes,
        TypeConstraint loadType,
        SemanticExpression indexExpr,
        string coreLib,
        EvidenceSet evidence,
        out SemanticExpression elementRead)
    {
        elementRead = default!;
        var elemConstraint = loadType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            ? loadType
            : new TypeConstraint.Integer(elemBytes * 8, Signedness.Signed, evidence);

        var elemTypeKey = elemConstraint switch
        {
            TypeConstraint.Float { Width: 32 } => new TypeKey(coreLib, "System", "Single"),
            TypeConstraint.Float { Width: 64 } => new TypeKey(coreLib, "System", "Double"),
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "SByte"),
            TypeConstraint.Integer { Width: 8 } => new TypeKey(coreLib, "System", "Byte"),
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt16"),
            TypeConstraint.Integer { Width: 16 } => new TypeKey(coreLib, "System", "Int16"),
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt32"),
            TypeConstraint.Integer { Width: 32 } => new TypeKey(coreLib, "System", "Int32"),
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt64"),
            TypeConstraint.Integer { Width: 64 } => new TypeKey(coreLib, "System", "Int64"),
            TypeConstraint.Enum { Type: var ek } => ek,
            _ => default
        };
        if (string.IsNullOrEmpty(elemTypeKey.Name))
        {
            return false;
        }

        var arrayKey = elemTypeKey with { Name = elemTypeKey.Name + "[]" };
        var arrayConstraint = new TypeConstraint.ManagedReference(arrayKey, evidence);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var lenExpr = new SemanticExpression.Constant(count, i32, evidence);

        if (elemBytes == 1 && elemTypeKey.Name == "Byte")
        {
            var byteArray = new SemanticExpression.NewArray(elemTypeKey, lenExpr, arrayConstraint, evidence)
            {
                RawByteElements = [.. rawBytes]
            };
            elementRead = new SemanticExpression.ArrayElement(byteArray, indexExpr, elemConstraint, evidence);
            return true;
        }

        var items = ImmutableArray.CreateBuilder<SemanticExpression>(count);
        for (var i = 0; i < count; i++)
        {
            ulong bits = 0;
            for (var b = 0; b < elemBytes; b++)
            {
                bits |= (ulong)rawBytes[i * elemBytes + b] << (b * 8);
            }

            if (!BitSliceAlgebra.TryMaterializeConstantBits(bits, elemBytes, elemConstraint, evidence, out var itemExpr))
            {
                return false;
            }

            items.Add(itemExpr);
        }

        var newArr = new SemanticExpression.NewArray(elemTypeKey, lenExpr, arrayConstraint, evidence)
        {
            Elements = items.MoveToImmutable()
        };
        elementRead = new SemanticExpression.ArrayElement(newArr, indexExpr, elemConstraint, evidence);
        return true;
    }

    /// <summary>
    /// 元数据 usage 槽地址（<see cref="SemanticExpression.RuntimeIntrinsic.IsSlotAddress"/>）零偏移解引用代数：
    /// 消解循环外提升至 callee-saved 寄存器的槽地址、条件选择槽地址（<c>ssa.select(c, &amp;slotA, &amp;slotB)</c>）及汇合槽地址零偏移加载。
    /// </summary>
    public static (SemanticMethod Method, int Folded) DereferenceMetadataSlotAddresses(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var slots = CollectSlotLocals(method);
        var choices = CollectSlotChoices(method, slots);
        var merged = CollectMergedSlotLocals(method, slots);
        var folded = 0;
        var blocks = method.Blocks.Select(block => block with
        {
            Statements =
            [
                .. block.Statements.Select(statement =>
                {
                    if (statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true } address
                        } assign
                        && merged.Contains(target.Id))
                    {
                        folded++;
                        return assign with { Value = address with { IsSlotAddress = false } };
                    }

                    return SemanticExpressionRewrite.Statement(
                        statement,
                        expression =>
                        {
                            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                                && IsZeroOffsetSlotRead(load)
                                && load.Arguments[0] is SemanticExpression.Local read
                                && merged.Contains(read.Id))
                            {
                                folded++;
                                return read.Type is TypeConstraint.Unknown && load.Type is not TypeConstraint.Unknown
                                    ? read with { Type = load.Type, Evidence = read.Evidence.Union(load.Evidence) }
                                    : read;
                            }

                            return DerefSlotExpression(expression, slots, choices, ref folded);
                        });
                })
            ]
        }).ToList();

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, blocks), folded);
    }

    private static Dictionary<int, SemanticExpression> CollectSlotLocals(SemanticMethod method)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!values.TryGetValue(local.Id, out var list))
                {
                    values[local.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        var candidates = values
            .Where(entry => entry.Value.All(value =>
                IsDirectSlotOrStringSlotExpr(value) || value is SemanticExpression.Local))
            .Select(entry => entry.Key)
            .ToHashSet();
        var slotOf = new Dictionary<int, SemanticExpression>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var id in candidates.ToList())
            {
                SemanticExpression? slot = null;
                var consistent = true;
                foreach (var value in values[id])
                {
                    SemanticExpression? source = value switch
                    {
                        var direct when IsDirectSlotOrStringSlotExpr(direct) => direct,
                        SemanticExpression.Local copied when candidates.Contains(copied.Id) =>
                            slotOf.GetValueOrDefault(copied.Id),
                        _ => null
                    };
                    if (value is SemanticExpression.Local other && !candidates.Contains(other.Id))
                    {
                        consistent = false;
                        break;
                    }

                    if (source is null)
                    {
                        continue;
                    }

                    if (slot is null)
                    {
                        slot = source;
                    }
                    else if (!SameMetadataSlotExpr(slot, source))
                    {
                        consistent = false;
                        break;
                    }
                }

                if (!consistent)
                {
                    candidates.Remove(id);
                    slotOf.Remove(id);
                    changed = true;
                }
                else if (slot is not null && !slotOf.ContainsKey(id))
                {
                    slotOf[id] = slot;
                    changed = true;
                }
            }
        }

        return slotOf;
    }

    private static bool IsDirectSlotOrStringSlotExpr(SemanticExpression expr) =>
        expr is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true }
            or SemanticExpression.Constant { Value: string };

    private static HashSet<int> CollectMergedSlotLocals(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> slots)
    {
        var assignedSlots = new Dictionary<int, bool>();
        var occurrences = new Dictionary<int, int>();
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticExpression.Local? written = null;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                written = target;
                assignedSlots[target.Id] = assignedSlots.GetValueOrDefault(target.Id, true)
                    && IsDirectSlotOrStringSlotExpr(assign.Value);
            }

            foreach (var expression in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.Local local && !ReferenceEquals(local, written))
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                    && IsZeroOffsetSlotRead(load)
                    && load.Arguments[0] is SemanticExpression.Local address)
                {
                    reads[address.Id] = reads.GetValueOrDefault(address.Id) + 1;
                }
            }
        }

        return assignedSlots
            .Where(entry => entry.Value
                && !slots.ContainsKey(entry.Key)
                && reads.GetValueOrDefault(entry.Key) > 0
                && reads[entry.Key] == occurrences.GetValueOrDefault(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
    }

    private static bool IsZeroOffsetSlotRead(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length == 1
        || (load.Arguments.Length == 2 && AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0);

    private static bool SameMetadataSlotExpr(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.RuntimeIntrinsic li, SemanticExpression.RuntimeIntrinsic ri) => SameMetadataSlot(li, ri),
            (SemanticExpression.Constant { Value: string ls }, SemanticExpression.Constant { Value: string rs }) => string.Equals(ls, rs, StringComparison.Ordinal),
            _ => false
        };

    private static bool SameMetadataSlot(SemanticExpression.RuntimeIntrinsic left, SemanticExpression.RuntimeIntrinsic right) =>
        left.Name == right.Name
        && left.UsageType == right.UsageType
        && left.UsageMethod == right.UsageMethod
        && left.UsageField == right.UsageField
        && AccessPathFacts.SameType(SlotTypeKeyOf(left.Type), SlotTypeKeyOf(right.Type))
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair =>
            AccessPathFacts.TryInteger(pair.First, out var a)
            && AccessPathFacts.TryInteger(pair.Second, out var b)
            && a == b);

    private static TypeKey? SlotTypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference reference => reference.Type,
        TypeConstraint.ManagedValue value => value.Type,
        _ => null
    };

    private static Dictionary<int, SemanticExpression.RuntimeIntrinsic> CollectSlotChoices(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> slots)
    {
        var assigned = new Dictionary<int, int>();
        var choices = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                assigned[local.Id] = assigned.GetValueOrDefault(local.Id) + 1;
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var first, var second] } choice
                    && LookupSlot(first, slots) is not null
                    && LookupSlot(second, slots) is not null)
                {
                    choices[local.Id] = choice;
                }
            }
        }

        foreach (var id in choices.Keys.Where(id => assigned[id] != 1).ToList())
        {
            choices.Remove(id);
        }

        return choices;
    }

    private static SemanticExpression? LookupSlot(
        SemanticExpression address,
        Dictionary<int, SemanticExpression> slots) =>
        address switch
        {
            var direct when IsDirectSlotOrStringSlotExpr(direct) => direct,
            SemanticExpression.Local local when slots.TryGetValue(local.Id, out var bound) => bound,
            _ => null
        };

    private static SemanticExpression DerefSlotExpression(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> slots,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> choices,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.Arguments.Length is < 1 or > 2
            || (load.Arguments.Length == 2
                && !(AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0)))
        {
            return expression;
        }

        if (LookupSlot(load.Arguments[0], slots) is { } slot)
        {
            folded++;
            return SlotValueOf(slot, load);
        }

        if (load.Arguments[0] is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var inlineCond, var inlineFirst, var inlineSecond] } inlineChoice
            && LookupSlot(inlineFirst, slots) is { } firstSlot
            && LookupSlot(inlineSecond, slots) is { } secondSlot)
        {
            var derefFirst = SlotValueOf(firstSlot, load);
            var derefSecond = SlotValueOf(secondSlot, load);
            folded++;
            return inlineChoice with
            {
                Arguments = [inlineCond, derefFirst, derefSecond],
                Type = load.Type is not TypeConstraint.Unknown ? load.Type : derefFirst.Type,
                Evidence = inlineChoice.Evidence.Union(load.Evidence)
            };
        }

        if (load.Arguments[0] is SemanticExpression.Local chosen
            && choices.TryGetValue(chosen.Id, out var choice)
            && choice.Arguments is [var condition, var first, var second])
        {
            var derefFirst = SlotValueOf(LookupSlot(first, slots)!, load);
            var derefSecond = SlotValueOf(LookupSlot(second, slots)!, load);
            folded++;
            return choice with
            {
                Arguments = [condition, derefFirst, derefSecond],
                Type = load.Type is not TypeConstraint.Unknown ? load.Type : derefFirst.Type,
                Evidence = choice.Evidence.Union(load.Evidence)
            };
        }

        return expression;
    }

    private static SemanticExpression SlotValueOf(
        SemanticExpression slot,
        SemanticExpression.RuntimeIntrinsic load) =>
        slot switch
        {
            SemanticExpression.RuntimeIntrinsic intr => intr with
            {
                IsSlotAddress = false,
                Evidence = intr.Evidence.Union(load.Evidence)
            },
            SemanticExpression.Constant c => c with
            {
                Evidence = c.Evidence.Union(load.Evidence)
            },
            _ => slot
        };

}
