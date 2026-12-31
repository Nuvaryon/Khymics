using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 栈帧上的半开字节区间 <c>[Start, End)</c>（统一以 <c>SP0</c> 或帧基址相对偏移表示）。
/// </summary>
internal readonly record struct FrameByteInterval(long Start, long End)
{
    public long Length => End - Start;

    public bool IsEmpty => End <= Start;

    public bool Overlaps(FrameByteInterval other) => Start < other.End && other.Start < End;

    public bool Overlaps(long otherStart, long otherEnd) => Start < otherEnd && otherStart < End;

    public bool Contains(FrameByteInterval other) => Start <= other.Start && other.End <= End;

    public bool ContainsOffset(long offset) => offset >= Start && offset < End;
}

/// <summary>
/// 栈帧与存储分析的统一公共原语：
/// <list type="bullet">
/// <item>精确且保守的 <c>store.compound</c> / <c>store.unknown</c> / <c>load.compound</c> / <c>load.unknown</c> 字节宽度推导
/// （绝不把未知写默认成 1 字节，也绝不把 32 字节的 <c>stp/ldp q, q</c> 截断成 16 字节）；</item>
/// <item>统一的 <c>ref struct</c>（含通过元数据 <c>IsByRefLike</c> 识别的全部用户自定义 <c>ref struct</c>）、<c>IntPtr</c> / <c>UIntPtr</c>、
/// <c>out Span</c> / <c>out IntPtr</c> 与指针留存逃逸判定；</item>
/// <item>统一的出参区（含 <c>Call</c>、<c>NewObject</c> 构造器与 <c>call.*</c>）与获取/volatile 读屏障判定。</item>
/// </list>
/// </summary>
internal static class FrameByteIntervals
{
    /// <summary>
    /// 用于杀死缓存、传播逃逸与冲突检测的写字节宽度：有精确 <see cref="SemanticStatement.StoreIntrinsic.AccessWidth"/> 用它；
    /// 缺失时按操作数类型保守取上界（<c>store.compound</c> 保守取 32B 覆盖 <c>stp q0, q1</c>；<c>store.unknown</c> 保守取 16B 覆盖 <c>str q0</c>），绝不退回 1B。
    /// </summary>
    public static int ConservativeStoreWidth(
        SemanticStatement.StoreIntrinsic store,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null,
        int? pointerSize = null)
    {
        ArgumentNullException.ThrowIfNull(store);
        if (store.AccessWidth > 0)
        {
            return store.AccessWidth;
        }

        var valueCount = ValueOperandCount(store);
        if (store.Name == "store.compound")
        {
            if (valueCount == 2)
            {
                var w0 = ConservativeValueBytes(store.Arguments[0], lookup, context, pointerSize);
                var w1 = ConservativeValueBytes(store.Arguments[1], lookup, context, pointerSize);
                if (w0 is > 0 && w1 is > 0)
                {
                    return Math.Clamp(Math.Max(w0.Value, w1.Value) * 2, 8, 32);
                }

                return 32;
            }

            if (valueCount == 1)
            {
                return ConservativeValueBytes(store.Arguments[0], lookup, context, pointerSize) is > 0 and var single
                    ? Math.Clamp(single, 8, 32)
                    : 32;
            }

            return 32;
        }

        if (valueCount >= 1)
        {
            var single = ConservativeValueBytes(store.Arguments[0], lookup, context, pointerSize);
            if (single is > 0)
            {
                return single.Value;
            }
        }

        return 16;
    }

    /// <summary>
    /// 仅当写的精确宽度可证实（用于决定是否允许删除或窄化该次写）时返回字节数；说不清时返回 <c>null</c>（禁止盲删未知宽度的写）。
    /// </summary>
    public static int? ExactStoreWidth(SemanticStatement.StoreIntrinsic store)
    {
        ArgumentNullException.ThrowIfNull(store);
        return store.AccessWidth > 0 ? store.AccessWidth : null;
    }

    /// <summary>
    /// 用于判定读覆盖/存活区间的读字节宽度：<c>load.compound</c> 缺宽度时保守取 32B（覆盖 <c>ldp q0, q1</c>），绝不截断到 16B。
    /// </summary>
    public static int ConservativeLoadWidth(
        SemanticExpression.RuntimeIntrinsic load,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null,
        int? pointerSize = null)
    {
        ArgumentNullException.ThrowIfNull(load);
        if (load.AccessWidth > 0)
        {
            return load.AccessWidth;
        }

        if (load.Name == "load.compound")
        {
            return ConservativeTypeBytes(load.Type, lookup, context, pointerSize) is >= 32 and var wide ? wide : 32;
        }

        return ConservativeTypeBytes(load.Type, lookup, context, pointerSize) is > 0 and var known ? known : 16;
    }

    /// <summary>
    /// 解析 <see cref="SemanticStatement.StoreIntrinsic"/> 的值实参个数（地址从哪里开始）：
    /// 优先用 <see cref="SemanticStatement.StoreIntrinsic.KnownAddressStart"/>；否则 <c>store.compound</c> 在 4 实参时为 2 值 + (base, off)，
    /// 3 实参时若末位是常量偏移则为 1 值 + (base, off)，否则为 2 值 + (base)。
    /// </summary>
    public static int ValueOperandCount(SemanticStatement.StoreIntrinsic store)
    {
        if (store.KnownAddressStart is { } known && known >= 0 && known <= store.Arguments.Length)
        {
            return known;
        }

        if (store.Name == "store.compound")
        {
            if (store.Arguments.Length >= 4)
            {
                return store.Arguments.Length - 2;
            }

            if (store.Arguments.Length == 3)
            {
                return SemanticConstants.TryInt64(store.Arguments[2], out _) ? 1 : 2;
            }
        }

        if (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _))
        {
            return store.Arguments.Length - 2;
        }

        return Math.Max(0, store.Arguments.Length - 1);
    }

    public static int? ConservativeValueBytes(
        SemanticExpression value,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null,
        int? pointerSize = null) =>
        ConservativeTypeBytes(value.Type, lookup, context, pointerSize);

    public static int? ConservativeTypeBytes(
        TypeConstraint? type,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null,
        int? pointerSize = null)
    {
        var ptr = pointerSize is > 0
            ? pointerSize.Value
            : (lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr
                ? abiPtr
                : (lookup as IStaticFieldLookup)?.PointerSize is > 0 and var staticPtr
                    ? (int)staticPtr
                    : 8;
        return type switch
        {
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: > 0 and var bits } => Math.Max(4, (bits + 7) / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => ptr,
            TypeConstraint.ManagedValue { Type: var valueType } when lookup?.UnboxedInstanceSize(valueType, context) is > 0 and var size => size,
            _ => null
        };
    }

    /// <summary>类型是否为 <c>ref struct</c>（涵盖元数据 <c>IsByRefLike</c> 与标准 BCL <c>Span&lt;T&gt;</c> / <c>ReadOnlySpan&lt;T&gt;</c> / <c>ByReference&lt;T&gt;</c> 等）。</summary>
    public static bool IsByRefLikeType(TypeKey key, IInstanceFieldLookup? lookup = null) =>
        (lookup is FactDbSemanticAdapters direct && direct.IsByRefLike(key) == true)
        || (SemanticValueStability.CurrentInitOnlyFields.Value is FactDbSemanticAdapters ambient && ambient.IsByRefLike(key) == true)
        || (key.Namespace == "System"
            && (key.Name is "Span`1" or "ReadOnlySpan`1" or "ByReference`1" or "TypedReference" or "ArgIterator" or "RuntimeArgumentHandle"
                || key.Name.StartsWith("Span<", StringComparison.Ordinal)
                || key.Name.StartsWith("ReadOnlySpan<", StringComparison.Ordinal)
                || key.Name.StartsWith("ByReference<", StringComparison.Ordinal)));

    /// <summary>类型是否可能携带/留存栈地址（托管引用、原生指针、<c>ref struct</c>、<c>IntPtr</c>/<c>UIntPtr</c>）。</summary>
    public static bool IsPointerOrByRefLikeType(TypeConstraint? type, IInstanceFieldLookup? lookup = null) =>
        type switch
        {
            TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => true,
            TypeConstraint.ManagedValue { Type: var t } =>
                IsByRefLikeType(t, lookup) || t is { Namespace: "System", Name: "IntPtr" or "UIntPtr" },
            _ => false
        };

    /// <summary>一次调用是否可能把传入的栈帧地址留存到返回值、接收者或 <c>out</c>/<c>ref</c> 指针/Span 形参中。</summary>
    public static bool CallMayRetainFramePointer(SemanticExpression.Call call, IInstanceFieldLookup? lookup = null)
    {
        if (IsPointerOrByRefLikeType(call.Type, lookup))
        {
            return true;
        }

        if (call.Method is { DeclaringType: var owner } && IsByRefLikeType(owner, lookup))
        {
            return true;
        }

        if (!call.ParameterTypes.IsDefaultOrEmpty)
        {
            foreach (var param in call.ParameterTypes)
            {
                if (param is TypeConstraint.ManagedByRef { Type: { } pt }
                    && (IsByRefLikeType(pt, lookup) || pt is { Namespace: "System", Name: "IntPtr" or "UIntPtr" }))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>一次 <c>new T(...)</c> 构造是否可能留存传入的栈帧指针（<c>ref struct</c>、<c>IntPtr</c>/<c>UIntPtr</c> 或含指针/byref 实参的非纯构造）。</summary>
    public static bool NewObjectMayRetainFramePointer(SemanticExpression.NewObject created, IInstanceFieldLookup? lookup = null)
    {
        if (IsByRefLikeType(created.ObjectType, lookup)
            || created.ObjectType is { Namespace: "System", Name: "IntPtr" or "UIntPtr" })
        {
            return true;
        }

        return !KnownPureCalls.IsPure(created)
            && created.Arguments.Any(arg =>
                arg is SemanticExpression.AddressOf
                || arg.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer);
    }

    /// <summary>一次读取内建是否带有获取/易失/原子同步语义，禁止被消除或跨屏障合并。</summary>
    public static bool IsVolatileOrAcquireLoad(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name.Contains("acquire", StringComparison.Ordinal)
        || intrinsic.Name.Contains("volatile", StringComparison.Ordinal)
        || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal)
        || SemanticValueStability.IsAcquireOrExclusiveArm64Intrinsic(intrinsic.Name);

    /// <summary>一次存储内建是否带有释放/易失/原子同步语义，禁止被跨屏障前递或盲删。</summary>
    public static bool IsVolatileOrReleaseStore(SemanticStatement.StoreIntrinsic store) =>
        store.Name.Contains("release", StringComparison.Ordinal)
        || store.Name.Contains("volatile", StringComparison.Ordinal)
        || store.Name.StartsWith("atomic.", StringComparison.Ordinal)
        || SemanticValueStability.IsAcquireOrExclusiveArm64Intrinsic(store.Name);

    /// <summary>
    /// 表达式是否为可能从调用方栈出参区读取栈传实参的调用节点（同时覆盖 <c>Call</c>、<c>NewObject</c> 构造器与 <c>call.*</c>）。
    /// </summary>
    public static bool IsPotentialStackArgConsumer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None } => true,
            // 超过 8 个整数/浮点参数的构造函数（如复杂 struct / 实体类 ctor）同样走 AAPCS64 出参区。
            SemanticExpression.NewObject { Arguments.Length: > 0 } => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } => true,
            _ => false
        };

    /// <summary>判断方法内是否包含任何可能消费栈出参区的调用（<c>Call</c> / <c>NewObject</c> / <c>call.*</c>）。</summary>
    public static bool HasPotentialStackArgCall(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (SemanticExpressionWalk.All(statement).Any(IsPotentialStackArgConsumer))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 按 AAPCS64 上界判定调用是否可能读取调用方栈出参区（NSAA）：
    /// 单个实参最多占 2 个通用寄存器（16B 聚合）或 4 个浮点寄存器（4 分量 HFA）；
    /// 当最坏情况下总通用寄存器需求 &gt; 8（含 this 与隐藏 MethodInfo*）或总浮点寄存器需求 &gt; 8 时才可能溢出到出参区。
    /// 未知签名的 <c>call.*</c> 一律保守视为可能读出参区。
    /// </summary>
    public static bool CallMayUseOutgoingStackArea(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } native:
                return native.StructureReturn is not null || RuntimeCallMayReadOutgoingStack(native);
            case SemanticExpression.Call { InlinedAccessor: not InlinedAccessorKind.None }:
                return false;
            // A later rewrite may have changed an operand or the signature. Do not
            // infer a register-only call from a shortened list of actual arguments.
            case SemanticExpression.Call { StackArgumentsBound: true } known:
                return known.Method is null || known.RuntimeMethodStackOffset is not null && known.HiddenMethodInfo is null
                    || !ExplicitArguments(known, known.Arguments, known.ParameterTypes);
            case SemanticExpression.NewObject { StackArgumentsBound: true } lifted:
                return !lifted.Members.IsDefaultOrEmpty || !lifted.CollectionItems.IsDefaultOrEmpty
                    || !ExplicitArguments(lifted, lifted.Arguments, lifted.ParameterTypes);
            case SemanticExpression.Call call:
                return ExceedsRegisterBudget(hasReceiver: call.Receiver is not null, call.Arguments, call.ParameterTypes);
            case SemanticExpression.NewObject created:
                return created.Arguments.Length > 0
                    && ExceedsRegisterBudget(hasReceiver: true, created.Arguments, created.ParameterTypes);
            default:
                return false;
        }

        static bool ExplicitArguments(SemanticExpression node, ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> types) =>
            !types.IsDefault && arguments.Length == types.Length
            && !SemanticExpressionWalk.Evaluated(node).Any(n => n is SemanticExpression.RuntimeIntrinsic
                { Name: StackArgumentBinding.PlaceholderName });

        static bool ExceedsRegisterBudget(
            bool hasReceiver,
            ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> parameterTypes)
        {
            // this（若实例方法）+ 隐藏 MethodInfo* 最多占 2 个通用寄存器。
            var gp = (hasReceiver ? 1 : 0) + 1;
            var fp = 0;
            for (var i = 0; i < arguments.Length; i++)
            {
                var type = !parameterTypes.IsDefaultOrEmpty && i < parameterTypes.Length
                    ? parameterTypes[i]
                    : arguments[i].Type;
                switch (type)
                {
                    case TypeConstraint.Float:
                        fp++;
                        break;
                    case TypeConstraint.ManagedValue:
                        gp += 2;
                        fp += 4;
                        break;
                    case TypeConstraint.Unknown or TypeConstraint.Conflict:
                        gp += 2;
                        fp += 4;
                        break;
                    default:
                        gp++;
                        break;
                }
            }

            return gp > 8 || fp > 8;
        }
    }

    /// <summary>
    /// 统一的运行时与本机导入调用出参区（NSAA）读取定理：
    /// <list type="number">
    /// <item>若已标记 <c>CallsResolvedMethod</c> 或处于尚未展开的虚方法/接口/委托动态派发操作（目标托管方法可能超出 8 个寄存器并读出参区），保守返回 <c>true</c>；</item>
    /// <item>其余已识别的 <see cref="RuntimeOperation"/> 均为 <c>libil2cpp</c> 固定原型 C++ 运行时助手（AAPCS64 下最多占 6 个通用寄存器 <c>x0..x5</c>，零栈传形参），在实参个数 ≤ 8 时绝不读取调用方出参区；</item>
    /// <item>未绑定 <see cref="RuntimeOperation"/> 的 <c>call.*</c> 按 <see cref="NativeImportSignatures"/> 查标准 C / libm / libcxxabi / libunwind 固定原型表，所有实参均落在寄存器预算内时返回 <c>false</c>。</item>
    /// </list>
    /// </summary>
    public static bool RuntimeCallMayReadOutgoingStack(SemanticExpression.RuntimeIntrinsic native)
    {
        if (!native.Name.StartsWith("call.", StringComparison.Ordinal))
        {
            return false;
        }

        if (native.CallsResolvedMethod
            || native.Operation is RuntimeOperation.Virtual or RuntimeOperation.Interface or RuntimeOperation.Delegate)
        {
            return true;
        }

        if (native.Operation is not null)
        {
            return native.Arguments.Length > 8;
        }

        return !NativeImportSignatures.TryGet(native.Name[5..], out var signature)
            || signature.General > 8
            || signature.Vector > 8
            || native.Arguments.Length > signature.General + signature.Vector;
    }
}
