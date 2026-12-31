using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>下标项 <c>Scale·Index</c>。<see cref="Index"/> 是整数值（局部、形参、字段读等）。</summary>
internal readonly record struct ScaledTerm(SemanticExpression Index, long Scale);

/// <summary>
/// 引擎一（访问路径）的地址抽象：<c>Base + Σ(Scale·Index) + Offset</c>。
///
/// clang 对同一次托管访问可以选任意寻址写法（<c>add</c> / <c>lsl</c> / <c>madd</c> / 先加头再乘、
/// 位移折进立即数……），逐个认指令形状永远认不完。这里把地址统一化成线性形，再交给
/// <see cref="AccessPathResolver"/> 按 metadata 布局解释，形状无关。
/// <see cref="Base"/> 是带托管类型的对象表达式；没有时为 <see langword="null"/>。
/// </summary>
internal sealed record LinearAddress(
    SemanticExpression? Base,
    ImmutableArray<ScaledTerm> Terms,
    long Offset,
    bool RuntimeDescriptorOnly = false)
{
    public static LinearAddress Constant(long value) => new(null, [], value);

    public static LinearAddress OfBase(SemanticExpression value) => new(value, [], 0);

    /// <summary>运行时描述符基址（Il2CppClass* / Il2CppArrayBounds* / 静态存储块 / TLS 块）：只走运行时结构解析，绝不当托管对象实例查字段。</summary>
    public static LinearAddress OfRuntimeDescriptor(SemanticExpression value) => new(value, [], 0, RuntimeDescriptorOnly: true);

    public static LinearAddress OfIndex(SemanticExpression value) => new(null, [new ScaledTerm(value, 1)], 0);
}

/// <summary>
/// 把地址表达式求成 <see cref="LinearAddress"/>。只穿过纯整数运算与写一次的纯算术局部；
/// 访存、调用、写多次的局部一律当叶子，求值顺序因此不变。失败时给出稳定的原因码，供残留普查。
/// </summary>
internal sealed class AddressEvaluator(AccessPathFacts facts)
{
    private const int MaxDepth = 32;

    /// <summary>当前求值所在的语句位置；设了才会对写多次的局部查到达定义。</summary>
    public (int Block, int Index)? Use { get; set; }

    /// <summary>当前正在改写的语句（只读上下文，给"这一处属于某个成对写"这类判断用）。</summary>
    public SemanticStatement? Statement { get; set; }

    /// <summary>读进来只为整条写走的 q 局部（见 <see cref="AccessPathFolding.ChunkCopiedLocals"/>）。</summary>
    public IReadOnlySet<int> ChunkCopied { get; init; } = new HashSet<int>();

    private bool _inReaching;
    private Dictionary<int, (LinearAddress? Value, string? Failure)>? _pureLocalMemo;
    private HashSet<int>? _pureLocalVisiting;

    public AccessPathFacts Facts => facts;

    public LinearAddress? Evaluate(SemanticExpression expression, out string? failure)
    {
        failure = null;
        return Rebased(Eval(expression, 0, ref failure));
    }

    /// <summary>
    /// 求值并在静态存储块重定基之前叠加上访存指令自带的常量位移（<c>load.unknown(static_fields, 72)</c>）：
    /// 若先对 0 位移重定基，偏移 0 处的值类型静态字段（如 <c>UIVertex.s_DefaultColor</c>）会抢先吞掉静态块基址，
    /// 随后的 <c>+ 72</c> 落成 <c>s_DefaultColor + 72</c> 从而错失 <c>UIVertex.simpleVert</c>。
    /// </summary>
    public LinearAddress? Evaluate(SemanticExpression expression, long displacement, out string? failure)
    {
        failure = null;
        return Eval(expression, 0, ref failure) is { } raw
            ? Rebased(raw with { Offset = unchecked(raw.Offset + displacement) })
            : null;
    }

    public LinearAddress? EvaluateRaw(SemanticExpression expression, out string? failure)
    {
        failure = null;
        return Eval(expression, 0, ref failure);
    }

    public static LinearAddress? Rebase(LinearAddress? address) => Rebased(address);

    /// <summary>
    /// 基址是静态存储块（来源引擎定的）、位移落在一个值类型静态字段里：地址就是那个字段的存储加字段内位移。
    /// 换成这种写法之后，按值类型存储解字段、整块拷贝 / 清零、宽写按字段切的逻辑对静态字段和对帧上的值、对象里的值类型字段是同一套。
    /// 引用 / 标量的静态字段留给解析器按位移直接认（<see cref="AccessPathResolver.Resolve"/>）。
    /// </summary>
    private static LinearAddress? Rebased(LinearAddress? address)
    {
        if (address is { Base: { } leaf, Terms.Length: 0 }
            && Analysis.Origins.OriginScope.KindOf(leaf) is { Runtime: Analysis.Origins.RuntimeKind.StaticStorage, Subject: { } holder }
            && Analysis.Origins.OriginScope.CurrentTypes?.StaticFieldCovering(holder, address.Offset) is var (field, inner)
            && field.Type is TypeConstraint.ManagedValue)
        {
            return new LinearAddress(new SemanticExpression.Field(field.Key, null, true, field.Type, leaf.Evidence), [], inner);
        }

        return address;
    }

    private LinearAddress? Eval(SemanticExpression expression, int depth, ref string? failure)
    {
        if (depth > MaxDepth)
        {
            failure ??= "depth";
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Constant constant when AccessPathFacts.TryInteger(constant, out var value):
                return LinearAddress.Constant(value);
            case SemanticExpression.Binary { Operator: "+" } add:
                return Add(Eval(add.Left, depth + 1, ref failure), Eval(add.Right, depth + 1, ref failure), ref failure);
            case SemanticExpression.Binary { Operator: "|" or "or" } merged:
            {
                var high = AccessPathFacts.TryInteger(merged.Right, out var low) ? merged.Left
                    : AccessPathFacts.TryInteger(merged.Left, out low) ? merged.Right : null;
                string? ignored = null;
                if (high is not null && low >= 0
                    && Eval(high, depth + 1, ref ignored) is { Base: null } linear)
                {
                    // 每项系数均为 2^k 的倍数时，低 k 位完全由常量位移决定。
                    // 在该范围内并入位掩码，不依赖行偏移是局部、连乘还是多次移位。
                    var scales = 0UL;
                    foreach (var term in linear.Terms)
                    {
                        scales |= (ulong)term.Scale;
                    }

                    var variableBits = scales | unchecked(0UL - scales);
                    if (((ulong)low & variableBits) == 0)
                    {
                        return linear with { Offset = linear.Offset | low };
                    }
                }

                return Leaf(expression, depth, ref failure);
            }
            case SemanticExpression.Binary { Operator: "-" } sub:
                return Add(
                    Eval(sub.Left, depth + 1, ref failure),
                    Scale(Eval(sub.Right, depth + 1, ref failure), -1, ref failure),
                    ref failure);
            case SemanticExpression.Binary { Operator: "<<" } shift
                when AccessPathFacts.TryInteger(shift.Right, out var amount) && amount is >= 0 and <= 16:
                return Scale(Eval(shift.Left, depth + 1, ref failure), 1L << (int)amount, ref failure);
            // sbfiz：(x << 32) >> s 是把 32 位下标符号扩展后再乘 2^(32-s)（(long)(int)x << k），
            // C# 的 int 下标寻址就是这个形状；下标取 x 本身（发射时按 int 下标处理）。
            case SemanticExpression.Binary
            {
                Operator: ">>",
                Left: SemanticExpression.Binary { Operator: "<<" } widened
            } narrow
                when AccessPathFacts.TryInteger(widened.Right, out var up) && up == 32
                    && AccessPathFacts.TryInteger(narrow.Right, out var down) && down is >= 16 and <= 32:
                return Scale(Eval(widened.Left, depth + 1, ref failure), 1L << (int)(32 - down), ref failure);
            // 高位 64 位归纳变量（Clang LSR 把 32 位下标左移 32 位维护，低 32 位恒为 0）：
            // `iv >> (32 - s)`（s = 1..16）在硬件上严格等于 `(iv >> 32) * 2^s`。
            case SemanticExpression.Binary { Operator: ">>" or ">>u" } shiftedIv
                when AccessPathFacts.TryInteger(shiftedIv.Right, out var downShift) && downShift is >= 16 and <= 31
                    && facts.HasZeroLow32(shiftedIv.Left):
            {
                var logical = new SemanticExpression.Binary(
                    shiftedIv.Operator,
                    shiftedIv.Left,
                    new SemanticExpression.Constant(32, new TypeConstraint.Integer(32, Signedness.Signed, shiftedIv.Evidence), shiftedIv.Evidence),
                    new TypeConstraint.Integer(32, shiftedIv.Operator == ">>u" ? Signedness.Unsigned : Signedness.Signed, shiftedIv.Evidence),
                    shiftedIv.Evidence);
                return Scale(LinearAddress.OfIndex(logical), 1L << (int)(32 - downShift), ref failure);
            }
            // 同一件事的 intrinsic 写法：`sbfiz / ubfiz x, #lsb, #32` 把 32 位下标符号 / 零扩展后乘 2^lsb。
            // 宽度不是 32 时是取位段（`(x & 0xFF) << 3`），不是下标乘元素宽。
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.sbfiz" or "arm64.ubfiz",
                Arguments: [var inserted, var lsbArgument, var widthArgument]
            }
                when AccessPathFacts.TryInteger(lsbArgument, out var lsb) && lsb is >= 0 and <= 16
                    && AccessPathFacts.TryInteger(widthArgument, out var bitWidth) && bitWidth == 32:
                return Scale(Eval(inserted, depth + 1, ref failure), 1L << (int)lsb, ref failure);
            case SemanticExpression.Binary { Operator: "*" } mul
                when AccessPathFacts.TryInteger(mul.Right, out var factor):
                return Scale(Eval(mul.Left, depth + 1, ref failure), factor, ref failure);
            case SemanticExpression.Binary { Operator: "*" } mul
                when AccessPathFacts.TryInteger(mul.Left, out var factor):
                return Scale(Eval(mul.Right, depth + 1, ref failure), factor, ref failure);
            // 结合律：`a * (b * c)` / `(a * c) * b`（例如二维数组 `len1 * (i * 8)`）：把常数因子提出来作步长。
            case SemanticExpression.Binary { Operator: "*" } mul
                when TryExtractScaleFactor(mul.Right, depth + 1, out var rightInner, out var rightScale):
                return Scale(
                    LinearAddress.OfIndex(mul with { Right = rightInner }),
                    rightScale,
                    ref failure);
            case SemanticExpression.Binary { Operator: "*" } mul
                when TryExtractScaleFactor(mul.Left, depth + 1, out var leftInner, out var leftScale):
                return Scale(
                    LinearAddress.OfIndex(mul with { Left = leftInner }),
                    leftScale,
                    ref failure);
            // 前变址写留下的基址（`str x, [x8, #16]!` 之后的 x8）也只是基址加一个常数。
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments.Length: 2 } padd:
                return Add(
                    Eval(padd.Arguments[0], depth + 1, ref failure),
                    Eval(padd.Arguments[1], depth + 1, ref failure),
                    ref failure);
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments.Length: 2 } psub:
                return Add(
                    Eval(psub.Arguments[0], depth + 1, ref failure),
                    Scale(Eval(psub.Arguments[1], depth + 1, ref failure), -1, ref failure),
                    ref failure);
            // C# fixed (T* p = arr)：`(arr == null || arr.Length == 0) ? null : arr + 32`。
            // 任何有效解引用都不可能走 null 臂，唯一合法基址是另一臂的数组数据区起点。
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            }:
                if (AccessPathFacts.TryInteger(whenTrue, out var zeroT) && zeroT == 0
                    && Eval(whenFalse, depth + 1, ref failure) is { Base: { } arrFalse, Offset: var offFalse } nonNullFalse
                    && offFalse >= facts.ArrayLayout.VectorOffset
                    && ManagedArrayType.IsSingleDimensional(arrFalse.Type))
                {
                    return nonNullFalse;
                }

                if (AccessPathFacts.TryInteger(whenFalse, out var zeroF) && zeroF == 0
                    && Eval(whenTrue, depth + 1, ref failure) is { Base: { } arrTrue, Offset: var offTrue } nonNullTrue
                    && offTrue >= facts.ArrayLayout.VectorOffset
                    && ManagedArrayType.IsSingleDimensional(arrTrue.Type))
                {
                    return nonNullTrue;
                }

                return Leaf(expression, depth, ref failure);
            // 寻址前的抬宽是 ABI，不是源码里的转换；下标取被抬宽的那个值。
            case SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert"
            } widen when widen.Operand.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown:
                return Eval(widen.Operand, depth + 1, ref failure);
            // 指针宽度下的引用/指针到整数或指针的显式转换（如 `to_pointer(arr)`）不改变底层机器地址。
            case SemanticExpression.Unary
            {
                Operator: "to_pointer" or "pointer_to_int" or "int_to_pointer" or "cast" or "int_convert" or "uint_convert"
            } ptrCast when (AccessPathFacts.IsBaseType(ptrCast.Operand.Type) || ptrCast.Operand.Type is TypeConstraint.NativePointer)
                && (ptrCast.Type is TypeConstraint.NativePointer or TypeConstraint.Unknown
                    || ptrCast.Type is TypeConstraint.Integer intTarget && intTarget.Width >= facts.PointerBytes * 8):
                return Eval(ptrCast.Operand, depth + 1, ref failure);
            // ARM64 uxtw 零扩展 32 位下标到 64 位（and x, x, #0xffffffff）：与 zero_extend 等价。
            case SemanticExpression.Binary { Operator: "&" } mask
                when facts.PointerBytes == 8
                    && AccessPathFacts.TryInteger(mask.Right, out var rightMask) && rightMask == 0xFFFFFFFFL
                    && mask.Left.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown:
                return Eval(mask.Left, depth + 1, ref failure);
            case SemanticExpression.Binary { Operator: "&" } mask
                when facts.PointerBytes == 8
                    && AccessPathFacts.TryInteger(mask.Left, out var leftMask) && leftMask == 0xFFFFFFFFL
                    && mask.Right.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown:
                return Eval(mask.Right, depth + 1, ref failure);
            case SemanticExpression.AddressOf { Target: var addrTarget }:
                return addrTarget is SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement
                    && addrTarget.Type is TypeConstraint.ManagedValue { Type: { } addrValKey } && !ManagedArrayType.IsArray(addrValKey)
                    ? LinearAddress.OfBase(addrTarget)
                    : Eval(addrTarget, depth + 1, ref failure);
            // 值类型的左值出现在地址位置上：帧变量恢复把 `sp + off` 换成了槽局部（`store(v, t, 4)`），字段链 / 元素同理——
            // 那是这颗值的存储起点，不是值本身，不展开它的定义。
            case SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement
                when expression.Type is TypeConstraint.ManagedValue { Type: { } valueKey } && !ManagedArrayType.IsArray(valueKey):
                return LinearAddress.OfBase(expression);
            // C# fixed (T* p = arr) 产生的可空数组数据指针局部：所有非零赋值都是同一个稳定 / 快照数组 + 32。
            case SemanticExpression.Local pinned when facts.TryPinnedArrayBase(pinned.Id, out var pinnedArray, out var pinnedOffset):
                return new LinearAddress(pinnedArray, [], pinnedOffset);
            // 引用快照只借定义的类型。即使字段在本块暂时稳定，也不能把一次读取变成第二次读取。
            case SemanticExpression.Local { Type: TypeConstraint.Unknown } snapshot
                when facts.SingleDefinition(snapshot.Id) is { } source && AccessPathFacts.IsBaseType(source.Type)
                    && source is SemanticExpression.Field or SemanticExpression.ArrayElement
                        or SemanticExpression.Call or SemanticExpression.Dereference:
                return Leaf(snapshot, depth, ref failure);
            case SemanticExpression.Local local when facts.TryPureDefinition(local.Id, out var definition)
                && !AccessPathFacts.IsBaseType(local.Type):
            {
                if (_pureLocalMemo is not null && _pureLocalMemo.TryGetValue(local.Id, out var cached))
                {
                    if (cached.Value is null && cached.Failure is not null)
                    {
                        failure ??= cached.Failure;
                    }

                    return cached.Value;
                }

                _pureLocalVisiting ??= [];
                if (!_pureLocalVisiting.Add(local.Id))
                {
                    return Leaf(expression, depth, ref failure);
                }

                try
                {
                    string? localFailure = null;
                    var computed = Eval(definition, depth + 1, ref localFailure);
                    if (localFailure is not null)
                    {
                        failure ??= localFailure;
                    }

                    // 仅当结果不因剩余深度截断失败时缓存，保证 O(2^N) 算术 DAG 退化为 O(N) 且不误缓存浅层 depth 截断。
                    if (localFailure != "depth")
                    {
                        (_pureLocalMemo ??= [])[local.Id] = (computed, localFailure);
                    }

                    return computed;
                }
                finally
                {
                    _pureLocalVisiting.Remove(local.Id);
                }
            }
            case SemanticExpression.Local local when Use is { } stableAt
                && !AccessPathFacts.IsBaseType(local.Type)
                && facts.TryRegisterStableDefinition(local.Id, stableAt, out var stableDefinition):
                return Eval(stableDefinition, depth + 1, ref failure);
            // 带基址类型、定义却是 base + 非零常量 / 下标的局部是内部指针（字段 / 元素地址）：对象引用只指向对象起点，
            // ref T 标签是错的，按定义求。
            case SemanticExpression.Local local when AccessPathFacts.IsBaseType(local.Type)
                && TryInteriorPointer(local, depth) is { } interior:
                return interior;
            // 写多次的地址局部：在这个使用点上唯一到达、且一路透明的那次定义。只展开一层。
            case SemanticExpression.Local local when !_inReaching
                && Use is { } use
                && facts.AssignCount(local.Id) >= 2
                && facts.Reaching.TryResolve(local.Id, use, out var reached)
                && AccessPathFacts.IsLoosePure(reached):
            {
                if (AccessPathFacts.IsBaseType(local.Type))
                {
                    if (reached is SemanticExpression.Local or SemanticExpression.Parameter)
                    {
                        return Leaf(expression, depth, ref failure);
                    }

                    _inReaching = true;
                    try
                    {
                        string? ignored = null;
                        if (Eval(reached, depth + 1, ref ignored) is { Base: not null } reachedInterior
                            && (reachedInterior.Offset != 0 || reachedInterior.Terms.Length > 0))
                        {
                            return reachedInterior;
                        }
                    }
                    finally
                    {
                        _inReaching = false;
                    }

                    return Leaf(expression, depth, ref failure);
                }

                _inReaching = true;
                try
                {
                    return Eval(reached, depth + 1, ref failure);
                }
                finally
                {
                    _inReaching = false;
                }
            }
            default:
                return Leaf(expression, depth, ref failure);
        }
    }

    private LinearAddress? TryInteriorPointer(SemanticExpression.Local local, int depth)
    {
        // 与整数地址局部同一套展开规则：定义纯（操作数全写一次），或定义里用到写多次的局部、但从定义到这次使用之间它们没被改过
        // （AesTransform.Decrypt128 的 `x10 = ekey + (i << 2)`，i 是逐轮前进的下标）。以前内部指针只认前一种，类型又被沿用成 uint[]，
        // 整数局部能走的那条路它走不了，`(byte)(ekey[i] >> 24)` 留成了对 `ekey + i * 4 + 32` 的字节读残留。
        if (!(facts.TryPureDefinition(local.Id, out var definition)
                || Use is { } at && facts.TryRegisterStableDefinition(local.Id, at, out definition))
            || definition is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return null;
        }

        string? ignored = null;
        return Eval(definition, depth + 1, ref ignored) is { Base: not null } inner
            && (inner.Offset != 0 || inner.Terms.Length > 0)
                ? inner
                : null;
    }

    private LinearAddress? Leaf(SemanticExpression expression, int depth, ref string? failure)
    {
        // 方法自身的 ref / out 形参（param.byref）：寄存器里始终是一枚指向槽或对象的地址指针，
        // 即使被指类型是带类约束的开放泛型形参（如 `ref TQueue value` where `TQueue : Queue<TValue>`）也必须作为基址交由解析器处理。
        if (expression is SemanticExpression.Parameter byRefParam && ByRefParameterAccessFolding.IsByRef(byRefParam))
        {
            return LinearAddress.OfBase(byRefParam);
        }

        // AAPCS64 B.4：大于 16 字节的非 HFA 复合类型按「调用方拷贝的地址」传，值类型形参出现在地址里就是那份拷贝的起点
        // （UIElements ComputedStyle.ApplyStyleValue(StyleValue sv, …) 的 `ldr s0, [x1, #8]` 读的是 sv 位移 8 的字段）。
        if (expression is SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue { Type: { } passed } } byReference
            && facts.PassedByReference(passed))
        {
            return LinearAddress.OfBase(byReference with { Type = new TypeConstraint.ManagedByRef(passed, byReference.Type.Evidence) });
        }

        // AAPCS64 C.12：≤16 字节的非共享值类型按值形参装在 x(n):x(n+1) 里，第 0 个字若是引用 / 指针字段
        // （例如 lambda 形参 `ValueTuple<PedAI, Area> _`），对它按位移访存就是对该首字段解引用，交给 AccessPathResolver.LeadingPointerField。
        // >16 字节的 HFA（如 double[3]/double[4]）走浮点寄存器 d0..d3，绝非内存基址指针。
        if (expression is SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue { Type: { } valueParam } }
            && !facts.LayoutVariesWithShared(valueParam)
            && facts.IsSmallValueParam(valueParam))
        {
            return LinearAddress.OfBase(expression);
        }

        // 数组永远是引用类型：解引用 ref T[] 形参后留下的 val T[] 只是标错了种类，按数组引用用。
        if (expression.Type is TypeConstraint.ManagedValue { Type: var arrayKey } && ManagedArrayType.IsArray(arrayKey))
        {
            expression = expression with { Type = new TypeConstraint.ManagedReference(arrayKey, expression.Type.Evidence) };
        }

        // 基址是什么先问来源引擎：这颗值是某个类的静态存储块的地址（klass-&gt;static_fields，不管 klass 是从哪条链取到的、经没经过汇合）时，
        // 它就是基址，位移落在哪个静态字段上由解析器按布局定。表达式自己被标成什么型不作数（它常被标成声明类的对象引用）。
        if (Analysis.Origins.OriginScope.KindOf(expression) is { Runtime: Analysis.Origins.RuntimeKind.StaticStorage }
            || IsStaticStorageLike(expression, facts))
        {
            return LinearAddress.OfBase(expression);
        }

        // 这颗值是指向一颗值类型的值的指针（按地址传的大结构体形参、ref / out / in、值类型的 this——不管在寄存器之间抄过几次）：
        // 它就是那颗值的存储的地址，按被指类型的布局解。以前只有地址里直接写着形参结点时才认得。
        if (expression is SemanticExpression.Local
            && Analysis.Origins.OriginScope.KindOf(expression) is { Runtime: Analysis.Origins.RuntimeKind.ValuePointer, Subject: { } pointee })
        {
            return LinearAddress.OfBase(
                Analysis.Origins.OriginScope.ParameterOf(expression) is { } origin
                    ? new SemanticExpression.Parameter(origin.Index, origin.Name, new TypeConstraint.ManagedByRef(pointee, expression.Evidence), expression.Evidence)
                    : expression with { Type = new TypeConstraint.ManagedByRef(pointee, expression.Type.Evidence) });
        }

        if (AccessPathFacts.IsBaseType(expression.Type))
        {
            if (facts.IsTrustedBase(expression, out var reason))
            {
                return LinearAddress.OfBase(expression);
            }

            if (IsRuntimeDescriptorBase(expression, facts, isRoot: depth == 0))
            {
                return LinearAddress.OfRuntimeDescriptor(expression);
            }

            failure ??= reason;
            return null;
        }

        // 未定型局部（如结构化片段里由父块到达定义带入的 `arr = obj.Items`）：
        // 保留局部自身作接收者（避免重算父块字段/调用），借其单一/外层可信定义的类型作托管基址。
        if (expression is SemanticExpression.Local untypedLocal
            && expression.Type is TypeConstraint.Unknown
            && facts.SingleDefinition(untypedLocal.Id) is { } outerDef
            && AccessPathFacts.IsBaseType(outerDef.Type)
            && facts.IsTrustedBase(outerDef, out _))
        {
            return LinearAddress.OfBase(untypedLocal with { Type = outerDef.Type });
        }

        if (IsRuntimeDescriptorBase(expression, facts, isRoot: depth == 0))
        {
            return LinearAddress.OfRuntimeDescriptor(expression);
        }

        if (expression.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown
            && expression is SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
                or SemanticExpression.Binary or SemanticExpression.Unary)
        {
            return LinearAddress.OfIndex(expression);
        }

        failure ??= "leaf:" + expression.GetType().Name;
        return null;
    }

    private static bool IsRuntimeDescriptorBase(SemanticExpression expression, AccessPathFacts facts, bool isRoot)
    {
        var current = DerefSingle(expression, facts);
        return IsTypeInfoLike(current, facts)
            || IsArrayBoundsLike(current, facts)
            || IsStaticStorageLike(current, facts)
            || IsThreadStaticBlockLike(expression, current, facts, isRoot);
    }

    private static SemanticExpression DerefSingle(SemanticExpression expression, AccessPathFacts facts)
    {
        var current = expression;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local loc && facts.SingleDefinition(loc.Id) is { } def; depth++)
        {
            if (ReferenceEquals(def, current))
            {
                break;
            }

            current = def;
        }

        return current;
    }

    private static bool IsTypeInfoLike(SemanticExpression expression, AccessPathFacts facts, int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        var current = DerefSingle(expression, facts);
        if (current is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || name.StartsWith("typeof:", StringComparison.Ordinal)))
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { Length: 1 or 2 } args }
            && (args.Length == 1 || AccessPathFacts.TryInteger(args[1], out var zero) && zero == 0)
            && IsTypeInfoLike(args[0], facts, depth + 1);
    }

    private static bool IsStaticStorageLike(SemanticExpression expression, AccessPathFacts facts) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var owner, var disp, ..] }
        && AccessPathFacts.TryInteger(disp, out var offset)
        && offset > 0
        && IsTypeInfoLike(owner, facts);

    private static bool IsArrayBoundsLike(SemanticExpression expression, AccessPathFacts facts, int depth = 0)
    {
        if (depth > 2)
        {
            return false;
        }

        // 自底向上改写时，load(bounds, k*16) 已先收成 arr.GetLength(k)，外层对它 +8 是 GetLowerBound(k)。
        if (expression is SemanticExpression.Call { DisplayName: "GetLength", Receiver: { } lenArr, Arguments: [var dimArg] }
            && AccessPathFacts.TryInteger(dimArg, out var dim)
            && dim is >= 0 and < 32
            && (ManagedArrayType.IsArray(lenArr.Type) || ManagedArrayType.IsArray(DerefSingle(lenArr, facts).Type)))
        {
            return true;
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var owner, var disp, ..] }
            || !AccessPathFacts.TryInteger(disp, out var offset))
        {
            return false;
        }

        if (offset == facts.ArrayLayout.BoundsOffset)
        {
            var derefOwner = DerefSingle(owner, facts);
            if (ManagedArrayType.IsArray(owner.Type) || ManagedArrayType.IsArray(derefOwner.Type))
            {
                return true;
            }
        }

        // &bounds[k]：load(load(arr, BoundsOffset), k*BoundsStride)
        return offset >= 0
            && offset % facts.ArrayLayout.BoundsStride == 0
            && offset <= facts.ArrayLayout.BoundsStride * 32
            && IsArrayBoundsLike(DerefSingle(owner, facts), facts, depth + 1);
    }

    private static bool IsThreadStaticBlockLike(SemanticExpression original, SemanticExpression current, AccessPathFacts facts, bool isRoot) =>
        current switch
        {
            SemanticExpression.NewObject
            {
                Arguments.IsDefaultOrEmpty: true,
                Members.IsDefaultOrEmpty: true,
                CollectionItems.IsDefaultOrEmpty: true
            } when original is SemanticExpression.NewObject => true,
            SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ThreadStaticData } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" or "object_new" or "il2cpp.thread_static_data", Arguments: var args } =>
                args.Any(arg => IsTypeInfoLike(arg, facts)) || (isRoot && current.Type is TypeConstraint.Unknown && args.IsDefaultOrEmpty),
            _ => false
        };

    private static bool IsArrayBoundLengthDescriptor(SemanticExpression expression, AccessPathFacts facts)
    {
        var current = DerefSingle(expression, facts);
        if (current is SemanticExpression.Call { DisplayName: "GetLength", Receiver: { } lenArr, Arguments: [var dimArg] }
            && AccessPathFacts.TryInteger(dimArg, out var dim)
            && dim is >= 0 and < 32
            && (ManagedArrayType.IsArray(lenArr.Type) || ManagedArrayType.IsArray(DerefSingle(lenArr, facts).Type)))
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var owner, var disp, ..] }
            && AccessPathFacts.TryInteger(disp, out var offset)
            && offset >= 0
            && offset % facts.ArrayLayout.BoundsStride == 0
            && offset <= facts.ArrayLayout.BoundsStride * 32
            && IsArrayBoundsPointer(DerefSingle(owner, facts), facts);
    }

    private static bool IsArrayBoundsPointer(SemanticExpression expression, AccessPathFacts facts) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var owner, var disp, ..] }
        && AccessPathFacts.TryInteger(disp, out var offset)
        && offset == facts.ArrayLayout.BoundsOffset
        && (ManagedArrayType.IsArray(owner.Type) || ManagedArrayType.IsArray(DerefSingle(owner, facts).Type));

    private LinearAddress? Add(LinearAddress? left, LinearAddress? right, ref string? failure)
    {
        if (left is null || right is null)
        {
            return null;
        }

        if (left.Base is not null && right.Base is not null)
        {
            // 多维数组寻址里 arr.GetLength(k) / bounds[k].length 作为整数维长与数组基址相加，不是独立的指针基址。
            if (left.RuntimeDescriptorOnly && !right.RuntimeDescriptorOnly
                && left.Terms.Length == 0 && left.Offset == 0
                && IsArrayBoundLengthDescriptor(left.Base, facts))
            {
                left = LinearAddress.OfIndex(left.Base);
            }
            else if (right.RuntimeDescriptorOnly && !left.RuntimeDescriptorOnly
                && right.Terms.Length == 0 && right.Offset == 0
                && IsArrayBoundLengthDescriptor(right.Base, facts))
            {
                right = LinearAddress.OfIndex(right.Base);
            }
            else
            {
                failure ??= "two-bases";
                return null;
            }
        }

        var terms = left.Terms.ToList();
        foreach (var term in right.Terms)
        {
            var same = terms.FindIndex(existing => AccessPathFacts.SameValue(existing.Index, term.Index));
            if (same >= 0)
            {
                terms[same] = terms[same] with { Scale = terms[same].Scale + term.Scale };
            }
            else
            {
                terms.Add(term);
            }
        }

        terms.RemoveAll(term => term.Scale == 0);
        var runtimeOnly = left.Base is not null ? left.RuntimeDescriptorOnly : right.RuntimeDescriptorOnly;
        return new LinearAddress(left.Base ?? right.Base, [.. terms], unchecked(left.Offset + right.Offset), runtimeOnly);
    }

    private LinearAddress? Scale(LinearAddress? value, long factor, ref string? failure)
    {
        if (value is null)
        {
            return null;
        }

        if (value.Base is not null)
        {
            // 多维数组寻址里 arr.GetLength(k) / bounds[k].length 被乘以步长或左移（如 GetLength(2) << 2），
            // 此时它是整数维长项，不应按 &bounds[k] 运行时描述符基址拒掉。
            if (value.RuntimeDescriptorOnly && value.Terms.Length == 0 && value.Offset == 0
                && IsArrayBoundLengthDescriptor(value.Base, facts))
            {
                value = LinearAddress.OfIndex(value.Base);
            }
            else
            {
                failure ??= factor == -1 ? "negated-base" : "scaled-base";
                return null;
            }
        }

        return new LinearAddress(
            null,
            value.Terms.Select(term => term with { Scale = unchecked(term.Scale * factor) }).ToImmutableArray(),
            unchecked(value.Offset * factor));
    }

    private bool TryExtractScaleFactor(SemanticExpression expression, int depth, out SemanticExpression inner, out long factor)
    {
        inner = expression;
        factor = 1;
        if (depth > MaxDepth)
        {
            return false;
        }

        while (expression is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } widen
            && widen.Operand.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown)
        {
            expression = widen.Operand;
        }

        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right }
                when AccessPathFacts.TryInteger(right, out var r) && r != 0 && r != 1:
                inner = left;
                factor = r;
                return true;
            case SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right }
                when AccessPathFacts.TryInteger(left, out var l) && l != 0 && l != 1:
                inner = right;
                factor = l;
                return true;
            case SemanticExpression.Binary { Operator: "<<", Left: var left, Right: var right }
                when AccessPathFacts.TryInteger(right, out var shift) && shift is > 0 and <= 16:
                inner = left;
                factor = 1L << (int)shift;
                return true;
            case SemanticExpression.Local local when facts.TryPureDefinition(local.Id, out var def):
                return TryExtractScaleFactor(def, depth + 1, out inner, out factor);
            default:
                return false;
        }
    }
}
