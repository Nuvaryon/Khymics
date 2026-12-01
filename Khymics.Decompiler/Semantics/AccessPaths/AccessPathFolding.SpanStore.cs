using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 一次写盖住好几个字段：成对写（<c>stp</c>）的每条 lane 各落一个字段，或一次宽的零值写（<c>stp xzr, xzr</c>、
    /// <c>str xzr</c> 清两颗 int、<c>stp q0, q0</c> 清一段结构体）盖住一串字段。解析器只认「一次访问落在一个字段里」，
    /// 这样的写以前整条留成 <c>store.compound</c> / <c>store.unknown</c>——对象字段、值类型局部、值类型的 this 都一样
    /// （`points[index].position = pos` 编成 <c>stp s0, s1, [x8, #36]</c> + <c>str s2, [x8, #44]</c>，z 那条收了，x、y 那条成对写留着）。
    /// 按 lane 拆：每条 lane 按自己的宽度解成一个字段写，值比 lane 宽（lane 0 约定的 HFA 值）时取它的首个叶子字段；
    /// 零值 lane 解不成单个字段时，以基址为容器、按布局把 lane 区间里的每个叶子字段各写一个零（部分落在区间里的值类型字段下钻）。
    /// 任一条 lane 解不出就整条不动。判据只有地址求值与 metadata 布局。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? TryFieldSpanStore(
        SemanticStatement statement,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        ref int nextLocal,
        SemanticBlock? currentBlock = null,
        int currentIndex = -1) =>
        statement is SemanticStatement.StoreIntrinsic store
            && SpanStore(store, evaluator, resolver, out _, ref nextLocal, currentBlock, currentIndex) is { } assignments
            // 一次 store.unknown 恰好落在一个字段上是普通字段写，归 RewriteStore。
            && !(store.Name == "store.unknown" && assignments.Count == 1)
                ? assignments
                : null;

    /// <summary>拆分本体；拆不开时给出原因码（残留普查按它聚合）。</summary>
    private static IReadOnlyList<SemanticStatement>? SpanStore(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        out string? failure)
    {
        var dummyNextLocal = 1_000_000;
        return SpanStore(store, evaluator, resolver, out failure, ref dummyNextLocal, currentBlock: null, currentIndex: -1);
    }

    private static IReadOnlyList<SemanticStatement>? SpanStore(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        out string? failure,
        ref int nextLocal,
        SemanticBlock? currentBlock,
        int currentIndex)
    {
        failure = null;
        if (store.Name is not ("store.compound" or "store.unknown") || SpanStoreParts(store) is not var (values, target, offset)
            || values.Length == 0)
        {
            failure = "span:arity";
            return null;
        }

        // 降层没记下访问宽度时，只有一路的写按值本身的宽度算；多路同宽标量（如 stp xzr, x8）按各路等宽推算。
        var width = store.AccessWidth > 0
            ? store.AccessWidth
            : values.Length == 1
                ? ValueWidth(values[0], resolver)
                : UniformLaneWidth(values, resolver) is > 0 and var uniform ? uniform * values.Length : 0;
        if (width <= 0 || width % values.Length != 0)
        {
            failure = "span:width";
            return null;
        }

        if (evaluator.EvaluateRaw(target, out var evalFailure) is not { } address)
        {
            failure = "span:address:" + evalFailure;
            return null;
        }

        var lane = width / values.Length;
        var assignments = new List<SemanticStatement>();
        for (var index = 0; index < values.Length; index++)
        {
            var at = AddressEvaluator.Rebase(address with { Offset = unchecked(address.Offset + offset + (long)index * lane) })!;
            if (LaneAssignments(values[index], at, lane, store.Evidence, evaluator, resolver, out var laneFailure, ref nextLocal, currentBlock, currentIndex) is not { } written)
            {
                failure = $"span:lane{index}:{laneFailure}";
                return null;
            }

            assignments.AddRange(written);
        }

        return assignments;
    }

    /// <summary>
    /// 一次写全落在值类型的填充上（块拷贝裁下来的边角，<see cref="ShadowedStoreNarrowing"/> 收窄之后只剩这几个字节）：什么也没写。
    /// 容器是数组元素或值类型的槽；对象这一层的空隙可能只是量不到的布局，不算。
    /// </summary>
    private static bool IsPaddingStore(SemanticStatement statement, AddressEvaluator evaluator, AccessPathResolver resolver)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and var width } store
            || store.Arguments[0] is not SemanticExpression.Local
            || StoreAddress(store, evaluator, out _, out _) is not { } address)
        {
            return false;
        }

        if (address.Base is { } array && ManagedArrayType.IsArray(array.Type))
        {
            if (resolver.ElementLayout(array.Type) is not ({ } element, var stride))
            {
                return false;
            }

            var within = (address.Offset - ManagedArrayType.VectorOffset) % stride;
            within = within < 0 ? within + stride : within;
            return within + width <= stride && resolver.IsPadding(element, within, within + width);
        }

        if (!address.Terms.IsEmpty || SpanContainer(address, resolver) is not (_, var owner))
        {
            return false;
        }

        if (resolver.IsValueOwner(owner))
        {
            return resolver.ValueSize(owner) is { } size
                && address.Offset >= 0
                && address.Offset + width <= size
                && resolver.IsPadding(owner, address.Offset, address.Offset + width);
        }

        // 引用类型对象内的值类型字段（如 Nullable<double> 的内部对齐填充 [hasValue+1 .. value)）：
        // 整段写完全落在某个已绑定值类型字段内部的填充区上，同样什么也没写。
        return resolver.Lookup.FindEnclosingValueField(owner, address.Offset, out var fieldStart, resolver.Context)
                is { Type: TypeConstraint.ManagedValue { Type: { } fieldType } }
            && resolver.ValueSize(fieldType) is { } fieldSize
            && address.Offset - fieldStart >= 0
            && address.Offset - fieldStart + width <= fieldSize
            && resolver.IsPadding(fieldType, address.Offset - fieldStart, address.Offset - fieldStart + width);
    }

    private static int ValueWidth(SemanticExpression value, AccessPathResolver resolver) => value.Type switch
    {
        TypeConstraint.Float { Width: var bits } => bits / 8,
        TypeConstraint.Integer { Width: var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } => bits / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: { } key } => resolver.ValueSize(key) ?? 0,
        _ => 0
    };

    /// <summary>写的各条 lane、目标与常数位移：<c>store.unknown(v, addr[, off|idx])</c>，<c>store.compound(v0[, v1], addr[, off])</c>。</summary>
    private static (SemanticExpression[] Values, SemanticExpression Target, long Offset)? SpanStoreParts(
        SemanticStatement.StoreIntrinsic store)
    {
        var arguments = store.Arguments;
        if (arguments.Length < 2)
        {
            return null;
        }

        // 寄存器变址写（`str d0/q0, [base, index]`）：与 AccessPathFolding.StoreAddress 保持一致，地址是 base + index。
        if ((store.Name == "store.unknown" || store.ValueCount == 1)
            && arguments.Length == 3
            && !AccessPathFacts.TryInteger(arguments[2], out _))
        {
            var sum = new SemanticExpression.Binary("+", arguments[1], arguments[2], arguments[2].Type, store.Evidence);
            return ([arguments[0]], sum, 0L);
        }

        var offset = 0L;
        var count = arguments.Length;
        if (count >= 3 && AccessPathFacts.TryInteger(arguments[^1], out var displacement)
            && !(store.Name == "store.compound" && count == 3 && AccessPathFacts.TryInteger(arguments[1], out _)))
        {
            offset = displacement;
            count--;
        }

        var values = arguments[..(count - 1)].ToArray();
        return store.Name == "store.unknown" && values.Length != 1
            ? null
            : (values, arguments[count - 1], offset);
    }

    private static IReadOnlyList<SemanticStatement>? LaneAssignments(
        SemanticExpression value,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver,
        out string? failure)
    {
        var dummyNextLocal = 1_000_000;
        return LaneAssignments(value, at, lane, evidence, evaluator: null, resolver, out failure, ref dummyNextLocal, currentBlock: null, currentIndex: -1);
    }

    private static IReadOnlyList<SemanticStatement>? LaneAssignments(
        SemanticExpression value,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AddressEvaluator? evaluator,
        AccessPathResolver resolver,
        out string? failure,
        ref int nextLocal,
        SemanticBlock? currentBlock,
        int currentIndex)
    {
        failure = null;
        if (IsZeroValue(value))
        {
            var zero = ZeroLane(at, lane, evidence, resolver)
                ?? StaticConstantLane(0UL, at, lane, evidence, resolver)
                ?? ArrayConstantLane(0UL, at, lane, evidence, resolver, allZero: true);
            failure = zero is null ? "zero" : null;
            return zero;
        }

        // clang MergeConsecutiveStores 把连续的常数初始化（枚举 / 整数 / 浮点 / bool / null）打包成单条 64 位或 32 位宽写
        // （如 iTween.Defaults..cctor 的 `stp xzr, #0x4040000000000000, [static_fields, #8]`）：按小端精确字节切片拆回各字段。
        if (lane is 2 or 4 or 8
            && AccessPathFacts.TryInteger(value, out var packedInt))
        {
            var packedBits = unchecked((ulong)packedInt);
            if (StaticConstantLane(packedBits, at, lane, evidence, resolver) is { } staticPacked)
            {
                return staticPacked;
            }

            if (InstanceConstantLane(packedBits, at, lane, evidence, resolver) is { } instancePacked)
            {
                return instancePacked;
            }

            if (ArrayConstantLane(packedBits, at, lane, evidence, resolver, allZero: false) is { } arrayPacked)
            {
                return arrayPacked;
            }
        }

        // AArch64 `EXT Vd.16B, Vn.16B, Vm.16B, #shift`：拼接 Vn[shift..16) 与 Vm[0..shift) 写入目标 16 字节区间
        // （例如交换两颗相邻字段 `InstanceName` / `InstanceId`，或旋转向量分量）。
        if (TryExtLaneSpanCopy(value, at, lane, evidence, resolver, ref nextLocal) is { } extCopied)
        {
            return extCopied;
        }

        // 相邻标量/浮点对整段搬运（如 `ldr d0, [src, #f0]; str d0, [dst, #g0]`，SimpleScrollSnap.Reset）：
        // 先于 `value:intrinsic` 拒绝之前尝试按源/目标叶子区间精确展开，带防覆盖临时快照。
        if (LaneSpanCopy(value, at, lane, evidence, evaluator, resolver, ref nextLocal, currentBlock, currentIndex) is { } copied)
        {
            return copied;
        }

        // 还挂着 intrinsic 的 lane 值（`load.register_lane(v, 1)`、`load.compound_part(q, 1)`）写进字段也收不干净；
        // 两寄存器整颗值的那种归 TryTwoLaneValueStore。
        if (value is SemanticExpression.RuntimeIntrinsic { Name: not "Default" } or SemanticExpression.Unknown)
        {
            failure = "value:intrinsic";
            return null;
        }

        failure = "value:shape";
        foreach (var (laneValue, access) in LaneCandidates(value, at, lane, evidence, resolver))
        {
            // 种类未知的寄存器值（v0、v1 里调用留下的浮点）：按 lane 宽解，落到的槽必须正好一条 lane 宽。
            var untyped = access is TypeConstraint.Unknown;
            resolver.AccessBytes = untyped ? lane : 0;
            try
            {
                if (resolver.Resolve(at, access, evidence, out var resolveFailure) is { } lvalue && !AccessPathResolver.IsReadOnlyRuntimeMember(lvalue)
                    && (!untyped || resolver.SlotWidth(lvalue.Type) == lane))
                {
                    failure = null;
                    return [new SemanticStatement.Assign(lvalue, Retarget(laneValue, lvalue.Type), evidence)];
                }

                failure = "resolve:" + resolveFailure;
            }
            finally
            {
                resolver.AccessBytes = 0;
            }
        }

        return null;
    }

    /// <summary>
    /// 这条 lane 实际写进去的值与它的访问种类，依次试：宽度正好等于 lane 的标量 / 引用；整颗正好一条 lane 宽的值类型
    /// （按它自己的类型，再按同宽整数——枚举在 lane 0 约定下也会定成值类型）；lane 0 约定下定成整颗 HFA、只占这条 lane 的
    /// 寄存器值取首个叶子字段。
    /// </summary>
    private static IEnumerable<(SemanticExpression Value, TypeConstraint Access)> LaneCandidates(
        SemanticExpression value,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        switch (value.Type)
        {
            case TypeConstraint.Float { Width: var bits } when bits == lane * 8:
                yield return (value, value.Type);
                yield break;
            case TypeConstraint.Integer { Width: var bits } when bits == lane * 8:
                yield return (value, value.Type);
                yield break;
            case TypeConstraint.Enum { Underlying.Width: var bits } when bits == lane * 8:
                yield return (value, value.Type);
                yield break;
            case TypeConstraint.ManagedReference or TypeConstraint.NativePointer when lane == 8:
                yield return (value, value.Type);
                yield break;
            case TypeConstraint.Unknown:
                yield return (value, value.Type);
                yield break;
            case TypeConstraint.ManagedValue { Type: { } key }:
                if (resolver.ValueSize(key) == lane)
                {
                    yield return (value, value.Type);
                    yield return (value, new TypeConstraint.Integer(lane * 8, Signedness.Signed, evidence));
                    yield break;
                }

                // 完全共享泛型的开放布局（如 `UniTask<ValueTuple<T, T1>>`）：字段 `result` 在开放定义里占 8 字节（下一字段 `token` 紧挨在 +8），
                // 代换后的字段类型体积大于 lane，但它在宿主布局里真正分配到的槽宽不超过 lane。此时这一路写的正是整颗同名同型字段，不能下钻切掉其余成员。
                if (WholeFieldFitsOwnerSlot(at, lane, key, resolver))
                {
                    yield return (value, value.Type);
                    yield break;
                }

                foreach (var access in new TypeConstraint[]
                         {
                             new TypeConstraint.Float(lane * 8, evidence),
                             new TypeConstraint.Integer(lane * 8, Signedness.Signed, evidence)
                         })
                {
                    if (resolver.ResolveValueField(value, key, 0, access, evidence) is { } first)
                    {
                        yield return (first, first.Type);
                        yield break;
                    }
                }

                yield break;
        }
    }

    /// <summary>
    /// 目标地址 <paramref name="at"/> 在宿主布局里恰好落在一颗类型为 <paramref name="valueKey"/> 的顶层字段上，
    /// 且该字段到宿主下一个字段（或宿主末尾）之间的空间不超过 <paramref name="lane"/> 字节。
    /// </summary>
    private static bool WholeFieldFitsOwnerSlot(LinearAddress at, int lane, TypeKey valueKey, AccessPathResolver resolver)
    {
        // 只针对代换后体积大于（或无法量出）lane 的开放泛型槽（如 UniTask<ValueTuple<T, T1>> 的 result@8 占 8 字节）；
        // 绝不把更窄的枚举/结构体（如 4 字节枚举落进 16 字节 str q）误判为整槽而吞掉后续相邻字段。
        if (!at.Terms.IsEmpty
            || resolver.ValueSize(valueKey) is { } valueSize && valueSize <= lane
            || SpanContainer(at, resolver) is not var (_, owner)
            || resolver.Lookup.FindInstanceField(owner, at.Offset, resolver.Context) is not { Type: TypeConstraint.ManagedValue { Type: var fieldKey } }
            || !AccessPathFacts.SameType(fieldKey, valueKey))
        {
            return false;
        }

        var end = at.Offset + lane;
        // 区间 (at.Offset, end) 内若已有另一字段起步，说明此次写跨越了多个字段，绝不是单槽写。
        for (var probe = at.Offset + 1; probe < end; probe++)
        {
            if (resolver.Lookup.FindInstanceField(owner, probe, resolver.Context) is not null)
            {
                return false;
            }
        }

        if (resolver.ValueSize(owner) is { } ownerSize && end >= ownerSize)
        {
            return true;
        }

        return resolver.Lookup.FindInstanceField(owner, end, resolver.Context) is not null;
    }

    /// <summary>
    /// 零值 lane：基址没有下标项时容器就是基址本身（对象、值类型局部 / 字段、值类型的 this），lane 区间里的每个叶子字段各写一个零；
    /// 整颗盖住的嵌套值类型字段写 default，只盖住一部分的下钻到它的字段，区间切进标量字段中间就放弃。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? ZeroLane(
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        if (SpanContainer(at, resolver) is not var (container, owner)
            || resolver.LeavesInSpan(owner, at.Offset, lane) is not { } leaves)
        {
            return null;
        }

        return [.. leaves.Select(path => Chain(container, path, evidence)).Select(target =>
            (SemanticStatement)new SemanticStatement.Assign(target, TypedZero(target.Type, evidence, resolver), evidence))];
    }

    /// <summary>
    /// lane 值是值类型源上的一次字段读、lane 却比这个字段宽：按 lane 0 约定，寄存器里装的是源从这个字段起的 lane 宽一段
    /// （<c>ldp q0, q1, [src]</c> / <c>stp q0, q1, [dst]</c> 整段搬结构体，每条 lane 的值写成那一段的首个字段）。
    /// 源这一段与目标 lane 区间的叶子字段名字、类型逐个对得上时，逐个发 <c>目标叶子 = 源叶子</c>。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? LaneSpanCopy(
        SemanticExpression value,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AddressEvaluator? evaluator,
        AccessPathResolver resolver,
        ref int nextLocal,
        SemanticBlock? currentBlock,
        int currentIndex)
    {
        // 路径 1：源是直接的 `load.compound` 或稳定的单定义 `load.compound` 局部（如 `ldr d0, [src, #f0]; str d0, [dst, #g0]` 搬运相邻双 float 字段）。
        // 仅拆堆对象上完整顶层兄弟字段（Path.Length == 1），不把栈上传参缓冲里 >16B 大结构体的 16B 局部块（如 BackgroundSize/Rotate）切碎成散字段。
        if (evaluator is not null && lane is 8 or 16)
        {
            SemanticExpression.RuntimeIntrinsic? compoundLoad = value as SemanticExpression.RuntimeIntrinsic;
            if (compoundLoad is { Name: not "load.compound" })
            {
                compoundLoad = null;
            }
            else if (compoundLoad is null
                && value is SemanticExpression.Local loadLocal
                && resolver.Definition?.Invoke(loadLocal.Id) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments.Length: >= 1 } defLoad
                && IsFieldLoadStableUntil(currentBlock, currentIndex, loadLocal.Id, defLoad.Arguments[0]))
            {
                compoundLoad = defLoad;
            }

            if (compoundLoad is not null
                && (compoundLoad.AccessWidth == 0 || compoundLoad.AccessWidth == lane)
                && LoadAddress(compoundLoad, evaluator, out _) is { } srcAt
                && SpanContainer(srcAt, resolver) is var (srcContainer, srcOwner)
                && SpanContainer(at, resolver) is var (dstContainer, dstOwner)
                && dstContainer.Type is TypeConstraint.ManagedReference
                && resolver.PiecesInSpan(srcOwner, srcAt.Offset, lane) is { Count: >= 2 } compoundSourcePieces
                && resolver.PiecesInSpan(dstOwner, at.Offset, lane) is { } compoundTargetPieces
                && compoundTargetPieces.Count == compoundSourcePieces.Count
                && compoundSourcePieces.All(p => p.Path.Count == 1)
                && compoundTargetPieces.All(p => p.Path.Count == 1)
                && compoundTargetPieces.Zip(compoundSourcePieces).All(pair =>
                    pair.First.Offset - at.Offset == pair.Second.Offset - srcAt.Offset
                    && pair.First.Width == pair.Second.Width
                    && TypeConstraintShape.Same(pair.First.Path[^1].Type, pair.Second.Path[^1].Type)))
            {
                var compoundPairs = compoundTargetPieces.Zip(compoundSourcePieces)
                    .Select(pair => (Dst: Chain(dstContainer, pair.First.Path, evidence), Src: Chain(srcContainer, pair.Second.Path, evidence), DstOffset: pair.First.Offset, SrcOffset: pair.Second.Offset))
                    .ToList();
                return EmitNonClobberingSpanAssignments(compoundPairs, evidence, ref nextLocal);
            }
        }

        var fieldExpr = value as SemanticExpression.Field;
        if (fieldExpr is null
            && value is SemanticExpression.Local local
            && resolver.Definition?.Invoke(local.Id) is SemanticExpression.Field { Receiver: { } defReceiver } defField
            && IsFieldLoadStableUntil(currentBlock, currentIndex, local.Id, defReceiver))
        {
            fieldExpr = defField;
        }

        if (fieldExpr is not { Receiver: { } source, Key: var first }
            || SourceSpanOwner(source, resolver) is not { } sourceOwner
            || ValueWidth(fieldExpr, resolver) >= lane
            || resolver.OffsetOf(sourceOwner, first) is not { } sourceStart
            || resolver.PiecesInSpan(sourceOwner, sourceStart, lane) is not { } sourcePieces
            || SpanContainer(at, resolver) is not var (container, owner)
            || resolver.PiecesInSpan(owner, at.Offset, lane) is not { } targetPieces
            || targetPieces.Count != sourcePieces.Count
            || !targetPieces.Zip(sourcePieces).All(pair =>
                pair.First.Offset - at.Offset == pair.Second.Offset - sourceStart
                && pair.First.Width == pair.Second.Width
                && TypeConstraintShape.Same(pair.First.Path[^1].Type, pair.Second.Path[^1].Type)))
        {
            return null;
        }

        var pairs = targetPieces.Zip(sourcePieces)
            .Select(pair => (Dst: Chain(container, pair.First.Path, evidence), Src: Chain(source, pair.Second.Path, evidence), DstOffset: pair.First.Offset, SrcOffset: pair.Second.Offset))
            .ToList();
        return EmitNonClobberingSpanAssignments(pairs, evidence, ref nextLocal);
    }

    private static bool IsFieldLoadStableUntil(SemanticBlock? block, int storeIndex, int localId, SemanticExpression fieldReceiver)
    {
        if (block is null || storeIndex < 0 || storeIndex >= block.Statements.Length)
        {
            return false;
        }

        var defIndex = -1;
        for (var i = storeIndex - 1; i >= 0; i--)
        {
            if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local l } && l.Id == localId)
            {
                defIndex = i;
                break;
            }
        }

        if (defIndex < 0)
        {
            return false;
        }

        var recvLocals = SemanticExpressionWalk.All(fieldReceiver).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var recvParams = SemanticExpressionWalk.All(fieldReceiver).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        for (var i = defIndex + 1; i < storeIndex; i++)
        {
            var stmt = block.Statements[i];
            if (stmt is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic
                || stmt is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter }
                || stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
                || stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } }
                || stmt is SemanticStatement.Assign { Target: SemanticExpression.Local wl } && recvLocals.Contains(wl.Id)
                || stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter wp } && recvParams.Contains(wp.Index)
                || SemanticExpressionWalk.Roots(stmt).Any(EvaluationEffects.WritesMemory))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 若逐条写入 <c>dst[i] = src[i]</c> 存在任意写后读别名（例如 <c>ext</c> 原地交换两字段或重叠前移），
    /// 先把所有源值快照到临时局部再写回目标，绝不覆盖尚未读取的字段。
    /// </summary>
    private static List<SemanticStatement> EmitNonClobberingSpanAssignments(
        List<(SemanticExpression Dst, SemanticExpression Src, long DstOffset, long SrcOffset)> pairs,
        EvidenceSet evidence,
        ref int nextLocal)
    {
        var needsTemps = false;
        for (var i = 0; i < pairs.Count && !needsTemps; i++)
        {
            for (var j = i + 1; j < pairs.Count; j++)
            {
                if (MayFieldExpressionsAlias(pairs[i].Dst, pairs[j].Src))
                {
                    needsTemps = true;
                    break;
                }
            }
        }

        if (!needsTemps)
        {
            return [.. pairs.Select(pair => (SemanticStatement)new SemanticStatement.Assign(pair.Dst, pair.Src, evidence))];
        }

        var result = new List<SemanticStatement>(pairs.Count * 2);
        var temps = new SemanticExpression.Local[pairs.Count];
        for (var i = 0; i < pairs.Count; i++)
        {
            var temp = new SemanticExpression.Local(nextLocal++, null, pairs[i].Src.Type, evidence);
            temps[i] = temp;
            result.Add(new SemanticStatement.Assign(temp, pairs[i].Src, evidence));
        }

        for (var i = 0; i < pairs.Count; i++)
        {
            result.Add(new SemanticStatement.Assign(pairs[i].Dst, temps[i], evidence));
        }

        return result;

        static bool MayFieldExpressionsAlias(SemanticExpression writeTarget, SemanticExpression readSource)
        {
            if (SemanticDefinitions.StructurallyEqual(writeTarget, readSource))
            {
                return true;
            }

            if (writeTarget is SemanticExpression.Field wf && readSource is SemanticExpression.Field rf)
            {
                if (wf.Key.Name == rf.Key.Name
                    && AccessPathFacts.SameType(wf.Key.DeclaringType, rf.Key.DeclaringType))
                {
                    // 不同值类型局部互不别名；两个托管引用/指针字段链或静态字段可能指向同一对象。
                    if (wf.IsStatic || rf.IsStatic)
                    {
                        return true;
                    }

                    if (wf.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } wl
                        && rf.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } rl
                        && wl.Id != rl.Id)
                    {
                        return false;
                    }

                    return true;
                }

                // 检查嵌套接收者（例如写 `a.s.x` 后读 `a.s`）。
                if (wf.Receiver is not null && MayFieldExpressionsAlias(wf.Receiver, readSource))
                {
                    return true;
                }

                if (rf.Receiver is not null && MayFieldExpressionsAlias(writeTarget, rf.Receiver))
                {
                    return true;
                }
            }

            return false;
        }
    }

    /// <summary>
    /// 16 字节向量字节拼接 <c>arm64.ext(lowSrc, highSrc, shift)</c> 写入目标区间：
    /// 结果字节 <c>[0, 16 - shift)</c> 来自 <c>lowSrc[shift..16)</c>，<c>[16 - shift, 16)</c> 来自 <c>highSrc[0..shift)</c>。
    /// 按精确字节偏移与叶子类型逐项配对，不依赖字段名相同（允许字段顺序交换或跨类型搬运）。
    /// 当目标与源可能别名（如原地交换相邻字段）时自动经临时局部快照，杜绝先写后读覆盖。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? TryExtLaneSpanCopy(
        SemanticExpression value,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver,
        ref int nextLocal)
    {
        if (lane != 16
            || value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ext",
                Arguments: [var lowExpr, var highExpr, var shiftExpr]
            }
            || !AccessPathFacts.TryInteger(shiftExpr, out var shift)
            || shift is <= 0 or >= 16
            || lowExpr is not SemanticExpression.Field { Receiver: { } lowReceiver, Key: var lowFirst }
            || highExpr is not SemanticExpression.Field { Receiver: { } highReceiver, Key: var highFirst }
            || SourceSpanOwner(lowReceiver, resolver) is not { } lowOwner
            || SourceSpanOwner(highReceiver, resolver) is not { } highOwner
            || resolver.OffsetOf(lowOwner, lowFirst) is not { } lowStart
            || resolver.OffsetOf(highOwner, highFirst) is not { } highStart
            || SpanContainer(at, resolver) is not var (targetContainer, targetOwner))
        {
            return null;
        }

        var lowLen = (int)(16 - shift);
        var highLen = (int)shift;
        if (resolver.PiecesInSpan(lowOwner, lowStart + shift, lowLen) is not { } lowPieces
            || resolver.PiecesInSpan(highOwner, highStart, highLen) is not { } highPieces
            || resolver.PiecesInSpan(targetOwner, at.Offset, 16) is not { } targetPieces)
        {
            return null;
        }

        var sourceEntries = new List<(long RelOffset, int Width, SemanticExpression Expr, TypeConstraint Type)>(lowPieces.Count + highPieces.Count);
        foreach (var piece in lowPieces)
        {
            sourceEntries.Add((piece.Offset - (lowStart + shift), piece.Width, Chain(lowReceiver, piece.Path, evidence), piece.Path[^1].Type));
        }

        foreach (var piece in highPieces)
        {
            sourceEntries.Add((lowLen + (piece.Offset - highStart), piece.Width, Chain(highReceiver, piece.Path, evidence), piece.Path[^1].Type));
        }

        if (sourceEntries.Count != targetPieces.Count)
        {
            return null;
        }

        var pairs = new List<(SemanticExpression Dst, SemanticExpression Src, long DstOffset, long SrcOffset)>(targetPieces.Count);
        for (var i = 0; i < targetPieces.Count; i++)
        {
            var dst = targetPieces[i];
            var src = sourceEntries[i];
            var dstRel = dst.Offset - at.Offset;
            if (dstRel != src.RelOffset
                || dst.Width != src.Width
                || !TypeConstraintShape.Same(dst.Path[^1].Type, src.Type))
            {
                return null;
            }

            pairs.Add((Chain(targetContainer, dst.Path, evidence), src.Expr, dst.Offset, src.RelOffset));
        }

        return EmitNonClobberingSpanAssignments(pairs, evidence, ref nextLocal);
    }

    /// <summary>跨字段 span 拷贝源的布局宿主：值类型局部 / 字段、值类型 this / byref，或普通引用类型对象。</summary>
    private static TypeKey? SourceSpanOwner(SemanticExpression receiver, AccessPathResolver resolver) => receiver.Type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } when resolver.IsValueOwner(key) => key,
        TypeConstraint.ManagedReference { Type: { } key } when resolver.IsValueThis(receiver, key) => key,
        TypeConstraint.ManagedReference { Type: { } key } when resolver.ObjectLayoutOwner(key) is { } layout => layout,
        TypeConstraint.ManagedByRef { Type: { } key } when resolver.IsValueOwner(key) => key,
        _ => null
    };

    /// <summary>
    /// 没有下标项时 lane 写进的容器就是基址本身：普通对象、值类型局部 / 字段、值类型的 byref 或 this。数组元素不在此列。
    /// </summary>
    private static (SemanticExpression Container, TypeKey Owner)? SpanContainer(LinearAddress at, AccessPathResolver resolver)
    {
        if (at is not { Base: { } container, Terms.Length: 0 } || ManagedArrayType.IsArray(container.Type))
        {
            return null;
        }

        return container.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } when resolver.IsValueThis(container, key) => (container, key),
            TypeConstraint.ManagedReference { Type: { } key } when resolver.ObjectLayoutOwner(key) is { } layout => (container, layout),
            TypeConstraint.ManagedByRef { Type: { } key } when resolver.IsValueOwner(key) => (container, key),
            TypeConstraint.ManagedValue { Type: { } key } when resolver.IsValueOwner(key) => (container, key),
            _ => null
        };
    }

    private static SemanticExpression Chain(SemanticExpression container, IReadOnlyList<InstanceFieldBinding> path, EvidenceSet evidence)
    {
        var target = container;
        foreach (var binding in path)
        {
            target = new SemanticExpression.Field(binding.Key, target, false, binding.Type, evidence);
        }

        return target;
    }

    private static int UniformLaneWidth(SemanticExpression[] values, AccessPathResolver resolver)
    {
        var first = ValueWidth(values[0], resolver);
        if (first <= 0)
        {
            return 0;
        }

        // 无 AccessWidth 的多路写中，32 位整数操作数可能来自被收窄的 64 位寄存器（stp x0, x1）；
        // 仅放行显式浮点（stp s0, s1）或 8/16 字节类型，避免把 stp x 误拆成 +0/+4。
        if (first < 8 && values.Any(v => v.Type is not TypeConstraint.Float { Width: 32 }))
        {
            return 0;
        }

        for (var i = 1; i < values.Length; i++)
        {
            if (ValueWidth(values[i], resolver) != first)
            {
                return 0;
            }
        }

        return first;
    }

    /// <summary>
    /// 静态存储块（<c>Il2CppClass::static_fields</c>）上的一条常数写（零或非零小端打包常量）：
    /// 按 <see cref="IStaticFieldLookup.CompleteStaticFields"/> 把区间 <c>[at.Offset, at.Offset + lane)</c> 内的全部静态字段逐一拆出，
    /// 任一字段跨出区间或切片与类型不合法则放弃。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? StaticConstantLane(
        ulong bits,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        if (at is not { Base: { } leaf, Terms.Length: 0 }
            || (Analysis.Origins.OriginScope.KindOf(leaf) is { Runtime: Analysis.Origins.RuntimeKind.StaticStorage, Subject: { } fromOrigin }
                ? fromOrigin
                : resolver.TrySemanticStaticStorageOwner(leaf)) is not { } holder
            || resolver.Lookup is not IStaticFieldLookup staticLookup
            || staticLookup.CompleteStaticFields(holder) is not { Length: > 0 } fields)
        {
            return null;
        }

        var start = at.Offset;
        var end = start + lane;
        var covered = new List<(ValueTypeField Field, int Width)>();
        foreach (var field in fields)
        {
            if (resolver.SlotWidth(field.Type) is not { } width || width <= 0)
            {
                if (field.Offset >= start && field.Offset < end)
                {
                    return null;
                }

                continue;
            }

            var fStart = field.Offset;
            var fEnd = fStart + width;
            if (fEnd <= start || fStart >= end)
            {
                continue;
            }

            if (fStart < start || fEnd > end)
            {
                return null;
            }

            covered.Add((field, width));
        }

        if (covered.Count == 0)
        {
            return null;
        }

        covered.Sort((a, b) => a.Field.Offset.CompareTo(b.Field.Offset));
        var assignments = new List<SemanticStatement>(covered.Count);
        foreach (var (field, width) in covered)
        {
            var rel = (int)(field.Offset - start);
            var target = new SemanticExpression.Field(field.Key, null, true, field.Type, evidence);
            if (!TrySlicePackedConstant(bits, rel, width, field.Type, evidence, resolver, out var sliced))
            {
                return null;
            }

            assignments.Add(new SemanticStatement.Assign(target, sliced, evidence));
        }

        return assignments;
    }

    /// <summary>
    /// 对象或值类型容器上的一条非零小端打包常量写（至少覆盖 2 个叶子字段时拆分；单字段归正常路径）。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? InstanceConstantLane(
        ulong bits,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        if (SpanContainer(at, resolver) is not var (container, owner)
            || resolver.PiecesInSpan(owner, at.Offset, lane) is not { Count: >= 2 } pieces)
        {
            return null;
        }

        var assignments = new List<SemanticStatement>(pieces.Count);
        foreach (var piece in pieces)
        {
            var rel = (int)(piece.Offset - at.Offset);
            if (rel < 0 || rel + piece.Width > lane)
            {
                return null;
            }

            var target = Chain(container, piece.Path, evidence);
            if (!TrySlicePackedConstant(bits, rel, piece.Width, target.Type, evidence, resolver, out var sliced))
            {
                return null;
            }

            assignments.Add(new SemanticStatement.Assign(target, sliced, evidence));
        }

        return assignments;
    }

    /// <summary>
    /// 标量 / 枚举数组（<c>char[]</c> / <c>byte[]</c> / <c>bool[]</c> / <c>short[]</c> / <c>int[]</c> / <c>float[]</c> / <c>Enum[]</c>）上的一条
    /// 小端打包常量宽写（如 clang MergeConsecutiveStores 把 <c>arr[i] = 'ॣ'; arr[i + 1] = '\0';</c> 合并成的 4 字节 <c>stur w26, [x24, #-2]</c>）：
    /// 至少覆盖 2 个连续元素且对齐元素步长时，按小端精确切片拆回逐元素赋值，绝不静默丢弃高位元素。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? ArrayConstantLane(
        ulong bits,
        LinearAddress at,
        int lane,
        EvidenceSet evidence,
        AccessPathResolver resolver,
        bool allZero)
    {
        if (!allZero && lane > 8)
        {
            return null;
        }

        var savedBytes = resolver.AccessBytes;
        var savedExact = resolver.ExactWidth;
        try
        {
            resolver.AccessBytes = 0;
            resolver.ExactWidth = false;
            if (resolver.Resolve(at, new TypeConstraint.Unknown(evidence), evidence, out _)
                    is not SemanticExpression.ArrayElement { Second: null, Type: var elemType }
                || elemType is not (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                || resolver.SlotWidth(elemType) is not (> 0 and var elemWidth)
                || elemWidth >= lane
                || lane % elemWidth != 0)
            {
                return null;
            }

            var count = lane / elemWidth;
            var assignments = new List<SemanticStatement>(count);
            resolver.AccessBytes = elemWidth;
            resolver.ExactWidth = true;
            for (var index = 0; index < count; index++)
            {
                var byteOffset = index * elemWidth;
                var elemAt = AddressEvaluator.Rebase(at with { Offset = unchecked(at.Offset + byteOffset) });
                if (elemAt is null
                    || resolver.Resolve(elemAt, elemType, evidence, out _) is not SemanticExpression.ArrayElement element)
                {
                    return null;
                }

                SemanticExpression sliced;
                if (allZero)
                {
                    if (!TrySlicePackedConstant(0UL, 0, elemWidth, elemType, evidence, resolver, out sliced))
                    {
                        return null;
                    }
                }
                else if (!TrySlicePackedConstant(bits, byteOffset, elemWidth, elemType, evidence, resolver, out sliced))
                {
                    return null;
                }

                assignments.Add(new SemanticStatement.Assign(element, sliced, evidence));
            }

            return assignments;
        }
        finally
        {
            resolver.AccessBytes = savedBytes;
            resolver.ExactWidth = savedExact;
        }
    }

    private static bool TrySlicePackedConstant(
        ulong bits,
        int byteOffset,
        int byteWidth,
        TypeConstraint fieldType,
        EvidenceSet evidence,
        AccessPathResolver resolver,
        out SemanticExpression value)
    {
        value = null!;
        if (byteOffset < 0 || byteWidth <= 0 || byteOffset + byteWidth > 8)
        {
            return false;
        }

        var raw = byteWidth == 8
            ? bits
            : (bits >> (byteOffset * 8)) & ((1UL << (byteWidth * 8)) - 1UL);

        switch (fieldType)
        {
            case TypeConstraint.Float { Width: 32 } when byteWidth == 4:
                value = new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)raw)), fieldType, evidence);
                return true;
            case TypeConstraint.Float { Width: 64 } when byteWidth == 8:
                value = new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(unchecked((long)raw)), fieldType, evidence);
                return true;
            case TypeConstraint.Integer { Width: 1 } when byteWidth == 1:
                if (raw > 1)
                {
                    return false;
                }

                value = new SemanticExpression.Constant(raw != 0, fieldType, evidence);
                return true;
            case TypeConstraint.Integer { Width: 16, IsCharacter: true } when byteWidth == 2:
                value = new SemanticExpression.Constant((char)raw, fieldType, evidence);
                return true;
            case TypeConstraint.Integer { Width: var intBits, Signedness: var sign } when byteWidth == Math.Max(1, intBits / 8):
            {
                object constVal = intBits == 64 && sign == Signedness.Unsigned
                    ? raw
                    : sign == Signedness.Signed ? SignExtend(raw, intBits) : unchecked((long)raw);
                value = new SemanticExpression.Constant(constVal, fieldType, evidence);
                return true;
            }
            case TypeConstraint.Enum { Underlying: var underlying } when byteWidth == Math.Max(1, underlying.Width / 8):
            {
                object constVal = underlying.Width == 64 && underlying.Signedness == Signedness.Unsigned
                    ? raw
                    : underlying.Signedness == Signedness.Signed ? SignExtend(raw, underlying.Width) : unchecked((long)raw);
                value = new SemanticExpression.Constant(constVal, fieldType, evidence);
                return true;
            }
            case TypeConstraint.ManagedReference or TypeConstraint.NativePointer when byteWidth == 8 && raw == 0:
                value = new SemanticExpression.Constant(null, fieldType, evidence);
                return true;
            // 枚举在字段元数据里有时按 ManagedValue 携带（只有一个 value__ 实例字段），必须先于普通值类型 `raw == 0 -> Default()`，
            // 否则零值枚举会被写成 `default(TEnum)` 而丢失枚举常量（如 `MassType.MaterialDensity`）。
            case TypeConstraint.ManagedValue { Type: var enumKey }
                when resolver.Lookup.FindInstanceField(enumKey, 0, resolver.Context) is { Key.Name: "value__", Type: TypeConstraint.Integer underlyingInt }
                    && byteWidth == Math.Max(1, underlyingInt.Width / 8):
            {
                object constVal = underlyingInt.Width == 64 && underlyingInt.Signedness == Signedness.Unsigned
                    ? raw
                    : underlyingInt.Signedness == Signedness.Signed ? SignExtend(raw, underlyingInt.Width) : unchecked((long)raw);
                value = new SemanticExpression.Constant(constVal, fieldType, evidence);
                return true;
            }
            case TypeConstraint.ManagedValue { Type: var valueKey }
                when raw == 0 && resolver.ValueSize(valueKey) == byteWidth:
                value = new SemanticExpression.RuntimeIntrinsic("Default", [], fieldType, evidence);
                return true;
            default:
                return false;
        }
    }

    private static long SignExtend(ulong raw, int bits) => bits switch
    {
        8 => (sbyte)raw,
        16 => (short)raw,
        32 => (int)raw,
        _ => unchecked((long)raw)
    };

    private static bool IsZeroValue(SemanticExpression value) =>
        AccessPathFacts.TryInteger(value, out var integer) && integer == 0
        || value is SemanticExpression.Constant { Value: 0f or 0d };

    internal static SemanticExpression TypedZero(TypeConstraint type, EvidenceSet evidence, AccessPathResolver? resolver = null) => type switch
    {
        TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0d, type, evidence),
        TypeConstraint.Float => new SemanticExpression.Constant(0f, type, evidence),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => new SemanticExpression.Constant(null, type, evidence),
        TypeConstraint.ManagedValue { Type: var enumKey }
            when resolver?.Lookup.FindInstanceField(enumKey, 0, resolver.Context) is { Key.Name: "value__", Type: TypeConstraint.Integer underlyingInt } =>
            new SemanticExpression.Constant(underlyingInt.Width == 64 && underlyingInt.Signedness == Signedness.Unsigned ? 0UL : 0L, type, evidence),
        TypeConstraint.ManagedValue => new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence),
        _ => new SemanticExpression.Constant(0L, type, evidence)
    };
}
