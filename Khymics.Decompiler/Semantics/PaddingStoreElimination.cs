using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record PaddingStoreEliminationResult(SemanticMethod Method, int Removed);

/// <summary>
/// 统一的值类型 / 结构体填充与恒等裸写消除：
/// <list type="number">
/// <item><see cref="Apply"/>：重叠宽拷贝里只盖填充（和紧接着被整颗重写的叶字段）或块内恒等回写的 <c>store.unknown</c>；</item>
/// <item><see cref="FoldPaddingZeroStores"/>：连填充一起写的宽零写（起点落在填充上、只盖住随后整颗赋值的字段的一部分，或几次零写合起来盖满一个叶子字段）。</item>
/// </list>
/// </summary>
public static partial class PaddingStoreElimination
{
    public static PaddingStoreEliminationResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new PaddingStoreEliminationResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var removed = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        AccessPathFacts? facts = null;
        AddressEvaluator? evaluator = null;
        AccessPathResolver? resolver = null;
        foreach (var block in method.Blocks)
        {
            HashSet<int>? dead = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic store)
                {
                    if (Target(store) is ({ } local, var start, var width)
                        && local.Type is TypeConstraint.ManagedValue { Type: { } owner }
                        && Leaves(owner, lookup, context) is { } leaves
                        && (Overwritten(block.Statements, index, local, start, width, leaves)
                            || IsIdentityRoundTrip(block.Statements, index, store, local, start, width, leaves)))
                    {
                        (dead ??= []).Add(index);
                        continue;
                    }

                    // 同一块内随后紧接整颗值类型容器赋值（例如 clang 先写 44B RaycastHit 尾部 [28..44) 再写整体 [0..44)）：
                    // 前面的部分写被完整覆盖且中间无任何读/调用，属于重叠拷贝的死尾写。
                    if (store.Name is "store.unknown" or "store.compound"
                        && store.AccessWidth > 0
                        && (IsOverwrittenByWholeContainerAssign(
                                block,
                                index,
                                store,
                                facts ??= new AccessPathFacts(method, lookup),
                                evaluator ??= new AddressEvaluator(facts),
                                resolver ??= new AccessPathResolver(lookup, context) { Definition = facts.SingleDefinition })
                            || IsOverlappingFrameIdentityPaddingStore(
                                block,
                                index,
                                store,
                                facts ??= new AccessPathFacts(method, lookup),
                                evaluator ??= new AddressEvaluator(facts),
                                resolver ??= new AccessPathResolver(lookup, context) { Definition = facts.SingleDefinition })))
                    {
                        (dead ??= []).Add(index);
                    }
                }
            }

            if (dead is not null)
            {
                removed += dead.Count;
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    [.. block.Statements.Where((_, index) => !dead.Contains(index))],
                    block.ExceptionSuccessors);
            }
        }

        return removed == 0
            ? new PaddingStoreEliminationResult(method, 0)
            : new PaddingStoreEliminationResult(SemanticReachability.KeepReachable(method, rewritten), removed);
    }

    /// <summary>
    /// 写进某个值类型容器（局部 / 值类型数组元素）一段字节的 <c>StoreIntrinsic</c>，在同块后续被同一容器的整颗赋值
    /// <c>container = value</c> 完全覆盖，且中间无任何调用、无读容器/别名的语句：该条部分写完全不可见，属于重叠块拷贝死写。
    /// </summary>
    private static bool IsOverwrittenByWholeContainerAssign(
        SemanticBlock block,
        int index,
        SemanticStatement.StoreIntrinsic store,
        AccessPathFacts facts,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression addressExpr;
        long offset = 0;
        if (store.Arguments.Length >= 3
            && AccessPathFacts.TryInteger(store.Arguments[^1], out var disp)
            && !(store.Name == "store.compound" && store.Arguments.Length == 3 && AccessPathFacts.TryInteger(store.Arguments[1], out _)))
        {
            addressExpr = store.Arguments[^2];
            offset = disp;
        }
        else if ((store.Name == "store.unknown" || store.ValueCount == 1) && store.Arguments.Length == 3)
        {
            addressExpr = new SemanticExpression.Binary("+", store.Arguments[1], store.Arguments[2], store.Arguments[2].Type, store.Evidence);
        }
        else
        {
            addressExpr = store.Arguments[^1];
        }

        evaluator.Use = (block.Id, index);
        evaluator.Statement = store;
        LinearAddress? linear;
        try
        {
            linear = evaluator.Evaluate(addressExpr, offset, out _);
        }
        finally
        {
            evaluator.Use = null;
            evaluator.Statement = null;
        }

        if (linear is not { Base: { } baseExpr })
        {
            return false;
        }

        SemanticExpression? container = null;
        if (ManagedArrayType.IsArray(baseExpr.Type)
            && resolver.ElementLayout(baseExpr.Type) is var (elemKey, stride)
            && linear.Terms.Length <= 1
            && (linear.Terms.Length == 0 || linear.Terms[0].Scale == stride))
        {
            var whole = Math.DivRem(linear.Offset - ManagedArrayType.VectorOffset, stride, out var remainder);
            if (remainder < 0)
            {
                whole -= 1;
                remainder += stride;
            }

            if (remainder >= 0 && remainder + store.AccessWidth <= stride)
            {
                SemanticExpression? idxExpr = linear.Terms.Length == 0
                    ? (whole >= 0 ? new SemanticExpression.Constant((int)whole, new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence), store.Evidence) : null)
                    : whole == 0
                        ? linear.Terms[0].Index
                        : new SemanticExpression.Binary(whole > 0 ? "+" : "-", linear.Terms[0].Index, new SemanticExpression.Constant(Math.Abs(whole), linear.Terms[0].Index.Type, store.Evidence), linear.Terms[0].Index.Type, store.Evidence);
                if (idxExpr is not null)
                {
                    container = new SemanticExpression.ArrayElement(baseExpr, idxExpr, new TypeConstraint.ManagedValue(elemKey, store.Evidence), store.Evidence);
                }
            }
        }
        else if (linear.Terms.IsEmpty
            && baseExpr.Type is TypeConstraint.ManagedValue { Type: { } valKey }
            && resolver.ValueSize(valKey) is { } valSize
            && linear.Offset >= 0
            && linear.Offset + store.AccessWidth <= valSize)
        {
            container = baseExpr;
        }

        if (container is null)
        {
            return false;
        }

        for (var next = index + 1; next < block.Statements.Length; next++)
        {
            var stmt = block.Statements[next];
            if (stmt is SemanticStatement.Assign { Target: var target, Value: var value }
                && SemanticDefinitions.StructurallyEqual(target, container)
                && !SemanticExpressionWalk.All(value).Any(n => SemanticDefinitions.StructurallyEqual(n, container) || SemanticDefinitions.StructurallyEqual(n, baseExpr)))
            {
                return true;
            }

            // 中间只允许写屏障（不含内存屏障！）或不修改 container/baseExpr 任何依赖局部的纯局部赋值；任何调用、访存、内存屏障或改写索引/基址的语句均停止。
            if (stmt is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" } })
            {
                continue;
            }

            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal, Value: var pureRhs }
                && !SemanticExpressionWalk.All(container).Any(n => n is SemanticExpression.Local l && l.Id == assignedLocal.Id)
                && !SemanticExpressionWalk.All(baseExpr).Any(n => n is SemanticExpression.Local l && l.Id == assignedLocal.Id)
                && !SemanticExpressionWalk.All(pureRhs).Any(n =>
                    SemanticDefinitions.StructurallyEqual(n, container)
                    || SemanticDefinitions.StructurallyEqual(n, baseExpr)
                    || n is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    || n is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or "load.unknown" or "load.compound" }))
            {
                continue;
            }

            return false;
        }

        return false;
    }

    /// <summary>
    /// clang 用两次重叠未对齐写搬运带对齐填充的值类型字段（例如 <c>Nullable&lt;double&gt;</c> 的 [41..49) 覆盖
    /// 7B 内部填充 [41..48) 与 1B <c>value</c> 字节 [48..49)，而紧前一句 <c>this.Cpm.value = x9</c> 与本句 <c>x10</c>
    /// 分别从同一帧区间的对齐偏移 [sp+31] 与 [sp+24] 读出，相对位移完全相等 31 - 24 == 48 - 41）：
    /// 本句写入的每个字节要么是值类型内部填充，要么与前一句刚刚写入的字节逐位恒等，因此整条写是严格空操作。
    /// </summary>
    private static bool IsOverlappingFrameIdentityPaddingStore(
        SemanticBlock block,
        int index,
        SemanticStatement.StoreIntrinsic store,
        AccessPathFacts facts,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (store.Name != "store.unknown"
            || store.AccessWidth is <= 0 or > 16
            || store.Arguments.Length is < 2 or > 3)
        {
            return false;
        }

        long dstDisp = 0;
        if (store.Arguments.Length == 3 && !AccessPathFacts.TryInteger(store.Arguments[2], out dstDisp))
        {
            return false;
        }

        evaluator.Use = (block.Id, index);
        evaluator.Statement = store;
        LinearAddress? linear;
        try
        {
            linear = evaluator.Evaluate(store.Arguments[1], dstDisp, out _);
        }
        finally
        {
            evaluator.Use = null;
            evaluator.Statement = null;
        }

        if (linear is not { Base: { } dstBase, Terms.IsEmpty: true } || ManagedArrayType.IsArray(dstBase.Type))
        {
            return false;
        }

        var dstOff = linear.Offset;
        var width = store.AccessWidth;
        TypeKey enclosingType;
        long enclosingStart;
        int enclosingSize;
        if (dstBase.Type is TypeConstraint.ManagedValue { Type: { } valKey } && resolver.ValueSize(valKey) is { } vs)
        {
            enclosingType = valKey;
            enclosingStart = 0;
            enclosingSize = vs;
        }
        else if (dstBase.Type is TypeConstraint.ManagedReference { Type: { } refKey }
            && resolver.ObjectLayoutOwner(refKey) is { } objOwner
            && resolver.Lookup.FindEnclosingValueField(objOwner, dstOff, out var fieldStart, resolver.Context)
                is { Type: TypeConstraint.ManagedValue { Type: { } fieldValType } }
            && resolver.ValueSize(fieldValType) is { } fvs)
        {
            enclosingType = fieldValType;
            enclosingStart = fieldStart;
            enclosingSize = fvs;
        }
        else
        {
            return false;
        }

        if (dstOff < enclosingStart || dstOff + width > enclosingStart + enclosingSize)
        {
            return false;
        }

        if (!TryBlockFrameLoad(block.Statements, index - 1, store.Arguments[0], out var srcBase, out var srcOff, out var srcWidth)
            || srcWidth < width)
        {
            return false;
        }

        var identicalCovered = new List<(long Start, long End)>();
        for (var prev = index - 1; prev >= 0; prev--)
        {
            var stmt = block.Statements[prev];
            if (SemanticExpressionWalk.All(stmt).Any(expr =>
                    expr is SemanticExpression.Call
                    || expr is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                break;
            }

            if (stmt is SemanticStatement.StoreIntrinsic otherStore)
            {
                // 任何写到同一帧基址或同一目标基址的指令即停止追溯。
                if (otherStore.Arguments.Length >= 2
                    && (SemanticDefinitions.StructurallyEqual(otherStore.Arguments[^1], srcBase)
                        || (otherStore.Arguments.Length >= 3 && SemanticDefinitions.StructurallyEqual(otherStore.Arguments[^2], srcBase))
                        || SemanticDefinitions.StructurallyEqual(otherStore.Arguments[^1], dstBase)
                        || (otherStore.Arguments.Length >= 3 && SemanticDefinitions.StructurallyEqual(otherStore.Arguments[^2], dstBase))))
                {
                    break;
                }

                continue;
            }

            if (stmt is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false } writtenField,
                    Value: var writtenVal
                }
                && TryResolveFieldByteSpan(writtenField, dstBase, enclosingStart, enclosingType, resolver, out var fieldAbsStart, out var fieldBytes)
                && TryBlockFrameLoad(block.Statements, prev - 1, writtenVal, out var otherSrcBase, out var otherSrcOff, out var otherSrcWidth)
                && otherSrcWidth >= fieldBytes
                && SemanticDefinitions.StructurallyEqual(otherSrcBase, srcBase)
                && otherSrcOff - srcOff == fieldAbsStart - dstOff)
            {
                identicalCovered.Add((fieldAbsStart, fieldAbsStart + fieldBytes));
            }
        }

        if (identicalCovered.Count == 0)
        {
            return false;
        }

        for (var b = dstOff; b < dstOff + width; b++)
        {
            var rel = b - enclosingStart;
            if (resolver.IsPadding(enclosingType, rel, rel + 1))
            {
                continue;
            }

            if (!identicalCovered.Any(range => b >= range.Start && b < range.End))
            {
                return false;
            }
        }

        return true;
    }

    private static bool TryBlockFrameLoad(
        ImmutableArray<SemanticStatement> statements,
        int searchFrom,
        SemanticExpression expr,
        out SemanticExpression baseExpr,
        out long offset,
        out int width)
    {
        baseExpr = null!;
        offset = 0;
        width = 0;

        // 绝不能剥离改变位宽或掩码值的 truncate/zero_extend/sign_extend/int_convert/uint_convert，
        // 否则 `store(zero_extend(truncate_8(load/8(p))), p)` 会被误判成无操作恒等写回而静默删除！
        static SemanticExpression Unwrap(SemanticExpression e)
        {
            while (e is SemanticExpression.Unary { Operator: "copy", Operand: var inner })
            {
                e = inner;
            }

            return e;
        }

        static bool TryMatchLoad(SemanticExpression candidate, out SemanticExpression b, out long off, out int w)
        {
            b = null!;
            off = 0;
            w = 0;
            if (candidate is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: > 0 and var aw } load
                || load.Arguments.Length is < 1 or > 2)
            {
                return false;
            }

            if (load.Arguments.Length == 2 && !AccessPathFacts.TryInteger(load.Arguments[1], out off))
            {
                return false;
            }

            b = load.Arguments[0];
            w = aw;
            return true;
        }

        var current = Unwrap(expr);
        if (TryMatchLoad(current, out baseExpr, out offset, out width))
        {
            return true;
        }

        if (current is not SemanticExpression.Local local)
        {
            return false;
        }

        var trackedId = local.Id;
        for (var i = searchFrom; i >= 0; i--)
        {
            var stmt = statements[i];
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                && target.Id == trackedId)
            {
                var unwrapped = Unwrap(rhs);
                if (TryMatchLoad(unwrapped, out baseExpr, out offset, out width))
                {
                    var loadedBase = baseExpr;
                    // 确认从读点 i 到 searchFrom 之间无人改写同一帧基址。
                    for (var k = i + 1; k <= searchFrom; k++)
                    {
                        if (statements[k] is SemanticStatement.StoreIntrinsic st
                            && st.Arguments.Any(a => SemanticDefinitions.StructurallyEqual(a, loadedBase)))
                        {
                            return false;
                        }
                    }

                    return true;
                }

                if (unwrapped is SemanticExpression.Local prevLocal)
                {
                    trackedId = prevLocal.Id;
                    continue;
                }

                return false;
            }

            if (SemanticExpressionWalk.All(stmt).Any(node =>
                    node is SemanticExpression.Call
                    || node is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                return false;
            }
        }

        return false;
    }

    private static bool TryResolveFieldByteSpan(
        SemanticExpression.Field field,
        SemanticExpression expectedRoot,
        long enclosingStart,
        TypeKey enclosingType,
        AccessPathResolver resolver,
        out long absStart,
        out int bytes)
    {
        absStart = 0;
        bytes = 0;
        if (resolver.SlotWidth(field.Type) is not (> 0 and var fieldWidth))
        {
            return false;
        }

        // 支持 `dstBase.innerField`（值类型宿主）与 `dstBase.enclosingField.innerField`（引用类型对象内的值类型字段）。
        if (field.Receiver is SemanticExpression.Field outerField
            && SemanticDefinitions.StructurallyEqual(outerField.Receiver, expectedRoot)
            && outerField.Type is TypeConstraint.ManagedValue { Type: { } outerValType }
            && TypeKey.SameDefinition(outerValType, enclosingType)
            && resolver.OffsetOf(enclosingType, field.Key.Name) is { } innerOff)
        {
            absStart = enclosingStart + innerOff;
            bytes = fieldWidth;
            return true;
        }

        if (SemanticDefinitions.StructurallyEqual(field.Receiver, expectedRoot)
            && enclosingStart == 0
            && resolver.OffsetOf(enclosingType, field.Key.Name) is { } directOff)
        {
            absStart = directOff;
            bytes = fieldWidth;
            return true;
        }

        return false;
    }

    /// <summary><c>store.unknown(值, 局部[, 位移])</c>：写到哪颗值类型局部、从哪个字节起、多宽（取自指令）。</summary>
    private static (SemanticExpression.Local? Local, long Start, int Width) Target(SemanticStatement.StoreIntrinsic store) =>
        store is { Name: "store.unknown", AccessWidth: > 0 and var width }
        && store.Arguments is [_, SemanticExpression.Local local, .. var rest]
        && (rest.Length == 0 ? 0L : rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var at) ? at : -1L) is >= 0 and var start
            ? (local, start, width)
            : (null, 0, 0);

    /// <summary>[start, start + width) 里每个非填充字节所在的叶字段，都在后面、读这颗局部之前被整颗写过。</summary>
    private static bool Overwritten(
        ImmutableArray<SemanticStatement> statements,
        int index,
        SemanticExpression.Local local,
        long start,
        int width,
        List<(ImmutableArray<string> Path, long Offset, int Width)> leaves)
    {
        var pending = leaves
            .Where(leaf => leaf.Offset < start + width && start < leaf.Offset + leaf.Width)
            .Select(leaf => leaf.Path)
            .ToList();
        for (var next = index + 1; next < statements.Length && pending.Count > 0; next++)
        {
            var statement = statements[next];
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field written, Value: var value }
                && PathOn(written, local) is { } path
                && !Mentions(value, local))
            {
                pending.RemoveAll(leaf => leaf.SequenceEqual(path));
                continue;
            }

            if (SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local { Id: var id } && id == local.Id))
            {
                return false;
            }
        }

        return pending.Count == 0;
    }

    /// <summary>
    /// 同一基本块内的原样回写（clang 修改结构体窄字段时先把相邻未改字节 `ldur` 到寄存器再 `stur` 回原位）：
    /// 若被写值来自同块更早、同基址/同偏移/同宽度的 <c>load.unknown</c>，且期间没有调用或与
    /// <c>[start, start + width)</c> 重叠的写，则该 store 是严格恒等操作。
    /// </summary>
    private static bool IsIdentityRoundTrip(
        ImmutableArray<SemanticStatement> statements,
        int index,
        SemanticStatement.StoreIntrinsic store,
        SemanticExpression.Local local,
        long start,
        int width,
        List<(ImmutableArray<string> Path, long Offset, int Width)> leaves)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        static SemanticExpression UnwrapCasts(SemanticExpression expression)
        {
            while (expression is SemanticExpression.Unary { Operator: "cast" } u)
            {
                expression = u.Operand;
            }

            return expression;
        }

        static bool HasCall(SemanticStatement statement) =>
            SemanticExpressionWalk.All(statement).Any(expr =>
                expr is SemanticExpression.Call
                || expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && name.StartsWith("call.", StringComparison.Ordinal));

        bool MatchesSameLoad(SemanticExpression candidate)
        {
            // 小端序下 ShadowedStoreNarrowing 裁掉被后续写遮盖的高字节后，store 宽度可窄于同起点的 load
            // （如 load.unknown/8(msg, 9) → store.unknown/7(val, msg, 9)）：写回低 width 字节仍是严格恒等。
            if (candidate is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [SemanticExpression.Local loadLocal, .. var rest]
                } load
                || loadLocal.Id != local.Id
                || rest.Length > 1
                || load.AccessWidth > 0 && load.AccessWidth < width)
            {
                return false;
            }

            var loadOffset = 0L;
            if (rest.Length == 1 && !SemanticConstants.TryInt64(rest[0], out loadOffset))
            {
                return false;
            }

            return loadOffset == start;
        }

        var tracked = UnwrapCasts(store.Arguments[0]);
        if (MatchesSameLoad(tracked))
        {
            return true;
        }

        if (tracked is not SemanticExpression.Local trackedLocal)
        {
            return false;
        }

        var end = start + width;
        var currentLocal = trackedLocal.Id;
        for (var i = index - 1; i >= 0; i--)
        {
            var prior = statements[i];
            if (prior is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget, Value: var rhs }
                && assignTarget.Id == currentLocal)
            {
                var unwrapped = UnwrapCasts(rhs);
                if (unwrapped is SemanticExpression.Local prevLocal)
                {
                    currentLocal = prevLocal.Id;
                    continue;
                }

                return MatchesSameLoad(unwrapped);
            }

            if (HasCall(prior))
            {
                return false;
            }

            switch (prior)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local otherLocal }
                    when otherLocal.Id != local.Id:
                    continue;
                case SemanticStatement.Assign { Target: SemanticExpression.Field written }:
                    if (PathOn(written, local) is { } path)
                    {
                        var matched = false;
                        foreach (var leaf in leaves)
                        {
                            if (leaf.Path.Length < path.Length)
                            {
                                continue;
                            }

                            var prefixMatch = true;
                            for (var p = 0; p < path.Length; p++)
                            {
                                if (leaf.Path[p] != path[p])
                                {
                                    prefixMatch = false;
                                    break;
                                }
                            }

                            if (!prefixMatch)
                            {
                                continue;
                            }

                            matched = true;
                            if (leaf.Offset < end && start < leaf.Offset + leaf.Width)
                            {
                                return false;
                            }
                        }

                        if (matched)
                        {
                            continue;
                        }

                        return false;
                    }

                    if (written.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } otherValue
                        && otherValue.Id != local.Id)
                    {
                        continue;
                    }

                    return false;
                case SemanticStatement.StoreIntrinsic priorStore
                    when Target(priorStore) is ({ } priorLocal, var priorStart, var priorWidth)
                        && (priorLocal.Id != local.Id || priorStart + priorWidth <= start || end <= priorStart):
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>落在 <paramref name="local"/> 上的字段路径（外层在前）；根不是它时为空。</summary>
    private static ImmutableArray<string>? PathOn(SemanticExpression.Field field, SemanticExpression.Local local)
    {
        var path = new List<string>();
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } level)
        {
            path.Add(level.Key.Name);
            current = receiver;
        }

        path.Reverse();
        return current is SemanticExpression.Local { Id: var id } && id == local.Id ? [.. path] : null;
    }

    private static bool Mentions(SemanticExpression expression, SemanticExpression.Local local) =>
        SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local { Id: var id } && id == local.Id);

    /// <summary>值类型按布局展开到叶字段（嵌套值类型逐层下钻）：路径、相对起点的位移、字节宽。有一个宽度量不出就整颗不认。</summary>
    private static List<(ImmutableArray<string> Path, long Offset, int Width)>? Leaves(
        TypeKey owner,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var leaves = new List<(ImmutableArray<string> Path, long Offset, int Width)>();
        return Collect(owner, [], 0, depth: 0) ? leaves : null;

        bool Collect(TypeKey type, ImmutableArray<string> prefix, long origin, int depth)
        {
            if (depth > 4 || lookup.ValueTypeInstanceFields(type, context) is not { } fields)
            {
                return false;
            }

            foreach (var field in fields)
            {
                var path = prefix.Add(field.Key.Name);
                if (field.Type is TypeConstraint.ManagedValue { Type: { } nested }
                    && lookup.ValueTypeInstanceFields(nested, context) is not null)
                {
                    if (!Collect(nested, path, origin + field.Offset, depth + 1))
                    {
                        return false;
                    }

                    continue;
                }

                if (Bytes(field.Type) is not { } bytes)
                {
                    return false;
                }

                leaves.Add((path, origin + field.Offset, bytes));
            }

            return true;
        }
    }

    private static int? Bytes(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
        TypeConstraint.Integer { Width: > 0 and var bits } => (bits + 7) / 8,
        TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => (bits + 7) / 8,
        _ => null
    };

    /// <summary>
    /// 连填充一起写的宽零写（<c>stur wzr</c> / <c>str xzr</c>）：
    /// 盖住的要么是填充与随后被整颗赋值的字段的一部分（死写删除），要么几次零写合起来盖满整个叶子字段（合成 <c>叶子 = 0</c>）。
    /// </summary>
    public static PaddingStoreEliminationResult FoldPaddingZeroStores(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new PaddingStoreEliminationResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var evaluator = new Lazy<AddressEvaluator>(() => new AddressEvaluator(new AccessPathFacts(method)));
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var start = 0;
            while (start < statements.Length)
            {
                var end = start;
                while (end < statements.Length && InZeroSegment(statements[end]))
                {
                    end++;
                }

                if (end > start && FoldZeroSegment(statements, start, end, evaluator, lookup, context) is { } replaced)
                {
                    folded += replaced.Folded;
                    statements = replaced.Statements;
                    end = start + (end - start) - replaced.Removed;
                }

                start = Math.Max(end, start) + 1;
            }

            if (!ReferenceEquals(statements, block.Statements))
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return folded == 0
            ? new PaddingStoreEliminationResult(method, 0)
            : new PaddingStoreEliminationResult(AccessPathFolding.WithBlocks(method, [.. method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))]), folded);
    }

    private sealed record ZeroLeaf(SemanticExpression Root, ImmutableArray<InstanceFieldBinding> Path, long Start, long Size)
    {
        public string Key => ZeroIdentity(Root) + ":" + string.Join(".", Path.Select(step => step.Key.Name));
    }

    private sealed record ZeroStoreEntry(int Index, SemanticExpression Root, Dictionary<string, (ZeroLeaf Leaf, HashSet<long> Bytes)> Touched);

    private sealed record ZeroReplacement(ImmutableArray<SemanticStatement> Statements, int Folded, int Removed);

    private sealed record ZeroLocated(bool Padding, ZeroLeaf? Leaf);

    private static bool InZeroSegment(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, _, ..] and { Length: 2 or 3 } } => IsZeroConstant(value),
            SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var value } =>
                ZeroRoot(target) is not null && IsInertZeroExpr(value),
            _ => false
        };

    private static ZeroReplacement? FoldZeroSegment(
        ImmutableArray<SemanticStatement> statements,
        int start,
        int end,
        Lazy<AddressEvaluator> evaluator,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var stores = new List<ZeroStoreEntry>();
        for (var index = start; index < end; index++)
        {
            if (statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                && AccessPathFolding.StoreAddress(store, evaluator.Value, out var value, out _) is { Base: { } root, Terms.Length: 0, Offset: var offset }
                && ZeroStoreWidth(store, value) is { } width
                && ZeroRoot(root) is not null
                && TouchedZeroLeaves(root, offset, width, lookup, context) is { } touched)
            {
                stores.Add(new ZeroStoreEntry(index, root, touched));
            }
        }

        if (stores.Count == 0)
        {
            return null;
        }

        var zeroed = new Dictionary<string, (ZeroLeaf Leaf, HashSet<long> Bytes, int Last)>();
        foreach (var store in stores)
        {
            foreach (var (key, (leaf, bytes)) in store.Touched)
            {
                if (!zeroed.TryGetValue(key, out var entry))
                {
                    entry = (leaf, [], store.Index);
                }

                entry.Bytes.UnionWith(bytes);
                zeroed[key] = (entry.Leaf, entry.Bytes, Math.Max(entry.Last, store.Index));
            }
        }

        var resolved = new Dictionary<string, int?>();
        foreach (var (key, (leaf, bytes, last)) in zeroed)
        {
            var overwritten = false;
            for (var index = last + 1; index < end && !overwritten; index++)
            {
                overwritten = statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Field target }
                    && CoversZeroLeaf(target, leaf);
            }

            if (overwritten)
            {
                resolved[key] = null;
            }
            else if (bytes.Count == leaf.Size)
            {
                resolved[key] = last;
            }
        }

        var removable = stores
            .Where(store => store.Touched.Keys.All(resolved.ContainsKey))
            .Select(store => store.Index)
            .ToHashSet();
        if (removable.Count == 0)
        {
            return null;
        }

        var inserted = new Dictionary<int, List<SemanticStatement>>();
        foreach (var (key, at) in resolved)
        {
            if (at is not { } index || !removable.Contains(index))
            {
                continue;
            }

            var leaf = zeroed[key].Leaf;
            if (ZeroLiteral(leaf.Path[^1].Type, statements[index].Evidence) is not { } zero)
            {
                return null;
            }

            if (!inserted.TryGetValue(index, out var list))
            {
                inserted[index] = list = [];
            }

            list.Add(new SemanticStatement.Assign(ZeroLeafTarget(leaf, statements[index].Evidence), zero, statements[index].Evidence));
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length);
        var removed = 0;
        for (var index = 0; index < statements.Length; index++)
        {
            if (!removable.Contains(index))
            {
                builder.Add(statements[index]);
                continue;
            }

            removed++;
            if (inserted.TryGetValue(index, out var replacements))
            {
                builder.AddRange(replacements);
                removed -= replacements.Count;
            }
        }

        return new ZeroReplacement(builder.ToImmutable(), removable.Count, removed);
    }

    private static Dictionary<string, (ZeroLeaf Leaf, HashSet<long> Bytes)>? TouchedZeroLeaves(
        SemanticExpression root,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var touched = new Dictionary<string, (ZeroLeaf Leaf, HashSet<long> Bytes)>();
        for (var at = offset; at < offset + width; at++)
        {
            switch (LocateZeroByte(root, at, lookup, context))
            {
                case null:
                    return null;
                case { Padding: true }:
                    continue;
                case { Leaf: { } leaf }:
                    if (!touched.TryGetValue(leaf.Key, out var entry))
                    {
                        touched[leaf.Key] = entry = (leaf, []);
                    }

                    entry.Bytes.Add(at - leaf.Start);
                    break;
            }
        }

        return touched;
    }

    private static ZeroLocated? LocateZeroByte(SemanticExpression root, long at, IInstanceFieldLookup lookup, TypeKey context)
    {
        switch (root.Type)
        {
            case TypeConstraint.ManagedReference { Type: { } owner }
                when lookup.IsValueType(owner, context) is false:
            {
                for (var probe = at; probe >= 0; probe--)
                {
                    if (lookup.FindInstanceField(owner, probe, context) is not { } field)
                    {
                        continue;
                    }

                    return FieldByteSize(field.Type, lookup, context) is { } size && at < probe + size
                        ? LocateInside(root, [field], probe, at - probe, field.Type, lookup, context)
                        : null;
                }

                return null;
            }

            case TypeConstraint.ManagedReference { Type: { } owner }
                when root is SemanticExpression.Parameter { Index: -1 }
                    && lookup.IsValueType(owner, context) is true:
                return LocateInside(root, [], 0, at, new TypeConstraint.ManagedValue(owner, root.Type.Evidence), lookup, context);
            case TypeConstraint.ManagedByRef { Type: { } owner }
                when lookup.IsValueType(owner, context) is true:
                return LocateInside(root, [], 0, at, new TypeConstraint.ManagedValue(owner, root.Type.Evidence), lookup, context);
            case TypeConstraint.ManagedValue:
                return LocateInside(root, [], 0, at, root.Type, lookup, context);
            default:
                return null;
        }
    }

    private static ZeroLocated? LocateInside(
        SemanticExpression root,
        ImmutableArray<InstanceFieldBinding> path,
        long start,
        long relative,
        TypeConstraint type,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            if (type is not TypeConstraint.ManagedValue { Type: var owner }
                || lookup.CompleteUnboxedInstanceFields(owner, context) is not { Count: > 0 } fields)
            {
                return path.IsEmpty || FieldByteSize(type, lookup, context) is not { } size
                    ? null
                    : new ZeroLocated(false, new ZeroLeaf(root, path, start, size));
            }

            if (fields is [{ Field.Key.Name: "value__" }])
            {
                return path.IsEmpty || FieldByteSize(type, lookup, context) is not { } size
                    ? null
                    : new ZeroLocated(false, new ZeroLeaf(root, path, start, size));
            }

            var inner = fields
                .Where(entry => entry.Offset <= relative
                    && FieldByteSize(entry.Field.Type, lookup, context) is { } fieldBytes
                    && relative < entry.Offset + fieldBytes)
                .ToArray();
            if (inner.Length == 0)
            {
                return fields.All(entry => FieldByteSize(entry.Field.Type, lookup, context) is not null)
                    ? new ZeroLocated(true, null)
                    : null;
            }

            if (inner.Length > 1)
            {
                return null;
            }

            var (fieldOffset, field) = inner[0];
            path = path.Add(field);
            start += fieldOffset;
            relative -= fieldOffset;
            type = field.Type;
        }

        return null;
    }

    private static bool CoversZeroLeaf(SemanticExpression.Field target, ZeroLeaf leaf)
    {
        var chain = new List<string>();
        SemanticExpression current = target;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            chain.Insert(0, field.Key.Name);
            current = receiver;
        }

        return ZeroIdentity(current) == ZeroIdentity(leaf.Root)
            && chain.Count <= leaf.Path.Length
            && chain.Select((name, index) => name == leaf.Path[index].Key.Name).All(same => same);
    }

    private static SemanticExpression ZeroLeafTarget(ZeroLeaf leaf, EvidenceSet evidence)
    {
        var current = leaf.Root;
        foreach (var field in leaf.Path)
        {
            current = new SemanticExpression.Field(field.Key, current, false, field.Type, evidence);
        }

        return current;
    }

    private static SemanticExpression? ZeroRoot(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Parameter or SemanticExpression.Local ? current : null;
    }

    private static string ZeroIdentity(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter parameter => $"p:{parameter.Index}",
        SemanticExpression.Local local => $"l:{local.Id}",
        _ => "?"
    };

    private static bool IsInertZeroExpr(SemanticExpression value) => value switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Unary unary => IsInertZeroExpr(unary.Operand),
        SemanticExpression.Binary binary => IsInertZeroExpr(binary.Left) && IsInertZeroExpr(binary.Right),
        _ => false
    };

    private static bool IsZeroConstant(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: var constant }
        && constant switch
        {
            long integer => integer == 0,
            int integer => integer == 0,
            ulong integer => integer == 0,
            uint integer => integer == 0,
            double floating => BitConverter.DoubleToInt64Bits(floating) == 0,
            float floating => BitConverter.SingleToInt32Bits(floating) == 0,
            bool flag => !flag,
            _ => false
        };

    private static int? ZeroStoreWidth(SemanticStatement.StoreIntrinsic store, SemanticExpression value) =>
        store.AccessWidth > 0
            ? store.AccessWidth
            : value.Type switch
            {
                TypeConstraint.Integer { Width: var bits } when bits is 8 or 16 or 32 or 64 => bits / 8,
                TypeConstraint.Float { Width: var bits } when bits is 32 or 64 => bits / 8,
                _ => null
            };

    private static long? FieldByteSize(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: var bits } when bits is 8 or 16 or 32 or 64 => bits / 8,
        TypeConstraint.Float { Width: var bits } when bits is 32 or 64 => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } => bits <= 8 ? 1 : bits / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: var key } => lookup.UnboxedInstanceSize(key, context) is { } size and > 0 ? size : null,
        _ => null
    };

    private static SemanticExpression? ZeroLiteral(TypeConstraint type, EvidenceSet evidence) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(false, type, evidence),
        TypeConstraint.Integer => new SemanticExpression.Constant(0L, type, evidence),
        TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(0f, type, evidence),
        TypeConstraint.Float => new SemanticExpression.Constant(0d, type, evidence),
        TypeConstraint.Enum => new SemanticExpression.Constant(0L, type, evidence),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => new SemanticExpression.Constant(null, type, evidence),
        _ => null
    };
}
