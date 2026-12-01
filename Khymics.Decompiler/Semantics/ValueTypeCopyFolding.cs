using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueTypeCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把值类型上的 <c>memcpy</c> 收成普通赋值。
///
/// 数组元素：il2cpp 源码 <c>il2cpp_array_addr_with_size</c> +
/// <c>il2cpp_codegen_memcpy</c>，dest 是
/// <c>arr + kIl2CppSizeOfArray + i * element_size</c>，src 常是栈上那颗
/// 结构体（有时先跳过 <c>Il2CppObject</c> 头）。
///
/// 整颗值：属性 getter / 枚举器 / 大结构体返回走 hidden sret，
/// <c>return (T)memcpy(default, src, sizeof(T))</c> 或
/// <c>memcpy(dest, src, sizeof(T))</c>。dest/src 可以是字段、局部、
/// 数组元素，或 <c>get_X()</c> / <c>GetEnumerator()</c> 这种已经定成
/// 值类型的调用。局部即使写过 <c>x = default</c>，随后的字段写仍在
/// <c>x</c> 上，不能顺着定义把源收成 <c>Default()</c>。
/// <c>memset(dest, 0, sizeof(T))</c> 是同一颗值的清零，收成
/// <c>dest = default</c>。体积来自
/// <see cref="IInstanceFieldLookup.UnboxedInstanceSize"/>，不写死 72/96/264。
/// helper 地址对得上是 <c>call.memcpy</c> / <c>call.memset</c>，对不上是
/// <c>call.unknown</c>。源码里没有这次按字节搬，就是
/// <c>dest = src</c> / <c>return src</c>。
///
/// 栈槽因此也能定成元素类型：后面的 <c>store.unknown(v, sp, off)</c> 才能按
/// 装箱/未装箱字段表收成 <c>local.field = v</c>。
/// </summary>
public static class ValueTypeCopyFolding
{
    private const int ObjectHeader = 16;

    public static ValueTypeCopyFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new ValueTypeCopyFoldingResult(method, 0);
        }

        var totalFolded = 0;
        var current = method;
        for (var round = 0; round < 3; round++)
        {
            var definitions = SemanticDefinitions.Collect(current);
            ArrayAddressing.AddUniformAddresses(current, definitions);
            AddUniformAssignments(current, definitions);
            var cursors = ArrayAddressing.CollectByteCursors(current);
            var uses = LocalUses(current);
            var step = Apply(current, lookup, definitions, cursors, uses);

            if (step.Folded == 0)
            {
                break;
            }

            current = step.Method;
            totalFolded += step.Folded;
        }

        return new ValueTypeCopyFoldingResult(current, totalFolded);
    }

    private static void AddUniformAssignments(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(local.Id, out var values))
            {
                assigns[local.Id] = values = [];
            }

            values.Add(assign.Value);
        }

        foreach (var (id, values) in assigns)
        {
            if (definitions.ContainsKey(id) || values.Count < 2)
            {
                continue;
            }

            var first = values[0];
            if (values.Skip(1).All(value => SemanticDefinitions.StructurallyEqual(first, value)))
            {
                definitions[id] = first;
            }
        }
    }

    private static ValueTypeCopyFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IReadOnlyDictionary<int, int> uses)
    {
        var context = method.Method.DeclaringType;
        var copies = FindCopies(method, definitions, lookup, context, cursors);
        var elements = FindElementAssignments(method);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (TryRewriteIncomingSretReturn(
                    block.Statements,
                    method.ReturnType,
                    definitions,
                    out var sretBody)
                || TryRewriteSretOfWholeValue(
                    block.Statements,
                    method.ReturnType,
                    definitions,
                    out sretBody)
                || TryRewriteSretCallCopy(
                    block.Statements,
                    method.ReturnType,
                    definitions,
                    lookup,
                    context,
                    out sretBody))
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    sretBody,
                    block.ExceptionSuccessors);
                folded++;
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            // 同块内到达定义：前一条 memcpy 刚把 `x = src` 折成赋值、或块内已有顺序覆写时，
            // 后一条 `memcpy(dst, x + off, size)` 能立即顺着刚写下的值类型源解析嵌套字段。
            var localDefinitions = new Dictionary<int, SemanticExpression>(definitions);
            // 同块内写往原始栈槽的整颗结构体拷贝：`memcpy(sp + off, srcVal, sizeof(T))` 之后紧跟着
            // `memcpy(dst, sp + off + fieldOff, sizeof(F))` 时，直接解析为 `dst = srcVal.field`，
            // 让源栈拷贝与清零退化为死写由帧活跃分析收掉。任何调用、内存写或非局部赋值都会清空表。
            var copiedFrameSlots = new Dictionary<(int BaseLocal, long Offset), (SemanticExpression Source, TypeKey SourceType, long Size)>();
            void TrackAssign(SemanticStatement emitted)
            {
                if (emitted is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    localDefinitions[target.Id] = value;
                }
                else if (emitted is SemanticStatement.Assign)
                {
                    copiedFrameSlots.Clear();
                }

                if (SemanticExpressionWalk.All(emitted).Any(node =>
                        node is SemanticExpression.Call
                        || node is SemanticExpression.RuntimeIntrinsic { Name: var name }
                            && name.StartsWith("call.", StringComparison.Ordinal)
                            && !IsMemcpyName(name)))
                {
                    copiedFrameSlots.Clear();
                }
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic)
                {
                    copiedFrameSlots.Clear();
                }

                if (TryRewriteDefinition(statement, copies, out var defined))
                {
                    statements.Add(defined);
                    TrackAssign(defined);
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsZeroingStore(statement, copies, localDefinitions))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryRewriteMemcpy(statement, copies, localDefinitions, out var assigned))
                {
                    statements.Add(assigned);
                    TrackAssign(assigned);
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryRewriteReturnMemcpy(
                        statement,
                        method.ReturnType,
                        localDefinitions,
                        lookup,
                        context,
                        out var returnedCopy)
                    || TryRewriteWholeStructStatement(
                        statement,
                        localDefinitions,
                        lookup,
                        context,
                        cursors,
                        uses,
                        out returnedCopy)
                    || TryRewriteFromCopiedFrameSlot(
                        statement,
                        copiedFrameSlots,
                        localDefinitions,
                        lookup,
                        context,
                        out returnedCopy))
                {
                    statements.Add(returnedCopy);
                    TrackAssign(returnedCopy);
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryRecordCopiedFrameSlot(
                        statement,
                        copiedFrameSlots,
                        localDefinitions,
                        lookup,
                        context,
                        cursors,
                        uses))
                {
                    statements.Add(statement);
                    continue;
                }

                if (TryRewriteMemset(
                        statement,
                        localDefinitions,
                        lookup,
                        context,
                        out var cleared))
                {
                    statements.Add(cleared);
                    TrackAssign(cleared);
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsCopyWriteBarrier(statement, copies, localDefinitions)
                    || IsElementWriteBarrier(
                        statement,
                        elements,
                        localDefinitions,
                        lookup,
                        context,
                        cursors))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                var count = new FoldCount(folded);
                var rewrittenValue = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => FoldWholeStructValue(
                        expression,
                        localDefinitions,
                        lookup,
                        context,
                        count));
                folded = count.Value;
                if (!ReferenceEquals(rewrittenValue, statement))
                {
                    statements.Add(rewrittenValue);
                    TrackAssign(rewrittenValue);
                    changed = true;
                    continue;
                }

                statements.Add(statement);
                TrackAssign(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new ValueTypeCopyFoldingResult(method, 0)
            : new ValueTypeCopyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary><paramref name="Destination"/>：认出这一处的那个目的地址表达式。</summary>
    private sealed record CopySite(
        SemanticExpression Array,
        SemanticExpression Index,
        SemanticExpression Slot,
        TypeConstraint ElementType,
        int SlotId,
        EvidenceSet Evidence,
        SemanticExpression? Destination = null);

    private static List<CopySite> FindCopies(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        var found = new List<CopySite>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (!TryMemcpy(statement, definitions, out var dest, out var src, out var size, out var evidence))
            {
                continue;
            }

            if (!ArrayAddressing.TrySlot(
                    dest,
                    0,
                    definitions,
                    lookup,
                    context,
                    out var array,
                    out var index,
                    out var fieldOffset,
                    out var element,
                    cursors)
                || fieldOffset != 0
                || element is not TypeConstraint.ManagedValue { Type.Name.Length: > 0 }
                || !TryElementSize(element, lookup, context, out var stride)
                || !SizesMatch(stride, size))
            {
                continue;
            }

            // 跳过 16 字节只对装箱对象成立（`(T)obj` 从对象头之后拷）。栈根（入口 sp − N）加 16 是帧上的另一处位移：
            // 结构体在根 + 16，根本身不是它。把根定成元素类型、整颗赋过去，之后按根算的帧偏移全错开 16 字节
            // （g2 AsteroidBelt.SpawnAsteroids：`radius = transform`、`currentSelfRotation = new Quaternion(sin, radius, zOffset, orbitSpeed)`）。
            if (!TrySlotLocal(src, definitions, out var slot, out var extra)
                || extra is not (0 or ObjectHeader)
                || extra == ObjectHeader && IsStackRoot(slot, definitions))
            {
                continue;
            }

            found.Add(
                new CopySite(
                    array,
                    index,
                    slot,
                    element,
                    slot.Id,
                    evidence,
                    dest));
        }

        return found;
    }

    /// <summary>
    /// 本方法自己的 AAPCS64 sret：入口 <c>x8</c> 是结果槽，clang 在
    /// <c>ret</c> 前常把 x8 拿去装 Count 之类的草稿，于是降层会写出
    /// <c>store.*(v, live-in x8, off); return load.compound(Count)</c>。
    /// 各段若能剥回同一颗值类型（局部 / 字段 / 调用），源码就是
    /// <c>return that</c>；剥不齐时至少改成 <c>return 槽</c>，不再返回草稿。
    /// 体积 / 形状来自 metadata 与 AAPCS64，不绑某个 Bounds / 某款游戏。
    /// </summary>
    private static bool TryRewriteIncomingSretReturn(
        ImmutableArray<SemanticStatement> statements,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out ImmutableArray<SemanticStatement> rewritten)
    {
        rewritten = statements;
        if (statements.Length == 0
            || returnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || statements[^1] is not SemanticStatement.Return { Value: { } value } ret)
        {
            return false;
        }

        var returnSlot = IsSretLoad(value, out var loaded) ? loaded : null;
        if (!TryFindIncomingSretDest(statements, definitions, returnSlot, returned, out var dest))
        {
            return false;
        }

        // 构造的结果先落在局部里再整颗读出来返回（`t' = new T(…); return load(t')`：结果缓冲被就地构造整颗重写之后的那段网）
        // 和直接返回构造是一回事：返回值是那次构造，不是 ret 快照里的草稿，下面「改成返回槽」的几条不能把它换回清零的那段网。
        if (IsReturnedConstructor(returnSlot is null ? value : RootSlot(returnSlot, definitions), returned))
        {
            // 构造函数已经是返回值。前面的全 0 写是 sret 缓冲清零，
            // 不是字段赋值；留着会在位移撞上宿主字段时被收成 this.field = 0。
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>();
            var dropped = false;
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryParseSretStore(store, out _, out var storeDest)
                    && SameSretSlot(RootSlot(storeDest, definitions), dest)
                    && IsZeroFill(store))
                {
                    dropped = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (!dropped)
            {
                return false;
            }

            rewritten = kept.ToImmutable();
            return true;
        }

        // 返回的已经是一整颗该类型的值（字段、调用、形参）就不是草稿：EyeAdaptationModel.settings 先被收成
        // `return this.m_Settings`，槽里只剩后 16 字节那次重叠写，换成 `return 槽` 就丢了前 28 字节。
        if (IsTypedReturnSlot(dest, returned)
            && !IsWholeReturnedValue(value, returned)
            && (returnSlot is null || !SameSretSlot(RootSlot(returnSlot, definitions), dest)
                || value is SemanticExpression.RuntimeIntrinsic))
        {
            var body = statements.ToBuilder();
            body[^1] = new SemanticStatement.Return(dest, ret.Evidence);
            rewritten = body.ToImmutable();
            return !ReferenceEquals(value, dest);
        }

        if (returnSlot is not null
            && !SameSretSlot(RootSlot(returnSlot, definitions), dest))
        {
            var body = statements.ToBuilder();
            body[^1] = new SemanticStatement.Return(
                new SemanticExpression.RuntimeIntrinsic(
                    "load.compound",
                    [dest],
                    returnType,
                    ret.Evidence),
                ret.Evidence);
            rewritten = body.ToImmutable();
            return true;
        }

        return false;
    }

    private static bool TryFindIncomingSretDest(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticExpression? returnSlot,
        TypeKey returned,
        out SemanticExpression dest)
    {
        dest = default!;
        SemanticExpression? incoming = null;
        SemanticExpression? typed = null;
        foreach (var statement in statements)
        {
            if (TrySretDestination(statement, definitions, returned, out var root))
            {
                if (IsIncomingSretSlot(root))
                {
                    incoming = root;
                }
                else if (IsTypedReturnSlot(root, returned))
                {
                    typed = root;
                }
            }
        }

        if (incoming is not null)
        {
            dest = incoming;
            return true;
        }

        if (typed is not null)
        {
            dest = typed;
            return true;
        }

        if (returnSlot is { } slot)
        {
            var root = RootSlot(slot, definitions);
            if (IsIncomingSretSlot(root) || IsTypedReturnSlot(root, returned))
            {
                dest = root;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// sret 槽上的写：还没收成字段时是 <c>store.*(v, x8, off)</c>，
    /// UnknownStoreFolding 之后是 <c>slot.field = v</c>。两种都要认，
    /// 否则 <c>ret</c> 快照里的 SIMD 草稿会盖掉已经写好的返回值。
    /// </summary>
    private static bool TrySretDestination(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey returned,
        out SemanticExpression dest)
    {
        dest = default!;
        if (statement is SemanticStatement.StoreIntrinsic store
            && TryParseSretStore(store, out _, out var storedDest))
        {
            dest = RootSlot(storedDest, definitions);
            return true;
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Receiver: { } receiver }
            })
        {
            dest = UnwrapFieldReceiver(receiver);
            if (dest is SemanticExpression.Local typed
                && IsTypedReturnSlot(typed, returned))
            {
                return true;
            }

            dest = RootSlot(dest, definitions);
            return IsTypedReturnSlot(dest, returned)
                || IsIncomingSretSlot(dest);
        }

        return false;
    }

    private static SemanticExpression UnwrapFieldReceiver(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Field { Receiver: { } receiver })
        {
            expression = receiver;
        }

        return expression;
    }

    private static SemanticExpression RootSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions);

    private static SemanticExpression PeelSretPiece(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey returned)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown" or "load.compound_part"
                        or "insert.compound_part" or "insert.register_lane",
                    Arguments: [var source, ..]
                }:
                    current = SemanticDefinitions.Deref(source, definitions);
                    continue;
                case SemanticExpression.Field field:
                    if (field.Type is TypeConstraint.ManagedValue { Type: { } fieldType }
                        && TypeKey.SameDefinition(fieldType, returned))
                    {
                        return current;
                    }

                    if (field.Receiver is null)
                    {
                        return current;
                    }

                    current = SemanticDefinitions.Deref(field.Receiver, definitions);
                    continue;
                default:
                    return current;
            }
        }

        return current;
    }

    private static bool IsPlausibleSretSource(SemanticExpression expression, TypeKey returned)
    {
        if (IsIncomingSretSlot(expression))
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } type } }
                when TypeKey.SameDefinition(type, returned) => true,
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue { Type: { } type } }
                when TypeKey.SameDefinition(type, returned) => true,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } type } }
                when TypeKey.SameDefinition(type, returned) => true,
            SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: { } type } }
                when TypeKey.SameDefinition(type, returned) => true,
            SemanticExpression.NewObject { ObjectType: { } type }
                when TypeKey.SameDefinition(type, returned) => true,
            _ => false
        };
    }

    /// <summary>
    /// 局部不算：降层把 q 寄存器那 16 字节的一段也定成整颗值类型（<c>v0:val Settings = this.m_Settings</c>），
    /// 返回它可能只是一段。字段 / 调用 / 形参表达式本身就是整颗值。
    /// </summary>
    private static bool IsWholeReturnedValue(SemanticExpression value, TypeKey returned) =>
        value is SemanticExpression.Field or SemanticExpression.Call or SemanticExpression.Parameter
        && IsPlausibleSretSource(value, returned);

    private static bool IsReturnedConstructor(SemanticExpression value, TypeKey returned) =>
        value is SemanticExpression.NewObject created
        && TypeKey.SameDefinition(created.ObjectType, returned);

    private static bool IsZeroFill(SemanticStatement.StoreIntrinsic store)
    {
        var limit = store.Arguments.Length;
        if (limit >= 3 && store.Arguments[^1] is SemanticExpression.Constant)
        {
            limit--;
        }

        var sawValue = false;
        for (var index = 0; index < limit; index++)
        {
            var argument = store.Arguments[index];
            if (argument is SemanticExpression.Local
                or SemanticExpression.Unknown
                or SemanticExpression.Parameter)
            {
                continue;
            }

            if (!SemanticConstants.TryInt64(argument, out var bits) || bits != 0)
            {
                return false;
            }

            sawValue = true;
        }

        return sawValue;
    }

    private static bool IsTypedReturnSlot(SemanticExpression expression, TypeKey returned) =>
        expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } localType } }
            && TypeKey.SameDefinition(localType, returned)
        || expression is SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue { Type: { } paramType } }
            && TypeKey.SameDefinition(paramType, returned);

    private static bool IsIncomingSretSlot(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "runtime.structure_return" }
        || expression is SemanticExpression.Unknown { Reason: { } reason }
            && reason.StartsWith("未绑定的 SSA live-in x8#", StringComparison.Ordinal);

    /// <summary>
    /// 大于 16 字节的值类型 getter 走 AAPCS64 sret：已经有
    /// <c>v = this.field</c>，clang 再按 16 字节写进 x8，最后
    /// <c>return load.compound(x8)</c>。源码就是 <c>return this.field</c>。
    /// 只在块里除字段抄写 / 同对象分段读 / 写进同一个 sret 槽以外没有别的
    /// 语句时收。返回类型必须是那颗值类型。
    /// </summary>
    private static bool TryRewriteSretOfWholeValue(
        ImmutableArray<SemanticStatement> statements,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out ImmutableArray<SemanticStatement> rewritten)
    {
        rewritten = statements;
        if (statements.Length < 2
            || returnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || statements[^1] is not SemanticStatement.Return { Value: { } value }
            || !IsSretLoad(value, out var slot))
        {
            return false;
        }

        SemanticExpression? copied = null;
        SemanticExpression? receiver = null;
        var sawStore = false;
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Return)
            {
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var assigned
                })
            {
                if (assigned is SemanticExpression.Field field
                    && field.Type is TypeConstraint.ManagedValue { Type: { } fieldType }
                    && TypeKey.SameDefinition(fieldType, returned))
                {
                    copied = PeelCopied(field, definitions);
                    receiver = field.Receiver;
                    continue;
                }

                if (IsPieceLoad(assigned, out var from)
                    && (receiver is null || SameReceiver(from, receiver)))
                {
                    receiver ??= from;
                    continue;
                }

                return false;
            }

            if (statement is not SemanticStatement.StoreIntrinsic store
                || !TryParseSretStore(store, out var stored, out var dest)
                || !SameSretSlot(dest, slot))
            {
                return false;
            }

            sawStore = true;
            if (stored.Type is TypeConstraint.ManagedValue { Type: { } storedType }
                && TypeKey.SameDefinition(storedType, returned))
            {
                copied = PeelCopied(stored, definitions);
                if (copied is SemanticExpression.Field field)
                {
                    receiver ??= field.Receiver;
                }
            }
        }

        if (!sawStore || copied is null)
        {
            return false;
        }

        rewritten = [new SemanticStatement.Return(copied, statements[^1].Evidence)];
        return true;
    }

    /// <summary>
    /// 包装结构体 / 同体积值类型的 sret 返回：clang 先把内层
    /// <c>GetEnumerator()</c> 写进临时槽，再 <c>memcpy(sret, tmp, sizeof(T))</c>，
    /// 最后 <c>return load.compound(sret)</c>。源码就是
    /// <c>return new T(inner())</c>，或内外同类型时 <c>return inner()</c>。
    /// 体积来自 metadata 未装箱大小，不写死 72。2020–6000 同一套 AAPCS64 sret。
    /// </summary>
    private static bool TryRewriteSretCallCopy(
        ImmutableArray<SemanticStatement> statements,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out ImmutableArray<SemanticStatement> rewritten)
    {
        rewritten = statements;
        if (statements.Length < 2
            || returnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || statements[^1] is not SemanticStatement.Return { Value: { } value } ret
            || !TrySretResult(value, out var slot))
        {
            return false;
        }

        SemanticExpression.Call? source = null;
        long? memcpySize = null;
        var sawMemcpy = false;
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Return)
            {
                continue;
            }

            if (IsIgnorableSretPrologue(statement, definitions))
            {
                continue;
            }

            if (TryDiscardedValueCall(statement, lookup, out var call))
            {
                if (source is not null)
                {
                    return false;
                }

                source = call;
                continue;
            }

            if (TryMemcpyOperands(
                    statement,
                    definitions,
                    out var dest,
                    out var src,
                    out var size,
                    out _)
                && IsSretWrapperCopy(dest, src, slot, definitions))
            {
                if (sawMemcpy)
                {
                    return false;
                }

                sawMemcpy = true;
                memcpySize = size;
                continue;
            }

            return false;
        }

        if (source is null)
        {
            return false;
        }

        var callType = source.Type as TypeConstraint.ManagedValue
            ?? (source.Method is { } method
                && lookup is IMethodReturnTypeLookup returns
                    ? returns.MethodReturnType(method) as TypeConstraint.ManagedValue
                    : null);
        if (callType is not { Type: { } innerType })
        {
            return false;
        }

        var returnSize = lookup.UnboxedInstanceSize(returned, context);
        var innerSize = lookup.UnboxedInstanceSize(innerType, context);
        var header = HeaderSize(lookup);
        if (memcpySize is { } copied
            && !SizeAgrees(copied, returnSize, header)
            && !SizeAgrees(copied, innerSize, header))
        {
            return false;
        }

        if (!sawMemcpy && !SizesCompatible(returnSize, innerSize, header))
        {
            return false;
        }

        var inner = source.Type is TypeConstraint.ManagedValue
            ? source
            : source with { Type = callType };
        SemanticExpression result = TypeKey.SameDefinition(innerType, returned)
            ? inner
            : new SemanticExpression.NewObject(
                returned,
                [inner],
                returnType,
                ret.Evidence);
        rewritten = [new SemanticStatement.Return(result, ret.Evidence)];
        return true;
    }

    private static bool IsIgnorableSretPrologue(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Assign { Value: var assigned })
        {
            return false;
        }

        var value = SemanticDefinitions.Deref(assigned, definitions);
        return FramePointerAddressFolding.IsLostStackAllocation(value)
            || FramePointerAddressFolding.IsLostStackAllocation(assigned)
            || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || assigned is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };
    }

    private static bool TryDiscardedValueCall(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        out SemanticExpression.Call call)
    {
        call = null!;
        var candidate = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call direct } => direct,
            SemanticStatement.Assign { Value: SemanticExpression.Call assigned } => assigned,
            _ => null
        };
        if (candidate is null)
        {
            return false;
        }

        if (candidate.Type is TypeConstraint.ManagedValue { Type.Name.Length: > 0 })
        {
            call = candidate;
            return true;
        }

        if (candidate.Method is { } method
            && lookup is IMethodReturnTypeLookup returns
            && returns.MethodReturnType(method) is TypeConstraint.ManagedValue)
        {
            call = candidate;
            return true;
        }

        return false;
    }

    private static bool SizesCompatible(int? left, int? right, long? header)
    {
        if (left is not { } first || right is not { } second || first <= 0 || second <= 0)
        {
            return false;
        }

        return SizesMatch(first, second)
            || header is > 0
                && (SizesMatch(first + (int)header.Value, second)
                    || SizesMatch(first, second + header.Value));
    }

    private static SemanticExpression PeelCopied(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Field ? current : expression;
    }

    /// <summary>
    /// 包装结构体返回既可能是 <c>load.compound(sret)</c>，也可能是
    /// <c>return (KeyEnumerator)inner</c>：inner 已经是
    /// <c>GetEnumerator()</c> 赋给的局部。两种都是同一颗 AAPCS64 sret。
    /// </summary>
    private static bool TrySretResult(SemanticExpression expression, out SemanticExpression slot)
    {
        if (IsSretLoad(expression, out slot))
        {
            return true;
        }

        var peeled = PeelReturnCoercion(expression);
        if (peeled is SemanticExpression.Local)
        {
            slot = peeled;
            return true;
        }

        slot = expression;
        return false;
    }

    private static SemanticExpression PeelReturnCoercion(SemanticExpression expression)
    {
        while (true)
        {
            switch (expression)
            {
                case SemanticExpression.Unary
                {
                    Operator: "cast" or "int_convert" or "uint_convert"
                } unary:
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast" or "cast",
                    Arguments: [var inner]
                }:
                    expression = inner;
                    continue;
                default:
                    return expression;
            }
        }
    }

    /// <summary>
    /// 包装 ctor 的 memcpy：dest/src 是 sret 槽、inner 局部，或帧上那颗
    /// 临时（<c>sp+8</c>）。方向会被 clang 换，只认两端都是这次返回的拷贝。
    /// </summary>
    private static bool IsSretWrapperCopy(
        SemanticExpression dest,
        SemanticExpression src,
        SemanticExpression slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsDummyDest(dest, definitions)
        || SameSretSlot(dest, slot)
        || SameSretSlot(src, slot)
        || IsFrameCopyOperand(dest, definitions)
        || IsFrameCopyOperand(src, definitions);

    private static bool IsFrameCopyOperand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (FramePointerAddressFolding.IsLostStackAllocation(current)
            || FramePointerAddressFolding.IsFrameAddress(current))
        {
            return true;
        }

        if (current is not SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } binary)
        {
            return false;
        }

        var left = SemanticDefinitions.Deref(binary.Left, definitions);
        var right = SemanticDefinitions.Deref(binary.Right, definitions);
        return FramePointerAddressFolding.IsLostStackAllocation(left)
            || FramePointerAddressFolding.IsLostStackAllocation(right)
            || FramePointerAddressFolding.IsFrameAddress(left)
            || FramePointerAddressFolding.IsFrameAddress(right);
    }

    private static bool IsSretLoad(SemanticExpression expression, out SemanticExpression slot)
    {
        slot = expression;
        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var dest, ..] arguments
            }
            && (arguments.Length == 1
                || arguments.Length == 2
                    && SemanticConstants.TryInt64(arguments[1], out var offset)
                    && offset == 0)
            && dest is SemanticExpression.Unknown
                or SemanticExpression.Local
                or SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized" or "runtime.structure_return"
                }
                or SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
            && (slot = dest) is not null;
    }

    private static bool IsPieceLoad(SemanticExpression expression, out SemanticExpression source)
    {
        source = expression;
        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var from, var displacement]
            }
            && SemanticConstants.TryInt64(displacement, out _)
            && (source = from) is not null;
    }

    private static bool TryParseSretStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression destination)
    {
        value = default!;
        destination = default!;
        if (store.Name is not ("store.compound" or "store.unknown")
            || store.Arguments.Length < 2)
        {
            return false;
        }

        value = store.Arguments[0];
        if (store.Name == "store.compound" && store.Arguments.Length >= 3
            && store.Arguments[2] is not SemanticExpression.Constant)
        {
            destination = store.Arguments[2];
            return true;
        }

        destination = store.Arguments[1];
        return destination is SemanticExpression.Unknown or SemanticExpression.Local
            || store.Arguments.Length >= 3;
    }

    private static bool SameSretSlot(SemanticExpression left, SemanticExpression right) =>
        ReferenceEquals(left, right)
        || SemanticDefinitions.StructurallyEqual(left, right)
        || left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id
        || left is SemanticExpression.Unknown leftUnknown
            && right is SemanticExpression.Unknown rightUnknown
            && leftUnknown.Reason == rightUnknown.Reason;

    private static bool SameReceiver(SemanticExpression left, SemanticExpression right) =>
        SameSretSlot(left, right)
        || left is SemanticExpression.Parameter first
            && right is SemanticExpression.Parameter second
            && first.Index == second.Index;

    private static bool SameValueType(TypeConstraint type, TypeKey key) =>
        type is TypeConstraint.ManagedValue { Type: { } named }
        && TypeKey.SameDefinition(named, key);

    private static bool SameValueType(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.ManagedValue { Type: { } a }
        && right is TypeConstraint.ManagedValue { Type: { } b }
        && TypeKey.SameDefinition(a, b);

    private static bool TryMemcpy(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long size,
        out EvidenceSet evidence)
    {
        dest = default!;
        src = default!;
        size = 0;
        evidence = default!;
        SemanticExpression.RuntimeIntrinsic? call = statement switch
        {
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name) => candidate,
            SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name) => candidate,
            _ => null
        };
        if (call is null)
        {
            return false;
        }

        var arguments = CopyCallArguments(call);
        if (arguments.Length < 3
            || !SemanticConstants.TryInt64(
                SemanticDefinitions.Deref(arguments[2], definitions),
                out size)
            || size is < 8 or > 4096)
        {
            return false;
        }

        dest = arguments[0];
        src = arguments[1];
        evidence = call.Evidence;
        return true;
    }

    private static bool TryElementSize(
        TypeConstraint element,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out int stride) =>
        ArrayAddressing.TryElementStride(element, lookup, context, out stride);

    private static bool SizesMatch(int stride, long size) =>
        stride == size
        || stride > 0 && size > stride && size - stride < 8 && size % 8 == 0;

    private static bool TrySlotLocal(
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local slot,
        out long extra)
    {
        slot = null!;
        extra = 0;
        var current = source;
        if (TryPeelOffset(current, out var inner, out extra))
        {
            current = inner;
        }
        else if (TryPeelOffset(
                     SemanticDefinitions.Deref(current, definitions),
                     out inner,
                     out extra))
        {
            current = inner;
        }

        if (current is SemanticExpression.Local local)
        {
            slot = local;
            return true;
        }

        current = SemanticDefinitions.Deref(current, definitions);
        if (current is SemanticExpression.Local peeled)
        {
            slot = peeled;
            return true;
        }

        if (source is SemanticExpression.Local sourceLocal)
        {
            slot = sourceLocal;
            extra = 0;
            return true;
        }

        return false;
    }

    private static bool TryPeelOffset(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        owner = expression;
        offset = 0;
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Right, out offset):
                owner = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Left, out offset):
                owner = binary.Right;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when SemanticConstants.TryInt64(add.Arguments[1], out offset):
                owner = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } swapped when SemanticConstants.TryInt64(swapped.Arguments[0], out offset):
                owner = swapped.Arguments[1];
                return true;
            default:
                return false;
        }
    }

    private static bool TryRewriteDefinition(
        SemanticStatement statement,
        List<CopySite> copies,
        out SemanticStatement rewritten)
    {
        rewritten = statement;
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign
            || copies.FirstOrDefault(copy => copy.SlotId == local.Id) is not { } site
            || !LooksLikeStackSlot(assign.Value))
        {
            return false;
        }

        var typed = local with { Type = site.ElementType };
        rewritten = new SemanticStatement.Assign(
            typed,
            new SemanticExpression.RuntimeIntrinsic(
                "Default",
                [],
                site.ElementType,
                assign.Evidence),
            assign.Evidence);
        return true;
    }

    /// <summary>局部的定义是一个帧地址（入口 sp 减常数之类）：它指着一段栈，不是装箱对象。</summary>
    private static bool IsStackRoot(SemanticExpression.Local local, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        definitions.TryGetValue(local.Id, out var definition) && LooksLikeStackSlot(definition);

    private static bool LooksLikeStackSlot(SemanticExpression value) =>
        value is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" }
        || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
        || value is SemanticExpression.Unknown
        || value is SemanticExpression.Constant;

    private static bool IsZeroingStore(
        SemanticStatement statement,
        List<CopySite> copies,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Arguments.Length < 2
            || !IsZeroLike(store.Arguments[0]))
        {
            return false;
        }

        var destination = store.Name is "store.compound" && store.Arguments.Length >= 3
            ? store.Arguments[2]
            : store.Arguments[1];
        return SlotOf(destination, definitions, copies) is not null;
    }

    private static bool TryRewriteMemcpy(
        SemanticStatement statement,
        List<CopySite> copies,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticStatement assigned)
    {
        assigned = statement;
        if (!TryMemcpyCall(statement, out var dest, out var src, out var evidence))
        {
            return false;
        }

        foreach (var copy in copies)
        {
            if (!SamePointer(dest, copy, definitions)
                || SlotOf(src, definitions, copies)?.SlotId != copy.SlotId)
            {
                continue;
            }

            var slot = copy.Slot with { Type = copy.ElementType };
            assigned = new SemanticStatement.Assign(
                new SemanticExpression.ArrayElement(
                    copy.Array,
                    copy.Index,
                    copy.ElementType,
                    evidence),
                slot,
                evidence);
            return true;
        }

        return false;
    }

    private static bool TryMemcpyCall(
        SemanticStatement statement,
        out SemanticExpression dest,
        out SemanticExpression src,
        out EvidenceSet evidence)
    {
        dest = default!;
        src = default!;
        evidence = default!;
        if (!TryUnknownCall(statement, out var call))
        {
            return false;
        }

        var arguments = CopyCallArguments(call);
        if (arguments.Length < 3
            || !SemanticConstants.TryInt64(arguments[2], out var size)
            || size < 8)
        {
            return false;
        }

        dest = arguments[0];
        src = arguments[1];
        evidence = call.Evidence;
        return true;
    }

    private static bool TryUnknownCall(
        SemanticStatement statement,
        out SemanticExpression.RuntimeIntrinsic call)
    {
        call = null!;
        switch (statement)
        {
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name):
                call = candidate;
                return true;
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name):
                call = candidate;
                return true;
            default:
                return false;
        }
    }

    private static bool IsMemcpyName(string name) =>
        name is "call.unknown" or "call.indirect" or "call.memcpy" or "memcpy"
            or "call.memmove" or "memmove";

    /// <summary>
    /// 直接 ABI 末尾的隐藏 <c>MethodInfo*</c> 会夹在 memcpy/memset 实参里，
    /// 把 size 挤到后面。剥掉再按 (dest, src, size) 认。
    /// </summary>
    private static ImmutableArray<SemanticExpression> CopyCallArguments(
        SemanticExpression.RuntimeIntrinsic call) =>
        MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call.Arguments);

    /// <summary>
    /// 语句级整颗拷贝：<c>memcpy(dest, src, sizeof(T))</c> → <c>dest = src</c>。
    /// dest / src 必须都能还原成同一颗值类型（局部、字段、值类型 this）。
    /// dummy dest（<c>default</c> / 0）是 sret，那种走
    /// <see cref="FoldWholeStructValue"/>。
    /// </summary>
    /// <summary>
    /// AAPCS64 大于 16 字节的值类型返回走隐藏 sret：
    /// <c>return memcpy(x8 / default(T), src, sizeof(T))</c>。
    /// dest 是这次返回的槽，不是用户可见的局部；源码就是 <c>return src</c>。
    /// 类型已经对上时不再要求 metadata 体积——嵌套短名 <c>Settings</c>
    /// 撞车时 <see cref="IInstanceFieldLookup.UnboxedInstanceSize"/> 会偏，
    /// clang 仍按真 T 整颗搬。2020–6000 同一套。
    /// </summary>
    private static bool TryRewriteReturnMemcpy(
        SemanticStatement statement,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticStatement rewritten)
    {
        rewritten = statement;
        if (statement is not SemanticStatement.Return { Value: { } value } ret
            || returnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || !TryMemcpyOperands(
                PeelReturnCoercion(value),
                definitions,
                out var dest,
                out var src,
                out _)
            || !TryValueSource(src, definitions, lookup, context, out var source, out var srcType)
            || !TypeKey.SameDefinition(srcType, returned))
        {
            return false;
        }

        var destRoot = RootSlot(dest, definitions);
        if (!IsDummyDest(dest, definitions)
            && !IsSharedReturnSlot(dest, definitions)
            && !IsIncomingSretSlot(destRoot)
            && !IsTypedReturnSlot(destRoot, returned)
            && !TryStackSlotLocal(dest, returned, definitions, out _))
        {
            return false;
        }

        rewritten = ret with { Value = source };
        return !ReferenceEquals(source, value);
    }

    private static bool TryRewriteWholeStructStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IReadOnlyDictionary<int, int> uses,
        out SemanticStatement assigned)
    {
        assigned = statement;
        if (!TryMemcpyOperands(
                statement,
                definitions,
                out var dest,
                out var src,
                out var size,
                out var evidence)
            || IsDummyDest(dest, definitions))
        {
            return false;
        }

        if (TryCopySource(src, dest, definitions, lookup, context, size, cursors, out var srcValue, out var srcType)
            && TryAssignableDest(
                dest,
                srcType,
                definitions,
                lookup,
                context,
                out var destValue))
        {
            assigned = new SemanticStatement.Assign(destValue, StorageBehindAddress(src, srcType, definitions, uses) ?? srcValue, evidence);
            return true;
        }

        // 两边都是取值器、返回类型还没定下来：二进制仍是 sizeof(T) 整颗搬，
        // 源码就是 `X = Y`。体积已经过 memcpy 过滤。
        if (TryPropertyGetter(dest, definitions, lookup, context, out destValue, out _)
            && TryPropertyGetter(src, definitions, lookup, context, out srcValue, out _))
        {
            assigned = new SemanticStatement.Assign(destValue, srcValue, evidence);
            return true;
        }

        return false;
    }

    private static bool TryRecordCopiedFrameSlot(
        SemanticStatement statement,
        Dictionary<(int BaseLocal, long Offset), (SemanticExpression Source, TypeKey SourceType, long Size)> copiedFrameSlots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IReadOnlyDictionary<int, int> uses)
    {
        if (!TryMemcpyOperands(statement, definitions, out var dest, out var src, out var size, out _)
            || size is not { } bytes
            || !FrameAddresses.TryFlatten(dest, definitions, null, false, out var baseExpr, out var destOffset)
            || baseExpr is not SemanticExpression.Local frameLocal
            || !TryCopySource(src, dest, definitions, lookup, context, size, cursors, out var srcValue, out var srcType)
            || !SizeAgrees(bytes, lookup.UnboxedInstanceSize(srcType, context), HeaderSize(lookup)))
        {
            return false;
        }

        // 覆盖区间有重叠的旧槽记录先失效。
        var toRemove = copiedFrameSlots
            .Where(entry => entry.Key.BaseLocal == frameLocal.Id
                && destOffset < entry.Key.Offset + entry.Value.Size
                && entry.Key.Offset < destOffset + bytes)
            .Select(entry => entry.Key)
            .ToList();
        foreach (var key in toRemove)
        {
            copiedFrameSlots.Remove(key);
        }

        copiedFrameSlots[(frameLocal.Id, destOffset)] = (StorageBehindAddress(src, srcType, definitions, uses) ?? srcValue, srcType, bytes);
        return true;
    }

    private static bool TryRewriteFromCopiedFrameSlot(
        SemanticStatement statement,
        Dictionary<(int BaseLocal, long Offset), (SemanticExpression Source, TypeKey SourceType, long Size)> copiedFrameSlots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticStatement assigned)
    {
        assigned = statement;
        if (copiedFrameSlots.Count == 0
            || !TryMemcpyOperands(statement, definitions, out var dest, out var src, out var size, out var evidence)
            || size is not { } bytes
            || IsDummyDest(dest, definitions)
            || !FrameAddresses.TryFlatten(src, definitions, null, false, out var srcBase, out var srcOffset)
            || srcBase is not SemanticExpression.Local frameLocal)
        {
            return false;
        }

        foreach (var ((baseId, slotOffset), (slotSource, slotType, slotSize)) in copiedFrameSlots)
        {
            if (baseId != frameLocal.Id || srcOffset < slotOffset || srcOffset + bytes > slotOffset + slotSize)
            {
                continue;
            }

            var relative = srcOffset - slotOffset;
            SemanticExpression resolvedSource;
            TypeKey resolvedType;
            if (relative == 0 && bytes == slotSize)
            {
                resolvedSource = slotSource;
                resolvedType = slotType;
            }
            else
            {
                var syntheticAddress = new SemanticExpression.RuntimeIntrinsic(
                    "ptr.add",
                    [slotSource, new SemanticExpression.Constant(relative, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)],
                    new TypeConstraint.NativePointer(null, MemoryRegion.Stack, evidence),
                    evidence);
                if (!TryValueSource(syntheticAddress, definitions, lookup, context, out resolvedSource, out resolvedType)
                    || !SizeAgrees(bytes, lookup.UnboxedInstanceSize(resolvedType, context), HeaderSize(lookup)))
                {
                    continue;
                }
            }

            if (TryAssignableDest(dest, resolvedType, definitions, lookup, context, out var destValue))
            {
                assigned = new SemanticStatement.Assign(destValue, resolvedSource, evidence);
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>memset(dest, 0, sizeof(T))</c> → <c>dest = default</c>。
    /// il2cpp 对大于寄存器的值类型局部 / 字段清零就是这次 helper，
    /// 2020–6000 都是 <c>memset</c> 或内联的零存。
    /// </summary>
    private static bool TryRewriteMemset(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticStatement assigned)
    {
        assigned = statement;
        if (!TryMemsetOperands(
                statement,
                definitions,
                out var dest,
                out var fill,
                out var size,
                out var evidence)
            || !IsZeroLike(fill)
            || IsDummyDest(dest, definitions))
        {
            return false;
        }

        // 开放 T 的字段类型经常还是 Unknown / 类型参数，不能等
        // UnboxedInstanceSize。memset(field, 0, sizeof(T)) 就是 default。
        if (PeelPointer(dest) is SemanticExpression.Field field)
        {
            assigned = new SemanticStatement.Assign(
                field,
                new SemanticExpression.RuntimeIntrinsic(
                    "Default",
                    [],
                    field.Type,
                    evidence),
                evidence);
            return true;
        }

        if (!TryValueSource(dest, definitions, lookup, context, out var destValue, out var destType)
            || !SizeAgrees(size, lookup.UnboxedInstanceSize(destType, context), HeaderSize(lookup)))
        {
            return false;
        }

        assigned = new SemanticStatement.Assign(
            destValue,
            new SemanticExpression.RuntimeIntrinsic(
                "Default",
                [],
                new TypeConstraint.ManagedValue(destType, destValue.Evidence),
                evidence),
            evidence);
        return true;
    }

    private static bool TryAssignableDest(
        SemanticExpression dest,
        TypeKey srcType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression destValue)
    {
        destValue = dest;
        if (TryValueSource(dest, definitions, lookup, context, out destValue, out var destType)
            && TypeKey.SameDefinition(destType, srcType))
        {
            return true;
        }

        // 属性 getter 当 dest：二进制里是 <c>memcpy(&amp;this.m_X, src, sizeof(T))</c>，
        // 降层经常把地址收成 <c>get_X()</c>。赋给取值器，发射层会写成 <c>X = src</c>。
        if (TryPropertyGetter(dest, definitions, lookup, context, out destValue, out var propertyType)
            && (propertyType is null || TypeKey.SameDefinition(propertyType.Value, srcType)))
        {
            return true;
        }

        // 栈上 `T x = default; memcpy(&x, src, sizeof(T))`：dest 局部还没定成
        // ManagedValue（或已定成同定义的值类型），这次写就是 `x = src`。
        // 绝不可把已定成另一种值类型（如 264B Settings）的局部覆盖写成不同类型（如 72B CurvesSettings）！
        if (TryStackSlotLocal(dest, srcType, definitions, out var slot))
        {
            destValue = slot with
            {
                Type = new TypeConstraint.ManagedValue(srcType, slot.Evidence)
            };
            return true;
        }

        return false;
    }

    private static bool TryStackSlotLocal(
        SemanticExpression dest,
        TypeKey srcType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local slot)
    {
        slot = null!;
        var current = PeelPointer(dest);
        if (current is not SemanticExpression.Local local)
        {
            return false;
        }

        if (local.Type is TypeConstraint.ManagedValue { Type: var existingType })
        {
            if (!TypeKey.SameDefinition(existingType, srcType))
            {
                return false;
            }

            slot = local;
            return true;
        }

        if (!definitions.TryGetValue(local.Id, out var definition))
        {
            return false;
        }

        definition = PeelPointer(definition);
        if (definition is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            })
        {
            return false;
        }

        slot = local;
        return true;
    }

    private static SemanticExpression FoldWholeStructValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        FoldCount folded)
    {
        if (!TryMemcpyOperands(
                PeelReturnCoercion(expression),
                definitions,
                out var dest,
                out var src,
                out var size)
            || !IsDummyDest(dest, definitions)
            || !TryValueSource(src, definitions, lookup, context, out var value, out var type)
            || !SizeAgrees(size, lookup.UnboxedInstanceSize(type, context), HeaderSize(lookup))
                && !SameValueType(value.Type, expression.Type)
                && !SameValueType(value.Type, type))
        {
            return expression;
        }

        folded.Value++;
        return value;
    }

    private sealed class FoldCount(int value)
    {
        public int Value = value;
    }

    private static bool TryMemcpyOperands(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long? size,
        out EvidenceSet evidence)
    {
        dest = default!;
        src = default!;
        size = null;
        evidence = default!;
        return TryUnknownCall(statement, out var call)
            && TryMemcpyOperands(call, definitions, out dest, out src, out size, out evidence);
    }

    private static bool TryMemcpyOperands(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long? size)
    {
        dest = default!;
        src = default!;
        size = null;
        return expression is SemanticExpression.RuntimeIntrinsic call
            && IsMemcpyName(call.Name)
            && TryMemcpyOperands(call, definitions, out dest, out src, out size, out _);
    }

    private static bool TryMemcpyOperands(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long? size,
        out EvidenceSet evidence)
    {
        dest = default!;
        src = default!;
        size = null;
        evidence = call.Evidence;
        var arguments = CopyCallArguments(call);
        if (arguments.Length < 2)
        {
            return false;
        }

        // sret 常把 dest 省掉，只剩 (src, size)。三实参以上才是 (dest, src, size)。
        // 隐藏 MethodInfo* 已剥掉，size 仍在最后一格。
        if (arguments.Length >= 3
            && !LooksLikeSize(arguments[1], definitions))
        {
            dest = arguments[0];
            src = arguments[1];
            if (SemanticConstants.TryInt64(
                    SemanticDefinitions.Deref(arguments[2], definitions),
                    out var measured)
                && measured is >= 4 and <= 4096)
            {
                size = measured;
            }

            // 值类型拷贝搬的是 sizeof(T)，大小是编译期常数。没认出名字的调用（call.unknown / call.indirect）
            // 第三格不是常数时就不是那次 memcpy——blr 的第三格常是虚调用从 vtable 取出的目标指针。
            return size is not null || call.Name is not ("call.unknown" or "call.indirect");
        }

        dest = new SemanticExpression.RuntimeIntrinsic(
            "Default",
            [],
            call.Type,
            call.Evidence);
        src = arguments[0];
        if (SemanticConstants.TryInt64(
                SemanticDefinitions.Deref(arguments[1], definitions),
                out var only)
            && only is >= 4 and <= 4096)
        {
            size = only;
        }

        return LooksLikeSize(arguments[1], definitions);
    }

    private static bool LooksLikeSize(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticConstants.TryInt64(SemanticDefinitions.Deref(expression, definitions), out var size)
        && size is >= 4 and <= 4096;

    private static bool IsSharedReturnSlot(
        SemanticExpression dest,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeled = PeelPointer(dest);
        if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
        {
            return true;
        }

        return PeelPointer(SemanticDefinitions.Deref(peeled, definitions))
            is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" };
    }

    private static bool IsDummyDest(
        SemanticExpression dest,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // dest 是要写入的地址。局部即使写成过 `x = default`，memcpy(x, src)
        // 仍是给 x 赋值；顺着定义把 x 当成 dummy 会丢掉这次写。
        if (dest is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement)
        {
            return false;
        }

        var current = PeelPointer(dest);
        if (current is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement)
        {
            return false;
        }

        current = SemanticDefinitions.Deref(current, definitions);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            }
            || current is SemanticExpression.Unknown
            || current is SemanticExpression.Constant constant
                && (constant.Value is null
                    || constant.Value is long and 0
                    || constant.Value is int and 0
                    || constant.Value is ulong and 0);
    }

    private static bool SizeAgrees(long? memcpySize, int? typeSize, long? header = null)
    {
        if (memcpySize is null || typeSize is not { } measured || measured <= 0)
        {
            // 一边量不到：dest 已是 dummy、src 已是值类型，按 ABI 这就是整颗搬。
            return true;
        }

        if (SizesMatch(measured, memcpySize.Value))
        {
            return true;
        }

        // metadata 的 instance_size 有的版本已经是未装箱体积，再减头会少 16；
        // memcpy 用的一直是 sizeof(T)。头宽来自画像，不写死。
        return header is > 0
            && (SizesMatch(measured + (int)header.Value, memcpySize.Value)
                || SizesMatch(measured, memcpySize.Value + header.Value));
    }

    private static long? HeaderSize(IInstanceFieldLookup lookup) =>
        lookup is IStaticFieldLookup layout ? layout.ObjectHeaderSize : null;

    /// <summary>
    /// 先认 src 自己的值类型；认不出时（未定型局部）再用 dest 的类型和 memcpy 体积。
    /// </summary>
    private static bool TryCopySource(
        SemanticExpression src,
        SemanticExpression dest,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        long? size,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        out SemanticExpression value,
        out TypeKey type)
    {
        if (TryValueSource(src, definitions, lookup, context, out value, out type)
            && SizeAgrees(size, lookup.UnboxedInstanceSize(type, context), HeaderSize(lookup)))
        {
            return true;
        }

        if (TryValueSource(dest, definitions, lookup, context, out _, out var destType)
            && SizeAgrees(size, lookup.UnboxedInstanceSize(destType, context), HeaderSize(lookup))
            && (TryAssignableLocation(src, definitions, out value)
                || TryElementLocation(src, destType, definitions, lookup, context, cursors, out value)))
        {
            type = destType;
            return true;
        }

        if (TryPropertyGetter(dest, definitions, lookup, context, out _, out var propertyType)
            && propertyType is { } known
            && SizeAgrees(size, lookup.UnboxedInstanceSize(known, context), HeaderSize(lookup))
            && TryAssignableLocation(src, definitions, out value))
        {
            type = known;
            return true;
        }

        value = src;
        type = default;
        return false;
    }

    private static bool TryValueSource(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression value,
        out TypeKey type)
    {
        value = default!;
        type = default;
        // 先看表达式自己：局部写过 `x = default` 之后还会被改字段，
        // 再 Deref 会把源收成 Default()，丢掉这次整颗赋值。
        var current = PeelPointer(expression);
        if (!HoldsAddress(current, lookup, context) && TryTypedValue(current, lookup, context, out value, out type))
        {
            return true;
        }

        current = PeelPointer(SemanticDefinitions.Deref(expression, definitions));
        if (TryTypedValue(current, lookup, context, out value, out type))
        {
            return true;
        }

        // 值类型实例方法的 this 是指向自身的指针（AAPCS64 的 implicit byref），
        // 类型经常还停在 Unknown / ManagedReference。声明类型是值类型时，
        // `memcpy(default, this, sizeof(T))` 就是 `return this`。
        // 只有接收者（下标 -1）是这枚指针；下标 0 是第一个显式形参。类的实例同样有正的体积，
        // metadata 说宿主是类时 this 是对象引用，不是一颗值——拿它当整颗拷贝的端点会把
        // `writer.Write(x)` 这种还没解出的虚调用写成 `writer = x`。
        if (current is SemanticExpression.Parameter { Index: -1 } self
            && (lookup.IsValueType(context)
                ?? lookup.UnboxedInstanceSize(context, context) is > 0))
        {
            value = self;
            type = context;
            return true;
        }

        if (TryPeelOffset(current, out var owner, out var offset)
            && TryOwnerType(owner, definitions, lookup, context, out var ownerType))
        {
            var resolvedOwner = owner.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                ? PeelPointer(SemanticDefinitions.Deref(owner, definitions))
                : PeelPointer(owner);

            // FindInstanceField 对值类型宿主会递归钻入嵌套结构体的首个标量成员，丢失外层大结构体字段（如 AirplanePrefubs.airplane @8 宽 80B）；
            // 当宿主是值类型时，先按直接字段表匹配偏移相等的值类型字段。
            if (lookup.IsValueType(ownerType, context) == true
                && lookup.ValueTypeInstanceFields(ownerType, context) is { Length: > 0 } directFields)
            {
                foreach (var direct in directFields)
                {
                    if (direct.Offset == offset
                        && direct.Type is TypeConstraint.ManagedValue { Type: { } directType })
                    {
                        value = new SemanticExpression.Field(
                            direct.Key,
                            resolvedOwner,
                            false,
                            direct.Type,
                            current.Evidence);
                        type = directType;
                        return true;
                    }
                }
            }

            if (lookup.FindInstanceField(ownerType, offset, context) is { } binding
                && binding.Type is TypeConstraint.ManagedValue { Type: { } fieldType })
            {
                value = new SemanticExpression.Field(
                    binding.Key,
                    resolvedOwner,
                    false,
                    binding.Type,
                    current.Evidence);
                type = fieldType;
                return true;
            }
        }

        // 值类型数组里一个元素的地址（`ptr.add(32, points)` 是 points[0]，`+ 320` 是 points[4]）：整颗搬的是那个元素。
        // 只认停在元素起点上的地址，元素内部的位移是字段，不是整颗值；数组引用本身（没有地址运算）不是元素。
        if (PeelPointer(expression) is SemanticExpression.Binary or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" }
            && ArrayAddressing.TrySlot(
                expression,
                0,
                definitions,
                lookup,
                context,
                out var array,
                out var index,
                out var fieldOffset,
                out var element)
            && fieldOffset == 0
            && element is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } elementKey })
        {
            value = new SemanticExpression.ArrayElement(array, index, element, expression.Evidence);
            type = elementKey;
            return true;
        }

        // 帧槽已经定成 T 之后，地址还写成 `slot` / `slot + 0`。
        if (FrameAddresses.TryFlatten(expression, definitions, null, false, out var root, out var displacement)
            && displacement == 0
            && TryTypedValue(PeelPointer(root), lookup, context, out value, out type))
        {
            return true;
        }

        return false;
    }

    /// <summary>
    /// 一枚通用寄存器的字装不下比它宽的值：这样一颗局部被标成了值类型，它装的是那颗值的地址，值在它的定义所指的存储里
    /// （<c>x23 = &amp;result.statReference; memcpy(x23, src, 88)</c> 写的是那个字段，不是「局部 x23」）。
    /// 局部是不是寄存器字由来源引擎按 SSA 身份回答，不看它后来被标成了什么型。
    /// </summary>
    private static bool HoldsAddress(SemanticExpression expression, IInstanceFieldLookup lookup, TypeKey context) =>
        expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } local
        && Analysis.Origins.OriginScope.IsGeneralRegisterWord(local) == true
        && lookup.UnboxedInstanceSize(held, context) is > 8;

    private static bool TryTypedValue(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression value,
        out TypeKey type)
    {
        value = expression;
        type = default;
        switch (expression)
        {
            case SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } field } } fieldExpr:
                type = field;
                value = fieldExpr;
                return true;
            case SemanticExpression.Field fieldUnknown
                when lookup.FindInstanceFieldByName(
                        fieldUnknown.Key.DeclaringType,
                        fieldUnknown.Key.Name,
                        context) is { Type: TypeConstraint.ManagedValue { Type: { } named } } binding:
                type = named;
                value = fieldUnknown with { Type = binding.Type };
                return true;
            case SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } local } } localExpr:
                type = local;
                value = localExpr;
                return true;
            case SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue { Type: { } parameter } } parameterExpr:
                type = parameter;
                value = parameterExpr;
                return true;
            case SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: { } returned } } call:
                type = returned;
                value = call;
                return true;
            case SemanticExpression.Call callUnknown
                when CallReturnType(callUnknown, lookup) is TypeConstraint.ManagedValue { Type: { } resolved }:
                type = resolved;
                value = callUnknown with { Type = new TypeConstraint.ManagedValue(resolved, callUnknown.Evidence) };
                return true;
            case SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue { Type: { } element } } array:
                type = element;
                value = array;
                return true;
            default:
                return false;
        }
    }

    private static TypeConstraint? CallReturnType(
        SemanticExpression.Call call,
        IInstanceFieldLookup lookup) =>
        lookup is IMethodReturnTypeLookup returns
        && call.Method is { } method
            ? returns.MethodReturnType(method)
            : null;

    private static bool TryPropertyGetter(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression getter,
        out TypeKey? type)
    {
        getter = expression;
        type = null;
        var current = PeelPointer(expression);
        if (current is not SemanticExpression.Call call
            || call.Arguments.Length != 0
            || !IsGetterName(call.Method?.Name ?? TailName(call.DisplayName)))
        {
            current = PeelPointer(SemanticDefinitions.Deref(expression, definitions));
            if (current is not SemanticExpression.Call deref
                || deref.Arguments.Length != 0
                || !IsGetterName(deref.Method?.Name ?? TailName(deref.DisplayName)))
            {
                return false;
            }

            call = deref;
        }

        getter = call;
        if (TryTypedValue(call, lookup, context, out _, out var known))
        {
            type = known;
        }

        return true;
    }

    private static bool IsGetterName(string name) =>
        name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4;

    private static string TailName(string display)
    {
        var dot = display.LastIndexOf('.');
        return dot >= 0 && dot + 1 < display.Length ? display[(dot + 1)..] : display;
    }

    /// <summary>
    /// 源是数组元素的地址：<c>memcpy(tmp, points + cursor + 32, 72)</c>，cursor 每轮 += 元素宽、与下标同步（SplineComputer.GetPoints）。
    /// 按元素宽和字节游标表认成 <c>points[i]</c>；元素类型要与目的那颗值同一个定义。
    /// </summary>
    private static bool TryElementLocation(
        SemanticExpression address,
        TypeKey type,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression location)
    {
        location = address;
        if (!ArrayAddressing.TrySlot(
                address,
                0,
                definitions,
                lookup,
                context,
                out var array,
                out var index,
                out var fieldOffset,
                out var element,
                cursors)
            || fieldOffset != 0
            || element is not TypeConstraint.ManagedValue { Type: { } elementType }
            || !TypeKey.SameDefinition(elementType, type))
        {
            return false;
        }

        location = new SemanticExpression.ArrayElement(array, index, element, address.Evidence);
        return true;
    }

    private static Dictionary<int, int> LocalUses(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } ? written : null;
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local local && !ReferenceEquals(local, target))
                {
                    uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                }
            }
        }

        return uses;
    }

    /// <summary>
    /// memcpy 读的是调用那一刻 src 指着的内存。src 是只给这次拷贝用的局部、它唯一的定义是读另一处存储（字段 / 数组元素；IR 约定里按地址交出时
    /// 它就是那处存储的地址）时，在拷贝处代回那处存储——定义到拷贝之间那处存储可能又被写过（cd MMSpringVector4Event.Trigger：
    /// 先 `strb` 写 e.OverrideFrequency，再整颗拷 e 传给 TriggerEvent；以前拷贝落在写之前，传出去的副本少了这次赋值）。
    /// 那处存储的子表达式要在拷贝处取到同样的地址：只认常数、形参、单次定义的局部、静态字段。
    /// </summary>
    private static SemanticExpression? StorageBehindAddress(
        SemanticExpression src,
        TypeKey type,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, int>? uses)
    {
        if (src is not SemanticExpression.Local local
            || uses?.GetValueOrDefault(local.Id) != 1
            || !definitions.TryGetValue(local.Id, out var definition)
            || definition is not (SemanticExpression.Field or SemanticExpression.ArrayElement)
            || definition.Type is not TypeConstraint.ManagedValue { Type: var held }
            || !TypeKey.SameDefinition(held, type))
        {
            return null;
        }

        foreach (var node in SemanticExpressionWalk.All(definition))
        {
            switch (node)
            {
                case SemanticExpression.Local inner when !definitions.ContainsKey(inner.Id):
                case SemanticExpression.Call:
                case SemanticExpression.RuntimeIntrinsic:
                    return null;
            }
        }

        return definition;
    }

    /// <summary>
    /// 整颗拷贝的另一端是一颗值所在的位置。memcpy 的实参是地址：帧恢复出来的值类型局部、形参、字段、元素代表它自己的存储，
    /// 可寄存器上的整数 / 指针局部装的是地址本身（Spline.Break 的游标 <c>x21 = array + 32; x21 += 72</c>），
    /// 数组类型的那颗也不是：数组是引用，从对象头起搬几十字节没有意义——它是指针算术沿用了数组类型的元素地址
    /// （Ngon.Generate 的 <c>x1 = points + 32; memmove(…, x1, 72)</c> 是 <c>points[0]</c>）。这两种都交给
    /// <see cref="TryElementLocation"/> 按地址认元素。
    /// </summary>
    private static bool TryAssignableLocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression location)
    {
        location = PeelPointer(expression);
        if (location is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.Call
            or SemanticExpression.ArrayElement)
        {
            return IsValueLocation(location);
        }

        location = PeelPointer(SemanticDefinitions.Deref(expression, definitions));
        return location is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.Call
            or SemanticExpression.ArrayElement
            && IsValueLocation(location);
    }

    private static bool IsValueLocation(SemanticExpression location) =>
        !ManagedArrayType.IsArray(location.Type)
        && !(location is SemanticExpression.Local
            && location.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer);

    private static bool TryMemsetOperands(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dest,
        out SemanticExpression fill,
        out long? size,
        out EvidenceSet evidence)
    {
        dest = default!;
        fill = default!;
        size = null;
        evidence = default!;
        if (!TryMemsetCall(statement, out var call))
        {
            return false;
        }

        var arguments = CopyCallArguments(call);
        if (arguments.Length < 3)
        {
            return false;
        }

        dest = arguments[0];
        fill = SemanticDefinitions.Deref(arguments[1], definitions);
        evidence = call.Evidence;
        if (SemanticConstants.TryInt64(
                SemanticDefinitions.Deref(arguments[2], definitions),
                out var measured)
            && measured is >= 4 and <= 4096)
        {
            size = measured;
        }

        return true;
    }

    private static bool TryMemsetCall(
        SemanticStatement statement,
        out SemanticExpression.RuntimeIntrinsic call)
    {
        call = null!;
        switch (statement)
        {
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemsetName(candidate.Name):
                call = candidate;
                return true;
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemsetName(candidate.Name):
                call = candidate;
                return true;
            default:
                return false;
        }
    }

    private static bool IsMemsetName(string name) =>
        name is "call.memset" or "memset";

    private static bool TryOwnerType(
        SemanticExpression owner,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out TypeKey type)
    {
        type = default;
        var current = PeelPointer(owner);
        if (TryOwnerKey(current, lookup, context, out type))
        {
            return true;
        }

        current = PeelPointer(SemanticDefinitions.Deref(owner, definitions));
        return TryOwnerKey(current, lookup, context, out type);
    }

    private static bool TryOwnerKey(
        SemanticExpression current,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out TypeKey type)
    {
        type = default;
        if (current.Type is TypeConstraint.ManagedValue { Type: { } value } && value.Name.Length > 0)
        {
            type = value;
            return true;
        }

        if (current.Type is TypeConstraint.ManagedReference { Type: { } reference } && reference.Name.Length > 0)
        {
            type = reference;
            return true;
        }

        if (current is SemanticExpression.Call call
            && CallReturnType(call, lookup) is TypeConstraint.ManagedReference { Type: { } returnedRef }
            && returnedRef.Name.Length > 0)
        {
            type = returnedRef;
            return true;
        }

        if (current is SemanticExpression.Call valueCall
            && CallReturnType(valueCall, lookup) is TypeConstraint.ManagedValue { Type: { } returnedVal }
            && returnedVal.Name.Length > 0)
        {
            type = returnedVal;
            return true;
        }

        if (current is SemanticExpression.Field field
            && lookup.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name, context)
                is { Type: TypeConstraint.ManagedReference { Type: { } namedRef } }
            && namedRef.Name.Length > 0)
        {
            type = namedRef;
            return true;
        }

        if (current is SemanticExpression.Field valueField
            && lookup.FindInstanceFieldByName(valueField.Key.DeclaringType, valueField.Key.Name, context)
                is { Type: TypeConstraint.ManagedValue { Type: { } namedVal } }
            && namedVal.Name.Length > 0)
        {
            type = namedVal;
            return true;
        }

        return false;
    }

    private static SemanticExpression PeelPointer(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            switch (expression)
            {
                case SemanticExpression.Unary unary:
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ToPointer" or "FromPointer" or "ptr.add" or "arm64.add",
                    Arguments.Length: >= 1
                } intrinsic
                    when intrinsic.Arguments.Length < 2
                        || SemanticConstants.TryInt64(intrinsic.Arguments[1], out var offset)
                            && offset == 0:
                    expression = intrinsic.Arguments[0];
                    continue;
                default:
                    return expression;
            }
        }

        return expression;
    }

    private static List<ElementSite> FindElementAssignments(SemanticMethod method)
    {
        var found = new List<ElementSite>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign assign
                || ArrayElementOf(assign.Target) is not { } element)
            {
                continue;
            }

            found.Add(new ElementSite(element.Array, element.Index));
        }

        return found;
    }

    private static SemanticExpression.ArrayElement? ArrayElementOf(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            switch (current)
            {
                case SemanticExpression.ArrayElement element:
                    return element;
                case SemanticExpression.Field { Receiver: { } receiver }:
                    current = receiver;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private sealed record ElementSite(SemanticExpression Array, SemanticExpression Index);

    /// <summary>
    /// 值类型元素赋值已经收成 <c>arr[i] = local</c> 之后，后面那句
    /// <c>Il2CppCodeGenWriteBarrier(arr + 32 + i*stride, 0)</c> 还在。
    /// memcpy 已经不在方法里，只能按元素赋值配对。
    /// </summary>
    private static bool IsElementWriteBarrier(
        SemanticStatement statement,
        List<ElementSite> elements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        if (elements.Count == 0
            || !TryUnknownCall(statement, out var call)
            || call.Arguments.Length < 2
            || !IsBarrierNull(call.Arguments[1])
            || !ArrayAddressing.TrySlot(
                call.Arguments[0],
                0,
                definitions,
                lookup,
                context,
                out var array,
                out _,
                out var fieldOffset,
                out var element,
                cursors)
            || fieldOffset != 0
            || element is not TypeConstraint.ManagedValue)
        {
            return false;
        }

        // 写屏障紧跟整段元素赋值。目的址经常是内部游标减回元素头，下标表达式
        // 对不上逻辑 i；同一数组上已经有值类型元素赋值就够了。
        return elements.Any(site => SameValue(site.Array, array, definitions));
    }

    private static bool IsCopyWriteBarrier(
        SemanticStatement statement,
        List<CopySite> copies,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments.Length: >= 2
                } call
            })
        {
            return false;
        }

        // sincosf / 其它带浮点实参的调用不是写屏障。第二实参是 Unknown
        // 也不算 0：值类型槽上的 out 指针经常还没定型。
        if (HasFloatArgument(call, definitions) || !IsBarrierNull(call.Arguments[1]))
        {
            return false;
        }

        var dest = call.Arguments[0];
        return copies.Any(copy => SamePointer(dest, copy, definitions))
            || SlotOf(dest, definitions, copies) is not null;
    }

    private static bool HasFloatArgument(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        call.Arguments.Any(argument =>
            SemanticDefinitions.Deref(argument, definitions).Type is TypeConstraint.Float);

    private static bool SamePointer(
        SemanticExpression address,
        CopySite copy,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 就是认出这一处的那个目的地址：下标可能是按字节游标配上的（`dst = arr + cursor + 32`，cursor 每轮 += 元素宽、与 i 同步，
        // 要元素宽和游标表才认得出），这里不带布局再认一次就对不上，FindCopies 认出来的拷贝永远改写不了
        // （SplineComputer.GetPoints 的 72 字节 memcpy）。
        if (copy.Destination is { } recognized && SemanticDefinitions.StructurallyEqual(address, recognized))
        {
            return true;
        }

        if (!ArrayAddressing.TrySlot(
                address,
                0,
                definitions,
                lookup: null,
                context: null,
                out var array,
                out var index,
                out var fieldOffset,
                out _)
            || fieldOffset != 0)
        {
            return false;
        }

        return SameValue(array, copy.Array, definitions)
            && SameValue(index, copy.Index, definitions);
    }

    private static CopySite? SlotOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<CopySite> copies)
    {
        if (!TrySlotLocal(expression, definitions, out var local, out _))
        {
            return null;
        }

        return copies.FirstOrDefault(copy => copy.SlotId == local.Id);
    }

    private static bool SameValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = SemanticDefinitions.Deref(left, definitions);
        right = SemanticDefinitions.Deref(right, definitions);
        return left is SemanticExpression.Local a
            && right is SemanticExpression.Local b
                ? a.Id == b.Id
                : left.Equals(right);
    }

    private static bool IsZeroLike(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U or 0f or 0d }
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
        || expression is SemanticExpression.Unknown;

    /// <summary>
    /// <c>Il2CppCodeGenWriteBarrier</c> 的 value 是空指针。Unknown / 栈地址
    /// 不是 0，不能当成屏障实参。
    /// </summary>
    private static bool IsBarrierNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U };
}
