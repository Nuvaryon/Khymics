using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FirstFieldProjectionFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 一颗小结构体装在一枚寄存器里（8 字节的 <c>{ enum SymbolType; float TargetXRotation; }</c> 就是一条 <c>ldr x8</c>），
/// 编译器拿同一枚寄存器既当整颗结构体（写进捕获字段），又当它的第一个字段（<c>CurrentSymbol = x8</c> 取低 32 位）。
/// 语义层把寄存器定成结构体之后，后一种用法就成了「把结构体赋给枚举字段」。按值类型的布局把它改成 <c>x8.SymbolType</c>：
/// 目标类型与结构体 0 号字段同型时才改。
///
/// 反过来：非 HFA 大结构体（<c>Matrix4x4</c> 64 字节、16 个 float，AAPCS64 走内存聚合）的
/// 基址就是 0 号字段的地址。clang 把 <c>&amp;m</c> 定成 <c>m.m00</c> 之后，
/// <c>FromPointer&lt;T&gt;(m.m00)</c> / <c>store.unknown(m.m30, v, 12)</c> 都是同一颗结构体。
/// 标量字段不能当指针，唯一说得通的基址是接收者；0 号字段与整颗结构体同址。
/// 不绑字段名、类型名或 Unity 版本。
/// </summary>
public static class FirstFieldProjectionFolding
{
    public static FirstFieldProjectionFoldingResult Apply(SemanticMethod method, IValueTypePartLookup? parts)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (parts is null)
        {
            return new FirstFieldProjectionFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        // 仍有高 lane（lane != 0 或非常数 lane）`load.compound_part(local, lane)` 读取的局部绝不能在赋值点投影到首字段：
        // 否则 `x7 = vector2` 提前裁成 `x7 = vector2.x` 会永久丢失 lane 1。
        var laneActiveLocals = CollectHighLaneLocals(method);
        // 已经按非值类型标量定型/赋值的局部（如 `x0#695:i32 = tuple.Item1`）：若后续使用点仍携带着降层残留的旧结构体类型
        // `x0#695:val ValueTuple`2`，ProjectStructOperands 绝不可对它二次投影成 `.Item1.Item1`，而应把使用点改回其真实标量类型。
        var scalarDefinedLocals = CollectScalarDefinedLocals(method);
        // 分两趟，彻底消除块排列顺序对双投影的影响：
        // 第 1 趟先完成所有赋值右值/返回值的首字段投影，并把已经投影成标量的局部登记进 scalarDefinedLocals；
        // 第 2 趟再改写二元运算与调用实参，使块序靠前的旧类型局部使用点总能看到其真实标量定义，绝不发生 `.Item1.Item1` 双重投影。
        var folded = 0;
        var pass1Blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: var stored, Value: var reference } referenceStore
                    && ReferenceStoreTarget(stored, reference, parts, context) is { } field)
                {
                    statements[index] = referenceStore with { Target = field };
                    changed = true;
                    folded++;
                    continue;
                }

                if (statements[index] is SemanticStatement.Assign { Target: var target, Value: var value } assign
                    && (Lift(value, target.Type, parts, context)
                        ?? (target is SemanticExpression.Local targetLocal && laneActiveLocals.Contains(targetLocal.Id)
                            ? null
                            : Project(value, target.Type, parts, context))) is { } projected)
                {
                    statements[index] = assign with { Value = projected };
                    if (target is SemanticExpression.Local assignedLocal && projected.Type is not TypeConstraint.ManagedValue)
                    {
                        scalarDefinedLocals[assignedLocal.Id] = projected.Type;
                    }

                    changed = true;
                    folded++;
                    continue;
                }

                if (statements[index] is SemanticStatement.Return { Value: { } returned } ret
                    && Lift(returned, method.ReturnType, parts, context) is { } liftedReturn)
                {
                    statements[index] = ret with { Value = liftedReturn };
                    changed = true;
                    folded++;
                }
            }

            if (changed)
            {
                pass1Blocks[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (pass1Blocks.Count > 0)
        {
            method = SemanticReachability.KeepReachable(method, pass1Blocks);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var calls = 0;
                var mapped = SemanticExpressionMap.Map(
                    statements[index],
                    expression => ProjectStructOperands(
                        ProjectLaneArguments(
                            DistributeFieldOverLanes(LiftCallArguments(expression, parts, context, ref calls), ref calls),
                            parts,
                            context,
                            ref calls),
                        parts,
                        context,
                        scalarDefinedLocals,
                        ref calls));
                if (calls > 0)
                {
                    statements[index] = mapped;
                    changed = true;
                    folded += calls;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count > 0)
        {
            method = SemanticReachability.KeepReachable(method, rewritten);
        }

        method = ProjectPointerBases(method, parts, context, ref folded);
        if (parts is IInstanceFieldLookup fields)
        {
            method = RetargetMistypedStructHeads(method, parts, fields, context, ref folded);
        }

        return folded == 0
            ? new FirstFieldProjectionFoldingResult(method, 0)
            : new FirstFieldProjectionFoldingResult(method, folded);
    }

    private static Dictionary<int, TypeConstraint> CollectScalarDefinedLocals(SemanticMethod method)
    {
        var result = new Dictionary<int, TypeConstraint>();
        var conflicted = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (target.Type is TypeConstraint.ManagedValue or TypeConstraint.Unknown
                || value.Type is TypeConstraint.ManagedValue)
            {
                conflicted.Add(target.Id);
                result.Remove(target.Id);
                continue;
            }

            if (conflicted.Contains(target.Id))
            {
                continue;
            }

            if (result.TryGetValue(target.Id, out var existing))
            {
                if (!TypeConstraintShape.Same(existing, target.Type))
                {
                    conflicted.Add(target.Id);
                    result.Remove(target.Id);
                }
            }
            else
            {
                result[target.Id] = target.Type;
            }
        }

        return result;
    }

    private static HashSet<int> CollectHighLaneLocals(SemanticMethod method)
    {
        var active = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local local, var lane]
                    }
                    && (!SemanticConstants.TryInt64(lane, out var index) || index != 0))
                {
                    active.Add(local.Id);
                }
            }
        }

        return active;
    }

    /// <summary>
    /// 只把「结构体局部其实是偏移 0 的引用」这条收掉。
    /// 要赶在字段拷贝代入之前，否则局部被换成 <c>this.struct</c> 后就和真正的字段写分不开。
    /// </summary>
    public static FirstFieldProjectionFoldingResult ApplyMistypedStructHeads(
        SemanticMethod method,
        IValueTypePartLookup? parts,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (parts is null || fields is null)
        {
            return new FirstFieldProjectionFoldingResult(method, 0);
        }

        var folded = 0;
        var rewritten = RetargetMistypedStructHeads(
            method,
            parts,
            fields,
            method.Method.DeclaringType,
            ref folded);
        return new FirstFieldProjectionFoldingResult(rewritten, folded);
    }

    /// <summary>
    /// 只跑「整颗值交给了它首字段类型的按值形参」这一条（见 <see cref="ProjectValueArgument"/>）：调用的签名是后来才按接收者的闭合实例
    /// 代换出来的（<see cref="GenericReceiverSignatureTyping"/>），整趟折叠那时已经过去了。
    /// </summary>
    public static FirstFieldProjectionFoldingResult ApplyValueArguments(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null)
        {
            return new FirstFieldProjectionFoldingResult(method, 0);
        }

        var folded = 0;
        var context = method.Method.DeclaringType;
        var projected = SemanticExpressionMap.Map(method, expression => ProjectValueArguments(expression, fields, context, ref folded));
        return new FirstFieldProjectionFoldingResult(folded == 0 ? method : projected, folded);
    }

    /// <summary>只跑"结构体当基址"这一条（见 <see cref="ProjectPointerBases"/>），供字段 / 数组折叠之前先摆平基址。</summary>
    public static FirstFieldProjectionFoldingResult ApplyPointerBases(SemanticMethod method, IValueTypePartLookup? parts)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (parts is null)
        {
            return new FirstFieldProjectionFoldingResult(method, 0);
        }

        var folded = 0;
        var projected = ProjectPointerBases(method, parts, method.Method.DeclaringType, ref folded);
        return new FirstFieldProjectionFoldingResult(projected, folded);
    }

    /// <summary>
    /// 只跑「把同型多字段值类型的 0 号字段赋回整颗同型值」（见 <see cref="Lift"/>）：
    /// 晚趟 <see cref="StackValueTypeCtorFolding"/> 之后才露出 <c>t = new S(…); v = t.f0; v.f2 = t.f2</c>，补抬一次让整值拷贝折叠收尾。
    /// </summary>
    public static FirstFieldProjectionFoldingResult ApplyValueLifts(SemanticMethod method, IValueTypePartLookup? parts)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (parts is null)
        {
            return new FirstFieldProjectionFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: var target, Value: var value } assign
                    && Lift(value, target.Type, parts, context) is { } lifted)
                {
                    statements[index] = assign with { Value = lifted };
                    changed = true;
                    folded++;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new FirstFieldProjectionFoldingResult(method, 0)
            : new FirstFieldProjectionFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 结构体值被当成访存基址（<c>load.unknown(S, off)</c> / <c>S[i]</c> / <c>store.unknown(v, S, off)</c>）：
    /// 寄存器里装的只能是指针，一颗结构体当基址唯一说得通的含义是它 0 号字段那个引用
    /// （<c>struct Artifacts { ArtifactInfo[] artifact; }</c>：<c>arr[0].artifact.Length</c> 编出来就是
    /// <c>ldr x8, [arr+32]; ldr w9, [x8, #24]</c>，语义层把 x8 定成整颗 <c>Artifacts</c>）。
    /// 只在 0 号字段是托管引用时改；单字段包装结构体在这里同样成立——基址位置上没有 op_Implicit 一说。
    /// </summary>
    private static SemanticMethod ProjectPointerBases(
        SemanticMethod method,
        IValueTypePartLookup parts,
        TypeKey context,
        ref int folded)
    {
        var count = 0;
        var cache = new Dictionary<TypeKey, InstanceFieldBinding?>();
        // 帧槽：`assign slot = Default()` 声明出来的局部，寄存器里装的是它的**地址**——
        // 当基址时说的是"结构体自己的存储"，不是 0 号字段那个引用。只有值真的被读进寄存器
        // （定义是一次读 / 调用 / 运算）时，8 字节的 `struct S { T[] f; }` 才与它的 0 号字段同一位型。
        // 判据只看 IR 形状，与字段名、类型名、Unity 版本无关。
        var storage = StorageLocals(method);
        InstanceFieldBinding? ReferenceFirstField(TypeConstraint type)
        {
            if (type is not TypeConstraint.ManagedValue { Type: { } owner })
            {
                return null;
            }

            if (!cache.TryGetValue(owner, out var first))
            {
                first = parts.FindInstanceFieldByLayoutIndex(owner, 0, context);
                if (first is not { Type: TypeConstraint.ManagedReference })
                {
                    first = null;
                }

                cache[owner] = first;
            }

            return first;
        }

        // 只有装得进一枚寄存器的值类型，位型才等于它的 0 号引用字段。
        // 更大的结构体当基址时，寄存器里是这块内存的地址，不是第一个字段的值。
        bool FitsInOneRegister(TypeConstraint type)
        {
            if (type is not TypeConstraint.ManagedValue { Type: { } owner }
                || parts is not IInstanceFieldLookup fields
                || fields.UnboxedInstanceSize(owner, context) is not int size)
            {
                return true;
            }

            return size <= 8;
        }

        bool TryBase(SemanticExpression expression, out SemanticExpression projected)
        {
            projected = expression;
            if (expression is SemanticExpression.Constant
                || expression is SemanticExpression.Local slot && storage.Contains(slot.Id)
                || !FitsInOneRegister(expression.Type)
                || ReferenceFirstField(expression.Type) is not { } first)
            {
                return false;
            }

            count++;
            projected = new SemanticExpression.Field(first.Key, expression, false, first.Type, expression.Evidence);
            return true;
        }

        bool TryPointerBase(SemanticExpression expression, out SemanticExpression projected)
        {
            if (TryLiftFieldBase(expression, parts, context, out projected))
            {
                count++;
                return true;
            }

            return TryBase(expression, out projected);
        }

        bool TryLoadPointerBase(SemanticExpression expression, long? offset, out SemanticExpression projected)
        {
            if (TryPointerBase(expression, out projected))
            {
                return true;
            }

            // 大于 8 字节的值类型（如 PolygonSolution { List<...> polygons @0; float frustumHeight @8 }）在偏移 >= sizeof(S) 处
            // 被直接解引用（load.unknown(m_Cache.leftCandidate, 24)）：结构体自身绝不可能在 sizeof(S) 之外有字段，
            // 若其偏移 0 字段为托管引用 R 且 R 在该偏移处存在合法字段（如 List._size @24），则寄存器装的必是偏移 0 的引用字段。
            if (offset is >= 0 and var disp
                && expression is not SemanticExpression.Constant
                && !(expression is SemanticExpression.Local slot && storage.Contains(slot.Id))
                && expression.Type is TypeConstraint.ManagedValue { Type: { } owner }
                && parts is IInstanceFieldLookup fields
                && fields.UnboxedInstanceSize(owner, context) is int size
                && size > 8
                && disp >= size
                && ReferenceFirstField(expression.Type) is { Type: TypeConstraint.ManagedReference { Type: { } referent } } first
                && InstanceOffsetFields.Resolve(referent, disp, expression, fields, context, expression.Evidence) is not null)
            {
                count++;
                projected = new SemanticExpression.Field(first.Key, expression, false, first.Type, expression.Evidence);
                return true;
            }

            return false;
        }

        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var mapped = SemanticExpressionMap.Map(statement, expression =>
                {
                    switch (expression)
                    {
                        case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis, ..] } load
                            when load.Arguments.Length <= 2
                                && (load.Arguments.Length == 1 || IsConstant(load.Arguments[1])):
                        {
                            var loadOff = load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var parsedOff)
                                ? parsedOff
                                : 0L;
                            // 浮点字段基址若非偏移 0（如 `load.unknown(cachedMovementData.InputHorizontal, 56)`），抬到外层结构体时必须把字段自身偏移加进位移，
                            // 维持精确地址等价（防止静默错偏到前一个字段）。
                            if (TryLiftFieldBaseWithOffset(basis, parts, context, out var liftedOwner, out var fieldShift))
                            {
                                count++;
                                var totalOff = loadOff + fieldShift;
                                return load with
                                {
                                    Arguments = totalOff == 0 && load.Arguments.Length == 1
                                        ? [liftedOwner]
                                        : [liftedOwner, new SemanticExpression.Constant(totalOff, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)]
                                };
                            }

                            if (TryLoadPointerBase(basis, loadOff, out var loadBase))
                            {
                                return load with { Arguments = load.Arguments.SetItem(0, loadBase) };
                            }

                            return expression;
                        }
                        case SemanticExpression.ArrayElement element when TryPointerBase(element.Array, out var array):
                            return element with { Array = array };
                        // 地址算术里的结构体操作数（`arm64.add(idx << 3, S)` / `S + off`）：数组元素地址 = 0 号字段那个引用 + 位移。
                        case SemanticExpression.RuntimeIntrinsic { Name: "arm64.add" or "ptr.add", Arguments.Length: >= 2 } arithmetic:
                        {
                            var arguments = arithmetic.Arguments;
                            for (var index = 0; index < 2; index++)
                            {
                                if (TryPointerBase(arguments[index], out var operand))
                                {
                                    arguments = arguments.SetItem(index, operand);
                                }
                            }

                            return arguments == arithmetic.Arguments
                                ? expression
                                : arithmetic with { Arguments = arguments };
                        }

                        case SemanticExpression.Binary { Operator: "+" } sum:
                        {
                            var left = TryPointerBase(sum.Left, out var projectedLeft) ? projectedLeft : sum.Left;
                            var right = TryPointerBase(sum.Right, out var projectedRight) ? projectedRight : sum.Right;
                            return ReferenceEquals(left, sum.Left) && ReferenceEquals(right, sum.Right)
                                ? expression
                                : sum with { Left = left, Right = right };
                        }

                        default:
                            return expression;
                    }
                });
                if (mapped is SemanticStatement.StoreIntrinsic store
                    && TryStoreDestinationIndex(store, out var destIndex))
                {
                    if (destIndex + 1 < store.Arguments.Length
                        && SemanticConstants.TryInt64(store.Arguments[destIndex + 1], out var storeOff)
                        && TryLiftFieldBaseWithOffset(store.Arguments[destIndex], parts, context, out var liftedStoreOwner, out var storeFieldShift))
                    {
                        count++;
                        mapped = store with
                        {
                            Arguments = store.Arguments
                                .SetItem(destIndex, liftedStoreOwner)
                                .SetItem(destIndex + 1, new SemanticExpression.Constant(storeOff + storeFieldShift, store.Arguments[destIndex + 1].Type, store.Arguments[destIndex + 1].Evidence))
                        };
                    }
                    else if (TryPointerBase(store.Arguments[destIndex], out var storeBase))
                    {
                        mapped = store with { Arguments = store.Arguments.SetItem(destIndex, storeBase) };
                    }
                }

                statements.Add(mapped);
            }

            rebuilt.AddBlock(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
        }

        if (count == 0)
        {
            return method;
        }

        rebuilt.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        folded += count;
        return rebuilt;
    }

    /// <summary>
    /// 定义全是 <c>Default</c> / <c>Uninitialized</c> 的局部：声明出来的存储（帧槽、值类型局部），
    /// 每次赋值都只是"这里是一块 T"。寄存器里装的是它的地址，不是 T 的内容。
    /// </summary>
    private static HashSet<int> StorageLocals(SemanticMethod method)
    {
        var storage = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                })
            {
                continue;
            }

            if (value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
            {
                storage.Add(target.Id);
            }
            else
            {
                storage.Remove(target.Id);
            }
        }

        return storage;
    }

    /// <summary>
    /// 内嵌结构体的地址被当成了整颗值，但寄存器里实际是偏移 0 的引用
    /// （<c>ldr x0, [h5Config]</c> 读的是 <c>Urls</c>，不是结构体本身）。
    /// 证据是：这个局部被拿去调那个引用类型的方法，或者和 null 比较。
    /// 已经按结构体对上的字段（<c>_items</c> 被收成 <c>TodayNoIvTimes</c>）按引用类型的同一位移改回去。
    /// 直接写在 <c>this.struct.field</c> 上的访问不动——那才是结构体自己的字段。
    /// 2020–6000 的值类型都内嵌，首字段偏移是 0。
    /// </summary>
    private static SemanticMethod RetargetMistypedStructHeads(
        SemanticMethod method,
        IValueTypePartLookup parts,
        IInstanceFieldLookup fields,
        TypeKey context,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var heads = new Dictionary<int, HeadUse>();
        var roots = new List<(SemanticExpression Root, HeadUse Use)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Call { Receiver: { } receiver, Method: { } called }
                        when called.DeclaringType is { } declared:
                        NoteHead(receiver, declared, parts, definitions, heads, roots);
                        break;
                    case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                        when NullSide(compare.Left, compare.Right) is { } compared:
                        NoteHead(compared, required: null, parts, definitions, heads, roots);
                        break;
                }
            }
        }

        // 字段读的结果被当指针用（数组 Length、元素地址）时，它是引用类型上的字段，
        // 不是结构体里同位移的 int。真实的 `field = 整数` 不是这种读。
        var pointerReads = PointerReadLocals(method);

        if (heads.Count == 0 && roots.Count == 0 && pointerReads.Count == 0)
        {
            return method;
        }

        var offsets = new Dictionary<(TypeKey Type, string Name), long?>();
        var count = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            switch (expression)
            {
                // 寄存器里才可能「其实是偏移 0 的引用」；恢复出来的帧变量就是这颗结构体的存储，读它的字段就是读那个字段
                // （g1 GameTimeManager：`t.Event?.Invoke()` 之外的 `t.EventId` 曾按 UnityEvent 的同一位移改成 `t.Event.m_Calls`）。
                case SemanticExpression.Field field
                    when field.Receiver is SemanticExpression.Local { PreferredName: not null } local
                        && heads.TryGetValue(local.Id, out var head)
                        && TypeKey.SameDefinition(field.Key.DeclaringType, head.Struct)
                        && OffsetOf(head.Struct, field.Key.Name, fields, context, offsets) is { } offset
                        && fields.FindInstanceField(head.Referent, offset, context) is { } rebound:
                    count++;
                    return new SemanticExpression.Field(
                        rebound.Key,
                        new SemanticExpression.Field(
                            head.Head.Key,
                            local,
                            false,
                            head.Head.Type,
                            field.Evidence),
                        false,
                        rebound.Type,
                        field.Evidence);
                case SemanticExpression.Call call
                    when call.Receiver is { } receiver
                        && call.Method?.DeclaringType is { } declared
                        && HeadOf(receiver, declared, parts, definitions, heads, roots) is { } calledHead:
                    count++;
                    return call with
                    {
                        Receiver = new SemanticExpression.Field(
                            calledHead.Head.Key,
                            receiver,
                            false,
                            calledHead.Head.Type,
                            call.Evidence)
                    };
                // 恢复出来的帧变量（PreferredName == null）是真实结构体存储，绝非「寄存器里装着 0 号引用」；
                // 且在缺乏 heads/roots 证据时，仅当按结构体解出的字段本身不是托管引用（例如 int 却被拿去当指针解引用）才存在类型矛盾。
                case SemanticExpression.Field field
                    when field.Receiver is { } fieldReceiver
                        && fieldReceiver is not SemanticExpression.Local { PreferredName: null }
                        && field.Type is not TypeConstraint.ManagedReference
                        && CouldHoldPointer(field.Type, fields, context)
                        && PointerReadSource(field, pointerReads, definitions)
                        && HeadOf(fieldReceiver, required: null, parts, definitions, heads, roots) is { } readHead
                        && TypeKey.SameDefinition(field.Key.DeclaringType, readHead.Struct)
                        && OffsetOf(readHead.Struct, field.Key.Name, fields, context, offsets) is { } readOffset
                        && fields.FindInstanceField(readHead.Referent, readOffset, context) is { Type: TypeConstraint.ManagedReference } readRebound:
                    count++;
                    return new SemanticExpression.Field(
                        readRebound.Key,
                        new SemanticExpression.Field(
                            readHead.Head.Key,
                            fieldReceiver,
                            false,
                            readHead.Head.Type,
                            field.Evidence),
                        false,
                        readRebound.Type,
                        field.Evidence);
                default:
                    return expression;
            }
        });

        if (count == 0)
        {
            return method;
        }

        folded += count;
        return rewritten;
    }

    /// <summary>
    /// 按结构体对上的那个字段本身装得下一枚指针：浮点、超过 8 字节的值类型（Vector3 走三个 s 寄存器）读出来不可能是地址，
    /// 当实参交出去也只是按值传（g1 SellableItemObject 的 <c>localScale = _currentUpgradeLevelData.VisualItemPrefabScale</c>
    /// 曾按 0 号引用字段的同一位移改成 <c>UpgradeVisualItemPrefabReference.m_SubObjectType</c>）。
    /// </summary>
    private static bool CouldHoldPointer(TypeConstraint type, IInstanceFieldLookup fields, TypeKey context) =>
        type switch
        {
            TypeConstraint.Float => false,
            TypeConstraint.ManagedValue { Type: { } value } => fields.UnboxedInstanceSize(value, context) is not > 8,
            _ => true
        };

    private readonly record struct HeadUse(TypeKey Struct, InstanceFieldBinding Head, TypeKey Referent);

    private static void NoteHead(
        SemanticExpression receiver,
        TypeKey? required,
        IValueTypePartLookup parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, HeadUse> heads,
        List<(SemanticExpression Root, HeadUse Use)> roots)
    {
        if (HeadOf(receiver, required, parts, definitions, heads, roots) is not { } use)
        {
            return;
        }

        if (receiver is SemanticExpression.Local local)
        {
            heads[local.Id] = use;
        }

        var root = SemanticDefinitions.Deref(receiver, definitions);
        if (root is SemanticExpression.Field)
        {
            roots.Add((root, use));
        }

        foreach (var (id, value) in definitions)
        {
            if (heads.ContainsKey(id))
            {
                continue;
            }

            if (SameStructRoot(value, root is SemanticExpression.Field ? root : receiver))
            {
                heads[id] = use;
            }
        }
    }

    private static HeadUse? HeadOf(
        SemanticExpression receiver,
        TypeKey? required,
        IValueTypePartLookup parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, HeadUse> heads,
        IReadOnlyList<(SemanticExpression Root, HeadUse Use)> roots)
    {
        var current = SemanticDefinitions.Deref(receiver, definitions);
        // 源定义本身已经是该结构体的 0 号引用字段值（例如值类型显示类标量替换后 `x21:val <>c__DisplayClass = builder:ref AndroidJavaObject`）：
        // 局部里装的本来就是那个引用，不再额外套一层 `.builder`。必须在查 heads 之前判定，避免沿用旧缓存。
        if (current.Type is TypeConstraint.ManagedReference { Type: { } currentRef }
            && receiver.Type is TypeConstraint.ManagedValue { Type: { } rawStruct }
            && parts.FindInstanceFieldByLayoutIndex(rawStruct, 0) is { Type: TypeConstraint.ManagedReference { Type: { } rawHeadRef } }
            && TypeKey.SameDefinition(currentRef, rawHeadRef))
        {
            return null;
        }

        if (receiver is SemanticExpression.Local local && heads.TryGetValue(local.Id, out var known))
        {
            if (required is { } knownRequired && !TypeKey.SameDefinition(knownRequired, known.Referent))
            {
                return null;
            }

            return known;
        }

        var typed = current.Type is TypeConstraint.ManagedValue ? current : receiver;
        if (typed.Type is not TypeConstraint.ManagedValue { Type: { } structType }
            || parts.FindInstanceFieldByLayoutIndex(structType, 0) is not { } head
            || head.Type is not TypeConstraint.ManagedReference { Type: { } referent })
        {
            return null;
        }

        if (required is { } declared && !TypeKey.SameDefinition(declared, referent))
        {
            return null;
        }

        foreach (var (root, use) in roots)
        {
            if (SameStructRoot(current, root) || SameStructRoot(receiver, root))
            {
                return use;
            }
        }

        return new HeadUse(structType, head, referent);
    }

    private static bool SameStructRoot(SemanticExpression left, SemanticExpression right)
    {
        if (left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField)
        {
            return leftField.Key == rightField.Key
                && (leftField.Receiver is null
                    ? rightField.Receiver is null
                    : rightField.Receiver is not null
                        && SameStructRoot(leftField.Receiver, rightField.Receiver));
        }

        if (left is SemanticExpression.Local leftLocal
            && right is SemanticExpression.Local rightLocal)
        {
            return leftLocal.Id == rightLocal.Id;
        }

        return left is SemanticExpression.Parameter leftParameter
            && right is SemanticExpression.Parameter rightParameter
            && leftParameter.Index == rightParameter.Index;
    }

    private static HashSet<int> PointerReadLocals(SemanticMethod method)
    {
        var ids = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local local, ..] }:
                    ids.Add(local.Id);
                    break;
                case SemanticExpression.Binary { Operator: "+" or "add" or "<<" } binary:
                    NoteLocal(binary.Left, ids);
                    NoteLocal(binary.Right, ids);
                    break;
                case SemanticExpression.Call { Arguments: var arguments }:
                    foreach (var argument in arguments)
                    {
                        NoteLocal(argument, ids);
                    }

                    break;
            }
        }

        return ids;
    }

    private static void NoteLocal(SemanticExpression expression, HashSet<int> ids)
    {
        // w 寄存器装不下指针（`ldp w23, w29, [sp, #0x18]` 读两个 int，再当实参传）。
        if (expression is SemanticExpression.Local { Type: not TypeConstraint.Integer { Width: < 64 } } local)
        {
            ids.Add(local.Id);
        }
    }

    private static bool PointerReadSource(
        SemanticExpression.Field field,
        HashSet<int> pointerReads,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var (id, value) in definitions)
        {
            if (!pointerReads.Contains(id))
            {
                continue;
            }

            if (value is SemanticExpression.Field read
                && read.Key == field.Key
                && SameStructRoot(read.Receiver ?? read, field.Receiver ?? field))
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? NullSide(SemanticExpression left, SemanticExpression right)
    {
        if (IsNullConstant(right))
        {
            return left;
        }

        return IsNullConstant(left) ? right : null;
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL };

    private static long? OffsetOf(
        TypeKey owner,
        string name,
        IInstanceFieldLookup fields,
        TypeKey context,
        Dictionary<(TypeKey Type, string Name), long?> cache)
    {
        var key = (owner, name);
        if (cache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var limit = fields.UnboxedInstanceSize(owner, context) ?? 256;
        long? found = null;
        for (long offset = 0; offset <= limit; offset++)
        {
            if (fields.FindInstanceField(owner, offset, context) is { } field
                && field.Key.Name == name
                && TypeKey.SameDefinition(field.Key.DeclaringType, owner))
            {
                found = offset;
                break;
            }
        }

        cache[key] = found;
        return found;
    }

    private static bool IsConstant(SemanticExpression expression) => expression is SemanticExpression.Constant;

    /// <summary>
    /// <c>store.unknown(v, dest, off)</c> / <c>store.compound(v, leftover, dest, off)</c>
    /// 的目的址下标。值那一槽不能抬：<c>store.compound(m.m00, …)</c> 的 m00 是被写入的标量。
    /// </summary>
    private static bool TryStoreDestinationIndex(
        SemanticStatement.StoreIntrinsic store,
        out int index)
    {
        index = -1;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", >= 2):
                index = 1;
                return true;
            case ("store.compound", 4):
                index = 2;
                return true;
            case ("store.compound", 3) when IsConstant(store.Arguments[2]) && !IsConstant(store.Arguments[1]):
                index = 1;
                return true;
            case ("store.compound", 3):
                index = 2;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 标量 0 号字段被当成整颗值类型的裸访存基址：只有确实位于偏移 0 时，字段地址才与外层结构体同址（AAPCS64 内存聚合、HFA 都成立）。
    /// 非 0 偏移的字段（如 <c>cachedMovementData.InputHorizontal</c> 在 +12）绝不能无位移地直接抬成外层结构体。
    /// </summary>
    private static bool TryLiftFieldBase(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        out SemanticExpression projected)
    {
        projected = expression;
        if (expression is not SemanticExpression.Field { Receiver: { } receiver, IsStatic: false } field
            || receiver.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || !TypeKey.SameDefinition(field.Key.DeclaringType, owner))
        {
            return false;
        }

        // 只抬偏移 0 的浮点字段：矩阵 / Vector 的分量不能当指针。整数 / 枚举 0 号字段
        // 经常是 Settings.preset 这类，和 memcpy 整颗结构体同址，抬上去会拆掉
        // 已经收成的整值拷贝。
        if (field.Type is TypeConstraint.Float && IsFirstInstanceField(field, owner, parts, context))
        {
            projected = receiver;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 带位移访存的标量浮点字段基址（<c>load.unknown(s.f, disp)</c>）：无论 <c>f</c> 是否为 0 号字段，只要查得出它在结构体 <c>S</c> 中的
    /// 精确字节偏移 <c>fieldOffset</c>，<c>&amp;s.f + disp == &amp;s + (fieldOffset + disp)</c> 恒成立。
    /// </summary>
    private static bool TryLiftFieldBaseWithOffset(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        out SemanticExpression projected,
        out long fieldOffset)
    {
        projected = expression;
        fieldOffset = 0;
        if (expression is not SemanticExpression.Field { Receiver: { } receiver, IsStatic: false, Type: TypeConstraint.Float } field
            || receiver.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || !TypeKey.SameDefinition(field.Key.DeclaringType, owner))
        {
            return false;
        }

        if (IsFirstInstanceField(field, owner, parts, context))
        {
            projected = receiver;
            fieldOffset = 0;
            return true;
        }

        // 值类型字段的未装箱字节偏移：IInstanceFieldLookup.InstanceFieldOffset 仅应答引用类型（含对象头），
        // 对值类型须按 UnboxedInstanceSize 与 FindInstanceField 正查未装箱布局，确保 &s.f + disp == &s + (offset + disp)。
        if (parts is IInstanceFieldLookup lookup
            && ValueFieldOffset(owner, field.Key, lookup, context) is > 0 and var offset)
        {
            projected = receiver;
            fieldOffset = offset;
            return true;
        }

        return false;
    }

    private static long? ValueFieldOffset(
        TypeKey owner,
        FieldKey field,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.UnboxedInstanceSize(owner, context) is not { } size || size <= 0)
        {
            return null;
        }

        for (long offset = 0; offset < size; offset++)
        {
            if (lookup.FindInstanceField(owner, offset, context) is { } found && found.Key == field)
            {
                return offset;
            }
        }

        return null;
    }

    /// <summary>
    /// 写侧：引用类型的值写进按元数据声明成值类型的存储（静态 / 实例字段），写下去的那 8 个字节只能是这颗结构体位移 0 处的引用字段——
    /// 引用的位只能是引用字段的位（ECMA-335 II.10.7：引用字段不与非引用字段重叠），结构体其余的字节这次写碰不到。
    /// cd MMAchievementUnlockedEvent.Trigger：静态字段 e 是只有 Achievement 一个字段的结构体，<c>e.Achievement = newAchievement</c>
    /// 写在 static_fields + e 的位移、宽 8，以前成了整颗赋值 <c>e = (MMAchievementUnlockedEvent)((object)newAchievement)</c>（编得过、运行时拆箱必抛）。
    /// 多字段的同理（UniTask 的 source 在 0：只写 source、token 不动）。位移 0 的字段本身又是值类型时往里钻；接不住这个值（不可赋值）时不改。
    /// 局部的类型是推出来的（可能本身就定错了），不在这里改。
    /// </summary>
    private static SemanticExpression? ReferenceStoreTarget(
        SemanticExpression target,
        SemanticExpression value,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (target is not SemanticExpression.Field
            || target.Type is not TypeConstraint.ManagedValue
            || value.Type is not TypeConstraint.ManagedReference { Type: { } stored }
            || parts is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        var current = target;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } owner }
                || lookup.IsValueType(owner, context) != true
                || lookup.CompleteUnboxedInstanceFields(owner, context) is not { Count: > 0 } fields
                || fields.Where(item => item.Offset == 0).Select(item => item.Field).FirstOrDefault() is not { } first)
            {
                return null;
            }

            current = new SemanticExpression.Field(first.Key, current, false, first.Type, target.Evidence);
            switch (first.Type)
            {
                case TypeConstraint.ManagedReference { Type: { } declared }:
                    return TypeKey.SameDefinition(declared, stored) || lookup.IsAssignableTo(stored, declared, context) == true
                        ? current
                        : null;
                case TypeConstraint.ManagedValue:
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static bool IsFirstInstanceField(
        SemanticExpression.Field field,
        TypeKey owner,
        IValueTypePartLookup parts,
        TypeKey context) =>
        parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is { } first
        && first.Key.Name == field.Key.Name
        && TypeKey.SameDefinition(first.Key.DeclaringType, field.Key.DeclaringType);

    /// <summary>
    /// <c>T t = s.field0</c> / <c>return s.field0</c> 且 field0 与 T 同址：写成 <c>s</c>。
    /// 寄存器装的是整颗结构体，SSA 把它定成了 0 号字段。
    /// </summary>
    private static SemanticExpression LiftCallArguments(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call { Arguments.Length: > 0 } call
            || call.ParameterTypes.IsDefaultOrEmpty)
        {
            return expression;
        }

        var arguments = call.Arguments;
        var changed = false;
        for (var index = 0; index < arguments.Length && index < call.ParameterTypes.Length; index++)
        {
            var lifted = Lift(arguments[index], call.ParameterTypes[index], parts, context)
                ?? UnpackRegisterStruct(arguments[index], call.ParameterTypes[index], parts, context)
                ?? (IsWholeValueOfTheReceiversTypeArgument(call, call.ParameterTypes[index], arguments[index], parts as IMethodReturnTypeLookup)
                    ? null
                    : ProjectReferenceArgument(arguments[index], ReferenceParameterOf(call, call.ParameterTypes[index], parts), parts, context));
            if (lifted is null)
            {
                continue;
            }

            arguments = arguments.SetItem(index, lifted);
            folded++;
            changed = true;
        }

        return changed ? call with { Arguments = arguments } : expression;
    }

    /// <summary>
    /// 形参是被调方声明类型的类型形参占位（按位置的 <c>T</c> / <c>T1</c> …），接收者的闭合实例在那个位置上的实参正是这颗值的类型：
    /// 交出去的就是整颗值，不是它的首字段。完全共享的代码里按值的 T 传的是值的地址，值类型也能当 T——
    /// <c>core.TrySetResult(tuple)</c>，core 是 <c>UniTaskCompletionSourceCore&lt;ValueTuple&lt;T, T1&gt;&gt;</c>：占位 <c>T</c> 与元组首字段的 <c>T</c>
    /// 写法一样，曾被当成「结构体交给了类类型形参」收成 <c>TrySetResult(tuple.Item1)</c>（少了后面的分量，静默错码）。
    /// </summary>
    /// <remarks>
    /// 占位是被调方<b>声明类型</b>的形参：方法声明在接收者的某个超类型上时（<c>IDictionary&lt;TKey, TValue&gt;</c> 上调
    /// <c>ICollection&lt;KeyValuePair&lt;TKey, TValue&gt;&gt;.Add(T item)</c>），要按接收者超类型闭包里那个定义的实例对位置，不能拿接收者自己的实参表：
    /// 那里 0 号是 TKey，与 KeyValuePair 首字段 key 的 T 写法一样，Newtonsoft DictionaryWrapper.Add(KeyValuePair) 交出去的整颗 item 曾被收成
    /// <c>item.Key</c>（静默错码）。
    /// </remarks>
    private static bool IsWholeValueOfTheReceiversTypeArgument(
        SemanticExpression.Call call,
        TypeConstraint parameter,
        SemanticExpression argument,
        IMethodReturnTypeLookup? supertypes) =>
        parameter is TypeConstraint.ManagedReference { Type: { } placeholder }
        && SharedGenericUseFolding.IsTypeParameter(placeholder)
        && argument.Type is TypeConstraint.ManagedValue { Type: { } owner }
        && (call.Receiver?.Type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.ManagedReference { Type: { } key } => key,
            _ => (TypeKey?)null
        }) is { } receiver
        && DeclaringInstance(call, receiver, supertypes) is { } instance
        && TryPlaceholderPosition(placeholder.Name, out var position)
        && position < instance.Arguments.Length
        && SameValueType(instance.Arguments[position], owner);

    private static bool TryPlaceholderPosition(string name, out int position)
    {
        if (name.Length == 1)
        {
            position = 0;
            return true;
        }

        return SafeNumerics.TryParseAsciiInt32(name.AsSpan(1), out position);
    }

    /// <summary>
    /// 按「引用类型形参」看的形参类型。声明成类型形参（共享占位 T）的形参在这次调用上实例化成值类型时，整颗结构体交给它是正常的传法：
    /// Newtonsoft DictionaryWrapper.Contains 的 <c>Enumerable.Contains&lt;KeyValuePair&lt;TKey, TValue&gt;&gt;(_readOnlyDictionary, item)</c>，
    /// TSource 与 KeyValuePair 首字段 key 的 T 写法一样，曾按「交给类类型形参的只能是首字段」收成 <c>item.Key</c>（静默错码）。
    /// 对得出实例（<see cref="InstantiatedPlaceholder"/>）时：值类型 → null（不收）；引用类型 → 按那个类型看。对不出、或对出来仍是占位时照旧按占位看。
    /// </summary>
    private static TypeConstraint? ReferenceParameterOf(SemanticExpression.Call call, TypeConstraint parameter, IValueTypePartLookup parts)
    {
        if (parameter is not TypeConstraint.ManagedReference { Type: { } placeholder } reference
            || !SharedGenericUseFolding.IsTypeParameter(placeholder)
            || InstantiatedPlaceholder(call, placeholder, parts as IMethodReturnTypeLookup) is not { } instantiated
            || SharedGenericUseFolding.IsTypeParameter(instantiated)
            || parts is not IInstanceFieldLookup fields)
        {
            return parameter;
        }

        return fields.IsValueType(instantiated) switch
        {
            true => null,
            false => reference with { Type = instantiated },
            _ => parameter
        };
    }

    /// <summary>
    /// 类型形参占位在这次调用上实例化成什么：被调方声明类型不是泛型、方法带类型实参时，占位只能是方法的类型形参，按方法实参对位置；
    /// 方法不是泛型方法、声明类型是泛型时，占位是类的类型形参，按接收者在声明类型上的闭合实例对位置（<see cref="DeclaringInstance"/>）。
    /// 两样都是（占位只有短名，分不出是哪一层的）、都不是、或实参表里没有那个位置时为 null。
    /// </summary>
    private static TypeKey? InstantiatedPlaceholder(SemanticExpression.Call call, TypeKey placeholder, IMethodReturnTypeLookup? supertypes)
    {
        if (call.Method is not { } method
            || !TryPlaceholderPosition(placeholder.Name, out var position))
        {
            return null;
        }
        if (method.GenericArity > 0 && method.DeclaringType.Arity == 0)
        {
            return position < method.Arguments.Length ? method.Arguments[position] : null;
        }

        if (method.GenericArity == 0
            && method.DeclaringType.Arity > 0
            && (call.Receiver?.Type switch
            {
                TypeConstraint.ManagedValue { Type: var key } => key,
                TypeConstraint.ManagedReference { Type: { } key } => key,
                _ => (TypeKey?)null
            }) is { } receiver
            && DeclaringInstance(call, receiver, supertypes) is var instance
            && position < instance.Arguments.Length)
        {
            return instance.Arguments[position];
        }

        return null;
    }

    /// <summary>被调方声明类型在接收者身上的闭合实例：就是接收者自己，或接收者超类型闭包里那个定义的实例；说不清时按接收者（以前的口径）。</summary>
    private static TypeKey DeclaringInstance(SemanticExpression.Call call, TypeKey receiver, IMethodReturnTypeLookup? supertypes) =>
        call.Method is { DeclaringType: var declaring }
        && declaring.Arity > 0
        && !TypeKey.SameDefinition(declaring, receiver)
        && supertypes?.ClosedSupertype(receiver, declaring.Definition) is { } inherited
            ? inherited
            : receiver;

    /// <summary>
    /// 按值形参是值类型 T，实参却是另一种值类型 S 的整颗值：C# 里两种结构之间没有这种传法。放不进寄存器的值类型按值传参交的是
    /// 一份拷贝的地址（AAPCS64 B.4），被调方按 T 的大小只读开头那一段；编译器把「拷出首字段」并进了手上那份整颗 S 的拷贝。
    /// S 的首字段链（偏移 0）上有 T 时，实参就是那个字段。sa PedAI.GetClosestPathNodeToWalk 的
    /// <c>EqualityComparer&lt;PathNode&gt;.Default.Equals(closest.node, default)</c>：交出去的是整颗 <c>(PathNode, float)</c> 拷贝的地址，
    /// 曾写成 <c>Equals((PathNode)x, default(PathNode))</c>（CS0030）。两边都带类型实参时实参也得一样；形参还是共享占位的不动。
    /// </summary>
    private static SemanticExpression ProjectValueArguments(
        SemanticExpression expression,
        IInstanceFieldLookup fields,
        TypeKey context,
        ref int folded)
    {
        if (expression is SemanticExpression.Call { Receiver: { } callReceiver, Method: { DeclaringType: var declaring } } instanceCall
            && ProjectValueReceiver(callReceiver, declaring, fields, context) is { } projectedReceiver)
        {
            folded++;
            expression = instanceCall with { Receiver = projectedReceiver };
        }

        // 一元标量浮点指令（如 `arm64.frintm` / `fcvtms` / `fsqrt` / `fabs`）：实参若是多字段 HFA 值类型（如 `ValueTuple<float, float>` / `Vector3`），
        // 仅在指令本身是标量宽度（非 128 位向量指令如 `fsqrt v0.2s, v0.2s`）时消费第 0 条浮点 lane（首字段）。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.frintm" or "arm64.frintp" or "arm64.frintn" or "arm64.frintz" or "arm64.frinta"
                    or "arm64.fcvtms" or "arm64.fcvtps" or "arm64.fcvtns" or "arm64.fcvtzs" or "arm64.fcvtas"
                    or "arm64.fcvtmu" or "arm64.fcvtpu" or "arm64.fcvtnu" or "arm64.fcvtzu" or "arm64.fcvtau"
                    or "arm64.fsqrt" or "arm64.fabs",
                Arguments: [var unaryFloatArg],
                Type: not TypeConstraint.Float { Width: >= 128 }
            } scalarFloatIntrinsic)
        {
            var floatTarget = scalarFloatIntrinsic.Type is TypeConstraint.Float f
                ? f
                : new TypeConstraint.Float(64, scalarFloatIntrinsic.Evidence);
            if (ProjectValueArgument(unaryFloatArg, floatTarget, fields, context) is { } projectedArg)
            {
                folded++;
                return scalarFloatIntrinsic with { Arguments = [projectedArg] };
            }
        }

        var (arguments, parameters) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            _ => default
        };
        if (arguments.IsDefaultOrEmpty || parameters.IsDefaultOrEmpty)
        {
            return expression;
        }

        var rewritten = arguments;
        for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
        {
            if (ProjectValueArgument(arguments[index], parameters[index], fields, context) is { } projected)
            {
                rewritten = rewritten.SetItem(index, projected);
                folded++;
            }
        }

        return rewritten == arguments
            ? expression
            : expression switch
            {
                SemanticExpression.Call call => call with { Arguments = rewritten },
                SemanticExpression.NewObject created => created with { Arguments = rewritten },
                _ => expression
            };
    }

    /// <summary>
    /// 实例调用的接收者是多字段值类型 <c>S</c>（例如 <c>Color32</c>），而被调方法声明在另一种值类型 / 基元类型 <c>D</c> 上
    /// （例如 <c>System.Byte.ToString(string)</c>）：小结构体装在寄存器里时首字段与整颗同址，沿偏移 0（含显式布局联合）
    /// 找到唯一匹配 <c>D</c> 的成员（如 <c>color.r</c>），把接收者投影为该成员。
    /// </summary>
    private static SemanticExpression? ProjectValueReceiver(
        SemanticExpression receiver,
        TypeKey declaring,
        IInstanceFieldLookup fields,
        TypeKey context,
        int depth = 0)
    {
        if (depth >= 4
            || receiver.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || receiver is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || declaring is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
            || SameValueType(owner, declaring)
            || fields.IsAssignableTo(owner, declaring, context) == true)
        {
            return null;
        }

        var atZero = fields.InstanceFieldsAt(owner, 0, context);
        IReadOnlyList<InstanceFieldBinding> candidates = atZero.Count > 0
            ? atZero
            : fields.FindInstanceField(owner, 0, context) is { } single
                ? [single]
                : [];
        if (candidates.Count == 0)
        {
            return null;
        }

        InstanceFieldBinding? matched = null;
        foreach (var candidate in candidates)
        {
            if (MatchesDeclaringValueType(candidate.Type, declaring))
            {
                if (matched is not null)
                {
                    return null;
                }

                matched = candidate;
            }
        }

        if (matched is not null)
        {
            return new SemanticExpression.Field(matched.Key, receiver, false, matched.Type, receiver.Evidence);
        }

        foreach (var candidate in candidates)
        {
            if (candidate.Type is TypeConstraint.ManagedValue)
            {
                var nested = new SemanticExpression.Field(candidate.Key, receiver, false, candidate.Type, receiver.Evidence);
                if (ProjectValueReceiver(nested, declaring, fields, context, depth + 1) is { } deeper)
                {
                    return deeper;
                }
            }
        }

        return null;
    }

    private static bool MatchesDeclaringValueType(TypeConstraint fieldType, TypeKey declaring) => fieldType switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => SameValueType(key, declaring),
        TypeConstraint.Enum { Type: { } key } => SameValueType(key, declaring),
        TypeConstraint.Integer { Width: 1 } => declaring.FullName == "System.Boolean",
        TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => declaring.FullName == "System.Byte",
        TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => declaring.FullName == "System.SByte",
        TypeConstraint.Integer { Width: 16, IsCharacter: true } => declaring.FullName == "System.Char",
        TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => declaring.FullName == "System.Int16",
        TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => declaring.FullName == "System.UInt16",
        TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => declaring.FullName == "System.Int32",
        TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => declaring.FullName == "System.UInt32",
        TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => declaring.FullName == "System.Int64",
        TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => declaring.FullName == "System.UInt64",
        TypeConstraint.Float { Width: 32 } => declaring.FullName == "System.Single",
        TypeConstraint.Float { Width: 64 } => declaring.FullName == "System.Double",
        _ => false
    };

    private static SemanticExpression? ProjectValueArgument(
        SemanticExpression value,
        TypeConstraint parameter,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        // `Math.Floor((double)(localScale / m_Diameter))`：标量浮点转换包裹了多字段 HFA（Vector3）时，
        // 转换本身只消费第 0 条浮点 lane，剥开转换把内层操作数投影到首字段。
        if (value is SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var operandInner } unary
            && parameter is TypeConstraint.Float
            && ProjectValueArgument(operandInner, parameter, fields, context) is { } projectedInner)
        {
            return unary with { Operand = projectedInner };
        }

        if (value.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || value is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || SharedGenericUseFolding.MayHoldSharedArgument(parameter))
        {
            return null;
        }

        // 多字段 HFA 值类型（例如 ValueTuple<float, float>）在 ARM64 s0:s1 中直接传给标量浮点形参（如 Math.Floor(double)）：
        // 标量形参读的是第 0 条浮点 lane（即首字段，支持 float -> float 与隐式加宽 float -> double）。
        if (parameter is TypeConstraint.Float { Width: var paramBits }
            && fields.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false, Length: >= 2 } ownerFields
            && ownerFields[0] is { Offset: 0, Type: TypeConstraint.Float { Width: var fieldBits } } firstFloat
            && fieldBits <= paramBits)
        {
            return new SemanticExpression.Field(firstFloat.Key, value, false, firstFloat.Type, value.Evidence);
        }

        if (parameter is not TypeConstraint.ManagedValue { Type: { } wanted }
            || SameValueType(owner, wanted))
        {
            return null;
        }

        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (fields.FindInstanceField(owner, 0, context) is not { Type: TypeConstraint.ManagedValue { Type: { } inner } } leading)
            {
                return null;
            }

            current = new SemanticExpression.Field(leading.Key, current, false, leading.Type, value.Evidence);
            if (SameValueType(inner, wanted))
            {
                return current;
            }

            owner = inner;
        }

        return null;
    }

    /// <summary>同一个值类型：定义相同，两边都带类型实参时实参也相同（一边没带实参的是同一个定义的另一种写法）。</summary>
    private static bool SameValueType(TypeKey left, TypeKey right) =>
        TypeKey.SameDefinition(left, right) && (!left.IsConstructed || !right.IsConstructed || left == right);

    /// <summary>
    /// 两寄存器值类型的首个寄存器既当整颗值，又当它 0 号字段那个引用（<c>(AudioSource, SoundType)</c> 的 x1 就是 Item1）。
    /// 整颗结构体交给类类型形参（不是 object / ValueType / Enum）是不可能的：il2cpp 装箱一定先调 box，
    /// 原样的结构体寄存器在这里只能是 0 号字段的引用。0 号字段能赋给形参类型时写成 <c>v.Item1</c>。
    /// </summary>
    private static SemanticExpression? ProjectReferenceArgument(
        SemanticExpression value,
        TypeConstraint? parameter,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (value.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || value is SemanticExpression.Constant
            || parameter is not TypeConstraint.ManagedReference { Type: { } target }
            || target is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
            || parts is not IInstanceFieldLookup fields
            || fields.IsAssignableTo(owner, target, context) == true
            || parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is not
            {
                Type: TypeConstraint.ManagedReference { Type: { } firstType }
            } first
            || !TypeKey.SameDefinition(firstType, target) && fields.IsAssignableTo(firstType, target, context) != true)
        {
            return null;
        }

        return new SemanticExpression.Field(first.Key, value, false, first.Type, value.Evidence);
    }

    /// <summary>
    /// 小结构体按 AAPCS64 放进一枚整数寄存器再传给 setter：
    /// <c>set_settings(1)</c> 的 1 是 <c>{ bool excludeSkybox; }</c> 的位型。
    /// 体积不超过 8、每个字段都能从这些位里读出来、填充字节是 0，才收成
    /// <c>new Settings(true)</c>。对不上就留着原来的整数。与 Unity 版本无关。
    /// </summary>
    private static SemanticExpression? UnpackRegisterStruct(
        SemanticExpression value,
        TypeConstraint targetType,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (value is not SemanticExpression.Constant constant
            || targetType is not TypeConstraint.ManagedValue { Type: { } structType }
            || parts is not IInstanceFieldLookup fields
            || fields.UnboxedInstanceSize(structType, context) is not int size
            || size is < 1 or > 8
            || ScalarBytes(constant.Type) is not int known
            || size > known
            || !TryBits(constant, out var bits))
        {
            return null;
        }

        var used = size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
        if ((bits & ~used) != 0)
        {
            return null;
        }

        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        var cursor = 0;
        while (cursor < size)
        {
            if (fields.FindInstanceField(structType, cursor, context) is not { } field)
            {
                if (((bits >> (cursor * 8)) & 0xff) != 0)
                {
                    return null;
                }

                cursor++;
                continue;
            }

            if (ScalarBytes(field.Type) is not int width || cursor + width > size)
            {
                return null;
            }

            if (Slice(bits, cursor, width, field.Type, constant.Evidence) is not { } literal)
            {
                return null;
            }

            arguments.Add(literal);
            cursor += width;
        }

        return arguments.Count == 0
            ? null
            : new SemanticExpression.NewObject(
                structType,
                arguments.ToImmutable(),
                targetType,
                constant.Evidence);
    }

    private static SemanticExpression? Slice(
        ulong bits,
        int byteOffset,
        int byteCount,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        var slice = byteCount >= 8
            ? bits
            : (bits >> (byteOffset * 8)) & ((1UL << (byteCount * 8)) - 1);
        if (type is TypeConstraint.Integer integer)
        {
            return SliceInteger(slice, integer, type, evidence);
        }

        if (type is TypeConstraint.Float { Width: 32 })
        {
            return new SemanticExpression.Constant(
                BitConverter.Int32BitsToSingle(unchecked((int)slice)),
                type,
                evidence);
        }

        if (type is TypeConstraint.Float { Width: 64 })
        {
            return new SemanticExpression.Constant(
                BitConverter.Int64BitsToDouble(unchecked((long)slice)),
                type,
                evidence);
        }

        if (type is TypeConstraint.Enum enumType)
        {
            return SliceInteger(slice, enumType.Underlying, type, evidence);
        }

        return null;
    }

    private static SemanticExpression? SliceInteger(
        ulong slice,
        TypeConstraint.Integer integer,
        TypeConstraint targetType,
        EvidenceSet evidence)
    {
        var unsigned = integer.Signedness == Signedness.Unsigned;
        return integer.Width switch
        {
            1 => slice > 1
                ? null
                : new SemanticExpression.Constant(slice == 0 ? 0 : 1, targetType, evidence),
            <= 8 => new SemanticExpression.Constant(
                unsigned ? (byte)slice : unchecked((sbyte)slice),
                targetType,
                evidence),
            <= 16 => new SemanticExpression.Constant(
                unsigned ? (ushort)slice : unchecked((short)slice),
                targetType,
                evidence),
            <= 32 => new SemanticExpression.Constant(
                unsigned ? unchecked((uint)slice) : unchecked((int)slice),
                targetType,
                evidence),
            _ => new SemanticExpression.Constant(
                unsigned ? slice : unchecked((long)slice),
                targetType,
                evidence)
        };
    }

    private static int? ScalarBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and <= 8 } => 1,
        TypeConstraint.Integer { Width: > 8 } integer => integer.Width / 8,
        TypeConstraint.Enum { Underlying: { } underlying } => ScalarBytes(underlying),
        TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
        _ => null
    };

    private static bool TryBits(SemanticExpression.Constant constant, out ulong bits)
    {
        switch (constant.Value)
        {
            case byte value:
                bits = value;
                return true;
            case sbyte value:
                bits = unchecked((byte)value);
                return true;
            case short value:
                bits = unchecked((ushort)value);
                return true;
            case ushort value:
                bits = value;
                return true;
            case int value:
                bits = unchecked((uint)value);
                return true;
            case uint value:
                bits = value;
                return true;
            case long value:
                bits = unchecked((ulong)value);
                return true;
            case ulong value:
                bits = value;
                return true;
            default:
                bits = 0;
                return false;
        }
    }

    private static SemanticExpression? Lift(
        SemanticExpression value,
        TypeConstraint targetType,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (value is not SemanticExpression.Field { Receiver: { } receiver, IsStatic: false } field
            || targetType is not TypeConstraint.ManagedValue { Type: { } target })
        {
            return null;
        }

        // 值类型实例方法里的 this 在 IR 中常按 ManagedReference / ManagedByRef 定型（如 CoroutineHandle.get_Tag 中的 `this._id`）。
        var owner = receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var valueOwner } => valueOwner,
            TypeConstraint.ManagedReference { Type: { } refOwner } when receiver is SemanticExpression.Parameter { Index: < 0 } => refOwner,
            TypeConstraint.ManagedByRef { Type: { } byRefOwner } => byRefOwner,
            _ => default(TypeKey?)
        };
        if (owner is not { } ownerKey || !TypeKey.SameDefinition(ownerKey, target))
        {
            return null;
        }

        var layoutOwner = ownerKey.IsConstructed ? ownerKey : target;
        if (!IsFirstInstanceField(field, layoutOwner, parts, context))
        {
            return null;
        }

        // 多字段结构体把同型值的 0 号字段赋回整颗同型目标（如 16B `ldr q0` 按偏移 0 落到首字段 `Key`）只能是整颗结构体。
        // 单字段整数/枚举/引用包装结构体（如 `struct CoroutineHandle { private readonly int _id; }`）若未声明 `op_Implicit`，
        // 将 `this._id` 传给期望 `CoroutineHandle` 的形参在 C# 中必然不可行，实质是 ARM64 按值读取整颗单字段结构体传参，应抬回 `this`。
        if (field.Type is not TypeConstraint.Float)
        {
            if (field.Type is not (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference))
            {
                return null;
            }

            var hasSecondField = parts.FindInstanceFieldByLayoutIndex(layoutOwner, 1, context) is not null;
            if (!hasSecondField
                && parts is IOperatorDeclarationLookup operators
                && operators.DeclaresOperator(layoutOwner, "op_Implicit", [null]))
            {
                return null;
            }
        }

        return receiver;
    }

    /// <summary>
    /// 小结构体装在寄存器里直接拿去比较 / 做浮点运算：<c>List&lt;Bucket&gt;.Enumerator.Current</c> 是
    /// <c>{ double Percentage; ICrashlyticsProvider Provider; }</c>，走 x0:x1 返回，<c>fmov d0, x0; fcmp d0, d8</c> 比的是 x0，
    /// 也就是 0 号字段。另一边是标量、与 0 号字段同型时，结构体那一侧就是它的 0 号字段（与赋给同型目标同一条规则）。
    /// </summary>
    private static SemanticExpression ProjectStructOperands(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        IReadOnlyDictionary<int, TypeConstraint> scalarDefinedLocals,
        ref int count)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "+f" or "-f" or "*f" or "/f"
            } binary)
        {
            return expression;
        }

        // 运算结果本身定成结构体：是逐 lane 的向量运算（`fmul v0.4s, v1.4s, v2.s[0]` 之后再按 lane 取 `.x` / `.y`，
        // AsteroidBelt 的四元数乘），结构体那边整颗参与运算，不是只用 0 号字段。用到哪个 lane 由使用处定（DistributeLane）。
        if (binary.Operator is "+f" or "-f" or "*f" or "/f" && binary.Type is TypeConstraint.ManagedValue)
        {
            return expression;
        }

        if (binary.Left is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } staleLeft
            && scalarDefinedLocals.TryGetValue(staleLeft.Id, out var leftScalar))
        {
            count++;
            return binary with { Left = staleLeft with { Type = leftScalar } };
        }

        if (binary.Right is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } staleRight
            && scalarDefinedLocals.TryGetValue(staleRight.Id, out var rightScalar))
        {
            count++;
            return binary with { Right = staleRight with { Type = rightScalar } };
        }

        if (binary.Right.Type is TypeConstraint.Float or TypeConstraint.Integer
            && Project(binary.Left, binary.Right.Type, parts, context) is { } left)
        {
            count++;
            return binary with { Left = left };
        }

        if (binary.Left.Type is TypeConstraint.Float or TypeConstraint.Integer
            && Project(binary.Right, binary.Left.Type, parts, context) is { } right)
        {
            count++;
            return binary with { Right = right };
        }

        if (binary.Operator is "==" or "!=")
        {
            if (binary.Right.Type is TypeConstraint.ManagedReference
                && ProjectFirstReferenceField(binary.Left, binary.Right.Type, parts, context) is { } leftRef)
            {
                count++;
                return binary with { Left = leftRef };
            }

            if (binary.Left.Type is TypeConstraint.ManagedReference
                && ProjectFirstReferenceField(binary.Right, binary.Left.Type, parts, context) is { } rightRef)
            {
                count++;
                return binary with { Right = rightRef };
            }
        }

        return expression;
    }

    /// <summary>
    /// 多字段值类型（如 <c>KeyValuePair&lt;TKey, TValue&gt;</c>）在 ARM64 寄存器 <c>x0</c> 里同时代表整颗值与 0 号引用字段；
    /// 与同型引用直接做 <c>==</c>/<c>!=</c> 比较时（如 <c>kvp != target</c>），比较的必是 0 号引用字段（<c>kvp.key != target</c>）。
    /// </summary>
    private static SemanticExpression? ProjectFirstReferenceField(
        SemanticExpression value,
        TypeConstraint targetType,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (value.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || value is SemanticExpression.Constant
            || targetType is not TypeConstraint.ManagedReference { Type: { } targetRef }
            || parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is not { Type: TypeConstraint.ManagedReference { Type: { } firstRef } } first
            || parts.FindInstanceFieldByLayoutIndex(owner, 1, context) is null
            || !(TypeKey.SameDefinition(firstRef, targetRef)
                || (parts is IInstanceFieldLookup hierarchy
                    && (hierarchy.IsAssignableTo(firstRef, targetRef, context) == true
                        || hierarchy.IsAssignableTo(targetRef, firstRef, context) == true))))
        {
            return null;
        }

        return new SemanticExpression.Field(first.Key, value, false, first.Type, value.Evidence);
    }

    private static SemanticExpression? Project(
        SemanticExpression value,
        TypeConstraint targetType,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (value.Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || value is SemanticExpression.Constant
            || targetType is TypeConstraint.Unknown or TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            || targetType is TypeConstraint.ManagedValue { Type: var targetKey } && TypeKey.SameDefinition(targetKey, owner)
            || parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is not { } first
            || !SameShape(first.Type, targetType)
            // 只有一个字段的结构体（包装类型）另有 op_Implicit 一路，不在这里拆。
            || parts.FindInstanceFieldByLayoutIndex(owner, 1, context) is null)
        {
            return null;
        }

        return value is SemanticExpression.Binary lanes && DistributeLane(lanes, first.Key, first.Type) is { } lane
            ? lane
            : new SemanticExpression.Field(first.Key, value, false, first.Type, value.Evidence);
    }

    /// <summary>
    /// 逐 lane 的浮点运算（结果定成结构体 S，每一边要么是同型 S、要么是标量）取一个字段：两边各取这个字段再算，
    /// <c>(q * w).y</c> → <c>q.y * w</c>。只在 0 号 lane 上做标量运算（<c>fmul s0, s1, s2</c>，s2 的寄存器定成了 S）时取 0 号字段也是同一个式子。
    /// 写成 <c>(q * w).y</c> 的话，<c>q * w</c> 不是可取字段的式子，只能发成 field.get 残留。
    /// </summary>
    private static SemanticExpression? DistributeLane(SemanticExpression.Binary binary, FieldKey field, TypeConstraint fieldType)
    {
        if (binary is not { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.ManagedValue { Type: { } owner } })
        {
            return null;
        }

        SemanticExpression? Side(SemanticExpression side) => side.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } sideType } when TypeKey.SameDefinition(sideType, owner) =>
                side is SemanticExpression.Binary inner && DistributeLane(inner, field, fieldType) is { } nested
                    ? nested
                    : new SemanticExpression.Field(field, side, false, fieldType, side.Evidence),
            TypeConstraint.Float or TypeConstraint.Integer => side,
            _ => null
        };

        return Side(binary.Left) is { } left && Side(binary.Right) is { } right
            ? new SemanticExpression.Binary(binary.Operator, left, right, fieldType, binary.Evidence)
            : null;
    }

    private static ImmutableArray<TypeConstraint> FieldwiseParameters(SemanticExpression.NewObject created, IValueTypePartLookup parts, TypeKey context)
    {
        if (created.Arguments.IsDefaultOrEmpty
            || !created.Members.IsDefaultOrEmpty
            || parts.FindInstanceFieldByLayoutIndex(created.ObjectType, created.Arguments.Length, context) is not null)
        {
            return default;
        }

        var types = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(created.ObjectType, index, context) is not { } field)
            {
                return default;
            }

            types.Add(field.Type);
        }

        return types.MoveToImmutable();
    }

    /// <summary>对逐 lane 运算结果取字段（<c>(q * w).y</c>）：分到两边去算（见 <see cref="DistributeLane"/>）。</summary>
    private static SemanticExpression DistributeFieldOverLanes(SemanticExpression expression, ref int count)
    {
        if (expression is SemanticExpression.Field { Receiver: SemanticExpression.Binary lanes, IsStatic: false } field
            && DistributeLane(lanes, field.Key, field.Type) is { } distributed)
        {
            count++;
            return distributed;
        }

        return expression;
    }

    /// <summary>
    /// 逐 lane 运算的结果（定成结构体）交给标量形参（<c>new Vector3(TILE_SIZE * v, …)</c> 的 float）：用的是 0 号 lane，
    /// 投影成 0 号字段再分到两边（<c>TILE_SIZE * v.x</c>）。
    /// </summary>
    private static SemanticExpression ProjectLaneArguments(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        ref int count)
    {
        var (arguments, parameters) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created => (created.Arguments, created.ParameterTypes),
            // 构造器没带形参类型：实参个数恰好等于实例字段数时按字段类型对（Vector2/3/4、Quaternion、Color 的逐字段构造器）。
            SemanticExpression.NewObject created => (created.Arguments, FieldwiseParameters(created, parts, context)),
            _ => (default, default)
        };
        if (arguments.IsDefaultOrEmpty || parameters.IsDefaultOrEmpty)
        {
            return expression;
        }

        var rewritten = arguments;
        for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
        {
            if (arguments[index] is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.ManagedValue } lanes
                && parameters[index] is TypeConstraint.Float or TypeConstraint.Integer
                && Project(lanes, parameters[index], parts, context) is { } projected)
            {
                rewritten = rewritten.SetItem(index, projected);
                count++;
            }
        }

        return rewritten == arguments
            ? expression
            : expression switch
            {
                SemanticExpression.Call call => call with { Arguments = rewritten },
                SemanticExpression.NewObject created => created with { Arguments = rewritten },
                _ => expression
            };
    }

    private static bool SameShape(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.ManagedValue { Type: { } a }, TypeConstraint.ManagedValue { Type: { } b }) => TypeKey.SameDefinition(a, b),
            (TypeConstraint.Enum { Type: { } a }, TypeConstraint.Enum { Type: { } b }) => TypeKey.SameDefinition(a, b),
            (TypeConstraint.ManagedValue { Type: { } a }, TypeConstraint.Enum { Type: { } b }) => TypeKey.SameDefinition(a, b),
            (TypeConstraint.Enum { Type: { } a }, TypeConstraint.ManagedValue { Type: { } b }) => TypeKey.SameDefinition(a, b),
            (TypeConstraint.Integer a, TypeConstraint.Integer b) => a.Width == b.Width,
            (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
            _ => false
        };
}
