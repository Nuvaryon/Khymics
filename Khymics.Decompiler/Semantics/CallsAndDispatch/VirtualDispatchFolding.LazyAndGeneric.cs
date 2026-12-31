using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{
    /// <summary>
    /// <c>obj-&gt;klass-&gt;vtable[slot].method</c>（<c>VirtualInvokeData</c> 的后一半，单读 <c>+8</c> 或 <c>ldp</c> 的 part 1）就是 obj 上那个槽的虚方法：
    /// 按 obj 的静态类型（这次出现上收窄过的更准）定槽。完全共享体调参数 / 返回值里带 T 的虚方法时不直接 blr 槽里的方法指针，
    /// 而是取这一格的 MethodInfo 走它的 <c>invoker_method</c>（实参在 args[]、结果写返回缓冲：DOTween <c>DoStartup</c> 里
    /// <c>t.tweenPlugin.ConvertToStartValue(t, t.getter())</c>）。认不出时为 null。
    /// </summary>
    /// <summary>
    /// 完全共享体经接口调形参 / 返回值带 T 的方法时不 blr 调用数据里的方法指针，而是取它的 MethodInfo（<c>VirtualInvokeData.method</c>，+8）
    /// 交给 <c>invoker_method</c>（Mirror <c>SyncSet&lt;T&gt;.SymmetricExceptWith</c> 的 <c>enumerator.Current</c>）。MethodInfo 是 <c>load(D, 8)</c>，
    /// D 是 <c>GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c>（快 / 慢路径钻石与普通接口调用同一套，<see cref="TryTraceInterfaceResolve"/>）
    /// 交回的调用数据：方法按接口和槽号定，obj 必须就是 invoker 的接收者。
    /// </summary>
    internal static DispatchMethodInfo? InterfaceSlotMethod(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver)
    {
        if (ReceiverKey(receiver) is not { } receiverKey)
        {
            return null;
        }

        var read = Unwrap(methodInfo, assignments);
        var data = read switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var basis, var displacement] }
                when SmallConstant(displacement) == 8 => basis,
            // ldp x0, x1, [D]：成对读调用数据的第 1 路。
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] }
                when SmallConstant(part) == 1
                    && Unwrap(pair, assignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var pairBase, ..] } loaded
                    && (loaded.Arguments.Length == 1 || SmallConstant(loaded.Arguments[1]) == 0) => pairBase,
            _ => null
        };
        if (data is null
            || !TryTraceInterfaceResolve(
                data,
                receiverKey,
                assignments,
                ImmutableDictionary<int, ImmutableArray<SemanticExpression>>.Empty,
                resolver.DispatchLayout,
                out var interfaceName,
                out var slot,
                out var closed)
            || string.IsNullOrEmpty(interfaceName)
            || resolver.ResolveInterfaceMethod(interfaceName, slot, declaring) is not { } resolved)
        {
            return null;
        }

        return new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.Inflate(resolved, closed);
    }

    internal static DispatchMethodInfo? VtableSlotMethod(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout)
        {
            return null;
        }

        var read = Unwrap(methodInfo, assignments);
        if (TryLazyVirtualSlotRef(read, layout, assignments, out var lazyMethodReceiver, out var lazyMethodSlot)
            && SameReceiver(lazyMethodReceiver, receiver, assignments))
        {
            return new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.ResolveVirtualOnReceiver(
                receiver,
                ReceiverDeclaredType(receiver, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                lazyMethodSlot,
                resolver);
        }

        var half = 0L;
        if (read is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] })
        {
            if (SmallConstant(part) != 1)
            {
                return null;
            }

            read = Unwrap(pair, assignments);
            half = 8;
        }

        if (!TryMemoryOffset(read, assignments, out var basis, out var offset)
            || !IsKlassOf(basis, receiver, assignments)
            || offset + half - layout.Vtable - 8 is var delta && (delta < 0 || delta % layout.InterfaceOffsetPairSize != 0))
        {
            return null;
        }

        var slot = (offset + half - layout.Vtable - 8) / layout.InterfaceOffsetPairSize;
        return slot is >= ushort.MaxValue
            ? null
            : new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.ResolveVirtualOnReceiver(
                receiver,
                ReceiverDeclaredType(receiver, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                (int)slot,
                resolver);
    }

    /// <summary>
    /// 控制流尾合并的多定义 vtable 槽（Clang 把两条分支的 <c>invoker(slot.ptr, slot.method, obj, args, ret)</c> 合到同一汇合块，
    /// 如 <c>SerializationUtility.DeserializeValue&lt;T&gt;</c> 的 <c>if (CanEmit) s = Get&lt;T&gt;(); else s = (Serializer&lt;T&gt;)Get(typeof(T)); return s.ReadValue(reader);</c>）：
    /// 当 <paramref name="methodInfo"/> 的每一条定义都从 <paramref name="receiver"/> 对应定义对象的 <c>klass</c> 在**同一个**合法 vtable 槽号处读出 MethodInfo，
    /// 且所有分支上接收者都具备同一静态声明类型（可按该槽号解出唯一虚方法）时，返回该虚方法。
    /// </summary>
    internal static DispatchMethodInfo? VtableSlotMethodMerged(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? allAssignments,
        IVirtualDispatchResolver resolver)
    {
        if (allAssignments is null
            || resolver.DispatchLayout is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout
            || methodInfo is not SemanticExpression.Local methodLocal
            || !allAssignments.TryGetValue(methodLocal.Id, out var methodDefs)
            || methodDefs.Length < 2)
        {
            return null;
        }

        var receiverDefs = receiver is SemanticExpression.Local receiverLocal && allAssignments.TryGetValue(receiverLocal.Id, out var rDefs) && rDefs.Length > 0
            ? rDefs
            : [receiver];

        long? commonSlot = null;
        foreach (var def in methodDefs)
        {
            var read = Unwrap(def, assignments);
            var half = 0L;
            if (read is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] })
            {
                if (SmallConstant(part) != 1)
                {
                    return null;
                }

                read = Unwrap(pair, assignments);
                half = 8;
            }

            if (!TryMemoryOffset(read, assignments, out var basis, out var offset)
                || offset + half - layout.Vtable - 8 is var delta && (delta < 0 || delta % layout.InterfaceOffsetPairSize != 0))
            {
                return null;
            }

            // 每一条分支读的 klass 都必须对应接收者的一条定义对象。
            if (!receiverDefs.Any(arm => IsKlassOf(basis, arm, assignments)))
            {
                return null;
            }

            var slot = delta / layout.InterfaceOffsetPairSize;
            if (slot >= ushort.MaxValue || (commonSlot is { } prev && prev != slot))
            {
                return null;
            }

            commonSlot = slot;
        }

        if (commonSlot is not { } resolvedSlot)
        {
            return null;
        }

        // 所有分支的接收者必须同意同一个静态类型（每条分支的 DeclaredType 一致）。
        TypeKey? commonType = null;
        foreach (var arm in receiverDefs)
        {
            var armType = ReceiverDeclaredType(arm, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver);
            if (armType is null)
            {
                return null;
            }

            if (commonType is null)
            {
                commonType = armType;
            }
            else if (!TypeKey.SameDefinition(commonType.Value, armType.Value))
            {
                return null;
            }
        }

        return commonType is null
            ? null
            : new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.ResolveVirtualOnReceiver(receiver, commonType, (int)resolvedSlot, resolver);
    }

    private static bool TryDirectVirtualSlot(
        SemanticExpression methodPtr,
        SemanticExpression receiver,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int slot)
    {
        slot = 0;
        if (TryLazyVirtualSlotRef(methodPtr, layout, assignments, out var lazyObj, out var lazySlot)
            && SameReceiver(lazyObj, receiver, assignments))
        {
            slot = lazySlot;
            return true;
        }

        var current = UnwrapInvokeDataHalf(methodPtr, assignments);
        if (!TryMemoryOffset(current, assignments, out var basis, out var offset)
            || !IsKlassOf(basis, receiver, assignments)
            || VtableSlot(offset, layout) is not { } resolved)
        {
            return false;
        }

        slot = resolved;
        return true;
    }

    /// <summary>
    /// 识别 Unity 2022.3+ / 6000 懒虚表槽引用 <c>VirtualSlotRef(obj, slot)</c>：
    /// <list type="bullet">
    /// <item>已绑定的 <c>il2cpp_codegen_get_virtual_invoke_data(slot, obj)</c>（<see cref="RuntimeOperation.Virtual"/>，实参已按 <c>(obj, slot)</c> 规范化）及其 <c>load(..., 0|8)</c>；</item>
    /// <item><c>ssa.select(cond, fastArm, slowArm)</c>（或在其结果上读 <c>load(..., 0|8)</c>），其中一臂为 <c>&amp;klass(obj)-&gt;vtable[slot]</c>，另一臂为 <c>VirtualInvokeData(obj, slot)</c>（或 2 参 <c>call.unknown</c>）。</item>
    /// </list>
    /// </summary>
    internal static bool TryLazyVirtualSlotRef(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out int slot,
        int depth = 0)
    {
        receiver = default!;
        slot = 0;
        if (depth > 6 || layout.Vtable <= 0 || layout.InterfaceOffsetPairSize <= 0)
        {
            return false;
        }

        var current = UnwrapInvokeDataHalf(expression, assignments);
        if (IsDirectVirtualInvokeDataHelper(current, assignments, out receiver, out slot))
        {
            return true;
        }

        // Load from entryPtr (`load.compound(entryPtr)` or `load.unknown(entryPtr, 0 | 8)`):
        if (current is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 1 or 2 } load
            && IsMemoryLoad(load.Name))
        {
            var disp = 0L;
            if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(Unwrap(load.Arguments[1], assignments), out disp))
            {
                return false;
            }

            if (disp == 0 || disp == InvokeDataMethodOffset(layout))
            {
                var ptr = Unwrap(load.Arguments[0], assignments);
                if (IsDirectVirtualInvokeDataHelper(ptr, assignments, out receiver, out slot))
                {
                    return true;
                }

                if (ptr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var ptrTrue, var ptrFalse] }
                    && TryUnifyVirtualSlotEntryArms(ptrTrue, ptrFalse, layout, assignments, out receiver, out slot, depth + 1))
                {
                    return true;
                }
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] })
        {
            if (TryUnifyVirtualSlotEntryArms(whenTrue, whenFalse, layout, assignments, out receiver, out slot, depth + 1))
            {
                return true;
            }

            if (TryArmLoadedSlot(whenTrue, layout, assignments, out var r1, out var s1, depth + 1)
                && TryArmLoadedSlot(whenFalse, layout, assignments, out var r2, out var s2, depth + 1)
                && s1 == s2
                && SameReceiver(r1, r2, assignments))
            {
                receiver = r1;
                slot = s1;
                return true;
            }
        }

        return false;
    }

    private static bool TryArmLoadedSlot(
        SemanticExpression arm,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out int slot,
        int depth)
    {
        receiver = default!;
        slot = 0;
        if (TryLazyVirtualSlotRef(arm, layout, assignments, out receiver, out slot, depth))
        {
            return true;
        }

        var current = UnwrapInvokeDataHalf(arm, assignments);
        if (TryMemoryOffset(current, assignments, out var basis, out var offset)
            && VtableSlot(offset, layout) is { } vSlot
            && TryKlassReceiverObject(basis, assignments, out var klassObj))
        {
            receiver = klassObj;
            slot = vSlot;
            return true;
        }

        return false;
    }

    internal static bool TryUnifyVirtualSlotEntryArms(
        SemanticExpression armA,
        SemanticExpression armB,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out int slot,
        int depth = 0)
    {
        receiver = default!;
        slot = 0;
        if (depth > 6)
        {
            return false;
        }

        var a = Unwrap(armA, assignments);
        var b = Unwrap(armB, assignments);
        if (TryEntryAddressVtableSlot(a, layout, assignments, out var fastObjA, out var fastSlotA)
            && MatchesSlowVirtualInvokeDataArm(b, fastObjA, fastSlotA, layout, assignments))
        {
            receiver = fastObjA;
            slot = fastSlotA;
            return true;
        }

        if (TryEntryAddressVtableSlot(b, layout, assignments, out var fastObjB, out var fastSlotB)
            && MatchesSlowVirtualInvokeDataArm(a, fastObjB, fastSlotB, layout, assignments))
        {
            receiver = fastObjB;
            slot = fastSlotB;
            return true;
        }

        return false;
    }

    internal static bool TryEntryAddressVtableSlot(
        SemanticExpression expr,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out int slot)
    {
        receiver = default!;
        slot = 0;
        var current = Unwrap(expr, assignments);
        if (!TryAddressBaseAndConstant(current, assignments, out var basis, out var offset)
            || VtableSlot(offset, layout) is not { } vSlot
            || !TryKlassReceiverObject(basis, assignments, out var obj))
        {
            return false;
        }

        receiver = obj;
        slot = vSlot;
        return true;
    }

    internal static bool MatchesSlowVirtualInvokeDataArm(
        SemanticExpression expr,
        SemanticExpression expectedReceiver,
        int expectedSlot,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expr, assignments);
        if (TryEntryAddressVtableSlot(current, layout, assignments, out var otherFastObj, out var otherFastSlot))
        {
            return otherFastSlot == expectedSlot && SameReceiver(otherFastObj, expectedReceiver, assignments);
        }

        if (IsDirectVirtualInvokeDataHelper(current, assignments, out var vObj, out var vSlot))
        {
            return vSlot == expectedSlot && SameReceiver(vObj, expectedReceiver, assignments);
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Operation: null or RuntimeOperation.Virtual,
                Arguments: [var arg0, var arg1]
            })
        {
            if (SmallConstant(Unwrap(arg0, assignments)) == expectedSlot
                && !IsMetadataUsage(arg0)
                && SameReceiver(arg1, expectedReceiver, assignments))
            {
                return true;
            }

            if (SmallConstant(Unwrap(arg1, assignments)) == expectedSlot
                && !IsMetadataUsage(arg1)
                && SameReceiver(arg0, expectedReceiver, assignments))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsDirectVirtualInvokeDataHelper(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver,
        out int slot)
    {
        receiver = default!;
        slot = 0;
        var current = Unwrap(expr, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.Virtual,
                Arguments: [var arg0, var arg1]
            })
        {
            if (!IsMetadataUsage(arg1)
                && SmallConstant(Unwrap(arg1, assignments)) is { } parsedSlot1 and >= 0 and < ushort.MaxValue
                && SmallConstant(Unwrap(arg0, assignments)) is null)
            {
                receiver = arg0;
                slot = (int)parsedSlot1;
                return true;
            }

            if (!IsMetadataUsage(arg0)
                && SmallConstant(Unwrap(arg0, assignments)) is { } parsedSlot0 and >= 0 and < ushort.MaxValue
                && SmallConstant(Unwrap(arg1, assignments)) is null)
            {
                receiver = arg1;
                slot = (int)parsedSlot0;
                return true;
            }
        }

        return false;
    }

    private static bool TryAddressBaseAndConstant(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression basis,
        out long offset)
    {
        basis = expression;
        offset = 0;
        var current = Unwrap(expression, assignments);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" or "-", Left: var bLeft, Right: var bRight } bin)
            {
                if (SemanticConstants.TryInt64(Unwrap(bRight, assignments), out var rConst))
                {
                    offset += bin.Operator == "-" ? -rConst : rConst;
                    current = Unwrap(bLeft, assignments);
                    continue;
                }

                if (bin.Operator == "+" && SemanticConstants.TryInt64(Unwrap(bLeft, assignments), out var lConst))
                {
                    offset += lConst;
                    current = Unwrap(bRight, assignments);
                    continue;
                }
            }
            else if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
                    Arguments: [var iLeft, var iRight]
                } intr)
            {
                var isSub = intr.Name is "ptr.subtract" or "arm64.sub";
                if (SemanticConstants.TryInt64(Unwrap(iRight, assignments), out var rConst))
                {
                    offset += isSub ? -rConst : rConst;
                    current = Unwrap(iLeft, assignments);
                    continue;
                }

                if (!isSub && SemanticConstants.TryInt64(Unwrap(iLeft, assignments), out var lConst))
                {
                    offset += lConst;
                    current = Unwrap(iRight, assignments);
                    continue;
                }
            }

            break;
        }

        if (offset == 0)
        {
            return false;
        }

        basis = current;
        return true;
    }

    private static bool TryKlassReceiverObject(
        SemanticExpression basis,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression receiver)
    {
        receiver = default!;
        if (!CanBeVtableKlassBase(basis, assignments))
        {
            return false;
        }

        var klass = Unwrap(basis, assignments);
        if (klass is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 } load1)
        {
            receiver = load1.Arguments[0];
            return true;
        }

        if (klass is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 2 } load2
            && SmallConstant(load2.Arguments[1]) is 0)
        {
            receiver = load2.Arguments[0];
            return true;
        }

        if (!IsMetadataUsage(klass))
        {
            receiver = klass;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>ldp</c> 一次取出 <c>VirtualInvokeData</c> 时，methodPtr 是
    /// <c>load.compound_part(pair, 0)</c>，隐藏 MethodInfo* 是 part 1。
    /// 槽号在 pair 的基址偏移上，两半都指向同一槽。
    /// </summary>
    private static SemanticExpression UnwrapInvokeDataHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SmallConstant(part.Arguments[1]) is 0 or 1)
        {
            return Unwrap(part.Arguments[0], assignments);
        }

        return current;
    }

    private static int InvokeDataMethodOffset(InterfaceDispatchFacts layout) =>
        layout.InterfaceOffsetPairSize is 8 or 16
            ? (int)(layout.InterfaceOffsetPairSize / 2)
            : 8;

    private static int? VtableSlot(long offset, InterfaceDispatchFacts layout)
    {
        if (offset < layout.Vtable || layout.InterfaceOffsetPairSize <= 0)
        {
            return null;
        }

        var delta = offset - layout.Vtable;
        if (delta % layout.InterfaceOffsetPairSize == 0)
        {
            var slot = delta / layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? (int)slot : null;
        }

        var methodOffset = InvokeDataMethodOffset(layout);
        if (delta >= methodOffset && (delta - methodOffset) % layout.InterfaceOffsetPairSize == 0)
        {
            var slot = (delta - methodOffset) / layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? (int)slot : null;
        }

        return null;
    }

    private static bool IsKlassOf(
        SemanticExpression expression,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 1
            } klass
            && SameReceiver(klass.Arguments[0], receiver, assignments))
        {
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 2
            } load
            && SameReceiver(load.Arguments[0], receiver, assignments)
            && SmallConstant(load.Arguments[1]) is 0)
        {
            return true;
        }

        // codegen 是 `klass = obj->klass; ldp [klass, #vtable+slot]`。klass 那次
        // load 被前向代换成接收者自己之后，vtable 位移就直接加在实例上。
        // 位移仍须落在画像里的 vtable 槽上（调用方 VtableSlot 已判），不是实例字段。
        // TypeInfo / metadata 句柄不是对象，不能走这条。
        return !IsMetadataUsage(current)
            && SameReceiver(current, receiver, assignments);
    }

    private static bool SameReceiver(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        left = ReceiverObject(left, assignments);
        right = ReceiverObject(right, assignments);
        if (ReceiverKey(left) is { } leftKey
            && ReceiverKey(right) is { } rightKey)
        {
            return leftKey == rightKey;
        }

        return SameExpression(left, right);
    }

    /// <summary>
    /// 引用类型之间的转换（castclass 成功、as 非空）与内联只读字段取值器（<c>InlinedAccessorKind.Getter</c>）都不换对象：
    /// <c>((T)obj).M()</c> 的 klass 从 <c>obj</c> 读，<c>enumerator.Current.M()</c> 的 klass 常仍从内联字段
    /// <c>enumerator._currentValue</c> 读，两边是同一个接收者实例（仅用于接收者同一性判别，不改写发射的接收者表达式）。
    /// </summary>
    private static SemanticExpression ReceiverObject(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        var seen = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        for (var depth = 0; depth < 64 && seen.Add(current); depth++)
        {
            if (TryAsTypeOperand(current, out var operand, out _))
            {
                current = Unwrap(operand, assignments);
                continue;
            }

            if (current is SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: { } inlinedField,
                    Arguments.IsDefaultOrEmpty: true
                } inlinedGetter)
            {
                current = new SemanticExpression.Field(
                    inlinedField,
                    inlinedGetter.Receiver,
                    inlinedGetter.Receiver is null,
                    inlinedGetter.Type,
                    inlinedGetter.Evidence);
                continue;
            }

            break;
        }

        return current;
    }

    private static bool TryMemoryOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression basis,
        out long offset)
    {
        basis = expression;
        offset = 0;
        var current = Unwrap(expression, assignments);
        // 地址先单独算好再读（`add x8, x9, #0x1c8; …; ldr x2, [x8]`）：`load(klass + 位移)` 与 `load(klass, 位移)` 读的是同一格。
        // clang 把几条臂上的虚调用并成一次 `br`、各臂只算槽地址时就是这样（MMLineRendererCircle.DrawCircle 的三个 case），
        // 拆回各臂之后地址仍是一整个和，槽号认不出，三次 DrawCircleX/Y/Z() 留成了 call.indirect。
        if (current is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 1 } single
            && IsMemoryLoad(single.Name)
            && Unwrap(single.Arguments[0], assignments) is SemanticExpression.Binary { Operator: "+" } sum)
        {
            if (SemanticConstants.TryInt64(sum.Right, out offset))
            {
                basis = sum.Left;
                return true;
            }

            if (SemanticConstants.TryInt64(sum.Left, out offset))
            {
                basis = sum.Right;
                return true;
            }

            offset = 0;
            return false;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Arguments.Length: 2
            } load
            || !IsMemoryLoad(load.Name)
            || !SemanticConstants.TryInt64(load.Arguments[1], out offset))
        {
            return false;
        }

        // 2 参读的基址本身若是 `inner + const`（例如 `slotPtr = klass + ((off + 19) << 4) + 312; load.unknown(slotPtr, 8)`），
        // 展开成与 1 参读 `load.compound(slotPtr)` 同口径的 `(inner, 312 + 8)`，避免 IsVtableMethodInfoPair 算出 |8 - 312| = 304。
        if (Unwrap(load.Arguments[0], assignments) is SemanticExpression.Binary { Operator: "+" } twoSum)
        {
            if (SemanticConstants.TryInt64(twoSum.Right, out var innerRight))
            {
                basis = twoSum.Left;
                offset = unchecked(offset + innerRight);
                return true;
            }

            if (SemanticConstants.TryInt64(twoSum.Left, out var innerLeft))
            {
                basis = twoSum.Right;
                offset = unchecked(offset + innerLeft);
                return true;
            }
        }

        basis = load.Arguments[0];
        return true;
    }

    private static bool IsMemoryLoad(string name) =>
        name is "load.unknown" or "load.compound";

    private sealed record FoldPlan(
        IReadOnlyDictionary<int, SemanticBlock> Rewrites);

    /// <summary>
    /// 泛型虚 / 接口调用（il2cpp <c>GenericInterfaceFuncInvoker</c> / <c>GenericVirtualFuncInvoker</c>）内联之后：读 klass、按 <c>M-&gt;slot</c> 算 vtable 项
    /// （接口要先搜 interfaceOffsets，搜不到走慢路径 resolve），<c>mi = GetGenericVirtualMethod(项.method, M)</c>，最后 <c>mi-&gt;virtualMethodPointer(obj, 实参…, mi)</c>。
    /// 名字来自 M，从 klass 读到查找整段都是派发协议，和普通接口调用一样一次跳过，不留给后面各层一条条认。
    /// </summary>
    private FoldPlan? TryPlanGenericVirtualDispatch(
        SemanticMethod method,
        SemanticBlock callBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        if (FindIndirectCall(callBlock) is not { } indirect
            || indirect.Call.Arguments.Length < 3
            || ReceiverKey(indirect.Call.Arguments[0]) is not { } receiverKey
            || LookedUpMethod(indirect.Call, singleAssignments) is null
            || resolver is not INamedMethodResolver named)
        {
            return null;
        }

        // 接口快路径可能已被 InterfaceLookupFastPathFolding 折叠成单条 `call.unknown<interface>(obj, M->klass, M->slot)`，
        // 此时不存在前置 klassLoad 块；直接为该泛型虚/接口调用定名，前奏查表语句交由死局部与 DropSpentGenericVirtualLookups 清理。
        if (FindClosestKlassLoad(callBlock.Id, receiverKey, blocks, predecessors) is not { } klassBlock
            || FindKlassLoadIndex(klassBlock, receiverKey) is not { } klassLoadIndex
            || CollectRegion(klassBlock.Id, callBlock.Id, receiverKey, indirect.Call.Arguments[0], blocks, singleAssignments, assignments) is not { } region
            || HasSideEntry(klassBlock.Id, region, predecessors))
        {
            if (MethodInfoCallFolding.NameGenericVirtualCall(method, indirect.Call, named, abi, t_instanceFields as IStaticFieldLookup) is not { } directCall)
            {
                return null;
            }

            var statementsOf = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.ToBuilder());
            statementsOf[callBlock.Id][indirect.Index] = ReplaceIndirectCall(callBlock.Statements[indirect.Index], directCall);
            var lookupLocal = IsLoadedFromHidden(indirect.Call, singleAssignments);
            var candidates = new HashSet<(int Block, int Index)>();
            var entryLocals = new HashSet<int>();
            if (lookupLocal is { } lookupId
                && singleAssignments.TryGetValue(lookupId, out var lookupDef)
                && lookupDef is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var slotMethod, ..] })
            {
                if (Unwrap(slotMethod, singleAssignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local entryLocal, ..] }
                    && singleAssignments.TryGetValue(entryLocal.Id, out var entryDef)
                    && entryDef is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Interface })
                {
                    entryLocals.Add(entryLocal.Id);
                }

                foreach (var block in method.Blocks)
                {
                    var stmts = statementsOf[block.Id];
                    for (var idx = 0; idx < stmts.Count; idx++)
                    {
                        if (stmts[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                            && (target.Id == lookupId || entryLocals.Contains(target.Id)))
                        {
                            candidates.Add((block.Id, idx));
                        }
                    }
                }
            }

            var removed = DeadBookkeeping(method, statementsOf, candidates);
            var directRewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                if (block.Id != callBlock.Id && !removed.Any(item => item.Block == block.Id))
                {
                    continue;
                }

                var stmts = statementsOf[block.Id];
                for (var idx = stmts.Count - 1; idx >= 0; idx--)
                {
                    if (removed.Contains((block.Id, idx)))
                    {
                        stmts.RemoveAt(idx);
                    }
                }

                directRewritten[block.Id] = new SemanticBlock(block.Id, stmts.ToImmutable(), block.ExceptionSuccessors);
            }

            return new FoldPlan(directRewritten);
        }

        if (MethodInfoCallFolding.NameGenericVirtualCall(method, indirect.Call, named, abi, t_instanceFields as IStaticFieldLookup) is not { } call
            || ArgumentDefinitionsAfterKlassLoad(
                method, klassBlock, klassLoadIndex, region, callBlock.Id, indirect.Index, receiverKey, blocks, singleAssignments, null,
                call.Receiver is { } instance ? [instance, .. call.Arguments] : call.Arguments) is not { } kept)
        {
            return null;
        }

        var rewrittenKlass = new SemanticBlock(
            klassBlock.Id,
            klassBlock.Statements.Take(klassLoadIndex).Concat(kept).ToImmutableArray().Add(
                new SemanticStatement.Branch(callBlock.Id, klassBlock.Statements[klassLoadIndex].Evidence)),
            klassBlock.ExceptionSuccessors);
        return new FoldPlan(new Dictionary<int, SemanticBlock>
        {
            [klassBlock.Id] = rewrittenKlass,
            [callBlock.Id] = ReplaceStatement(callBlock, indirect.Index, ReplaceIndirectCall(callBlock.Statements[indirect.Index], call))
        });
    }

    /// <summary>
    /// 折叠已定名虚调用之前遗留的 Unity 2022.3+ / 6000 懒虚表初始化菱形守卫
    /// （任意偏移 <c>klass-&gt;bitflags2</c> 的 <c>vtable_initialized</c> 位检查与 <c>klass-&gt;vtable[slot].method != null</c> 判空，
    /// 以及冷分支上的 <c>il2cpp_codegen_get_virtual_invoke_data</c> 调用）：
    /// 当快/慢两臂在同一汇合块合流、内部只做纯指针计算与一次虚表查询、且定义出的 <c>VirtualInvokeData*</c> 局部在虚调用折叠后已无存活消费时，
    /// 将守卫条件跳转直接收缩为到汇合块的无条件跳转，严格单调减少块数与语句数（0 重写环）。
    /// </summary>
    private static SemanticMethod CollapseLazyVtableGuards(
        SemanticMethod method,
        InterfaceDispatchFacts? dispatchLayout,
        ref int folded)
    {
        if (dispatchLayout is not { Vtable: > 0 } layout || method.Blocks.Count < 3)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var singleDefs = SingleAssignments(method);

        var readLocals = CollectTransitiveLiveReadLocals(method, out var deadPureStatements);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var guardBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(guardBlock.Id)
                || guardBlock.Statements.IsDefaultOrEmpty
                || guardBlock.Statements[^1] is not SemanticStatement.ConditionalBranch guardBranch
                || !IsLazyVtableGuardCondition(guardBranch.Condition, layout, singleDefs))
            {
                continue;
            }

            if (guardBranch.TrueBlock == guardBranch.FalseBlock)
            {
                rewritten[guardBlock.Id] = StripDeadPureStatementsInBlock(
                    guardBlock with
                    {
                        Statements = guardBlock.Statements.SetItem(
                            guardBlock.Statements.Length - 1,
                            new SemanticStatement.Branch(guardBranch.TrueBlock, guardBranch.Evidence))
                    },
                    deadPureStatements,
                    guardBlock.Id);
                folded++;
                continue;
            }

            if (TryExtractArmReturnExpression(guardBranch.TrueBlock, guardBlock.ExceptionSuccessors, blocks, singleDefs, out var retTrueVal)
                && TryExtractArmReturnExpression(guardBranch.FalseBlock, guardBlock.ExceptionSuccessors, blocks, singleDefs, out var retFalseVal)
                && ((retTrueVal is null && retFalseVal is null)
                    || (retTrueVal is not null && retFalseVal is not null
                        && SameReturnArmExpression(PeelReturnWrapperCasts(retTrueVal), PeelReturnWrapperCasts(retFalseVal)))))
            {
                var preferredTarget = blocks.TryGetValue(guardBranch.FalseBlock, out var fb) && fb.Statements is [.., SemanticStatement.Return]
                    ? guardBranch.FalseBlock
                    : guardBranch.TrueBlock;
                rewritten[guardBlock.Id] = StripDeadPureStatementsInBlock(
                    guardBlock with
                    {
                        Statements = guardBlock.Statements.SetItem(
                            guardBlock.Statements.Length - 1,
                            new SemanticStatement.Branch(preferredTarget, guardBranch.Evidence))
                    },
                    deadPureStatements,
                    guardBlock.Id);
                folded++;
                continue;
            }

            if (!TryMatchLazyVtableRegion(guardBlock.Id, guardBranch, blocks, predecessors, layout, singleDefs, readLocals, out var joinId, out var interior))
            {
                continue;
            }

            if (interior.Any(rewritten.ContainsKey))
            {
                continue;
            }

            var guardStmts = guardBlock.Statements.SetItem(
                guardBlock.Statements.Length - 1,
                new SemanticStatement.Branch(joinId, guardBranch.Evidence));
            rewritten[guardBlock.Id] = StripDeadPureStatementsInBlock(
                guardBlock with { Statements = guardStmts },
                deadPureStatements,
                guardBlock.Id);

            if (blocks.TryGetValue(joinId, out var joinBlock))
            {
                var currentJoin = rewritten.GetValueOrDefault(joinId, joinBlock);
                var strippedJoin = StripDeadPureStatementsInBlock(currentJoin, deadPureStatements, joinId);
                if (!ReferenceEquals(strippedJoin, currentJoin))
                {
                    rewritten[joinId] = strippedJoin;
                }
            }

            folded++;
        }

        var collapsedBlocks = rewritten.Count == 0
            ? method
            : DeadLocalElimination.DropUnusedPureLoads(SemanticReachability.KeepReachable(method, rewritten));

        // Expression-level `ssa.select` / `cselect` lazy vtable guard (`(klass->bitflags2 & 32) == 0 ? load.compound(il2cpp.virtual(obj, slot)) : load.compound(klass + vtableOff)`)
        var exprSingleDefs = rewritten.Count == 0 ? singleDefs : SingleAssignments(collapsedBlocks);
        var selectFolded = 0;
        var withCollapsedSelects = SemanticExpressionMap.Map(collapsedBlocks, expr =>
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var cond, var whenTrue, var whenFalse]
                }
                && IsLazyVtableGuardCondition(cond, layout, exprSingleDefs))
            {
                var slowTrue = Unwrap(whenTrue, exprSingleDefs) is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.unknown",
                        Arguments: [var tSrc, ..]
                    }
                    && IsLazyVtableLookupCall(Unwrap(tSrc, exprSingleDefs));
                var slowFalse = Unwrap(whenFalse, exprSingleDefs) is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.unknown",
                        Arguments: [var fSrc, ..]
                    }
                    && IsLazyVtableLookupCall(Unwrap(fSrc, exprSingleDefs));
                if (slowTrue ^ slowFalse)
                {
                    selectFolded++;
                    return slowTrue ? whenFalse : whenTrue;
                }
            }

            return expr;
        });

        if (selectFolded > 0)
        {
            folded += selectFolded;
            return withCollapsedSelects;
        }

        return collapsedBlocks;
    }

    private static HashSet<int> CollectTransitiveLiveReadLocals(
        SemanticMethod method,
        out HashSet<(int BlockId, int Index)> deadPureStatements)
    {
        deadPureStatements = [];
        var liveReads = CollectAllReadLocalIds(method);
        while (true)
        {
            var added = false;
            foreach (var block in method.Blocks)
            {
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (deadPureStatements.Contains((block.Id, i)))
                    {
                        continue;
                    }

                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local deadTarget, Value: var rhs }
                        && !liveReads.Contains(deadTarget.Id)
                        && !ContainsAnyCallOrSideEffect(rhs))
                    {
                        deadPureStatements.Add((block.Id, i));
                        added = true;
                    }
                }
            }

            if (!added)
            {
                break;
            }

            liveReads = CollectAllReadLocalIds(method, deadPureStatements);
        }

        return liveReads;
    }

    private static SemanticBlock StripDeadPureStatementsInBlock(
        SemanticBlock block,
        HashSet<(int BlockId, int Index)> deadPureStatements,
        int originalBlockId)
    {
        var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
        var changed = false;
        for (var i = 0; i < block.Statements.Length; i++)
        {
            if (deadPureStatements.Contains((originalBlockId, i))
                && block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local })
            {
                changed = true;
                continue;
            }

            kept.Add(block.Statements[i]);
        }

        return changed ? block with { Statements = kept.ToImmutable() } : block;
    }

    private static HashSet<int> CollectAllReadLocalIds(
        SemanticMethod method,
        HashSet<(int BlockId, int Index)>? ignoredStatements = null)
    {
        var reads = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (ignoredStatements?.Contains((block.Id, i)) == true)
                {
                    continue;
                }

                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
                {
                    foreach (var loc in SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>())
                    {
                        reads.Add(loc.Id);
                    }
                }
                else
                {
                    foreach (var loc in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                    {
                        reads.Add(loc.Id);
                    }
                }
            }
        }

        return reads;
    }

    private static bool IsLazyVtableGuardCondition(
        SemanticExpression condition,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        var cur = Unwrap(condition, singleDefs);
        while (cur is SemanticExpression.Unary { Operator: "!" or "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var inner })
        {
            cur = Unwrap(inner, singleDefs);
        }

        if (cur is SemanticExpression.Binary { Operator: "||" or "&&" or "|" or "&", Left: var bLeft, Right: var bRight }
            && IsLazyVtableGuardCondition(bLeft, layout, singleDefs, depth + 1)
            && IsLazyVtableGuardCondition(bRight, layout, singleDefs, depth + 1))
        {
            return true;
        }

        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var sCond, var sTrue, var sFalse] }
            && IsLazyVtableGuardCondition(sCond, layout, singleDefs, depth + 1)
            && ((IsBooleanConstant(sTrue) && IsLazyVtableGuardCondition(sFalse, layout, singleDefs, depth + 1))
                || (IsBooleanConstant(sFalse) && IsLazyVtableGuardCondition(sTrue, layout, singleDefs, depth + 1))))
        {
            return true;
        }

        if (cur is not SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right }
            || (!IsZero(left) && !IsZero(right)))
        {
            return false;
        }

        var tested = Unwrap(IsZero(right) ? left : right, singleDefs);
        while (tested is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var opnd })
        {
            tested = Unwrap(opnd, singleDefs);
        }

        if (tested is SemanticExpression.Binary { Operator: "&", Left: var mLeft, Right: var mRight }
            && (SemanticConstants.TryInt64(mRight, out _) || SemanticConstants.TryInt64(mLeft, out _)))
        {
            var flagLoad = Unwrap(SemanticConstants.TryInt64(mRight, out _) ? mLeft : mRight, singleDefs);
            while (flagLoad is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var innerFlag })
            {
                flagLoad = Unwrap(innerFlag, singleDefs);
            }

            if (TryMemoryOffset(flagLoad, singleDefs, out var klassBase, out var flagOff)
                && flagOff >= 160
                && flagOff < layout.Vtable + 16
                && CanBeVtableKlassBase(klassBase, singleDefs))
            {
                return true;
            }
        }

        if (TryMemoryOffset(tested, singleDefs, out var vtableBase, out var vtableOff)
            && vtableOff >= layout.Vtable)
        {
            var unwrappedBase = Unwrap(vtableBase, singleDefs);
            if (CanBeVtableKlassBase(unwrappedBase, singleDefs))
            {
                return true;
            }

            if (unwrappedBase is SemanticExpression.Binary { Operator: "+", Left: var sumL, Right: var sumR }
                && (CanBeVtableKlassBase(sumL, singleDefs) || CanBeVtableKlassBase(sumR, singleDefs)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryMatchLazyVtableRegion(
        int entryId,
        SemanticStatement.ConditionalBranch entryBranch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        HashSet<int> liveReadsOutside,
        out int joinId,
        out HashSet<int> interior)
    {
        joinId = -1;
        interior = [];

        HashSet<int> ReachFrom(int start)
        {
            var seen = new HashSet<int>();
            var q = new Queue<(int Id, int Depth)>();
            q.Enqueue((start, 0));
            while (q.TryDequeue(out var cur))
            {
                if (cur.Depth > 4 || cur.Id == entryId || !seen.Add(cur.Id) || !blocks.TryGetValue(cur.Id, out var blk))
                {
                    continue;
                }

                foreach (var succ in SemanticReachability.Successors(blk))
                {
                    q.Enqueue((succ, cur.Depth + 1));
                }
            }

            return seen;
        }

        var fromTrue = ReachFrom(entryBranch.TrueBlock);
        var fromFalse = ReachFrom(entryBranch.FalseBlock);
        var common = fromTrue.Intersect(fromFalse).ToList();
        if (common.Count == 0)
        {
            return false;
        }

        foreach (var candidateJoin in common)
        {
            var region = new HashSet<int>();
            var queue = new Queue<int>();
            if (entryBranch.TrueBlock != candidateJoin) queue.Enqueue(entryBranch.TrueBlock);
            if (entryBranch.FalseBlock != candidateJoin) queue.Enqueue(entryBranch.FalseBlock);

            var validTopology = true;
            while (queue.TryDequeue(out var blkId))
            {
                if (blkId == candidateJoin || !region.Add(blkId))
                {
                    continue;
                }

                if (blkId == entryId
                    || region.Count > 4
                    || !blocks.TryGetValue(blkId, out var blk)
                    || !blk.ExceptionSuccessors.SequenceEqual(blocks[entryId].ExceptionSuccessors))
                {
                    validTopology = false;
                    break;
                }

                var succs = SemanticReachability.Successors(blk).Distinct().ToArray();
                if (succs.Length == 0)
                {
                    validTopology = false;
                    break;
                }

                foreach (var s in succs)
                {
                    if (s != candidateJoin)
                    {
                        queue.Enqueue(s);
                    }
                }
            }

            if (!validTopology || region.Count == 0)
            {
                continue;
            }

            if (region.Any(r => predecessors.TryGetValue(r, out var preds) && preds.Any(p => p != entryId && !region.Contains(p))))
            {
                continue;
            }

            var definedInRegion = new HashSet<int>();
            var lookupCalls = 0;
            var statementsOk = true;
            foreach (var r in region)
            {
                var rBlk = blocks[r];
                foreach (var stmt in rBlk.Statements)
                {
                    switch (stmt)
                    {
                        case SemanticStatement.Branch:
                            break;
                        case SemanticStatement.ConditionalBranch innerBr when IsLazyVtableGuardCondition(innerBr.Condition, layout, singleDefs):
                            break;
                        case SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var rhs }:
                            definedInRegion.Add(targetLocal.Id);
                            if (IsLazyVtableLookupExpression(rhs, singleDefs))
                            {
                                lookupCalls++;
                            }
                            else if (ContainsAnyCallOrSideEffect(rhs))
                            {
                                statementsOk = false;
                            }
                            break;
                        default:
                            statementsOk = false;
                            break;
                    }

                    if (!statementsOk || lookupCalls > 1)
                    {
                        break;
                    }
                }

                if (!statementsOk || lookupCalls > 1)
                {
                    break;
                }
            }

            if (!statementsOk || lookupCalls > 1)
            {
                continue;
            }

            if (definedInRegion.Any(liveReadsOutside.Contains))
            {
                continue;
            }

            joinId = candidateJoin;
            interior = region;
            return true;
        }

        return false;
    }

    private static bool SameReturnArmExpression(SemanticExpression? left, SemanticExpression? right)
    {
        if (left is null || right is null)
        {
            return left is null && right is null;
        }

        left = PeelReturnWrapperCasts(left);
        right = PeelReturnWrapperCasts(right);
        if (SemanticDefinitions.StructurallyEqual(left, right))
        {
            return true;
        }

        if (left is SemanticExpression.Call lCall && right is SemanticExpression.Call rCall
            && lCall.Method is { } lm && rCall.Method is { } rm
            && lm == rm
            && lCall.Dispatch == rCall.Dispatch
            && lCall.Arguments.Length == rCall.Arguments.Length
            && SameReturnArmExpression(lCall.Receiver, rCall.Receiver)
            && SameReturnArmExpression(lCall.StructureReturn, rCall.StructureReturn))
        {
            for (var i = 0; i < lCall.Arguments.Length; i++)
            {
                if (!SameReturnArmExpression(lCall.Arguments[i], rCall.Arguments[i]))
                {
                    return false;
                }
            }

            return true;
        }

        return false;
    }

    private static SemanticExpression PeelReturnWrapperCasts(SemanticExpression expr)
    {
        var cur = expr;
        while (true)
        {
            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] })
            {
                cur = inner;
                continue;
            }

            if (cur is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var opnd })
            {
                cur = opnd;
                continue;
            }

            return cur;
        }
    }

    private static bool TryExtractArmReturnExpression(
        int startBlockId,
        ImmutableArray<int> expectedHandlers,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        out SemanticExpression? returnValue)
    {
        returnValue = null;
        var localOverlay = new Dictionary<int, SemanticExpression>();
        var callAssignCount = 0;
        var curId = startBlockId;
        var visited = new HashSet<int>();
        for (var hop = 0; hop < 4; hop++)
        {
            if (!visited.Add(curId)
                || !blocks.TryGetValue(curId, out var blk)
                || blk.Statements.IsDefaultOrEmpty
                || !blk.ExceptionSuccessors.SequenceEqual(expectedHandlers))
            {
                return false;
            }

            SemanticExpression SubstituteLocals(SemanticExpression node) =>
                SemanticExpressionMap.Map(node, sub =>
                {
                    if (sub is SemanticExpression.Local loc)
                    {
                        if (localOverlay.TryGetValue(loc.Id, out var overlaid))
                        {
                            return overlaid;
                        }

                        if (singleDefs.TryGetValue(loc.Id, out var sDef) && !ContainsAnyCallOrSideEffect(sDef))
                        {
                            return sDef;
                        }
                    }

                    return sub;
                });

            for (var i = 0; i < blk.Statements.Length - 1; i++)
            {
                if (blk.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs })
                {
                    return false;
                }

                var subRhs = SubstituteLocals(rhs);
                if (ContainsAnyCallOrSideEffect(subRhs))
                {
                    if (subRhs is SemanticExpression.Call && callAssignCount == 0)
                    {
                        callAssignCount++;
                    }
                    else
                    {
                        return false;
                    }
                }

                localOverlay[tLoc.Id] = subRhs;
            }

            switch (blk.Statements[^1])
            {
                case SemanticStatement.Branch br:
                    curId = br.TargetBlock;
                    continue;
                case SemanticStatement.Return ret:
                    if (ret.Value is null)
                    {
                        return callAssignCount == 0;
                    }

                    var resolvedRet = SubstituteLocals(ret.Value);
                    if (callAssignCount > 0 && !SemanticExpressionWalk.All(resolvedRet).Any(n => n is SemanticExpression.Call))
                    {
                        return false;
                    }

                    returnValue = resolvedRet;
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsBooleanConstant(SemanticExpression expr) =>
        expr is SemanticExpression.Constant { Value: bool or 0 or 1 or 0L or 1L or 0U or 1U or 0UL or 1UL };

    private static bool IsLazyVtableLookupExpression(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        int depth = 0)
    {
        if (depth > 6)
        {
            return false;
        }

        var cur = expr;
        while (cur is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "copy", Operand: var inner })
        {
            cur = inner;
        }

        if (IsLazyVtableLookupCall(cur))
        {
            return true;
        }

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown" or "load.compound_part",
                Operation: null,
                Arguments: [var baseArg, .. var rest]
            }
            && rest.All(a => SemanticConstants.TryInt64(Unwrap(a, singleDefs), out _)))
        {
            var unwrappedBase = baseArg is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def)
                ? def
                : baseArg;
            return IsLazyVtableLookupExpression(unwrappedBase, singleDefs, depth + 1);
        }

        return false;
    }

    private static bool IsLazyVtableLookupCall(SemanticExpression expr) =>
        expr is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "il2cpp.virtual",
            Operation: RuntimeOperation.Virtual,
            Arguments.Length: 2
        }
        || expr is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "il2cpp.virtual",
            Operation: null,
            Arguments.Length: 2
        };

    private static bool ContainsAnyCallOrSideEffect(SemanticExpression expr) =>
        SemanticExpressionWalk.All(expr).Any(node =>
            node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
            || node is SemanticExpression.RuntimeIntrinsic intr
                && (intr.Name.StartsWith("call.", StringComparison.Ordinal)
                    || intr.Operation is not null));

    // ------------------------------------------------------------------ Relocated GenericVirtualLookupNormalization (§4.4 #6)

    internal static SemanticMethod NormalizeGenericVirtualLookups(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SingleGenericLookupDefinitions(method);
        var everyDefinition = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);
        var lookups = new HashSet<int>();
        foreach (var call in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            if (call is { Name: "call.indirect", Arguments.Length: >= 2 }
                && IsLoadedFromHidden(call, definitions) is { } hidden
                && everyDefinition[hidden].ToList() is { Count: > 0 } producers
                && producers.All(definition => definition is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.unknown",
                        Arguments: [var entry, var generic, ..]
                    }
                    && !IsGenericLookupMethodUsage(entry, definitions)
                    && IsGenericLookupMethodUsage(generic, definitions))
                && producers.Any(definition => definition is SemanticExpression.RuntimeIntrinsic { Arguments.Length: > 2 }))
            {
                lookups.Add(hidden);
            }
        }

        if (lookups.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements
                .Select(statement => statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: > 2 } lookup
                } assign && lookups.Contains(target.Id)
                    ? assign with { Value = lookup with { Arguments = lookup.Arguments[..2] } }
                    : statement)
                .ToImmutableArray();
            if (!statements.SequenceEqual(block.Statements))
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    internal static SemanticExpression.RuntimeIntrinsic? LookedUpMethod(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsLoadedFromHidden(call, definitions) is { } hidden
        && definitions.TryGetValue(hidden, out var definition)
        && definition is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var entry, var generic, ..] }
        && !IsGenericLookupMethodUsage(entry, definitions)
        && ThroughGenericLookup(generic, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name } usage
        && name.StartsWith("metadata.method:", StringComparison.Ordinal)
            ? usage
            : null;

    internal static int? IsLoadedFromHidden(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (call.Arguments.Length < 2
            || ThroughGenericLookup(call.Arguments[^1], definitions) is not SemanticExpression.RuntimeIntrinsic { Arguments: [var pointer, ..] } load
            || !load.Name.StartsWith("load.", StringComparison.Ordinal)
            || GenericLookupRoot(pointer, definitions) is not { } root)
        {
            return null;
        }

        for (var index = call.Arguments.Length - 2; index >= 1; index--)
        {
            if (call.Arguments[index] is SemanticExpression.Local hidden
                && GenericLookupRoot(hidden, definitions) == root)
            {
                return root;
            }
        }

        return null;
    }

    private static bool IsGenericLookupMethodUsage(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        ThroughGenericLookup(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static int? GenericLookupRoot(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        int? root = null;
        for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local; depth++)
        {
            root = local.Id;
            if (!definitions.TryGetValue(local.Id, out var definition))
            {
                break;
            }

            expression = definition;
        }

        return root;
    }

    private static SemanticExpression ThroughGenericLookup(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition); depth++)
        {
            expression = definition;
        }

        return expression;
    }

    private static Dictionary<int, SemanticExpression> SingleGenericLookupDefinitions(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!all.TryGetValue(target.Id, out var list))
                {
                    all[target.Id] = list = [];
                }

                list.Add(value);
            }
        }

        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in all)
        {
            if (list.Count == 1)
            {
                definitions[id] = list[0];
            }
        }

        for (var round = 0; round < 3; round++)
        {
            var added = false;
            foreach (var (id, list) in all)
            {
                if (list.Count < 2 || definitions.ContainsKey(id))
                {
                    continue;
                }

                var first = ThroughGenericLookup(list[0], definitions);
                var agree = true;
                for (var index = 1; index < list.Count; index++)
                {
                    var other = ThroughGenericLookup(list[index], definitions);
                    if (!SemanticDefinitions.StructurallyEqual(first, other)
                        && !(first is SemanticExpression.RuntimeIntrinsic { Name: var n1 }
                            && other is SemanticExpression.RuntimeIntrinsic { Name: var n2 }
                            && n1 == n2
                            && n1.StartsWith("metadata.method:", StringComparison.Ordinal)))
                    {
                        agree = false;
                        break;
                    }
                }

                if (agree)
                {
                    definitions[id] = first;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return definitions;
    }

    // ------------------------------------------------------------------ Select-Merged Interface/Virtual Slot Specialization

    private VirtualDispatchFoldingResult SpecializeSelectMergedDispatchSlots(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var vtableLayout = EffectiveVtableLayout(resolver);
        if (vtableLayout is not null)
        {
            AddAgreedMultiAssignments(method, singleAssignments, vtableLayout);
        }

        static (SemanticExpression Condition, int TrueSlot, int FalseSlot)? TryExtractSelectSlots(
            SemanticExpression rawSlot,
            IReadOnlyDictionary<int, SemanticExpression> singles)
        {
            var cur = Unwrap(rawSlot, singles);
            while (cur is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "truncate",
                    Operand: var inner
                })
            {
                cur = Unwrap(inner, singles);
            }

            if (cur is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "cselect" or "ssa.select",
                    Arguments: [var cond, var trueArm, var falseArm]
                }
                && SmallConstant(Unwrap(trueArm, singles)) is { } sTrue
                && SmallConstant(Unwrap(falseArm, singles)) is { } sFalse
                && sTrue != sFalse)
            {
                return (cond, sTrue, sFalse);
            }

            return null;
        }

        SemanticExpression.RuntimeIntrinsic? TraceToResolveIntrinsic(SemanticExpression start)
        {
            var cur = start;
            for (var depth = 0; depth < 8; depth++)
            {
                cur = Unwrap(cur, singleAssignments);
                if (cur is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.compound_part",
                        Arguments.Length: >= 1
                    } compoundLoad)
                {
                    cur = compoundLoad.Arguments[0];
                    continue;
                }

                if (cur is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments.Length: 1 or 2
                    } scalarLoad
                    && (scalarLoad.Arguments.Length == 1
                        || SmallConstant(Unwrap(scalarLoad.Arguments[1], singleAssignments)) is { } disp
                            && (disp == 0 || disp == InvokeDataMethodOffset(vtableLayout))))
                {
                    cur = scalarLoad.Arguments[0];
                    continue;
                }

                if (cur is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.unknown" or "il2cpp.interface" or "il2cpp.virtual"
                    } resolve)
                {
                    return resolve;
                }

                break;
            }

            return null;
        }

        foreach (var callBlock in method.Blocks)
        {
            if (FindIndirectCall(callBlock) is not { } indirect
                || indirect.Call.Arguments.Length < 2
                || TargetsResolvedMethodInfo(indirect.Call, singleAssignments))
            {
                continue;
            }

            var (callIndex, indirectCall) = indirect;
            var receiver = indirectCall.Arguments[0];
            var receiverKey = ReceiverKey(receiver);

            SemanticExpression.RuntimeIntrinsic? resolveIntrinsic = null;
            for (var argIdx = indirectCall.Arguments.Length - 1; argIdx >= 1 && resolveIntrinsic is null; argIdx--)
            {
                resolveIntrinsic = TraceToResolveIntrinsic(indirectCall.Arguments[argIdx]);
            }

            if (resolveIntrinsic is null)
            {
                continue;
            }

            SemanticExpression? cond = null;
            int slotTrue = -1, slotFalse = -1;
            DispatchMethodInfo? infoTrue = null, infoFalse = null;
            var dispatchKind = CallDispatch.Interface;

            if (resolveIntrinsic.Arguments.Length >= 3 && !resolveIntrinsic.CallsResolvedMethod && receiverKey is { } rKey)
            {
                (string Name, TypeKey? Closed)? iface = null;
                if (ReceiverKey(resolveIntrinsic.Arguments[0]) == rKey
                    && InterfaceOf(resolveIntrinsic.Arguments[1], singleAssignments, assignments) is { } named01
                    && TryExtractSelectSlots(resolveIntrinsic.Arguments[2], singleAssignments) is { } sel2)
                {
                    iface = named01;
                    (cond, slotTrue, slotFalse) = sel2;
                }
                else if (TryExtractSelectSlots(resolveIntrinsic.Arguments[0], singleAssignments) is { } sel0
                    && ReceiverKey(resolveIntrinsic.Arguments[1]) == rKey
                    && InterfaceOf(resolveIntrinsic.Arguments[2], singleAssignments, assignments) is { } named12)
                {
                    iface = named12;
                    (cond, slotTrue, slotFalse) = sel0;
                }

                if (iface is { } resolvedIface)
                {
                    infoTrue = resolver.ResolveInterfaceMethod(resolvedIface.Name, slotTrue, method.Method.DeclaringType) is { } rTrue
                        ? Inflate(rTrue, resolvedIface.Closed)
                        : null;
                    infoFalse = resolver.ResolveInterfaceMethod(resolvedIface.Name, slotFalse, method.Method.DeclaringType) is { } rFalse
                        ? Inflate(rFalse, resolvedIface.Closed)
                        : null;
                    dispatchKind = CallDispatch.Interface;
                }
            }
            else if (resolveIntrinsic is { Arguments: [var v0, var v1] }
                && (resolveIntrinsic.Operation == RuntimeOperation.Virtual || resolveIntrinsic.Name == "il2cpp.virtual"))
            {
                if (SameReceiver(v0, receiver, singleAssignments)
                    && TryExtractSelectSlots(v1, singleAssignments) is { } vSel1)
                {
                    (cond, slotTrue, slotFalse) = vSel1;
                }
                else if (TryExtractSelectSlots(v0, singleAssignments) is { } vSel0
                    && SameReceiver(v1, receiver, singleAssignments))
                {
                    (cond, slotTrue, slotFalse) = vSel0;
                }

                if (cond is not null)
                {
                    var declared = ReceiverDeclaredType(
                        receiver,
                        method.Method.DeclaringType,
                        singleAssignments,
                        resolver.InstanceFields,
                        resolver as INamedMethodResolver);
                    infoTrue = ResolveVirtualOnReceiver(receiver, declared, slotTrue, resolver);
                    infoFalse = ResolveVirtualOnReceiver(receiver, declared, slotFalse, resolver);
                    dispatchKind = CallDispatch.Virtual;
                }
            }

            if (cond is null || infoTrue is null || infoFalse is null)
            {
                continue;
            }

            var extras = CollectFramePassedAggregates(method, callBlock, callIndex, singleAssignments, abi);
            if (TryExtractUserArguments(indirectCall, infoTrue, singleAssignments, abi, extras) is not { } argsTrue
                || TryExtractUserArguments(indirectCall, infoFalse, singleAssignments, abi, extras) is not { } argsFalse)
            {
                continue;
            }

            var callTrue = new SemanticExpression.Call(
                infoTrue.Method,
                infoTrue.Name,
                receiver,
                argsTrue,
                dispatchKind,
                infoTrue.ReturnType ?? indirectCall.Type,
                indirectCall.Evidence,
                infoTrue.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(infoTrue.ReturnType, indirectCall.StructureReturn, abi));
            var callFalse = new SemanticExpression.Call(
                infoFalse.Method,
                infoFalse.Name,
                receiver,
                argsFalse,
                dispatchKind,
                infoFalse.ReturnType ?? indirectCall.Type,
                indirectCall.Evidence,
                infoFalse.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(infoFalse.ReturnType, indirectCall.StructureReturn, abi));

            var originalStatement = callBlock.Statements[callIndex];
            var stmtTrue = ReplaceIndirectCall(originalStatement, callTrue);
            var stmtFalse = ReplaceIndirectCall(originalStatement, callFalse);

            // Prune dead invoke-data bookkeeping (`obj = call.unknown(...)`, `obj2 = load.unknown(obj, 0L)`, `slot = cselect(...)`).
            var statementsOf = method.Blocks.ToDictionary(b => b.Id, b => b.Statements.ToBuilder());
            statementsOf[callBlock.Id][callIndex] = stmtTrue;
            var candidates = new HashSet<(int Block, int Index)>();
            foreach (var b in method.Blocks)
            {
                for (var idx = 0; idx < b.Statements.Length; idx++)
                {
                    if (b.Id == callBlock.Id && idx == callIndex)
                    {
                        continue;
                    }

                    if (b.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs }
                        && (ReferenceEquals(rhs, resolveIntrinsic)
                            || TraceToResolveIntrinsic(rhs) is { } traced && ReferenceEquals(traced, resolveIntrinsic)
                            || rhs is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" } selRhs
                                && SemanticExpressionWalk.All(resolveIntrinsic).Any(n => ReferenceEquals(n, selRhs))))
                    {
                        candidates.Add((b.Id, idx));
                    }
                }
            }

            // Ensure locals read by stmtFalse or cond are never treated as dead.
            var protectedLocals = SemanticExpressionWalk.All(stmtFalse)
                .Concat(SemanticExpressionWalk.All(cond))
                .OfType<SemanticExpression.Local>()
                .Select(l => l.Id)
                .ToHashSet();
            var removable = DeadBookkeeping(method, statementsOf, candidates);
            removable.RemoveWhere(pos =>
                statementsOf[pos.Block][pos.Index] is SemanticStatement.Assign { Target: SemanticExpression.Local tgt }
                && protectedLocals.Contains(tgt.Id));

            var cleanedCallIndex = callIndex;
            var updatedBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var b in method.Blocks)
            {
                var builder = statementsOf[b.Id];
                var changedBlk = false;
                for (var idx = builder.Count - 1; idx >= 0; idx--)
                {
                    if (removable.Contains((b.Id, idx)))
                    {
                        builder.RemoveAt(idx);
                        changedBlk = true;
                        if (b.Id == callBlock.Id && idx < cleanedCallIndex)
                        {
                            cleanedCallIndex--;
                        }
                    }
                }

                if (changedBlk && b.Id != callBlock.Id)
                {
                    updatedBlocks[b.Id] = new SemanticBlock(b.Id, builder.ToImmutable(), b.ExceptionSuccessors);
                }
            }

            var cleanedCallStatements = statementsOf[callBlock.Id].ToImmutable();
            var nextBlockId = method.Blocks.Max(b => b.Id) + 1;
            var trueBlockId = nextBlockId++;
            var falseBlockId = nextBlockId++;

            var headStatements = cleanedCallStatements[..cleanedCallIndex]
                .Add(new SemanticStatement.ConditionalBranch(cond, trueBlockId, falseBlockId, indirectCall.Evidence));
            updatedBlocks[callBlock.Id] = new SemanticBlock(callBlock.Id, headStatements, callBlock.ExceptionSuccessors);

            var addedBlocks = new List<SemanticBlock>(3);
            var isTerminalCallStmt = cleanedCallIndex == cleanedCallStatements.Length - 1
                && originalStatement is SemanticStatement.Return or SemanticStatement.Throw or SemanticStatement.ConditionalBranch;
            if (isTerminalCallStmt)
            {
                addedBlocks.Add(new SemanticBlock(trueBlockId, [stmtTrue], callBlock.ExceptionSuccessors));
                addedBlocks.Add(new SemanticBlock(falseBlockId, [stmtFalse], callBlock.ExceptionSuccessors));
            }
            else
            {
                var tailBlockId = nextBlockId++;
                addedBlocks.Add(new SemanticBlock(
                    trueBlockId,
                    [stmtTrue, new SemanticStatement.Branch(tailBlockId, indirectCall.Evidence)],
                    callBlock.ExceptionSuccessors));
                addedBlocks.Add(new SemanticBlock(
                    falseBlockId,
                    [stmtFalse, new SemanticStatement.Branch(tailBlockId, indirectCall.Evidence)],
                    callBlock.ExceptionSuccessors));
                addedBlocks.Add(new SemanticBlock(
                    tailBlockId,
                    cleanedCallStatements[(cleanedCallIndex + 1)..],
                    callBlock.ExceptionSuccessors));
            }

            var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
            {
                EntryBlockId = method.EntryBlockId
            };
            foreach (var b in method.Blocks)
            {
                rebuilt.AddBlock(updatedBlocks.GetValueOrDefault(b.Id, b));
            }

            foreach (var added in addedBlocks)
            {
                rebuilt.AddBlock(added);
            }

            rebuilt.CopyMetadataFrom(method, copyDiagnostics: true);
            var reachable = SemanticReachability.KeepReachable(rebuilt, new Dictionary<int, SemanticBlock>());
            var more = SpecializeSelectMergedDispatchSlots(reachable, resolver, abi);
            return new VirtualDispatchFoldingResult(more.Method, 1 + more.Folded);
        }

        return new VirtualDispatchFoldingResult(method, 0);
    }
}
