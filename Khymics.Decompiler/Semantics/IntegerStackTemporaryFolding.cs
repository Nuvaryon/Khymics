using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 帧上反复读写的 4 字节整数收成一颗局部。
///
/// <c>str w</c> 把循环下标溅在 <c>sp+N</c>，比较、左移、再 <c>str</c> 回去。
/// 这不是值类型槽，也不是 8 字节指针。收成 <c>i = init; i = i + 1</c> 之后，
/// 定义收集会丢掉自引用的递推，不会把每轮的 <c>i</c> 换成初值。
/// AAPCS64 上 2020–6000 的栈临时都是这个形状。
/// </summary>
public static class IntegerStackTemporaryFolding
{
    private const int CellBytes = 4;

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var slots = Collect(method, definitions);
        if (slots.Count == 0)
        {
            return method;
        }

        var nextId = NextLocalId(method);
        var locals = new Dictionary<(int Base, long Offset), SemanticExpression.Local>(slots.Count);
        foreach (var (key, slot) in slots)
        {
            var width = slot.Wide ? 64 : 32;
            locals[key] = new SemanticExpression.Local(
                nextId++,
                null,
                new TypeConstraint.Integer(width, Signedness.Signed, slot.Evidence),
                slot.Evidence);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TrySlot(store, definitions, out var key)
                    && locals.TryGetValue(key, out var local))
                {
                    changed = true;
                    statements.Add(new SemanticStatement.Assign(
                        local,
                        Rewrite(store.Arguments[0], locals, definitions),
                        store.Evidence));
                    continue;
                }

                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(expression, locals, definitions));
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private sealed class Slot
    {
        public bool HasNarrowStore;
        public bool HasLoad;
        public bool Wide;
        public bool Rejected;
        public EvidenceSet Evidence = EvidenceSet.Empty;
    }

    private static Slot SlotFor(Dictionary<(int Base, long Offset), Slot> slots, (int Base, long Offset) key)
    {
        if (!slots.TryGetValue(key, out var slot))
        {
            slot = new Slot();
            slots[key] = slot;
        }

        return slot;
    }

    private static Dictionary<(int Base, long Offset), Slot> Collect(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var slots = new Dictionary<(int Base, long Offset), Slot>();
        var blockedBases = new HashSet<int>();
        // 帧上每一次访存盖住的字节（基址局部、起点、宽度）：成对的读写、宽读写也在内。
        var accesses = new List<(int Base, long Offset, int Width)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic written
                && FrameAccess(written.Name, written.Arguments, written.AccessWidth, definitions) is { } storeAccess)
            {
                accesses.Add(storeAccess);
            }

            if (statement is SemanticStatement.StoreIntrinsic stored
                && TryMemory(stored.Name, stored.Arguments, out var storeAddress, out var storeOffset, out var storedValue)
                && storeAddress is SemanticExpression.Local storeBasis
                && definitions.TryGetValue(storeBasis.Id, out var storeDefined)
                && FramePointerAddressFolding.IsFrameAddress(storeDefined))
            {
                if (storeOffset is null)
                {
                    blockedBases.Add(storeBasis.Id);
                }
                else if (storedValue is not null)
                {
                    var key = (storeBasis.Id, storeOffset.Value);
                    var slot = SlotFor(slots, key);
                    slot.Evidence = storedValue.Evidence;
                    if (storedValue.Type is TypeConstraint.Integer { Width: <= 32 })
                    {
                        slot.HasNarrowStore = true;
                    }
                    else if (storedValue.Type is TypeConstraint.Integer { Width: > 32 })
                    {
                        slot.Wide = true;
                    }

                    if (!IsIntegerTemporary(storedValue, key, definitions))
                    {
                        slot.Rejected = true;
                    }

                    NoteOverlap(slots, storeBasis.Id, storeOffset.Value, storedValue);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic read
                    && FrameAccess(read.Name, read.Arguments, read.AccessWidth, definitions) is { } loadAccess)
                {
                    accesses.Add(loadAccess);
                }

                if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
                    || !TryMemory(intrinsic.Name, intrinsic.Arguments, out var address, out var offset, out _))
                {
                    continue;
                }

                if (address is not SemanticExpression.Local basis
                    || !definitions.TryGetValue(basis.Id, out var defined)
                    || !FramePointerAddressFolding.IsFrameAddress(defined))
                {
                    continue;
                }

                if (offset is null)
                {
                    blockedBases.Add(basis.Id);
                    continue;
                }

                var key = (basis.Id, offset.Value);
                var slot = SlotFor(slots, key);
                slot.HasLoad = true;
                if (intrinsic.Type is TypeConstraint.Integer { Width: > 32 })
                {
                    slot.Wide = true;
                }
            }
        }

        foreach (var key in slots.Keys.ToArray())
        {
            var slot = slots[key];
            if (!slot.HasNarrowStore || !slot.HasLoad || slot.Rejected || blockedBases.Contains(key.Base))
            {
                slots.Remove(key);
            }
        }

        DropOverlaps(slots);
        DropSharedBytes(slots, accesses);
        DropAddressUses(method, slots, definitions);
        return slots;
    }

    /// <summary>
    /// 这一格的字节还被别的访存碰到：成对读写的一路（<c>ldp w12, w9, [sp, #0x78]</c> 的第二路读的就是 +0x7c 那一格）、
    /// 从别的位移起盖过来的宽读写。把这一格的 4 字节读写单独收成局部之后，那些访存读到的还是帧上的字节——写已经搬走了，
    /// 留下一次没有定义的读（spine MeshGenerator 的 <c>current.forceSeparate</c>：存进元素的那一路成对读成了「未定义局部值」，
    /// 以前被声明处的 default 盖成恒 false）。这样的格不收，留给按字节认帧变量的那一趟连同成对读写一起认。
    /// </summary>
    private static void DropSharedBytes(
        Dictionary<(int Base, long Offset), Slot> slots,
        List<(int Base, long Offset, int Width)> accesses)
    {
        foreach (var key in slots.Keys.ToArray())
        {
            var cell = slots[key].Wide ? 8 : CellBytes;
            if (accesses.Any(access =>
                    access.Base == key.Base
                    && RangesOverlap(key.Offset, cell, access.Offset, access.Width)
                    && (access.Offset != key.Offset || access.Width > cell)))
            {
                slots.Remove(key);
            }
        }
    }

    /// <summary>一次帧访存（单路或成对的读 / 写，基址是帧地址局部、位移是常数）盖住的字节；不是这样的访存为 null。</summary>
    private static (int Base, long Offset, int Width)? FrameAccess(
        string name,
        ImmutableArray<SemanticExpression> arguments,
        int accessWidth,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var (address, displacement, fallback) = name switch
        {
            "load.unknown" when arguments.Length == 2 => (arguments[0], arguments[1], 0),
            "store.unknown" when arguments.Length == 3 => (arguments[1], arguments[2], 0),
            // 成对读写没记宽度时按两个寄存器字算（宁可多盖）。
            "load.compound" when arguments.Length == 2 => (arguments[0], arguments[1], 16),
            "store.compound" when arguments.Length == 4 => (arguments[2], arguments[3], 16),
            _ => (null, null, 0)
        };
        if (address is not SemanticExpression.Local basis
            || displacement is null
            || !SemanticConstants.TryInt64(displacement, out var offset)
            || !definitions.TryGetValue(basis.Id, out var defined)
            || !FramePointerAddressFolding.IsFrameAddress(defined))
        {
            return null;
        }

        var width = accessWidth > 0 ? accessWidth : fallback;
        return width > 0 ? (basis.Id, offset, width) : null;
    }

    /// <summary>
    /// 初值是 32 位整数，或者就是这颗槽自己加一个常数。
    /// 8 字节裸局部是保存的指针寄存器，不收。
    /// </summary>
    private static bool IsIntegerTemporary(
        SemanticExpression value,
        (int Base, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        value = PeelIntegerCast(value);
        if (value.Type is not TypeConstraint.Integer)
        {
            return false;
        }

        if (IsSlotUpdate(value, slot, definitions))
        {
            return true;
        }

        return value.Type is TypeConstraint.Integer { Width: <= 32 }
            && !ReadsSlot(value, slot, definitions);
    }

    private static bool IsSlotUpdate(
        SemanticExpression value,
        (int Base, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        value = PeelIntegerCast(value);
        if (value is not SemanticExpression.Binary { Operator: "+" or "-" or "+f" } binary)
        {
            return ReadsSlot(value, slot, definitions)
                && value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" };
        }

        var left = PeelIntegerCast(binary.Left);
        var right = PeelIntegerCast(binary.Right);
        return ReadsSlot(left, slot, definitions) && SemanticConstants.TryInt64(right, out _)
            || ReadsSlot(right, slot, definitions) && SemanticConstants.TryInt64(left, out _);
    }

    private static SemanticExpression PeelIntegerCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "truncate" or "sign_extend" or "zero_extend" or "cast"
                    or "int_convert" or "uint_convert" or "copy",
                Operand: var operand
            })
        {
            expression = operand;
        }

        return expression;
    }

    private static bool ReadsSlot(
        SemanticExpression expression,
        (int Base, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } intrinsic
                && TrySlotLoad(intrinsic, out var key)
                && key == slot)
            {
                return true;
            }

            if (node is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } loaded
                && TrySlotLoad(loaded, out var loadedKey)
                && loadedKey == slot)
            {
                return true;
            }
        }

        return false;
    }

    private static void NoteOverlap(
        Dictionary<(int Base, long Offset), Slot> slots,
        int basis,
        long offset,
        SemanticExpression value)
    {
        var width = value.Type is TypeConstraint.Integer { Width: <= 32 } ? CellBytes : 8;
        foreach (var (key, slot) in slots)
        {
            if (key.Base != basis || key.Offset == offset)
            {
                continue;
            }

            if (RangesOverlap(key.Offset, CellBytes, offset, width))
            {
                slot.Rejected = true;
            }
        }
    }

    private static void DropOverlaps(Dictionary<(int Base, long Offset), Slot> slots)
    {
        var keys = slots.Keys.ToArray();
        foreach (var left in keys)
        {
            foreach (var right in keys)
            {
                if (left.Base == right.Base
                    && left.Offset != right.Offset
                    && RangesOverlap(left.Offset, CellBytes, right.Offset, CellBytes))
                {
                    slots.Remove(left);
                    slots.Remove(right);
                }
            }
        }
    }

    private static bool RangesOverlap(long left, int leftBytes, long right, int rightBytes) =>
        left < right + rightBytes && right < left + leftBytes;

    private static void DropAddressUses(
        SemanticMethod method,
        Dictionary<(int Base, long Offset), Slot> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (slots.Count == 0)
        {
            return;
        }

        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            // 这一格的地址算出来了（invoker 的 ret 槽 `x4 = fp - 12`、实参数组里的 `&i`）：别人能经它写这一格，读到的不一定是这里写的那颗值。
            if (TakenSlot(expression) is { } taken)
            {
                slots.Remove(taken);
                continue;
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
                || !TryMemory(intrinsic.Name, intrinsic.Arguments, out var address, out _, out _))
            {
                continue;
            }

            foreach (var key in slots.Keys.ToArray())
            {
                if (address is not null && ReadsSlot(address, key, definitions))
                {
                    slots.Remove(key);
                }
            }
        }
    }

    /// <summary>形如 <c>基址 ± 常数</c> 的算式指向的那一格。</summary>
    private static (int Base, long Offset)? TakenSlot(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local basis } add
                when SemanticConstants.TryInt64(add.Right, out var offset) => (basis.Id, offset),
            SemanticExpression.Binary { Operator: "+", Right: SemanticExpression.Local basis } add
                when SemanticConstants.TryInt64(add.Left, out var offset) => (basis.Id, offset),
            SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local basis } subtract
                when SemanticConstants.TryInt64(subtract.Right, out var offset) => (basis.Id, unchecked(-offset)),
            _ => null
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression.Local> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        return SemanticExpressionRewrite.Expression(
            expression,
            node => node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } intrinsic
                && TrySlotLoad(intrinsic, out var key)
                && locals.TryGetValue(key, out var local)
                && definitions.TryGetValue(key.Base, out var defined)
                && FramePointerAddressFolding.IsFrameAddress(defined)
                    ? local
                    : node);
    }

    private static bool TrySlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int Base, long Offset) key)
    {
        key = default;
        return TryMemory(store.Name, store.Arguments, out var address, out var offset, out _)
            && offset is long displacement
            && address is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && FramePointerAddressFolding.IsFrameAddress(defined)
            && (key = (local.Id, displacement)) is var _;
    }

    private static bool TrySlotLoad(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        out (int Base, long Offset) key)
    {
        key = default;
        return intrinsic.Name == "load.unknown"
            && TryMemory(intrinsic.Name, intrinsic.Arguments, out var address, out var offset, out _)
            && offset is long displacement
            && address is SemanticExpression.Local local
            && (key = (local.Id, displacement)) is var _;
    }

    /// <summary>
    /// 地址是帧局部、位移是常数时记下这一格。位移不是常数就让调用方封掉整颗基址。
    /// 返回的 value 只在 store 上有意义。
    /// </summary>
    private static bool TryMemory(
        string name,
        ImmutableArray<SemanticExpression> arguments,
        out SemanticExpression? address,
        out long? offset,
        out SemanticExpression? value)
    {
        address = null;
        offset = null;
        value = null;
        switch (name)
        {
            case "load.unknown" when arguments.Length == 2:
                address = arguments[0];
                offset = SemanticConstants.TryInt64(arguments[1], out var loadOffset) ? loadOffset : null;
                return address is SemanticExpression.Local;
            case "store.unknown" when arguments.Length == 3:
                value = arguments[0];
                address = arguments[1];
                offset = SemanticConstants.TryInt64(arguments[2], out var storeOffset) ? storeOffset : null;
                return address is SemanticExpression.Local;
            case "load.compound" or "store.compound" or "load.compound_part" or "store.compound_part":
                address = arguments.Length == 0 ? null : arguments[0];
                return false;
            default:
                return false;
        }
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local && local.Id > max)
            {
                max = local.Id;
            }
        }

        return max + 1;
    }
}
