using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

internal static partial class FrameSlotPromotion
{
    private sealed record Slot(int Width, TypeConstraint Type, EvidenceSet Evidence);

    /// <summary>
    /// 选可提升的槽：同偏移所有访问宽度一致、种类一致、至少读过一次；与之重叠的别的访问只允许是
    /// 能恰好按候选槽拆开的清零写；整个槽在最小外泄偏移之前。剔除会影响清零写能否拆开，迭代到稳定。
    /// </summary>
    /// <param name="derived">参与过解不成「基址 + 常数」的地址运算的帧基址（<c>sp' = 基址 - 变量</c>）：算出来的地址可能落在基址以下。</param>
    private static Dictionary<(int Base, long Offset), Slot> Plan(
        List<Access> accesses,
        Dictionary<int, List<(long Start, long End)>> escapes,
        IReadOnlyDictionary<int, long> derivedCeiling)
    {
        var dead = DeadBytes(accesses, escapes);
        var candidates = new Dictionary<(int Base, long Offset), Slot>();
        foreach (var group in accesses.GroupBy(access => (access.Base, access.Offset)))
        {
            var items = group.ToList();
            var loads = items.Where(item => item.IsLoad).ToList();
            // 槽宽取自读（指令宽度）；同偏移上更宽的清零写（str xzr 一次清两个槽）交给下面的铺满检查。
            // 槽的类型取自任何一次带类型的访问（常是那次写）；若所有非零访问都因循环 csel 自引用仍未定型，
            // 同宽的清零写（str wzr/xzr）给出了精确宽度与整数种类，打破循环定型死锁。
            var width0 = loads.Count > 0 ? loads[0].Width : null;
            var typed = width0 is { } exactWidth
                ? items.FirstOrDefault(item => !item.IsZeroStore && KindOf(item.Type) is not null && Width(item.Type) == exactWidth)
                : default;
            if (typed.Type is null)
            {
                typed = items.FirstOrDefault(item => !item.IsZeroStore && KindOf(item.Type) is not null);
            }
            if (typed.Type is null && width0 is { } fallbackWidth)
            {
                typed = items.FirstOrDefault(item => item.IsZeroStore && item.Width == fallbackWidth && KindOf(item.Type) is not null);
            }
            // 只有读、没有任何写碰到这一格：IL2CPP 的代码不会读没初始化的栈，写一定有，只是这趟没认出来（宽读被收窄之后的那次
            // `str q0, [sp, #124]` 盖住后面三格）。提升了就是读一颗从没赋过值的局部（TextCore UpdateGlyphAdjustmentRecords 的
            // m_XAdvance / m_YAdvance 成了未定义局部值）。留着访存。
            var slotEnd = group.Key.Offset + ((loads.Count > 0 ? loads[0].Width : null) ?? 8);
            if (!accesses.Any(access => access.Base == group.Key.Base
                    && !access.IsLoad
                    && access.Offset < slotEnd
                    && access.Offset + (access.Width ?? 8) > group.Key.Offset))
            {
                continue;
            }

            if (loads.Count == 0
                || loads[0].Width is not { } width
                || items.Any(item => !item.CanRewrite)
                || items.Any(item => item.Width != width && !(item.IsZeroStore && item.Width > width))
                || (derivedCeiling.TryGetValue(group.Key.Base, out var ceiling) && group.Key.Offset < ceiling)
                || typed.Type is null
                || KindOf(typed.Type) is not { } kind
                || Width(typed.Type) is { } typedWidth && typedWidth != width && kind != SlotKind.Integer
                || items.Any(item => !item.IsZeroStore && KindOf(item.Type) is { } other && other != kind))
            {
                continue;
            }

            // 整数槽按指令宽度定型：16 字节 q 寄存器槽不能被较窄的 i64 写降宽成 8 字节。
            var slotType = kind == SlotKind.Integer
                && Width(typed.Type) is { } narrowedWidth
                && narrowedWidth < width
                    ? new TypeConstraint.Integer(width * 8, Signedness.Unknown, typed.Evidence)
                    : typed.Type;
            candidates[group.Key] = new Slot(width, slotType, typed.Evidence);
        }

        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (key, slot) in candidates.ToList())
            {
                var end = key.Offset + slot.Width;
                var blocked = Escaped(escapes, key.Base, key.Offset, end);
                foreach (var access in accesses)
                {
                    if (blocked)
                    {
                        break;
                    }

                    if (access.Base != key.Base || (access.Offset == key.Offset && access.Width == slot.Width))
                    {
                        continue;
                    }

                    var accessEnd = access.Offset + (access.Width ?? 8);
                    var overlaps = access.Offset < end && accessEnd > key.Offset;
                    blocked = overlaps && !(access.IsZeroStore && access.Width is { } zeroWidth
                        && Tile(candidates, key.Base, access.Offset, zeroWidth, dead) is not null);
                }

                if (blocked)
                {
                    candidates.Remove(key);
                    changed = true;
                }
            }
        }

        return candidates;
    }

    /// <summary>
    /// 清零写 <c>[start, start+width)</c> 按候选槽拆开：候选槽首尾相接；槽之间的空隙必须是死字节
    /// （没有读、没有非零写，也不在外泄指针够得着的范围）——那段清零不可观察，直接丢掉。
    /// 拆不开返回 null。
    /// </summary>
    private static List<(int Base, long Offset)>? Tile(
        Dictionary<(int Base, long Offset), Slot> candidates,
        int frame,
        long start,
        int width,
        Func<int, long, long, bool> dead)
    {
        var end = start + width;
        var tiles = new List<(int Base, long Offset)>();
        for (var cursor = start; cursor < end;)
        {
            if (candidates.TryGetValue((frame, cursor), out var slot))
            {
                tiles.Add((frame, cursor));
                cursor += slot.Width;
                if (cursor > end)
                {
                    return null;
                }

                continue;
            }

            var next = candidates.Keys
                .Where(key => key.Base == frame && key.Offset > cursor && key.Offset < end)
                .Select(key => key.Offset)
                .DefaultIfEmpty(end)
                .Min();
            if (!dead(frame, cursor, next))
            {
                return null;
            }

            cursor = next;
        }

        return tiles;
    }

    /// <summary><c>[from, to)</c> 是死字节：没有读与非零写落在里面，外泄指针也够不着。</summary>
    private static Func<int, long, long, bool> DeadBytes(List<Access> accesses, Dictionary<int, List<(long Start, long End)>> escapes) =>
        (frame, from, to) =>
            !Escaped(escapes, frame, from, to)
            && !accesses.Any(access => access.Base == frame
                && !access.IsZeroStore
                && access.Offset < to
                && access.Offset + (access.Width ?? 8) > from);

    private static SemanticExpression Zero(TypeConstraint type, EvidenceSet evidence) => type switch
    {
        TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0.0, type, evidence),
        TypeConstraint.Float => new SemanticExpression.Constant(0.0f, type, evidence),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef =>
            new SemanticExpression.Constant(null, type, evidence),
        _ => new SemanticExpression.Constant(0L, type, evidence)
    };
}
