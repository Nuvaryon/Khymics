using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 引擎一的帧区域：把只按固定偏移、固定宽度读写、地址不外泄的帧槽 <c>[帧基址 + o]</c> 提升成局部（mem2reg）。
///
/// 值类型上的实例调用要 this 的地址（<c>i.ToString()</c>），clang 就把 <c>i</c> 留在栈上；out/ref 实参、
/// 小结构体临时量同理。槽是否可提升只看访问集合，不看指令形状：
/// 同一偏移的读写宽度、种类一致且至少读过一次；没有别的访问与之重叠（整片清零的 <c>str xzr</c>
/// 能恰好拆成若干候选槽的除外）；外泄到偏移 e 的帧地址可能被写 <c>[e, ∞)</c>，槽必须整个在 e 之前。
/// 基址以下的格子（分两步开帧时的下半段；<see cref="FrameVariableRecovery"/> 按到达定义拆网时搬到帧底下的那些网）只有从基址上
/// 减出来的地址够得着：基址参与过解不成「基址 + 常数」的地址运算（运行期大小的 alloca）时不提升，否则和基址以上的格子一样看。
/// 方法里有 ≥8 实参的调用时整体不做：AAPCS64 第 9 个起的实参在 <c>[sp, …)</c>，被调方隐式读取。
/// </summary>
internal static partial class FrameSlotPromotion
{
    /// <summary>所有已知相对入口 sp 固定偏移的帧基址统一折算到同一个 SP0 坐标系下，消除多段 sub sp 别名盲区。</summary>
    private const int CanonicalSp0Base = -1;

    private readonly record struct Access(
        int Base,
        long Offset,
        int? Width,
        bool IsLoad,
        bool IsZeroStore,
        TypeConstraint Type,
        EvidenceSet Evidence,
        bool CanRewrite = true);

    public static SemanticMethod Apply(SemanticMethod method, ref int folded, IInstanceFieldLookup? lookup = null)
    {
        var facts = new AccessPathFacts(method);
        var definitions = SemanticDefinitions.Collect(method);
        var bases = new HashSet<int>();
        var baseOffsets = new Dictionary<int, long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                && facts.AssignCount(local.Id) == 1
                && FramePointerAddressFolding.IsLostStackAllocation(value))
            {
                bases.Add(local.Id);
                if (FramePointerAddressFolding.StackAllocationOffset(value, definitions) is { } allocated)
                {
                    baseOffsets[local.Id] = allocated;
                }
            }
        }

        if (bases.Count == 0)
        {
            return method;
        }

        var traceFrame = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1";
        // 出参区：仍会经被调方入口 sp 读的那几格（还等着填的栈实参占位、目标未知的调用）不提升——写在那里的是实参。
        // 栈实参已经绑进调用的不再读出参区（以前凡有 ≥8 实参的调用就整方法不做）。
        var outgoing = OutgoingSlots(bases, baseOffsets, StackArgumentBinding.OutgoingReads(method, definitions));

        var evaluator = new AddressEvaluator(facts);
        var accesses = new List<Access>();
        var escapes = new Dictionary<int, List<(long Start, long End)>>();
        var derived = new Dictionary<int, long>();
        var tokens = PairTokens(method, bases, baseOffsets, evaluator, facts);
        var scanner = new Scanner(bases, baseOffsets, evaluator, facts, accesses, escapes, derived, lookup, method.Method.DeclaringType, tokens);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            scanner.Statement(statement);
        }

        var slots = Plan(accesses, escapes, derived);
        foreach (var key in slots.Keys.ToArray())
        {
            if (outgoing.TryGetValue(key.Base, out var reserved)
                && reserved.Any(range => key.Offset < range.End && range.Start < key.Offset + Math.Max(slots[key].Width, 1)))
            {
                slots.Remove(key);
            }
        }

        if (traceFrame)
        {
            Console.Error.WriteLine($"[frame] {method.Method.Name} escapes={string.Join(",", escapes.Values.SelectMany(list => list).Select(range => range.End == long.MaxValue ? $"{range.Start}+" : $"[{range.Start},{range.End})"))} promoted={slots.Count}");
            foreach (var group in accesses.GroupBy(a => (a.Base, a.Offset)).OrderBy(g => g.Key.Offset))
            {
                Console.Error.WriteLine(
                    $"[frame]   +{group.Key.Offset} {(slots.ContainsKey(group.Key) ? "OK " : "-- ")}"
                    + string.Join(" ", group.Select(a => $"{(a.IsLoad ? "L" : a.IsZeroStore ? "Z" : "S")}{a.Width?.ToString() ?? "?"}:{KindOf(a.Type)?.ToString() ?? a.Type.GetType().Name}")));
            }
        }
        if (slots.Count == 0)
        {
            return method;
        }

        var next = NextLocalId(method);
        var locals = slots.ToDictionary(
            entry => entry.Key,
            entry => new SemanticExpression.Local(next++, null, entry.Value.Type, entry.Value.Evidence));
        // 成对读的每条已提升 lane 在读点上抄进一颗新局部：lane 是读那一刻的值，之后再写这一槽不影响它。
        var lanes = new Dictionary<(int Token, long Lane), SemanticExpression.Local>();
        foreach (var (token, pair) in tokens)
        {
            foreach (var (lane, _) in pair.Lanes)
            {
                if (slots.TryGetValue((pair.Base, pair.Offset + lane * pair.LaneWidth), out var slot) && slot.Width == pair.LaneWidth)
                {
                    lanes[(token, lane)] = new SemanticExpression.Local(next++, null, slot.Type, slot.Evidence);
                }
            }
        }

        var dead = DeadBytes(accesses, escapes);
        var count = new int[1];
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.SelectMany(statement =>
                Rewrite(statement, bases, baseOffsets, evaluator, slots, locals, tokens, lanes, dead, count, lookup, method.Method.DeclaringType))]
        }).ToList();
        folded += count[0];
        return count[0] == 0 ? method : AccessPathFolding.WithBlocks(method, blocks);
    }

    /// <summary>
    /// 出参区字节区间（相对入口 sp，<see cref="StackArgumentBinding.OutgoingReads"/>）换算到各个帧基址上：
    /// 已知固定偏移的帧基址已统一到 <see cref="CanonicalSp0Base"/>（即直接按 SP0 相对区间登记）。
    /// </summary>
    private static Dictionary<int, List<(long Start, long End)>> OutgoingSlots(
        HashSet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        IReadOnlyList<(long Start, long End)> reads)
    {
        var result = new Dictionary<int, List<(long Start, long End)>>();
        if (reads.Count == 0)
        {
            return result;
        }

        if (baseOffsets.Count > 0)
        {
            result[CanonicalSp0Base] = [.. reads];
        }

        // 未归一化到 SP0 的帧基址（偏移以调用点 sp 为 0 起计）：把 SP0 相对出参区间平移为相对该基址的非负区间 [0, span)。
        var minSp0 = reads.Min(r => r.Start);
        var shifted = reads.Select(r => (r.Start - minSp0, r.End - minSp0)).ToList();
        foreach (var localId in bases)
        {
            if (!baseOffsets.ContainsKey(localId))
            {
                result[localId] = [.. reads, .. shifted];
            }
        }

        return result;
    }

    /// <summary>外泄的帧地址够得着 <c>[from, to)</c> 里的字节。</summary>
    private static bool Escaped(Dictionary<int, List<(long Start, long End)>> escapes, int frame, long from, long to) =>
        escapes.TryGetValue(frame, out var ranges) && ranges.Any(range => range.Start < to && range.End > from);

    internal static bool TryFrameRelative(
        LinearAddress? address,
        IReadOnlySet<int> bases,
        out (int Base, long Offset) slot,
        IReadOnlyDictionary<int, long>? baseOffsets = null)
    {
        slot = default;
        if (address is not { Base: null, Terms: [{ Scale: 1, Index: SemanticExpression.Local local }] }
            || !bases.Contains(local.Id))
        {
            return false;
        }

        slot = baseOffsets is not null && baseOffsets.TryGetValue(local.Id, out var allocated)
            ? (CanonicalSp0Base, allocated + address.Offset)
            : (local.Id, address.Offset);
        return true;
    }

    internal static int? Width(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var bits } when bits > 0 => bits <= 8 ? 1 : bits / 8,
        TypeConstraint.Float { Width: var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } when bits > 0 => bits <= 8 ? 1 : bits / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
        _ => null
    };

    private static int NextLocalId(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
}
