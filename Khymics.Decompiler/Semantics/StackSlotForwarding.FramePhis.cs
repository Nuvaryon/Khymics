using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed partial class StackSlotForwarding
{
    /// <summary>
    /// 在不同路径上指着不同帧格的地址局部（φ 帧地址）。大于 16 字节的值类型按 AAPCS64 由调用方拷一份、传地址；LLVM 把各分支里
    /// 一模一样的 <c>Write(writer, &amp;temp)</c> 尾合并之后，各分支的临时格偏移不同，汇合处传地址的局部就成了
    /// <c>x1 = φ(sp + 24, sp)</c>（sanandreas Ped.SerializeSyncVars：Mirror 生成的 `_Write_SoundId(writer, m_net_mouthSoundId)`）。
    /// 它没有单一的定义，<see cref="IsFrameAllocation"/> 认不出是帧，调用实参换成槽里的值之后，拷进临时格的那几句写也删不掉，
    /// 输出里留着 store.compound / store.unknown，帧基址也漏成 <c>long num = default(long) - 144</c>。
    /// 每次赋值都是同一个帧基址加常数、并且它在各条路径上指着的那几段帧字节只经它自己访问（不经别的基址读写、不经别的基址交给被调方）时，
    /// 把它当帧局部：以「基址局部 + 位移」作键的槽对这几段字节就是精确的。
    /// </summary>
    private static IEnumerable<int> ExclusiveFramePhis(SemanticMethod method, Dictionary<int, bool> frame)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignments.TryGetValue(target.Id, out var values))
                {
                    assignments[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        var definitions = assignments
            .Where(pair => pair.Value.Count == 1)
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);

        // 每个局部可能装着的帧地址（单赋值的顺着定义；多赋值的逐次）。认不出的赋值记 null：这个局部可能装着帧上别处。
        var candidates = new Dictionary<int, List<(int Base, long Offset)>?>();
        List<(int Base, long Offset)>? CandidatesOf(int id)
        {
            if (candidates.TryGetValue(id, out var known))
            {
                return known;
            }

            if (frame.GetValueOrDefault(id))
            {
                return candidates[id] = [(id, 0)];
            }

            candidates[id] = null;
            if (!assignments.TryGetValue(id, out var values))
            {
                return null;
            }

            var found = new List<(int Base, long Offset)>();
            foreach (var value in values)
            {
                if (FrameAddressOf(value, definitions, frame, 0) is not { } address)
                {
                    return candidates[id] = null;
                }

                found.Add(address);
            }

            return candidates[id] = found;
        }

        var phis = assignments
            .Where(pair => pair.Value.Count >= 2 && !frame.GetValueOrDefault(pair.Key))
            .Select(pair => pair.Key)
            .Where(id => CandidatesOf(id) is { Count: >= 2 } found && found.Select(address => address.Base).Distinct().Count() == 1)
            .ToHashSet();
        if (phis.Count == 0)
        {
            return [];
        }

        // 方法里的每一次访存（写 / 读的基址与字节区间）与每一次把地址交出去（调用的实参）。
        var accesses = new List<(SemanticExpression Address, long Offset, long Width)>();
        var handouts = new List<SemanticExpression>();
        // 字段 / 元素访问的接收者：经它读写的位移这里不知道，落在帧上就按交出去算。
        var receivers = new List<SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store)
            {
                var at = StoreBaseIndex(store.Arguments);
                var offset = at + 1 < store.Arguments.Length && TryConstant(store.Arguments[at + 1], out var displacement) ? displacement : 0;
                accesses.Add((store.Arguments[at], offset, store.AccessWidth > 0 ? store.AccessWidth : 16));
            }

            foreach (var expression in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, ..] } load
                        when name.StartsWith("load.", StringComparison.Ordinal) && name is not ("load.compound_part" or RegisterLanes.Load):
                        accesses.Add((
                            address,
                            load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var loaded) ? loaded : 0,
                            load.AccessWidth > 0 ? load.AccessWidth : 16));
                        break;
                    case SemanticExpression.Call call:
                        handouts.AddRange(call.Arguments);
                        if (call.Receiver is { } receiver)
                        {
                            handouts.Add(receiver);
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: var called } intrinsic when called.StartsWith("call.", StringComparison.Ordinal):
                        handouts.AddRange(intrinsic.Arguments);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: { } owner }:
                        receivers.Add(owner);
                        break;
                    case SemanticExpression.ArrayElement element:
                        receivers.Add(element.Array);
                        break;
                }
            }
        }

        var exclusive = new List<int>();
        foreach (var phi in phis)
        {
            var bases = CandidatesOf(phi)!;
            var frameBase = bases[0].Base;
            // 它自己访问到的字节区间（相对它装着的地址）：经 phi、phi ± 常数、ptr.add(phi, 常数) 的读写。
            var own = accesses
                .Select(access => RelativeTo(access.Address, phi) is { } relative ? (Offset: relative + access.Offset, access.Width) : ((long Offset, long Width)?)null)
                .OfType<(long Offset, long Width)>()
                .ToArray();
            if (own.Length == 0)
            {
                continue;
            }

            var start = own.Min(access => access.Offset);
            var end = own.Max(access => access.Offset + access.Width);
            bool Overlaps(long offset, long width) =>
                bases.Any(address => offset < address.Offset + end && address.Offset + start < offset + width);

            // 别的地址落在同一帧基址上、与这几段相交；或者落在哪说不清却可能落到这个帧基址上（phi 以别的方式参与地址运算也在这里：按它的候选算）。
            bool Conflicts(SemanticExpression address, long offset, long width)
            {
                if (RelativeTo(address, phi) is not null)
                {
                    return false;
                }

                if (FrameAddressOf(address, definitions, frame, 0) is { } resolved)
                {
                    return resolved.Base == frameBase && Overlaps(resolved.Offset + offset, width);
                }

                return AddressOperands(address)
                    .Any(local => CandidatesOf(local) is { } some
                        ? some.Any(address => address.Base == frameBase && Overlaps(address.Offset + offset, width))
                        : MayReach(local, frameBase, assignments, definitions, frame));
            }

            // 交给被调方的帧地址：被调方从那里往后读写多少不知道，落在这几段末尾之前就不独占（phi 自己交出去由按键的判定管）。
            bool HandedOver(SemanticExpression argument)
            {
                if (RelativeTo(argument, phi) is not null)
                {
                    return false;
                }

                if (FrameAddressOf(argument, definitions, frame, 0) is { } resolved)
                {
                    return resolved.Base == frameBase && bases.Any(address => resolved.Offset < address.Offset + end);
                }

                return AddressOperands(argument)
                    .Any(local => CandidatesOf(local) is { } some
                        ? some.Any(address => address.Base == frameBase && bases.Any(own => address.Offset < own.Offset + end))
                        : MayReach(local, frameBase, assignments, definitions, frame));
            }

            if (!accesses.Any(access => Conflicts(access.Address, access.Offset, access.Width))
                && !handouts.Any(HandedOver)
                && !receivers.Any(receiver => RelativeTo(receiver, phi) is not null || HandedOver(receiver)))
            {
                exclusive.Add(phi);
            }
        }

        return exclusive;
    }

    /// <summary>地址相对 <paramref name="phi"/> 的常数位移：<c>phi</c>、<c>phi ± c</c>、<c>c + phi</c>、<c>ptr.add(phi, c)</c>；别的形状为 null。</summary>
    private static long? RelativeTo(SemanticExpression address, int phi) =>
        address switch
        {
            SemanticExpression.Local { Id: var id } when id == phi => 0,
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var id } } add when id == phi && TryConstant(add.Right, out var right) => right,
            SemanticExpression.Binary { Operator: "+", Right: SemanticExpression.Local { Id: var id } } add when id == phi && TryConstant(add.Left, out var left) => left,
            SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local { Id: var id } } subtract when id == phi && TryConstant(subtract.Right, out var subtracted) => -subtracted,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [SemanticExpression.Local { Id: var id }, var step] } when id == phi && TryConstant(step, out var added) => added,
            _ => null
        };

    /// <summary>
    /// 这个局部的某次赋值经地址运算（拷贝、加减、<c>ptr.add</c>、选择）可能落到帧基址 <paramref name="frameBase"/> 上（偏移说不清时保守地算是）。
    /// 读内存、调用的结果不算：帧地址只经寄存器传，读出来的是槽里的值。
    /// </summary>
    private static bool MayReach(
        int id,
        int frameBase,
        Dictionary<int, List<SemanticExpression>> assignments,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frame)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>([id]);
        while (pending.TryPop(out var current))
        {
            if (current == frameBase)
            {
                return true;
            }

            if (!seen.Add(current) || seen.Count > 32 || !assignments.TryGetValue(current, out var values))
            {
                continue;
            }

            foreach (var value in values)
            {
                foreach (var local in AddressOperands(value))
                {
                    pending.Push(local);
                }
            }
        }

        return false;
    }

    /// <summary>地址运算里作为基址参与的局部：拷贝、加减、<c>ptr.add / ptr.subtract</c>、选择的各臂。</summary>
    private static IEnumerable<int> AddressOperands(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local local => [local.Id],
            SemanticExpression.Binary { Operator: "+" or "-" } binary => AddressOperands(binary.Left).Concat(AddressOperands(binary.Right)),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "ssa.select" } intrinsic => intrinsic.Arguments.SelectMany(AddressOperands),
            _ => []
        };

    /// <summary>值是不是「帧基址局部 + 常数」：顺着单赋值局部的定义，常数加减、<c>ptr.add</c>。</summary>
    private static (int Base, long Offset)? FrameAddressOf(
        SemanticExpression value,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frame,
        int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        switch (value)
        {
            case SemanticExpression.Local local when frame.GetValueOrDefault(local.Id):
                return (local.Id, 0);
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return FrameAddressOf(defined, definitions, frame, depth + 1);
            case SemanticExpression.Binary { Operator: "+" } add when TryConstant(add.Right, out var right):
                return FrameAddressOf(add.Left, definitions, frame, depth + 1) is { } left ? (left.Base, left.Offset + right) : null;
            case SemanticExpression.Binary { Operator: "+" } add when TryConstant(add.Left, out var leftConstant):
                return FrameAddressOf(add.Right, definitions, frame, depth + 1) is { } rightAddress ? (rightAddress.Base, rightAddress.Offset + leftConstant) : null;
            case SemanticExpression.Binary { Operator: "-" } subtract when TryConstant(subtract.Right, out var subtracted):
                return FrameAddressOf(subtract.Left, definitions, frame, depth + 1) is { } minuend ? (minuend.Base, minuend.Offset - subtracted) : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pointer, var step] } when TryConstant(step, out var added):
                return FrameAddressOf(pointer, definitions, frame, depth + 1) is { } baseAddress ? (baseAddress.Base, baseAddress.Offset + added) : null;
            default:
                return null;
        }
    }

    /// <summary>
    /// 基址局部被重新赋值：以它为键的槽说的是它旧值指着的那块内存，之后经它的读写落在别处。
    /// 单赋值的基址碰不到这一条；多赋值的（φ 帧地址、在循环 / 分支里换了对象的局部）不作废就会把前一块的值转发给后一块。
    /// </summary>
    private static void DropSlotsKeyedBy(
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        HashSet<(int Local, long Offset)> inherited,
        int local)
    {
        foreach (var slot in slots.Keys.Where(slot => slot.Local == local).ToArray())
        {
            slots.Remove(slot);
            inherited.Remove(slot);
        }
    }
}
