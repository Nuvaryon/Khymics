using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis.Specialization;

/// <summary>
/// 帧格提升（mem2reg）：帧上一格的一组读写若自成一体，这一格在这组读写上就是一颗寄存器。
///
/// <para>判据全部来自帧模型（<see cref="FrameContents"/>：帧上字节的到达定义与读者表），不看指令摆成什么样：</para>
/// <list type="bullet">
/// <item>组里每次读之前到达的定义，只有组里的写，而且每条都正好写这一整格（没有入口内容、调用写的、可能被改的、只盖一部分的）；</item>
/// <item>组里每次写进去的字节，读得到它的只有组里的读，而且每条都正好读这一整格（没有拿着这段地址的调用、搬内存、说不清的指针）。</item>
/// </list>
/// <para>
/// 「组」是按这两种关系连起来的连通块：有一条读或写不满足，整个连通块都留在内存里。满足的连通块分一颗伪寄存器，
/// 写换成「值搬进伪寄存器」、读换成「从伪寄存器搬出来」（<see cref="InstructionSubstitution.PromotedAccess"/>），
/// 汇合由重建 SSA 时的 φ 表达——之后每一层看到的都是寄存器之间的值流，不再需要各自去认「存进帧又读回来」。
/// 没人读的写提升之后是一条没人用的搬运，随死代码一起消失。
/// </para>
/// <para>
/// 不提升的：序言里保存、尾声里恢复的 callee-saved 寄存器（那不是程序的值流，各层按调用约定处理）；
/// 同一格既经通用寄存器又经浮点 / 向量寄存器访问的（两类寄存器之间的位搬运）暂时照旧走内存。
/// </para>
/// </summary>
internal static class FrameCellPromotion
{
    /// <summary>帧格用的伪寄存器从这里起编号（并入体、invoker 展开用的在它下面）。</summary>
    public const int FirstRegister = 128;

    private sealed record Node(SsaOperation Operation, int Lane, long Start, long End, bool IsStore, bool Vector);

    public static IReadOnlyDictionary<ulong, InstructionSubstitution.PromotedAccess> Plan(
        OriginFacts facts,
        FrameContents frame,
        Func<SsaOperation, ulong?> addressOf,
        int firstRegister,
        Action<string>? trace,
        IReadOnlySet<ulong>? keptInMemory = null)
    {
        var empty = ImmutableDictionary<ulong, InstructionSubstitution.PromotedAccess>.Empty;
        if (!frame.IsUsable)
        {
            return empty;
        }

        var method = facts.Method;
        var nodes = new List<Node>();
        var first = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
        var lanesOf = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
        var dirty = new List<bool>();
        var sites = new Dictionary<SsaOperation, ulong>(ReferenceEqualityComparer.Instance);
        var unsupported = new List<int>();
        foreach (var block in method.Blocks.OrderBy(pair => pair.Key.Id))
        {
            foreach (var operation in block.Value.Operations)
            {
                if (operation.Opcode is not (MachineOpcode.Load or MachineOpcode.Store) || frame.AccessOf(operation) is not { Count: > 0 } lanes)
                {
                    continue;
                }

                var site = addressOf(operation);
                // 替换时换不成的访存（管线从上一轮的机器码里得知）跟形状不支持的一样：它所在的组留在内存里。
                var vector = false;
                var usable = site is { } identity && !(keptInMemory?.Contains(identity) ?? false) && Supported(method, operation, lanes, out vector);
                first[operation] = nodes.Count;
                lanesOf[operation] = lanes.Count;
                sites[operation] = site ?? ulong.MaxValue;
                for (var lane = 0; lane < lanes.Count; lane++)
                {
                    nodes.Add(new Node(operation, lane, lanes[lane].Start, lanes[lane].End, operation.Opcode == MachineOpcode.Store, vector));
                    dirty.Add(!usable);
                    if (!usable)
                    {
                        unsupported.Add(nodes.Count - 1);
                    }
                }
            }
        }

        if (nodes.Count == 0)
        {
            return empty;
        }

        var reasons = trace is null ? null : new Dictionary<int, string>();
        void Mark(int item, string reason)
        {
            dirty[item] = true;
            reasons?.TryAdd(item, reason);
        }

        var parent = Enumerable.Range(0, nodes.Count).ToArray();
        int Find(int item)
        {
            while (parent[item] != item)
            {
                parent[item] = parent[parent[item]];
                item = parent[item];
            }

            return item;
        }

        void Union(int left, int right)
        {
            var (a, b) = (Find(left), Find(right));
            if (a != b)
            {
                parent[Math.Max(a, b)] = Math.Min(a, b);
            }
        }

        // 读：到达的定义必须都是正好写这一格的存储。
        for (var index = 0; index < nodes.Count; index++)
        {
            var node = nodes[index];
            if (node.IsStore)
            {
                continue;
            }

            var reaching = frame.ReachingAt(node.Operation, node.Start, node.End);
            if (reaching.Count == 0)
            {
                Mark(index, "读之前没有到达的定义");
            }

            foreach (var definition in reaching)
            {
                if (definition.Kind != FrameDefinitionKind.Store
                    || definition.Operation is not { } writer
                    || !first.TryGetValue(writer, out var writerNode))
                {
                    Mark(index, $"读到的可能是 {definition.Kind}");
                    continue;
                }

                var matched = false;
                for (var lane = 0; lane < lanesOf[writer]; lane++)
                {
                    var candidate = nodes[writerNode + lane];
                    if (candidate.Start < node.End && candidate.End > node.Start)
                    {
                        Union(index, writerNode + lane);
                        matched |= candidate.Start == node.Start && candidate.End == node.End;
                        if (candidate.Start != node.Start || candidate.End != node.End)
                        {
                            Mark(index, "读到的写不是正好这一格");
                        }
                    }
                }

                if (!matched)
                {
                    Mark(index, "读到的写不是正好这一格");
                }
            }
        }

        // 写：读得到它的必须都是正好读这一格的读指令。
        foreach (var (writer, writerNode) in first)
        {
            if (writer.Opcode != MachineOpcode.Store)
            {
                continue;
            }

            var count = lanesOf[writer];
            if (frame.ReadersOf(writer) is not { } readers)
            {
                for (var lane = 0; lane < count; lane++)
                {
                    Mark(writerNode + lane, "写进去的字节有说不清的读者");
                }

                continue;
            }

            foreach (var reader in readers)
            {
                if (reader.Opcode != MachineOpcode.Load || !first.TryGetValue(reader, out var readerNode))
                {
                    for (var lane = 0; lane < count; lane++)
                    {
                        Mark(writerNode + lane, $"写进去的字节会被 {reader.Opcode}/{RuntimeSpecializer.Attribute(reader, "mnemonic")} 读到");
                    }

                    continue;
                }

                for (var lane = 0; lane < count; lane++)
                {
                    var written = nodes[writerNode + lane];
                    for (var read = 0; read < lanesOf[reader]; read++)
                    {
                        var candidate = nodes[readerNode + read];
                        if (candidate.Start < written.End && candidate.End > written.Start)
                        {
                            Union(writerNode + lane, readerNode + read);
                            if (candidate.Start != written.Start || candidate.End != written.End)
                            {
                                Mark(writerNode + lane, "读它的读不是正好这一格");
                            }
                        }
                    }
                }
            }
        }

        // 同一条指令被复制成几条运算（展开时的副本）：各路必须落在同一组里，方案按指令身份只有一份。
        foreach (var group in sites.Where(pair => pair.Value != ulong.MaxValue).GroupBy(pair => pair.Value))
        {
            var copies = group.Select(pair => pair.Key).ToArray();
            for (var copy = 1; copy < copies.Length; copy++)
            {
                var same = lanesOf[copies[copy]] == lanesOf[copies[0]];
                for (var lane = 0; lane < Math.Min(lanesOf[copies[copy]], lanesOf[copies[0]]); lane++)
                {
                    Union(first[copies[0]] + lane, first[copies[copy]] + lane);
                    if (!same)
                    {
                        Mark(first[copies[0]] + lane, "同一条指令的几份副本路数不同");
                    }
                }
            }
        }

        var webs = new Dictionary<int, List<int>>();
        for (var index = 0; index < nodes.Count; index++)
        {
            if (!webs.TryGetValue(Find(index), out var members))
            {
                webs[Find(index)] = members = [];
            }

            members.Add(index);
        }

        // 一组分一颗伪寄存器：组里的访存必须都在同一类寄存器上（通用 / 浮点向量），两类之间的位搬运目前留在内存里。
        foreach (var members in webs.Values)
        {
            if (members.Exists(index => nodes[index].Vector) && !members.TrueForAll(index => nodes[index].Vector || dirty[index]))
            {
                Mark(members[0], "同一格既经通用寄存器又经浮点 / 向量寄存器访问");
            }
        }

        // 若某帧字节区间已有未提升（dirty）的读写留在内存里（例如 try/finally 中的枚举器槽 `[sp+24]` 既有初始化写
        // `str xzr, [sp, #24]` 又有 finally 里的 `ldr x0, [sp, #24]`），绝不能把同区间里看似 0 读的初始化写单独提升成死寄存器删掉；
        // 否则异常路径上的帧变量恢复会失去支配初始化定义而放弃提升整个槽，反而比不特化多出残留（SpecWithdrawn）。
        var dirtySpans = new List<(long Start, long End)>();
        foreach (var members in webs.Values)
        {
            if (members.Exists(index => dirty[index]))
            {
                foreach (var index in members)
                {
                    dirtySpans.Add((nodes[index].Start, nodes[index].End));
                }
            }
        }

        if (dirtySpans.Count > 0)
        {
            foreach (var members in webs.Values)
            {
                if (members.Exists(index => dirty[index]) || members.Exists(index => !nodes[index].IsStore))
                {
                    continue;
                }

                foreach (var index in members)
                {
                    var node = nodes[index];
                    if (dirtySpans.Exists(span => span.Start < node.End && span.End > node.Start))
                    {
                        Mark(index, "同格存在未提升的读写，保留内存初始化写以维持支配定义");
                        break;
                    }
                }
            }
        }

        if (reasons is not null)
        {
            foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
            {
                if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall && frame.Explain(operation) is { } explained)
                {
                    trace!($"调用 {RuntimeSpecializer.Attribute(operation, "target") ?? RuntimeSpecializer.Attribute(operation, "managed-call") ?? "?"} 对帧：{explained}");
                }
            }

            foreach (var index in unsupported)
            {
                reasons.TryAdd(index, $"这条访存的形状不支持（{RuntimeSpecializer.Attribute(nodes[index].Operation, "mnemonic")}）");
            }

            foreach (var members in webs.Values.Where(members => members.Exists(index => dirty[index])))
            {
                var why = members.Where(reasons.ContainsKey).Select(index => reasons[index]).Distinct().Take(3);
                trace!(string.Create(
                    CultureInfo.InvariantCulture,
                    $"帧格 [SP0{nodes[members[0]].Start:+#;-#;+0}, {nodes[members[0]].End - nodes[members[0]].Start} 字节] {members.Count(index => nodes[index].IsStore)} 写 {members.Count(index => !nodes[index].IsStore)} 读 不提升：{string.Join("；", why)}"));
            }
        }

        var assigned = new Dictionary<int, int>();
        var next = firstRegister;
        foreach (var members in webs.Values
            .Where(members => !members.Exists(index => dirty[index]) && !SavesCalleeSaved(facts, nodes, members))
            .OrderBy(members => members.Min(index => sites[nodes[index].Operation])))
        {
            var register = next++;
            foreach (var index in members)
            {
                assigned[index] = register;
            }

            trace?.Invoke(string.Create(
                CultureInfo.InvariantCulture,
                $"帧格 [SP0{nodes[members[0]].Start:+#;-#;+0}, {nodes[members[0]].End - nodes[members[0]].Start} 字节] {members.Count(index => nodes[index].IsStore)} 写 {members.Count(index => !nodes[index].IsStore)} 读 → {(nodes[members[0]].Vector ? 'v' : 'x')}{register}"));
        }

        if (assigned.Count == 0)
        {
            return empty;
        }

        var plan = ImmutableDictionary.CreateBuilder<ulong, InstructionSubstitution.PromotedAccess>();
        foreach (var (operation, start) in first)
        {
            var registers = Enumerable.Range(0, lanesOf[operation])
                .Select(lane => assigned.TryGetValue(start + lane, out var register) ? register : -1)
                .ToImmutableArray();
            if (registers.Any(register => register >= 0))
            {
                plan[sites[operation]] = new InstructionSubstitution.PromotedAccess(registers);
            }
        }

        return plan.ToImmutable();
    }

    /// <summary>
    /// 这条访存的形状提升得了：通用寄存器的读写（格宽 1 / 2 / 4 / 8 字节，见 <see cref="InstructionSubstitutions.PromotableAccess"/>），
    /// 浮点 / 向量寄存器整颗视图（s / d / q，格宽 4 / 8 / 16 字节）的读写；<paramref name="vector"/> 说是哪一类。
    /// 替换时还会按指令的操作数再核一遍（<see cref="InstructionSubstitutions"/>：有一条换不了，它那一组不生效并报回来，下一轮经 <c>keptInMemory</c> 告诉这里）。
    /// </summary>
    private static bool Supported(SsaMethod method, SsaOperation operation, IReadOnlyList<(long Start, long End)> lanes, out bool vector)
    {
        vector = false;
        var abi = TargetAbiDescriptor.For(method.Abi);
        var mnemonic = RuntimeSpecializer.Attribute(operation, "mnemonic");
        var load = operation.Opcode == MachineOpcode.Load;
        var pair = RuntimeSpecializer.Attribute(operation, "pair") == "true" || mnemonic is "ldp" or "stp";
        if (RuntimeSpecializer.Attribute(operation, "compound") == "true" && !pair && lanes.Count > 1)
        {
            return false;
        }

        (bool Reads, int? Narrow, bool Signed)? access = abi.Architecture == TargetArchitecture.Arm64
            ? InstructionSubstitutions.PromotableAccess(mnemonic)
            : null;
        if (access is null)
        {
            if (operation.Opcode is not (MachineOpcode.Load or MachineOpcode.Store)
                || lanes.Count != (pair ? 2 : 1))
            {
                return false;
            }

            var firstLaneSize = lanes[0].End - lanes[0].Start;
            var signedAttr = string.Equals(RuntimeSpecializer.Attribute(operation, "signedness"), "signed", StringComparison.OrdinalIgnoreCase);
            int? narrowAttr = null;
            if (load && operation.Outputs.Length > 0 && method.Values.TryGetValue(operation.Outputs[0], out var outDesc)
                && firstLaneSize < outDesc.Width / 8)
            {
                narrowAttr = (int)firstLaneSize;
            }
            else if (!load && firstLaneSize is 1 or 2)
            {
                narrowAttr = (int)firstLaneSize;
            }

            access = (load, narrowAttr, signedAttr);
        }

        if (access is not var (reads, narrow, _)
            || reads != load
            || lanes.Count != (pair ? 2 : 1))
        {
            return false;
        }

        var values = load ? operation.Outputs : operation.Inputs;
        if (values.Length < lanes.Count)
        {
            return false;
        }

        for (var lane = 0; lane < lanes.Count; lane++)
        {
            var size = lanes[lane].End - lanes[lane].Start;
            if (!method.Values.TryGetValue(values[lane], out var described))
            {
                return false;
            }

            var inVector = abi.IsVectorOrFloatRegister(described.Variable);
            if (lane > 0 && inVector != vector)
            {
                return false;
            }

            vector = inVector;
            if (inVector)
            {
                if (narrow is not null || size is not (4 or 8 or 16) || (load && described.Width != size * 8))
                {
                    return false;
                }

                continue;
            }

            if (size != (narrow ?? size)
                || size is not (1 or 2 or 4 or 8)
                || described.Width > abi.PointerBits)
            {
                return false;
            }

            if (narrow is null && (size < 4 || (load && described.Width != size * 8)))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>这组写存的全是入口时目标 ABI callee-saved 寄存器的值：序言的保存 / 尾声的恢复，不是程序的值流。</summary>
    private static bool SavesCalleeSaved(OriginFacts facts, List<Node> nodes, List<int> members)
    {
        var abi = facts.Abi;
        var callerSaved = abi.CallerSavedRegisters
            .Select(info => info.CanonicalName)
            .ToHashSet(StringComparer.OrdinalIgnoreCase);
        var partialSaved = abi.PartialCalleeSavedRegisters
            .ToDictionary(info => info.CanonicalName, info => info.PreservedWidthBits, StringComparer.OrdinalIgnoreCase);

        var stores = 0;
        foreach (var index in members)
        {
            var node = nodes[index];
            if (!node.IsStore)
            {
                continue;
            }

            stores++;
            if (node.Lane >= node.Operation.Inputs.Length
                || !facts.FormOf(node.Operation.Inputs[node.Lane]).TrySingleRoot(out var root, out var offset)
                || offset != 0
                || root.Kind != OriginRootKind.Entry
                || !facts.Method.Values.TryGetValue(root.Value, out var described)
                || !abi.TryClassifyRegister(described.Variable, out var regInfo)
                || regInfo.Domain is AbiRegisterDomain.StackPointer or AbiRegisterDomain.Flags or AbiRegisterDomain.Unknown
                || regInfo.CanonicalName is "xzr" or "wzr" or "rip" or "eip" or "pc")
            {
                return false;
            }

            var isLinkRegister = (abi.Architecture == TargetArchitecture.Arm64 && string.Equals(regInfo.CanonicalName, "x30", StringComparison.OrdinalIgnoreCase))
                || (abi.Architecture == TargetArchitecture.Arm32 && string.Equals(regInfo.CanonicalName, "lr", StringComparison.OrdinalIgnoreCase))
                || (abi.Architecture is TargetArchitecture.RiscV64 or TargetArchitecture.RiscV32 && string.Equals(regInfo.CanonicalName, "ra", StringComparison.OrdinalIgnoreCase));
            if (isLinkRegister)
            {
                continue;
            }

            if (partialSaved.TryGetValue(regInfo.CanonicalName, out var preservedBits))
            {
                if ((node.End - node.Start) * 8 != preservedBits)
                {
                    return false;
                }

                continue;
            }

            if (callerSaved.Contains(regInfo.CanonicalName))
            {
                return false;
            }
        }

        return stores > 0;
    }
}
