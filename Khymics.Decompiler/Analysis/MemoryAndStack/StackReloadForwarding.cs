using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 没提升成变量的栈格上的读回，换成写进那一格的那个 SSA 值。
///
/// 大方法寄存器不够用，clang 把值溢出到栈上再读回；同一格常被成对访问与邻格一起读写（<c>ldp x26, x29, [sp, #0x1c8]</c>），
/// 或被栈着色先后分给几颗寿命不相交的变量（先存 float、后存指针）。栈槽提升按「整格只有一种范围」判，这两种情形整格都不提升，
/// 读回就一直是读内存：出 SSA 时几十次读回各成一个版本，语义层再把它们抄来抄去（TextCore GenerateTextMesh 把
/// <c>&amp;this.m_CurrentFontAsset</c>、<c>&amp;textInfo.textElementInfo</c> 溢出后读回几十次，经它们的读写全留成 load.unknown）。
///
/// 这里按每次读回单独判（<see cref="StackReloadAnalysis"/>：方法里没有说不清的栈访存、这一格不在逃逸区间里、碰到它的写全是正好这一格、
/// 每条路读之前都写过），到达的写存的都是同一个值、读宽 = 写宽 = 两边寄存器宽（窄读带扩展、浮点与整数寄存器之间的读写是另一回事）、
/// 从那几次写到这次读之间那个值的定义没有再执行（否则 SSA 名字说的是新值），读回的结果就是那个值。读本身留着，结果没人用时由 DCE 删。
/// </summary>
internal static class StackReloadForwarding
{
    /// <returns>换掉的读回个数，与删掉写的那几格（交给下标落点验证当作已提升的格）。</returns>
    /// <summary>
    /// 只转发标量宽（≤ 8 字节：通用寄存器、标量浮点）的读回。q 寄存器的 16 字节块多半是聚合体拷贝的一段（clang 按 16 字节搬结构体：
    /// sanandreas WalkAroundState 把拆箱出来的 52 字节 PathNode 经帧上几处整块搬运交给两个调用），不是一颗 C# 值；转发之后帧上的整颗副本散成
    /// 寄存器字节，语义层只能按 lane 逐字段拆，拆出了残留和错的常量（`TrafficLevel = PathNodeTrafficLevel.Full`）。这种留给认聚合体的帧变量恢复。
    /// IL2CPP_RELOAD_FORWARD_MAXBYTES 可改（实验用）。结构体分段搬运里不满 16 字节的那一段（52 字节的 PathNode 按 16 + 16 + 16 + 4 搬，
    /// 栈槽分析标成 aggregate piece）同理不转发：一半经帧、一半经寄存器，整颗拷贝就认不出来，只能逐字段拼。
    /// </summary>
    private static readonly int MaximumForwardedBytes =
        int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_RELOAD_FORWARD_MAXBYTES"), out var bytes) ? bytes : 8;

    public static (int Forwarded, IReadOnlyCollection<StackSlot> DeletedSlots) Apply(
        SsaPassContext context,
        StackSlotAnalysisResult stack,
        bool tombstone = true)
    {
        ArgumentNullException.ThrowIfNull(context);
        ArgumentNullException.ThrowIfNull(stack);
        if (stack.HasUnknownStackAccess || Environment.GetEnvironmentVariable("IL2CPP_NO_RELOAD_FORWARDING") == "1")
        {
            return (0, []);
        }

        var method = context.Method;
        var abi = TargetAbiDescriptor.For(method.Abi);
        var analysis = new StackReloadAnalysis(method, stack);
        Dictionary<SsaValueId, SsaOperation>? definitions = null;
        var replacements = new Dictionary<SsaValueId, SsaValueId>();
        var forwardedLoadSlots = new HashSet<StackSlot>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode != MachineOpcode.Load || !stack.Accesses.ContainsKey(operation.SourceOperation))
            {
                continue;
            }

            foreach (var output in operation.Outputs)
            {
                if (analysis.Reload(output, operation) is not { Signed: false } reload
                    || reload.Size > MaximumForwardedBytes
                    || stack.Slots.TryGetValue(stack.Accesses[operation.SourceOperation].Slot, out var read) && read.IsAggregatePiece
                    || reload.Writers.Distinct().ToArray() is not [var written]
                    || written == output
                    || !SameRegisterView(method, abi, output, written, reload.Size))
                {
                    continue;
                }

                definitions ??= method.Blocks.Values
                    .SelectMany(block => block.Operations)
                    .SelectMany(candidate => candidate.Outputs.Select(value => (Value: value, Operation: candidate)))
                    .GroupBy(pair => pair.Value)
                    .ToDictionary(group => group.Key, group => group.First().Operation);
                if (analysis.StaysCurrent(operation, reload, definitions.GetValueOrDefault(written)))
                {
                    replacements[output] = written;
                    var access = stack.Accesses[operation.SourceOperation];
                    var lanes = operation.Attributes?.GetValueOrDefault("pair") == "true" ? 2 : 1;
                    var lane = operation.Outputs.IndexOf(output);
                    if (lane >= 0 && lane < lanes && access.Slot.Size % lanes == 0)
                    {
                        var laneSize = access.Slot.Size / lanes;
                        forwardedLoadSlots.Add(new StackSlot(access.Slot.Base, access.Slot.Offset + lane * laneSize, laneSize));
                    }
                    else
                    {
                        forwardedLoadSlots.Add(access.Slot);
                    }
                }
            }
        }

        var deadLoads = tombstone ? DeadLoads(method, stack, replacements) : [];
        var deadStores = tombstone ? DeadStores(method, stack, deadLoads) : [];
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") is { Length: > 0 } trace && trace != "0")
        {
            Console.Error.WriteLine($"[reload-forward] {method.Method}\tforwarded={replacements.Count}\tdeadLoads={deadLoads.Count}\tdeadStores={deadStores.Count}\ttombstone={tombstone}");
        }

        context.ReplaceUses(replacements);
        if (deadLoads.Count > 0 || deadStores.Count > 0)
        {
            context.RewriteOperations((_, operation) =>
                operation.Opcode == MachineOpcode.Store && deadStores.Contains(operation.SourceOperation)
                || operation.Opcode == MachineOpcode.Load && deadLoads.Contains(operation.SourceOperation)
                    ? SsaPassContext.Tombstone(operation)
                    : operation);
        }

        foreach (var store in deadStores)
        {
            forwardedLoadSlots.Add(stack.Accesses[store].Slot);
        }

        return (replacements.Count, [.. forwardedLoadSlots]);
    }

    /// <summary>
    /// 全部输出都已替换为写入值的非回写、非原子栈读：结果已无使用者，与死写同步置空，
    /// 避免删写留读破坏 SSA 层的帧到达定义不变量。
    /// </summary>
    private static HashSet<OperationId> DeadLoads(
        SsaMethod method,
        StackSlotAnalysisResult stack,
        IReadOnlyDictionary<SsaValueId, SsaValueId> forwarded)
    {
        var dead = new HashSet<OperationId>();
        if (forwarded.Count == 0)
        {
            return dead;
        }

        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode != MachineOpcode.Load
                || !stack.Accesses.TryGetValue(operation.SourceOperation, out var access)
                || access.Kind != StackAccessKind.Load
                || access.IsVolatileOrAtomic
                || operation.Attributes?.GetValueOrDefault("writeback") == "true"
                || operation.Outputs.Length == 0
                || !operation.Outputs.All(forwarded.ContainsKey))
            {
                continue;
            }

            dead.Add(operation.SourceOperation);
        }

        return dead;
    }

    /// <summary>
    /// 读全换成值之后没人再读的栈写：本方法里原本读过这几个字节的读全都已随同置空（<paramref name="deadLoads"/>）；
    /// 只写不读的格——出参区、语义层另删的死写——不在此列。
    /// 留着的话语义层只剩一次孤零零的写，帧变量恢复认不出它、却把帧基址的定义删了，写的地址成了未定义局部
    /// （Newtonsoft PopulateList 的 `int?` 溢出格：`store.compound(valueOrDefault, hasValue, 未定义局部值, 20)`）。
    /// 逃逸区间里的格（含按下标访问的帧对象的保守 / 已证落点）被调方或下标访问可能读，不删；还没验证的下标落点由
    /// <see cref="StackSlotAnalyzer.CheckIndexedExtents"/> 把删掉的格当作已提升的格来查。
    /// </summary>
    private static HashSet<OperationId> DeadStores(SsaMethod method, StackSlotAnalysisResult stack, IReadOnlySet<OperationId> deadLoads)
    {
        var dead = new HashSet<OperationId>();
        if (deadLoads.Count == 0)
        {
            return dead;
        }

        var operations = method.Blocks.Values.SelectMany(block => block.Operations).ToList();
        var loads = operations
            .Where(operation => operation.Opcode == MachineOpcode.Load && stack.Accesses.ContainsKey(operation.SourceOperation))
            .Select(operation => (Operation: operation, Slot: stack.Accesses[operation.SourceOperation].Slot))
            .ToList();
        foreach (var store in operations)
        {
            if (store.Opcode != MachineOpcode.Store
                || !stack.Accesses.TryGetValue(store.SourceOperation, out var access)
                || access.Kind != StackAccessKind.Store
                || access.IsVolatileOrAtomic
                || store.Attributes?.GetValueOrDefault("writeback") == "true"
                || store.Outputs.Length != 0)
            {
                continue;
            }

            var slot = access.Slot;
            // 若存在不同栈基址（如 sp 与 fp/x29）的逃逸格或未转发读，它们可能与本槽别名，绝不能误删本槽写。
            if (stack.Slots.Values.Any(info => info.Escapes && (info.Slot.Base != slot.Base || (info.Slot.Offset < slot.End && slot.Offset < info.Slot.End))))
            {
                continue;
            }

            if (loads.Any(load => load.Slot.Base != slot.Base && !deadLoads.Contains(load.Operation.SourceOperation)))
            {
                continue;
            }

            var readers = loads.Where(load => load.Slot.Base == slot.Base && load.Slot.Offset < slot.End && slot.Offset < load.Slot.End).ToList();
            if (readers.Count > 0 && readers.All(reader => deadLoads.Contains(reader.Operation.SourceOperation)))
            {
                dead.Add(store.SourceOperation);
            }
        }

        return dead;
    }

    /// <summary>读出的值与写进去的值是同一种寄存器、同宽，且正好是这一格的宽。</summary>
    private static bool SameRegisterView(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaValueId loaded,
        SsaValueId written,
        int size) =>
        method.Values.TryGetValue(loaded, out var output)
        && method.Values.TryGetValue(written, out var input)
        && output.Width == size * 8
        && input.Width == size * 8
        && RegisterFile(abi, output) is { } left
        && left == RegisterFile(abi, input);

    private static char? RegisterFile(TargetAbiDescriptor abi, SsaValue value) =>
        value.Shape.Domain switch
        {
            MachineValueDomain.Integer or MachineValueDomain.Address => 'r',
            MachineValueDomain.Float or MachineValueDomain.SimdVector => 'v',
            MachineValueDomain.Flags => 'f',
            _ => abi.ClassifyRegisterFile(value.Variable)
        };
}
