using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm64LiftSemantics
{
    private static bool IsLoad(string mnemonic) =>
        mnemonic.StartsWith("ldr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldur", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldp", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldar", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldapr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldapur", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldlar", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldxr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldaxr", StringComparison.Ordinal)
        || mnemonic is "ldnp" or "ldxp" or "ldaxp";

    private static bool IsStore(string mnemonic) =>
        mnemonic.StartsWith("str", StringComparison.Ordinal)
        || mnemonic.StartsWith("stur", StringComparison.Ordinal)
        || mnemonic.StartsWith("stlr", StringComparison.Ordinal)
        || mnemonic.StartsWith("stlur", StringComparison.Ordinal)
        || mnemonic.StartsWith("stllr", StringComparison.Ordinal)
        || mnemonic is "stp" or "stnp";

    private static bool IsAtomicRmwOrExclusiveStore(string mnemonic) =>
        mnemonic.StartsWith("stxr", StringComparison.Ordinal)
        || mnemonic.StartsWith("stlxr", StringComparison.Ordinal)
        || mnemonic is "stxp" or "stlxp"
        || mnemonic.StartsWith("cas", StringComparison.Ordinal)
        || mnemonic.StartsWith("swp", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldadd", StringComparison.Ordinal)
        || mnemonic.StartsWith("stadd", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldclr", StringComparison.Ordinal)
        || mnemonic.StartsWith("stclr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldeor", StringComparison.Ordinal)
        || mnemonic.StartsWith("steor", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldset", StringComparison.Ordinal)
        || mnemonic.StartsWith("stset", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmax", StringComparison.Ordinal)
        || mnemonic.StartsWith("stsmax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmin", StringComparison.Ordinal)
        || mnemonic.StartsWith("stsmin", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumax", StringComparison.Ordinal)
        || mnemonic.StartsWith("stumax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumin", StringComparison.Ordinal)
        || mnemonic.StartsWith("stumin", StringComparison.Ordinal);

    private static MachineOperation LiftAtomicRmw(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "atomic-memory");
        var operation = context.NextOperation();
        var isStoreOnly = mnemonic.StartsWith("stadd", StringComparison.Ordinal)
            || mnemonic.StartsWith("stclr", StringComparison.Ordinal)
            || mnemonic.StartsWith("steor", StringComparison.Ordinal)
            || mnemonic.StartsWith("stset", StringComparison.Ordinal)
            || mnemonic.StartsWith("stsmax", StringComparison.Ordinal)
            || mnemonic.StartsWith("stsmin", StringComparison.Ordinal)
            || mnemonic.StartsWith("stumax", StringComparison.Ordinal)
            || mnemonic.StartsWith("stumin", StringComparison.Ordinal);
        var isExclusiveStore = mnemonic.StartsWith("stxr", StringComparison.Ordinal)
            || mnemonic.StartsWith("stlxr", StringComparison.Ordinal)
            || mnemonic is "stxp" or "stlxp";
        var isCas = mnemonic.StartsWith("cas", StringComparison.Ordinal);
        var destination = isStoreOnly
            ? ImmutableArray<Register>.Empty
            : isCas
                ? DestinationRegisters(instruction, mnemonic.StartsWith("casp", StringComparison.Ordinal) ? 2 : 1)
                : isExclusiveStore
                    ? DestinationRegisters(instruction, 1) // Ws status register
                    : instruction.Operands.Length >= 2
                        && instruction.Operands[1].Register is { } rt
                        && rt.CanonicalName is not ("xzr" or "wzr")
                        ? [rt] // LSE ldadd/swp/ldclr/ldset/ldeor Ws, Wt, [Xn] writes old value into Wt
                        : ImmutableArray<Register>.Empty;
        // LSE ldadd/swp/ldclr/ldset/ldeor Ws, Wt, [Xn] 中 Wt 是纯目的寄存器（旧值），不是输入；
        // 只有 cas（Ws 既是 comparand 又是旧值输出）与 stadd/stclr/stset（仅 [Ws, [Xn]] 两操作数）才读全部操作数。
        var inputOperands = isCas || isStoreOnly
            ? instruction.Operands.AsEnumerable()
            : isExclusiveStore
                ? instruction.Operands.Skip(1)
                : instruction.Operands.Length >= 3
                    ? instruction.Operands.Take(1).Concat(instruction.Operands.Skip(2))
                    : instruction.Operands.AsEnumerable();
        var inputs = context.ReadOperands(inputOperands, evidence);
        var outputs = context.WriteRegisters(destination, operation, evidence);
        var memoryInput = context.Memory;
        var memoryOutput = context.AdvanceMemory();
        var attributes = Attributes(instruction, "atomic-memory");
        attributes["atomic"] = "rmw";
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs,
            outputs,
            memoryInput,
            memoryOutput,
            Arm64LiftContext.GetMemoryRegion(instruction),
            attributes,
            evidence);
    }

    private static MachineOperation LiftMemory(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var load = IsLoad(mnemonic);
        var pair = mnemonic.StartsWith("ldp", StringComparison.Ordinal)
            || mnemonic is "ldnp" or "ldxp" or "ldaxp" or "stp" or "stnp";
        var family = load ? (pair ? "load-pair" : "load") : (pair ? "store-pair" : "store");
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var pairLane0Discarded = false;
        var pairLane1Discarded = false;
        var pairLaneBytes = 0;
        if (load && pair && instruction.Operands.Length >= 2)
        {
            var r0 = instruction.Operands[0].Register;
            var r1 = instruction.Operands[1].Register;
            pairLane0Discarded = r0 is { IsZero: true };
            pairLane1Discarded = r1 is { IsZero: true };
            if (pairLane0Discarded || pairLane1Discarded)
            {
                var liveReg = pairLane0Discarded ? r1 : r0;
                pairLaneBytes = liveReg is not null ? Math.Max(liveReg.Width / 8, 4) : 4;
            }
        }

        var hasWriteBack = HasWriteBack(instruction);
        var memoryOperandIndex = Enumerable.Range(0, instruction.Operands.Length)
            .FirstOrDefault(
                index => instruction.Operands[index].Kind == OperandKind.Memory,
                -1);
        var memory = memoryOperandIndex >= 0
            ? instruction.Operands[memoryOperandIndex].Memory
            : null;

        // `ldp wzr, w1, [base, #off]` / `[base, #off]!` / `[base], #step`（第 0 路丢弃进零寄存器）：
        // 若直接把 wzr 过滤掉，outputs 缩为 1（或带写回时为 2），下游按普通单值读会误从 `[base, #off]` 读而非 `[base, #off + laneBytes]`。
        // 统一把读地址的位移加上 laneBytes 并按单值读提升，同时保留原始 `memory` 给下方的 `writeback-offset` 计算，确保前/后变址基址更新步长不变。
        var effectivePair = pair && !pairLane0Discarded && !pairLane1Discarded;
        var destinationCount = load ? (pair ? 2 : 1) : 0;
        var addressOperands = AddressOperands(instruction, destinationCount);
        var inputs = context.ReadOperands(addressOperands, evidence);
        var displacement = memory?.Displacement ?? 0;
        if (pairLane0Discarded && !pairLane1Discarded && memory is not null && pairLaneBytes > 0)
        {
            var shiftedDisplacement = displacement + pairLaneBytes;
            var shiftedMemory = memory with { Displacement = shiftedDisplacement };
            var rebuilt = ImmutableArray.CreateBuilder<Operand>();
            foreach (var op in addressOperands)
            {
                rebuilt.Add(op.Kind == OperandKind.Memory ? new Operand(OperandKind.Memory, Memory: shiftedMemory, Text: op.Text) : op);
            }

            inputs = context.ReadOperands(rebuilt, evidence);
            displacement = shiftedDisplacement;
        }

        var outputs = ImmutableArray<ValueId>.Empty;
        if (load)
        {
            var destination = DestinationRegisters(instruction, destinationCount).ToBuilder();
            AddWriteBackRegister(instruction, destination);
            outputs = context.WriteRegisters(destination, operation, evidence);
        }
        else
        {
            var writeBack = ImmutableArray.CreateBuilder<Register>();
            AddWriteBackRegister(instruction, writeBack);
            outputs = context.WriteRegisters(writeBack, operation, evidence);
        }

        var memoryInput = context.Memory;
        MemoryId? memoryOutput = load ? null : context.AdvanceMemory();
        var attributes = Attributes(instruction, family);
        if (effectivePair)
        {
            attributes["pair"] = "true";
        }

        if (mnemonic.StartsWith("ldar", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldapr", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldapur", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldlar", StringComparison.Ordinal))
        {
            attributes["memory-order"] = "acquire";
        }
        else if (mnemonic.StartsWith("stlr", StringComparison.Ordinal)
            || mnemonic.StartsWith("stlur", StringComparison.Ordinal)
            || mnemonic.StartsWith("stllr", StringComparison.Ordinal))
        {
            attributes["memory-order"] = "release";
        }

        if (mnemonic.StartsWith("ldxr", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldaxr", StringComparison.Ordinal)
            || mnemonic is "ldxp" or "ldaxp")
        {
            attributes["atomic"] = "load-exclusive";
            if (mnemonic.StartsWith("ldax", StringComparison.Ordinal))
            {
                attributes["memory-order"] = "acquire";
            }
        }

        if (hasWriteBack)
        {
            attributes["writeback"] = "true";
        }

        var dataRegisterCount = load
            ? 0
            : instruction.Operands
                .Take(Math.Max(memoryOperandIndex, 0))
                .Count(operand => operand.Kind == OperandKind.Register);
        attributes["addressInput"] = dataRegisterCount.ToString();
        if (memory?.Base is { } baseRegister)
        {
            attributes["base-register"] = baseRegister.CanonicalName;
        }

        if (memory?.Index is not null)
        {
            attributes["indexInput"] = (dataRegisterCount + 1).ToString();
            attributes["index-shift"] = memory.Shift.ToString();
            if (memory.ExtendKind != OperandShiftKind.None)
            {
                attributes["index-extend"] = memory.ExtendKind.ToString().ToLowerInvariant();
            }
        }

        if (!load)
        {
            attributes["valueInput"] = "0";
        }

        var accessSize = (pairLane0Discarded || pairLane1Discarded) && pairLaneBytes > 0
            ? pairLaneBytes
            : MemoryAccessSize(instruction, mnemonic, effectivePair);
        attributes["size"] = accessSize.ToString();
        attributes["displacement"] = displacement.ToString();
        // ldp/stp 是成对写；q 寄存器一次就是 16 字节。两者都是值类型整槽拷贝，
        // 不标 compound 的话降层会当成标量，16 字节字段拷进栈槽之后整段消失。
        if (effectivePair || accessSize >= 16)
        {
            attributes["compound"] = "true";
        }

        if (HasWriteBack(instruction))
        {
            var update = memory?.PostIndexed == true
                ? instruction.Operands
                    .Skip(memoryOperandIndex + 1)
                    .FirstOrDefault(operand => operand.Kind == OperandKind.Immediate)
                    ?.Immediate ?? 0
                : memory?.Displacement ?? 0;
            attributes["writeback-offset"] = update.ToString();
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            load ? MachineOpcode.Load : MachineOpcode.Store,
            inputs,
            outputs,
            memoryInput,
            memoryOutput,
            Arm64LiftContext.GetMemoryRegion(instruction),
            attributes,
            evidence);
    }

    /// <summary>
    /// <c>str w1, [x23], #12</c> 的地址是 <c>x23</c> 本身，<c>#12</c> 只加在回写上。
    /// 把它列进输入，下游的 <c>load.unknown(base, off)</c> / <c>store.unknown(v, base, off)</c>
    /// 会当成地址位移，游标循环里每个元素都写偏一个步长。回写量已经记在
    /// <c>writeback-offset</c> 属性里。
    /// </summary>
    private static IEnumerable<Operand> AddressOperands(
        DecodedInstruction instruction,
        int destinationCount)
    {
        var postIndexed = false;
        foreach (var operand in instruction.Operands.Skip(destinationCount))
        {
            if (postIndexed && operand.Kind == OperandKind.Immediate)
            {
                postIndexed = false;
                continue;
            }

            postIndexed = operand.Kind == OperandKind.Memory
                && operand.Memory?.PostIndexed == true;
            yield return operand;
        }
    }

    private static int MemoryAccessSize(
        DecodedInstruction instruction,
        string mnemonic,
        bool pair)
    {
        var elementSize = mnemonic switch
        {
            // ARMv8.3 PAC 带认证 64 位加载：ldrab 以 'b' 结尾但读的是 8 字节指针，必须在 EndsWith('b') 前匹配！
            "ldraa" or "ldrab" => 8,
            var value when value.Contains("rsb", StringComparison.Ordinal) => 1,
            var value when value.Contains("rsh", StringComparison.Ordinal) => 2,
            var value when value.Contains("rsw", StringComparison.Ordinal) => 4,
            // ldpsw 是一对有符号字，不含 "rsw" 这段字母。
            "ldpsw" => 4,
            var value when value.EndsWith('b') => 1,
            var value when value.EndsWith('h') => 2,
            _ => instruction.Operands
                .FirstOrDefault(operand => operand.Kind == OperandKind.Register)
                ?.Register?.Width is { } width
                    ? Math.Max(1, width / 8)
                    : 8
        };
        return pair ? checked(elementSize * 2) : elementSize;
    }

    private static void AddWriteBackRegister(
        DecodedInstruction instruction,
        ImmutableArray<Register>.Builder destinations)
    {
        if (!HasWriteBack(instruction))
        {
            return;
        }

        var baseRegister = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Memory)
            ?.Memory?.Base;
        if (baseRegister is not null
            && destinations.All(item => item.CanonicalName != baseRegister.CanonicalName))
        {
            destinations.Add(baseRegister);
        }
    }

    private static bool HasWriteBack(DecodedInstruction instruction)
    {
        var memoryIndex = -1;
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            var operand = instruction.Operands[index];
            if (operand.Kind != OperandKind.Memory)
            {
                continue;
            }

            memoryIndex = index;
            if (operand.Memory?.WriteBack == true || operand.Memory?.PostIndexed == true)
            {
                return true;
            }
        }

        return memoryIndex >= 0
            && instruction.Operands.Skip(memoryIndex + 1)
                .Any(operand => operand.Kind == OperandKind.Immediate
                    || operand is { Kind: OperandKind.Register, Register.Class: RegisterClass.GeneralPurpose });
    }

}
