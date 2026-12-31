using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm32LiftSemantics
{
    private static bool IsMemoryInstruction(string baseOp) =>
        baseOp is "ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh" or "ldrd" or "ldrex"
            or "str" or "strb" or "strh" or "strd" or "strex"
            or "push" or "pop"
            or "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb"
            or "stm" or "stmia" or "stmib" or "stmda" or "stmdb"
            or "vldr" or "vstr"
            or "vpush" or "vpop"
            or "vldmia" or "vldmdb" or "vstmia" or "vstmdb";

    private static MachineOperation LiftMemory(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string baseOp)
    {
        if (baseOp is "ldrex" or "strex")
        {
            return LiftAtomicExclusive(context, instruction, baseOp == "strex");
        }

        if (baseOp is "push" or "pop" or "vpush" or "vpop"
            || baseOp.StartsWith("ldm", StringComparison.Ordinal)
            || baseOp.StartsWith("stm", StringComparison.Ordinal)
            || baseOp.StartsWith("vldm", StringComparison.Ordinal)
            || baseOp.StartsWith("vstm", StringComparison.Ordinal))
        {
            return LiftBlockMemory(context, instruction, baseOp);
        }

        var isLoad = baseOp is "ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh" or "ldrd" or "vldr";
        var isPair = baseOp is "ldrd" or "strd";
        var memory = instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        if (memory is null)
        {
            return CreateOpaque(context, instruction, "访存操作数缺失");
        }

        var ev = Arm32LiftContext.EvidenceFor(instruction, isLoad ? (isPair ? "load-pair" : "load") : (isPair ? "store-pair" : "store"));
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, isLoad ? (isPair ? "load-pair" : "load") : (isPair ? "store-pair" : "store"));

        // PC-relative literal load (`ldr Rt, [pc, #imm]` / `vldr Sd/Dd, [pc, #imm]`)
        if (isLoad && memory.Base?.Index == 15 && memory.Index is null)
        {
            var pcBase = ResolvePcBase(instruction);
            var literalVa = unchecked((ulong)((long)pcBase + memory.Displacement));
            var literalAddr = context.Constant(literalVa, 32, ev, MachineValueShape.Address(32, 32));
            var dstRegs = instruction.Operands
                .Where(o => o.Kind == OperandKind.Register && o.Register is not null)
                .Select(o => o.Register!)
                .ToArray();
            var accessBytes = LiteralAccessSize(baseOp, dstRegs.FirstOrDefault());
            attrs["pc-literal"] = "true";
            attrs["addressInput"] = "0";
            attrs["displacement"] = "0";
            attrs["size"] = accessBytes.ToString(CultureInfo.InvariantCulture);
            if (isPair)
            {
                attrs["pair"] = "true";
                attrs["compound"] = "true";
            }

            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Load,
                [literalAddr],
                context.WriteRegisters(dstRegs, opId, ev),
                memoryInput: context.Memory,
                memoryRegion: MemoryRegion.Global,
                attributes: attrs,
                evidence: ev);
        }

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        var dataCount = 0;
        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        var dataRegs = instruction.Operands
            .TakeWhile(o => o.Kind != OperandKind.Memory)
            .Where(o => o.Kind == OperandKind.Register && o.Register is not null)
            .Select(o => o.Register!)
            .ToArray();

        if (!isLoad)
        {
            foreach (var r in dataRegs)
            {
                inputs.Add(context.ReadRegister(r, ev));
            }

            dataCount = dataRegs.Length;
            if (dataCount > 0)
            {
                attrs["valueInput"] = "0";
            }
        }
        else
        {
            // Special case: `ldr pc, [sp], #4` return pop
            if (dataRegs.Length == 1 && dataRegs[0].Index == 15 && memory.Base?.Class == RegisterClass.StackPointer && memory.PostIndexed)
            {
                var spIn = context.ReadRegister(Arm32RegisterModel.Sp, ev);
                var preId = context.NextOperation();
                var spWriteback = context.WriteRegisters([Arm32RegisterModel.Sp], preId, ev);
                var preAttrs = Attributes(instruction, "pop-return-writeback");
                preAttrs["addressInput"] = "0";
                preAttrs["displacement"] = "0";
                preAttrs["size"] = "4";
                preAttrs["writeback"] = "true";
                preAttrs["writeback-offset"] = memory.Displacement.ToString(CultureInfo.InvariantCulture);
                preAttrs["base-register"] = "sp";
                preAttrs["synthetic-micro-op"] = "true";
                context.EmitPreOperation(MachineOperation.Create(
                    preId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Load,
                    [spIn], [context.AllocateTemp(32, preId, ev, MachineValueShape.Integer(32, 32)), .. spWriteback],
                    memoryInput: context.Memory, memoryRegion: MemoryRegion.Stack, attributes: preAttrs, evidence: ev));

                return CreateReturn(context, instruction);
            }
        }

        var addrIndex = inputs.Count;
        attrs["addressInput"] = addrIndex.ToString(CultureInfo.InvariantCulture);
        if (memory.Base is not null)
        {
            inputs.Add(context.ReadRegister(memory.Base, ev));
            attrs["base-register"] = memory.Base.CanonicalName;
        }
        else
        {
            inputs.Add(context.Constant(0, 32, ev, MachineValueShape.Address(32, 32)));
        }

        if (memory.Index is not null)
        {
            attrs["indexInput"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            attrs["index-shift"] = memory.Shift.ToString(CultureInfo.InvariantCulture);
            inputs.Add(context.ReadRegister(memory.Index, ev));
        }

        if (isLoad)
        {
            outputs.AddRange(context.WriteRegisters(dataRegs, opId, ev));
        }

        var effectiveDisp = memory.PostIndexed ? 0L : memory.Displacement;
        attrs["displacement"] = effectiveDisp.ToString(CultureInfo.InvariantCulture);

        if ((memory.WriteBack || memory.PostIndexed) && memory.Base is not null)
        {
            attrs["writeback"] = "true";
            if (memory.Index is null)
            {
                attrs["writeback-offset"] = memory.Displacement.ToString(CultureInfo.InvariantCulture);
            }

            outputs.AddRange(context.WriteRegisters([memory.Base], opId, ev));
        }

        var sizeBytes = LiteralAccessSize(baseOp, dataRegs.FirstOrDefault());
        attrs["size"] = sizeBytes.ToString(CultureInfo.InvariantCulture);
        if (isPair)
        {
            attrs["pair"] = "true";
            attrs["compound"] = "true";
        }

        if (baseOp is "ldrsb" or "ldrsh")
        {
            attrs["signedness"] = "signed";
            attrs["extend-size"] = "4";
        }

        var memIn = context.Memory;
        var memOut = isLoad ? (MemoryId?)null : context.AdvanceMemory();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            isLoad ? MachineOpcode.Load : MachineOpcode.Store,
            inputs.ToImmutable(),
            outputs.ToImmutable(),
            memoryInput: memIn,
            memoryOutput: memOut,
            memoryRegion: Arm32LiftContext.GetMemoryRegion(instruction),
            attributes: attrs,
            evidence: ev);
    }

    private static MachineOperation LiftBlockMemory(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string baseOp)
    {
        var isVfp = baseOp.StartsWith("v", StringComparison.Ordinal);
        var isPopOrPush = baseOp is "push" or "pop" or "vpush" or "vpop";
        var isLoad = baseOp is "pop" or "vpop" || baseOp.StartsWith("ldm", StringComparison.Ordinal) || baseOp.StartsWith("vldm", StringComparison.Ordinal);

        var regList = instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.RegisterList)?.RegisterList
            ?? ImmutableArray<Register>.Empty;
        if (regList.IsDefaultOrEmpty)
        {
            return CreateOpaque(context, instruction, "块访存寄存器列表为空");
        }

        var memOp = instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        var baseReg = isPopOrPush ? Arm32RegisterModel.Sp : (memOp?.Base ?? Arm32RegisterModel.Sp);
        var hasWriteBack = isPopOrPush || (memOp?.WriteBack ?? false);

        var totalBytes = regList.Sum(r => Math.Max(4, r.Width / 8));
        var disp = baseOp switch
        {
            "push" or "vpush" or "stmdb" or "vstmdb" or "ldmdb" or "vldmdb" => -(long)totalBytes,
            "stmib" or "ldmib" => 4L,
            "stmda" or "ldmda" => -(long)(totalBytes - 4),
            _ => 0L
        };
        var wbDelta = baseOp switch
        {
            "push" or "vpush" or "stmdb" or "vstmdb" or "ldmdb" or "vldmdb" or "stmda" or "ldmda" => -(long)totalBytes,
            _ => (long)totalBytes
        };

        var ev = Arm32LiftContext.EvidenceFor(instruction, isLoad ? "load-multiple" : "store-multiple");

        // Special handling for `pop {..., pc}` / `ldmia sp!, {..., pc}`: emit pre-op Load for non-pc registers (+ sp writeback), then Return!
        var containsPc = isLoad && regList.Any(r => r.Index == 15);
        if (containsPc)
        {
            var nonPcRegs = regList.Where(r => r.Index != 15).ToArray();
            var preId = context.NextOperation();
            var preBaseIn = context.ReadRegister(baseReg, ev);
            var preOutputs = ImmutableArray.CreateBuilder<ValueId>(nonPcRegs.Length + 1);
            if (nonPcRegs.Length > 0)
            {
                preOutputs.AddRange(context.WriteRegisters(nonPcRegs, preId, ev));
            }
            else
            {
                // Still emit the Load for sp writeback (and pc return target slot)
                preOutputs.Add(context.AllocateTemp(32, preId, ev, MachineValueShape.Integer(32, 32), "pop.pc"));
            }

            if (hasWriteBack)
            {
                preOutputs.AddRange(context.WriteRegisters([baseReg], preId, ev));
            }

            var preAttrs = Attributes(instruction, "pop-return-load");
            preAttrs["addressInput"] = "0";
            preAttrs["base-register"] = baseReg.CanonicalName;
            preAttrs["displacement"] = disp.ToString(CultureInfo.InvariantCulture);
            preAttrs["size"] = totalBytes.ToString(CultureInfo.InvariantCulture);
            preAttrs["compound"] = "true";
            preAttrs["synthetic-micro-op"] = "true";
            if (hasWriteBack)
            {
                preAttrs["writeback"] = "true";
                preAttrs["writeback-offset"] = wbDelta.ToString(CultureInfo.InvariantCulture);
            }

            context.EmitPreOperation(MachineOperation.Create(
                preId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Load,
                [preBaseIn], preOutputs.ToImmutable(),
                memoryInput: context.Memory,
                memoryRegion: baseReg.Class == RegisterClass.StackPointer ? MemoryRegion.Stack : MemoryRegion.UnknownHeap,
                attributes: preAttrs,
                evidence: ev));

            return CreateReturn(context, instruction);
        }

        var opId = context.NextOperation();
        var attrs = Attributes(instruction, isLoad ? "load-multiple" : "store-multiple");
        attrs["base-register"] = baseReg.CanonicalName;
        attrs["displacement"] = disp.ToString(CultureInfo.InvariantCulture);
        attrs["size"] = totalBytes.ToString(CultureInfo.InvariantCulture);
        if (regList.Length > 1 || isVfp)
        {
            attrs["compound"] = "true";
        }

        if (hasWriteBack)
        {
            attrs["writeback"] = "true";
            attrs["writeback-offset"] = wbDelta.ToString(CultureInfo.InvariantCulture);
        }

        if (!isLoad)
        {
            var inputs = ImmutableArray.CreateBuilder<ValueId>(regList.Length + 1);
            foreach (var r in regList)
            {
                inputs.Add(context.ReadRegister(r, ev));
            }

            attrs["valueInput"] = "0";
            attrs["addressInput"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(context.ReadRegister(baseReg, ev));

            var outputs = hasWriteBack
                ? context.WriteRegisters([baseReg], opId, ev)
                : ImmutableArray<ValueId>.Empty;
            var memIn = context.Memory;
            var memOut = context.AdvanceMemory();
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Store, inputs.ToImmutable(), outputs,
                memoryInput: memIn, memoryOutput: memOut,
                memoryRegion: baseReg.Class == RegisterClass.StackPointer ? MemoryRegion.Stack : MemoryRegion.UnknownHeap,
                attributes: attrs, evidence: ev);
        }
        else
        {
            attrs["addressInput"] = "0";
            var baseIn = context.ReadRegister(baseReg, ev);
            var outputs = ImmutableArray.CreateBuilder<ValueId>(regList.Length + 1);
            outputs.AddRange(context.WriteRegisters(regList, opId, ev));
            if (hasWriteBack && !regList.Any(r => r.CanonicalName == baseReg.CanonicalName))
            {
                outputs.AddRange(context.WriteRegisters([baseReg], opId, ev));
            }

            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Load, [baseIn], outputs.ToImmutable(),
                memoryInput: context.Memory,
                memoryRegion: baseReg.Class == RegisterClass.StackPointer ? MemoryRegion.Stack : MemoryRegion.UnknownHeap,
                attributes: attrs, evidence: ev);
        }
    }

    private static MachineOperation LiftAtomicExclusive(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        bool isStore)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "atomic-memory");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var inputs = context.ReadOperands(instruction.Operands.Skip(1), ev);
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : [];
        var memIn = context.Memory;
        var memOut = isStore ? context.AdvanceMemory() : (MemoryId?)null;
        var attrs = Attributes(instruction, "atomic-memory");
        attrs["atomic"] = isStore ? "store-exclusive" : "load-exclusive";
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs, outputs,
            memoryInput: memIn, memoryOutput: memOut,
            memoryRegion: Arm32LiftContext.GetMemoryRegion(instruction),
            attributes: attrs, evidence: ev);
    }

    private static ulong ResolvePcBase(DecodedInstruction ins)
    {
        if (ins.Facts is not null
            && ins.Facts.TryGetValue("pc-base", out var pcText)
            && pcText.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(pcText.AsSpan(2), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var parsed))
        {
            return parsed;
        }

        return ins.Size == 2 ? (ins.Address + 4UL) & ~3UL : ins.Address + 8UL;
    }

    private static int LiteralAccessSize(string baseOp, Register? reg) =>
        baseOp switch
        {
            "ldrb" or "ldrsb" or "strb" => 1,
            "ldrh" or "ldrsh" or "strh" => 2,
            "ldrd" or "strd" => 8,
            "vldr" or "vstr" => reg is { Width: 64 } ? 8 : 4,
            _ => 4
        };
}
