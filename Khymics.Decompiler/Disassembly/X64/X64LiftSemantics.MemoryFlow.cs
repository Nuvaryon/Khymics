using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class X64LiftSemantics
{
    private static MachineOperation LiftPush(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "push");
        var src = instruction.Operands.FirstOrDefault();
        var pushBytes = src?.Kind == OperandKind.Register && src.Register is { } sr
            ? Math.Max(1, sr.Width / 8)
            : InferMemBytes(instruction, src, 8);
        var val = src is not null
            ? ReadSourceOperand(context, instruction, src, pushBytes * 8, ev)
            : context.Constant(0, pushBytes * 8, ev);
        var rspIn = context.ReadRegister(X64RegisterModel.Gpr64(4), ev);
        var opId = context.NextOperation();
        var rspOut = context.WriteRegisters([X64RegisterModel.Gpr64(4)], opId, ev);
        var attrs = Attributes(instruction, "push");
        attrs["valueInput"] = "0";
        attrs["addressInput"] = "1";
        attrs["base-register"] = "rsp";
        attrs["displacement"] = (-pushBytes).ToString(CultureInfo.InvariantCulture);
        attrs["size"] = pushBytes.ToString(CultureInfo.InvariantCulture);
        attrs["writeback"] = "true";
        attrs["writeback-offset"] = (-pushBytes).ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Store, [val, rspIn], rspOut,
            memoryInput: context.Memory, memoryOutput: context.AdvanceMemory(),
            memoryRegion: MemoryRegion.Stack, attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftPop(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "pop");
        var dst = instruction.Operands.FirstOrDefault();
        var popBytes = dst is { Kind: OperandKind.Memory }
            ? InferMemBytes(instruction, dst, 8)
            : Math.Max(1, (dst?.Register?.Width ?? 64) / 8);
        var rspIn = context.ReadRegister(X64RegisterModel.Gpr64(4), ev);
        var rspReg = X64RegisterModel.Gpr64(4);

        if (dst is { Kind: OperandKind.Memory, Memory: { } dstMem })
        {
            var preId = context.NextOperation();
            var tmp = context.AllocateTemp(popBytes * 8, preId, ev, MachineValueShape.Integer(popBytes * 8, 64), "pop.tmp");
            var rspOut = context.WriteRegisters([rspReg], preId, ev);
            var preAttrs = Attributes(instruction, "pop");
            preAttrs["addressInput"] = "0";
            preAttrs["base-register"] = "rsp";
            preAttrs["displacement"] = "0";
            preAttrs["size"] = popBytes.ToString(CultureInfo.InvariantCulture);
            preAttrs["writeback"] = "true";
            preAttrs["writeback-offset"] = popBytes.ToString(CultureInfo.InvariantCulture);
            preAttrs["synthetic-micro-op"] = "true";
            context.EmitPreOperation(MachineOperation.Create(
                preId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Load,
                [rspIn], [tmp, .. rspOut],
                memoryInput: context.Memory, memoryRegion: MemoryRegion.Stack,
                attributes: preAttrs, evidence: ev));
            return EmitMainStore(context, instruction, dstMem, tmp, popBytes, ev);
        }

        var dstReg = dst?.Register ?? X64RegisterModel.Gpr64(0);
        var opId = context.NextOperation();
        var outputs = context.WriteRegisters([dstReg, rspReg], opId, ev);
        var attrs = Attributes(instruction, "pop");
        attrs["addressInput"] = "0";
        attrs["base-register"] = "rsp";
        attrs["displacement"] = "0";
        attrs["size"] = popBytes.ToString(CultureInfo.InvariantCulture);
        attrs["writeback"] = "true";
        attrs["writeback-offset"] = popBytes.ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Load, [rspIn], outputs,
            memoryInput: context.Memory, memoryRegion: MemoryRegion.Stack,
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftLeave(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "leave");
        var rbpReg = X64RegisterModel.Gpr64(5);
        var rspReg = X64RegisterModel.Gpr64(4);

        // 1) Copy rbp -> rsp
        var copyId = context.NextOperation();
        var rbpIn = context.ReadRegister(rbpReg, ev);
        var rspMid = context.WriteRegisters([rspReg], copyId, ev)[0];
        context.EmitPreOperation(MachineOperation.Create(
            copyId, instruction.Address, 0, "mov", MachineOpcode.Copy,
            [rbpIn], [rspMid],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));

        // 2) Pop rbp from [rspMid] with +8 writeback
        var popId = context.NextOperation();
        var outputs = context.WriteRegisters([rbpReg, rspReg], popId, ev);
        var attrs = Attributes(instruction, "leave");
        attrs["addressInput"] = "0";
        attrs["base-register"] = "rsp";
        attrs["displacement"] = "0";
        attrs["size"] = "8";
        attrs["writeback"] = "true";
        attrs["writeback-offset"] = "8";
        return MachineOperation.Create(
            popId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Load, [rspMid], outputs,
            memoryInput: context.Memory, memoryRegion: MemoryRegion.Stack,
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftLea(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "lea");
        if (instruction.Operands.Length < 2
            || instruction.Operands[0].Register is not { } dstReg
            || instruction.Operands[1].Memory is not { } mem)
        {
            return CreateOpaque(context, instruction, "lea 操作数无效");
        }

        static MachineOperation EmitLeaResize(
            X64LiftContext ctx,
            DecodedInstruction ins,
            Register dst,
            ValueId eaVal,
            int eaWidth,
            EvidenceSet evidence)
        {
            if (dst.Width == eaWidth)
            {
                var copyId = ctx.NextOperation();
                return MachineOperation.Create(
                    copyId, ins.Address, ins.Size, ins.Mnemonic,
                    MachineOpcode.Copy, [eaVal], ctx.WriteRegisters([dst], copyId, evidence),
                    attributes: Attributes(ins, "lea"), evidence: evidence);
            }

            var resizeId = ctx.NextOperation();
            var attrs = Attributes(ins, "lea");
            if (dst.Width > eaWidth)
            {
                attrs["source-width"] = eaWidth.ToString(CultureInfo.InvariantCulture);
            }

            return MachineOperation.Create(
                resizeId, ins.Address, ins.Size, ins.Mnemonic,
                dst.Width < eaWidth ? MachineOpcode.Truncate : MachineOpcode.ZeroExtend,
                [eaVal], ctx.WriteRegisters([dst], resizeId, evidence),
                attributes: attrs, evidence: evidence);
        }

        var addrWidth = mem.Base?.Width ?? mem.Index?.Width ?? 64;

        // RIP-relative global address
        if (mem.Base?.CanonicalName == "rip" && mem.Index is null)
        {
            var ripTarget = ResolveRipTarget(instruction, mem);
            if (dstReg.Width == 64)
            {
                var opId = context.NextOperation();
                return MachineOperation.Create(
                    opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                    MachineOpcode.Address,
                    [context.Constant(ripTarget, 64, ev, MachineValueShape.Address(64, 64))],
                    context.WriteRegisters([dstReg], opId, ev),
                    memoryRegion: MemoryRegion.Global,
                    attributes: Attributes(instruction, "address"), evidence: ev);
            }

            var ripPreId = context.NextOperation();
            var ripTmp = context.AllocateTemp(64, ripPreId, ev, MachineValueShape.Address(64, 64), "lea.addr");
            context.EmitPreOperation(MachineOperation.Create(
                ripPreId, instruction.Address, 0, instruction.Mnemonic,
                MachineOpcode.Address,
                [context.Constant(ripTarget, 64, ev, MachineValueShape.Address(64, 64))],
                [ripTmp],
                memoryRegion: MemoryRegion.Global,
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["family"] = "address",
                    ["synthetic-micro-op"] = "true"
                },
                evidence: ev));
            return EmitLeaResize(context, instruction, dstReg, ripTmp, 64, ev);
        }

        // Pure `[base + disp]` -> emit `Add(base, disp)` or `Subtract(base, -disp)` for StackSlotInference & BytePartitionedMemorySsa!
        if (mem.Base is not null && mem.Index is null)
        {
            var baseVal = context.ReadRegister(mem.Base, ev);
            if (mem.Displacement == 0)
            {
                return EmitLeaResize(context, instruction, dstReg, baseVal, addrWidth, ev);
            }

            var isNeg = mem.Displacement < 0;
            var absDisp = isNeg ? unchecked((ulong)(-mem.Displacement)) : unchecked((ulong)mem.Displacement);
            var dispConst = context.Constant(absDisp, addrWidth, ev);
            if (dstReg.Width == addrWidth)
            {
                var opId = context.NextOperation();
                return MachineOperation.Create(
                    opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                    isNeg ? MachineOpcode.Subtract : MachineOpcode.Add,
                    [baseVal, dispConst],
                    context.WriteRegisters([dstReg], opId, ev),
                    attributes: Attributes(instruction, "lea"), evidence: ev);
            }

            var eaOpId = context.NextOperation();
            var eaTemp = context.AllocateTemp(addrWidth, eaOpId, ev, MachineValueShape.Integer(addrWidth, 64), "lea.ea");
            context.EmitPreOperation(MachineOperation.Create(
                eaOpId, instruction.Address, 0, instruction.Mnemonic,
                isNeg ? MachineOpcode.Subtract : MachineOpcode.Add,
                [baseVal, dispConst],
                [eaTemp],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                evidence: ev));
            return EmitLeaResize(context, instruction, dstReg, eaTemp, addrWidth, ev);
        }

        // `[base + index*scale + disp]` or `[index*scale + disp]`
        ValueId? cur = mem.Base is not null ? context.ReadRegister(mem.Base, ev) : null;
        if (mem.Index is not null)
        {
            var idxVal = context.ReadRegister(mem.Index, ev);
            if (mem.Shift > 0)
            {
                var shId = context.NextOperation();
                var shifted = context.AllocateTemp(addrWidth, shId, ev, MachineValueShape.Integer(addrWidth, 64), "lea.scale");
                context.EmitPreOperation(MachineOperation.Create(
                    shId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.ShiftLeft,
                    [idxVal, context.Constant((ulong)mem.Shift, addrWidth, ev)], [shifted],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                    evidence: ev));
                idxVal = shifted;
            }

            if (cur is { } bVal)
            {
                if (mem.Displacement == 0)
                {
                    if (dstReg.Width == addrWidth)
                    {
                        var addId = context.NextOperation();
                        return MachineOperation.Create(
                            addId, instruction.Address, instruction.Size, instruction.Mnemonic,
                            MachineOpcode.Add, [bVal, idxVal], context.WriteRegisters([dstReg], addId, ev),
                            attributes: Attributes(instruction, "lea"), evidence: ev);
                    }

                    var eaAddId = context.NextOperation();
                    var eaAddTmp = context.AllocateTemp(addrWidth, eaAddId, ev, MachineValueShape.Integer(addrWidth, 64), "lea.ea");
                    context.EmitPreOperation(MachineOperation.Create(
                        eaAddId, instruction.Address, 0, instruction.Mnemonic,
                        MachineOpcode.Add, [bVal, idxVal], [eaAddTmp],
                        attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                        evidence: ev));
                    return EmitLeaResize(context, instruction, dstReg, eaAddTmp, addrWidth, ev);
                }

                var preAddId = context.NextOperation();
                var sum = context.AllocateTemp(addrWidth, preAddId, ev, MachineValueShape.Integer(addrWidth, 64), "lea.sum");
                context.EmitPreOperation(MachineOperation.Create(
                    preAddId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Add,
                    [bVal, idxVal], [sum],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                    evidence: ev));
                cur = sum;
            }
            else
            {
                cur = idxVal;
            }
        }

        if (cur is null)
        {
            var absConst = context.Constant(unchecked((ulong)mem.Displacement), addrWidth, ev, MachineValueShape.Address(addrWidth, addrWidth));
            if (dstReg.Width == addrWidth)
            {
                var finalId = context.NextOperation();
                return MachineOperation.Create(
                    finalId, instruction.Address, instruction.Size, instruction.Mnemonic,
                    MachineOpcode.Address,
                    [absConst],
                    context.WriteRegisters([dstReg], finalId, ev),
                    memoryRegion: MemoryRegion.Global,
                    attributes: Attributes(instruction, "lea"), evidence: ev);
            }

            var absPreId = context.NextOperation();
            var absTmp = context.AllocateTemp(addrWidth, absPreId, ev, MachineValueShape.Address(addrWidth, addrWidth), "lea.addr");
            context.EmitPreOperation(MachineOperation.Create(
                absPreId, instruction.Address, 0, instruction.Mnemonic,
                MachineOpcode.Address, [absConst], [absTmp],
                memoryRegion: MemoryRegion.Global,
                attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                evidence: ev));
            return EmitLeaResize(context, instruction, dstReg, absTmp, addrWidth, ev);
        }

        if (mem.Displacement == 0)
        {
            return EmitLeaResize(context, instruction, dstReg, cur.Value, addrWidth, ev);
        }

        var dispNeg = mem.Displacement < 0;
        var dispVal = dispNeg ? unchecked((ulong)(-mem.Displacement)) : unchecked((ulong)mem.Displacement);
        var finalDispConst = context.Constant(dispVal, addrWidth, ev);
        if (dstReg.Width == addrWidth)
        {
            var finalId = context.NextOperation();
            return MachineOperation.Create(
                finalId, instruction.Address, instruction.Size, instruction.Mnemonic,
                dispNeg ? MachineOpcode.Subtract : MachineOpcode.Add,
                [cur.Value, finalDispConst],
                context.WriteRegisters([dstReg], finalId, ev),
                attributes: Attributes(instruction, "lea"), evidence: ev);
        }

        var preFinalId = context.NextOperation();
        var eaFinalTmp = context.AllocateTemp(addrWidth, preFinalId, ev, MachineValueShape.Integer(addrWidth, 64), "lea.ea");
        context.EmitPreOperation(MachineOperation.Create(
            preFinalId, instruction.Address, 0, instruction.Mnemonic,
            dispNeg ? MachineOpcode.Subtract : MachineOpcode.Add,
            [cur.Value, finalDispConst],
            [eaFinalTmp],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));
        return EmitLeaResize(context, instruction, dstReg, eaFinalTmp, addrWidth, ev);
    }

    private static MachineOperation LiftMov(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "move");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "mov 操作数不足");
        }

        var dstOp = instruction.Operands[0];
        var srcOp = instruction.Operands[1];
        var width = InferOperandWidthBits(instruction, dstOp, srcOp);
        var memBytes = InferMemBytes(instruction, dstOp.Kind == OperandKind.Memory ? dstOp : srcOp, width / 8);

        if (dstOp.Kind == OperandKind.Memory && dstOp.Memory is { } dstMem)
        {
            var val = ReadSourceOperand(context, instruction, srcOp, memBytes * 8, ev);
            return EmitMainStore(context, instruction, dstMem, val, memBytes, ev);
        }

        if (dstOp.Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "mov 目的无效");
        }

        if (srcOp.Kind == OperandKind.Memory && srcOp.Memory is { } srcMem)
        {
            var opId = context.NextOperation();
            var attrs = BuildMemoryAttrs(instruction, srcMem, memBytes, isLoad: true, "load");
            var inputs = ReadMemoryAddressInputs(context, instruction, srcMem, attrs, ev);
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Load, inputs, context.WriteRegisters([dstReg], opId, ev),
                memoryInput: context.Memory, memoryRegion: X64LiftContext.GetMemoryRegion(srcMem),
                attributes: attrs, evidence: ev);
        }

        var copyId = context.NextOperation();
        var srcVal = ReadSourceOperand(context, instruction, srcOp, dstReg.Width, ev);
        return MachineOperation.Create(
            copyId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Copy, [srcVal], context.WriteRegisters([dstReg], copyId, ev),
            attributes: Attributes(instruction, "move"), evidence: ev);
    }

    private static ValueId ReadSourceOperand(
        X64LiftContext context,
        DecodedInstruction instruction,
        Operand operand,
        int widthBits,
        EvidenceSet ev)
    {
        switch (operand.Kind)
        {
            case OperandKind.Register when operand.Register is not null:
                return context.ReadRegister(operand.Register, ev);

            case OperandKind.Immediate when operand.Immediate is { } imm:
                return context.Constant(unchecked((ulong)imm), widthBits, ev);

            case OperandKind.Memory when operand.Memory is { } mem:
                var bytes = InferMemBytes(instruction, operand, Math.Max(1, widthBits / 8));
                return EmitPreLoad(context, instruction, mem, bytes, ev);

            default:
                return context.Constant(0, widthBits, ev);
        }
    }

    private static ValueId EmitPreLoad(
        X64LiftContext context,
        DecodedInstruction instruction,
        MemoryOperand mem,
        int sizeBytes,
        EvidenceSet ev)
    {
        var opId = context.NextOperation();
        var attrs = BuildMemoryAttrs(instruction, mem, sizeBytes, isLoad: true, "load");
        attrs["synthetic-micro-op"] = "true";
        var inputs = ReadMemoryAddressInputs(context, instruction, mem, attrs, ev);
        var widthBits = Math.Max(8, sizeBytes * 8);
        var shape = widthBits >= 128
            ? MachineValueShape.SimdVector(0, 0, widthBits)
            : MachineValueShape.Integer(widthBits, 64);
        var temp = context.AllocateTemp(widthBits, opId, ev, shape, "mem.load");
        context.EmitPreOperation(MachineOperation.Create(
            opId, instruction.Address, 0, instruction.Mnemonic,
            MachineOpcode.Load, inputs, [temp],
            memoryInput: context.Memory, memoryRegion: X64LiftContext.GetMemoryRegion(mem),
            attributes: attrs, evidence: ev));
        return temp;
    }

    private static MachineOperation EmitMainStore(
        X64LiftContext context,
        DecodedInstruction instruction,
        MemoryOperand mem,
        ValueId valueToStore,
        int sizeBytes,
        EvidenceSet ev)
    {
        var opId = context.NextOperation();
        var attrs = BuildMemoryAttrs(instruction, mem, sizeBytes, isLoad: false, "store");
        attrs["valueInput"] = "0";
        var inputs = ImmutableArray.CreateBuilder<ValueId>(4);
        inputs.Add(valueToStore);
        var addrAttrs = ReadMemoryAddressInputs(context, instruction, mem, attrs, ev, addressInputStart: 1);
        inputs.AddRange(addrAttrs);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Store, inputs.ToImmutable(), [],
            memoryInput: context.Memory, memoryOutput: context.AdvanceMemory(),
            memoryRegion: X64LiftContext.GetMemoryRegion(mem),
            attributes: attrs, evidence: ev);
    }

    private static Dictionary<string, string> BuildMemoryAttrs(
        DecodedInstruction instruction,
        MemoryOperand mem,
        int sizeBytes,
        bool isLoad,
        string family)
    {
        var attrs = Attributes(instruction, family);
        attrs["size"] = sizeBytes.ToString(CultureInfo.InvariantCulture);
        if (!isLoad)
        {
            attrs["valueInput"] = "0";
        }

        return attrs;
    }

    private static ImmutableArray<ValueId> ReadMemoryAddressInputs(
        X64LiftContext context,
        DecodedInstruction instruction,
        MemoryOperand mem,
        Dictionary<string, string> attrs,
        EvidenceSet ev,
        int addressInputStart = 0)
    {
        var inputs = ImmutableArray.CreateBuilder<ValueId>(2);
        attrs["addressInput"] = addressInputStart.ToString(CultureInfo.InvariantCulture);

        if (mem.Base?.CanonicalName == "rip")
        {
            var ripTarget = ResolveRipTarget(instruction, mem);
            inputs.Add(context.Constant(ripTarget, 64, ev, MachineValueShape.Address(64, 64)));
            attrs["displacement"] = "0";
            attrs["rip-relative"] = "true";
            return inputs.ToImmutable();
        }

        if (mem.Base is not null)
        {
            inputs.Add(context.ReadRegister(mem.Base, ev));
            attrs["base-register"] = mem.Base.CanonicalName;
        }
        else
        {
            inputs.Add(context.Constant(0, 64, ev, MachineValueShape.Address(64, 64)));
        }

        if (mem.Index is not null)
        {
            attrs["indexInput"] = (addressInputStart + inputs.Count).ToString(CultureInfo.InvariantCulture);
            attrs["index-shift"] = mem.Shift.ToString(CultureInfo.InvariantCulture);
            inputs.Add(context.ReadRegister(mem.Index, ev));
        }

        attrs["displacement"] = mem.Displacement.ToString(CultureInfo.InvariantCulture);
        return inputs.ToImmutable();
    }

    private static ulong ResolveRipTarget(DecodedInstruction instruction, MemoryOperand mem)
    {
        if (instruction.Facts is not null
            && instruction.Facts.TryGetValue("rip-target", out var hex)
            && hex.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(hex.AsSpan(2), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var parsed))
        {
            return parsed;
        }

        return unchecked((ulong)((long)instruction.NextAddress + mem.Displacement));
    }
}
