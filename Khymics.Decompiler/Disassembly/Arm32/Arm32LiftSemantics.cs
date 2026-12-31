using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm32LiftSemantics
{
    public static MachineOperation Lift(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var (baseOp, parsedCond) = Arm32InstructionFlowClassifier.SplitMnemonic(instruction.NormalizedMnemonic);
        var cond = instruction.Condition != ConditionCode.None ? instruction.Condition : parsedCond;

        // IT block predication prefix itself has already been applied to subsequent instructions by the decoder.
        if (baseOp is "it" or "itt" or "ite" or "ittt" or "itte" or "itet" or "itee"
            || (baseOp.Length is >= 2 and <= 4 && baseOp.StartsWith("it", StringComparison.Ordinal) && baseOp.Skip(2).All(c => c is 't' or 'e')))
        {
            return CreateSimple(context, instruction, MachineOpcode.Nop, "it-block");
        }

        if (baseOp is "nop" or "yield" or "wfe" or "wfi" or "sev")
        {
            return CreateSimple(context, instruction, MachineOpcode.Nop, baseOp);
        }

        if (baseOp is "dmb" or "dsb" or "isb" or "clrex")
        {
            return CreateMemoryFence(context, instruction, baseOp);
        }

        if (IsMemoryInstruction(baseOp))
        {
            return LiftMemory(context, instruction, baseOp);
        }

        if (Arm32InstructionFlowClassifier.Instance.Classify(instruction) != MachineFlowKind.Normal)
        {
            return LiftControlFlow(context, instruction, baseOp, outgoing);
        }

        var canSelect = cond is not (ConditionCode.None or ConditionCode.Al)
            && baseOp is not "mov"
            && !HasFlagSuffix(baseOp)
            && baseOp is not ("cmp" or "cmn" or "tst" or "teq" or "vmrs" or "vmsr" or "svc" or "udf")
            && !baseOp.StartsWith("vcmp", StringComparison.Ordinal)
            && instruction.Operands.Length > 0
            && instruction.Operands[0].Register is { Class: not RegisterClass.Flags };

        ValueId? preOldDst = canSelect
            ? context.ReadRegister(
                instruction.Operands[0].Register!,
                Arm32LiftContext.EvidenceFor(instruction, "conditional-select"))
            : null;

        var op = LiftNormalDataOrVfp(context, instruction, baseOp, cond);
        if (cond is not (ConditionCode.None or ConditionCode.Al)
            && op.Opcode is not (MachineOpcode.Select or MachineOpcode.Compare or MachineOpcode.FloatCompare)
            && !context.HasPendingPostOperations
            && op.Outputs.Length == 1
            && preOldDst is { } oldDst
            && instruction.Operands.Length > 0
            && instruction.Operands[0].Register is { Class: not RegisterClass.Flags } dstReg)
        {
            var condOpId = context.NextOperation();
            var tempVal = context.AllocateTemp(
                dstReg.Width,
                op.Id,
                op.Evidence,
                Arm32LiftContext.ShapeForRegister(dstReg),
                "arm32.cond-body");
            var innerOp = op with
            {
                InstructionSize = 0,
                Outputs = [tempVal]
            };
            context.EmitPreOperation(innerOp);

            var flags = context.ReadFlags(op.Evidence);
            var selectAttrs = Attributes(instruction, "conditional-select", cond);
            return MachineOperation.Create(
                condOpId,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Select,
                [flags, tempVal, oldDst],
                context.WriteRegisters([dstReg], condOpId, op.Evidence),
                attributes: selectAttrs,
                evidence: op.Evidence);
        }

        return op;
    }

    private static MachineOperation LiftNormalDataOrVfp(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string baseOp,
        ConditionCode cond)
    {
        var (opCore, setsFlags) = StripFlagSuffix(baseOp);

        if (opCore.StartsWith("v", StringComparison.Ordinal))
        {
            return LiftVfp(context, instruction, opCore, cond);
        }

        switch (opCore)
        {
            case "mov":
                if (cond is not (ConditionCode.None or ConditionCode.Al)
                    && instruction.Operands.Length >= 2
                    && instruction.Operands[0].Register is { } movDst)
                {
                    var ev = Arm32LiftContext.EvidenceFor(instruction, "conditional-select");
                    var opId = context.NextOperation();
                    var srcVal = context.ReadOperands(instruction.Operands.Skip(1).Take(1), ev).FirstOrDefault();
                    var oldDst = context.ReadRegister(movDst, ev);
                    var flags = context.ReadFlags(ev);
                    return MachineOperation.Create(
                        opId,
                        instruction.Address,
                        instruction.Size,
                        instruction.Mnemonic,
                        MachineOpcode.Select,
                        [flags, srcVal, oldDst],
                        context.WriteRegisters([movDst], opId, ev),
                        attributes: Attributes(instruction, "conditional-select", cond),
                        evidence: ev);
                }

                return CreateData(context, instruction, MachineOpcode.Copy, "move", writesFlags: setsFlags);

            case "mvn":
                return CreateData(context, instruction, MachineOpcode.Or, "logical-or", invertRight: true, implicitZero: true, writesFlags: setsFlags);

            case "movw":
                return CreateMovWide(context, instruction, isTop: false);

            case "movt":
                return CreateMovWide(context, instruction, isTop: true);

            case "adr":
                return CreateAdr(context, instruction);

            case "add" or "addw":
                return CreateData(context, instruction, MachineOpcode.Add, "add", writesFlags: setsFlags);

            case "sub" or "subw":
                return CreateData(context, instruction, MachineOpcode.Subtract, "subtract", writesFlags: setsFlags);

            case "rsb":
                return CreateReverseSubtract(context, instruction, setsFlags);

            case "adc" or "sbc" or "rsc":
                return CreateCarryArithmetic(context, instruction, opCore, setsFlags);

            case "and":
                return CreateData(context, instruction, MachineOpcode.And, "logical-and", writesFlags: setsFlags);

            case "bic":
                return CreateData(context, instruction, MachineOpcode.And, "logical-and", invertRight: true, writesFlags: setsFlags);

            case "orr":
                return CreateData(context, instruction, MachineOpcode.Or, "logical-or", writesFlags: setsFlags);

            case "orn":
                return CreateData(context, instruction, MachineOpcode.Or, "logical-or", invertRight: true, writesFlags: setsFlags);

            case "eor":
                return CreateData(context, instruction, MachineOpcode.Xor, "logical-xor", writesFlags: setsFlags);

            case "lsl":
                return CreateData(context, instruction, MachineOpcode.ShiftLeft, "shift-left", writesFlags: setsFlags);

            case "lsr":
                return CreateData(context, instruction, MachineOpcode.LogicalShiftRight, "logical-shift-right", writesFlags: setsFlags);

            case "asr":
                return CreateData(context, instruction, MachineOpcode.ArithmeticShiftRight, "arithmetic-shift-right", writesFlags: setsFlags);

            case "ror":
                return CreateData(context, instruction, MachineOpcode.RotateRight, "rotate-right", writesFlags: setsFlags);

            case "rrx":
                return CreatePureOpaque(context, instruction, "rotate-right-extend", readsFlags: true, writesFlags: setsFlags);

            case "sxtb" or "sxth":
                return CreateExtend(context, instruction, opCore, signed: true);

            case "uxtb" or "uxth":
                return CreateExtend(context, instruction, opCore, signed: false);

            case "ubfx" or "sbfx" or "bfi" or "bfc":
                return CreatePureOpaque(context, instruction, $"bitfield-{opCore}", readDestination: opCore is "bfi" or "bfc");

            case "mul":
                return CreateData(context, instruction, MachineOpcode.Multiply, "multiply", writesFlags: setsFlags);

            case "mla":
                return CreateMla(context, instruction, setsFlags);

            case "mls":
                return CreateMls(context, instruction);

            case "umull" or "smull":
                return CreateLongMultiply(context, instruction, signed: opCore == "smull", setsFlags);

            case "sdiv":
                return CreateData(context, instruction, MachineOpcode.SignedDivide, "signed-divide");

            case "udiv":
                return CreateData(context, instruction, MachineOpcode.UnsignedDivide, "unsigned-divide");

            case "cmp" or "cmn" or "tst" or "teq":
                return CreateCompare(context, instruction, opCore);

            default:
                return CreateOpaque(context, instruction, $"未实现的 ARM32 指令 {instruction.Mnemonic}");
        }
    }

    private static MachineOperation LiftVfp(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string opCore,
        ConditionCode cond)
    {
        if (opCore == "vmrs")
        {
            var ev = Arm32LiftContext.EvidenceFor(instruction, "vfp-flags-transfer");
            var opId = context.NextOperation();
            var fpscr = context.ReadRegister(Arm32RegisterModel.Fpscr, ev);
            return MachineOperation.Create(
                opId,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Copy,
                [fpscr],
                [context.WriteFlags(opId, ev)],
                attributes: Attributes(instruction, "vfp-flags-transfer", cond),
                evidence: ev);
        }

        if (opCore == "vmov" || opCore.StartsWith("vmov.", StringComparison.Ordinal))
        {
            return CreateVfpMove(context, instruction, cond);
        }

        if (opCore.StartsWith("vadd", StringComparison.Ordinal))
        {
            return CreateFloatData(context, instruction, MachineOpcode.FloatAdd, "float-add", cond);
        }

        if (opCore.StartsWith("vsub", StringComparison.Ordinal))
        {
            return CreateFloatData(context, instruction, MachineOpcode.FloatSubtract, "float-subtract", cond);
        }

        if (opCore.StartsWith("vmul", StringComparison.Ordinal))
        {
            return CreateFloatData(context, instruction, MachineOpcode.FloatMultiply, "float-multiply", cond);
        }

        if (opCore.StartsWith("vdiv", StringComparison.Ordinal))
        {
            return CreateFloatData(context, instruction, MachineOpcode.FloatDivide, "float-divide", cond);
        }

        if (opCore.StartsWith("vneg", StringComparison.Ordinal))
        {
            return CreateFloatData(context, instruction, MachineOpcode.FloatNegate, "float-negate", cond);
        }

        if (opCore.StartsWith("vabs", StringComparison.Ordinal)
            || opCore.StartsWith("vsqrt", StringComparison.Ordinal)
            || opCore.StartsWith("vmla", StringComparison.Ordinal)
            || opCore.StartsWith("vmls", StringComparison.Ordinal)
            || opCore.StartsWith("vnmla", StringComparison.Ordinal)
            || opCore.StartsWith("vnmls", StringComparison.Ordinal)
            || opCore.StartsWith("vnmul", StringComparison.Ordinal))
        {
            var rmw = opCore.StartsWith("vmla", StringComparison.Ordinal)
                || opCore.StartsWith("vmls", StringComparison.Ordinal)
                || opCore.StartsWith("vnmla", StringComparison.Ordinal)
                || opCore.StartsWith("vnmls", StringComparison.Ordinal);
            return CreatePureFloatOpaque(context, instruction, $"float-{opCore}", rmw, cond);
        }

        if (opCore.StartsWith("vcmp", StringComparison.Ordinal))
        {
            return CreateVfpCompare(context, instruction, cond);
        }

        if (opCore == "vcvt" || opCore.StartsWith("vcvt.", StringComparison.Ordinal))
        {
            return CreateVfpConvert(context, instruction, opCore, cond);
        }

        return CreateOpaque(context, instruction, $"未实现的 VFP 指令 {instruction.Mnemonic}");
    }

    private static MachineOperation CreateVfpMove(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        ConditionCode cond)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "float-move");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "float-move", cond);

        if (instruction.Operands.Length == 2
            && instruction.Operands[0].Register is { Class: RegisterClass.Vector } dstVec)
        {
            if (instruction.Operands[1].Kind == OperandKind.Immediate
                && instruction.Operands[1].Immediate is { } immBits)
            {
                var fpBits = dstVec.Width == 64
                    ? unchecked((ulong)immBits)
                    : unchecked((uint)immBits);
                attrs["float-immediate"] = dstVec.Width.ToString(CultureInfo.InvariantCulture);
                return MachineOperation.Create(
                    opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                    MachineOpcode.Copy,
                    [context.Constant(fpBits, dstVec.Width, ev, MachineValueShape.Float(dstVec.Width, 64))],
                    context.WriteRegisters([dstVec], opId, ev),
                    attributes: attrs, evidence: ev);
            }

            if (instruction.Operands[1].Kind == OperandKind.Other
                && instruction.Operands[1].Text is { } fpText)
            {
                var numText = fpText.Trim().TrimStart('#');
                if (double.TryParse(numText, NumberStyles.Float, CultureInfo.InvariantCulture, out var parsed))
                {
                    var fpBits = dstVec.Width == 64
                        ? unchecked((ulong)BitConverter.DoubleToInt64Bits(parsed))
                        : unchecked((uint)BitConverter.SingleToInt32Bits((float)parsed));
                    attrs["float-immediate"] = dstVec.Width.ToString(CultureInfo.InvariantCulture);
                    return MachineOperation.Create(
                        opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                        MachineOpcode.Copy,
                        [context.Constant(fpBits, dstVec.Width, ev, MachineValueShape.Float(dstVec.Width, 64))],
                        context.WriteRegisters([dstVec], opId, ev),
                        attributes: attrs, evidence: ev);
                }
            }
        }

        // `vmov rLo, rHi, dN`
        if (instruction.Operands.Length == 3
            && instruction.Operands[0].Register is { Class: RegisterClass.GeneralPurpose } rLo
            && instruction.Operands[1].Register is { Class: RegisterClass.GeneralPurpose } rHi
            && instruction.Operands[2].Register is { Class: RegisterClass.Vector, Width: 64 } dSrc)
        {
            var dVal = context.ReadRegister(dSrc, ev);
            var sub0 = context.NextOperation();
            var loOut = context.WriteRegisters([rLo], sub0, ev);
            context.EmitPreOperation(MachineOperation.Create(
                sub0, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Subpiece,
                [dVal, context.Constant(0, 32, ev)], loOut,
                attributes: new Dictionary<string, string>(attrs) { ["offset"] = "0" }, evidence: ev));

            var hiOut = context.WriteRegisters([rHi], opId, ev);
            attrs["offset"] = "4";
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic, MachineOpcode.Subpiece,
                [dVal, context.Constant(4, 32, ev)], hiOut,
                attributes: attrs, evidence: ev);
        }

        // `vmov dN, rLo, rHi`
        if (instruction.Operands.Length == 3
            && instruction.Operands[0].Register is { Class: RegisterClass.Vector, Width: 64 } dDst
            && instruction.Operands[1].Register is { Class: RegisterClass.GeneralPurpose } srcLo
            && instruction.Operands[2].Register is { Class: RegisterClass.GeneralPurpose } srcHi)
        {
            var loVal = context.ReadRegister(srcLo, ev);
            var hiVal = context.ReadRegister(srcHi, ev);
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic, MachineOpcode.Piece,
                [hiVal, loVal],
                context.WriteRegisters([dDst], opId, ev),
                attributes: attrs, evidence: ev);
        }

        // `vmov rD, sN` / `vmov sN, rD`
        if (instruction.Operands.Length == 2
            && instruction.Operands[0].Register is { } dst
            && instruction.Operands[1].Register is { } src
            && dst.Class != src.Class)
        {
            var isIntToFloat = dst.Class == RegisterClass.Vector;
            attrs["bitcast-kind"] = isIntToFloat ? "int-to-float" : "float-to-int";
            if (isIntToFloat)
            {
                attrs["float-immediate"] = dst.Width.ToString(CultureInfo.InvariantCulture);
            }

            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic, MachineOpcode.BitCast,
                [context.ReadRegister(src, ev)],
                context.WriteRegisters([dst], opId, ev),
                attributes: attrs, evidence: ev);
        }

        return CreateFloatData(context, instruction, MachineOpcode.Copy, "float-move", cond);
    }

    private static MachineOperation CreateVfpCompare(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        ConditionCode cond)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "float-compare");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "float-compare", cond);
        var fpWidth = instruction.Operands
            .Select(o => o.Register)
            .FirstOrDefault(r => r is { Class: RegisterClass.Vector })?.Width ?? 32;
        attrs["fp-source-width"] = fpWidth.ToString(CultureInfo.InvariantCulture);

        var inputs = ImmutableArray.CreateBuilder<ValueId>(2);
        foreach (var op in instruction.Operands)
        {
            if (op.Register is { } r)
            {
                inputs.Add(context.ReadRegister(r, ev));
            }
            else if (op.Kind == OperandKind.Other && op.Text?.Trim() is "#0.0" or "0.0")
            {
                inputs.Add(context.Constant(0UL, fpWidth, ev, MachineValueShape.Float(fpWidth, 64)));
            }
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.FloatCompare,
            inputs.ToImmutable(),
            [context.WriteFpscr(opId, ev)],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateVfpConvert(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string opCore,
        ConditionCode cond)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "float-convert");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "float-convert", cond);

        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var src = instruction.Operands.Skip(1).FirstOrDefault()?.Register;
        if (opCore.StartsWith("vcvt.s32.", StringComparison.Ordinal)
            || opCore.StartsWith("vcvt.u32.", StringComparison.Ordinal)
            || opCore.StartsWith("vcvtr.s32.", StringComparison.Ordinal)
            || opCore.StartsWith("vcvtr.u32.", StringComparison.Ordinal))
        {
            attrs["float-convert-direction"] = "float-to-int";
            attrs["float-convert-signedness"] = opCore.Contains(".u32.", StringComparison.Ordinal) ? "unsigned" : "signed";
            attrs["fp-source-width"] = (src?.Width ?? 32).ToString(CultureInfo.InvariantCulture);
        }
        else if (opCore.StartsWith("vcvt.f32.s32", StringComparison.Ordinal)
            || opCore.StartsWith("vcvt.f32.u32", StringComparison.Ordinal)
            || opCore.StartsWith("vcvt.f64.s32", StringComparison.Ordinal)
            || opCore.StartsWith("vcvt.f64.u32", StringComparison.Ordinal))
        {
            attrs["float-convert-direction"] = "int-to-float";
            attrs["float-convert-signedness"] = opCore.Contains(".u32", StringComparison.Ordinal) ? "unsigned" : "signed";
        }
        else
        {
            attrs["fp-source-width"] = (src?.Width ?? 32).ToString(CultureInfo.InvariantCulture);
        }

        var inputs = src is not null ? ImmutableArray.Create(context.ReadRegister(src, ev)) : ImmutableArray<ValueId>.Empty;
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.FloatConvert,
            inputs, outputs, attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateFloatData(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        MachineOpcode opcode,
        string family,
        ConditionCode cond)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, family, cond);
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var srcWidth = instruction.Operands.Skip(1).Select(o => o.Register).FirstOrDefault(r => r is { Class: RegisterClass.Vector })?.Width
            ?? dst?.Width ?? 32;
        attrs["fp-source-width"] = srcWidth.ToString(CultureInfo.InvariantCulture);

        var inputs = context.ReadOperands(instruction.Operands.Skip(1), ev, immediateWidth: srcWidth);
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, inputs, outputs, attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreatePureFloatOpaque(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string family,
        bool readDestination,
        ConditionCode cond)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, family, cond);
        attrs["memory.effects"] = "none";
        attrs["ieee-scalar"] = "true";
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        if (dst is not null)
        {
            attrs["fp-source-width"] = dst.Width.ToString(CultureInfo.InvariantCulture);
        }

        var srcOps = readDestination ? instruction.Operands : instruction.Operands.Skip(1);
        var inputs = context.ReadOperands(srcOps, ev);
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs, outputs, attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateSimple(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        MachineOpcode opcode,
        string family)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            opcode,
            [],
            [],
            attributes: Attributes(instruction, family),
            evidence: ev);
    }

    private static MachineOperation CreateMemoryFence(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "memory-fence");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "memory-fence");
        attrs["memory-fence"] = "true";
        attrs["memory.fence"] = mnemonic;
        attrs["clobbers"] = "memory";
        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque,
            [], [],
            memoryInput: memIn, memoryOutput: memOut, memoryRegion: MemoryRegion.UnknownHeap,
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateData(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        MachineOpcode opcode,
        string family,
        bool invertRight = false,
        bool implicitZero = false,
        bool writesFlags = false)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;

        var sourceOps = instruction.Operands.Skip(1).ToList();
        if (!TryResolveShiftedSourceOps(context, instruction, sourceOps, minCountForShift: 2, ev, out var modifier, out var inputs))
        {
            return CreateOpaque(context, instruction, $"未识别的移位操作数 {instruction.Mnemonic}");
        }
        if (implicitZero)
        {
            inputs = [context.Constant(0, 32, ev), .. inputs];
        }

        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : ImmutableArray<ValueId>.Empty;

        var attrs = Attributes(instruction, family);
        if (invertRight)
        {
            attrs["invert-rhs"] = "true";
        }

        var op = MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, inputs, outputs, attributes: attrs, evidence: ev, inputModifier: modifier);

        if (writesFlags && outputs.Length == 1)
        {
            var cmpOpId = context.NextOperation();
            var cmpAttrs = Attributes(instruction, "flag-update");
            cmpAttrs["compare-width"] = "32";
            cmpAttrs["synthetic-micro-op"] = "true";
            var cmpInputs = opcode == MachineOpcode.Subtract && inputs.Length == 2
                && instruction.Operands.Length >= 2
                && instruction.Operands[1].Register?.CanonicalName != dst?.CanonicalName
                    ? ImmutableArray.Create(inputs[0], inputs[1])
                    : ImmutableArray.Create(outputs[0], context.Constant(0, 32, ev));
            cmpAttrs["compare-kind"] = cmpInputs.Length == 2 && opcode == MachineOpcode.And ? "tst" : "cmp";
            context.EmitPostOperation(MachineOperation.Create(
                cmpOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
                cmpInputs, [context.WriteFlags(cmpOpId, ev)], attributes: cmpAttrs, evidence: ev));
        }

        return op;
    }

    private static MachineOperation CreateMovWide(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        bool isTop)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, isTop ? "movt" : "movw");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var imm = (ulong)(uint)(instruction.Operands.Skip(1).FirstOrDefault()?.Immediate ?? 0);
        var attrs = Attributes(instruction, isTop ? "movt" : "movw");
        if (!isTop)
        {
            attrs["insert-offset"] = "0";
            attrs["insert-width"] = "16";
            attrs["preserve-other-bits"] = "false";
            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Copy,
                [context.Constant(imm & 0xFFFFUL, 32, ev)],
                dst is not null ? context.WriteRegisters([dst], opId, ev) : [],
                attributes: attrs, evidence: ev);
        }

        attrs["insert-offset"] = "16";
        attrs["insert-width"] = "16";
        attrs["preserve-other-bits"] = "true";
        var prev = dst is not null ? context.ReadRegister(dst, ev) : context.Constant(0, 32, ev);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Piece,
            [prev, context.Constant((imm & 0xFFFFUL) << 16, 32, ev)],
            dst is not null ? context.WriteRegisters([dst], opId, ev) : [],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateAdr(
        Arm32LiftContext context,
        DecodedInstruction instruction)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "address");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var target = (ulong)(uint)(instruction.Operands.Skip(1).FirstOrDefault()?.Immediate ?? 0);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Address,
            [context.Constant(target, 32, ev, MachineValueShape.Address(32, 32))],
            dst is not null ? context.WriteRegisters([dst], opId, ev) : [],
            memoryRegion: MemoryRegion.Global,
            attributes: Attributes(instruction, "address"),
            evidence: ev);
    }

    private static MachineOperation CreateReverseSubtract(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        bool writesFlags)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "subtract");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var srcOps = instruction.Operands.Skip(1).ToList();
        if (!TryResolveShiftedSourceOps(context, instruction, srcOps, minCountForShift: 3, ev, out var modifier, out var rawInputs))
        {
            return CreateOpaque(context, instruction, $"未识别的移位操作数 {instruction.Mnemonic}");
        }
        var reversed = rawInputs.Length >= 2
            ? ImmutableArray.Create(rawInputs[1], rawInputs[0])
            : rawInputs;
        var outputs = dst is not null ? context.WriteRegisters([dst], opId, ev) : [];
        var op = MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Subtract, reversed, outputs,
            attributes: Attributes(instruction, "subtract"), evidence: ev, inputModifier: modifier);
        if (writesFlags && outputs.Length == 1)
        {
            var cmpOpId = context.NextOperation();
            var cmpAttrs = Attributes(instruction, "flag-update");
            cmpAttrs["compare-width"] = "32";
            cmpAttrs["compare-kind"] = "cmp";
            cmpAttrs["synthetic-micro-op"] = "true";
            context.EmitPostOperation(MachineOperation.Create(
                cmpOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
                [outputs[0], context.Constant(0, 32, ev)], [context.WriteFlags(cmpOpId, ev)],
                attributes: cmpAttrs, evidence: ev));
        }

        return op;
    }

    private static MachineOperation CreateCarryArithmetic(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string opCore,
        bool writesFlags)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "carry-arithmetic");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var srcOps = instruction.Operands.Skip(1).ToList();
        if (!TryResolveShiftedSourceOps(context, instruction, srcOps, minCountForShift: 3, ev, out var modifier, out var resolvedInputs))
        {
            return CreateOpaque(context, instruction, $"未识别的移位操作数 {instruction.Mnemonic}");
        }

        var inputs = resolvedInputs.ToBuilder();
        inputs.Add(context.ReadFlags(ev));
        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        if (dst is not null)
        {
            outputs.AddRange(context.WriteRegisters([dst], opId, ev));
        }

        if (writesFlags)
        {
            outputs.Add(context.WriteFlags(opId, ev));
        }

        var attrs = Attributes(instruction, "carry-arithmetic");
        attrs["memory.effects"] = "none";
        attrs["reads-flags"] = "true";
        attrs["carry-op"] = opCore;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), outputs.ToImmutable(),
            attributes: attrs, evidence: ev, inputModifier: modifier);
    }

    private static MachineOperation CreateExtend(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string opCore,
        bool signed)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, signed ? "sign-extend" : "zero-extend");
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var srcOp = instruction.Operands.Skip(1).FirstOrDefault()?.Register;
        var srcWidth = opCore.EndsWith('b') ? 8 : 16;
        var attrs = Attributes(instruction, signed ? "sign-extend" : "zero-extend");
        attrs["source-width"] = srcWidth.ToString(CultureInfo.InvariantCulture);

        ImmutableArray<ValueId> inputs;
        if (srcOp is not null)
        {
            var rmVal = context.ReadRegister(srcOp, ev);
            if (instruction.Operands.Length >= 3
                && instruction.Operands[2].Modifier is { IsNone: false, Kind: OperandShiftKind.Ror } rotMod
                && rotMod.Amount > 0)
            {
                var rotOpId = context.NextOperation();
                var rotTemp = context.AllocateTemp(32, rotOpId, ev, MachineValueShape.Integer(32, 32), "arm32.extend-ror");
                context.EmitPreOperation(MachineOperation.Create(
                    rotOpId,
                    instruction.Address,
                    0,
                    "ror",
                    MachineOpcode.RotateRight,
                    [rmVal, context.Constant((ulong)rotMod.Amount, 32, ev)],
                    [rotTemp],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                    {
                        ["synthetic-micro-op"] = "true"
                    },
                    evidence: ev));
                rmVal = rotTemp;
            }

            inputs = ImmutableArray.Create(rmVal);
        }
        else
        {
            inputs = ImmutableArray<ValueId>.Empty;
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            signed ? MachineOpcode.SignExtend : MachineOpcode.ZeroExtend,
            inputs,
            dst is not null ? context.WriteRegisters([dst], opId, ev) : [],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateMla(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        bool writesFlags)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "mla");
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var rn = instruction.Operands.Skip(1).FirstOrDefault()?.Register;
        var rm = instruction.Operands.Skip(2).FirstOrDefault()?.Register;
        var ra = instruction.Operands.Skip(3).FirstOrDefault()?.Register;
        if (dst is null || rn is null || rm is null || ra is null)
        {
            return CreateOpaque(context, instruction, "mla 操作数缺失");
        }

        var mulOpId = context.NextOperation();
        var prod = context.AllocateTemp(32, mulOpId, ev, MachineValueShape.Integer(32, 32), "mla.prod");
        context.EmitPreOperation(MachineOperation.Create(
            mulOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Multiply,
            [context.ReadRegister(rn, ev), context.ReadRegister(rm, ev)], [prod],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));

        var addOpId = context.NextOperation();
        var raVal = context.ReadRegister(ra, ev);
        var outputs = context.WriteRegisters([dst], addOpId, ev);
        if (writesFlags)
        {
            var cmpOpId = context.NextOperation();
            context.EmitPostOperation(MachineOperation.Create(
                cmpOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
                [outputs[0], context.Constant(0, 32, ev)], [context.WriteFlags(cmpOpId, ev)],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["compare-kind"] = "cmp",
                    ["compare-width"] = "32",
                    ["synthetic-micro-op"] = "true"
                },
                evidence: ev));
        }

        return MachineOperation.Create(
            addOpId, instruction.Address, instruction.Size, instruction.Mnemonic, MachineOpcode.Add,
            [prod, raVal], outputs, attributes: Attributes(instruction, "mla"), evidence: ev);
    }

    private static MachineOperation CreateMls(
        Arm32LiftContext context,
        DecodedInstruction instruction)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "mls");
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var rn = instruction.Operands.Skip(1).FirstOrDefault()?.Register;
        var rm = instruction.Operands.Skip(2).FirstOrDefault()?.Register;
        var ra = instruction.Operands.Skip(3).FirstOrDefault()?.Register;
        if (dst is null || rn is null || rm is null || ra is null)
        {
            return CreateOpaque(context, instruction, "mls 操作数缺失");
        }

        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.MultiplySubtract,
            [context.ReadRegister(rn, ev), context.ReadRegister(rm, ev), context.ReadRegister(ra, ev)],
            context.WriteRegisters([dst], opId, ev),
            attributes: Attributes(instruction, "mls"), evidence: ev);
    }

    private static MachineOperation CreateLongMultiply(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        bool signed,
        bool writesFlags)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, signed ? "smull" : "umull");
        var rdLo = instruction.Operands.FirstOrDefault()?.Register;
        var rdHi = instruction.Operands.Skip(1).FirstOrDefault()?.Register;
        var rn = instruction.Operands.Skip(2).FirstOrDefault()?.Register;
        var rm = instruction.Operands.Skip(3).FirstOrDefault()?.Register;
        if (rdLo is null || rdHi is null || rn is null || rm is null)
        {
            return CreateOpaque(context, instruction, "长乘法操作数缺失");
        }

        var mulOpId = context.NextOperation();
        var prod64 = context.AllocateTemp(64, mulOpId, ev, MachineValueShape.Integer(64, 64), "long-mul.prod64");
        var attrs = Attributes(instruction, signed ? "smull" : "umull");
        attrs["signedness"] = signed ? "signed" : "unsigned";

        var loOpId = context.NextOperation();
        var loOut = context.WriteRegisters([rdLo], loOpId, ev);
        context.EmitPostOperation(MachineOperation.Create(
            loOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Subpiece,
            [prod64, context.Constant(0, 32, ev)], loOut,
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["offset"] = "0", ["synthetic-micro-op"] = "true" },
            evidence: ev));

        var hiOpId = context.NextOperation();
        var hiOut = context.WriteRegisters([rdHi], hiOpId, ev);
        context.EmitPostOperation(MachineOperation.Create(
            hiOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Subpiece,
            [prod64, context.Constant(4, 32, ev)], hiOut,
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["offset"] = "4", ["synthetic-micro-op"] = "true" },
            evidence: ev));

        if (writesFlags)
        {
            var cmpOpId = context.NextOperation();
            context.EmitPostOperation(MachineOperation.Create(
                cmpOpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
                [prod64, context.Constant(0, 64, ev)], [context.WriteFlags(cmpOpId, ev)],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["compare-kind"] = "cmp",
                    ["compare-width"] = "64",
                    ["synthetic-micro-op"] = "true"
                },
                evidence: ev));
        }

        return MachineOperation.Create(
            mulOpId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Multiply,
            [context.ReadRegister(rn, ev), context.ReadRegister(rm, ev)],
            [prod64],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreateCompare(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string opCore)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, "integer-compare");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "integer-compare");
        attrs["compare-kind"] = opCore;
        attrs["compare-width"] = "32";
        if (opCore == "cmn")
        {
            attrs["comparison-operation"] = "add";
        }
        else if (opCore == "tst")
        {
            attrs["comparison-operation"] = "and";
        }
        else if (opCore == "teq")
        {
            attrs["comparison-operation"] = "xor";
        }

        var ops = instruction.Operands.ToList();
        if (!TryResolveShiftedSourceOps(context, instruction, ops, minCountForShift: 3, ev, out var modifier, out var inputs))
        {
            return CreateOpaque(context, instruction, $"未识别的移位操作数 {instruction.Mnemonic}");
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Compare,
            inputs,
            [context.WriteFlags(opId, ev)],
            attributes: attrs, evidence: ev, inputModifier: modifier);
    }

    private static MachineOperation CreatePureOpaque(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        string family,
        bool readsFlags = false,
        bool writesFlags = false,
        bool readDestination = false)
    {
        var ev = Arm32LiftContext.EvidenceFor(instruction, family);
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var srcOps = readDestination ? instruction.Operands : instruction.Operands.Skip(1);
        var inputs = context.ReadOperands(srcOps, ev).ToBuilder();
        if (readsFlags)
        {
            inputs.Add(context.ReadFlags(ev));
        }

        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        if (dst is not null)
        {
            outputs.AddRange(context.WriteRegisters([dst], opId, ev));
        }

        if (writesFlags)
        {
            outputs.Add(context.WriteFlags(opId, ev));
        }

        var attrs = Attributes(instruction, family);
        attrs["memory.effects"] = "none";
        attrs["reads-destination"] = readDestination ? "true" : "false";
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), outputs.ToImmutable(),
            attributes: attrs, evidence: ev);
    }

    internal static bool HasFlagSuffix(string baseOp) => StripFlagSuffix(baseOp).SetsFlags;

    private static bool TryResolveShiftedSourceOps(
        Arm32LiftContext context,
        DecodedInstruction instruction,
        List<Operand> sourceOps,
        int minCountForShift,
        EvidenceSet ev,
        out OperandModifier modifier,
        out ImmutableArray<ValueId> inputs)
    {
        modifier = OperandModifier.None;
        if (sourceOps.Count >= minCountForShift && sourceOps[^1].Kind == OperandKind.Other)
        {
            var other = sourceOps[^1];
            sourceOps.RemoveAt(sourceOps.Count - 1);
            if (!other.Modifier.IsNone)
            {
                modifier = other.Modifier;
                inputs = context.ReadOperands(sourceOps, ev, immediateWidth: 32);
                return true;
            }

            if (other.Register is { } shiftReg)
            {
                var text = other.Text?.Trim() ?? string.Empty;
                MachineOpcode? shiftOpcode = text switch
                {
                    _ when text.StartsWith("lsl", StringComparison.OrdinalIgnoreCase) => MachineOpcode.ShiftLeft,
                    _ when text.StartsWith("lsr", StringComparison.OrdinalIgnoreCase) => MachineOpcode.LogicalShiftRight,
                    _ when text.StartsWith("asr", StringComparison.OrdinalIgnoreCase) => MachineOpcode.ArithmeticShiftRight,
                    _ when text.StartsWith("ror", StringComparison.OrdinalIgnoreCase) => MachineOpcode.RotateRight,
                    _ => null
                };
                if (shiftOpcode is null)
                {
                    inputs = [];
                    return false;
                }

                var rawInputs = context.ReadOperands(sourceOps, ev, immediateWidth: 32);
                if (rawInputs.Length == 0)
                {
                    inputs = [];
                    return false;
                }

                var rsVal = context.ReadRegister(shiftReg, ev);
                var shOpId = context.NextOperation();
                var shTemp = context.AllocateTemp(32, shOpId, ev, MachineValueShape.Integer(32, 32), "arm32.reg-shift");
                context.EmitPreOperation(MachineOperation.Create(
                    shOpId,
                    instruction.Address,
                    0,
                    text.Split(' ')[0].ToLowerInvariant(),
                    shiftOpcode.Value,
                    [rawInputs[^1], rsVal],
                    [shTemp],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                    {
                        ["synthetic-micro-op"] = "true"
                    },
                    evidence: ev));
                var builder = rawInputs.ToBuilder();
                builder[^1] = shTemp;
                inputs = builder.ToImmutable();
                return true;
            }

            if (string.Equals(other.Text?.Trim(), "rrx", StringComparison.OrdinalIgnoreCase))
            {
                var rawInputs = context.ReadOperands(sourceOps, ev, immediateWidth: 32);
                if (rawInputs.Length == 0)
                {
                    inputs = [];
                    return false;
                }

                var flagsVal = context.ReadFlags(ev);
                var rrxOpId = context.NextOperation();
                var rrxTemp = context.AllocateTemp(32, rrxOpId, ev, MachineValueShape.Integer(32, 32), "arm32.rrx");
                context.EmitPreOperation(MachineOperation.Create(
                    rrxOpId,
                    instruction.Address,
                    0,
                    "rrx",
                    MachineOpcode.Opaque,
                    [rawInputs[^1], flagsVal],
                    [rrxTemp],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                    {
                        ["family"] = "rotate-right-extend",
                        ["mnemonic"] = "rrx",
                        ["memory.effects"] = "none",
                        ["reads-flags"] = "true",
                        ["synthetic-micro-op"] = "true"
                    },
                    evidence: ev));
                var builder = rawInputs.ToBuilder();
                builder[^1] = rrxTemp;
                inputs = builder.ToImmutable();
                return true;
            }

            inputs = [];
            return false;
        }

        inputs = context.ReadOperands(sourceOps, ev, immediateWidth: 32);
        return true;
    }

    private static (string OpCore, bool SetsFlags) StripFlagSuffix(string baseOp)
    {
        if (baseOp is "adds" or "subs" or "rsbs" or "adcs" or "sbcs" or "rscs"
            or "ands" or "bics" or "orrs" or "orns" or "eors"
            or "movs" or "mvns" or "muls" or "mlas" or "umulls" or "smulls"
            or "lsls" or "lsrs" or "asrs" or "rors" or "rrxs")
        {
            return (baseOp[..^1], true);
        }

        return (baseOp, false);
    }

    private static Dictionary<string, string> Attributes(
        DecodedInstruction instruction,
        string family,
        ConditionCode? overrideCond = null)
    {
        var attributes = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = family,
            ["mnemonic"] = instruction.NormalizedMnemonic
        };
        var cond = overrideCond ?? instruction.Condition;
        if (cond is not (ConditionCode.None or ConditionCode.Al))
        {
            attributes["condition"] = cond.ToString().ToLowerInvariant();
        }

        if (instruction.BranchTarget is { } target)
        {
            attributes["target"] = $"0x{target:X}";
        }

        if (!string.IsNullOrWhiteSpace(instruction.OperandText))
        {
            attributes["operand-text"] = instruction.OperandText;
        }

        if (instruction.RawWord is { } word)
        {
            attributes["raw-word"] = $"0x{word:X8}";
        }

        return attributes;
    }
}
