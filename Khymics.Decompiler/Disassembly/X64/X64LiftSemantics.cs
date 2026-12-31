using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class X64LiftSemantics
{
    public static MachineOperation Lift(
        X64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var mnem = instruction.NormalizedMnemonic;
        if (mnem.StartsWith("lock ", StringComparison.Ordinal))
        {
            return LiftAtomicOrRmw(context, instruction, mnem[5..], isLocked: true);
        }

        if (mnem is "cmpxchg" or "xadd" or "cmpxchg8b" or "cmpxchg16b")
        {
            return LiftAtomicOrRmw(context, instruction, mnem, isLocked: false);
        }

        if (mnem is "nop" or "pause" or "endbr64")
        {
            return CreateSimple(context, instruction, MachineOpcode.Nop, mnem);
        }

        if (mnem is "lfence" or "mfence" or "sfence")
        {
            return CreateMemoryFence(context, instruction, mnem);
        }

        if (X64InstructionFlowClassifier.Instance.Classify(instruction) != MachineFlowKind.Normal)
        {
            return LiftControlFlow(context, instruction, mnem, outgoing);
        }

        return mnem switch
        {
            "push" => LiftPush(context, instruction),
            "pop" => LiftPop(context, instruction),
            "leave" => LiftLeave(context, instruction),
            "lea" => LiftLea(context, instruction),
            "mov" or "movabs" => LiftMov(context, instruction),
            "movzx" => LiftExtendMove(context, instruction, signed: false),
            "movsx" or "movsxd" => LiftExtendMove(context, instruction, signed: true),
            "xchg" => LiftXchg(context, instruction),
            "cbw" or "cwde" or "cdqe" => LiftSignExtendAcc(context, instruction, mnem),
            "cwd" or "cdq" or "cqo" => LiftSignSplitAcc(context, instruction, mnem),
            "add" or "sub" or "and" or "or" or "xor" => LiftBinaryAlu(context, instruction, mnem),
            "adc" or "sbb" => LiftCarryBinary(context, instruction, mnem),
            "inc" or "dec" => LiftIncDec(context, instruction, isInc: mnem == "inc"),
            "neg" or "not" => LiftUnary(context, instruction, isNeg: mnem == "neg"),
            "shl" or "shr" or "sar" or "ror" => LiftShiftRotate(context, instruction, mnem),
            "rol" or "rcl" or "rcr" => CreatePureOpaque(context, instruction, $"rotate-{mnem}", readsDst: true, writesFlags: true),
            "imul" => LiftImul(context, instruction),
            "mul" => LiftMul1Op(context, instruction),
            "idiv" or "div" => LiftDiv(context, instruction, signed: mnem == "idiv"),
            "cmp" or "test" => LiftCompare(context, instruction, isTest: mnem == "test"),
            var s when s.StartsWith("set", StringComparison.Ordinal) => LiftSetcc(context, instruction),
            var c when c.StartsWith("cmov", StringComparison.Ordinal) => LiftCmovcc(context, instruction),
            "movss" or "movsd" or "vmovss" or "vmovsd" or "movaps" or "movapd" or "movups" or "movupd" =>
                LiftFloatMove(context, instruction, mnem),
            "movd" or "movq" => LiftMovDOrQ(context, instruction, mnem),
            "addss" or "addsd" or "vaddss" or "vaddsd"
                or "subss" or "subsd" or "vsubss" or "vsubsd"
                or "mulss" or "mulsd" or "vmulss" or "vmulsd"
                or "divss" or "divsd" or "vdivss" or "vdivsd" =>
                LiftFloatBinary(context, instruction, mnem),
            "xorps" or "xorpd" or "vxorps" or "vxorpd" => LiftXorFloat(context, instruction, mnem),
            "sqrtss" or "sqrtsd" or "vsqrtss" or "vsqrtsd"
                or "minss" or "minsd" or "vminss" or "vminsd"
                or "maxss" or "maxsd" or "vmaxss" or "vmaxsd" =>
                LiftFloatPureOpaque(context, instruction, mnem),
            "ucomiss" or "ucomisd" or "comiss" or "comisd" or "vucomiss" or "vucomisd" or "vcomiss" or "vcomisd" =>
                LiftFloatCompare(context, instruction, mnem),
            "cvtsi2ss" or "cvtsi2sd" or "vcvtsi2ss" or "vcvtsi2sd"
                or "cvttss2si" or "cvttsd2si" or "cvtss2si" or "cvtsd2si"
                or "vcvttss2si" or "vcvttsd2si" or "vcvtss2si" or "vcvtsd2si"
                or "cvtss2sd" or "cvtsd2ss" or "vcvtss2sd" or "vcvtsd2ss" =>
                LiftFloatConvert(context, instruction, mnem),
            _ => CreateOpaque(context, instruction, $"未实现的 x64 指令 {instruction.Mnemonic}")
        };
    }

    private static MachineOperation LiftExtendMove(
        X64LiftContext context,
        DecodedInstruction instruction,
        bool signed)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, signed ? "sign-extend" : "zero-extend");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dst)
        {
            return CreateOpaque(context, instruction, "扩展传送操作数不足");
        }

        var srcOp = instruction.Operands[1];
        var srcWidthBits = srcOp.Kind == OperandKind.Register && srcOp.Register is { } sr
            ? sr.Width
            : InferMemBytes(instruction, srcOp, dst.Width / 8) * 8;
        var srcVal = ReadSourceOperand(context, instruction, srcOp, srcWidthBits, ev);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, signed ? "sign-extend" : "zero-extend");
        attrs["source-width"] = srcWidthBits.ToString(CultureInfo.InvariantCulture);
        var opcode = srcWidthBits == dst.Width
            ? MachineOpcode.Copy
            : srcWidthBits > dst.Width
                ? MachineOpcode.Truncate
                : signed ? MachineOpcode.SignExtend : MachineOpcode.ZeroExtend;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode,
            [srcVal], context.WriteRegisters([dst], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftXchg(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "xchg");
        if (instruction.Operands.Length < 2
            || instruction.Operands[0].Register is not { } r0
            || instruction.Operands[1].Register is not { } r1)
        {
            return CreateOpaque(context, instruction, "xchg 内存交换");
        }

        var v0 = context.ReadRegister(r0, ev);
        var v1 = context.ReadRegister(r1, ev);
        if (string.Equals(r0.Name, r1.Name, StringComparison.OrdinalIgnoreCase))
        {
            return CreateSimple(context, instruction, MachineOpcode.Nop, "xchg");
        }

        var tmpId = context.NextOperation();
        var tmp0 = context.AllocateTemp(r0.Width, tmpId, ev, X64LiftContext.ShapeForRegister(r0), "xchg.tmp");
        context.EmitPreOperation(MachineOperation.Create(
            tmpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Copy,
            [v0], [tmp0],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));

        var preId = context.NextOperation();
        context.EmitPreOperation(MachineOperation.Create(
            preId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Copy,
            [v1], context.WriteRegisters([r0], preId, ev),
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));
        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic, MachineOpcode.Copy,
            [tmp0], context.WriteRegisters([r1], opId, ev),
            attributes: Attributes(instruction, "xchg"), evidence: ev);
    }

    private static MachineOperation LiftSignExtendAcc(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "sign-extend");
        var opId = context.NextOperation();
        var (srcReg, dstReg, srcBits) = mnem switch
        {
            "cbw" => (X64RegisterModel.Gpr(0, 8, false), X64RegisterModel.Gpr(0, 16, false), 8),
            "cwde" => (X64RegisterModel.Gpr(0, 16, false), X64RegisterModel.Gpr(0, 32, false), 16),
            _ => (X64RegisterModel.Gpr(0, 32, false), X64RegisterModel.Gpr(0, 64, true), 32)
        };
        var attrs = Attributes(instruction, "sign-extend");
        attrs["source-width"] = srcBits.ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.SignExtend,
            [context.ReadRegister(srcReg, ev)],
            context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftSignSplitAcc(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "sign-split");
        var opId = context.NextOperation();
        var width = mnem == "cqo" ? 64 : (mnem == "cwd" ? 16 : 32);
        var srcReg = X64RegisterModel.Gpr(0, width, true);
        var dstReg = X64RegisterModel.Gpr(2, width, true);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.ArithmeticShiftRight,
            [context.ReadRegister(srcReg, ev), context.Constant((ulong)(width - 1), width, ev)],
            context.WriteRegisters([dstReg], opId, ev),
            attributes: Attributes(instruction, "sign-split"), evidence: ev);
    }

    private static MachineOperation LiftBinaryAlu(
        X64LiftContext context,
        DecodedInstruction instruction,
        string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "alu");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "ALU 操作数不足");
        }

        var dstOp = instruction.Operands[0];
        var srcOp = instruction.Operands[1];
        var width = InferOperandWidthBits(instruction, dstOp, srcOp);
        var opcode = mnem switch
        {
            "add" => MachineOpcode.Add,
            "sub" => MachineOpcode.Subtract,
            "and" => MachineOpcode.And,
            "or" => MachineOpcode.Or,
            _ => MachineOpcode.Xor
        };

        // Self-xor zeroing idiom (`xor eax, eax`, `xor rdi, rdi` when width >= 32)
        if (mnem == "xor"
            && width >= 32
            && dstOp.Kind == OperandKind.Register
            && srcOp.Kind == OperandKind.Register
            && dstOp.Register is { } xr0
            && srcOp.Register is { } xr1
            && string.Equals(xr0.CanonicalName, xr1.CanonicalName, StringComparison.OrdinalIgnoreCase))
        {
            var zeroOpId = context.NextOperation();
            var zeroOuts = context.WriteRegisters([xr0], zeroOpId, ev);
            EmitFlagUpdate(context, instruction, zeroOuts[0], context.Constant(0, width, ev), width, ev);
            return MachineOperation.Create(
                zeroOpId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Copy,
                [context.Constant(0, width, ev)],
                zeroOuts,
                attributes: Attributes(instruction, "zero-idiom"), evidence: ev);
        }

        if (dstOp.Kind == OperandKind.Memory && dstOp.Memory is { } mem)
        {
            var loaded = EmitPreLoad(context, instruction, mem, width / 8, ev);
            var rhs = ReadSourceOperand(context, instruction, srcOp, width, ev);
            var aluId = context.NextOperation();
            var res = context.AllocateTemp(width, aluId, ev, MachineValueShape.Integer(width, 64), "rmw.alu");
            context.EmitPreOperation(MachineOperation.Create(
                aluId, instruction.Address, 0, instruction.Mnemonic, opcode, [loaded, rhs], [res],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                evidence: ev));
            EmitFlagUpdate(context, instruction, res, context.Constant(0, width, ev), width, ev);
            return EmitMainStore(context, instruction, mem, res, width / 8, ev);
        }

        if (dstOp.Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "ALU 目的操作数无效");
        }

        var lhs = context.ReadRegister(dstReg, ev);
        var rhsVal = ReadSourceOperand(context, instruction, srcOp, width, ev);
        if (opcode == MachineOpcode.Subtract)
        {
            var lhsTmpId = context.NextOperation();
            var lhsTmp = context.AllocateTemp(width, lhsTmpId, ev, X64LiftContext.ShapeForRegister(dstReg), "sub.lhs");
            context.EmitPreOperation(MachineOperation.Create(
                lhsTmpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Copy,
                [lhs], [lhsTmp],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                evidence: ev));
            var cmpRhs = srcOp.Kind == OperandKind.Register
                && string.Equals(srcOp.Register?.CanonicalName, dstReg.CanonicalName, StringComparison.OrdinalIgnoreCase)
                && srcOp.Register?.ElementIndex == dstReg.ElementIndex
                    ? lhsTmp
                    : rhsVal;
            var subOpId = context.NextOperation();
            var subOuts = context.WriteRegisters([dstReg], subOpId, ev);
            EmitFlagUpdate(context, instruction, lhsTmp, cmpRhs, width, ev);
            return MachineOperation.Create(
                subOpId, instruction.Address, instruction.Size, instruction.Mnemonic,
                opcode, [lhs, rhsVal], subOuts,
                attributes: Attributes(instruction, "alu"), evidence: ev);
        }

        var opId = context.NextOperation();
        var outputs = context.WriteRegisters([dstReg], opId, ev);
        EmitFlagUpdate(context, instruction, outputs[0], context.Constant(0, width, ev), width, ev);

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, [lhs, rhsVal], outputs,
            attributes: Attributes(instruction, "alu"), evidence: ev);
    }

    private static MachineOperation LiftCarryBinary(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "carry-arithmetic");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "带进位算术未支持内存目的");
        }

        var width = dstReg.Width;
        var opId = context.NextOperation();
        var lhs = context.ReadRegister(dstReg, ev);
        var rhs = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
        var flags = context.ReadFlags(ev);
        var outputs = context.WriteRegisters([dstReg], opId, ev);
        var cmpId = context.NextOperation();
        context.EmitPostOperation(MachineOperation.Create(
            cmpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
            [outputs[0], context.Constant(0, width, ev)], [context.WriteFlags(cmpId, ev)],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal)
            {
                ["compare-kind"] = "cmp",
                ["compare-width"] = width.ToString(CultureInfo.InvariantCulture),
                ["synthetic-micro-op"] = "true"
            },
            evidence: ev));
        var attrs = Attributes(instruction, "carry-arithmetic");
        attrs["memory.effects"] = "none";
        attrs["reads-flags"] = "true";
        attrs["carry-op"] = mnem;
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, [lhs, rhs, flags], outputs, attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftIncDec(X64LiftContext context, DecodedInstruction instruction, bool isInc)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, isInc ? "inc" : "dec");
        if (instruction.Operands.Length < 1)
        {
            return CreateOpaque(context, instruction, "inc/dec 缺少操作数");
        }

        var dstOp = instruction.Operands[0];
        var width = InferOperandWidthBits(instruction, dstOp, null);
        var opcode = isInc ? MachineOpcode.Add : MachineOpcode.Subtract;
        var one = context.Constant(1, width, ev);

        if (dstOp.Kind == OperandKind.Memory && dstOp.Memory is { } mem)
        {
            var loaded = EmitPreLoad(context, instruction, mem, width / 8, ev);
            var aluId = context.NextOperation();
            var res = context.AllocateTemp(width, aluId, ev, MachineValueShape.Integer(width, 64), "rmw.incdec");
            context.EmitPreOperation(MachineOperation.Create(
                aluId, instruction.Address, 0, instruction.Mnemonic, opcode, [loaded, one], [res],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
                evidence: ev));
            EmitFlagUpdate(context, instruction, res, context.Constant(0, width, ev), width, ev);
            return EmitMainStore(context, instruction, mem, res, width / 8, ev);
        }

        if (dstOp.Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "inc/dec 目的无效");
        }

        var lhs = context.ReadRegister(dstReg, ev);
        var opId = context.NextOperation();
        var outputs = context.WriteRegisters([dstReg], opId, ev);
        EmitFlagUpdate(context, instruction, outputs[0], context.Constant(0, width, ev), width, ev);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, [lhs, one], outputs, attributes: Attributes(instruction, isInc ? "inc" : "dec"), evidence: ev);
    }

    private static MachineOperation LiftUnary(X64LiftContext context, DecodedInstruction instruction, bool isNeg)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, isNeg ? "negate" : "not");
        if (instruction.Operands.Length < 1 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "一元算术操作数无效");
        }

        var width = dstReg.Width;
        var opId = context.NextOperation();
        var src = context.ReadRegister(dstReg, ev);
        var zero = context.Constant(0, width, ev);
        var attrs = Attributes(instruction, isNeg ? "negate" : "not");
        if (!isNeg)
        {
            attrs["invert-rhs"] = "true";
        }

        var outputs = context.WriteRegisters([dstReg], opId, ev);
        if (isNeg)
        {
            EmitFlagUpdate(context, instruction, outputs[0], zero, width, ev);
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            isNeg ? MachineOpcode.Subtract : MachineOpcode.Or,
            [zero, src], outputs, attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftShiftRotate(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, mnem);
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "移位目的操作数无效");
        }

        var width = dstReg.Width;
        var opcode = mnem switch
        {
            "shl" => MachineOpcode.ShiftLeft,
            "shr" => MachineOpcode.LogicalShiftRight,
            "sar" => MachineOpcode.ArithmeticShiftRight,
            _ => MachineOpcode.RotateRight
        };
        var lhs = context.ReadRegister(dstReg, ev);
        var rhs = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
        var opId = context.NextOperation();
        var outputs = context.WriteRegisters([dstReg], opId, ev);
        EmitFlagUpdate(context, instruction, outputs[0], context.Constant(0, width, ev), width, ev);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, [lhs, rhs], outputs, attributes: Attributes(instruction, mnem), evidence: ev);
    }

    private static MachineOperation LiftImul(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "imul");
        var attrs = Attributes(instruction, "imul");
        attrs["signedness"] = "signed";
        if (instruction.Operands.Length == 1)
        {
            return CreateOpaque(context, instruction, "单操作数 imul");
        }

        if (instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "imul 目的操作数无效");
        }

        var width = dstReg.Width;
        ValueId lhs;
        ValueId rhs;
        if (instruction.Operands.Length >= 3)
        {
            lhs = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
            rhs = ReadSourceOperand(context, instruction, instruction.Operands[2], width, ev);
        }
        else
        {
            lhs = context.ReadRegister(dstReg, ev);
            rhs = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
        }

        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Multiply, [lhs, rhs], context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftMul1Op(X64LiftContext context, DecodedInstruction instruction) =>
        CreateOpaque(context, instruction, "单操作数无符号 mul");

    private static MachineOperation LiftDiv(X64LiftContext context, DecodedInstruction instruction, bool signed)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, signed ? "signed-divide" : "unsigned-divide");
        if (instruction.Operands.Length < 1)
        {
            return CreateOpaque(context, instruction, "div 缺少除数");
        }

        var width = InferOperandWidthBits(instruction, instruction.Operands[0], null);
        if (width < 16)
        {
            return CreateOpaque(context, instruction, "8 位 div");
        }

        var rax = X64RegisterModel.Gpr(0, width, true);
        var rdx = X64RegisterModel.Gpr(2, width, true);
        var dividend = context.ReadRegister(rax, ev);
        _ = context.ReadRegister(rdx, ev);
        var divisor = ReadSourceOperand(context, instruction, instruction.Operands[0], width, ev);

        // Pre-op computes remainder into a register-less temp BEFORE rax/rdx are overwritten
        // (avoids SsaRenamer reading post-div rax quotient or clobbering `idiv rdx` divisor).
        var remOpId = context.NextOperation();
        var remTemp = context.AllocateTemp(width, remOpId, ev, MachineValueShape.Integer(width, 64), "div.rem");
        var remAttrs = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = signed ? "signed-remainder" : "unsigned-remainder",
            ["mnemonic"] = signed ? "idiv.rem" : "div.rem",
            ["signedness"] = signed ? "signed" : "unsigned",
            ["memory.effects"] = "none",
            ["synthetic-micro-op"] = "true"
        };
        context.EmitPreOperation(MachineOperation.Create(
            remOpId, instruction.Address, 0, signed ? "idiv.rem" : "div.rem",
            MachineOpcode.Opaque, [dividend, divisor], [remTemp],
            attributes: remAttrs, evidence: ev));

        var opId = context.NextOperation();
        var quotOut = context.WriteRegisters([rax], opId, ev);

        var copyId = context.NextOperation();
        context.EmitPostOperation(MachineOperation.Create(
            copyId, instruction.Address, 0, instruction.Mnemonic,
            MachineOpcode.Copy, [remTemp], context.WriteRegisters([rdx], copyId, ev),
            attributes: new Dictionary<string, string>(StringComparer.Ordinal) { ["synthetic-micro-op"] = "true" },
            evidence: ev));

        var attrs = Attributes(instruction, signed ? "signed-divide" : "unsigned-divide");
        attrs["signedness"] = signed ? "signed" : "unsigned";
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            signed ? MachineOpcode.SignedDivide : MachineOpcode.UnsignedDivide,
            [dividend, divisor], quotOut, attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftCompare(X64LiftContext context, DecodedInstruction instruction, bool isTest)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "integer-compare");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "比较指令操作数不足");
        }

        var width = InferOperandWidthBits(instruction, instruction.Operands[0], instruction.Operands[1]);
        var lhs = ReadSourceOperand(context, instruction, instruction.Operands[0], width, ev);
        var rhs = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "integer-compare");
        attrs["compare-kind"] = isTest ? "test" : "cmp";
        attrs["compare-width"] = width.ToString(CultureInfo.InvariantCulture);
        if (isTest)
        {
            attrs["comparison-operation"] = "and";
        }

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Compare, [lhs, rhs], [context.WriteFlags(opId, ev)],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftSetcc(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "condition-set");
        if (instruction.Operands.Length < 1)
        {
            return CreateOpaque(context, instruction, "setcc 缺少目的");
        }

        var dstOp = instruction.Operands[0];
        var flags = context.ReadFlags(ev);
        var one = context.Constant(1, 8, ev);
        var zero = context.Constant(0, 8, ev);
        var attrs = Attributes(instruction, "condition-set");
        attrs["true-value"] = "0x1";
        attrs["false-value"] = "0x0";

        if (dstOp.Kind == OperandKind.Memory && dstOp.Memory is { } mem)
        {
            var selId = context.NextOperation();
            var tmp = context.AllocateTemp(8, selId, ev, MachineValueShape.Integer(8, 64), "setcc.tmp");
            context.EmitPreOperation(MachineOperation.Create(
                selId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Select,
                [flags, one, zero], [tmp], attributes: attrs, evidence: ev));
            return EmitMainStore(context, instruction, mem, tmp, 1, ev);
        }

        if (dstOp.Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "setcc 目的无效");
        }

        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Select, [flags, one, zero], context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftCmovcc(X64LiftContext context, DecodedInstruction instruction)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "conditional-select");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "cmovcc 操作数无效");
        }

        var width = dstReg.Width;
        var flags = context.ReadFlags(ev);
        var trueVal = ReadSourceOperand(context, instruction, instruction.Operands[1], width, ev);
        var falseVal = context.ReadRegister(dstReg, ev);
        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Select, [flags, trueVal, falseVal], context.WriteRegisters([dstReg], opId, ev),
            attributes: Attributes(instruction, "conditional-select"), evidence: ev);
    }

    private static MachineOperation LiftFloatMove(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "float-move");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "浮点传送操作数不足");
        }

        var fpWidth = mnem.EndsWith("sd", StringComparison.Ordinal) || mnem.EndsWith("pd", StringComparison.Ordinal) ? 64
            : mnem.EndsWith("ss", StringComparison.Ordinal) || mnem.EndsWith("ps", StringComparison.Ordinal) ? 32 : 128;
        var memBytes = InferMemBytes(instruction, null, fpWidth / 8);
        var dstOp = instruction.Operands[0];
        var srcOp = instruction.Operands[^1];

        if (dstOp.Kind == OperandKind.Memory && dstOp.Memory is { } dstMem)
        {
            var srcVal = ReadSourceOperand(context, instruction, srcOp, memBytes * 8, ev);
            return EmitMainStore(context, instruction, dstMem, srcVal, memBytes, ev);
        }

        if (dstOp.Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "浮点传送目的无效");
        }

        if (srcOp.Kind == OperandKind.Memory && srcOp.Memory is { } srcMem)
        {
            var ldId = context.NextOperation();
            var attrs = BuildMemoryAttrs(instruction, srcMem, memBytes, isLoad: true, "load");
            attrs["fp-source-width"] = (memBytes * 8).ToString(CultureInfo.InvariantCulture);
            var inputs = ReadMemoryAddressInputs(context, instruction, srcMem, attrs, ev);
            return MachineOperation.Create(
                ldId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.Load, inputs, context.WriteRegisters([dstReg], ldId, ev),
                memoryInput: context.Memory, memoryRegion: X64LiftContext.GetMemoryRegion(srcMem),
                attributes: attrs, evidence: ev);
        }

        var copyId = context.NextOperation();
        var copyAttrs = Attributes(instruction, "float-move");
        if (fpWidth is 32 or 64)
        {
            copyAttrs["fp-source-width"] = fpWidth.ToString(CultureInfo.InvariantCulture);
        }

        return MachineOperation.Create(
            copyId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Copy,
            [ReadSourceOperand(context, instruction, srcOp, dstReg.Width, ev)],
            context.WriteRegisters([dstReg], copyId, ev),
            attributes: copyAttrs, evidence: ev);
    }

    private static MachineOperation LiftMovDOrQ(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "bitcast");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "movd/movq 操作数不足");
        }

        var bytes = mnem == "movq" ? 8 : 4;
        var dstOp = instruction.Operands[0];
        var srcOp = instruction.Operands[1];

        if (dstOp.Register is { } dstReg && srcOp.Register is { } srcReg && dstReg.Class != srcReg.Class)
        {
            var opId = context.NextOperation();
            var attrs = Attributes(instruction, "bitcast");
            var isIntToFloat = dstReg.Class == RegisterClass.Vector;
            attrs["bitcast-kind"] = isIntToFloat ? "int-to-float" : "float-to-int";
            if (isIntToFloat)
            {
                attrs["float-immediate"] = (bytes * 8).ToString(CultureInfo.InvariantCulture);
            }

            return MachineOperation.Create(
                opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                MachineOpcode.BitCast,
                [context.ReadRegister(srcReg, ev)],
                context.WriteRegisters([dstReg], opId, ev),
                attributes: attrs, evidence: ev);
        }

        return LiftFloatMove(context, instruction, mnem == "movq" ? "movsd" : "movss");
    }

    private static MachineOperation LiftFloatBinary(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "float-arith");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "浮点二元运算操作数无效");
        }

        var fpWidth = mnem.EndsWith("sd", StringComparison.Ordinal) ? 64 : 32;
        var opcode = mnem switch
        {
            var s when s.Contains("add", StringComparison.Ordinal) => MachineOpcode.FloatAdd,
            var s when s.Contains("sub", StringComparison.Ordinal) => MachineOpcode.FloatSubtract,
            var s when s.Contains("mul", StringComparison.Ordinal) => MachineOpcode.FloatMultiply,
            _ => MachineOpcode.FloatDivide
        };
        var lhsOp = instruction.Operands.Length >= 3 ? instruction.Operands[1] : instruction.Operands[0];
        var rhsOp = instruction.Operands.Length >= 3 ? instruction.Operands[2] : instruction.Operands[1];
        var lhs = ReadSourceOperand(context, instruction, lhsOp, fpWidth, ev);
        var rhs = ReadSourceOperand(context, instruction, rhsOp, fpWidth, ev);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "float-arith");
        attrs["fp-source-width"] = fpWidth.ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, [lhs, rhs], context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftXorFloat(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "float-xor");
        if (instruction.Operands.Length >= 2 && instruction.Operands[0].Register is { } dstReg)
        {
            var lhsReg = instruction.Operands.Length >= 3 ? instruction.Operands[1].Register : dstReg;
            var rhsReg = instruction.Operands[^1].Register;
            if (lhsReg is not null && rhsReg is not null
                && string.Equals(lhsReg.CanonicalName, rhsReg.CanonicalName, StringComparison.OrdinalIgnoreCase))
            {
                var fpW = mnem.EndsWith("pd", StringComparison.Ordinal) ? 64 : 32;
                var opId = context.NextOperation();
                var attrs = Attributes(instruction, "float-zero");
                attrs["float-immediate"] = fpW.ToString(CultureInfo.InvariantCulture);
                return MachineOperation.Create(
                    opId, instruction.Address, instruction.Size, instruction.Mnemonic,
                    MachineOpcode.Copy,
                    [context.Constant(0UL, fpW, ev, MachineValueShape.Float(fpW, 128))],
                    context.WriteRegisters([dstReg], opId, ev),
                    attributes: attrs, evidence: ev);
            }
        }

        return CreatePureOpaque(context, instruction, "simd-xor");
    }

    private static MachineOperation LiftFloatPureOpaque(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, $"float-{mnem}");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "标量浮点操作数无效");
        }

        var fpW = mnem.EndsWith("sd", StringComparison.Ordinal) ? 64 : 32;
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        var srcStart = instruction.Operands.Length >= 3 ? 1 : (mnem.Contains("sqrt", StringComparison.Ordinal) ? 1 : 0);
        for (var i = srcStart; i < instruction.Operands.Length; i++)
        {
            inputs.Add(ReadSourceOperand(context, instruction, instruction.Operands[i], fpW, ev));
        }

        var opId = context.NextOperation();
        var attrs = Attributes(instruction, $"float-{mnem}");
        attrs["memory.effects"] = "none";
        attrs["ieee-scalar"] = "true";
        attrs["fp-source-width"] = fpW.ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftFloatCompare(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "float-compare");
        if (instruction.Operands.Length < 2)
        {
            return CreateOpaque(context, instruction, "浮点比较操作数不足");
        }

        var fpW = mnem.EndsWith("sd", StringComparison.Ordinal) ? 64 : 32;
        var lhs = ReadSourceOperand(context, instruction, instruction.Operands[0], fpW, ev);
        var rhs = ReadSourceOperand(context, instruction, instruction.Operands[1], fpW, ev);
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "float-compare");
        attrs["fp-source-width"] = fpW.ToString(CultureInfo.InvariantCulture);
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.FloatCompare, [lhs, rhs], [context.WriteFlags(opId, ev)],
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftFloatConvert(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "float-convert");
        if (instruction.Operands.Length < 2 || instruction.Operands[0].Register is not { } dstReg)
        {
            return CreateOpaque(context, instruction, "浮点转换操作数无效");
        }

        var attrs = Attributes(instruction, "float-convert");
        var isVex3 = instruction.Operands.Length >= 3;
        var srcOp = instruction.Operands[^1];
        int srcWidth;
        if (mnem.Contains("2si", StringComparison.Ordinal))
        {
            attrs["float-convert-direction"] = "float-to-int";
            attrs["float-convert-signedness"] = "signed";
            srcWidth = mnem.Contains("sd2si", StringComparison.Ordinal) ? 64 : 32;
            attrs["fp-source-width"] = srcWidth.ToString(CultureInfo.InvariantCulture);
        }
        else if (mnem.Contains("si2", StringComparison.Ordinal))
        {
            attrs["float-convert-direction"] = "int-to-float";
            attrs["float-convert-signedness"] = "signed";
            srcWidth = srcOp.Kind == OperandKind.Register && srcOp.Register is { } sr ? sr.Width : InferMemBytes(instruction, srcOp, 4) * 8;
        }
        else
        {
            srcWidth = mnem.Contains("sd2ss", StringComparison.Ordinal) ? 64 : 32;
            attrs["fp-source-width"] = srcWidth.ToString(CultureInfo.InvariantCulture);
        }

        _ = isVex3;
        var srcVal = ReadSourceOperand(context, instruction, srcOp, srcWidth, ev);
        var opId = context.NextOperation();
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.FloatConvert, [srcVal], context.WriteRegisters([dstReg], opId, ev),
            attributes: attrs, evidence: ev);
    }

    private static MachineOperation LiftAtomicOrRmw(
        X64LiftContext context,
        DecodedInstruction instruction,
        string opMnem,
        bool isLocked)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "atomic-memory");
        var opId = context.NextOperation();
        var attrs = Attributes(instruction, "atomic-memory");
        attrs["atomic"] = isLocked ? "lock-rmw" : "rmw";
        if (isLocked)
        {
            attrs["memory-fence"] = "true";
        }

        var memOp = instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        if (memOp is not null)
        {
            inputs.AddRange(ReadMemoryAddressInputs(context, instruction, memOp, attrs, ev));
        }

        var opWidth = instruction.Operands.Length > 0
            ? InferOperandWidthBits(instruction, instruction.Operands[0], instruction.Operands.Length > 1 ? instruction.Operands[1] : null)
            : 64;

        foreach (var op in instruction.Operands.Where(o => o.Kind != OperandKind.Memory))
        {
            inputs.Add(ReadSourceOperand(context, instruction, op, opWidth, ev));
        }

        var outputRegs = new List<Register>();
        if (instruction.Operands.Length > 0 && instruction.Operands[0].Register is { } dstReg)
        {
            outputRegs.Add(dstReg);
        }

        if (opMnem == "cmpxchg")
        {
            var acc = X64RegisterModel.Gpr(0, opWidth, hasRex: true);
            inputs.Add(context.ReadRegister(acc, ev));
            if (outputRegs.All(r => !string.Equals(r.CanonicalName, acc.CanonicalName, StringComparison.OrdinalIgnoreCase)))
            {
                outputRegs.Add(acc);
            }

            outputRegs.Add(X64RegisterModel.Rflags);
        }
        else if (opMnem == "xadd")
        {
            if (instruction.Operands.Length > 1 && instruction.Operands[1].Register is { } srcReg
                && outputRegs.All(r => !string.Equals(r.CanonicalName, srcReg.CanonicalName, StringComparison.OrdinalIgnoreCase)))
            {
                outputRegs.Add(srcReg);
            }

            outputRegs.Add(X64RegisterModel.Rflags);
        }
        else if (opMnem is "cmpxchg8b" or "cmpxchg16b")
        {
            var halfW = opMnem == "cmpxchg16b" ? 64 : 32;
            var rax = X64RegisterModel.Gpr(0, halfW, true);
            var rdx = X64RegisterModel.Gpr(2, halfW, true);
            var rcx = X64RegisterModel.Gpr(1, halfW, true);
            var rbx = X64RegisterModel.Gpr(3, halfW, true);
            inputs.Add(context.ReadRegister(rax, ev));
            inputs.Add(context.ReadRegister(rdx, ev));
            inputs.Add(context.ReadRegister(rcx, ev));
            inputs.Add(context.ReadRegister(rbx, ev));
            outputRegs.Add(rax);
            outputRegs.Add(rdx);
            outputRegs.Add(X64RegisterModel.Rflags);
        }
        else if (opMnem is not ("not" or "xchg"))
        {
            outputRegs.Add(X64RegisterModel.Rflags);
        }

        var outputs = outputRegs.Count > 0
            ? context.WriteRegisters(outputRegs, opId, ev)
            : [];

        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), outputs,
            memoryInput: memOp is not null ? context.Memory : null,
            memoryOutput: memOp is not null ? context.AdvanceMemory() : null,
            memoryRegion: X64LiftContext.GetMemoryRegion(memOp),
            attributes: attrs, evidence: ev);
    }

    private static void EmitFlagUpdate(
        X64LiftContext context,
        DecodedInstruction instruction,
        ValueId lhs,
        ValueId rhs,
        int width,
        EvidenceSet ev)
    {
        var cmpId = context.NextOperation();
        context.EmitPostOperation(MachineOperation.Create(
            cmpId, instruction.Address, 0, instruction.Mnemonic, MachineOpcode.Compare,
            [lhs, rhs], [context.WriteFlags(cmpId, ev)],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal)
            {
                ["compare-kind"] = "cmp",
                ["compare-width"] = width.ToString(CultureInfo.InvariantCulture),
                ["synthetic-micro-op"] = "true"
            },
            evidence: ev));
    }

    private static MachineOperation CreateSimple(X64LiftContext context, DecodedInstruction instruction, MachineOpcode opcode, string family) =>
        MachineOperation.Create(
            context.NextOperation(), instruction.Address, instruction.Size, instruction.Mnemonic,
            opcode, [], [], attributes: Attributes(instruction, family), evidence: X64LiftContext.EvidenceFor(instruction, family));

    private static MachineOperation CreateMemoryFence(X64LiftContext context, DecodedInstruction instruction, string mnem)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, "memory-fence");
        var attrs = Attributes(instruction, "memory-fence");
        attrs["memory-fence"] = "true";
        attrs["memory.fence"] = mnem;
        attrs["clobbers"] = "memory";
        return MachineOperation.Create(
            context.NextOperation(), instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, [], [],
            memoryInput: context.Memory, memoryOutput: context.AdvanceMemory(),
            memoryRegion: MemoryRegion.UnknownHeap, attributes: attrs, evidence: ev);
    }

    private static MachineOperation CreatePureOpaque(
        X64LiftContext context,
        DecodedInstruction instruction,
        string family,
        bool readsDst = false,
        bool writesFlags = false)
    {
        var ev = X64LiftContext.EvidenceFor(instruction, family);
        var opId = context.NextOperation();
        var dst = instruction.Operands.FirstOrDefault()?.Register;
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        var start = readsDst ? 0 : 1;
        for (var i = start; i < instruction.Operands.Length; i++)
        {
            inputs.Add(ReadSourceOperand(context, instruction, instruction.Operands[i], dst?.Width ?? 64, ev));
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
        return MachineOperation.Create(
            opId, instruction.Address, instruction.Size, instruction.Mnemonic,
            MachineOpcode.Opaque, inputs.ToImmutable(), outputs.ToImmutable(),
            attributes: attrs, evidence: ev);
    }

    private static int InferOperandWidthBits(DecodedInstruction ins, Operand first, Operand? second)
    {
        if (first.Kind == OperandKind.Register && first.Register is { } r1) return r1.Width;
        if (second?.Kind == OperandKind.Register && second.Register is { } r2) return r2.Width;
        return InferMemBytes(ins, first, 8) * 8;
    }

    private static int InferMemBytes(DecodedInstruction ins, Operand? op, int fallbackBytes)
    {
        if (ins.Facts is not null
            && ins.Facts.TryGetValue("mem-size", out var ms)
            && int.TryParse(ms, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed)
            && parsed > 0)
        {
            return parsed;
        }

        var text = op?.Text ?? ins.OperandText ?? string.Empty;
        if (text.StartsWith("byte ptr", StringComparison.OrdinalIgnoreCase)) return 1;
        if (text.StartsWith("word ptr", StringComparison.OrdinalIgnoreCase)) return 2;
        if (text.StartsWith("dword ptr", StringComparison.OrdinalIgnoreCase)) return 4;
        if (text.StartsWith("qword ptr", StringComparison.OrdinalIgnoreCase)) return 8;
        if (text.StartsWith("xmmword ptr", StringComparison.OrdinalIgnoreCase)) return 16;
        return fallbackBytes;
    }

    private static Dictionary<string, string> Attributes(DecodedInstruction instruction, string family)
    {
        var attrs = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = family,
            ["mnemonic"] = instruction.NormalizedMnemonic
        };
        if (instruction.Facts is not null && instruction.Facts.TryGetValue("condition", out var condAttr))
        {
            attrs["condition"] = condAttr;
        }
        else if (instruction.Condition is not (ConditionCode.None or ConditionCode.Al))
        {
            attrs["condition"] = instruction.Condition.ToString().ToLowerInvariant();
        }

        if (instruction.BranchTarget is { } target)
        {
            attrs["target"] = $"0x{target:X}";
        }

        if (!string.IsNullOrWhiteSpace(instruction.OperandText))
        {
            attrs["operand-text"] = instruction.OperandText;
        }

        return attrs;
    }
}
