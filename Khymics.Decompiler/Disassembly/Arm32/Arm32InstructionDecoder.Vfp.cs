using System.Collections.Immutable;
using System.Globalization;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class Arm32InstructionDecoder
{
    private bool TryDecodeVfp(
        ulong address,
        int size,
        ImmutableArray<byte> bytes,
        uint word,
        ConditionCode cond,
        bool isThumb,
        bool inIt,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        var coproc = (word >> 8) & 0xFu;
        if (coproc is not (10 or 11))
        {
            return false;
        }

        var isDouble = coproc == 11;
        var op1 = (word >> 24) & 0xFu;
        var bits27_25 = (word >> 25) & 0x7u;

        // VFP Load/Store (op1 = 110x): VLDR, VSTR, VPUSH, VPOP, VLDM, VSTM
        if (bits27_25 == 6)
        {
            var p = (word >> 24) & 1u;
            var u = (word >> 23) & 1u;
            var d = (word >> 22) & 1u;
            var w = (word >> 21) & 1u;
            var l = (word >> 20) & 1u;
            var rn = (int)((word >> 16) & 0xFu);
            var vd = (int)((word >> 12) & 0xFu);
            var imm8 = word & 0xFFu;
            var vregIdx = isDouble ? (int)((d << 4) | (uint)vd) : (int)(((uint)vd << 1) | d);

            // VLDR / VSTR: P=1, W=0
            if (p == 1 && w == 0)
            {
                var disp = (long)imm8 * 4L;
                if (u == 0)
                {
                    disp = -disp;
                }

                var baseReg = Arm32RegisterModel.Gpr(rn);
                var mem = new MemoryOperand(baseReg, Displacement: disp);
                var vreg = isDouble ? Arm32RegisterModel.D(vregIdx) : Arm32RegisterModel.S(vregIdx);
                var mnemBase = l == 1 ? "vldr" : "vstr";
                var facts = rn == 15
                    ? ImmutableDictionary<string, string>.Empty.Add(
                        "pc-base",
                        $"0x{(isThumb ? (address + 4UL) & ~3UL : address + 8UL):X}")
                    : null;
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    Arm32RegisterModel.WithCondition(mnemBase, cond),
                    [Operand.RegisterValue(vreg), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                    cond,
                    facts: WithItFact(facts, inIt));
                return true;
            }

            // VPUSH / VPOP / VLDM / VSTM
            if (!(p == 0 && u == 0 && w == 0))
            {
                var regCount = isDouble ? (int)(imm8 / 2) : (int)imm8;
                if (regCount <= 0 || (isDouble && ((imm8 & 1) != 0 || regCount > 16)) || vregIdx + regCount > 32)
                {
                    return false;
                }

                var list = ImmutableArray.CreateBuilder<Register>(regCount);
                for (var i = 0; i < regCount; i++)
                {
                    list.Add(isDouble ? Arm32RegisterModel.D(vregIdx + i) : Arm32RegisterModel.S(vregIdx + i));
                }

                var regList = list.ToImmutable();
                var regListOp = Operand.RegisterListValue(regList, Arm32RegisterModel.FormatRegisterList(regList));

                if (rn == 13 && p == 1 && u == 0 && w == 1 && l == 0)
                {
                    instruction = MakeInsn(
                        address,
                        size,
                        bytes,
                        word,
                        Arm32RegisterModel.WithCondition("vpush", cond),
                        [regListOp],
                        cond,
                        facts: WithItFact(null, inIt));
                    return true;
                }

                if (rn == 13 && p == 0 && u == 1 && w == 1 && l == 1)
                {
                    instruction = MakeInsn(
                        address,
                        size,
                        bytes,
                        word,
                        Arm32RegisterModel.WithCondition("vpop", cond),
                        [regListOp],
                        cond,
                        facts: WithItFact(null, inIt));
                    return true;
                }

                var modeSuffix = (p, u) switch
                {
                    (0, 1) => "ia",
                    (1, 0) => "db",
                    (0, 0) => "da",
                    _ => "ib"
                };
                var mnem = Arm32RegisterModel.WithCondition((l == 1 ? "vldm" : "vstm") + modeSuffix, cond);
                var baseMem = new MemoryOperand(Arm32RegisterModel.Gpr(rn), WriteBack: w == 1);
                var baseText = w == 1 ? Arm32RegisterModel.Gpr(rn).Name + "!" : Arm32RegisterModel.Gpr(rn).Name;
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    mnem,
                    [Operand.MemoryValue(baseMem, baseText), regListOp],
                    cond,
                    operandText: $"{baseText}, {regListOp.Text}",
                    facts: WithItFact(null, inIt));
                return true;
            }
        }

        // 32-bit VFP transfer between ARM core register(s) and single/double (op1 = 1110, bit4 = 1)
        if (op1 == 0xEu && ((word >> 4) & 1u) == 1)
        {
            var opc1 = (word >> 21) & 0x7u;
            var l = (word >> 20) & 1u;
            var vn = (int)((word >> 16) & 0xFu);
            var rt = (int)((word >> 12) & 0xFu);
            var n = (word >> 7) & 1u;
            var opc2 = (word >> 5) & 0x3u;

            // VMRS APSR_nzcv, FPSCR: EE F1 FA 10 (with cond)
            if (!isDouble && l == 1 && opc1 == 0b111 && vn == 1 && rt == 15 && opc2 == 0)
            {
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    Arm32RegisterModel.WithCondition("vmrs", cond),
                    [
                        new Operand(OperandKind.Register, Arm32RegisterModel.Cpsr, Text: "apsr_nzcv"),
                        Operand.RegisterValue(Arm32RegisterModel.Fpscr)
                    ],
                    cond,
                    operandText: "apsr_nzcv, fpscr",
                    facts: WithItFact(null, inIt));
                return true;
            }

            // VMSR FPSCR, Rt
            if (!isDouble && l == 0 && opc1 == 0b111 && vn == 1 && opc2 == 0)
            {
                var rtReg = Arm32RegisterModel.Gpr(rt);
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    Arm32RegisterModel.WithCondition("vmsr", cond),
                    [Operand.RegisterValue(Arm32RegisterModel.Fpscr), Operand.RegisterValue(rtReg)],
                    cond,
                    facts: WithItFact(null, inIt));
                return true;
            }

            // VMOV Sn <-> Rt (coproc 10, opc1 == 0, opc2 == 0)
            if (!isDouble && opc1 == 0 && opc2 == 0)
            {
                var sn = Arm32RegisterModel.S((vn << 1) | (int)n);
                var rtReg = Arm32RegisterModel.Gpr(rt);
                var operands = l == 1
                    ? ImmutableArray.Create(Operand.RegisterValue(rtReg), Operand.RegisterValue(sn))
                    : ImmutableArray.Create(Operand.RegisterValue(sn), Operand.RegisterValue(rtReg));
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    Arm32RegisterModel.WithCondition("vmov", cond),
                    operands,
                    cond,
                    facts: WithItFact(null, inIt));
                return true;
            }

            return false;
        }

        // 64-bit VFP transfer between two ARM core regs and two S regs or one D reg (bits 27:21 = 1100010, bit 4 = 1)
        if (((word >> 21) & 0x7Fu) == 0b1100010 && ((word >> 4) & 1u) == 1)
        {
            var l = (word >> 20) & 1u;
            var rt2 = (int)((word >> 16) & 0xFu);
            var rt = (int)((word >> 12) & 0xFu);
            var m = (word >> 5) & 1u;
            var vm = (int)(word & 0xFu);
            var rLo = Arm32RegisterModel.Gpr(rt);
            var rHi = Arm32RegisterModel.Gpr(rt2);
            if (isDouble && ((word >> 6) & 0x3u) == 0)
            {
                var dm = Arm32RegisterModel.D((int)((m << 4) | (uint)vm));
                ImmutableArray<Operand> ops = l == 1
                    ? [Operand.RegisterValue(rLo), Operand.RegisterValue(rHi), Operand.RegisterValue(dm)]
                    : [Operand.RegisterValue(dm), Operand.RegisterValue(rLo), Operand.RegisterValue(rHi)];
                instruction = MakeInsn(
                    address,
                    size,
                    bytes,
                    word,
                    Arm32RegisterModel.WithCondition("vmov", cond),
                    ops,
                    cond,
                    facts: WithItFact(null, inIt));
                return true;
            }

            if (!isDouble && ((word >> 6) & 0x3u) == 0)
            {
                var sm = (vm << 1) | (int)m;
                if (sm + 1 < 32)
                {
                    var s0 = Arm32RegisterModel.S(sm);
                    var s1 = Arm32RegisterModel.S(sm + 1);
                    ImmutableArray<Operand> ops = l == 1
                        ? [Operand.RegisterValue(rLo), Operand.RegisterValue(rHi), Operand.RegisterValue(s0), Operand.RegisterValue(s1)]
                        : [Operand.RegisterValue(s0), Operand.RegisterValue(s1), Operand.RegisterValue(rLo), Operand.RegisterValue(rHi)];
                    instruction = MakeInsn(
                        address,
                        size,
                        bytes,
                        word,
                        Arm32RegisterModel.WithCondition("vmov", cond),
                        ops,
                        cond,
                        facts: WithItFact(null, inIt));
                    return true;
                }
            }
        }

        // VFP Data-processing (op1 = 1110, bit4 = 0)
        if (op1 == 0xEu && ((word >> 4) & 1u) == 0)
        {
            var opc1 = (word >> 20) & 0xFu;
            var vn = (int)((word >> 16) & 0xFu);
            var vd = (int)((word >> 12) & 0xFu);
            var n = (word >> 7) & 1u;
            var opc3 = (word >> 6) & 1u;
            var m = (word >> 5) & 1u;
            var vm = (int)(word & 0xFu);
            var dBit = (word >> 22) & 1u;

            var dIdx = isDouble ? (int)((dBit << 4) | (uint)vd) : (vd << 1) | (int)dBit;
            var nIdx = isDouble ? (int)((n << 4) | (uint)vn) : (vn << 1) | (int)n;
            var mIdx = isDouble ? (int)((m << 4) | (uint)vm) : (vm << 1) | (int)m;
            Register VecReg(int idx) => isDouble ? Arm32RegisterModel.D(idx) : Arm32RegisterModel.S(idx);
            var fpType = isDouble ? ".f64" : ".f32";

            var opBase = opc1 & 0xBu; // mask out D bit (bit 22 is bit 2 of opc1)
            switch (opBase)
            {
                case 0b0000: // VMLA / VMLS
                {
                    var mnem = (opc3 == 0 ? "vmla" : "vmls") + fpType;
                    instruction = MakeInsn(
                        address, size, bytes, word,
                        Arm32RegisterModel.WithCondition(mnem, cond),
                        [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(nIdx)), Operand.RegisterValue(VecReg(mIdx))],
                        cond, facts: WithItFact(null, inIt));
                    return true;
                }
                case 0b0001: // VNMLA / VNMLS
                {
                    var mnem = (opc3 == 0 ? "vnmls" : "vnmla") + fpType;
                    instruction = MakeInsn(
                        address, size, bytes, word,
                        Arm32RegisterModel.WithCondition(mnem, cond),
                        [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(nIdx)), Operand.RegisterValue(VecReg(mIdx))],
                        cond, facts: WithItFact(null, inIt));
                    return true;
                }
                case 0b0010: // VMUL / VNMUL
                {
                    var mnem = (opc3 == 0 ? "vmul" : "vnmul") + fpType;
                    instruction = MakeInsn(
                        address, size, bytes, word,
                        Arm32RegisterModel.WithCondition(mnem, cond),
                        [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(nIdx)), Operand.RegisterValue(VecReg(mIdx))],
                        cond, facts: WithItFact(null, inIt));
                    return true;
                }
                case 0b0011: // VADD / VSUB
                {
                    var mnem = (opc3 == 0 ? "vadd" : "vsub") + fpType;
                    instruction = MakeInsn(
                        address, size, bytes, word,
                        Arm32RegisterModel.WithCondition(mnem, cond),
                        [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(nIdx)), Operand.RegisterValue(VecReg(mIdx))],
                        cond, facts: WithItFact(null, inIt));
                    return true;
                }
                case 0b1000: // VDIV
                    if (opc3 == 0)
                    {
                        instruction = MakeInsn(
                            address, size, bytes, word,
                            Arm32RegisterModel.WithCondition("vdiv" + fpType, cond),
                            [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(nIdx)), Operand.RegisterValue(VecReg(mIdx))],
                            cond, facts: WithItFact(null, inIt));
                        return true;
                    }
                    break;
                case 0b1011: // VMOV imm, VMOV reg, VABS, VNEG, VSQRT, VCMP, VCVT
                {
                    if (opc3 == 0)
                    {
                        // VMOV (immediate): imm4H=vn, imm4L=vm
                        var imm8 = (uint)((vn << 4) | vm);
                        var fpVal = Arm32RegisterModel.VfpExpandImm(imm8, isDouble);
                        var fpBits = Arm32RegisterModel.VfpExpandImmBits(imm8, isDouble);
                        var immText = "#" + fpVal.ToString("G", CultureInfo.InvariantCulture);
                        instruction = MakeInsn(
                            address, size, bytes, word,
                            Arm32RegisterModel.WithCondition("vmov" + fpType, cond),
                            [Operand.RegisterValue(VecReg(dIdx)), Operand.ImmediateValue(unchecked((long)fpBits), immText)],
                            cond, facts: WithItFact(null, inIt));
                        return true;
                    }

                    switch (vn)
                    {
                        case 0b0000:
                        {
                            var opc2High = (word >> 6) & 0x3u;
                            var mnem = (opc2High == 0b01 ? "vmov" : "vabs") + fpType;
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(mIdx))],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b0001:
                        {
                            var mnem = (n == 0 ? "vneg" : "vsqrt") + fpType;
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(mIdx))],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b0100: // VCMP / VCMPE (register)
                        {
                            var mnem = (n == 0 ? "vcmp" : "vcmpe") + fpType;
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(VecReg(mIdx))],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b0101: // VCMP / VCMPE (#0.0)
                        {
                            var mnem = (n == 0 ? "vcmp" : "vcmpe") + fpType;
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(VecReg(dIdx)), Operand.Other("#0.0")],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b0111: // VCVT between double-precision and single-precision
                        {
                            var dst = isDouble ? Arm32RegisterModel.S((vd << 1) | (int)dBit) : Arm32RegisterModel.D((int)((dBit << 4) | (uint)vd));
                            var src = isDouble ? Arm32RegisterModel.D((int)((m << 4) | (uint)vm)) : Arm32RegisterModel.S((vm << 1) | (int)m);
                            var mnem = isDouble ? "vcvt.f32.f64" : "vcvt.f64.f32";
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(dst), Operand.RegisterValue(src)],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b1000: // VCVT float <- int (vcvt.f32.s32/u32 or vcvt.f64.s32/u32)
                        {
                            var signed = n == 1;
                            var src = Arm32RegisterModel.S((vm << 1) | (int)m);
                            var mnem = $"vcvt{(isDouble ? ".f64" : ".f32")}.{(signed ? "s32" : "u32")}";
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(VecReg(dIdx)), Operand.RegisterValue(src)],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                        case 0b1100 or 0b1101: // VCVT / VCVTR int <- float
                        {
                            var toSigned = (vn & 1) == 1;
                            var roundZero = n == 1;
                            var dst = Arm32RegisterModel.S((vd << 1) | (int)dBit);
                            var src = isDouble ? Arm32RegisterModel.D((int)((m << 4) | (uint)vm)) : Arm32RegisterModel.S((vm << 1) | (int)m);
                            var baseOp = roundZero ? "vcvt" : "vcvtr";
                            var mnem = $"{baseOp}.{(toSigned ? "s32" : "u32")}{(isDouble ? ".f64" : ".f32")}";
                            instruction = MakeInsn(
                                address, size, bytes, word,
                                Arm32RegisterModel.WithCondition(mnem, cond),
                                [Operand.RegisterValue(dst), Operand.RegisterValue(src)],
                                cond, facts: WithItFact(null, inIt));
                            return true;
                        }
                    }
                    break;
                }
            }
        }

        return false;
    }
}
