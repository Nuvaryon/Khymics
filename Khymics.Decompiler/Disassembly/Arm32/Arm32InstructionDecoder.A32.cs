using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class Arm32InstructionDecoder
{
    private DecodedInstruction DecodeA32(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        out bool recognized)
    {
        recognized = true;
        var condBits = (int)((word >> 28) & 0xFu);

        // Unconditional instructions (0xFxxxxxxx)
        if (condBits == 0xF)
        {
            // BLX <label>: 1111 101 H imm24
            if ((word & 0xFE000000u) == 0xFA000000u)
            {
                var h = (word >> 24) & 1u;
                var imm24 = word & 0xFFFFFFu;
                var delta = Arm32RegisterModel.SignExtendSigned((imm24 << 2) | (h << 1), 26);
                var target = unchecked((ulong)((long)(address + 8UL) + delta));
                var thumbTarget = target & ~1UL;
                var facts = ImmutableDictionary<string, string>.Empty.Add("target-thumb", "true");
                return MakeInsn(
                    address, 4, bytes, word, "blx",
                    [Operand.ImmediateValue((long)thumbTarget, $"#0x{thumbTarget:x}")],
                    ConditionCode.None,
                    branchTarget: thumbTarget,
                    facts: facts);
            }

            if ((word & 0xFFFFFFF0u) == 0xF57FF050u)
            {
                return MakeInsn(address, 4, bytes, word, "dmb", []);
            }

            if ((word & 0xFFFFFFF0u) == 0xF57FF040u)
            {
                return MakeInsn(address, 4, bytes, word, "dsb", []);
            }

            if ((word & 0xFFFFFFF0u) == 0xF57FF060u)
            {
                return MakeInsn(address, 4, bytes, word, "isb", []);
            }

            if (word == 0xF57FF01Fu)
            {
                return MakeInsn(address, 4, bytes, word, "clrex", []);
            }

            recognized = false;
            return MakeInsn(address, 4, bytes, word, ".word", [Operand.ImmediateValue(word, $"0x{word:x8}")]);
        }

        var cond = Arm32RegisterModel.DecodeCondition(condBits);

        // VFP scalar (coproc 10/11)
        if (((word >> 25) & 0x7u) is 6 or 7
            && TryDecodeVfp(address, 4, bytes, word, cond, isThumb: false, inIt: false, out var vfpInsn))
        {
            return vfpInsn;
        }

        // Permanent undefined (UDF): cond 0111 1111 imm12 1111 imm4
        if ((word & 0x0FF000F0u) == 0x07F000F0u)
        {
            var imm16 = (((word >> 8) & 0xFFFu) << 4) | (word & 0xFu);
            return MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("udf", cond),
                [Operand.ImmediateValue(imm16, $"#0x{imm16:x}")],
                cond);
        }

        // BKPT: 1110 0001 0010 imm12 0111 imm4
        if ((word & 0x0FF000F0u) == 0x01200070u)
        {
            var imm16 = (((word >> 8) & 0xFFFu) << 4) | (word & 0xFu);
            return MakeInsn(
                address, 4, bytes, word, "bkpt",
                [Operand.ImmediateValue(imm16, $"#0x{imm16:x}")]);
        }

        // BX Rm / BLX Rm
        if ((word & 0x0FFFFFF0u) == 0x012FFF10u)
        {
            var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            return MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("bx", cond),
                [Operand.RegisterValue(rm)],
                cond);
        }

        if ((word & 0x0FFFFFF0u) == 0x012FFF30u)
        {
            var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            return MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("blx", cond),
                [Operand.RegisterValue(rm)],
                cond);
        }

        // Hints: NOP/YIELD/WFE/WFI/SEV
        if ((word & 0x0FFFFFF0u) == 0x0320F000u)
        {
            var hint = (word & 0xFu) switch
            {
                0 => "nop",
                1 => "yield",
                2 => "wfe",
                3 => "wfi",
                4 => "sev",
                _ => "nop"
            };
            return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition(hint, cond), [], cond);
        }

        // B / BL <label>: cond 101 L imm24
        if (((word >> 25) & 0x7u) == 0b101)
        {
            var link = ((word >> 24) & 1u) != 0;
            var imm24 = word & 0xFFFFFFu;
            var delta = Arm32RegisterModel.SignExtendSigned(imm24, 24) << 2;
            var target = unchecked((ulong)((long)(address + 8UL) + delta));
            var mnem = Arm32RegisterModel.WithCondition(link ? "bl" : "b", cond);
            return MakeInsn(
                address, 4, bytes, word, mnem,
                [Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                cond,
                branchTarget: target);
        }

        // LDM / STM / PUSH / POP: cond 100 P U S W L Rn reglist
        if (((word >> 25) & 0x7u) == 0b100)
        {
            var p = (word >> 24) & 1u;
            var u = (word >> 23) & 1u;
            var w = (word >> 21) & 1u;
            var l = (word >> 20) & 1u;
            var rn = (int)((word >> 16) & 0xFu);
            var regMask = word & 0xFFFFu;
            var regList = Arm32RegisterModel.DecodeRegisterList(regMask);
            var listOp = Operand.RegisterListValue(regList, Arm32RegisterModel.FormatRegisterList(regList));

            if (rn == 13 && p == 1 && u == 0 && w == 1 && l == 0)
            {
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("push", cond), [listOp], cond);
            }

            if (rn == 13 && p == 0 && u == 1 && w == 1 && l == 1)
            {
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("pop", cond), [listOp], cond);
            }

            var mode = (p, u) switch
            {
                (0, 1) => "ia",
                (1, 1) => "ib",
                (0, 0) => "da",
                _ => "db"
            };
            var mnem = Arm32RegisterModel.WithCondition((l == 1 ? "ldm" : "stm") + mode, cond);
            var baseMem = new MemoryOperand(Arm32RegisterModel.Gpr(rn), WriteBack: w == 1);
            var baseText = w == 1 ? Arm32RegisterModel.Gpr(rn).Name + "!" : Arm32RegisterModel.Gpr(rn).Name;
            return MakeInsn(
                address, 4, bytes, word, mnem,
                [Operand.MemoryValue(baseMem, baseText), listOp],
                cond,
                operandText: $"{baseText}, {listOp.Text}");
        }

        // Single Load/Store Word & Byte: cond 01 I P U B W L Rn Rt offset12
        if (((word >> 26) & 0x3u) == 0b01)
        {
            // Media/parallel instructions use bits[27:25]=011 and bit[4]=1 -> decode below before word/byte!
            if (((word >> 25) & 0x7u) == 0b011 && ((word >> 4) & 1u) == 1)
            {
                if (TryDecodeA32Media(address, word, bytes, cond, out var mediaInsn))
                {
                    return mediaInsn;
                }

                recognized = false;
                return MakeInsn(address, 4, bytes, word, ".word", [Operand.ImmediateValue(word, $"0x{word:x8}")]);
            }

            return DecodeA32LoadStoreWordByte(address, word, bytes, cond);
        }

        // MOVW / MOVT: cond 0011 0x00 imm4 Rd imm12
        if ((word & 0x0FB00000u) == 0x03000000u)
        {
            var isTop = ((word >> 22) & 1u) != 0;
            var rd = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
            var imm16 = (((word >> 16) & 0xFu) << 12) | (word & 0xFFFu);
            var mnem = Arm32RegisterModel.WithCondition(isTop ? "movt" : "movw", cond);
            return MakeInsn(
                address, 4, bytes, word, mnem,
                [Operand.RegisterValue(rd), Operand.ImmediateValue(imm16, $"#0x{imm16:x}")],
                cond);
        }

        // LDREX / STREX
        if ((word & 0x0FF00FFFu) == 0x01900F9Fu)
        {
            var rn = Arm32RegisterModel.Gpr((int)((word >> 16) & 0xFu));
            var rt = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
            var mem = new MemoryOperand(rn);
            return MakeInsn(
                address, 4, bytes, word, Arm32RegisterModel.WithCondition("ldrex", cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond);
        }

        if ((word & 0x0FF00FF0u) == 0x01800F90u)
        {
            var rn = Arm32RegisterModel.Gpr((int)((word >> 16) & 0xFu));
            var rd = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
            var rt = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            var mem = new MemoryOperand(rn);
            return MakeInsn(
                address, 4, bytes, word, Arm32RegisterModel.WithCondition("strex", cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond);
        }

        // Multiply / Multiply-Accumulate / Long Multiply (bits[27:24]=0000, bits[7:4]=1001)
        if ((word & 0x0F0000F0u) == 0x00000090u
            && TryDecodeA32Multiply(address, word, bytes, cond, out var mulInsn))
        {
            return mulInsn;
        }

        // Extra Load/Store (H / SB / SH / D): bits[27:25]=000, bit[7]=1, bit[4]=1, bits[6:5]!=00
        if (((word >> 25) & 0x7u) == 0
            && (word & 0x90u) == 0x90u
            && ((word >> 5) & 0x3u) != 0
            && TryDecodeA32ExtraLoadStore(address, word, bytes, cond, out var extraMemInsn))
        {
            return extraMemInsn;
        }

        // Data-processing (bits[27:26] == 00)
        if (((word >> 26) & 0x3u) == 0
            && TryDecodeA32DataProcessing(address, word, bytes, cond, out var dpInsn))
        {
            return dpInsn;
        }

        recognized = false;
        return MakeInsn(address, 4, bytes, word, ".word", [Operand.ImmediateValue(word, $"0x{word:x8}")]);
    }

    private DecodedInstruction DecodeA32LoadStoreWordByte(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond)
    {
        var isReg = ((word >> 25) & 1u) != 0;
        var p = ((word >> 24) & 1u) != 0;
        var u = ((word >> 23) & 1u) != 0;
        var b = ((word >> 22) & 1u) != 0;
        var w = ((word >> 21) & 1u) != 0;
        var l = ((word >> 20) & 1u) != 0;
        var rn = (int)((word >> 16) & 0xFu);
        var rt = (int)((word >> 12) & 0xFu);

        var mnemBase = (l, b) switch
        {
            (true, false) => "ldr",
            (true, true) => "ldrb",
            (false, false) => "str",
            (false, true) => "strb"
        };
        var mnem = Arm32RegisterModel.WithCondition(mnemBase, cond);
        var rtReg = Arm32RegisterModel.Gpr(rt);
        var rnReg = Arm32RegisterModel.Gpr(rn);

        MemoryOperand mem;
        string memText;
        if (!isReg)
        {
            var imm12 = (long)(word & 0xFFFu);
            var disp = u ? imm12 : -imm12;
            var writeBack = p && w;
            var post = !p;
            mem = new MemoryOperand(rnReg, Displacement: disp, WriteBack: writeBack, PostIndexed: post);
            memText = FormatMemoryText(mem);
        }
        else
        {
            var shiftImm = (int)((word >> 7) & 0x1Fu);
            var shiftType = Arm32RegisterModel.DecodeShiftType((int)((word >> 5) & 0x3u));
            var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            var writeBack = p && w;
            var post = !p;
            mem = new MemoryOperand(
                rnReg,
                Index: rm,
                Shift: shiftType == OperandShiftKind.Lsl ? shiftImm : 0,
                WriteBack: writeBack,
                PostIndexed: post,
                ExtendKind: shiftType);
            memText = FormatMemoryText(mem, isNegativePost: !u);
            if (!u && !post)
            {
                // Represent negative index cleanly via OperandText; MemoryOperand tracks base+index
                var shiftStr = shiftImm > 0 ? $", {shiftType.ToString().ToLowerInvariant()} #{shiftImm}" : string.Empty;
                memText = $"[{rnReg.Name}, -{rm.Name}{shiftStr}]{(writeBack ? "!" : string.Empty)}";
            }
        }

        var facts = rn == 15
            ? ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{address + 8UL:X}")
            : null;
        return MakeInsn(
            address, 4, bytes, word, mnem,
            [Operand.RegisterValue(rtReg), Operand.MemoryValue(mem, memText)],
            cond,
            facts: facts);
    }

    private bool TryDecodeA32ExtraLoadStore(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        var p = ((word >> 24) & 1u) != 0;
        var u = ((word >> 23) & 1u) != 0;
        var i = ((word >> 22) & 1u) != 0;
        var w = ((word >> 21) & 1u) != 0;
        var l = ((word >> 20) & 1u) != 0;
        var op2 = (word >> 5) & 0x3u;
        var rn = (int)((word >> 16) & 0xFu);
        var rt = (int)((word >> 12) & 0xFu);

        string mnemBase;
        var isPair = false;
        switch ((l, op2))
        {
            case (false, 1): mnemBase = "strh"; break;
            case (true, 1): mnemBase = "ldrh"; break;
            case (false, 2): mnemBase = "ldrd"; isPair = true; break;
            case (false, 3): mnemBase = "strd"; isPair = true; break;
            case (true, 2): mnemBase = "ldrsb"; break;
            case (true, 3): mnemBase = "ldrsh"; break;
            default: return false;
        }

        var rnReg = Arm32RegisterModel.Gpr(rn);
        var rtReg = Arm32RegisterModel.Gpr(rt);
        var writeBack = p && w;
        var post = !p;
        MemoryOperand mem;
        if (i)
        {
            var imm8 = (long)(((word >> 4) & 0xF0u) | (word & 0xFu));
            mem = new MemoryOperand(rnReg, Displacement: u ? imm8 : -imm8, WriteBack: writeBack, PostIndexed: post);
        }
        else
        {
            var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            mem = new MemoryOperand(rnReg, Index: rm, WriteBack: writeBack, PostIndexed: post);
        }

        var memText = FormatMemoryText(mem, isNegativePost: !u);
        var ops = ImmutableArray.CreateBuilder<Operand>();
        ops.Add(Operand.RegisterValue(rtReg));
        if (isPair)
        {
            ops.Add(Operand.RegisterValue(Arm32RegisterModel.Gpr((rt + 1) & 0xF)));
        }

        ops.Add(Operand.MemoryValue(mem, memText));
        var facts = rn == 15
            ? ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{address + 8UL:X}")
            : null;
        instruction = MakeInsn(
            address, 4, bytes, word,
            Arm32RegisterModel.WithCondition(mnemBase, cond),
            ops.ToImmutable(),
            cond,
            facts: facts);
        return true;
    }

    private static bool TryDecodeA32Multiply(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        var op = (word >> 21) & 0x7u;
        var s = ((word >> 20) & 1u) != 0;
        var rd = Arm32RegisterModel.Gpr((int)((word >> 16) & 0xFu));
        var ra = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
        var rm = Arm32RegisterModel.Gpr((int)((word >> 8) & 0xFu));
        var rn = Arm32RegisterModel.Gpr((int)(word & 0xFu));
        var sSuffix = s ? "s" : string.Empty;

        switch (op)
        {
            case 0:
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("mul" + sSuffix, cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                    cond);
                return true;
            case 1:
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("mla" + sSuffix, cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm), Operand.RegisterValue(ra)],
                    cond);
                return true;
            case 3 when !s:
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("mls", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm), Operand.RegisterValue(ra)],
                    cond);
                return true;
            case 4:
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("umull" + sSuffix, cond),
                    [Operand.RegisterValue(ra), Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                    cond);
                return true;
            case 6:
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("smull" + sSuffix, cond),
                    [Operand.RegisterValue(ra), Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                    cond);
                return true;
            default:
                return false;
        }
    }

    private static bool TryDecodeA32Media(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        // SDIV / UDIV
        if ((word & 0x0FF0F0F0u) is 0x0710F010u or 0x0730F010u)
        {
            var isUnsigned = ((word >> 21) & 1u) != 0;
            var rd = Arm32RegisterModel.Gpr((int)((word >> 16) & 0xFu));
            var rm = Arm32RegisterModel.Gpr((int)((word >> 8) & 0xFu));
            var rn = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(isUnsigned ? "udiv" : "sdiv", cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                cond);
            return true;
        }

        // UXTB / UXTH / SXTB / SXTH
        if ((word & 0x0FB000F0u) == 0x06A00070u
            || (word & 0x0FB000F0u) == 0x06B00070u)
        {
            var rn = (int)((word >> 16) & 0xFu);
            if (rn == 15)
            {
                var isUnsigned = ((word >> 22) & 1u) != 0;
                var isHalf = ((word >> 20) & 1u) != 0;
                var rd = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
                var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
                var rot = (int)((word >> 10) & 0x3u) * 8;
                var mnem = (isUnsigned, isHalf) switch
                {
                    (true, false) => "uxtb",
                    (true, true) => "uxth",
                    (false, false) => "sxtb",
                    (false, true) => "sxth"
                };
                var ops = rot == 0
                    ? ImmutableArray.Create(Operand.RegisterValue(rd), Operand.RegisterValue(rm))
                    : ImmutableArray.Create(
                        Operand.RegisterValue(rd),
                        Operand.RegisterValue(rm),
                        new Operand(OperandKind.Other, Text: $"ror #{rot}") { Modifier = new OperandModifier(OperandShiftKind.Ror, rot) });
                instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition(mnem, cond), ops, cond);
                return true;
            }
        }

        // SBFX / UBFX: cond 0111 1 U 1 widthm1 Rd lsb 101 Rn
        if ((word & 0x0FA00070u) == 0x07A00050u)
        {
            var isUnsigned = ((word >> 22) & 1u) != 0;
            var width = (int)((word >> 16) & 0x1Fu) + 1;
            var rd = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
            var lsb = (int)((word >> 7) & 0x1Fu);
            var rn = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(isUnsigned ? "ubfx" : "sbfx", cond),
                [
                    Operand.RegisterValue(rd),
                    Operand.RegisterValue(rn),
                    Operand.ImmediateValue(lsb, $"#{lsb}"),
                    Operand.ImmediateValue(width, $"#{width}")
                ],
                cond);
            return true;
        }

        // BFI / BFC: cond 0111 110 msb Rd lsb 001 Rn
        if ((word & 0x0FE00070u) == 0x07C00010u)
        {
            var msb = (int)((word >> 16) & 0x1Fu);
            var rd = Arm32RegisterModel.Gpr((int)((word >> 12) & 0xFu));
            var lsb = (int)((word >> 7) & 0x1Fu);
            var rnIdx = (int)(word & 0xFu);
            var width = Math.Max(1, msb - lsb + 1);
            if (rnIdx == 15)
            {
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("bfc", cond),
                    [
                        Operand.RegisterValue(rd),
                        Operand.ImmediateValue(lsb, $"#{lsb}"),
                        Operand.ImmediateValue(width, $"#{width}")
                    ],
                    cond);
                return true;
            }

            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("bfi", cond),
                [
                    Operand.RegisterValue(rd),
                    Operand.RegisterValue(Arm32RegisterModel.Gpr(rnIdx)),
                    Operand.ImmediateValue(lsb, $"#{lsb}"),
                    Operand.ImmediateValue(width, $"#{width}")
                ],
                cond);
            return true;
        }

        return false;
    }

    private static bool TryDecodeA32DataProcessing(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        var i = ((word >> 25) & 1u) != 0;
        var op = (int)((word >> 21) & 0xFu);
        var s = ((word >> 20) & 1u) != 0;
        var rnIdx = (int)((word >> 16) & 0xFu);
        var rdIdx = (int)((word >> 12) & 0xFu);

        // MRS / MSR (op in 8..11 with S=0 and bit25=0)
        if (!i && !s && op is >= 8 and <= 11)
        {
            return false;
        }

        if (!i && ((word >> 4) & 1u) != 0 && ((word >> 7) & 1u) != 0)
        {
            return false;
        }

        var opcodeName = op switch
        {
            0 => "and",
            1 => "eor",
            2 => "sub",
            3 => "rsb",
            4 => "add",
            5 => "adc",
            6 => "sbc",
            7 => "rsc",
            8 => "tst",
            9 => "teq",
            10 => "cmp",
            11 => "cmn",
            12 => "orr",
            13 => "mov",
            14 => "bic",
            15 => "mvn",
            _ => "mov"
        };

        var isCompare = op is >= 8 and <= 11;
        var isUnary = op is 13 or 15;
        var rn = Arm32RegisterModel.Gpr(rnIdx);
        var rd = Arm32RegisterModel.Gpr(rdIdx);

        // ADR Rd, #label: add/sub Rd, pc, #imm (S == 0)
        if (i && !s && rnIdx == 15 && op is 2 or 4)
        {
            var imm = (long)Arm32RegisterModel.ArmExpandImm(word & 0xFFFu);
            var target = unchecked((ulong)((long)(address + 8UL) + (op == 4 ? imm : -imm)));
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("adr", cond),
                [Operand.RegisterValue(rd), Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                cond);
            return true;
        }

        var ops = ImmutableArray.CreateBuilder<Operand>();
        if (!isCompare)
        {
            ops.Add(Operand.RegisterValue(rd));
        }

        if (!isUnary)
        {
            ops.Add(Operand.RegisterValue(rn));
        }

        if (i)
        {
            var imm = Arm32RegisterModel.ArmExpandImm(word & 0xFFFu);
            var immText = imm <= 9 ? $"#{imm}" : $"#0x{imm:x}";
            ops.Add(Operand.ImmediateValue(imm, immText));
        }
        else
        {
            var rm = Arm32RegisterModel.Gpr((int)(word & 0xFu));
            var regShift = ((word >> 4) & 1u) != 0;
            var shiftType = Arm32RegisterModel.DecodeShiftType((int)((word >> 5) & 0x3u));
            if (regShift)
            {
                var rs = Arm32RegisterModel.Gpr((int)((word >> 8) & 0xFu));
                if (op == 13)
                {
                    // MOV Rd, Rm, LSL/LSR/ASR/ROR Rs -> canonical shift mnemonic
                    var shiftMnem = shiftType.ToString().ToLowerInvariant() + (s ? "s" : string.Empty);
                    instruction = MakeInsn(
                        address, 4, bytes, word,
                        Arm32RegisterModel.WithCondition(shiftMnem, cond),
                        [Operand.RegisterValue(rd), Operand.RegisterValue(rm), Operand.RegisterValue(rs)],
                        cond);
                    return true;
                }

                ops.Add(Operand.RegisterValue(rm));
                ops.Add(new Operand(
                    OperandKind.Other,
                    Register: rs,
                    Text: $"{shiftType.ToString().ToLowerInvariant()} {rs.Name}"));
            }
            else
            {
                var imm5 = (int)((word >> 7) & 0x1Fu);
                if (op == 13 && (imm5 != 0 || shiftType != OperandShiftKind.Lsl))
                {
                    if (shiftType == OperandShiftKind.Ror && imm5 == 0)
                    {
                        instruction = MakeInsn(
                            address, 4, bytes, word,
                            Arm32RegisterModel.WithCondition(s ? "rrxs" : "rrx", cond),
                            [Operand.RegisterValue(rd), Operand.RegisterValue(rm)],
                            cond);
                        return true;
                    }

                    var normAmount = Arm32RegisterModel.NormalizeShiftAmount(shiftType, imm5);
                    var shiftMnem = shiftType.ToString().ToLowerInvariant() + (s ? "s" : string.Empty);
                    instruction = MakeInsn(
                        address, 4, bytes, word,
                        Arm32RegisterModel.WithCondition(shiftMnem, cond),
                        [Operand.RegisterValue(rd), Operand.RegisterValue(rm), Operand.ImmediateValue(normAmount, $"#{normAmount}")],
                        cond);
                    return true;
                }

                ops.Add(Operand.RegisterValue(rm));
                if (imm5 != 0 || shiftType != OperandShiftKind.Lsl)
                {
                    var normAmount = Arm32RegisterModel.NormalizeShiftAmount(shiftType, imm5);
                    var suffix = Arm32RegisterModel.FormatShiftSuffix(shiftType, imm5);
                    ops.Add(new Operand(OperandKind.Other, Text: suffix)
                    {
                        Modifier = shiftType == OperandShiftKind.Ror && imm5 == 0
                            ? OperandModifier.None
                            : new OperandModifier(shiftType, normAmount)
                    });
                }
            }
        }

        var fullMnemonic = isCompare
            ? opcodeName
            : opcodeName + (s ? "s" : string.Empty);
        instruction = MakeInsn(
            address, 4, bytes, word,
            Arm32RegisterModel.WithCondition(fullMnemonic, cond),
            ops.ToImmutable(),
            cond);
        return true;
    }
}
