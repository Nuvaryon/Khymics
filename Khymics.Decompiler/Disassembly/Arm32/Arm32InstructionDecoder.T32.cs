using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class Arm32InstructionDecoder
{
    private DecodedInstruction DecodeT16(
        ulong address,
        ushort hw1,
        ImmutableArray<byte> bytes,
        bool inIt,
        ConditionCode itCond,
        out bool recognized,
        out bool resetsIt)
    {
        recognized = true;
        resetsIt = false;
        var cond = inIt ? itCond : ConditionCode.None;
        string SuffixS() => inIt ? string.Empty : "s";
        ImmutableDictionary<string, string>? ItFacts(ImmutableDictionary<string, string>? existing = null) =>
            inIt ? WithItFact(existing, true) : existing;

        // 000 xx imm5 Rm Rd : LSL / LSR / ASR imm (or MOV)
        if ((hw1 & 0xE000) == 0x0000 && (hw1 & 0xF800) != 0x1800)
        {
            var op = (hw1 >> 11) & 0x3;
            var imm5 = (hw1 >> 6) & 0x1F;
            var rm = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
            var rd = Arm32RegisterModel.Gpr(hw1 & 0x7);
            if (op == 0 && imm5 == 0)
            {
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition("mov" + SuffixS(), cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rm)],
                    cond, facts: ItFacts());
            }

            var kind = op switch { 0 => OperandShiftKind.Lsl, 1 => OperandShiftKind.Lsr, _ => OperandShiftKind.Asr };
            var amount = Arm32RegisterModel.NormalizeShiftAmount(kind, imm5);
            var mnemBase = op switch { 0 => "lsl", 1 => "lsr", _ => "asr" };
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(mnemBase + SuffixS(), cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(rm), Operand.ImmediateValue(amount, $"#{amount}")],
                cond, facts: ItFacts());
        }

        // 00011 op Rm/imm3 Rn Rd : ADD/SUB (reg or imm3)
        if ((hw1 & 0xF800) == 0x1800)
        {
            var isImm = ((hw1 >> 10) & 1) != 0;
            var isSub = ((hw1 >> 9) & 1) != 0;
            var imm3OrRm = (hw1 >> 6) & 0x7;
            var rn = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
            var rd = Arm32RegisterModel.Gpr(hw1 & 0x7);
            var mnemBase = (isSub ? "sub" : "add") + SuffixS();
            var op3 = isImm
                ? Operand.ImmediateValue(imm3OrRm, $"#{imm3OrRm}")
                : Operand.RegisterValue(Arm32RegisterModel.Gpr(imm3OrRm));
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(mnemBase, cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(rn), op3],
                cond, facts: ItFacts());
        }

        // 001 op Rdn imm8 : MOVS / CMP / ADDS / SUBS imm8
        if ((hw1 & 0xE000) == 0x2000)
        {
            var op = (hw1 >> 11) & 0x3;
            var rdn = Arm32RegisterModel.Gpr((hw1 >> 8) & 0x7);
            var imm8 = (long)(hw1 & 0xFF);
            var immOp = Operand.ImmediateValue(imm8, imm8 <= 9 ? $"#{imm8}" : $"#0x{imm8:x}");
            return op switch
            {
                0 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("mov" + SuffixS(), cond), [Operand.RegisterValue(rdn), immOp], cond, facts: ItFacts()),
                1 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("cmp", cond), [Operand.RegisterValue(rdn), immOp], cond, facts: ItFacts()),
                2 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("add" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), immOp], cond, facts: ItFacts()),
                _ => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("sub" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), immOp], cond, facts: ItFacts())
            };
        }

        // 010000 op Rm Rdn : Data-processing 16-bit
        if ((hw1 & 0xFC00) == 0x4000)
        {
            var op = (hw1 >> 6) & 0xF;
            var rm = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
            var rdn = Arm32RegisterModel.Gpr(hw1 & 0x7);
            return op switch
            {
                0x0 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("and" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x1 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("eor" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x2 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("lsl" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x3 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("lsr" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x4 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("asr" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x5 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("adc" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x6 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("sbc" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x7 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("ror" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x8 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("tst", cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0x9 => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("rsb" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm), Operand.ImmediateValue(0, "#0")], cond, facts: ItFacts()),
                0xA => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("cmp", cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0xB => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("cmn", cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0xC => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("orr" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                0xD => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("mul" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm), Operand.RegisterValue(rdn)], cond, facts: ItFacts()),
                0xE => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("bic" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts()),
                _ => MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition("mvn" + SuffixS(), cond), [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)], cond, facts: ItFacts())
            };
        }

        // 010001 : Special data & BX / BLX
        if ((hw1 & 0xFC00) == 0x4400)
        {
            var op = (hw1 >> 8) & 0x3;
            var d = (hw1 >> 7) & 1;
            var rmIdx = (hw1 >> 3) & 0xF;
            var rdnIdx = (d << 3) | (hw1 & 0x7);
            var rm = Arm32RegisterModel.Gpr(rmIdx);
            var rdn = Arm32RegisterModel.Gpr(rdnIdx);

            if (op == 3)
            {
                resetsIt = true;
                var isLink = ((hw1 >> 7) & 1) != 0;
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition(isLink ? "blx" : "bx", cond),
                    [Operand.RegisterValue(rm)],
                    cond, facts: ItFacts());
            }

            if (op == 0)
            {
                var facts = rmIdx == 15
                    ? ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{address + 4UL:X}")
                    : null;
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition("add", cond),
                    [Operand.RegisterValue(rdn), Operand.RegisterValue(rdn), Operand.RegisterValue(rm)],
                    cond, facts: ItFacts(facts));
            }

            if (op == 1)
            {
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition("cmp", cond),
                    [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)],
                    cond, facts: ItFacts());
            }

            if (rdnIdx == 15)
            {
                resetsIt = true;
            }

            var movFacts = rmIdx == 15
                ? ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{address + 4UL:X}")
                : null;
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition("mov", cond),
                [Operand.RegisterValue(rdn), Operand.RegisterValue(rm)],
                cond, facts: ItFacts(movFacts));
        }

        // 01001 Rt imm8 : LDR Rt, [pc, #imm8*4]
        if ((hw1 & 0xF800) == 0x4800)
        {
            var rt = Arm32RegisterModel.Gpr((hw1 >> 8) & 0x7);
            var disp = (long)((hw1 & 0xFF) * 4);
            var mem = new MemoryOperand(Arm32RegisterModel.Pc, Displacement: disp);
            var pcBase = (address + 4UL) & ~3UL;
            var facts = ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{pcBase:X}");
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition("ldr", cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: ItFacts(facts));
        }

        // 0101 : Load/store register offset
        if ((hw1 & 0xF000) == 0x5000)
        {
            var op = (hw1 >> 9) & 0x7;
            var rm = Arm32RegisterModel.Gpr((hw1 >> 6) & 0x7);
            var rn = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
            var rt = Arm32RegisterModel.Gpr(hw1 & 0x7);
            var mnem = op switch
            {
                0 => "str",
                1 => "strh",
                2 => "strb",
                3 => "ldrsb",
                4 => "ldr",
                5 => "ldrh",
                6 => "ldrb",
                _ => "ldrsh"
            };
            var mem = new MemoryOperand(rn, Index: rm);
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(mnem, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: ItFacts());
        }

        // 011 / 1000 : Load/store immediate 5-bit (word / byte / halfword)
        if ((hw1 & 0xE000) == 0x6000 || (hw1 & 0xF000) == 0x8000)
        {
            var isHalf = (hw1 & 0xF000) == 0x8000;
            var isByte = !isHalf && ((hw1 >> 12) & 1) != 0;
            var isLoad = ((hw1 >> 11) & 1) != 0;
            var imm5 = (hw1 >> 6) & 0x1F;
            var scale = isHalf ? 2 : (isByte ? 1 : 4);
            var disp = (long)(imm5 * scale);
            var rn = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
            var rt = Arm32RegisterModel.Gpr(hw1 & 0x7);
            var mnem = (isLoad, isHalf, isByte) switch
            {
                (true, true, _) => "ldrh",
                (false, true, _) => "strh",
                (true, false, true) => "ldrb",
                (false, false, true) => "strb",
                (true, false, false) => "ldr",
                (false, false, false) => "str"
            };
            var mem = new MemoryOperand(rn, Displacement: disp);
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(mnem, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: ItFacts());
        }

        // 1001 L Rt imm8 : LDR/STR Rt, [sp, #imm8*4]
        if ((hw1 & 0xF000) == 0x9000)
        {
            var isLoad = ((hw1 >> 11) & 1) != 0;
            var rt = Arm32RegisterModel.Gpr((hw1 >> 8) & 0x7);
            var disp = (long)((hw1 & 0xFF) * 4);
            var mem = new MemoryOperand(Arm32RegisterModel.Sp, Displacement: disp);
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(isLoad ? "ldr" : "str", cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: ItFacts());
        }

        // 1010 SP Rd imm8 : ADR Rd, #imm / ADD Rd, sp, #imm
        if ((hw1 & 0xF000) == 0xA000)
        {
            var isSp = ((hw1 >> 11) & 1) != 0;
            var rd = Arm32RegisterModel.Gpr((hw1 >> 8) & 0x7);
            var imm = (uint)((hw1 & 0xFF) * 4);
            if (!isSp)
            {
                var target = ((address + 4UL) & ~3UL) + imm;
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition("adr", cond),
                    [Operand.RegisterValue(rd), Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                    cond, facts: ItFacts());
            }

            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition("add", cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(Arm32RegisterModel.Sp), Operand.ImmediateValue(imm, $"#0x{imm:x}")],
                cond, facts: ItFacts());
        }

        // 1011 : Miscellaneous 16-bit instructions
        if ((hw1 & 0xF000) == 0xB000)
        {
            // ADD/SUB SP, #imm7*4
            if ((hw1 & 0xFF00) == 0xB000)
            {
                var isSub = ((hw1 >> 7) & 1) != 0;
                var imm = (long)((hw1 & 0x7F) * 4);
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition(isSub ? "sub" : "add", cond),
                    [
                        Operand.RegisterValue(Arm32RegisterModel.Sp),
                        Operand.RegisterValue(Arm32RegisterModel.Sp),
                        Operand.ImmediateValue(imm, imm <= 9 ? $"#{imm}" : $"#0x{imm:x}")
                    ],
                    cond, facts: ItFacts());
            }

            // CBZ / CBNZ: 1011 op 0 i 1 imm5 Rn
            if ((hw1 & 0xF500) == 0xB100)
            {
                var isNz = ((hw1 >> 11) & 1) != 0;
                var i = (uint)((hw1 >> 9) & 1);
                var imm5 = (uint)((hw1 >> 3) & 0x1F);
                var rn = Arm32RegisterModel.Gpr(hw1 & 0x7);
                var offsetBytes = (i << 6) | (imm5 << 1);
                var target = address + 4UL + offsetBytes;
                resetsIt = true;
                return MakeInsn(
                    address, 2, bytes, hw1,
                    isNz ? "cbnz" : "cbz",
                    [Operand.RegisterValue(rn), Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                    ConditionCode.None,
                    branchTarget: target,
                    facts: ItFacts());
            }

            // SXTH / SXTB / UXTH / UXTB: 1011 0010 op Rm Rd
            if ((hw1 & 0xFF00) == 0xB200)
            {
                var op = (hw1 >> 6) & 0x3;
                var rm = Arm32RegisterModel.Gpr((hw1 >> 3) & 0x7);
                var rd = Arm32RegisterModel.Gpr(hw1 & 0x7);
                var mnem = op switch { 0 => "sxth", 1 => "sxtb", 2 => "uxth", _ => "uxtb" };
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition(mnem, cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rm)],
                    cond, facts: ItFacts());
            }

            // PUSH / POP: 1011 L 10 M/P reglist8
            if ((hw1 & 0xF600) == 0xB400)
            {
                var isPop = ((hw1 >> 11) & 1) != 0;
                var extraBit = ((hw1 >> 8) & 1) != 0;
                uint mask = (uint)(hw1 & 0xFF);
                if (extraBit)
                {
                    mask |= isPop ? (1u << 15) : (1u << 14);
                }

                if (isPop && extraBit)
                {
                    resetsIt = true;
                }

                var regList = Arm32RegisterModel.DecodeRegisterList(mask);
                var listOp = Operand.RegisterListValue(regList, Arm32RegisterModel.FormatRegisterList(regList));
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition(isPop ? "pop" : "push", cond),
                    [listOp],
                    cond, facts: ItFacts());
            }

            // BKPT #imm8
            if ((hw1 & 0xFF00) == 0xBE00)
            {
                var imm8 = hw1 & 0xFF;
                resetsIt = true;
                return MakeInsn(address, 2, bytes, hw1, "bkpt", [Operand.ImmediateValue(imm8, $"#0x{imm8:x}")], facts: ItFacts());
            }

            // Hints (NOP/YIELD/WFE/WFI/SEV): 1011 1111 op 0000
            if ((hw1 & 0xFF0F) == 0xBF00)
            {
                var op = (hw1 >> 4) & 0xF;
                var hint = op switch { 0 => "nop", 1 => "yield", 2 => "wfe", 3 => "wfi", 4 => "sev", _ => "nop" };
                return MakeInsn(address, 2, bytes, hw1, Arm32RegisterModel.WithCondition(hint, cond), [], cond, facts: ItFacts());
            }
        }

        // 1100 L Rn reglist8 : STMIA / LDMIA
        if ((hw1 & 0xF000) == 0xC000)
        {
            var isLoad = ((hw1 >> 11) & 1) != 0;
            var rnIdx = (hw1 >> 8) & 0x7;
            var regMask = (uint)(hw1 & 0xFF);
            var writeBack = !isLoad || (regMask & (1u << rnIdx)) == 0;
            var rn = Arm32RegisterModel.Gpr(rnIdx);
            var regList = Arm32RegisterModel.DecodeRegisterList(regMask);
            var listOp = Operand.RegisterListValue(regList, Arm32RegisterModel.FormatRegisterList(regList));
            var baseMem = new MemoryOperand(rn, WriteBack: writeBack);
            var baseText = writeBack ? rn.Name + "!" : rn.Name;
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition(isLoad ? "ldmia" : "stmia", cond),
                [Operand.MemoryValue(baseMem, baseText), listOp],
                cond, operandText: $"{baseText}, {listOp.Text}", facts: ItFacts());
        }

        // 1101 cond imm8 : Conditional branch / UDF / SVC
        if ((hw1 & 0xF000) == 0xD000)
        {
            var cc = (hw1 >> 8) & 0xF;
            var imm8 = (uint)(hw1 & 0xFF);
            if (cc == 0xE)
            {
                resetsIt = true;
                return MakeInsn(address, 2, bytes, hw1, "udf", [Operand.ImmediateValue(imm8, $"#0x{imm8:x}")]);
            }

            if (cc == 0xF)
            {
                return MakeInsn(
                    address, 2, bytes, hw1,
                    Arm32RegisterModel.WithCondition("svc", cond),
                    [Operand.ImmediateValue(imm8, $"#0x{imm8:x}")],
                    cond,
                    facts: ItFacts());
            }

            resetsIt = true;

            var bCond = Arm32RegisterModel.DecodeCondition(cc);
            var delta = Arm32RegisterModel.SignExtendSigned(imm8, 8) << 1;
            var target = unchecked((ulong)((long)(address + 4UL) + delta));
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition("b", bCond),
                [Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                bCond,
                branchTarget: target);
        }

        // 11100 imm11 : Unconditional 16-bit B
        if ((hw1 & 0xF800) == 0xE000)
        {
            resetsIt = true;
            var imm11 = (uint)(hw1 & 0x7FF);
            var delta = Arm32RegisterModel.SignExtendSigned(imm11, 11) << 1;
            var target = unchecked((ulong)((long)(address + 4UL) + delta));
            return MakeInsn(
                address, 2, bytes, hw1,
                Arm32RegisterModel.WithCondition("b", cond),
                [Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                cond,
                branchTarget: target,
                facts: ItFacts());
        }

        recognized = false;
        return MakeInsn(address, 2, bytes, hw1, ".short", [Operand.ImmediateValue(hw1, $"0x{hw1:x4}")]);
    }

    private DecodedInstruction DecodeT32Wide(
        ulong address,
        ushort hw1,
        ushort hw2,
        ImmutableArray<byte> bytes,
        bool inIt,
        ConditionCode itCond,
        out bool recognized,
        out bool resetsIt)
    {
        recognized = true;
        resetsIt = false;
        var word = ((uint)hw1 << 16) | hw2;
        var cond = inIt ? itCond : ConditionCode.None;
        ImmutableDictionary<string, string>? ItFacts(ImmutableDictionary<string, string>? existing = null) =>
            inIt ? WithItFact(existing, true) : existing;

        // VFP / Coprocessor 10/11
        if (((hw1 & 0xEC00) == 0xEC00 || (hw1 & 0xEF00) == 0xEE00)
            && TryDecodeVfp(address, 4, bytes, word, cond, isThumb: true, inIt: inIt, out var vfpInsn))
        {
            return vfpInsn;
        }

        // Load/Store Multiple: 1110 100 P U 0 W L Rn | P M 0 reglist13
        if ((hw1 & 0xFE40) == 0xE800)
        {
            var p = (hw1 >> 8) & 1;
            var u = (hw1 >> 7) & 1;
            var w = (hw1 >> 5) & 1;
            var l = (hw1 >> 4) & 1;
            var rnIdx = hw1 & 0xF;
            var regMask = (uint)hw2;
            var regList = Arm32RegisterModel.DecodeRegisterList(regMask);
            var listOp = Operand.RegisterListValue(regList, Arm32RegisterModel.FormatRegisterList(regList));
            if (l == 1 && (regMask & (1u << 15)) != 0)
            {
                resetsIt = true;
            }

            if (rnIdx == 13 && p == 1 && u == 0 && w == 1 && l == 0)
            {
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("push.w", cond), [listOp], cond, facts: ItFacts());
            }

            if (rnIdx == 13 && p == 0 && u == 1 && w == 1 && l == 1)
            {
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("pop.w", cond), [listOp], cond, facts: ItFacts());
            }

            var mode = (p, u) switch { (0, 1) => "ia", (1, 0) => "db", _ => "ia" };
            var mnem = Arm32RegisterModel.WithCondition((l == 1 ? "ldm" : "stm") + mode + ".w", cond);
            var baseMem = new MemoryOperand(Arm32RegisterModel.Gpr(rnIdx), WriteBack: w == 1);
            var baseText = w == 1 ? Arm32RegisterModel.Gpr(rnIdx).Name + "!" : Arm32RegisterModel.Gpr(rnIdx).Name;
            return MakeInsn(
                address, 4, bytes, word, mnem,
                [Operand.MemoryValue(baseMem, baseText), listOp],
                cond, operandText: $"{baseText}, {listOp.Text}", facts: ItFacts());
        }

        // Load/Store Dual, Exclusive, Table Branch: 1110 100 P U 1 W L Rn | ...
        if ((hw1 & 0xFE40) == 0xE840)
        {
            var p = (hw1 >> 8) & 1;
            var u = (hw1 >> 7) & 1;
            var w = (hw1 >> 5) & 1;
            var l = (hw1 >> 4) & 1;
            var rnIdx = hw1 & 0xF;
            var rn = Arm32RegisterModel.Gpr(rnIdx);

            // TBB / TBH: 1110 1000 1101 Rn | 1111 0000 000 H Rm
            if ((hw1 & 0xFFF0) == 0xE8D0 && (hw2 & 0xFFE0) == 0xF000)
            {
                var isHalf = ((hw2 >> 4) & 1) != 0;
                var rm = Arm32RegisterModel.Gpr(hw2 & 0xF);
                resetsIt = true;
                var mem = new MemoryOperand(rn, Index: rm, Shift: isHalf ? 1 : 0);
                var memText = isHalf ? $"[{rn.Name}, {rm.Name}, lsl #1]" : $"[{rn.Name}, {rm.Name}]";
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(isHalf ? "tbh" : "tbb", cond),
                    [Operand.MemoryValue(mem, memText)],
                    cond,
                    facts: ItFacts(ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{address + 4UL:X}")));
            }

            // LDREX / STREX word: 1110 1000 010 L Rn | Rt Rd imm8
            if ((hw1 & 0xFFE0) == 0xE840)
            {
                var rt = Arm32RegisterModel.Gpr((hw2 >> 12) & 0xF);
                var rd = Arm32RegisterModel.Gpr((hw2 >> 8) & 0xF);
                var disp = (long)((hw2 & 0xFF) * 4);
                var mem = new MemoryOperand(rn, Displacement: disp);
                if (l == 1)
                {
                    return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("ldrex", cond),
                        [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))], cond, facts: ItFacts());
                }

                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("strex", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))], cond, facts: ItFacts());
            }

            // LDRD / STRD: P=1 or W=1
            if (p == 1 || w == 1)
            {
                var rt = Arm32RegisterModel.Gpr((hw2 >> 12) & 0xF);
                var rt2 = Arm32RegisterModel.Gpr((hw2 >> 8) & 0xF);
                var imm8 = (long)((hw2 & 0xFF) * 4);
                var disp = u == 1 ? imm8 : -imm8;
                var mem = new MemoryOperand(rn, Displacement: disp, WriteBack: p == 1 && w == 1, PostIndexed: p == 0);
                var facts = rnIdx == 15
                    ? ImmutableDictionary<string, string>.Empty.Add("pc-base", $"0x{(address + 4UL) & ~3UL:X}")
                    : null;
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(l == 1 ? "ldrd" : "strd", cond),
                    [Operand.RegisterValue(rt), Operand.RegisterValue(rt2), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                    cond, facts: ItFacts(facts));
            }
        }

        // Data-processing (shifted register): 1110 101 op S Rn | 0 imm3 Rd imm2 type Rm
        if ((hw1 & 0xFE00) == 0xEA00)
        {
            var op = (hw1 >> 5) & 0xF;
            var s = ((hw1 >> 4) & 1) != 0;
            var rnIdx = hw1 & 0xF;
            var rdIdx = (hw2 >> 8) & 0xF;
            var imm3 = (hw2 >> 12) & 0x7;
            var imm2 = (hw2 >> 6) & 0x3;
            var shiftType = Arm32RegisterModel.DecodeShiftType((hw2 >> 4) & 0x3);
            var rm = Arm32RegisterModel.Gpr(hw2 & 0xF);
            var rn = Arm32RegisterModel.Gpr(rnIdx);
            var rd = Arm32RegisterModel.Gpr(rdIdx);
            var shiftImm = (imm3 << 2) | imm2;

            if (TryDecodeT32ShiftedDp(address, word, bytes, cond, inIt, op, s, rnIdx, rdIdx, rn, rd, rm, shiftType, shiftImm, out var dpInsn))
            {
                return dpInsn;
            }
        }

        // Data-processing (modified immediate): 1111 0 i 0 op S Rn | 0 imm3 Rd imm8
        if ((hw1 & 0xFA00) == 0xF000 && (hw2 & 0x8000) == 0)
        {
            var i = (uint)((hw1 >> 10) & 1);
            var op = (hw1 >> 5) & 0xF;
            var s = ((hw1 >> 4) & 1) != 0;
            var rnIdx = hw1 & 0xF;
            var imm3 = (uint)((hw2 >> 12) & 0x7);
            var rdIdx = (hw2 >> 8) & 0xF;
            var imm8 = (uint)(hw2 & 0xFF);
            Arm32RegisterModel.TryThumbExpandImm(i, imm3, imm8, out var expanded);
            var rn = Arm32RegisterModel.Gpr(rnIdx);
            var rd = Arm32RegisterModel.Gpr(rdIdx);
            var immOp = Operand.ImmediateValue(expanded, expanded <= 9 ? $"#{expanded}" : $"#0x{expanded:x}");

            if (TryDecodeT32ModImmDp(address, word, bytes, cond, inIt, op, s, rnIdx, rdIdx, rn, rd, immOp, out var modInsn))
            {
                return modInsn;
            }
        }

        // Data-processing (plain binary immediate): 1111 0 i 1 op 0 Rn | 0 imm3 Rd imm8
        if ((hw1 & 0xFA00) == 0xF200 && (hw2 & 0x8000) == 0)
        {
            var i = (uint)((hw1 >> 10) & 1);
            var op = (hw1 >> 4) & 0x1F;
            var rnIdx = hw1 & 0xF;
            var imm3 = (uint)((hw2 >> 12) & 0x7);
            var rdIdx = (hw2 >> 8) & 0xF;
            var imm8 = (uint)(hw2 & 0xFF);
            var rd = Arm32RegisterModel.Gpr(rdIdx);
            var imm12 = (i << 11) | (imm3 << 8) | imm8;

            // MOVW / MOVT
            if (op is 0b00100 or 0b01100)
            {
                var imm16 = ((uint)rnIdx << 12) | imm12;
                var isTop = op == 0b01100;
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(isTop ? "movt" : "movw", cond),
                    [Operand.RegisterValue(rd), Operand.ImmediateValue(imm16, $"#0x{imm16:x}")],
                    cond, facts: ItFacts());
            }

            // ADR.W (ADDW/SUBW Rd, pc, #imm12) / ADDW / SUBW
            if (op is 0b00000 or 0b01010)
            {
                var isSub = op == 0b01010;
                if (rnIdx == 15)
                {
                    var target = unchecked((ulong)((long)((address + 4UL) & ~3UL) + (isSub ? -(long)imm12 : (long)imm12)));
                    return MakeInsn(
                        address, 4, bytes, word,
                        Arm32RegisterModel.WithCondition("adr.w", cond),
                        [Operand.RegisterValue(rd), Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                        cond, facts: ItFacts());
                }

                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(isSub ? "subw" : "addw", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(Arm32RegisterModel.Gpr(rnIdx)), Operand.ImmediateValue(imm12, $"#0x{imm12:x}")],
                    cond, facts: ItFacts());
            }

            // SBFX / UBFX
            if (op is 0b10100 or 0b11100)
            {
                var isUnsigned = op == 0b11100;
                var lsb = (int)((imm3 << 2) | ((uint)(hw2 >> 6) & 0x3u));
                var width = (hw2 & 0x1F) + 1;
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(isUnsigned ? "ubfx" : "sbfx", cond),
                    [
                        Operand.RegisterValue(rd),
                        Operand.RegisterValue(Arm32RegisterModel.Gpr(rnIdx)),
                        Operand.ImmediateValue(lsb, $"#{lsb}"),
                        Operand.ImmediateValue(width, $"#{width}")
                    ],
                    cond, facts: ItFacts());
            }

            // BFI / BFC
            if (op == 0b10110)
            {
                var lsb = (int)((imm3 << 2) | ((uint)(hw2 >> 6) & 0x3u));
                var msb = hw2 & 0x1F;
                var width = Math.Max(1, msb - lsb + 1);
                if (rnIdx == 15)
                {
                    return MakeInsn(
                        address, 4, bytes, word,
                        Arm32RegisterModel.WithCondition("bfc", cond),
                        [Operand.RegisterValue(rd), Operand.ImmediateValue(lsb, $"#{lsb}"), Operand.ImmediateValue(width, $"#{width}")],
                        cond, facts: ItFacts());
                }

                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("bfi", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(Arm32RegisterModel.Gpr(rnIdx)), Operand.ImmediateValue(lsb, $"#{lsb}"), Operand.ImmediateValue(width, $"#{width}")],
                    cond, facts: ItFacts());
            }
        }

        // Branches and miscellaneous control: 1111 0 xxx ... | 1 x ...
        if ((hw1 & 0xF800) == 0xF000 && (hw2 & 0x8000) != 0)
        {
            // Barriers: 1111 0011 1011 1111 | 1000 1111 010x opt
            if ((hw1 & 0xFFF0) == 0xF3B0 && (hw2 & 0xFF00) == 0x8F00)
            {
                var op = (hw2 >> 4) & 0xF;
                var mnem = op switch { 2 => "clrex", 4 => "dsb", 5 => "dmb", 6 => "isb", _ => "nop" };
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition(mnem, cond), [], cond, facts: ItFacts());
            }

            // UDF.W: 1111 0111 1111 imm4 | 1010 imm12
            if ((hw1 & 0xFFF0) == 0xF7F0 && (hw2 & 0xF000) == 0xA000)
            {
                resetsIt = true;
                var imm16 = ((hw1 & 0xF) << 12) | (hw2 & 0xFFF);
                return MakeInsn(address, 4, bytes, word, "udf.w", [Operand.ImmediateValue(imm16, $"#0x{imm16:x}")]);
            }

            // Hints (NOP.W): 1111 0011 1010 1111 | 1000 0000 0000 0xxx
            if (hw1 == 0xF3AF && (hw2 & 0xFFF0) == 0x8000)
            {
                return MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("nop.w", cond), [], cond, facts: ItFacts());
            }

            var s = (uint)((hw1 >> 10) & 1);
            var j1 = (uint)((hw2 >> 13) & 1);
            var j2 = (uint)((hw2 >> 11) & 1);

            // Conditional B.W: hw2 bits[14,12] = 0,0 -> (hw2 & 0xD000) == 0x8000 and cond < 14
            if ((hw2 & 0xD000) == 0x8000 && ((hw1 >> 6) & 0xF) < 14)
            {
                resetsIt = true;
                var bCond = Arm32RegisterModel.DecodeCondition((hw1 >> 6) & 0xF);
                var imm6 = (uint)(hw1 & 0x3F);
                var imm11 = (uint)(hw2 & 0x7FF);
                var imm21 = (s << 20) | (j2 << 19) | (j1 << 18) | (imm6 << 12) | (imm11 << 1);
                var delta = Arm32RegisterModel.SignExtendSigned(imm21, 21);
                var target = unchecked((ulong)((long)(address + 4UL) + delta));
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("b", bCond) + ".w",
                    [Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                    bCond,
                    branchTarget: target);
            }

            // Unconditional B.W / BL / BLX
            if ((hw2 & 0xD000) is 0x9000 or 0xD000 or 0xC000)
            {
                resetsIt = true;
                var i1 = (~(j1 ^ s)) & 1u;
                var i2 = (~(j2 ^ s)) & 1u;
                var imm10 = (uint)(hw1 & 0x3FF);
                var imm11 = (uint)(hw2 & 0x7FF);
                var isCall = (hw2 & 0x4000) != 0;
                var isBlx = (hw2 & 0x5000) == 0x4000;
                if (isBlx)
                {
                    var imm10L = imm11 & 0x7FEu;
                    var imm25 = (s << 24) | (i1 << 23) | (i2 << 22) | (imm10 << 12) | (imm10L << 1);
                    var delta = Arm32RegisterModel.SignExtendSigned(imm25, 25);
                    var target = unchecked((ulong)((long)((address + 4UL) & ~3UL) + delta)) & ~3UL;
                    return MakeInsn(
                        address, 4, bytes, word,
                        Arm32RegisterModel.WithCondition("blx", cond),
                        [Operand.ImmediateValue((long)target, $"#0x{target:x}")],
                        cond,
                        branchTarget: target,
                        facts: ItFacts(ImmutableDictionary<string, string>.Empty.Add("target-thumb", "false")));
                }

                var imm25b = (s << 24) | (i1 << 23) | (i2 << 22) | (imm10 << 12) | (imm11 << 1);
                var deltaB = Arm32RegisterModel.SignExtendSigned(imm25b, 25);
                var targetB = unchecked((ulong)((long)(address + 4UL) + deltaB));
                return MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(isCall ? "bl" : "b.w", cond),
                    [Operand.ImmediateValue((long)targetB, $"#0x{targetB:x}")],
                    cond,
                    branchTarget: targetB,
                    facts: ItFacts());
            }
        }

        // Load/Store single data item: 1111 100 ...
        if ((hw1 & 0xFE00) == 0xF800
            && TryDecodeT32LoadStoreSingle(address, hw1, hw2, word, bytes, cond, inIt, out var lsInsn))
        {
            if (lsInsn.Operands.Length > 0 && lsInsn.Operands[0].Register?.Index == 15)
            {
                resetsIt = true;
            }

            return lsInsn;
        }

        // Data-processing (register): 1111 1010 ...
        if ((hw1 & 0xFF00) == 0xFA00
            && TryDecodeT32RegisterDp(address, hw1, hw2, word, bytes, cond, inIt, out var regDpInsn))
        {
            return regDpInsn;
        }

        // Multiply, Multiply-Accumulate, Divide: 1111 1011 ...
        if ((hw1 & 0xFF00) == 0xFB00
            && TryDecodeT32MultiplyDivide(address, hw1, hw2, word, bytes, cond, inIt, out var mulInsn))
        {
            return mulInsn;
        }

        recognized = false;
        return MakeInsn(address, 4, bytes, word, ".word", [Operand.ImmediateValue(word, $"0x{word:x8}")]);
    }

    private static bool TryDecodeT32ShiftedDp(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        bool inIt,
        int op,
        bool s,
        int rnIdx,
        int rdIdx,
        Register rn,
        Register rd,
        Register rm,
        OperandShiftKind shiftType,
        int shiftImm,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        ImmutableDictionary<string, string>? facts = inIt ? WithItFact(null, true) : null;

        // MOV / LSL / LSR / ASR / ROR / RRX (op == 2, rnIdx == 15)
        if (op == 2 && rnIdx == 15)
        {
            if (shiftType == OperandShiftKind.Lsl && shiftImm == 0)
            {
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition("mov" + (s ? "s" : string.Empty) + ".w", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rm)],
                    cond, facts: facts);
                return true;
            }

            if (shiftType == OperandShiftKind.Ror && shiftImm == 0)
            {
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(s ? "rrxs" : "rrx", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rm)],
                    cond, facts: facts);
                return true;
            }

            var normShift = Arm32RegisterModel.NormalizeShiftAmount(shiftType, shiftImm);
            var shiftMnem = shiftType.ToString().ToLowerInvariant() + (s ? "s" : string.Empty) + ".w";
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(shiftMnem, cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(rm), Operand.ImmediateValue(normShift, $"#{normShift}")],
                cond, facts: facts);
            return true;
        }

        // MVN (op == 3, rnIdx == 15)
        if (op == 3 && rnIdx == 15)
        {
            var ops = BuildShiftedRmOperands([Operand.RegisterValue(rd)], rm, shiftType, shiftImm);
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("mvn" + (s ? "s" : string.Empty) + ".w", cond),
                ops, cond, facts: facts);
            return true;
        }

        // Compare aliases when rdIdx == 15 && s
        if (rdIdx == 15 && s && op is 0 or 4 or 8 or 13)
        {
            var cmpMnem = op switch { 0 => "tst.w", 4 => "teq.w", 8 => "cmn.w", _ => "cmp.w" };
            var ops = BuildShiftedRmOperands([Operand.RegisterValue(rn)], rm, shiftType, shiftImm);
            instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition(cmpMnem, cond), ops, cond, facts: facts);
            return true;
        }

        var baseName = op switch
        {
            0 => "and",
            1 => "bic",
            2 => "orr",
            3 => "orn",
            4 => "eor",
            8 => "add",
            10 => "adc",
            11 => "sbc",
            13 => "sub",
            14 => "rsb",
            _ => null
        };
        if (baseName is null)
        {
            return false;
        }

        var fullMnem = Arm32RegisterModel.WithCondition(baseName + (s ? "s" : string.Empty) + ".w", cond);
        var fullOps = BuildShiftedRmOperands([Operand.RegisterValue(rd), Operand.RegisterValue(rn)], rm, shiftType, shiftImm);
        instruction = MakeInsn(address, 4, bytes, word, fullMnem, fullOps, cond, facts: facts);
        return true;
    }

    private static ImmutableArray<Operand> BuildShiftedRmOperands(
        ReadOnlySpan<Operand> prefix,
        Register rm,
        OperandShiftKind shiftType,
        int shiftImm)
    {
        var ops = ImmutableArray.CreateBuilder<Operand>(prefix.Length + 2);
        foreach (var p in prefix)
        {
            ops.Add(p);
        }

        ops.Add(Operand.RegisterValue(rm));
        if (shiftImm != 0 || shiftType != OperandShiftKind.Lsl)
        {
            var normAmount = Arm32RegisterModel.NormalizeShiftAmount(shiftType, shiftImm);
            var suffix = Arm32RegisterModel.FormatShiftSuffix(shiftType, shiftImm);
            ops.Add(new Operand(OperandKind.Other, Text: suffix)
            {
                Modifier = shiftType == OperandShiftKind.Ror && shiftImm == 0
                    ? OperandModifier.None
                    : new OperandModifier(shiftType, normAmount)
            });
        }

        return ops.ToImmutable();
    }

    private static bool TryDecodeT32ModImmDp(
        ulong address,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        bool inIt,
        int op,
        bool s,
        int rnIdx,
        int rdIdx,
        Register rn,
        Register rd,
        Operand immOp,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        ImmutableDictionary<string, string>? facts = inIt ? WithItFact(null, true) : null;

        if (op == 2 && rnIdx == 15)
        {
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("mov" + (s ? "s" : string.Empty) + ".w", cond),
                [Operand.RegisterValue(rd), immOp],
                cond, facts: facts);
            return true;
        }

        if (op == 3 && rnIdx == 15)
        {
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition("mvn" + (s ? "s" : string.Empty) + ".w", cond),
                [Operand.RegisterValue(rd), immOp],
                cond, facts: facts);
            return true;
        }

        if (rdIdx == 15 && s && op is 0 or 4 or 8 or 13)
        {
            var cmpMnem = op switch { 0 => "tst.w", 4 => "teq.w", 8 => "cmn.w", _ => "cmp.w" };
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(cmpMnem, cond),
                [Operand.RegisterValue(rn), immOp],
                cond, facts: facts);
            return true;
        }

        var baseName = op switch
        {
            0 => "and",
            1 => "bic",
            2 => "orr",
            3 => "orn",
            4 => "eor",
            8 => "add",
            10 => "adc",
            11 => "sbc",
            13 => "sub",
            14 => "rsb",
            _ => null
        };
        if (baseName is null)
        {
            return false;
        }

        instruction = MakeInsn(
            address, 4, bytes, word,
            Arm32RegisterModel.WithCondition(baseName + (s ? "s" : string.Empty) + ".w", cond),
            [Operand.RegisterValue(rd), Operand.RegisterValue(rn), immOp],
            cond, facts: facts);
        return true;
    }

    private static bool TryDecodeT32LoadStoreSingle(
        ulong address,
        ushort hw1,
        ushort hw2,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        bool inIt,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        var sizeBits = (hw1 >> 5) & 0x3;
        var isLoad = ((hw1 >> 4) & 1) != 0;
        var isSigned = ((hw1 >> 8) & 1) != 0;
        var isU12 = ((hw1 >> 7) & 1) != 0;
        var rnIdx = hw1 & 0xF;
        var rtIdx = (hw2 >> 12) & 0xF;
        var rn = Arm32RegisterModel.Gpr(rnIdx);
        var rt = Arm32RegisterModel.Gpr(rtIdx);

        if (sizeBits == 3)
        {
            return false;
        }

        var mnemBase = (isLoad, isSigned, sizeBits) switch
        {
            (true, false, 0) => "ldrb.w",
            (true, false, 1) => "ldrh.w",
            (true, false, 2) => "ldr.w",
            (true, true, 0) => "ldrsb.w",
            (true, true, 1) => "ldrsh.w",
            (false, false, 0) => "strb.w",
            (false, false, 1) => "strh.w",
            (false, false, 2) => "str.w",
            _ => null
        };
        if (mnemBase is null)
        {
            return false;
        }

        var pcBase = (address + 4UL) & ~3UL;
        ImmutableDictionary<string, string>? facts = inIt ? WithItFact(null, true) : null;

        // PC literal: Rn == 15
        if (rnIdx == 15)
        {
            var disp = (long)(hw2 & 0xFFF);
            if (!isU12)
            {
                disp = -disp;
            }

            var mem = new MemoryOperand(Arm32RegisterModel.Pc, Displacement: disp);
            var pcFacts = (facts ?? ImmutableDictionary<string, string>.Empty).SetItem("pc-base", $"0x{pcBase:X}");
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(mnemBase, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: pcFacts);
            return true;
        }

        // 12-bit unsigned offset: hw1[7] == 1
        if (isU12)
        {
            var disp = (long)(hw2 & 0xFFF);
            var mem = new MemoryOperand(rn, Displacement: disp);
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(mnemBase, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: facts);
            return true;
        }

        // Register offset: (hw2 & 0xFC0) == 0
        if ((hw2 & 0xFC0) == 0)
        {
            var rm = Arm32RegisterModel.Gpr(hw2 & 0xF);
            var shift = (hw2 >> 4) & 0x3;
            var mem = new MemoryOperand(rn, Index: rm, Shift: shift);
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(mnemBase, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: facts);
            return true;
        }

        // 8-bit immediate pre/post/unprivileged: (hw2 & 0x800) != 0
        if ((hw2 & 0x800) != 0)
        {
            var p = ((hw2 >> 10) & 1) != 0;
            var u = ((hw2 >> 9) & 1) != 0;
            var w = ((hw2 >> 8) & 1) != 0;
            var imm8 = (long)(hw2 & 0xFF);
            var disp = u ? imm8 : -imm8;
            var mem = new MemoryOperand(rn, Displacement: disp, WriteBack: p && w, PostIndexed: !p);
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(mnemBase, cond),
                [Operand.RegisterValue(rt), Operand.MemoryValue(mem, FormatMemoryText(mem))],
                cond, facts: facts);
            return true;
        }

        return false;
    }

    private static bool TryDecodeT32RegisterDp(
        ulong address,
        ushort hw1,
        ushort hw2,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        bool inIt,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        ImmutableDictionary<string, string>? facts = inIt ? WithItFact(null, true) : null;
        var op1 = (hw1 >> 4) & 0xF;
        var rnIdx = hw1 & 0xF;
        var rdIdx = (hw2 >> 8) & 0xF;
        var rmIdx = hw2 & 0xF;
        var op2 = (hw2 >> 4) & 0xF;
        var rd = Arm32RegisterModel.Gpr(rdIdx);
        var rm = Arm32RegisterModel.Gpr(rmIdx);

        // Register-controlled shifts: LSL/LSR/ASR/ROR Rd, Rn, Rm
        if ((hw2 & 0xF0C0) == 0xF000 && op1 <= 7)
        {
            var shiftMnem = (op1 >> 1) switch { 0 => "lsl", 1 => "lsr", 2 => "asr", _ => "ror" };
            var s = (op1 & 1) != 0;
            instruction = MakeInsn(
                address, 4, bytes, word,
                Arm32RegisterModel.WithCondition(shiftMnem + (s ? "s" : string.Empty) + ".w", cond),
                [Operand.RegisterValue(rd), Operand.RegisterValue(Arm32RegisterModel.Gpr(rnIdx)), Operand.RegisterValue(rm)],
                cond, facts: facts);
            return true;
        }

        // SXTH / UXTH / SXTB / UXTB: rnIdx == 15 and (op2 & 0xC) == 0x8
        if (rnIdx == 15 && (op2 & 0xC) == 0x8 && (hw2 & 0xF000) == 0xF000)
        {
            var mnem = op1 switch
            {
                0 => "sxth.w",
                1 => "uxth.w",
                4 => "sxtb.w",
                5 => "uxtb.w",
                _ => null
            };
            if (mnem is not null)
            {
                var rot = (op2 & 0x3) * 8;
                ImmutableArray<Operand> ops = rot == 0
                    ? [Operand.RegisterValue(rd), Operand.RegisterValue(rm)]
                    : [Operand.RegisterValue(rd), Operand.RegisterValue(rm), new Operand(OperandKind.Other, Text: $"ror #{rot}") { Modifier = new OperandModifier(OperandShiftKind.Ror, rot) }];
                instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition(mnem, cond), ops, cond, facts: facts);
                return true;
            }
        }

        return false;
    }

    private static bool TryDecodeT32MultiplyDivide(
        ulong address,
        ushort hw1,
        ushort hw2,
        uint word,
        ImmutableArray<byte> bytes,
        ConditionCode cond,
        bool inIt,
        out DecodedInstruction instruction)
    {
        instruction = default!;
        ImmutableDictionary<string, string>? facts = inIt ? WithItFact(null, true) : null;
        var op1 = (hw1 >> 4) & 0x7;
        var rn = Arm32RegisterModel.Gpr(hw1 & 0xF);
        var raIdx = (hw2 >> 12) & 0xF;
        var rd = Arm32RegisterModel.Gpr((hw2 >> 8) & 0xF);
        var op2 = (hw2 >> 4) & 0xF;
        var rm = Arm32RegisterModel.Gpr(hw2 & 0xF);

        if ((hw1 & 0xFF80) == 0xFB00)
        {
            // MUL / MLA / MLS
            if (op1 == 0 && op2 == 0)
            {
                if (raIdx == 15)
                {
                    instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("mul", cond),
                        [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)], cond, facts: facts);
                    return true;
                }

                instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("mla", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm), Operand.RegisterValue(Arm32RegisterModel.Gpr(raIdx))],
                    cond, facts: facts);
                return true;
            }

            if (op1 == 0 && op2 == 1)
            {
                instruction = MakeInsn(address, 4, bytes, word, Arm32RegisterModel.WithCondition("mls", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm), Operand.RegisterValue(Arm32RegisterModel.Gpr(raIdx))],
                    cond, facts: facts);
                return true;
            }
        }
        else if ((hw1 & 0xFF80) == 0xFB80)
        {
            // SDIV / UDIV: op1=1/3, op2=0xF, raIdx=15
            if (op2 == 0xF && raIdx == 15 && op1 is 1 or 3)
            {
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(op1 == 1 ? "sdiv" : "udiv", cond),
                    [Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                    cond, facts: facts);
                return true;
            }

            // SMULL / UMULL: op1=0/2, op2=0
            if (op2 == 0 && op1 is 0 or 2)
            {
                instruction = MakeInsn(
                    address, 4, bytes, word,
                    Arm32RegisterModel.WithCondition(op1 == 0 ? "smull" : "umull", cond),
                    [Operand.RegisterValue(Arm32RegisterModel.Gpr(raIdx)), Operand.RegisterValue(rd), Operand.RegisterValue(rn), Operand.RegisterValue(rm)],
                    cond, facts: facts);
                return true;
            }
        }

        return false;
    }
}
