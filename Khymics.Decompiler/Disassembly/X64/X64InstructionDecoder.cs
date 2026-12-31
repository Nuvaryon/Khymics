using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 100% 原创托管 x86-64（Intel 64 / AMD64）解码器：
/// 支持传统前缀（66/67/F0/F2/F3/段前缀/分支提示）、REX、1/2/3 字节操作码、
/// VEX C4/C5 标量浮点、完整 ModR/M + SIB + RIP 相对寻址、15 字节指令长度上限与 .byte/X64DEC001 降级。
/// </summary>
public sealed class X64InstructionDecoder : IInstructionDecoder
{
    private const int MaxInstructionBytes = 15;

    private struct PrefixState
    {
        public bool Has66;
        public bool Has67;
        public bool HasF0;
        public bool HasF2;
        public bool HasF3;
        public string? SegmentOverride;
        public bool HasRex;
        public bool RexW;
        public bool RexR;
        public bool RexX;
        public bool RexB;
        public bool IsVex;
        public int VexMap;
        public int VexPp;
        public int VexVvvv;
        public int VexL;

        public readonly int OperandWidth(bool default64 = false) =>
            RexW ? 64 : (Has66 ? 16 : (default64 ? 64 : 32));

        public readonly int AddressWidth => Has67 ? 32 : 64;
    }

    private ref struct Cursor(ReadOnlySpan<byte> code, int start)
    {
        private readonly ReadOnlySpan<byte> _code = code;
        private readonly int _start = start;
        public int Offset = start;

        public readonly int Consumed => Offset - _start;
        public readonly bool CanRead(int count) => Offset + count <= _code.Length && Consumed + count <= MaxInstructionBytes;

        public bool TryReadByte(out byte b)
        {
            if (!CanRead(1)) { b = 0; return false; }
            b = _code[Offset++];
            return true;
        }

        public bool TryReadSByte(out sbyte sb)
        {
            if (!CanRead(1)) { sb = 0; return false; }
            sb = unchecked((sbyte)_code[Offset++]);
            return true;
        }

        public bool TryReadInt16(out short val)
        {
            if (!CanRead(2)) { val = 0; return false; }
            val = BinaryPrimitives.ReadInt16LittleEndian(_code.Slice(Offset, 2));
            Offset += 2;
            return true;
        }

        public bool TryReadUInt16(out ushort val)
        {
            if (!CanRead(2)) { val = 0; return false; }
            val = BinaryPrimitives.ReadUInt16LittleEndian(_code.Slice(Offset, 2));
            Offset += 2;
            return true;
        }

        public bool TryReadInt32(out int val)
        {
            if (!CanRead(4)) { val = 0; return false; }
            val = BinaryPrimitives.ReadInt32LittleEndian(_code.Slice(Offset, 4));
            Offset += 4;
            return true;
        }

        public bool TryReadUInt64(out ulong val)
        {
            if (!CanRead(8)) { val = 0; return false; }
            val = BinaryPrimitives.ReadUInt64LittleEndian(_code.Slice(Offset, 8));
            Offset += 8;
            return true;
        }
    }

    public InstructionDecodeResult Decode(
        ReadOnlySpan<byte> code,
        ulong startAddress,
        int maxInstructions = 0)
    {
        if (code.IsEmpty)
        {
            return InstructionDecodeResult.Empty;
        }

        var instructions = ImmutableArray.CreateBuilder<DecodedInstruction>();
        var diagnostics = ImmutableArray.CreateBuilder<DecoderDiagnostic>();
        var offset = 0;

        while (offset < code.Length && (maxInstructions <= 0 || instructions.Count < maxInstructions))
        {
            var address = startAddress + (ulong)offset;
            var cur = new Cursor(code, offset);
            if (!TryDecodeOne(ref cur, address, out var insn))
            {
                var rawByte = code[offset];
                diagnostics.Add(new DecoderDiagnostic(
                    "X64DEC001",
                    DecoderDiagnosticSeverity.Warning,
                    $"无法解码 0x{address:X} 处的 x64 指令（首字节 0x{rawByte:X2}），按 .byte 跳过。",
                    address));
                instructions.Add(DecodedInstruction.Create(
                    address,
                    1,
                    ".byte",
                    [Operand.ImmediateValue(rawByte, $"0x{rawByte:x2}")],
                    code.Slice(offset, 1).ToArray(),
                    operandText: $"0x{rawByte:x2}"));
                offset++;
                continue;
            }

            instructions.Add(insn);
            offset = cur.Offset;
        }

        return new InstructionDecodeResult(instructions.ToImmutable(), diagnostics.ToImmutable());
    }

    private static bool TryDecodeOne(ref Cursor cur, ulong address, out DecodedInstruction instruction)
    {
        instruction = default!;
        var startOffset = cur.Offset;
        var p = default(PrefixState);

        // 1) Legacy prefixes + REX
        while (true)
        {
            if (!cur.TryReadByte(out var b))
            {
                return false;
            }

            switch (b)
            {
                case 0x66: p.Has66 = true; continue;
                case 0x67: p.Has67 = true; continue;
                case 0xF0: p.HasF0 = true; continue;
                case 0xF2: p.HasF2 = true; continue;
                case 0xF3: p.HasF3 = true; continue;
                case 0x26: p.SegmentOverride = "es"; continue;
                case 0x2E: p.SegmentOverride = "cs"; continue;
                case 0x36: p.SegmentOverride = "ss"; continue;
                case 0x3E: p.SegmentOverride = "ds"; continue;
                case 0x64: p.SegmentOverride = "fs"; continue;
                case 0x65: p.SegmentOverride = "gs"; continue;
                case >= 0x40 and <= 0x4F:
                    p.HasRex = true;
                    p.RexW = (b & 8) != 0;
                    p.RexR = (b & 4) != 0;
                    p.RexX = (b & 2) != 0;
                    p.RexB = (b & 1) != 0;
                    if (!cur.TryReadByte(out b))
                    {
                        return false;
                    }

                    // In 64-bit mode REX must immediately precede the opcode (or 0x0F escape)
                    return DispatchOpcode(ref cur, address, startOffset, p, b, out instruction);

                case 0xC5 when !p.HasRex:
                    if (!cur.TryReadByte(out var c5b1))
                    {
                        return false;
                    }

                    p.IsVex = true;
                    p.VexMap = 1;
                    p.RexR = (c5b1 & 0x80) == 0;
                    p.VexVvvv = (~c5b1 >> 3) & 0xF;
                    p.VexL = (c5b1 >> 2) & 1;
                    p.VexPp = c5b1 & 3;
                    if (!cur.TryReadByte(out var vexOp2))
                    {
                        return false;
                    }

                    return DispatchVex(ref cur, address, startOffset, p, vexOp2, out instruction);

                case 0xC4 when !p.HasRex:
                    if (!cur.TryReadByte(out var c4b1) || !cur.TryReadByte(out var c4b2))
                    {
                        return false;
                    }

                    p.IsVex = true;
                    p.RexR = (c4b1 & 0x80) == 0;
                    p.RexX = (c4b1 & 0x40) == 0;
                    p.RexB = (c4b1 & 0x20) == 0;
                    p.VexMap = c4b1 & 0x1F;
                    p.RexW = (c4b2 & 0x80) != 0;
                    p.VexVvvv = (~c4b2 >> 3) & 0xF;
                    p.VexL = (c4b2 >> 2) & 1;
                    p.VexPp = c4b2 & 3;
                    if (!cur.TryReadByte(out var vexOp3))
                    {
                        return false;
                    }

                    return DispatchVex(ref cur, address, startOffset, p, vexOp3, out instruction);

                default:
                    return DispatchOpcode(ref cur, address, startOffset, p, b, out instruction);
            }
        }
    }

    private static bool DispatchOpcode(
        ref Cursor cur,
        ulong address,
        int startOffset,
        PrefixState p,
        byte op,
        out DecodedInstruction instruction)
    {
        if (op == 0x0F)
        {
            if (!cur.TryReadByte(out var op2))
            {
                instruction = default!;
                return false;
            }

            if (op2 == 0x38)
            {
                instruction = default!;
                return cur.TryReadByte(out var op3) && Decode0F38(ref cur, address, startOffset, p, op3, out instruction);
            }

            if (op2 == 0x3A)
            {
                instruction = default!;
                return cur.TryReadByte(out var op3) && Decode0F3A(ref cur, address, startOffset, p, op3, out instruction);
            }

            return Decode0F(ref cur, address, startOffset, p, op2, out instruction);
        }

        return DecodeOneByte(ref cur, address, startOffset, p, op, out instruction);
    }

    private readonly record struct ModRmDecoded(
        int Mod,
        int Reg,
        int Rm,
        bool IsRegister,
        Register? RmRegister,
        MemoryOperand? Memory,
        string? MemoryPrefix,
        bool IsRipRelative,
        long RipDisp32);

    private static bool TryDecodeModRm(
        ref Cursor cur,
        PrefixState p,
        int regOrMemWidthBits,
        bool rmIsVector,
        out ModRmDecoded decoded)
    {
        decoded = default;
        if (!cur.TryReadByte(out var modrm))
        {
            return false;
        }

        var mod = (modrm >> 6) & 3;
        var reg = ((modrm >> 3) & 7) | (p.RexR ? 8 : 0);
        var rm = (modrm & 7) | (p.RexB ? 8 : 0);
        if (mod == 3)
        {
            var regObj = rmIsVector
                ? (regOrMemWidthBits >= 256 ? X64RegisterModel.Ymm(rm) : X64RegisterModel.Xmm(rm, regOrMemWidthBits))
                : X64RegisterModel.Gpr(rm, regOrMemWidthBits, p.HasRex);
            decoded = new ModRmDecoded(mod, reg, rm, true, regObj, null, null, false, 0);
            return true;
        }

        var addrWidth = p.AddressWidth;
        Register? baseReg = null;
        Register? indexReg = null;
        int shift = 0;
        long disp = 0;
        bool isRip = false;

        if ((modrm & 7) == 4)
        {
            if (!cur.TryReadByte(out var sib))
            {
                return false;
            }

            shift = (sib >> 6) & 3;
            var idxNum = ((sib >> 3) & 7) | (p.RexX ? 8 : 0);
            if (idxNum != 4)
            {
                indexReg = X64RegisterModel.Gpr(idxNum, addrWidth, hasRex: true);
            }

            var baseNum = (sib & 7) | (p.RexB ? 8 : 0);
            if (mod == 0 && (baseNum & 7) == 5)
            {
                if (!cur.TryReadInt32(out var disp32))
                {
                    return false;
                }

                disp = disp32;
            }
            else
            {
                baseReg = X64RegisterModel.Gpr(baseNum, addrWidth, hasRex: true);
            }
        }
        else if (mod == 0 && (modrm & 7) == 5)
        {
            if (!cur.TryReadInt32(out var disp32))
            {
                return false;
            }

            baseReg = X64RegisterModel.Rip;
            disp = disp32;
            isRip = true;
        }
        else
        {
            baseReg = X64RegisterModel.Gpr(rm, addrWidth, hasRex: true);
        }

        if (mod == 1)
        {
            if (!cur.TryReadSByte(out var d8))
            {
                return false;
            }

            disp = d8;
        }
        else if (mod == 2)
        {
            if (!cur.TryReadInt32(out var d32))
            {
                return false;
            }

            disp = d32;
        }

        var ptrPrefix = regOrMemWidthBits switch
        {
            8 => "byte ptr",
            16 => "word ptr",
            32 => "dword ptr",
            64 => "qword ptr",
            128 => "xmmword ptr",
            256 => "ymmword ptr",
            _ => "qword ptr"
        };
        var mem = new MemoryOperand(baseReg, indexReg, disp, shift);
        decoded = new ModRmDecoded(mod, reg, rm, false, null, mem, ptrPrefix, isRip, disp);
        return true;
    }

    private static Operand RmOperand(ModRmDecoded m, PrefixState p, ulong nextIp)
    {
        if (m.IsRegister)
        {
            return Operand.RegisterValue(m.RmRegister!);
        }

        var mem = m.Memory!;
        var sb = new System.Text.StringBuilder();
        sb.Append(m.MemoryPrefix).Append(' ');
        if (p.SegmentOverride is not null)
        {
            sb.Append(p.SegmentOverride).Append(':');
        }

        sb.Append('[');
        var hasTerm = false;
        if (mem.Base is not null)
        {
            sb.Append(mem.Base.Name);
            hasTerm = true;
        }

        if (mem.Index is not null)
        {
            if (hasTerm) sb.Append('+');
            sb.Append(mem.Index.Name);
            if (mem.Shift > 0)
            {
                sb.Append('*').Append(1 << mem.Shift);
            }

            hasTerm = true;
        }

        if (mem.Displacement != 0 || !hasTerm)
        {
            if (hasTerm)
            {
                sb.Append(mem.Displacement >= 0 ? "+" : "-");
                var abs = mem.Displacement >= 0 ? mem.Displacement : -mem.Displacement;
                sb.Append(abs <= 9 ? abs.ToString(CultureInfo.InvariantCulture) : $"0x{abs:x}");
            }
            else
            {
                sb.Append($"0x{mem.Displacement:x}");
            }
        }

        sb.Append(']');
        if (m.IsRipRelative)
        {
            var ea = unchecked((ulong)((long)nextIp + m.RipDisp32));
            sb.Append(CultureInfo.InvariantCulture, $" /* 0x{ea:x} */");
        }

        return Operand.MemoryValue(mem, sb.ToString());
    }

    private static DecodedInstruction BuildInsn(
        ulong address,
        int size,
        string mnemonic,
        ImmutableArray<Operand> operands,
        PrefixState p,
        ModRmDecoded? modrm = null,
        int? memSizeBytes = null,
        ConditionCode cond = ConditionCode.None,
        ulong? branchTarget = null,
        string? condAttr = null)
    {
        var fullMnem = p.HasF0 && !mnemonic.StartsWith("lock ", StringComparison.Ordinal)
            ? "lock " + mnemonic
            : mnemonic;
        var text = string.Join(", ", operands.Select(o => o.Text ?? string.Empty).Where(s => !string.IsNullOrEmpty(s)));
        ImmutableDictionary<string, string>? facts = null;
        if (memSizeBytes is { } ms)
        {
            facts = (facts ?? ImmutableDictionary<string, string>.Empty).SetItem("mem-size", ms.ToString(CultureInfo.InvariantCulture));
        }

        if (p.SegmentOverride is { } seg)
        {
            facts = (facts ?? ImmutableDictionary<string, string>.Empty).SetItem("segment", seg);
        }

        if (modrm is { IsRipRelative: true } m)
        {
            var ea = unchecked((ulong)((long)(address + (ulong)size) + m.RipDisp32));
            facts = (facts ?? ImmutableDictionary<string, string>.Empty).SetItem("rip-target", $"0x{ea:X}");
        }

        if (!string.IsNullOrEmpty(condAttr))
        {
            facts = (facts ?? ImmutableDictionary<string, string>.Empty).SetItem("condition", condAttr);
        }

        return new DecodedInstruction(
            0x583634u,
            address,
            size,
            [],
            fullMnem,
            operands,
            cond,
            branchTarget,
            OperandText: text)
        {
            Facts = facts
        };
    }

    private static string FormatImm(long val) =>
        val is >= -9 and <= 9 ? val.ToString(CultureInfo.InvariantCulture) : $"0x{val:x}";

    private static string FormatImmUnsigned(ulong val) =>
        val <= 9 ? val.ToString(CultureInfo.InvariantCulture) : $"0x{val:x}";

    private static readonly string[] AluNames = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
    private static readonly string[] Grp2Names = ["rol", "ror", "rcl", "rcr", "shl", "shr", "shl", "sar"];

    private static bool DecodeOneByte(
        ref Cursor cur,
        ulong address,
        int startOffset,
        PrefixState p,
        byte op,
        out DecodedInstruction insn)
    {
        insn = default!;
        var w = p.OperandWidth();
        var w64Default = p.OperandWidth(default64: true);

        // 00..3D: standard ALU (add, or, adc, sbb, and, sub, xor, cmp)
        if (op <= 0x3D && (op & 7) <= 5)
        {
            var aluOp = AluNames[(op >> 3) & 7];
            var mode = op & 7;
            if (mode is 4 or 5)
            {
                var immWidth = mode == 4 ? 8 : Math.Min(w, 32);
                var opWidth = mode == 4 ? 8 : w;
                if (!TryReadSignedImm(ref cur, immWidth, out var imm)) return false;
                var reg = X64RegisterModel.Gpr(0, opWidth, p.HasRex);
                var sz = cur.Offset - startOffset;
                insn = BuildInsn(address, sz, aluOp, [Operand.RegisterValue(reg), Operand.ImmediateValue(imm, FormatImm(imm))], p);
                return true;
            }

            var isByte = (mode & 1) == 0;
            var regFirst = (mode & 2) != 0;
            var opW = isByte ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz2 = cur.Offset - startOffset;
            var rOp = Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex));
            var rmOp = RmOperand(m, p, address + (ulong)sz2);
            insn = BuildInsn(address, sz2, aluOp, regFirst ? [rOp, rmOp] : [rmOp, rOp], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 50..5F: PUSH / POP r64/r16
        if (op is >= 0x50 and <= 0x5F)
        {
            var isPop = op >= 0x58;
            var regIdx = (op & 7) | (p.RexB ? 8 : 0);
            var regW = p.Has66 ? 16 : 64;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, isPop ? "pop" : "push",
                [Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, regW, hasRex: true))], p, memSizeBytes: regW / 8);
            return true;
        }

        // 63: MOVSXD r64/r32, r/m32
        if (op == 0x63)
        {
            if (!TryDecodeModRm(ref cur, p, 32, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var dst = Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w64Default, p.HasRex));
            var src = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, "movsxd", [dst, src], p, m, m.IsRegister ? null : 4);
            return true;
        }

        // 68 / 6A: PUSH imm32/imm16/imm8
        if (op is 0x68 or 0x6A)
        {
            if (!TryReadSignedImm(ref cur, op == 0x6A ? 8 : (p.Has66 ? 16 : 32), out var imm)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "push", [Operand.ImmediateValue(imm, FormatImm(imm))], p, memSizeBytes: p.Has66 ? 2 : 8);
            return true;
        }

        // 69 / 6B: IMUL r, r/m, imm32/imm8
        if (op is 0x69 or 0x6B)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            if (!TryReadSignedImm(ref cur, op == 0x6B ? 8 : Math.Min(w, 32), out var imm)) return false;
            var sz = cur.Offset - startOffset;
            var dst = Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex));
            var src = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, "imul", [dst, src, Operand.ImmediateValue(imm, FormatImm(imm))], p, m, m.IsRegister ? null : w / 8);
            return true;
        }

        // 70..7F: Jcc rel8
        if (op is >= 0x70 and <= 0x7F)
        {
            if (!cur.TryReadSByte(out var rel8)) return false;
            var sz = cur.Offset - startOffset;
            var target = unchecked((ulong)((long)(address + (ulong)sz) + rel8));
            var (cc, suffix, condAttr) = X64RegisterModel.MapCondition((byte)(op & 0xF));
            insn = BuildInsn(address, sz, "j" + suffix, [Operand.ImmediateValue((long)target, $"0x{target:x}")], p, cond: cc, branchTarget: target, condAttr: condAttr);
            return true;
        }

        // 80 / 81 / 83: Grp1 ALU r/m, imm
        if (op is 0x80 or 0x81 or 0x83)
        {
            var opW = op == 0x80 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var immW = op is 0x80 or 0x83 ? 8 : Math.Min(w, 32);
            if (!TryReadSignedImm(ref cur, immW, out var imm)) return false;
            var sz = cur.Offset - startOffset;
            var alu = AluNames[m.Reg & 7];
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, alu, [rmOp, Operand.ImmediateValue(imm, FormatImm(imm))], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 84 / 85: TEST r/m, r
        if (op is 0x84 or 0x85)
        {
            var opW = op == 0x84 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "test",
                [RmOperand(m, p, address + (ulong)sz), Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex))],
                p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 86 / 87: XCHG
        if (op is 0x86 or 0x87)
        {
            var opW = op == 0x86 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "xchg",
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 88..8B: MOV
        if (op is >= 0x88 and <= 0x8B)
        {
            var isByte = (op & 1) == 0;
            var regFirst = (op & 2) != 0;
            var opW = isByte ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var rOp = Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, "mov", regFirst ? [rOp, rmOp] : [rmOp, rOp], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 8D: LEA
        if (op == 0x8D)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m) || m.IsRegister) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "lea",
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m);
            return true;
        }

        // 8F /0: POP r/m64
        if (op == 0x8F)
        {
            var regW = p.Has66 ? 16 : 64;
            if (!TryDecodeModRm(ref cur, p, regW, false, out var m) || (m.Reg & 7) != 0) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "pop", [RmOperand(m, p, address + (ulong)sz)], p, m, m.IsRegister ? null : regW / 8);
            return true;
        }

        // 90..97: NOP / PAUSE / XCHG rax, r
        if (op is >= 0x90 and <= 0x97)
        {
            var regIdx = (op & 7) | (p.RexB ? 8 : 0);
            var sz = cur.Offset - startOffset;
            if (regIdx == 0)
            {
                insn = BuildInsn(address, sz, p.HasF3 ? "pause" : "nop", [], p);
                return true;
            }

            insn = BuildInsn(address, sz, "xchg",
                [Operand.RegisterValue(X64RegisterModel.Gpr(0, w, p.HasRex)), Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, w, hasRex: true))], p);
            return true;
        }

        // 98 / 99: CBW/CWDE/CDQE & CWD/CDQ/CQO
        if (op == 0x98)
        {
            var mnem = p.RexW ? "cdqe" : (p.Has66 ? "cbw" : "cwde");
            insn = BuildInsn(address, cur.Offset - startOffset, mnem, [], p);
            return true;
        }

        if (op == 0x99)
        {
            var mnem = p.RexW ? "cqo" : (p.Has66 ? "cwd" : "cdq");
            insn = BuildInsn(address, cur.Offset - startOffset, mnem, [], p);
            return true;
        }

        // A8 / A9: TEST al/rax, imm
        if (op is 0xA8 or 0xA9)
        {
            var opW = op == 0xA8 ? 8 : w;
            var immW = op == 0xA8 ? 8 : Math.Min(w, 32);
            if (!TryReadSignedImm(ref cur, immW, out var imm)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "test",
                [Operand.RegisterValue(X64RegisterModel.Gpr(0, opW, p.HasRex)), Operand.ImmediateValue(imm, FormatImm(imm))], p);
            return true;
        }

        // B0..BF: MOV r, imm (including B8+REX.W movabs r64, imm64)
        if (op is >= 0xB0 and <= 0xBF)
        {
            var isByte = op < 0xB8;
            var regIdx = (op & 7) | (p.RexB ? 8 : 0);
            if (isByte)
            {
                if (!cur.TryReadByte(out var imm8)) return false;
                var sz = cur.Offset - startOffset;
                insn = BuildInsn(address, sz, "mov",
                    [Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, 8, p.HasRex)), Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8))], p);
                return true;
            }

            if (p.RexW)
            {
                if (!cur.TryReadUInt64(out var imm64)) return false;
                var sz = cur.Offset - startOffset;
                insn = BuildInsn(address, sz, "movabs",
                    [Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, 64, true)), Operand.ImmediateValue(unchecked((long)imm64), FormatImmUnsigned(imm64))], p);
                return true;
            }

            if (p.Has66)
            {
                if (!cur.TryReadUInt16(out var imm16)) return false;
                var sz = cur.Offset - startOffset;
                insn = BuildInsn(address, sz, "mov",
                    [Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, 16, p.HasRex)), Operand.ImmediateValue(imm16, FormatImmUnsigned(imm16))], p);
                return true;
            }

            if (!cur.TryReadInt32(out var imm32)) return false;
            var sz32 = cur.Offset - startOffset;
            insn = BuildInsn(address, sz32, "mov",
                [Operand.RegisterValue(X64RegisterModel.Gpr(regIdx, 32, p.HasRex)), Operand.ImmediateValue((uint)imm32, FormatImmUnsigned((uint)imm32))], p);
            return true;
        }

        // C0 / C1 / D0..D3: Grp2 shifts
        if (op is 0xC0 or 0xC1 or >= 0xD0 and <= 0xD3)
        {
            var opW = (op & 1) == 0 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            Operand shiftOp;
            if (op is 0xC0 or 0xC1)
            {
                if (!cur.TryReadByte(out var imm8)) return false;
                shiftOp = Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8));
            }
            else if (op is 0xD0 or 0xD1)
            {
                shiftOp = Operand.ImmediateValue(1, "1");
            }
            else
            {
                shiftOp = Operand.RegisterValue(X64RegisterModel.Gpr(1, 8, hasRex: false)); // cl
            }

            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, Grp2Names[m.Reg & 7],
                [RmOperand(m, p, address + (ulong)sz), shiftOp], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // C2 / C3: RET
        if (op == 0xC3)
        {
            insn = BuildInsn(address, cur.Offset - startOffset, "ret", [], p);
            return true;
        }

        if (op == 0xC2)
        {
            if (!cur.TryReadUInt16(out var imm16)) return false;
            insn = BuildInsn(address, cur.Offset - startOffset, "ret", [Operand.ImmediateValue(imm16, FormatImmUnsigned(imm16))], p);
            return true;
        }

        // C6 / C7: MOV r/m, imm
        if (op is 0xC6 or 0xC7)
        {
            var opW = op == 0xC6 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m) || (m.Reg & 7) != 0) return false;
            var immW = op == 0xC6 ? 8 : Math.Min(w, 32);
            if (!TryReadSignedImm(ref cur, immW, out var imm)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "mov", [RmOperand(m, p, address + (ulong)sz), Operand.ImmediateValue(imm, FormatImm(imm))], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // C9: LEAVE
        if (op == 0xC9)
        {
            insn = BuildInsn(address, cur.Offset - startOffset, "leave", [], p);
            return true;
        }

        // CC / CD: INT3 / INT
        if (op == 0xCC)
        {
            insn = BuildInsn(address, cur.Offset - startOffset, "int3", [], p);
            return true;
        }

        if (op == 0xCD)
        {
            if (!cur.TryReadByte(out var vec)) return false;
            insn = BuildInsn(address, cur.Offset - startOffset, "int", [Operand.ImmediateValue(vec, FormatImmUnsigned(vec))], p);
            return true;
        }

        // E8 / E9 / EB: CALL rel32, JMP rel32, JMP rel8
        if (op is 0xE8 or 0xE9 or 0xEB)
        {
            long rel;
            if (op == 0xEB)
            {
                if (!cur.TryReadSByte(out var r8)) return false;
                rel = r8;
            }
            else
            {
                if (!cur.TryReadInt32(out var r32)) return false;
                rel = r32;
            }

            var sz = cur.Offset - startOffset;
            var target = unchecked((ulong)((long)(address + (ulong)sz) + rel));
            insn = BuildInsn(address, sz, op == 0xE8 ? "call" : "jmp", [Operand.ImmediateValue((long)target, $"0x{target:x}")], p, branchTarget: target);
            return true;
        }

        // F4: HLT
        if (op == 0xF4)
        {
            insn = BuildInsn(address, cur.Offset - startOffset, "hlt", [], p);
            return true;
        }

        // F6 / F7: Grp3 test/not/neg/mul/imul/div/idiv
        if (op is 0xF6 or 0xF7)
        {
            var opW = op == 0xF6 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var subOp = m.Reg & 7;
            if (subOp is 0 or 1)
            {
                var immW = op == 0xF6 ? 8 : Math.Min(w, 32);
                if (!TryReadSignedImm(ref cur, immW, out var imm)) return false;
                var sz = cur.Offset - startOffset;
                insn = BuildInsn(address, sz, "test", [RmOperand(m, p, address + (ulong)sz), Operand.ImmediateValue(imm, FormatImm(imm))], p, m, m.IsRegister ? null : opW / 8);
                return true;
            }

            var mnem = subOp switch
            {
                2 => "not",
                3 => "neg",
                4 => "mul",
                5 => "imul",
                6 => "div",
                _ => "idiv"
            };
            var sz2 = cur.Offset - startOffset;
            insn = BuildInsn(address, sz2, mnem, [RmOperand(m, p, address + (ulong)sz2)], p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // FE: Grp4 inc/dec r/m8
        if (op == 0xFE)
        {
            if (!TryDecodeModRm(ref cur, p, 8, false, out var m)) return false;
            var sub = m.Reg & 7;
            if (sub > 1) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, sub == 0 ? "inc" : "dec", [RmOperand(m, p, address + (ulong)sz)], p, m, m.IsRegister ? null : 1);
            return true;
        }

        // FF: Grp5 inc/dec/call/jmp/push
        if (op == 0xFF)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            var sub = m.Reg & 7;
            var sz = cur.Offset - startOffset;
            switch (sub)
            {
                case 0 or 1:
                    insn = BuildInsn(address, sz, sub == 0 ? "inc" : "dec", [RmOperand(m, p, address + (ulong)sz)], p, m, m.IsRegister ? null : w / 8);
                    return true;
                case 2 or 4 or 6:
                    var opW = sub == 6 && p.Has66 ? 16 : 64;
                    var ptrPrefix = opW == 16 ? "word ptr" : "qword ptr";
                    var mSized = m.IsRegister
                        ? m with { RmRegister = X64RegisterModel.Gpr(m.Rm, opW, opW == 64 || p.HasRex) }
                        : m with { MemoryPrefix = ptrPrefix };
                    var mnem = sub == 2 ? "call" : (sub == 4 ? "jmp" : "push");
                    insn = BuildInsn(address, sz, mnem, [RmOperand(mSized, p, address + (ulong)sz)], p, mSized, mSized.IsRegister ? null : opW / 8);
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool Decode0F(
        ref Cursor cur,
        ulong address,
        int startOffset,
        PrefixState p,
        byte op,
        out DecodedInstruction insn)
    {
        insn = default!;
        var w = p.OperandWidth();

        // 0F 0B: UD2
        if (op == 0x0B)
        {
            insn = BuildInsn(address, cur.Offset - startOffset, "ud2", [], p);
            return true;
        }

        // 0F 1E FA (under F3): ENDBR64; 0F 1F /0: multi-byte NOP
        if (op == 0x1E)
        {
            if (!TryDecodeModRm(ref cur, p, 32, false, out var m)) return false;
            var mnem = p.HasF3 && m.IsRegister && m.Reg == 7 && m.Rm == 2 ? "endbr64" : "nop";
            insn = BuildInsn(address, cur.Offset - startOffset, mnem, [], p);
            return true;
        }

        if (op == 0x1F)
        {
            if (!TryDecodeModRm(ref cur, p, 32, false, out _)) return false;
            insn = BuildInsn(address, cur.Offset - startOffset, "nop", [], p);
            return true;
        }

        // 0F 10 / 0F 11: MOVSS / MOVSD / MOVUPS / MOVUPD
        if (op is 0x10 or 0x11)
        {
            var mnem = p.HasF3 ? "movss" : (p.HasF2 ? "movsd" : (p.Has66 ? "movupd" : "movups"));
            var memW = p.HasF3 ? 32 : (p.HasF2 ? 64 : 128);
            if (!TryDecodeModRm(ref cur, p, memW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var xmmOp = Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, memW));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, mnem, op == 0x10 ? [xmmOp, rmOp] : [rmOp, xmmOp], p, m, m.IsRegister ? null : memW / 8);
            return true;
        }

        // 0F 28 / 0F 29: MOVAPS / MOVAPD
        if (op is 0x28 or 0x29)
        {
            if (!TryDecodeModRm(ref cur, p, 128, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var xmmOp = Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, p.Has66 ? "movapd" : "movaps", op == 0x28 ? [xmmOp, rmOp] : [rmOp, xmmOp], p, m, m.IsRegister ? null : 16);
            return true;
        }

        // 0F 2A: CVTSI2SS / CVTSI2SD
        if (op == 0x2A)
        {
            var intW = p.RexW ? 64 : 32;
            var fpW = p.HasF2 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, intW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, p.HasF2 ? "cvtsi2sd" : "cvtsi2ss",
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : intW / 8);
            return true;
        }

        // 0F 2C / 0F 2D: CVTTSS2SI / CVTTSD2SI / CVTSS2SI / CVTSD2SI
        if (op is 0x2C or 0x2D)
        {
            var intW = p.RexW ? 64 : 32;
            var fpW = p.HasF2 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = (op == 0x2C, p.HasF2) switch
            {
                (true, true) => "cvttsd2si",
                (true, false) => "cvttss2si",
                (false, true) => "cvtsd2si",
                (false, false) => "cvtss2si"
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, intW, true)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        // 0F 2E / 0F 2F: UCOMISS / UCOMISD / COMISS / COMISD
        if (op is 0x2E or 0x2F)
        {
            var fpW = p.Has66 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = (op == 0x2E, p.Has66) switch
            {
                (true, true) => "ucomisd",
                (true, false) => "ucomiss",
                (false, true) => "comisd",
                (false, false) => "comiss"
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        // 0F 40..4F: CMOVcc
        if (op is >= 0x40 and <= 0x4F)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var (cc, suffix, condAttr) = X64RegisterModel.MapCondition((byte)(op & 0xF));
            insn = BuildInsn(address, sz, "cmov" + suffix,
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : w / 8, cond: cc, condAttr: condAttr);
            return true;
        }

        // 0F 51..5F: scalar/packed SSE float ops
        if (op is 0x51 or 0x57 or 0x58 or 0x59 or 0x5A or 0x5C or 0x5D or 0x5E or 0x5F)
        {
            var isScalar = p.HasF3 || p.HasF2;
            var fpW = p.HasF2 || (!p.HasF3 && p.Has66) ? 64 : 32;
            var rmW = op == 0x5A && !isScalar && !p.Has66 ? 64 : (isScalar ? fpW : 128);
            var dstW = op == 0x5A ? (p.HasF2 ? 32 : (p.HasF3 ? 64 : 128)) : rmW;
            if (!TryDecodeModRm(ref cur, p, rmW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var suffix = p.HasF3 ? "ss" : (p.HasF2 ? "sd" : (p.Has66 ? "pd" : "ps"));
            var mnem = op switch
            {
                0x51 => "sqrt" + suffix,
                0x57 => p.Has66 ? "xorpd" : "xorps",
                0x58 => "add" + suffix,
                0x59 => "mul" + suffix,
                0x5A => p.HasF2 ? "cvtsd2ss" : (p.HasF3 ? "cvtss2sd" : (p.Has66 ? "cvtpd2ps" : "cvtps2pd")),
                0x5C => "sub" + suffix,
                0x5D => "min" + suffix,
                0x5E => "div" + suffix,
                _ => "max" + suffix
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, dstW)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : rmW / 8);
            return true;
        }

        // 0F 6E / 0F 7E: MOVD / MOVQ
        if (op is 0x6E or 0x7E)
        {
            var isQ = p.RexW || (op == 0x7E && p.HasF3);
            if (op == 0x7E && p.HasF3)
            {
                // MOVQ xmm1, xmm2/m64
                if (!TryDecodeModRm(ref cur, p, 64, true, out var mq)) return false;
                var szq = cur.Offset - startOffset;
                insn = BuildInsn(address, szq, "movq",
                    [Operand.RegisterValue(X64RegisterModel.Xmm(mq.Reg, 64)), RmOperand(mq, p, address + (ulong)szq)],
                    p, mq, mq.IsRegister ? null : 8);
                return true;
            }

            var intW = p.RexW ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, intW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var xmmOp = Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, isQ ? 64 : 32));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, p.RexW ? "movq" : "movd",
                op == 0x6E ? [xmmOp, rmOp] : [rmOp, xmmOp], p, m, m.IsRegister ? null : intW / 8);
            return true;
        }

        // 0F 80..8F: Jcc rel32
        if (op is >= 0x80 and <= 0x8F)
        {
            if (!cur.TryReadInt32(out var rel32)) return false;
            var sz = cur.Offset - startOffset;
            var target = unchecked((ulong)((long)(address + (ulong)sz) + rel32));
            var (cc, suffix, condAttr) = X64RegisterModel.MapCondition((byte)(op & 0xF));
            insn = BuildInsn(address, sz, "j" + suffix, [Operand.ImmediateValue((long)target, $"0x{target:x}")], p, cond: cc, branchTarget: target, condAttr: condAttr);
            return true;
        }

        // 0F 90..9F: SETcc r/m8
        if (op is >= 0x90 and <= 0x9F)
        {
            if (!TryDecodeModRm(ref cur, p, 8, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var (cc, suffix, condAttr) = X64RegisterModel.MapCondition((byte)(op & 0xF));
            insn = BuildInsn(address, sz, "set" + suffix, [RmOperand(m, p, address + (ulong)sz)], p, m, m.IsRegister ? null : 1, cond: cc, condAttr: condAttr);
            return true;
        }

        // 0F AF: IMUL r, r/m
        if (op == 0xAF)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "imul",
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : w / 8);
            return true;
        }

        // 0F AE: LFENCE / MFENCE / SFENCE
        if (op == 0xAE)
        {
            if (!TryDecodeModRm(ref cur, p, 32, false, out var m) || !m.IsRegister) return false;
            var mnem = (m.Reg & 7) switch { 5 => "lfence", 6 => "mfence", 7 => "sfence", _ => null };
            if (mnem is null) return false;
            insn = BuildInsn(address, cur.Offset - startOffset, mnem, [], p);
            return true;
        }

        // 0F B0 / B1: CMPXCHG
        if (op is 0xB0 or 0xB1)
        {
            var opW = op == 0xB0 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "cmpxchg",
                [RmOperand(m, p, address + (ulong)sz), Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex))],
                p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 0F B6 / B7 / BE / BF: MOVZX / MOVSX
        if (op is 0xB6 or 0xB7 or 0xBE or 0xBF)
        {
            var srcW = op is 0xB6 or 0xBE ? 8 : 16;
            var isSigned = op is 0xBE or 0xBF;
            if (!TryDecodeModRm(ref cur, p, srcW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, isSigned ? "movsx" : "movzx",
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : srcW / 8);
            return true;
        }

        // 0F A3 / AB / B3 / BB: BT / BTS / BTR / BTC; 0F BA: Grp8 bt* imm8
        if (op is 0xA3 or 0xAB or 0xB3 or 0xBB)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = op switch { 0xA3 => "bt", 0xAB => "bts", 0xB3 => "btr", _ => "btc" };
            insn = BuildInsn(address, sz, mnem,
                [RmOperand(m, p, address + (ulong)sz), Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex))],
                p, m, m.IsRegister ? null : w / 8);
            return true;
        }

        if (op == 0xBA)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            if (!cur.TryReadByte(out var imm8)) return false;
            var mnem = (m.Reg & 7) switch { 4 => "bt", 5 => "bts", 6 => "btr", 7 => "btc", _ => null };
            if (mnem is null) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, mnem,
                [RmOperand(m, p, address + (ulong)sz), Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8))],
                p, m, m.IsRegister ? null : w / 8);
            return true;
        }

        // 0F B8 (with F3): POPCNT; 0F BC / BD: BSF/TZCNT, BSR/LZCNT
        if (op is 0xB8 or 0xBC or 0xBD)
        {
            if (op == 0xB8 && !p.HasF3) return false;
            if (!TryDecodeModRm(ref cur, p, w, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = op switch
            {
                0xB8 => "popcnt",
                0xBC => p.HasF3 ? "tzcnt" : "bsf",
                _ => p.HasF3 ? "lzcnt" : "bsr"
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : w / 8);
            return true;
        }

        // 0F C0 / C1: XADD
        if (op is 0xC0 or 0xC1)
        {
            var opW = op == 0xC0 ? 8 : w;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, "xadd",
                [RmOperand(m, p, address + (ulong)sz), Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, opW, p.HasRex))],
                p, m, m.IsRegister ? null : opW / 8);
            return true;
        }

        // 0F C7 /1: CMPXCHG8B/16B
        if (op == 0xC7)
        {
            var opW = p.RexW ? 128 : 64;
            if (!TryDecodeModRm(ref cur, p, opW, false, out var m) || m.IsRegister || (m.Reg & 7) != 1) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, p.RexW ? "cmpxchg16b" : "cmpxchg8b", [RmOperand(m, p, address + (ulong)sz)], p, m, opW / 8);
            return true;
        }

        return false;
    }

    private static bool Decode0F38(ref Cursor cur, ulong address, int startOffset, PrefixState p, byte op, out DecodedInstruction insn)
    {
        insn = default!;
        var w = p.OperandWidth();
        if (op is 0xF0 or 0xF1)
        {
            if (!TryDecodeModRm(ref cur, p, w, false, out var m) || m.IsRegister) return false;
            var sz = cur.Offset - startOffset;
            var rOp = Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, w, p.HasRex));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            insn = BuildInsn(address, sz, "movbe", op == 0xF0 ? [rOp, rmOp] : [rmOp, rOp], p, m, w / 8);
            return true;
        }

        return false;
    }

    private static bool Decode0F3A(ref Cursor cur, ulong address, int startOffset, PrefixState p, byte op, out DecodedInstruction insn)
    {
        insn = default!;
        if (op is 0x0A or 0x0B)
        {
            var fpW = op == 0x0B ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m) || !cur.TryReadByte(out var imm8)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, op == 0x0B ? "roundsd" : "roundss",
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), RmOperand(m, p, address + (ulong)sz), Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8))],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        if (op is 0x14 or 0x15 or 0x16)
        {
            var elemW = op == 0x14 ? 8 : (op == 0x15 ? 16 : (p.RexW ? 64 : 32));
            if (!TryDecodeModRm(ref cur, p, elemW, false, out var m) || !cur.TryReadByte(out var imm8)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = op == 0x14 ? "pextrb" : (op == 0x15 ? "pextrw" : (p.RexW ? "pextrq" : "pextrd"));
            insn = BuildInsn(address, sz, mnem,
                [RmOperand(m, p, address + (ulong)sz), Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg)), Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8))],
                p, m, m.IsRegister ? null : elemW / 8);
            return true;
        }

        if (op is 0x20 or 0x22)
        {
            var elemW = op == 0x20 ? 8 : (p.RexW ? 64 : 32);
            if (!TryDecodeModRm(ref cur, p, elemW, false, out var m) || !cur.TryReadByte(out var imm8)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = op == 0x20 ? "pinsrb" : (p.RexW ? "pinsrq" : "pinsrd");
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg)), RmOperand(m, p, address + (ulong)sz), Operand.ImmediateValue(imm8, FormatImmUnsigned(imm8))],
                p, m, m.IsRegister ? null : elemW / 8);
            return true;
        }

        return false;
    }

    private static bool DispatchVex(ref Cursor cur, ulong address, int startOffset, PrefixState p, byte op, out DecodedInstruction insn)
    {
        insn = default!;
        if (p.VexMap != 1)
        {
            return false;
        }

        var vvvv = X64RegisterModel.Xmm(p.VexVvvv);
        if (op is 0x10 or 0x11 && p.VexPp is 2 or 3)
        {
            var isSd = p.VexPp == 3;
            var fpW = isSd ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = isSd ? "vmovsd" : "vmovss";
            var xmmReg = Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW));
            var rmOp = RmOperand(m, p, address + (ulong)sz);
            var vvvvOp = Operand.RegisterValue(X64RegisterModel.Xmm(p.VexVvvv, fpW));
            ImmutableArray<Operand> ops = m.IsRegister
                ? (op == 0x10 ? [xmmReg, vvvvOp, rmOp] : [rmOp, vvvvOp, xmmReg])
                : (op == 0x10 ? [xmmReg, rmOp] : [rmOp, xmmReg]);
            insn = BuildInsn(address, sz, mnem, ops, p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        if (op is 0x58 or 0x59 or 0x5C or 0x5D or 0x5E or 0x5F or 0x57)
        {
            var isScalar = p.VexPp is 2 or 3;
            var fpW = p.VexPp is 3 or 1 ? 64 : 32;
            var rmW = isScalar ? fpW : (p.VexL == 1 ? 256 : 128);
            if (!TryDecodeModRm(ref cur, p, rmW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var suffix = p.VexPp switch { 2 => "ss", 3 => "sd", 1 => "pd", _ => "ps" };
            var mnem = op switch
            {
                0x57 => p.VexPp == 1 ? "vxorpd" : "vxorps",
                0x58 => "vadd" + suffix,
                0x59 => "vmul" + suffix,
                0x5C => "vsub" + suffix,
                0x5D => "vmin" + suffix,
                0x5E => "vdiv" + suffix,
                _ => "vmax" + suffix
            };
            insn = BuildInsn(address, sz, mnem,
                [
                    Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, rmW)),
                    Operand.RegisterValue(X64RegisterModel.Xmm(p.VexVvvv, rmW)),
                    RmOperand(m, p, address + (ulong)sz)
                ],
                p, m, m.IsRegister ? null : rmW / 8);
            return true;
        }

        if (op == 0x51 && p.VexPp is 2 or 3)
        {
            var fpW = p.VexPp == 3 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, p.VexPp == 3 ? "vsqrtsd" : "vsqrtss",
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), Operand.RegisterValue(vvvv), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        if (op == 0x5A && p.VexPp is 2 or 3)
        {
            var isSdToSs = p.VexPp == 3;
            var srcW = isSdToSs ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, srcW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, isSdToSs ? "vcvtsd2ss" : "vcvtss2sd",
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, isSdToSs ? 32 : 64)), Operand.RegisterValue(vvvv), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : srcW / 8);
            return true;
        }

        if (op is 0x2E or 0x2F && p.VexPp is 0 or 1)
        {
            var fpW = p.VexPp == 1 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = (op == 0x2E, p.VexPp == 1) switch
            {
                (true, true) => "vucomisd",
                (true, false) => "vucomiss",
                (false, true) => "vcomisd",
                (false, false) => "vcomiss"
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        if (op == 0x2A && p.VexPp is 2 or 3)
        {
            var intW = p.RexW ? 64 : 32;
            var fpW = p.VexPp == 3 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, intW, false, out var m)) return false;
            var sz = cur.Offset - startOffset;
            insn = BuildInsn(address, sz, p.VexPp == 3 ? "vcvtsi2sd" : "vcvtsi2ss",
                [Operand.RegisterValue(X64RegisterModel.Xmm(m.Reg, fpW)), Operand.RegisterValue(vvvv), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : intW / 8);
            return true;
        }

        if (op is 0x2C or 0x2D && p.VexPp is 2 or 3)
        {
            var intW = p.RexW ? 64 : 32;
            var fpW = p.VexPp == 3 ? 64 : 32;
            if (!TryDecodeModRm(ref cur, p, fpW, true, out var m)) return false;
            var sz = cur.Offset - startOffset;
            var mnem = (op == 0x2C, p.VexPp == 3) switch
            {
                (true, true) => "vcvttsd2si",
                (true, false) => "vcvttss2si",
                (false, true) => "vcvtsd2si",
                (false, false) => "vcvtss2si"
            };
            insn = BuildInsn(address, sz, mnem,
                [Operand.RegisterValue(X64RegisterModel.Gpr(m.Reg, intW, true)), RmOperand(m, p, address + (ulong)sz)],
                p, m, m.IsRegister ? null : fpW / 8);
            return true;
        }

        return false;
    }

    private static bool TryReadSignedImm(ref Cursor cur, int widthBits, out long value)
    {
        value = 0;
        switch (widthBits)
        {
            case 8:
                if (!cur.TryReadSByte(out var b)) return false;
                value = b;
                return true;
            case 16:
                if (!cur.TryReadInt16(out var s)) return false;
                value = s;
                return true;
            default:
                if (!cur.TryReadInt32(out var i)) return false;
                value = i;
                return true;
        }
    }
}
