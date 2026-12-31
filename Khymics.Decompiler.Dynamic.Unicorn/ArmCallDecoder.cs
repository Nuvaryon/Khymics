using System.Buffers.Binary;
using System.Runtime.InteropServices;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal readonly record struct DecodedFlow(
    bool IsCall,
    bool IsReturn,
    bool IsTailBranch,
    CallKind Kind,
    ulong Target);

internal static class ArmCallDecoder
{
    public static DecodedFlow Decode(
        SafeUnicornHandle engine,
        ProbeRequest request,
        ulong address,
        uint size)
    {
        var readLength = request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => 4,
            TargetArchitecture.Arm32 => request.Arm32Thumb ? Math.Clamp((int)size, 2, 4) : 4,
            TargetArchitecture.X64 => Math.Clamp((int)size, 1, 15),
            _ => 4
        };
        Span<byte> buffer = stackalloc byte[16];
        if (UnicornNative.MemoryReadRef(
                engine,
                address,
                ref MemoryMarshal.GetReference(buffer),
                (nuint)readLength) != UcError.Ok)
        {
            return default;
        }

        var bytes = buffer[..readLength];
        return request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => DecodeArm64Bytes(
                address,
                bytes,
                reg => ReadRegister(engine, reg)),
            TargetArchitecture.Arm32 when request.Arm32Thumb => DecodeThumbBytes(
                address,
                bytes,
                reg => ReadRegister(engine, reg)),
            TargetArchitecture.Arm32 => DecodeArmBytes(
                address,
                bytes,
                reg => ReadRegister(engine, reg),
                (addr, len) => ReadMemory(engine, addr, len)),
            TargetArchitecture.X64 => DecodeX64Bytes(
                address,
                bytes,
                reg => ReadRegister(engine, reg),
                (addr, len) => ReadMemory(engine, addr, len)),
            _ => default
        };
    }

    internal static DecodedFlow DecodeArm64Bytes(
        ulong address,
        ReadOnlySpan<byte> bytes,
        Func<int, ulong> readRegister)
    {
        if (bytes.Length < 4)
        {
            return default;
        }

        var instruction = BinaryPrimitives.ReadUInt32LittleEndian(bytes);
        // BL <imm26>
        if ((instruction & 0xfc00_0000) == 0x9400_0000)
        {
            var immediate = SignExtend(instruction & 0x03ff_ffff, 26) << 2;
            return new(true, false, false, CallKind.Direct, AddSigned(address, immediate));
        }

        // BLR Xn
        if ((instruction & 0xffff_fc1f) == 0xd63f_0000)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                true,
                false,
                false,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        // BLRAAZ Xn / BLRABZ Xn
        if ((instruction & 0xffff_f81f) == 0xd63f_081f)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                true,
                false,
                false,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        // BLRAA Xn, Xm / BLRAB Xn, Xm
        if ((instruction & 0xffff_f800) == 0xd73f_0800)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                true,
                false,
                false,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        // RET {Xn} / RETAA / RETAB
        if ((instruction & 0xffff_fc1f) == 0xd65f_0000
            || (instruction & 0xffff_fbff) == 0xd65f_0bff)
        {
            return new(false, true, false, default, 0);
        }

        // B <imm26> (tail branch)
        if ((instruction & 0xfc00_0000) == 0x1400_0000)
        {
            var immediate = SignExtend(instruction & 0x03ff_ffff, 26) << 2;
            return new(false, false, true, CallKind.Direct, AddSigned(address, immediate));
        }

        // BR Xn
        if ((instruction & 0xffff_fc1f) == 0xd61f_0000)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                false,
                false,
                true,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        // BRAAZ Xn / BRABZ Xn
        if ((instruction & 0xffff_f81f) == 0xd61f_081f)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                false,
                false,
                true,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        // BRAA Xn, Xm / BRAB Xn, Xm
        if ((instruction & 0xffff_f800) == 0xd71f_0800)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                false,
                false,
                true,
                CallKind.Indirect,
                readRegister(Arm64Register(register)));
        }

        return default;
    }

    internal static DecodedFlow DecodeArmBytes(
        ulong address,
        ReadOnlySpan<byte> bytes,
        Func<int, ulong> readRegister,
        Func<ulong, int, ulong?>? readMemory = null)
    {
        if (bytes.Length < 4)
        {
            return default;
        }

        var instruction = BinaryPrimitives.ReadUInt32LittleEndian(bytes);
        // BLX <imm24+H> (unconditional 0xF space)
        if ((instruction & 0xfe00_0000) == 0xfa00_0000)
        {
            uint encoded = ((instruction & 0x00ff_ffff) << 2)
                | ((instruction >> 23) & 2);
            return new(
                true,
                false,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 8), SignExtend(encoded, 26)));
        }

        var cond = (int)(instruction >> 28);
        if (cond == 15)
        {
            return default;
        }

        if (cond < 14 && !EvaluateArmCondition(cond, readRegister(UcRegister.ArmCpsr)))
        {
            return default;
        }

        // BL <imm24>
        if ((instruction & 0x0f00_0000) == 0x0b00_0000)
        {
            var immediate = SignExtend(instruction & 0x00ff_ffff, 24) << 2;
            return new(
                true,
                false,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 8), immediate));
        }

        // BLX Rm
        if ((instruction & 0x0fff_fff0) == 0x012f_ff30)
        {
            var register = (int)(instruction & 15);
            return new(
                true,
                false,
                false,
                CallKind.Indirect,
                readRegister(ArmRegister(register)));
        }

        // BX LR / LDMFD SP!, {..., PC} / LDR PC, [SP], #imm
        if ((instruction & 0x0fff_ffff) == 0x012f_ff1e
            || (instruction & 0x0fff_8000) == 0x08bd_8000
            || (instruction & 0x0fff_f000) == 0x049d_f000)
        {
            return new(false, true, false, default, 0);
        }

        // BX Rm (Rm != LR)
        if ((instruction & 0x0fff_fff0) == 0x012f_ff10)
        {
            var register = (int)(instruction & 15);
            return new(
                false,
                false,
                true,
                CallKind.Indirect,
                readRegister(ArmRegister(register)));
        }

        // B <imm24>
        if ((instruction & 0x0f00_0000) == 0x0a00_0000)
        {
            var immediate = SignExtend(instruction & 0x00ff_ffff, 24) << 2;
            return new(
                false,
                false,
                true,
                CallKind.Direct,
                AddSigned(checked(address + 8), immediate));
        }

        // LDR PC, [PC, #+-imm12] (ARM32 PLT stub)
        if ((instruction & 0x0f7f_f000) == 0x051f_f000)
        {
            var imm12 = instruction & 0x0fff;
            var add = (instruction & 0x0080_0000) != 0;
            var ea = add
                ? checked(address + 8 + imm12)
                : unchecked(address + 8 - imm12);
            var target = readMemory?.Invoke(ea, 4) ?? 0;
            return new(false, false, true, CallKind.Indirect, target);
        }

        return default;
    }

    internal static DecodedFlow DecodeThumbBytes(
        ulong address,
        ReadOnlySpan<byte> bytes,
        Func<int, ulong> readRegister)
    {
        if (bytes.Length < 2)
        {
            return default;
        }

        var first = BinaryPrimitives.ReadUInt16LittleEndian(bytes);
        // 16-bit BLX Rm
        if ((first & 0xff87) == 0x4780)
        {
            var register = (first >> 3) & 15;
            return new(
                true,
                false,
                false,
                CallKind.Indirect,
                readRegister(ArmRegister(register)));
        }

        // 16-bit BX Rm (LR -> return, else tail branch)
        if ((first & 0xff87) == 0x4700)
        {
            var register = (first >> 3) & 15;
            if (register == 14)
            {
                return new(false, true, false, default, 0);
            }

            return new(
                false,
                false,
                true,
                CallKind.Indirect,
                readRegister(ArmRegister(register)));
        }

        // 16-bit POP {..., PC}
        if ((first & 0xff00) == 0xbd00)
        {
            return new(false, true, false, default, 0);
        }

        // 16-bit B <imm11>
        if ((first & 0xf800) == 0xe000)
        {
            var immediate = SignExtend((uint)(first & 0x07ff), 11) << 1;
            return new(
                false,
                false,
                true,
                CallKind.Direct,
                AddSigned(checked(address + 4), immediate));
        }

        if (bytes.Length < 4)
        {
            return default;
        }

        var second = BinaryPrimitives.ReadUInt16LittleEndian(bytes[2..]);
        // Thumb-2 POP.W {..., PC} / LDR.W PC, [SP], #imm
        if ((first == 0xe8bd && (second & 0x8000) != 0)
            || (first == 0xf85d && (second & 0xf000) == 0xf000))
        {
            return new(false, true, false, default, 0);
        }

        // Thumb-2 BL <imm>
        if ((first & 0xf800) == 0xf000 && (second & 0xd000) == 0xd000)
        {
            var immediate = DecodeThumb32BranchImmediate(first, second, isBlx: false);
            return new(
                true,
                false,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 4), immediate));
        }

        // Thumb-2 BLX <imm>
        if ((first & 0xf800) == 0xf000 && (second & 0xd001) == 0xc000)
        {
            var immediate = DecodeThumb32BranchImmediate(first, second, isBlx: true);
            return new(
                true,
                false,
                false,
                CallKind.Direct,
                AddSigned((address + 4) & ~3UL, immediate));
        }

        // Thumb-2 B.W <imm>
        if ((first & 0xf800) == 0xf000 && (second & 0xd000) == 0x9000)
        {
            var immediate = DecodeThumb32BranchImmediate(first, second, isBlx: false);
            return new(
                false,
                false,
                true,
                CallKind.Direct,
                AddSigned(checked(address + 4), immediate));
        }

        return default;
    }

    internal static DecodedFlow DecodeX64Bytes(
        ulong address,
        ReadOnlySpan<byte> bytes,
        Func<int, ulong> readRegister,
        Func<ulong, int, ulong?>? readMemory = null)
    {
        if (bytes.Length == 0)
        {
            return default;
        }

        var pos = 0;
        while (pos < bytes.Length && IsX86LegacyPrefix(bytes[pos]))
        {
            pos++;
        }

        var rexX = false;
        var rexB = false;
        if (pos < bytes.Length && bytes[pos] is >= 0x40 and <= 0x4F)
        {
            var rex = bytes[pos++];
            rexX = (rex & 0x02) != 0;
            rexB = (rex & 0x01) != 0;
        }

        if (pos >= bytes.Length)
        {
            return default;
        }

        var opcode = bytes[pos++];
        // RET / RET imm16
        if (opcode is 0xC3 or 0xC2)
        {
            return new(false, true, false, default, 0);
        }

        // CALL rel32
        if (opcode == 0xE8)
        {
            if (pos + 4 > bytes.Length)
            {
                return default;
            }

            var rel32 = BinaryPrimitives.ReadInt32LittleEndian(bytes[pos..]);
            var nextRip = checked(address + (ulong)(pos + 4));
            return new(true, false, false, CallKind.Direct, AddSigned(nextRip, rel32));
        }

        // JMP rel32
        if (opcode == 0xE9)
        {
            if (pos + 4 > bytes.Length)
            {
                return default;
            }

            var rel32 = BinaryPrimitives.ReadInt32LittleEndian(bytes[pos..]);
            var nextRip = checked(address + (ulong)(pos + 4));
            return new(false, false, true, CallKind.Direct, AddSigned(nextRip, rel32));
        }

        // JMP rel8
        if (opcode == 0xEB)
        {
            if (pos + 1 > bytes.Length)
            {
                return default;
            }

            var rel8 = unchecked((sbyte)bytes[pos]);
            var nextRip = checked(address + (ulong)(pos + 1));
            return new(false, false, true, CallKind.Direct, AddSigned(nextRip, rel8));
        }

        // Group 5: FF /2 = CALL r/m64, FF /4 = JMP r/m64
        if (opcode == 0xFF && pos < bytes.Length)
        {
            var modrm = bytes[pos++];
            var mod = (modrm >> 6) & 3;
            var reg = (modrm >> 3) & 7;
            var rm = modrm & 7;
            if (reg is not (2 or 4))
            {
                return default;
            }

            var isCall = reg == 2;
            var isTail = reg == 4;
            if (mod == 3)
            {
                var regIndex = rm | (rexB ? 8 : 0);
                var target = readRegister(X64Register(regIndex));
                return new(isCall, false, isTail, CallKind.Indirect, target);
            }

            var hasSib = rm == 4;
            var hasBase = true;
            var hasIndex = false;
            var baseCode = rm | (rexB ? 8 : 0);
            var indexCode = 0;
            var scale = 1UL;
            var isRipRel = mod == 0 && rm == 5;
            var dispSize = mod switch
            {
                1 => 1,
                2 => 4,
                0 when rm == 5 => 4,
                _ => 0
            };

            if (hasSib)
            {
                if (pos >= bytes.Length)
                {
                    return default;
                }

                var sib = bytes[pos++];
                scale = 1UL << (sib >> 6);
                indexCode = ((sib >> 3) & 7) | (rexX ? 8 : 0);
                baseCode = (sib & 7) | (rexB ? 8 : 0);
                hasIndex = indexCode != 4;
                if (mod == 0 && (sib & 7) == 5)
                {
                    hasBase = false;
                    dispSize = 4;
                }
            }

            if (pos + dispSize > bytes.Length)
            {
                return default;
            }

            long disp = dispSize switch
            {
                1 => unchecked((sbyte)bytes[pos]),
                4 => BinaryPrimitives.ReadInt32LittleEndian(bytes[pos..]),
                _ => 0
            };
            pos += dispSize;
            var nextRip = checked(address + (ulong)pos);

            ulong ea;
            if (isRipRel)
            {
                ea = AddSigned(nextRip, disp);
            }
            else
            {
                ea = unchecked((ulong)disp);
                if (hasBase)
                {
                    ea = unchecked(ea + readRegister(X64Register(baseCode)));
                }

                if (hasIndex)
                {
                    ea = unchecked(ea + readRegister(X64Register(indexCode)) * scale);
                }
            }

            var memTarget = readMemory?.Invoke(ea, 8) ?? 0;
            return new(isCall, false, isTail, CallKind.Indirect, memTarget);
        }

        return default;
    }

    private static bool IsX86LegacyPrefix(byte value) =>
        value is 0x66 or 0x67 or 0xF0 or 0xF2 or 0xF3
            or 0x26 or 0x2E or 0x36 or 0x3E or 0x64 or 0x65;

    private static long DecodeThumb32BranchImmediate(ushort first, ushort second, bool isBlx)
    {
        var sign = (first >> 10) & 1;
        var j1 = (second >> 13) & 1;
        var j2 = (second >> 11) & 1;
        var i1 = (~(j1 ^ sign)) & 1;
        var i2 = (~(j2 ^ sign)) & 1;
        var lowBits = isBlx ? ((second & 0x07fe) << 1) : ((second & 0x07ff) << 1);
        uint encoded = (uint)((sign << 24)
            | (i1 << 23)
            | (i2 << 22)
            | ((first & 0x03ff) << 12)
            | lowBits);
        return SignExtend(encoded, 25);
    }

    private static bool EvaluateArmCondition(int cond, ulong cpsr)
    {
        var n = (cpsr & (1UL << 31)) != 0;
        var z = (cpsr & (1UL << 30)) != 0;
        var c = (cpsr & (1UL << 29)) != 0;
        var v = (cpsr & (1UL << 28)) != 0;
        return cond switch
        {
            0 => z,
            1 => !z,
            2 => c,
            3 => !c,
            4 => n,
            5 => !n,
            6 => v,
            7 => !v,
            8 => c && !z,
            9 => !c || z,
            10 => n == v,
            11 => n != v,
            12 => !z && n == v,
            13 => z || n != v,
            14 => true,
            _ => false
        };
    }

    private static int Arm64Register(int register) =>
        register switch
        {
            <= 28 => UcRegister.Arm64X0 + register,
            29 => UcRegister.Arm64X29,
            30 => UcRegister.Arm64X30,
            31 => UcRegister.Arm64Xzr,
            _ => throw new ArgumentOutOfRangeException(nameof(register))
        };

    private static int ArmRegister(int register) =>
        register switch
        {
            <= 12 => UcRegister.ArmR0 + register,
            13 => UcRegister.ArmSp,
            14 => UcRegister.ArmLr,
            15 => UcRegister.ArmPc,
            _ => throw new ArgumentOutOfRangeException(nameof(register))
        };

    private static int X64Register(int register) =>
        register switch
        {
            0 => UcRegister.X86Rax,
            1 => UcRegister.X86Rcx,
            2 => UcRegister.X86Rdx,
            3 => UcRegister.X86Rbx,
            4 => UcRegister.X86Rsp,
            5 => UcRegister.X86Rbp,
            6 => UcRegister.X86Rsi,
            7 => UcRegister.X86Rdi,
            >= 8 and <= 15 => UcRegister.X86R8 + (register - 8),
            _ => throw new ArgumentOutOfRangeException(nameof(register))
        };

    private static ulong ReadRegister(SafeUnicornHandle engine, int register)
    {
        UnicornNative.ThrowIfError(
            UnicornNative.RegisterRead(engine, register, out var value),
            "uc_reg_read");
        return value;
    }

    private static ulong? ReadMemory(SafeUnicornHandle engine, ulong address, int size)
    {
        if (size is not (4 or 8))
        {
            return null;
        }

        Span<byte> buf = stackalloc byte[8];
        if (UnicornNative.MemoryReadRef(engine, address, ref MemoryMarshal.GetReference(buf), (nuint)size)
            != UcError.Ok)
        {
            return null;
        }

        return size == 4
            ? BinaryPrimitives.ReadUInt32LittleEndian(buf)
            : BinaryPrimitives.ReadUInt64LittleEndian(buf);
    }

    private static long SignExtend(uint value, int bits)
    {
        var shift = 64 - bits;
        return unchecked((long)((long)value << shift) >> shift);
    }

    private static ulong AddSigned(ulong value, long offset) =>
        unchecked((ulong)(unchecked((long)value) + offset));
}
