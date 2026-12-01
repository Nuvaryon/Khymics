using System.Buffers.Binary;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal readonly record struct DecodedFlow(
    bool IsCall,
    bool IsReturn,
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
        var bytes = new byte[Math.Max(4, checked((int)size))];
        if (UnicornNative.MemoryRead(engine, address, bytes, checked((nuint)bytes.Length))
            != UcError.Ok)
        {
            return default;
        }

        return request.Abi.Architecture == TargetArchitecture.Arm64
            ? DecodeArm64(engine, address, bytes)
            : request.Arm32Thumb
                ? DecodeThumb(engine, address, bytes)
                : DecodeArm(engine, address, bytes);
    }

    private static DecodedFlow DecodeArm64(
        SafeUnicornHandle engine,
        ulong address,
        byte[] bytes)
    {
        var instruction = BinaryPrimitives.ReadUInt32LittleEndian(bytes);
        if ((instruction & 0xfc00_0000) == 0x9400_0000)
        {
            var immediate = SignExtend(instruction & 0x03ff_ffff, 26) << 2;
            return new(true, false, CallKind.Direct, AddSigned(address, immediate));
        }

        if ((instruction & 0xffff_fc1f) == 0xd63f_0000)
        {
            var register = (int)((instruction >> 5) & 31);
            return new(
                true,
                false,
                CallKind.Indirect,
                ReadRegister(engine, Arm64Register(register)));
        }

        if ((instruction & 0xffff_fc1f) == 0xd65f_0000)
        {
            return new(false, true, default, 0);
        }

        return default;
    }

    private static DecodedFlow DecodeArm(
        SafeUnicornHandle engine,
        ulong address,
        byte[] bytes)
    {
        var instruction = BinaryPrimitives.ReadUInt32LittleEndian(bytes);
        if ((instruction & 0x0f00_0000) == 0x0b00_0000)
        {
            var immediate = SignExtend(instruction & 0x00ff_ffff, 24) << 2;
            return new(
                true,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 8), immediate));
        }

        if ((instruction & 0xfe00_0000) == 0xfa00_0000)
        {
            uint encoded = ((instruction & 0x00ff_ffff) << 2)
                | ((instruction >> 23) & 2);
            return new(
                true,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 8), SignExtend(encoded, 26)));
        }

        if ((instruction & 0x0fff_fff0) == 0x012f_ff30)
        {
            var register = (int)(instruction & 15);
            return new(
                true,
                false,
                CallKind.Indirect,
                ReadRegister(engine, ArmRegister(register)));
        }

        if ((instruction & 0x0fff_ffff) == 0x012f_ff1e
            || (instruction & 0x0fff_8000) == 0x08bd_8000)
        {
            return new(false, true, default, 0);
        }

        return default;
    }

    private static DecodedFlow DecodeThumb(
        SafeUnicornHandle engine,
        ulong address,
        byte[] bytes)
    {
        var first = BinaryPrimitives.ReadUInt16LittleEndian(bytes);
        if ((first & 0xff87) == 0x4780)
        {
            var register = (first >> 3) & 15;
            return new(
                true,
                false,
                CallKind.Indirect,
                ReadRegister(engine, ArmRegister(register)));
        }

        if ((first & 0xff87) == 0x4700 && ((first >> 3) & 15) == 14
            || (first & 0xff00) == 0xbd00)
        {
            return new(false, true, default, 0);
        }

        var second = BinaryPrimitives.ReadUInt16LittleEndian(bytes.AsSpan(2));
        if ((first & 0xf800) == 0xf000 && (second & 0xd000) == 0xd000)
        {
            var sign = (first >> 10) & 1;
            var j1 = (second >> 13) & 1;
            var j2 = (second >> 11) & 1;
            var i1 = (~(j1 ^ sign)) & 1;
            var i2 = (~(j2 ^ sign)) & 1;
            uint encoded = (uint)((sign << 24)
                | (i1 << 23)
                | (i2 << 22)
                | ((first & 0x03ff) << 12)
                | ((second & 0x07ff) << 1));
            var immediate = SignExtend(encoded, 25);
            return new(
                true,
                false,
                CallKind.Direct,
                AddSigned(checked(address + 4), immediate));
        }

        return default;
    }

    private static int Arm64Register(int register) =>
        register switch
        {
            <= 28 => UcRegister.Arm64X0 + register,
            29 => UcRegister.Arm64X29,
            30 => UcRegister.Arm64X30,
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

    private static ulong ReadRegister(SafeUnicornHandle engine, int register)
    {
        UnicornNative.ThrowIfError(
            UnicornNative.RegisterRead(engine, register, out var value),
            "uc_reg_read");
        return value;
    }

    private static long SignExtend(uint value, int bits)
    {
        var shift = 64 - bits;
        return unchecked((long)((long)value << shift) >> shift);
    }

    private static ulong AddSigned(ulong value, long offset) =>
        unchecked((ulong)(unchecked((long)value) + offset));
}
