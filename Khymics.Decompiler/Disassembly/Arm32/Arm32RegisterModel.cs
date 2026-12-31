using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static class Arm32RegisterModel
{
    public static readonly ImmutableArray<Register> CoreRegisters =
    [
        .. Enumerable.Range(0, 13)
            .Select(i => new Register($"r{i}", 32, RegisterClass.GeneralPurpose, i) { CanonicalNameOverride = $"r{i}" }),
        new Register("sp", 32, RegisterClass.StackPointer, 13) { CanonicalNameOverride = "sp" },
        new Register("lr", 32, RegisterClass.GeneralPurpose, 14) { CanonicalNameOverride = "lr" },
        new Register("pc", 32, RegisterClass.GeneralPurpose, 15) { CanonicalNameOverride = "pc" }
    ];

    public static readonly ImmutableArray<Register> SRegisters =
    [
        .. Enumerable.Range(0, 32)
            .Select(i => new Register($"s{i}", 32, RegisterClass.Vector, i) { CanonicalNameOverride = $"s{i}" })
    ];

    public static readonly ImmutableArray<Register> DRegisters =
    [
        .. Enumerable.Range(0, 32)
            .Select(i => new Register($"d{i}", 64, RegisterClass.Vector, i) { CanonicalNameOverride = $"d{i}" })
    ];

    public static readonly ImmutableArray<Register> QRegisters =
    [
        .. Enumerable.Range(0, 16)
            .Select(i => new Register($"q{i}", 128, RegisterClass.Vector, i) { CanonicalNameOverride = $"q{i}" })
    ];

    public static Register Sp => CoreRegisters[13];
    public static Register Lr => CoreRegisters[14];
    public static Register Pc => CoreRegisters[15];

    public static Register Cpsr { get; } =
        new("cpsr", 4, RegisterClass.Flags) { CanonicalNameOverride = "cpsr" };

    public static Register Fpscr { get; } =
        new("fpscr", 4, RegisterClass.Flags) { CanonicalNameOverride = "fpscr" };

    public static Register Gpr(int index) => CoreRegisters[index & 0xF];

    public static Register S(int index) => SRegisters[index & 0x1F];

    public static Register D(int index) => DRegisters[index & 0x1F];

    public static Register Q(int index) => QRegisters[index & 0xF];

    public static ConditionCode DecodeCondition(int cond) =>
        (cond & 0xF) switch
        {
            0 => ConditionCode.Eq,
            1 => ConditionCode.Ne,
            2 => ConditionCode.Cs,
            3 => ConditionCode.Cc,
            4 => ConditionCode.Mi,
            5 => ConditionCode.Pl,
            6 => ConditionCode.Vs,
            7 => ConditionCode.Vc,
            8 => ConditionCode.Hi,
            9 => ConditionCode.Ls,
            10 => ConditionCode.Ge,
            11 => ConditionCode.Lt,
            12 => ConditionCode.Gt,
            13 => ConditionCode.Le,
            14 => ConditionCode.Al,
            _ => ConditionCode.Nv
        };

    public static string ConditionSuffix(ConditionCode cond) =>
        cond switch
        {
            ConditionCode.Eq => "eq",
            ConditionCode.Ne => "ne",
            ConditionCode.Cs => "hs",
            ConditionCode.Cc => "lo",
            ConditionCode.Mi => "mi",
            ConditionCode.Pl => "pl",
            ConditionCode.Vs => "vs",
            ConditionCode.Vc => "vc",
            ConditionCode.Hi => "hi",
            ConditionCode.Ls => "ls",
            ConditionCode.Ge => "ge",
            ConditionCode.Lt => "lt",
            ConditionCode.Gt => "gt",
            ConditionCode.Le => "le",
            _ => string.Empty
        };

    public static string WithCondition(string mnemonicBase, ConditionCode cond)
    {
        if (cond is ConditionCode.None or ConditionCode.Al)
        {
            return mnemonicBase;
        }

        var suffix = ConditionSuffix(cond);
        return mnemonicBase.EndsWith(".w", StringComparison.Ordinal)
            ? $"{mnemonicBase[..^2]}.{suffix}.w"
            : $"{mnemonicBase}.{suffix}";
    }

    public static string FormatShiftSuffix(OperandShiftKind kind, int amount) =>
        kind switch
        {
            OperandShiftKind.Lsl when amount > 0 => $"lsl #{amount}",
            OperandShiftKind.Lsr => $"lsr #{(amount == 0 ? 32 : amount)}",
            OperandShiftKind.Asr => $"asr #{(amount == 0 ? 32 : amount)}",
            OperandShiftKind.Ror when amount > 0 => $"ror #{amount}",
            OperandShiftKind.Ror => "rrx",
            _ => string.Empty
        };

    public static OperandShiftKind DecodeShiftType(int type) =>
        (type & 3) switch
        {
            0 => OperandShiftKind.Lsl,
            1 => OperandShiftKind.Lsr,
            2 => OperandShiftKind.Asr,
            _ => OperandShiftKind.Ror
        };

    public static int NormalizeShiftAmount(OperandShiftKind kind, int imm5) =>
        kind is OperandShiftKind.Lsr or OperandShiftKind.Asr && imm5 == 0 ? 32 : imm5;

    public static uint SignExtend(uint value, int bits)
    {
        var shift = 32 - bits;
        return unchecked((uint)(((int)(value << shift)) >> shift));
    }

    public static long SignExtendSigned(uint value, int bits)
    {
        var shift = 32 - bits;
        return ((int)(value << shift)) >> shift;
    }

    public static uint ArmExpandImm(uint imm12)
    {
        var unrotated = imm12 & 0xFFu;
        var rotate = (int)((imm12 >> 8) & 0xFu) * 2;
        return rotate == 0 ? unrotated : (unrotated >> rotate) | (unrotated << (32 - rotate));
    }

    public static bool TryThumbExpandImm(uint i, uint imm3, uint imm8, out uint value)
    {
        var imm12 = (i << 11) | (imm3 << 8) | imm8;
        if ((imm12 & 0xC00u) == 0)
        {
            var ctrl = (imm12 >> 8) & 0x3u;
            var low = imm12 & 0xFFu;
            value = ctrl switch
            {
                0 => low,
                1 => (low << 16) | low,
                2 => (low << 24) | (low << 8),
                _ => (low << 24) | (low << 16) | (low << 8) | low
            };
            return true;
        }

        var unrotated = 0x80u | (imm12 & 0x7Fu);
        var rot = (int)((imm12 >> 7) & 0x1Fu);
        value = (unrotated >> rot) | (unrotated << (32 - rot));
        return true;
    }

    public static double VfpExpandImm(uint imm8, bool isDouble)
    {
        var sign = (imm8 >> 7) & 1u;
        var notB = (~(imm8 >> 6)) & 1u;
        var cdefgh = imm8 & 0x3Fu;
        if (isDouble)
        {
            var rep = (imm8 & 0x40u) != 0 ? 0xFFUL : 0x00UL;
            var bits = ((ulong)sign << 63)
                | ((ulong)notB << 62)
                | (rep << 54)
                | ((ulong)cdefgh << 48);
            return BitConverter.Int64BitsToDouble(unchecked((long)bits));
        }
        else
        {
            var rep = (imm8 & 0x40u) != 0 ? 0x1Fu : 0x00u;
            var bits = (sign << 31)
                | (notB << 30)
                | (rep << 25)
                | (cdefgh << 19);
            return BitConverter.UInt32BitsToSingle(bits);
        }
    }

    public static ulong VfpExpandImmBits(uint imm8, bool isDouble)
    {
        var sign = (imm8 >> 7) & 1u;
        var notB = (~(imm8 >> 6)) & 1u;
        var cdefgh = imm8 & 0x3Fu;
        if (isDouble)
        {
            var rep = (imm8 & 0x40u) != 0 ? 0xFFUL : 0x00UL;
            return ((ulong)sign << 63)
                | ((ulong)notB << 62)
                | (rep << 54)
                | ((ulong)cdefgh << 48);
        }
        else
        {
            var rep = (imm8 & 0x40u) != 0 ? 0x1Fu : 0x00u;
            return (sign << 31)
                | (notB << 30)
                | (rep << 25)
                | (cdefgh << 19);
        }
    }

    public static ImmutableArray<Register> DecodeRegisterList(uint mask16)
    {
        var list = ImmutableArray.CreateBuilder<Register>();
        for (var i = 0; i < 16; i++)
        {
            if ((mask16 & (1u << i)) != 0)
            {
                list.Add(Gpr(i));
            }
        }

        return list.ToImmutable();
    }

    public static string FormatRegisterList(ImmutableArray<Register> registers) =>
        "{" + string.Join(", ", registers.Select(r => r.Name)) + "}";
}
