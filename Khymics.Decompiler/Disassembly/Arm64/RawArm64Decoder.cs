using System.Buffers.Binary;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

/// <summary><see cref="RawArm64Decoder.ClassifyControlFlow"/> 的结果。</summary>
internal enum RawControlFlow
{
    None,

    /// <summary><c>ret</c></summary>
    Return,

    /// <summary><c>br</c></summary>
    IndirectBranch,

    /// <summary><c>blr</c></summary>
    IndirectCall,

    /// <summary><c>bl</c></summary>
    Call,

    /// <summary><c>b</c></summary>
    Branch,

    /// <summary><c>b.cond</c> / <c>cbz</c> / <c>cbnz</c> / <c>tbz</c> / <c>tbnz</c></summary>
    ConditionalBranch,

    /// <summary><c>brk</c> / <c>udf</c></summary>
    Trap
}

public sealed class RawArm64Decoder : IInstructionDecoder
{
    public InstructionDecodeResult Decode(
        ReadOnlySpan<byte> code,
        ulong startAddress,
        int maxInstructions = 0)
    {
        if (maxInstructions < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maxInstructions));
        }

        var instructions = ImmutableArray.CreateBuilder<DecodedInstruction>();
        var diagnostics = ImmutableArray.CreateBuilder<DecoderDiagnostic>();
        var wordCount = code.Length / sizeof(uint);
        var decodeCount = maxInstructions == 0
            ? wordCount
            : Math.Min(wordCount, maxInstructions);

        for (var index = 0; index < decodeCount; index++)
        {
            var offset = index * sizeof(uint);
            var word = BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(offset, sizeof(uint)));
            var address = checked(startAddress + (ulong)offset);
            var instruction = DecodeWord(word, address);
            instructions.Add(instruction);

            if (instruction.Mnemonic == ".word")
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "ARM64RAW001",
                    DecoderDiagnosticSeverity.Warning,
                    $"无法识别 ARM64 指令字 0x{word:X8}，已保留为 .word。",
                    address));
            }
        }

        if (decodeCount == wordCount && code.Length % sizeof(uint) != 0)
        {
            diagnostics.Add(new DecoderDiagnostic(
                "ARM64RAW002",
                DecoderDiagnosticSeverity.Warning,
                $"末尾 {code.Length % sizeof(uint)} 字节不足一条 ARM64 指令。",
                checked(startAddress + (ulong)(wordCount * sizeof(uint)))));
        }

        return new InstructionDecodeResult(
            instructions.ToImmutable(),
            diagnostics.ToImmutable());
    }

    public static DecodedInstruction DecodeWord(uint word, ulong address)
    {
        var bytes = new byte[sizeof(uint)];
        BinaryPrimitives.WriteUInt32LittleEndian(bytes, word);

        if (word == 0xD503201F)
        {
            return Create(word, bytes, address, "nop");
        }

        if ((word & 0xFC000000) is 0x14000000 or 0x94000000)
        {
            var isCall = (word & 0x80000000) != 0;
            var offset = SignExtend((word & 0x03FFFFFFu) << 2, 28);
            if (UnderflowsUserSpace(address, offset))
            {
                return Create(word, bytes, address, ".word", [Operand.ImmediateValue(word, $"0x{word:X8}")]);
            }

            var target = AddSigned(address, offset);
            return CreateBranch(word, bytes, address, isCall ? "bl" : "b", target);
        }

        if ((word & 0xFF000000) == 0x54000000)
        {
            var offset = SignExtend(((word >> 5) & 0x7FFFFu) << 2, 21);
            if (UnderflowsUserSpace(address, offset))
            {
                return Create(word, bytes, address, ".word", [Operand.ImmediateValue(word, $"0x{word:X8}")]);
            }

            var target = AddSigned(address, offset);
            var condition = (ConditionCode)(word & 0xFu);
            var prefix = (word & 0x10u) != 0 ? "bc" : "b";
            return CreateBranch(word, bytes, address, $"{prefix}.{ConditionName(condition)}", target, condition);
        }

        if ((word & 0x7E000000) == 0x34000000)
        {
            var nonZero = (word & 0x01000000) != 0;
            var width = (word & 0x80000000) != 0 ? 64 : 32;
            var register = GeneralRegister((int)(word & 0x1F), width);
            var offset = SignExtend(((word >> 5) & 0x7FFFFu) << 2, 21);
            if (UnderflowsUserSpace(address, offset))
            {
                return Create(word, bytes, address, ".word", [Operand.ImmediateValue(word, $"0x{word:X8}")]);
            }

            var target = AddSigned(address, offset);
            return CreateBranch(
                word,
                bytes,
                address,
                nonZero ? "cbnz" : "cbz",
                target,
                operands: [Operand.RegisterValue(register)]);
        }

        if ((word & 0x7E000000) == 0x36000000)
        {
            var nonZero = (word & 0x01000000) != 0;
            var bit = (int)(((word >> 19) & 0x1F) | ((word >> 26) & 0x20));
            var register = GeneralRegister((int)(word & 0x1F), bit >= 32 ? 64 : 32);
            var offset = SignExtend(((word >> 5) & 0x3FFFu) << 2, 16);
            if (UnderflowsUserSpace(address, offset))
            {
                return Create(word, bytes, address, ".word", [Operand.ImmediateValue(word, $"0x{word:X8}")]);
            }

            var target = AddSigned(address, offset);
            return CreateBranch(
                word,
                bytes,
                address,
                nonZero ? "tbnz" : "tbz",
                target,
                operands:
                [
                    Operand.RegisterValue(register),
                    Operand.ImmediateValue(bit)
                ]);
        }

        const uint registerBranchMask = 0xFFFFFC1F;
        var registerNumber = (int)((word >> 5) & 0x1F);
        if ((word & registerBranchMask) == 0xD65F0000)
        {
            return Create(
                word,
                bytes,
                address,
                "ret",
                [Operand.RegisterValue(GeneralRegister(registerNumber, 64))]);
        }

        // ARMv8.3 PAC authenticated returns: retaa (0xD65F0BFF), retab (0xD65F0FFF)
        if (word is 0xD65F0BFFu or 0xD65F0FFFu)
        {
            return Create(
                word,
                bytes,
                address,
                word == 0xD65F0BFFu ? "retaa" : "retab",
                []);
        }

        if ((word & registerBranchMask) == 0xD61F0000)
        {
            return Create(
                word,
                bytes,
                address,
                "br",
                [Operand.RegisterValue(GeneralRegister(registerNumber, 64))]);
        }

        // ARMv8.3 PAC authenticated indirect branches: braaz/brabz/braa/brab
        if ((word & 0xFFFFFC1F) is 0xD61F081F or 0xD61F0C1F || (word & 0xFFFFFC00) is 0xD71F0800 or 0xD71F0C00)
        {
            var hasModifier = (word & 0x01000000) != 0;
            var pacMnemonic = !hasModifier
                ? ((word & 0x400) == 0 ? "braaz" : "brabz")
                : ((word & 0x400) == 0 ? "braa" : "brab");
            var pacOperands = hasModifier
                ? new[]
                {
                    Operand.RegisterValue(GeneralRegister(registerNumber, 64)),
                    Operand.RegisterValue(ModifierRegister((int)(word & 0x1F)))
                }
                : [Operand.RegisterValue(GeneralRegister(registerNumber, 64))];
            return Create(word, bytes, address, pacMnemonic, pacOperands);
        }

        if ((word & registerBranchMask) == 0xD63F0000)
        {
            return Create(
                word,
                bytes,
                address,
                "blr",
                [Operand.RegisterValue(GeneralRegister(registerNumber, 64))]);
        }

        // ARMv8.3 PAC authenticated indirect calls: blraaz/blrabz/blraa/blrab
        if ((word & 0xFFFFFC1F) is 0xD63F081F or 0xD63F0C1F || (word & 0xFFFFFC00) is 0xD73F0800 or 0xD73F0C00)
        {
            var hasModifier = (word & 0x01000000) != 0;
            var pacMnemonic = !hasModifier
                ? ((word & 0x400) == 0 ? "blraaz" : "blrabz")
                : ((word & 0x400) == 0 ? "blraa" : "blrab");
            var pacOperands = hasModifier
                ? new[]
                {
                    Operand.RegisterValue(GeneralRegister(registerNumber, 64)),
                    Operand.RegisterValue(ModifierRegister((int)(word & 0x1F)))
                }
                : [Operand.RegisterValue(GeneralRegister(registerNumber, 64))];
            return Create(word, bytes, address, pacMnemonic, pacOperands);
        }

        // Trap instructions: brk #imm16 (0xD4200000) / udf #imm16 (0x00000000..0x0000FFFF)
        if ((word & 0xFFE0001Fu) == 0xD4200000u)
        {
            return Create(word, bytes, address, "brk", [Operand.ImmediateValue((word >> 5) & 0xFFFF)]);
        }

        if ((word & 0xFFFF0000u) == 0x00000000u && word != 0)
        {
            return Create(word, bytes, address, "udf", [Operand.ImmediateValue(word & 0xFFFF)]);
        }

        return Create(
            word,
            bytes,
            address,
            ".word",
            [Operand.ImmediateValue(unchecked((long)(ulong)word), $"0x{word:X8}")]);
    }

    /// <summary>
    /// 只认控制流、不建 <see cref="DecodedInstruction"/>，类别与 <see cref="DecodeWord"/> 的助记符一一对应
    /// （nop 与 .word 都是 <see cref="RawControlFlow.None"/>）。给逐条扫整个镜像的分析用：DecodeWord 每条都要
    /// 分配字节数组、操作数表和十六进制文本，不返回分析在 g1 上扫一遍 FDE 函数要 11 GB 临时分配。
    /// </summary>
    internal static RawControlFlow ClassifyControlFlow(uint word, ulong address, out ulong target)
    {
        target = 0;
        if ((word & 0xFC000000) is 0x14000000 or 0x94000000)
        {
            var offset = SignExtend((word & 0x03FFFFFFu) << 2, 28);
            if (UnderflowsUserSpace(address, offset))
            {
                return RawControlFlow.None;
            }

            target = AddSigned(address, offset);
            return (word & 0x80000000) != 0 ? RawControlFlow.Call : RawControlFlow.Branch;
        }

        // B.cond / BC.cond (0x54000000) + CBZ/CBNZ (0x34000000) — 与 DecodeWord 保持严格一致
        if ((word & 0xFF000000) == 0x54000000 || (word & 0x7E000000) == 0x34000000)
        {
            var offset = SignExtend(((word >> 5) & 0x7FFFFu) << 2, 21);
            if (UnderflowsUserSpace(address, offset))
            {
                return RawControlFlow.None;
            }

            target = AddSigned(address, offset);
            return RawControlFlow.ConditionalBranch;
        }

        if ((word & 0x7E000000) == 0x36000000)
        {
            var offset = SignExtend(((word >> 5) & 0x3FFFu) << 2, 16);
            if (UnderflowsUserSpace(address, offset))
            {
                return RawControlFlow.None;
            }

            target = AddSigned(address, offset);
            return RawControlFlow.ConditionalBranch;
        }

        // ARMv8.3 PAC: retaa / retab
        if (word is 0xD65F0BFFu or 0xD65F0FFFu)
        {
            return RawControlFlow.Return;
        }

        // ARMv8.3 PAC: braa / brab / braaz / brabz
        if ((word & 0xFFFFFC1F) is 0xD61F081F or 0xD61F0C1F || (word & 0xFFFFFC00) is 0xD71F0800 or 0xD71F0C00)
        {
            return RawControlFlow.IndirectBranch;
        }

        // ARMv8.3 PAC: blraa / blrab / blraaz / blrabz
        if ((word & 0xFFFFFC1F) is 0xD63F081F or 0xD63F0C1F || (word & 0xFFFFFC00) is 0xD73F0800 or 0xD73F0C00)
        {
            return RawControlFlow.IndirectCall;
        }

        // Trap instructions: brk #imm16 (0xD4200000) / udf #imm16 (0x00000001..0x0000FFFF)
        if ((word & 0xFFE0001Fu) == 0xD4200000u
            || ((word & 0xFFFF0000u) == 0x00000000u && word != 0))
        {
            return RawControlFlow.Trap;
        }

        return (word & 0xFFFFFC1F) switch
        {
            0xD65F0000 => RawControlFlow.Return,
            0xD61F0000 => RawControlFlow.IndirectBranch,
            0xD63F0000 => RawControlFlow.IndirectCall,
            _ => RawControlFlow.None
        };
    }

    private static DecodedInstruction CreateBranch(
        uint word,
        byte[] bytes,
        ulong address,
        string mnemonic,
        ulong target,
        ConditionCode condition = ConditionCode.None,
        IEnumerable<Operand>? operands = null)
    {
        var allOperands = (operands ?? [])
            .Append(Operand.ImmediateValue(unchecked((long)target), $"0x{target:X}"));
        return DecodedInstruction.Create(
            address,
            sizeof(uint),
            mnemonic,
            allOperands,
            bytes,
            condition,
            target,
            word);
    }

    private static DecodedInstruction Create(
        uint word,
        byte[] bytes,
        ulong address,
        string mnemonic,
        IEnumerable<Operand>? operands = null) =>
        DecodedInstruction.Create(
            address,
            sizeof(uint),
            mnemonic,
            operands,
            bytes,
            rawWord: word);

    private static Register ModifierRegister(int index) =>
        index == 31
            ? new Register("sp", 64, RegisterClass.StackPointer, 31)
            : GeneralRegister(index, 64);

    private static Register GeneralRegister(int index, int width)
    {
        if (index == 31)
        {
            return new Register(width == 64 ? "xzr" : "wzr", width, RegisterClass.Zero, index);
        }

        return new Register(
            $"{(width == 64 ? "x" : "w")}{index}",
            width,
            RegisterClass.GeneralPurpose,
            index);
    }

    private static bool UnderflowsUserSpace(ulong address, long offset) =>
        address < 0x0001_0000_0000_0000UL && offset < 0 && (ulong)(-offset) > address;

    private static ulong AddSigned(ulong address, long offset) =>
        unchecked(address + (ulong)offset);

    private static long SignExtend(ulong value, int bits) =>
        (long)(value << (64 - bits)) >> (64 - bits);

    private static string ConditionName(ConditionCode condition) =>
        condition.ToString().ToLowerInvariant();
}
