using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

public enum Arm32DecodeMode
{
    AutoFromAddressBit0 = 0,
    ForceArm = 1,
    ForceThumb = 2
}

/// <summary>
/// 100% 原创托管 ARMv7-A / Thumb-2（A32 + T32 + VFPv3/v4）解码器：
/// 严格遵循 ARM Architecture Reference Manual ARMv7-A/R 编码规范，
/// 支持 bit-0 Thumb 检测、16/32 位变长 T32、IT 块条件与标志抑制状态机、
/// PC 相对文字池基址（<c>pc+8</c> vs <c>Align4(pc+4)</c>）与结构化操作数。
/// </summary>
public sealed partial class Arm32InstructionDecoder : IInstructionDecoder
{
    private readonly Arm32DecodeMode _mode;
    private readonly bool _isLittleEndian;

    public Arm32InstructionDecoder(
        Arm32DecodeMode mode = Arm32DecodeMode.AutoFromAddressBit0,
        bool isLittleEndian = true)
    {
        _mode = mode;
        _isLittleEndian = isLittleEndian;
    }

    private struct ItState
    {
        private byte _firstCond;
        private byte _mask;
        private int _remaining;
        private int _total;

        public bool Active => _remaining > 0;

        public void Enter(int firstCond, int mask)
        {
            _firstCond = (byte)(firstCond & 0xF);
            _mask = (byte)(mask & 0xF);
            var tz = System.Numerics.BitOperations.TrailingZeroCount((uint)_mask);
            _total = Math.Clamp(4 - tz, 1, 4);
            _remaining = _total;
        }

        public ConditionCode Consume()
        {
            if (_remaining <= 0)
            {
                return ConditionCode.None;
            }

            var slot = _total - _remaining;
            _remaining--;
            var cond = slot == 0
                ? _firstCond
                : ((_firstCond & 0xE) | ((_mask >> (4 - slot)) & 1));
            return Arm32RegisterModel.DecodeCondition(cond);
        }

        public void Reset()
        {
            _remaining = 0;
            _total = 0;
            _mask = 0;
            _firstCond = 0;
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

        var isThumb = _mode switch
        {
            Arm32DecodeMode.ForceThumb => true,
            Arm32DecodeMode.ForceArm => false,
            _ => (startAddress & 1UL) != 0 || (startAddress & 2UL) != 0
        };

        var instructions = ImmutableArray.CreateBuilder<DecodedInstruction>();
        var diagnostics = ImmutableArray.CreateBuilder<DecoderDiagnostic>();
        var baseAddress = startAddress & ~1UL;
        var offset = 0;
        var it = default(ItState);

        while (offset < code.Length && (maxInstructions <= 0 || instructions.Count < maxInstructions))
        {
            var address = baseAddress + (ulong)offset;
            if (!isThumb)
            {
                if (offset + 4 > code.Length)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "ARM32RAW002",
                        DecoderDiagnosticSeverity.Warning,
                        $"A32 指令在 0x{address:X} 处截断（剩余 {code.Length - offset} 字节）。",
                        address));
                    break;
                }

                var word = ReadUInt32(code.Slice(offset, 4));
                var bytes = code.Slice(offset, 4).ToImmutableArray();
                var decoded = DecodeA32(address, word, bytes, out var recognized);
                if (!recognized)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "ARM32RAW001",
                        DecoderDiagnosticSeverity.Warning,
                        $"未识别的 A32 编码 0x{word:X8}，按 .word 保留。",
                        address));
                }

                instructions.Add(decoded);
                offset += 4;
                continue;
            }

            if (offset + 2 > code.Length)
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "ARM32RAW002",
                    DecoderDiagnosticSeverity.Warning,
                    $"T32 指令在 0x{address:X} 处截断（剩余 {code.Length - offset} 字节）。",
                    address));
                break;
            }

            var hw1 = ReadUInt16(code.Slice(offset, 2));
            var is32BitThumb = (hw1 & 0xF800) is 0xE800 or 0xF000 or 0xF800;
            if (is32BitThumb)
            {
                if (offset + 4 > code.Length)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "ARM32RAW002",
                        DecoderDiagnosticSeverity.Warning,
                        $"32 位 Thumb-2 指令在 0x{address:X} 处截断（剩余 {code.Length - offset} 字节）。",
                        address));
                    break;
                }

                var hw2 = ReadUInt16(code.Slice(offset + 2, 2));
                var bytes = code.Slice(offset, 4).ToImmutableArray();
                var inIt = it.Active;
                var itCond = inIt ? it.Consume() : ConditionCode.None;
                var decoded = DecodeT32Wide(address, hw1, hw2, bytes, inIt, itCond, out var recognized, out var resetsIt);
                if (resetsIt)
                {
                    it.Reset();
                }

                if (!recognized)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "ARM32RAW001",
                        DecoderDiagnosticSeverity.Warning,
                        $"未识别的 Thumb-2 编码 0x{((uint)hw1 << 16) | hw2:X8}，按 .word 保留。",
                        address));
                }

                instructions.Add(decoded);
                offset += 4;
            }
            else
            {
                var bytes = code.Slice(offset, 2).ToImmutableArray();
                if ((hw1 & 0xFF00) == 0xBF00 && (hw1 & 0x000F) != 0)
                {
                    var firstCond = (hw1 >> 4) & 0xF;
                    var mask = hw1 & 0xF;
                    it.Enter(firstCond, mask);
                    instructions.Add(MakeItInstruction(address, hw1, bytes, firstCond, mask));
                    offset += 2;
                    continue;
                }

                var inIt = it.Active;
                var itCond = inIt ? it.Consume() : ConditionCode.None;
                var decoded = DecodeT16(address, hw1, bytes, inIt, itCond, out var recognized, out var resetsIt);
                if (resetsIt)
                {
                    it.Reset();
                }

                if (!recognized)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "ARM32RAW001",
                        DecoderDiagnosticSeverity.Warning,
                        $"未识别的 Thumb-16 编码 0x{hw1:X4}，按 .short 保留。",
                        address));
                }

                instructions.Add(decoded);
                offset += 2;
            }
        }

        return new InstructionDecodeResult(instructions.ToImmutable(), diagnostics.ToImmutable());
    }

    private uint ReadUInt32(ReadOnlySpan<byte> bytes) =>
        _isLittleEndian
            ? BinaryPrimitives.ReadUInt32LittleEndian(bytes)
            : BinaryPrimitives.ReadUInt32BigEndian(bytes);

    private ushort ReadUInt16(ReadOnlySpan<byte> bytes) =>
        _isLittleEndian
            ? BinaryPrimitives.ReadUInt16LittleEndian(bytes)
            : BinaryPrimitives.ReadUInt16BigEndian(bytes);

    private static DecodedInstruction MakeItInstruction(
        ulong address,
        ushort hw1,
        ImmutableArray<byte> bytes,
        int firstCond,
        int mask)
    {
        var tz = System.Numerics.BitOperations.TrailingZeroCount((uint)mask);
        var total = Math.Clamp(4 - tz, 1, 4);
        var p0 = firstCond & 1;
        var suffix = new System.Text.StringBuilder("it");
        for (var i = 1; i < total; i++)
        {
            var bit = (mask >> (4 - i)) & 1;
            suffix.Append(bit == p0 ? 't' : 'e');
        }

        var cond = Arm32RegisterModel.DecodeCondition(firstCond);
        var condText = Arm32RegisterModel.ConditionSuffix(cond);
        if (string.IsNullOrEmpty(condText))
        {
            condText = "al";
        }

        return new DecodedInstruction(
            hw1,
            address,
            2,
            bytes,
            suffix.ToString(),
            [Operand.ConditionValue(cond)],
            cond,
            RawWord: hw1,
            OperandText: condText);
    }

    private static DecodedInstruction MakeInsn(
        ulong address,
        int size,
        ImmutableArray<byte> bytes,
        uint rawWord,
        string mnemonic,
        ImmutableArray<Operand> operands,
        ConditionCode condition = ConditionCode.None,
        ulong? branchTarget = null,
        string? operandText = null,
        ImmutableDictionary<string, string>? facts = null)
    {
        var text = operandText ?? FormatOperands(operands);
        return new DecodedInstruction(
            rawWord,
            address,
            size,
            bytes,
            mnemonic,
            operands,
            condition,
            branchTarget,
            rawWord,
            text)
        {
            Facts = facts
        };
    }

    private static string FormatOperands(ImmutableArray<Operand> operands)
    {
        if (operands.IsDefaultOrEmpty)
        {
            return string.Empty;
        }

        return string.Join(", ", operands.Select(op => op.Text ?? op.Kind switch
        {
            OperandKind.Register => op.Register?.Name ?? string.Empty,
            OperandKind.Immediate => op.Immediate is { } imm
                ? (imm is >= -9 and <= 9 ? $"#{imm}" : $"#0x{imm:x}")
                : string.Empty,
            OperandKind.RegisterList => Arm32RegisterModel.FormatRegisterList(op.RegisterList),
            OperandKind.Condition => Arm32RegisterModel.ConditionSuffix(op.Condition),
            _ => string.Empty
        }).Where(s => !string.IsNullOrEmpty(s)));
    }

    private static string FormatMemoryText(MemoryOperand mem, bool isNegativePost = false)
    {
        var sb = new System.Text.StringBuilder();
        sb.Append('[');
        if (mem.Base is not null)
        {
            sb.Append(mem.Base.Name);
        }

        if (mem.PostIndexed)
        {
            sb.Append(']');
            if (mem.Index is not null)
            {
                sb.Append(", ");
                if (isNegativePost)
                {
                    sb.Append('-');
                }

                sb.Append(mem.Index.Name);
                if (mem.Shift > 0)
                {
                    sb.Append(CultureInfo.InvariantCulture, $", lsl #{mem.Shift}");
                }
            }
            else if (mem.Displacement != 0)
            {
                sb.Append(CultureInfo.InvariantCulture, $", #{mem.Displacement}");
            }

            return sb.ToString();
        }

        if (mem.Index is not null)
        {
            sb.Append(", ").Append(mem.Index.Name);
            if (mem.Shift > 0)
            {
                sb.Append(CultureInfo.InvariantCulture, $", lsl #{mem.Shift}");
            }
        }
        else if (mem.Displacement != 0)
        {
            sb.Append(CultureInfo.InvariantCulture, $", #{mem.Displacement}");
        }

        sb.Append(']');
        if (mem.WriteBack)
        {
            sb.Append('!');
        }

        return sb.ToString();
    }

    private static ImmutableDictionary<string, string> WithItFact(
        ImmutableDictionary<string, string>? existing,
        bool inIt)
    {
        if (!inIt)
        {
            return existing ?? ImmutableDictionary<string, string>.Empty;
        }

        var builder = existing is not null
            ? existing.ToBuilder()
            : ImmutableDictionary.CreateBuilder<string, string>(StringComparer.Ordinal);
        builder["in-it-block"] = "true";
        return builder.ToImmutable();
    }
}
