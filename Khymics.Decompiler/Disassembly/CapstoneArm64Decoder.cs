using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Runtime.InteropServices;

namespace Khymics.Decompiler.Disassembly;

public sealed partial class CapstoneArm64Decoder : IInstructionDecoder, IDisposable
{
    private readonly object _sync = new();
    private CapstoneSafeHandle? _handle;
    private int _apiMajor;
    private bool _disposed;

    public InstructionDecodeResult Decode(
        ReadOnlySpan<byte> code,
        ulong startAddress,
        int maxInstructions = 0)
    {
        if (maxInstructions < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maxInstructions));
        }

        if (code.IsEmpty)
        {
            return InstructionDecodeResult.Empty;
        }

        lock (_sync)
        {
            var diagnostics = ImmutableArray.CreateBuilder<DecoderDiagnostic>();
            if (!TryEnsureHandle(diagnostics))
            {
                return new InstructionDecodeResult([], diagnostics.ToImmutable());
            }

            var buffer = code.ToArray();
            IntPtr nativeInstructions = IntPtr.Zero;
            nuint count;
            try
            {
                count = NativeMethods.Disassemble(
                    _handle!,
                    buffer,
                    checked((nuint)buffer.Length),
                    startAddress,
                    maxInstructions == 0 ? 0 : checked((nuint)maxInstructions),
                    out nativeInstructions);
            }
            catch (Exception exception) when (IsNativeLoadFailure(exception))
            {
                diagnostics.Add(UnavailableDiagnostic(exception));
                return new InstructionDecodeResult([], diagnostics.ToImmutable());
            }

            if (count == 0)
            {
                var error = NativeMethods.ErrorNumber(_handle!);
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE004",
                    DecoderDiagnosticSeverity.Error,
                    $"libcapstone 未解码任何指令：{GetErrorText(error)}。",
                    startAddress));
                return new InstructionDecodeResult([], diagnostics.ToImmutable());
            }

            try
            {
                var instructions = ReadInstructions(nativeInstructions, count, _apiMajor);
                var consumed = instructions.Sum(item => item.Size);
                var stoppedBeforeLimit =
                    maxInstructions == 0 || instructions.Length < maxInstructions;
                if (stoppedBeforeLimit && consumed < buffer.Length)
                {
                    diagnostics.Add(new DecoderDiagnostic(
                        "CAPSTONE005",
                        DecoderDiagnosticSeverity.Warning,
                        $"libcapstone 在偏移 0x{consumed:X} 停止，剩余 {buffer.Length - consumed} 字节未解码。",
                        checked(startAddress + (ulong)consumed)));
                }

                return new InstructionDecodeResult(instructions, diagnostics.ToImmutable());
            }
            finally
            {
                NativeMethods.Free(nativeInstructions, count);
            }
        }
    }

    public void Dispose()
    {
        lock (_sync)
        {
            if (_disposed)
            {
                return;
            }

            _handle?.Dispose();
            _handle = null;
            _disposed = true;
        }
    }

    private bool TryEnsureHandle(ImmutableArray<DecoderDiagnostic>.Builder diagnostics)
    {
        if (_disposed)
        {
            diagnostics.Add(new DecoderDiagnostic(
                "CAPSTONE006",
                DecoderDiagnosticSeverity.Error,
                "CapstoneArm64Decoder 已释放，不能继续解码。"));
            return false;
        }

        if (_handle is { IsInvalid: false, IsClosed: false })
        {
            return true;
        }

        try
        {
            NativeMethods.Version(out var major, out _);
            if (major is < 4 or > 6)
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE007",
                    DecoderDiagnosticSeverity.Error,
                    $"不支持 libcapstone C API 主版本 {major}；当前适配 4 至 6。"));
                return false;
            }

            var openError = NativeMethods.Open(
                CapstoneArchitecture.Arm64,
                CapstoneMode.Arm,
                out var rawHandle);
            if (openError != CapstoneError.Ok)
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE002",
                    DecoderDiagnosticSeverity.Error,
                    $"cs_open(ARM64) 失败：{GetErrorText(openError)}。"));
                return false;
            }

            var handle = new CapstoneSafeHandle(rawHandle);
            var optionError = NativeMethods.Option(
                handle,
                CapstoneOption.Detail,
                (nuint)CapstoneOptionValue.On);
            if (optionError != CapstoneError.Ok)
            {
                handle.Dispose();
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE003",
                    DecoderDiagnosticSeverity.Error,
                    $"cs_option(CS_OPT_DETAIL) 失败：{GetErrorText(optionError)}。"));
                return false;
            }

            // 开启 CS_OPT_SKIPDATA：遇到函数内嵌常量池/跳转表数据字时以 .byte/.word 跳过，
            // 绝不在首个非指令字处提前截断整段函数反汇编。
            _ = NativeMethods.Option(
                handle,
                CapstoneOption.SkipData,
                (nuint)CapstoneOptionValue.On);

            _apiMajor = major;
            _handle = handle;
            return true;
        }
        catch (Exception exception) when (IsNativeLoadFailure(exception))
        {
            diagnostics.Add(UnavailableDiagnostic(exception));
            return false;
        }
    }

    private static ImmutableArray<DecodedInstruction> ReadInstructions(
        IntPtr nativeInstructions,
        nuint count,
        int apiMajor)
    {
        var result = ImmutableArray.CreateBuilder<DecodedInstruction>(checked((int)count));
        var stride = NativeInstructionSize(apiMajor);

        for (nuint index = 0; index < count; index++)
        {
            var pointer = IntPtr.Add(nativeInstructions, checked((int)index * stride));
            var native = ReadNativeInstruction(pointer, apiMajor);
            var size = Math.Min(native.Size, checked((ushort)native.Bytes.Length));
            var bytes = native.Bytes.Take(size).ToImmutableArray();
            var mnemonic = native.Mnemonic.Trim().ToLowerInvariant();
            var operandText = native.OperandText.Trim();
            var operands = Arm64OperandParser.Parse(operandText);
            var condition = Arm64OperandParser.ParseCondition(mnemonic);

            result.Add(new DecodedInstruction(
                native.Id,
                native.Address,
                size,
                bytes,
                mnemonic,
                operands,
                condition,
                Arm64OperandParser.FindBranchTarget(mnemonic, operands),
                size == sizeof(uint)
                    ? BinaryPrimitives.ReadUInt32LittleEndian(native.Bytes)
                    : null,
                operandText));
        }

        return result.ToImmutable();
    }

    private static DecoderDiagnostic UnavailableDiagnostic(Exception exception) =>
        new(
            "CAPSTONE001",
            DecoderDiagnosticSeverity.Error,
            $"无法加载官方 libcapstone C API（库名 capstone）：{exception.Message}");

    private static bool IsNativeLoadFailure(Exception exception) =>
        exception is DllNotFoundException
            or EntryPointNotFoundException
            or BadImageFormatException
            or MarshalDirectiveException;

    private static string GetErrorText(CapstoneError error)
    {
        var pointer = NativeMethods.ErrorText(error);
        return pointer == IntPtr.Zero
            ? $"错误码 {(int)error}"
            : Marshal.PtrToStringAnsi(pointer) ?? $"错误码 {(int)error}";
    }

}
