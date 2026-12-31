using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Runtime.InteropServices;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 多 ISA 共享的 libcapstone 解码宿主：封装 <c>cs_open</c> / <c>cs_option(SKIPDATA)</c> / <c>cs_disasm</c> /
/// <c>CAPSTONE001–008</c> 诊断与生命周期管理，按架构与指令构造委托解耦各指令集。
/// </summary>
public sealed class CapstoneDecoder : IInstructionDecoder, IDisposable
{
    public delegate DecodedInstruction InstructionBuilder(
        uint id,
        ulong address,
        int size,
        ImmutableArray<byte> bytes,
        string mnemonic,
        string operandText);

    private readonly CapstoneArchitecture _architecture;
    private readonly CapstoneMode _mode;
    private readonly InstructionBuilder _instructionBuilder;
    private readonly bool _enableDetail;
    private readonly string _architectureLabel;
    private readonly object _sync = new();
    private CapstoneSafeHandle? _handle;
    private int _apiMajor;
    private bool _disposed;

    internal CapstoneDecoder(
        CapstoneArchitecture architecture,
        CapstoneMode mode,
        InstructionBuilder instructionBuilder,
        bool enableDetail = false,
        string? architectureLabel = null)
    {
        _architecture = architecture;
        _mode = mode;
        _instructionBuilder = instructionBuilder ?? throw new ArgumentNullException(nameof(instructionBuilder));
        _enableDetail = enableDetail;
        _architectureLabel = architectureLabel ?? architecture.ToString().ToUpperInvariant();
    }

    public bool IsDetailEnabled => _enableDetail;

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
                count = CapstoneNative.NativeMethods.Disassemble(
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
                var error = CapstoneNative.NativeMethods.ErrorNumber(_handle!);
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE004",
                    DecoderDiagnosticSeverity.Error,
                    $"libcapstone 未解码任何指令：{GetErrorText(error)}。",
                    startAddress));
                return new InstructionDecodeResult([], diagnostics.ToImmutable());
            }

            try
            {
                var instructions = ReadInstructions(nativeInstructions, count, _apiMajor, diagnostics);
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
                CapstoneNative.NativeMethods.Free(nativeInstructions, count);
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
                $"{nameof(CapstoneDecoder)} 已释放，不能继续解码。"));
            return false;
        }

        if (_handle is { IsInvalid: false, IsClosed: false })
        {
            return true;
        }

        try
        {
            CapstoneNative.NativeMethods.Version(out var major, out _);
            if (major is < 4 or > 6)
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE007",
                    DecoderDiagnosticSeverity.Error,
                    $"不支持 libcapstone C API 主版本 {major}；当前适配 4 至 6。"));
                return false;
            }

            var openError = CapstoneNative.NativeMethods.Open(
                _architecture,
                _mode,
                out var rawHandle);
            if (openError != CapstoneError.Ok)
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE002",
                    DecoderDiagnosticSeverity.Error,
                    $"cs_open({_architectureLabel}) 失败：{GetErrorText(openError)}。"));
                return false;
            }

            var handle = new CapstoneSafeHandle(rawHandle);
            if (_enableDetail)
            {
                var optionError = CapstoneNative.NativeMethods.Option(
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
            }

            // 开启 CS_OPT_SKIPDATA：遇到函数内嵌常量池/跳转表数据字时以 .byte/.word 跳过，
            // 绝不在首个非指令字处提前截断整段函数反汇编。
            _ = CapstoneNative.NativeMethods.Option(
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

    private ImmutableArray<DecodedInstruction> ReadInstructions(
        IntPtr nativeInstructions,
        nuint count,
        int apiMajor,
        ImmutableArray<DecoderDiagnostic>.Builder diagnostics)
    {
        var result = ImmutableArray.CreateBuilder<DecodedInstruction>(checked((int)count));
        var stride = CapstoneNative.NativeInstructionSize(apiMajor);

        for (nuint index = 0; index < count; index++)
        {
            var pointer = IntPtr.Add(nativeInstructions, checked((int)index * stride));
            var native = CapstoneNative.ReadNativeInstruction(pointer, apiMajor);
            var size = Math.Min(native.Size, checked((ushort)native.Bytes.Length));
            var bytes = native.Bytes.Take(size).ToImmutableArray();
            var mnemonic = native.Mnemonic.Trim().ToLowerInvariant();
            var operandText = native.OperandText.Trim();

            if (mnemonic is ".byte" or ".word" or ".short" or ".long"
                || (native.Id == 0 && mnemonic.StartsWith('.')))
            {
                diagnostics.Add(new DecoderDiagnostic(
                    "CAPSTONE008",
                    DecoderDiagnosticSeverity.Warning,
                    $"libcapstone SKIPDATA 在 0x{native.Address:X} 跳过 {size} 字节数据（{mnemonic} {operandText}）。",
                    native.Address));
            }

            result.Add(_instructionBuilder(
                native.Id,
                native.Address,
                size,
                bytes,
                mnemonic,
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
        var pointer = CapstoneNative.NativeMethods.ErrorText(error);
        return pointer == IntPtr.Zero
            ? $"错误码 {(int)error}"
            : Marshal.PtrToStringAnsi(pointer) ?? $"错误码 {(int)error}";
    }
}

public sealed class CapstoneArm64Decoder : IInstructionDecoder, IDisposable
{
    private readonly CapstoneDecoder _inner;

    public CapstoneArm64Decoder(bool enableDetail = false)
    {
        _inner = new CapstoneDecoder(
            CapstoneArchitecture.Arm64,
            CapstoneMode.Arm,
            BuildArm64Instruction,
            enableDetail,
            "ARM64");
    }

    public bool IsDetailEnabled => _inner.IsDetailEnabled;

    public InstructionDecodeResult Decode(
        ReadOnlySpan<byte> code,
        ulong startAddress,
        int maxInstructions = 0) =>
        _inner.Decode(code, startAddress, maxInstructions);

    public void Dispose() => _inner.Dispose();

    private static DecodedInstruction BuildArm64Instruction(
        uint id,
        ulong address,
        int size,
        ImmutableArray<byte> bytes,
        string mnemonic,
        string operandText)
    {
        var operands = Arm64OperandParser.Parse(operandText);
        var condition = Arm64OperandParser.ParseCondition(mnemonic);
        uint? rawWord = size == sizeof(uint)
            ? BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan())
            : null;
        return new DecodedInstruction(
            id,
            address,
            size,
            bytes,
            mnemonic,
            operands,
            condition,
            Arm64OperandParser.FindBranchTarget(mnemonic, operands),
            rawWord,
            operandText);
    }
}
