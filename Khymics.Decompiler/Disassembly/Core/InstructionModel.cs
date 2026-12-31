using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

public interface IInstructionDecoder
{
    InstructionDecodeResult Decode(
        ReadOnlySpan<byte> code,
        ulong startAddress,
        int maxInstructions = 0);
}

public enum DecoderDiagnosticSeverity
{
    Info,
    Warning,
    Error
}

public sealed record DecoderDiagnostic(
    string Code,
    DecoderDiagnosticSeverity Severity,
    string Message,
    ulong? Address = null);

public sealed record InstructionDecodeResult(
    ImmutableArray<DecodedInstruction> Instructions,
    ImmutableArray<DecoderDiagnostic> Diagnostics)
{
    public bool Success =>
        Diagnostics.All(item => item.Severity != DecoderDiagnosticSeverity.Error);

    public static InstructionDecodeResult Empty { get; } = new([], []);
}

public enum RegisterClass
{
    GeneralPurpose,
    StackPointer,
    Zero,
    Vector,
    Flags,
    System,
    Unknown
}

public sealed record Register(
    string Name,
    int Width,
    RegisterClass Class,
    int Index = -1,
    int? ElementIndex = null,
    int ElementWidth = 0,
    int ElementCount = 0)
{
    public string? CanonicalNameOverride { get; init; }

    public string CanonicalName => CanonicalNameOverride ?? (Class switch
    {
        RegisterClass.GeneralPurpose when Index >= 0 => $"x{Index}",
        RegisterClass.Vector when Index >= 0 => $"v{Index}",
        RegisterClass.StackPointer => "sp",
        RegisterClass.Zero => "xzr",
        _ => Name.ToLowerInvariant()
    });

    public bool IsZero => Class == RegisterClass.Zero;
}

public enum ConditionCode
{
    None = -1,
    Eq = 0,
    Ne = 1,
    Cs = 2,
    Cc = 3,
    Mi = 4,
    Pl = 5,
    Vs = 6,
    Vc = 7,
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
    Al = 14,
    Nv = 15
}

public enum OperandKind
{
    Register,
    Immediate,
    Memory,
    Condition,
    RegisterList,
    Other
}

public sealed record MemoryOperand(
    Register? Base,
    Register? Index = null,
    long Displacement = 0,
    int Shift = 0,
    bool WriteBack = false,
    bool PostIndexed = false,
    OperandShiftKind ExtendKind = OperandShiftKind.None);

public sealed record Operand(
    OperandKind Kind,
    Register? Register = null,
    long? Immediate = null,
    MemoryOperand? Memory = null,
    ConditionCode Condition = ConditionCode.None,
    string? Text = null)
{
    public ImmutableArray<Register> RegisterList { get; init; } = [];

    public OperandModifier Modifier { get; init; }

    public static Operand RegisterValue(Register register) =>
        new(OperandKind.Register, Register: register, Text: register.Name);

    public static Operand RegisterListValue(ImmutableArray<Register> registers, string? text = null) =>
        new(OperandKind.RegisterList, Text: text) { RegisterList = registers };

    public static Operand ImmediateValue(long value, string? text = null) =>
        new(OperandKind.Immediate, Immediate: value, Text: text);

    public static Operand MemoryValue(MemoryOperand memory, string? text = null) =>
        new(OperandKind.Memory, Memory: memory, Text: text);

    public static Operand ConditionValue(ConditionCode condition) =>
        new(OperandKind.Condition, Condition: condition, Text: condition.ToString().ToLowerInvariant());

    public static Operand Other(string text) =>
        new(OperandKind.Other, Text: text);
}

public sealed record DecodedInstruction(
    uint Id,
    ulong Address,
    int Size,
    ImmutableArray<byte> Bytes,
    string Mnemonic,
    ImmutableArray<Operand> Operands,
    ConditionCode Condition = ConditionCode.None,
    ulong? BranchTarget = null,
    uint? RawWord = null,
    string? OperandText = null)
{
    public ulong NextAddress => checked(Address + (ulong)Size);

    public string NormalizedMnemonic => Mnemonic.Trim().ToLowerInvariant();

    /// <summary>
    /// 在这条指令之前、同一个地址上依次执行的指令（<see cref="InstructionSubstitutions"/> 展开出来的）：只能是不改控制流的指令。
    /// 建图只看到这一条（地址、长度、去向都是它的），提升时前置指令各出一条运算、排在它前面。
    /// </summary>
    public ImmutableArray<DecodedInstruction> Prelude { get; init; } = [];

    /// <summary>
    /// 这条指令在替换方案里的身份（<see cref="InstructionSubstitutions.ChildSite"/>）：解码出来的指令为 0（身份就是地址），
    /// 展开出来的指令是「原指令地址 + 展开树上的路径」。同一份方案每次展开出的身份相同，后一轮就能接着换前一轮展开出来的指令。
    /// </summary>
    public ulong Site { get; init; }

    /// <summary>
    /// 随指令带到运算属性上的事实（机器码里没有、分析定出来的）：比如这条 <c>bl</c> 调的是哪个托管方法（<c>managed-call</c>）、
    /// 这条指令把隐藏返回缓冲换成了私有帧槽（<c>return-buffer</c>）。提升时原样抄进运算的属性表。
    /// </summary>
    public ImmutableDictionary<string, string>? Facts { get; init; }

    public static DecodedInstruction Create(
        ulong address,
        int size,
        string mnemonic,
        IEnumerable<Operand>? operands = null,
        IEnumerable<byte>? bytes = null,
        ConditionCode condition = ConditionCode.None,
        ulong? branchTarget = null,
        uint? rawWord = null,
        uint id = 0,
        string? operandText = null) =>
        new(
            id,
            address,
            size,
            bytes?.ToImmutableArray() ?? [],
            mnemonic,
            operands?.ToImmutableArray() ?? [],
            condition,
            branchTarget,
            rawWord,
            operandText);
}
