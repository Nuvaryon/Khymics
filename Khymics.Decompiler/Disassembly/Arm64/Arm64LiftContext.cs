using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 镜像里只有一条 <c>RET X30</c> 的被调方分类：
/// 多数是空 void 方法（<see cref="Void"/>），但在 AAPCS64 下单寄存器同位宽的类型转换/工厂（如
/// <c>SceneHandle.op_Implicit(SceneHandle) -&gt; int</c>、<c>TimeSpan.FromTicks(long) -&gt; TimeSpan</c>）
/// 也编译为单条 <c>ret</c>，不破坏其它寄存器也不写内存，仅在 <c>x0</c> 或 <c>v0</c> 上完成类型变换。
/// </summary>
public enum EmptyRetCallKind
{
    Void,
    IdentityGp,
    IdentityFp
}

internal sealed class Arm64LiftContext(
    MachineMethod method,
    Func<ulong, uint?>? readInstruction = null,
    Func<ulong, EmptyRetCallKind>? classifyEmptyRet = null,
    bool returnsVoid = false)
{
    /// <summary>按虚拟地址读一条指令。空方法是单独一条 <c>ret</c>，调用它不该按 AAPCS64 毁掉 caller-saved。</summary>
    public Func<ulong, uint?>? ReadInstruction { get; } = readInstruction;

    /// <summary>按目标地址区分只有一条 <c>ret</c> 的被调方是 void 空方法还是单寄存器恒等转换。</summary>
    public Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet { get; } = classifyEmptyRet;

    /// <summary>方法已证明无返回值时，<c>ret</c> 不产生推测性返回寄存器读取。</summary>
    public bool ReturnsVoid { get; } = returnsVoid;

    private readonly Dictionary<string, ValueId> _registers =
        new(StringComparer.Ordinal);
    private readonly HashSet<ValueId> _clobberValues = [];
    private readonly Dictionary<(ValueId Source, int TargetWidth), ValueId> _zeroExtensions = [];
    private readonly List<MachineOperation> _pendingPreOperations = [];
    private readonly List<MachineOperation> _pendingPostOperations = [];
    private int _nextOperation;
    private int _nextValue;
    private int _nextMemory;
    private MemoryId _memory;

    public MachineMethod Method { get; } = method;

    public MemoryId Memory => _memory;

    public ulong CurrentAddress { get; set; }

    public void BeginBlock()
    {
        _registers.Clear();
        _clobberValues.Clear();
        _zeroExtensions.Clear();
        _pendingPreOperations.Clear();
        _pendingPostOperations.Clear();
        _memory = new MemoryId(_nextMemory++);
    }

    public void EmitPreOperation(MachineOperation operation) => _pendingPreOperations.Add(operation);

    public void EmitPostOperation(MachineOperation operation) => _pendingPostOperations.Add(operation);

    public ImmutableArray<MachineOperation> DrainPreOperations()
    {
        if (_pendingPreOperations.Count == 0)
        {
            return [];
        }

        var result = _pendingPreOperations.ToImmutableArray();
        _pendingPreOperations.Clear();
        return result;
    }

    public ImmutableArray<MachineOperation> DrainPostOperations()
    {
        if (_pendingPostOperations.Count == 0)
        {
            return [];
        }

        var result = _pendingPostOperations.ToImmutableArray();
        _pendingPostOperations.Clear();
        return result;
    }

    public OperationId NextOperation() => new(_nextOperation++);

    public MemoryId AdvanceMemory()
    {
        _memory = new MemoryId(_nextMemory++);
        return _memory;
    }

    public ImmutableArray<ValueId> ReadOperands(
        IEnumerable<Operand> operands,
        EvidenceSet evidence,
        int immediateWidth = 64)
    {
        var values = ImmutableArray.CreateBuilder<ValueId>();
        var list = operands as IReadOnlyList<Operand> ?? operands.ToList();
        for (var index = 0; index < list.Count; index++)
        {
            var operand = list[index];
            switch (operand.Kind)
            {
                case OperandKind.Register when operand.Register is not null:
                    values.Add(ReadRegister(operand.Register, evidence));
                    break;

                case OperandKind.RegisterList when !operand.RegisterList.IsDefaultOrEmpty:
                    foreach (var listed in operand.RegisterList)
                    {
                        values.Add(ReadRegister(listed, evidence));
                    }
                    break;

                case OperandKind.Immediate when operand.Immediate is not null:
                {
                    // ADD/SUB/CMP (immediate) 的 `#imm, lsl #12`：移位修饰的是立即数本身
                    // （ISA 里 sh=1 表示 imm12 << 12），不是某个寄存器。`sub sp, sp, #1, lsl #12`
                    // 开的是 4096 字节的帧；不折进去，帧大小、sret 槽位移全错。寄存器后面的
                    // `lsl #k`（移位寄存器操作数）不在这里处理。
                    var immediate = unchecked((ulong)operand.Immediate.Value);
                    if (index + 1 < list.Count
                        && TryImmediateShift(list[index + 1], out var shift))
                    {
                        immediate <<= shift;
                        index++;
                    }

                    values.Add(Constant(immediate, immediateWidth, evidence));
                    break;
                }

                case OperandKind.Memory when operand.Memory is not null:
                    ReadMemoryOperand(operand.Memory, evidence, values);
                    break;

                case OperandKind.Condition:
                    values.Add(ReadFlags(evidence));
                    break;

                case OperandKind.Other when !string.IsNullOrWhiteSpace(operand.Text):
                {
                    var trimmed = operand.Text.Trim();
                    if (trimmed.Contains('{', StringComparison.Ordinal)
                        && trimmed.Contains('}', StringComparison.Ordinal))
                    {
                        foreach (var listed in Arm64LiftSemantics.ParseVectorRegisterListFromText(trimmed))
                        {
                            values.Add(ReadRegister(listed, evidence));
                        }
                    }
                    else if (trimmed is "#0.0" or "#-0.0" or "0.0")
                    {
                        var floatWidth = InferFloatImmediateWidth(list, index);
                        var bits = trimmed == "#-0.0"
                            ? floatWidth switch
                            {
                                16 => 0x8000UL,
                                32 => 0x80000000UL,
                                _ => 0x8000000000000000UL
                            }
                            : 0UL;
                        values.Add(Constant(bits, floatWidth, evidence, MachineValueShape.Float(floatWidth, floatWidth)));
                    }

                    break;
                }
            }
        }

        return values.ToImmutable();
    }

    private static int InferFloatImmediateWidth(IReadOnlyList<Operand> operands, int currentIndex)
    {
        for (var i = currentIndex - 1; i >= 0; i--)
        {
            if (operands[i].Register is { Class: RegisterClass.Vector } vector)
            {
                if (vector.ElementWidth is 16 or 32 or 64)
                {
                    return vector.ElementWidth;
                }

                if (vector.Width is 16 or 32 or 64)
                {
                    return vector.Width;
                }
            }
        }

        return 32;
    }

    /// <summary>操作数里有没有「立即数 + <c>lsl #N</c>」这种已折进常数的修饰。</summary>
    public static bool HasImmediateShift(IEnumerable<Operand> operands)
    {
        Operand? previous = null;
        foreach (var operand in operands)
        {
            if (previous is { Kind: OperandKind.Immediate } && TryImmediateShift(operand, out _))
            {
                return true;
            }

            previous = operand;
        }

        return false;
    }

    /// <summary>
    /// 提取数据处理/比较指令尾部“寄存器 + 移位/扩展修饰”（如 <c>add x0, x1, w2, sxtw #2</c>）为结构化 <see cref="OperandModifier"/>，
    /// 避免下游 SSA/分析趟靠解析 <c>operand-text</c> 字符串猜测修饰。
    /// </summary>
    public static OperandModifier ExtractRegisterModifier(ImmutableArray<Operand> operands)
    {
        if (operands.Length < 3)
        {
            return OperandModifier.None;
        }

        var last = operands[^1];
        var previous = operands[^2];
        if (last.Kind != OperandKind.Other
            || previous.Kind != OperandKind.Register
            || previous.Register is not { Class: RegisterClass.GeneralPurpose or RegisterClass.Zero })
        {
            return OperandModifier.None;
        }

        if (last.Modifier.Kind != OperandShiftKind.None)
        {
            return last.Modifier.IsNone ? OperandModifier.None : last.Modifier;
        }

        if (string.IsNullOrWhiteSpace(last.Text))
        {
            return OperandModifier.None;
        }

        var trimmed = last.Text.Trim().ToLowerInvariant();
        var space = trimmed.IndexOf(' ');
        var name = space < 0 ? trimmed : trimmed[..space];
        var kind = name switch
        {
            "lsl" => OperandShiftKind.Lsl,
            "lsr" => OperandShiftKind.Lsr,
            "asr" => OperandShiftKind.Asr,
            "ror" => OperandShiftKind.Ror,
            "msl" => OperandShiftKind.Msl,
            "sxtb" => OperandShiftKind.Sxtb,
            "sxth" => OperandShiftKind.Sxth,
            "sxtw" => OperandShiftKind.Sxtw,
            "sxtx" => OperandShiftKind.Sxtx,
            "uxtb" => OperandShiftKind.Uxtb,
            "uxth" => OperandShiftKind.Uxth,
            "uxtw" => OperandShiftKind.Uxtw,
            "uxtx" => OperandShiftKind.Uxtx,
            _ => OperandShiftKind.None
        };
        if (kind == OperandShiftKind.None)
        {
            return OperandModifier.None;
        }

        var amount = 0;
        if (space >= 0)
        {
            var rest = trimmed[(space + 1)..].Trim();
            if (!rest.StartsWith('#'))
            {
                return OperandModifier.None;
            }

            var number = rest[1..].Trim();
            var parsed = number.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                ? int.TryParse(number[2..], System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out amount)
                : int.TryParse(number, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out amount);
            if (!parsed || amount is < 0 or > 63)
            {
                return OperandModifier.None;
            }
        }

        return kind == OperandShiftKind.Lsl && amount == 0
            ? OperandModifier.None
            : new OperandModifier(kind, amount);
    }

    /// <summary>紧跟在立即数后面的 <c>lsl #N</c> 修饰（0 &lt; N &lt; 64）。</summary>
    private static bool TryImmediateShift(Operand operand, out int shift)
    {
        shift = 0;
        if (operand.Modifier.Kind == OperandShiftKind.Lsl && operand.Modifier.Amount is > 0 and < 64)
        {
            shift = operand.Modifier.Amount;
            return true;
        }

        if (operand.Kind != OperandKind.Other || string.IsNullOrWhiteSpace(operand.Text))
        {
            return false;
        }

        var text = operand.Text.Trim();
        if (!text.StartsWith("lsl", StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        var marker = text.IndexOf('#');
        if (marker < 0)
        {
            return false;
        }

        var number = text[(marker + 1)..].Trim();
        var parsed = number.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? int.TryParse(
                number[2..],
                System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture,
                out shift)
            : int.TryParse(
                number,
                System.Globalization.NumberStyles.Integer,
                System.Globalization.CultureInfo.InvariantCulture,
                out shift);
        return parsed && shift is > 0 and < 64;
    }

    public static MachineValueShape ShapeForRegister(Register register) =>
        register.Class switch
        {
            RegisterClass.GeneralPurpose or RegisterClass.Zero =>
                MachineValueShape.Integer(register.Width, 64),
            RegisterClass.StackPointer =>
                MachineValueShape.Address(64, register.Width),
            RegisterClass.Flags =>
                MachineValueShape.Flags(4),
            RegisterClass.Vector when register.ElementCount > 1 || register.ElementIndex is not null =>
                MachineValueShape.SimdVector(
                    register.ElementWidth,
                    register.ElementCount,
                    register.Width is 64 or 128 ? register.Width : 128,
                    register.ElementIndex),
            RegisterClass.Vector when register.ElementCount == 1 && register.ElementWidth > 0 =>
                MachineValueShape.SimdVector(
                    register.ElementWidth,
                    1,
                    register.Width is 64 or 128 ? register.Width : 64),
            RegisterClass.Vector when register.Width is 8 or 16 or 32 or 64 =>
                MachineValueShape.Float(register.Width, 128),
            RegisterClass.Vector =>
                MachineValueShape.SimdVector(0, 0, 128),
            _ => MachineValueShape.Unknown
        };

    public ValueId ReadRegister(Register register, EvidenceSet evidence)
    {
        if (register.IsZero)
        {
            return Constant(0, register.Width, evidence, MachineValueShape.Integer(register.Width, 64));
        }

        var key = register.CanonicalName;
        var shape = ShapeForRegister(register);
        if (_registers.TryGetValue(key, out var value))
        {
            if (register.Class == RegisterClass.GeneralPurpose
                && register.Width == 64
                && Method.Values.TryGetValue(value, out var existing)
                && existing.Kind == MachineValueKind.OperationResult
                && existing.Width == 32)
            {
                return GetOrEmitZeroExtend(value, 64, evidence);
            }

            // 同块先读窄视图（如 `cbz w0` / `str s0`）再读宽视图（如 `ldr x1, [x0, #16]` / `str q0`）时，
            // 若该值仍是块入口 live-in `RegisterInput`，提升其位宽避免窄首读污染后续宽读。
            Method.WidenRegisterInput(value, Math.Max(register.Width, 1), shape);
            return value;
        }

        value = NewValue(
            Math.Max(register.Width, 1),
            MachineValueKind.RegisterInput,
            register: key,
            evidence: evidence,
            shape: shape);
        _registers[key] = value;
        return value;
    }

    public ValueId ReadSpeculativeRegister(
        Register register,
        EvidenceSet evidence,
        out bool isSpeculative)
    {
        if (register.IsZero)
        {
            isSpeculative = false;
            return Constant(0, register.Width, evidence, MachineValueShape.Integer(register.Width, 64));
        }

        var key = register.CanonicalName;
        if (_registers.TryGetValue(key, out var existing))
        {
            isSpeculative = _clobberValues.Contains(existing);
            return existing;
        }

        isSpeculative = true;
        return NewValue(
            Math.Max(register.Width, 1),
            MachineValueKind.RegisterInput,
            register: key,
            reason: "abi.may-use",
            evidence: evidence,
            shape: ShapeForRegister(register));
    }

    private ValueId GetOrEmitZeroExtend(ValueId source, int targetWidth, EvidenceSet evidence)
    {
        if (_zeroExtensions.TryGetValue((source, targetWidth), out var cached))
        {
            return cached;
        }

        var opId = NextOperation();
        var extended = NewValue(
            targetWidth,
            MachineValueKind.OperationResult,
            register: null,
            definition: opId,
            reason: "w-to-x.zero-extend",
            evidence: evidence,
            shape: MachineValueShape.Integer(targetWidth, 64));
        var attributes = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = "zero-extend",
            ["mnemonic"] = "uxtw",
            ["defines"] = $"value:{extended.Id}",
            ["synthetic-micro-op"] = "true"
        };
        EmitPreOperation(MachineOperation.Create(
            opId,
            CurrentAddress,
            0,
            "uxtw",
            MachineOpcode.ZeroExtend,
            [source],
            [extended],
            attributes: attributes,
            evidence: evidence));
        _zeroExtensions[(source, targetWidth)] = extended;
        return extended;
    }

    public ValueId ReadFlags(EvidenceSet evidence)
    {
        var flags = new Register("nzcv", 4, RegisterClass.Flags);
        return ReadRegister(flags, evidence);
    }

    public ValueId Constant(ulong value, int width, EvidenceSet evidence, MachineValueShape? shape = null) =>
        NewValue(
            width,
            MachineValueKind.Constant,
            constant: value,
            evidence: evidence,
            shape: shape ?? MachineValueShape.Integer(width, width));

    public ImmutableArray<ValueId> WriteRegisters(
        IEnumerable<Register> registers,
        OperationId definition,
        EvidenceSet evidence)
    {
        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        foreach (var register in registers)
        {
            if (register.IsZero)
            {
                continue;
            }

            var value = NewValue(
                Math.Max(register.Width, 1),
                MachineValueKind.OperationResult,
                register: register.CanonicalName,
                definition: definition,
                evidence: evidence,
                shape: ShapeForRegister(register));
            _registers[register.CanonicalName] = value;
            outputs.Add(value);
        }

        return outputs.ToImmutable();
    }

    public ValueId WriteFlags(OperationId definition, EvidenceSet evidence)
    {
        var outputs = WriteRegisters(
            [new Register("nzcv", 4, RegisterClass.Flags)],
            definition,
            evidence);
        return outputs[0];
    }

    /// <summary>AAPCS64 里调用不保值的寄存器：x0–x18、x30（<c>bl</c> 写 LR）、v0–v7、v16–v31 与 NZCV。</summary>
    public static ImmutableArray<Register> CallerSavedRegisters { get; } =
    [
        .. Enumerable.Range(0, 19)
            .Select(index => new Register($"x{index}", 64, RegisterClass.GeneralPurpose, index))
            .Append(new Register("x30", 64, RegisterClass.GeneralPurpose, 30))
            .Concat(Enumerable.Range(0, 8)
                .Select(index => new Register($"v{index}", 128, RegisterClass.Vector, index)))
            .Concat(Enumerable.Range(16, 16)
                .Select(index => new Register($"v{index}", 128, RegisterClass.Vector, index)))
            .Append(new Register("nzcv", 4, RegisterClass.Flags))
    ];

    /// <summary>
    /// AAPCS64 §6.1.2：v8–v15 仅低 64 位（<c>d8–d15</c>）为 callee-saved，高 64 位（<c>[127:64]</c>）为 caller-saved。
    /// 调用不可把整颗 v8–v15 杀掉（否则会破坏跨调用存活的 double/float/Vector2），但高 64 位 lane 在调用后不再保值。
    /// </summary>
    public static ImmutableArray<Register> CalleeSavedLow64VectorRegisters { get; } =
    [
        .. Enumerable.Range(8, 8)
            .Select(index => new Register($"v{index}", 64, RegisterClass.Vector, index))
    ];

    public ImmutableArray<ValueId> ClobberCallerSaved(
        OperationId definition,
        EvidenceSet evidence)
    {
        var values = WriteRegisters(CallerSavedRegisters, definition, evidence);
        for (var i = 0; i < CallerSavedRegisters.Length && i < values.Length; i++)
        {
            if (CallerSavedRegisters[i].CanonicalName is not ("x0" or "v0"))
            {
                _clobberValues.Add(values[i]);
            }
        }

        return values;
    }

    public static readonly ImmutableArray<string> CallArgumentNames =
    [
        .. Enumerable.Range(0, 8).Select(index => $"x{index}"),
        .. Enumerable.Range(0, 8).Select(index => $"v{index}"),
        "x8"
    ];

    public ImmutableArray<ValueId> ReadCallArguments(EvidenceSet evidence) =>
        ReadCallArguments(evidence, out _);

    public ImmutableArray<ValueId> ReadCallArguments(EvidenceSet evidence, out uint speculativeMask)
    {
        speculativeMask = 0;
        var builder = ImmutableArray.CreateBuilder<ValueId>(17);
        var slot = 0;
        foreach (var register in Enumerable.Range(0, 8)
            .Select(index => new Register($"x{index}", 64, RegisterClass.GeneralPurpose, index))
            .Concat(Enumerable.Range(0, 8)
                .Select(index => new Register($"v{index}", 128, RegisterClass.Vector, index)))
            .Append(new Register("x8", 64, RegisterClass.GeneralPurpose, 8)))
        {
            var value = ReadSpeculativeRegister(register, evidence, out var isSpeculative);
            if (isSpeculative && slot < 32)
            {
                speculativeMask |= 1u << slot;
            }

            builder.Add(value);
            slot++;
        }

        return builder.ToImmutable();
    }

    public ImmutableArray<ValueId> ClobberAll(
        OperationId definition,
        EvidenceSet evidence)
    {
        var registers = Enumerable.Range(0, 31)
            .Select(index => new Register($"x{index}", 64, RegisterClass.GeneralPurpose, index))
            .Append(new Register("sp", 64, RegisterClass.StackPointer, 31))
            .Concat(Enumerable.Range(0, 32)
                .Select(index => new Register($"v{index}", 128, RegisterClass.Vector, index)))
            .Append(new Register("nzcv", 4, RegisterClass.Flags));
        return WriteRegisters(registers, definition, evidence);
    }

    public static EvidenceSet EvidenceFor(DecodedInstruction instruction, string family, int pairElementBytes = 0) =>
        new(
        [
            EvidenceRef.Instruction(
                instruction.Address,
                instruction.Size,
                $"arm64.lift.{family}",
                $"{instruction.Mnemonic} 逐指令提升") with { PairElementBytes = pairElementBytes }
        ]);

    public static MemoryRegion GetMemoryRegion(DecodedInstruction instruction)
    {
        var memory = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Memory)
            ?.Memory;
        if (memory?.Base?.Class == RegisterClass.StackPointer)
        {
            return MemoryRegion.Stack;
        }

        return memory?.Base is null ? MemoryRegion.Global : MemoryRegion.UnknownHeap;
    }

    private void ReadMemoryOperand(
        MemoryOperand memory,
        EvidenceSet evidence,
        ImmutableArray<ValueId>.Builder values)
    {
        if (memory.Base is not null)
        {
            values.Add(ReadRegister(memory.Base, evidence));
        }

        if (memory.Index is not null)
        {
            values.Add(ReadRegister(memory.Index, evidence));
        }

        if (memory.Displacement != 0)
        {
            values.Add(Constant(unchecked((ulong)memory.Displacement), 64, evidence));
        }
    }

    private ValueId NewValue(
        int width,
        MachineValueKind kind,
        ulong? constant = null,
        string? register = null,
        OperationId? definition = null,
        string? reason = null,
        EvidenceSet? evidence = null,
        MachineValueShape shape = default)
    {
        var id = new ValueId(_nextValue++);
        Method.AddValue(new MachineValue(
            id,
            width,
            kind,
            constant,
            register,
            definition,
            reason,
            evidence)
        {
            Shape = shape
        });
        return id;
    }
}
