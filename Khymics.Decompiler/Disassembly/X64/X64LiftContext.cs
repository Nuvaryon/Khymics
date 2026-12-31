using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

internal sealed class X64LiftContext(MachineMethod method, bool returnsVoid = false)
{
    public bool ReturnsVoid { get; } = returnsVoid;
    private readonly Dictionary<string, ValueId> _registers = new(StringComparer.Ordinal);
    private readonly HashSet<ValueId> _clobberValues = [];
    private readonly Dictionary<(ValueId Source, int TargetWidth), ValueId> _zeroExtensions = [];
    private readonly List<MachineOperation> _pendingPreOperations = [];
    private readonly List<MachineOperation> _pendingPostOperations = [];
    private readonly int[] _incomingDefinedWidths = new int[16];
    private readonly int[] _incomingMaxWidths = new int[16];
    private readonly int[] _initialLiveInReadWidths = new int[16];
    private readonly int[] _pendingFutureReadWidths = new int[16];
    private readonly int[] _methodSeedWidths = new int[16];
    private int _nextOperation;
    private int _nextValue;
    private int _nextMemory;
    private MemoryId _memory;

    public MachineMethod Method { get; } = method;

    public bool IsWin64 => TargetAbiSpec.From(Method.Abi).ShadowSpaceBytes > 0;

    public MemoryId Memory => _memory;

    public ulong CurrentAddress { get; set; }

    public void SetMethodSeedWidths(int[]? methodSeedWidths)
    {
        if (methodSeedWidths is not null)
        {
            Array.Copy(methodSeedWidths, _methodSeedWidths, Math.Min(methodSeedWidths.Length, _methodSeedWidths.Length));
        }
        else
        {
            Array.Clear(_methodSeedWidths);
        }
    }

    public void BeginBlock(
        int[]? incomingDefinedWidths = null,
        int[]? incomingMaxWidths = null,
        int[]? initialLiveInReadWidths = null)
    {
        _registers.Clear();
        _clobberValues.Clear();
        _zeroExtensions.Clear();
        _pendingPreOperations.Clear();
        _pendingPostOperations.Clear();
        Array.Clear(_pendingFutureReadWidths);
        if (incomingDefinedWidths is not null)
        {
            Array.Copy(incomingDefinedWidths, _incomingDefinedWidths, Math.Min(incomingDefinedWidths.Length, _incomingDefinedWidths.Length));
        }
        else
        {
            Array.Clear(_incomingDefinedWidths);
        }

        if (incomingMaxWidths is not null)
        {
            Array.Copy(incomingMaxWidths, _incomingMaxWidths, Math.Min(incomingMaxWidths.Length, _incomingMaxWidths.Length));
        }
        else
        {
            Array.Clear(_incomingMaxWidths);
        }

        if (initialLiveInReadWidths is not null)
        {
            Array.Copy(initialLiveInReadWidths, _initialLiveInReadWidths, Math.Min(initialLiveInReadWidths.Length, _initialLiveInReadWidths.Length));
        }
        else
        {
            Array.Clear(_initialLiveInReadWidths);
        }

        _memory = new MemoryId(_nextMemory++);
    }

    public void SetPendingFutureReadWidths(int[]? futureReadWidths)
    {
        if (futureReadWidths is not null)
        {
            Array.Copy(futureReadWidths, _pendingFutureReadWidths, Math.Min(futureReadWidths.Length, _pendingFutureReadWidths.Length));
        }
        else
        {
            Array.Clear(_pendingFutureReadWidths);
        }
    }

    private int IncomingDefinedWidthFor(Register register) =>
        register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and < 16 and not 4
            ? _incomingDefinedWidths[register.Index]
            : 0;

    private int IncomingMaxWidthFor(Register register) =>
        register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and < 16 and not 4
            ? _incomingMaxWidths[register.Index]
            : 0;

    private int InitialLiveInReadWidthFor(Register register) =>
        register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and < 16 and not 4
            ? _initialLiveInReadWidths[register.Index]
            : 0;

    private int MethodSeedWidthFor(Register register) =>
        register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and < 16 and not 4
            ? _methodSeedWidths[register.Index]
            : 0;

    private int FutureReadWidthFor(Register register) =>
        register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and < 16 and not 4
            ? _pendingFutureReadWidths[register.Index]
            : 0;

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

    public static MachineValueShape ShapeForRegister(Register register) =>
        register.Class switch
        {
            RegisterClass.GeneralPurpose => MachineValueShape.Integer(register.Width, 64),
            RegisterClass.StackPointer => MachineValueShape.Address(64, register.Width),
            RegisterClass.Flags => MachineValueShape.Flags(4),
            RegisterClass.Vector when register.Width is 32 or 64 => MachineValueShape.Float(register.Width, 128),
            RegisterClass.Vector => MachineValueShape.SimdVector(0, 0, Math.Max(128, register.Width)),
            _ => MachineValueShape.Unknown
        };

    public ValueId ReadRegister(Register register, EvidenceSet evidence)
    {
        var key = register.CanonicalName;
        var shape = ShapeForRegister(register);

        if (register is { Class: RegisterClass.GeneralPurpose, ElementIndex: 1, ElementWidth: 8 })
        {
            ValueId wideVal;
            var incomingHighDefW = IncomingDefinedWidthFor(register);
            var incomingHighMaxW = IncomingMaxWidthFor(register);
            if (_registers.TryGetValue(key, out var cur) && Method.Values.TryGetValue(cur, out var curVal))
            {
                if (curVal.Width >= 16)
                {
                    wideVal = cur;
                }
                else
                {
                    wideVal = GetOrEmitZeroExtend(cur, 16, evidence);
                }
            }
            else if (incomingHighDefW is > 0 and < 16)
            {
                var inReg = X64RegisterModel.Gpr(register.Index, incomingHighDefW, hasRex: incomingHighDefW > 8);
                var inVal = NewValue(
                    incomingHighDefW,
                    MachineValueKind.RegisterInput,
                    register: key,
                    evidence: evidence,
                    shape: ShapeForRegister(inReg));
                _registers[key] = inVal;
                wideVal = GetOrEmitZeroExtend(inVal, 16, evidence);
            }
            else if (incomingHighDefW >= 16)
            {
                var inReg = X64RegisterModel.Gpr(register.Index, incomingHighDefW, hasRex: true);
                wideVal = NewValue(
                    incomingHighDefW,
                    MachineValueKind.RegisterInput,
                    register: key,
                    evidence: evidence,
                    shape: ShapeForRegister(inReg));
                _registers[key] = wideVal;
            }
            else
            {
                var wideW = Math.Max(
                    16,
                    Math.Max(
                        incomingHighMaxW,
                        Math.Max(InitialLiveInReadWidthFor(register), MethodSeedWidthFor(register))));
                var wideReg = X64RegisterModel.Gpr(register.Index, wideW, hasRex: true);
                wideVal = NewValue(
                    wideW,
                    MachineValueKind.RegisterInput,
                    register: key,
                    evidence: evidence,
                    shape: ShapeForRegister(wideReg));
                _registers[key] = wideVal;
            }

            var subId = NextOperation();
            var highByteTemp = NewValue(
                8,
                MachineValueKind.OperationResult,
                register: null,
                definition: subId,
                reason: "gpr.high8.read",
                evidence: evidence,
                shape: shape);
            EmitPreOperation(MachineOperation.Create(
                subId,
                CurrentAddress,
                0,
                "x64.subpiece",
                MachineOpcode.Subpiece,
                [wideVal, Constant(1, 32, evidence)],
                [highByteTemp],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["offset"] = "1",
                    ["synthetic-micro-op"] = "true"
                },
                evidence: evidence));
            return highByteTemp;
        }

        if (_registers.TryGetValue(key, out var value))
        {
            if (register.Class == RegisterClass.GeneralPurpose
                && Method.Values.TryGetValue(value, out var existing)
                && existing.Width < register.Width)
            {
                if (existing.Kind == MachineValueKind.OperationResult)
                {
                    if (existing.Width == 32 && register.Width == 64)
                    {
                        return GetOrEmitZeroExtend(value, 64, evidence);
                    }

                    if (existing.Width < 32)
                    {
                        return GetOrEmitZeroExtend(value, register.Width, evidence);
                    }
                }
                else
                {
                    return GetOrEmitZeroExtend(value, register.Width, evidence);
                }
            }

            if (register.Class == RegisterClass.GeneralPurpose
                && register.Width < 64
                && Method.Values.TryGetValue(value, out var curValue)
                && curValue.Width > register.Width)
            {
                return EmitPartialTruncate(value, register.Width, evidence, shape);
            }

            if (register.Class != RegisterClass.GeneralPurpose)
            {
                Method.WidenRegisterInput(value, Math.Max(register.Width, 1), shape);
            }

            return value;
        }

        var incomingDefW = IncomingDefinedWidthFor(register);
        if (register.Class == RegisterClass.GeneralPurpose
            && register.ElementIndex is null
            && register.Index is >= 0 and < 16 and not 4)
        {
            if (incomingDefW > 0)
            {
                if (incomingDefW < register.Width)
                {
                    var inReg = X64RegisterModel.Gpr(register.Index, incomingDefW, hasRex: incomingDefW > 8);
                    var inVal = NewValue(
                        incomingDefW,
                        MachineValueKind.RegisterInput,
                        register: key,
                        evidence: evidence,
                        shape: ShapeForRegister(inReg));
                    _registers[key] = inVal;
                    return GetOrEmitZeroExtend(inVal, register.Width, evidence);
                }

                if (register.Width < 64 && incomingDefW > register.Width)
                {
                    var inReg = X64RegisterModel.Gpr(register.Index, incomingDefW, hasRex: incomingDefW > 8);
                    var inVal = NewValue(
                        incomingDefW,
                        MachineValueKind.RegisterInput,
                        register: key,
                        evidence: evidence,
                        shape: ShapeForRegister(inReg));
                    _registers[key] = inVal;
                    return EmitPartialTruncate(inVal, register.Width, evidence, shape);
                }
            }
            else
            {
                var seedW = Math.Max(
                    register.Width,
                    Math.Max(
                        IncomingMaxWidthFor(register),
                        Math.Max(InitialLiveInReadWidthFor(register), MethodSeedWidthFor(register))));
                if (seedW > register.Width)
                {
                    var seedReg = X64RegisterModel.Gpr(register.Index, seedW, hasRex: seedW > 8);
                    var inVal = NewValue(
                        seedW,
                        MachineValueKind.RegisterInput,
                        register: key,
                        evidence: evidence,
                        shape: ShapeForRegister(seedReg));
                    _registers[key] = inVal;
                    return EmitPartialTruncate(inVal, register.Width, evidence, shape);
                }
            }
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

    private ValueId EmitPartialTruncate(
        ValueId source,
        int targetWidth,
        EvidenceSet evidence,
        MachineValueShape shape)
    {
        var truncId = NextOperation();
        var truncTemp = NewValue(
            targetWidth,
            MachineValueKind.OperationResult,
            register: null,
            definition: truncId,
            reason: "gpr.partial.read",
            evidence: evidence,
            shape: shape);
        EmitPreOperation(MachineOperation.Create(
            truncId,
            CurrentAddress,
            0,
            "x64.trunc",
            MachineOpcode.Truncate,
            [source],
            [truncTemp],
            attributes: new Dictionary<string, string>(StringComparer.Ordinal)
            {
                ["synthetic-micro-op"] = "true"
            },
            evidence: evidence));
        return truncTemp;
    }

    public ValueId ReadSpeculativeRegister(
        Register register,
        EvidenceSet evidence,
        out bool isSpeculative)
    {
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
            reason: "r32-to-r64.zero-extend",
            evidence: evidence,
            shape: MachineValueShape.Integer(targetWidth, 64));
        var attributes = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = "zero-extend",
            ["mnemonic"] = "mov",
            ["defines"] = $"value:{extended.Id}",
            ["synthetic-micro-op"] = "true"
        };
        EmitPreOperation(MachineOperation.Create(
            opId,
            CurrentAddress,
            0,
            "movzext",
            MachineOpcode.ZeroExtend,
            [source],
            [extended],
            attributes: attributes,
            evidence: evidence));
        _zeroExtensions[(source, targetWidth)] = extended;
        return extended;
    }

    public ValueId ReadFlags(EvidenceSet evidence) => ReadRegister(X64RegisterModel.Rflags, evidence);

    public ValueId Constant(ulong value, int width, EvidenceSet evidence, MachineValueShape? shape = null) =>
        NewValue(
            width,
            MachineValueKind.Constant,
            constant: value,
            evidence: evidence,
            shape: shape ?? MachineValueShape.Integer(width, Math.Max(width, 64)));

    public ValueId AllocateTemp(
        int width,
        OperationId definition,
        EvidenceSet evidence,
        MachineValueShape shape,
        string? reason = null) =>
        NewValue(
            width,
            MachineValueKind.OperationResult,
            definition: definition,
            reason: reason,
            evidence: evidence,
            shape: shape);

    public ImmutableArray<ValueId> WriteRegisters(
        IEnumerable<Register> registers,
        OperationId definition,
        EvidenceSet evidence)
    {
        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        foreach (var register in registers)
        {
            var key = register.CanonicalName;
            var isHighByte = register is { Class: RegisterClass.GeneralPurpose, ElementIndex: 1, ElementWidth: 8 };
            var isLowPartial = !isHighByte
                && register is { Class: RegisterClass.GeneralPurpose, Width: < 32, ElementIndex: null }
                && register.Index is >= 0 and < 16 and not 4;

            if (isHighByte || isLowPartial)
            {
                var curLiveWidth = _registers.TryGetValue(key, out var prevId)
                    && Method.Values.TryGetValue(prevId, out var prevVal)
                        ? prevVal.Width
                        : 0;
                var inDefWidth = IncomingDefinedWidthFor(register);
                var inMaxWidth = IncomingMaxWidthFor(register);
                var futWidth = FutureReadWidthFor(register);
                var seedWidth = curLiveWidth == 0 && inDefWidth == 0 ? MethodSeedWidthFor(register) : 0;
                var baseWidth = curLiveWidth > 0
                    ? curLiveWidth
                    : Math.Max(inDefWidth, Math.Max(inMaxWidth, seedWidth));
                var cappedFutWidth = (curLiveWidth == 32 || (curLiveWidth == 0 && inDefWidth == 32)) && futWidth > 32
                    ? 32
                    : futWidth;
                var wideWidth = isHighByte
                    ? Math.Max(16, Math.Max(baseWidth, cappedFutWidth))
                    : Math.Max(baseWidth, cappedFutWidth);

                if (isHighByte || wideWidth > register.Width)
                {
                    var bitOffset = isHighByte ? 8 : 0;
                    var wideReg = X64RegisterModel.Gpr(register.Index, wideWidth, hasRex: true);
                    var wideShape = ShapeForRegister(wideReg);

                    var tmpVal = NewValue(
                        register.Width,
                        MachineValueKind.OperationResult,
                        register: null,
                        definition: definition,
                        reason: isHighByte ? "gpr.high8.tmp" : "gpr.partial.tmp",
                        evidence: evidence,
                        shape: ShapeForRegister(register));
                    outputs.Add(tmpVal);

                    ValueId oldWide;
                    if (_registers.TryGetValue(key, out var existingId)
                        && Method.Values.TryGetValue(existingId, out var existingVal))
                    {
                        if (existingVal.Width == wideWidth)
                        {
                            oldWide = existingId;
                        }
                        else
                        {
                            var extOldId = NextOperation();
                            oldWide = AllocateTemp(wideWidth, extOldId, evidence, wideShape, "gpr.partial.widen-old");
                            EmitPostOperation(MachineOperation.Create(
                                extOldId,
                                CurrentAddress,
                                0,
                                "movzext",
                                MachineOpcode.ZeroExtend,
                                [existingId],
                                [oldWide],
                                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                                {
                                    ["synthetic-micro-op"] = "true"
                                },
                                evidence: evidence));
                        }
                    }
                    else if (inDefWidth > 0 && inDefWidth < wideWidth)
                    {
                        var oldNarrow = NewValue(
                            inDefWidth,
                            MachineValueKind.RegisterInput,
                            register: key,
                            evidence: evidence,
                            shape: ShapeForRegister(X64RegisterModel.Gpr(register.Index, inDefWidth, hasRex: inDefWidth > 8)));
                        var extOldId = NextOperation();
                        oldWide = AllocateTemp(wideWidth, extOldId, evidence, wideShape, "gpr.partial.widen-old");
                        EmitPostOperation(MachineOperation.Create(
                            extOldId,
                            CurrentAddress,
                            0,
                            "movzext",
                            MachineOpcode.ZeroExtend,
                            [oldNarrow],
                            [oldWide],
                            attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                            {
                                ["synthetic-micro-op"] = "true"
                            },
                            evidence: evidence));
                    }
                    else
                    {
                        oldWide = NewValue(wideWidth, MachineValueKind.RegisterInput, register: key, evidence: evidence, shape: wideShape);
                    }

                    var widthMask = wideWidth == 64 ? ulong.MaxValue : ((1UL << wideWidth) - 1UL);
                    var fieldMask = ((1UL << register.Width) - 1UL) << bitOffset;
                    var clearMask = (~fieldMask) & widthMask;

                    var andId = NextOperation();
                    var cleared = AllocateTemp(wideWidth, andId, evidence, wideShape, "gpr.partial.clear");
                    EmitPostOperation(MachineOperation.Create(
                        andId,
                        CurrentAddress,
                        0,
                        "and",
                        MachineOpcode.And,
                        [oldWide, Constant(clearMask, wideWidth, evidence)],
                        [cleared],
                        attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                        {
                            ["synthetic-micro-op"] = "true"
                        },
                        evidence: evidence));

                    var zextId = NextOperation();
                    var extTmp = AllocateTemp(wideWidth, zextId, evidence, wideShape, "gpr.partial.zext");
                    EmitPostOperation(MachineOperation.Create(
                        zextId,
                        CurrentAddress,
                        0,
                        "movzext",
                        MachineOpcode.ZeroExtend,
                        [tmpVal],
                        [extTmp],
                        attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                        {
                            ["synthetic-micro-op"] = "true"
                        },
                        evidence: evidence));

                    var inserted = extTmp;
                    if (bitOffset > 0)
                    {
                        var shlId = NextOperation();
                        inserted = AllocateTemp(wideWidth, shlId, evidence, wideShape, "gpr.partial.shift");
                        EmitPostOperation(MachineOperation.Create(
                            shlId,
                            CurrentAddress,
                            0,
                            "shl",
                            MachineOpcode.ShiftLeft,
                            [extTmp, Constant((ulong)bitOffset, wideWidth, evidence)],
                            [inserted],
                            attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                            {
                                ["synthetic-micro-op"] = "true"
                            },
                            evidence: evidence));
                    }

                    var orId = NextOperation();
                    var mergedOut = NewValue(
                        wideWidth,
                        MachineValueKind.OperationResult,
                        register: key,
                        definition: orId,
                        reason: "gpr.partial.merge",
                        evidence: evidence,
                        shape: wideShape);
                    EmitPostOperation(MachineOperation.Create(
                        orId,
                        CurrentAddress,
                        0,
                        "or",
                        MachineOpcode.Or,
                        [cleared, inserted],
                        [mergedOut],
                        attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                        {
                            ["synthetic-micro-op"] = "true"
                        },
                        evidence: evidence));
                    _registers[key] = mergedOut;
                    continue;
                }
            }

            var value = NewValue(
                Math.Max(register.Width, 1),
                MachineValueKind.OperationResult,
                register: key,
                definition: definition,
                evidence: evidence,
                shape: ShapeForRegister(register));
            _registers[key] = value;
            outputs.Add(value);
        }

        return outputs.ToImmutable();
    }

    public ValueId WriteFlags(OperationId definition, EvidenceSet evidence) =>
        WriteRegisters([X64RegisterModel.Rflags], definition, evidence)[0];

    public ImmutableArray<ValueId> ClobberCallerSaved(
        OperationId definition,
        EvidenceSet evidence)
    {
        var abi = X64AbiClassifier.For(Method.Abi);
        var callerSaved = abi.CallerSavedRegisters;
        var values = WriteRegisters(callerSaved, definition, evidence);
        for (var i = 0; i < callerSaved.Count && i < values.Length; i++)
        {
            var name = callerSaved[i].CanonicalName;
            var keep = IsWin64
                ? name is "rax" or "xmm0"
                : name is "rax" or "rdx" or "xmm0" or "xmm1";
            if (!keep)
            {
                _clobberValues.Add(values[i]);
            }
        }

        return values;
    }

    public ImmutableArray<ValueId> ReadCallArguments(EvidenceSet evidence, out uint speculativeMask)
    {
        speculativeMask = 0;
        var abi = X64AbiClassifier.For(Method.Abi);
        var argRegs = abi.CallArgumentRegisters;
        var builder = ImmutableArray.CreateBuilder<ValueId>(argRegs.Count);
        for (var i = 0; i < argRegs.Count; i++)
        {
            var value = ReadSpeculativeRegister(argRegs[i], evidence, out var isSpec);
            if (isSpec && i < 32)
            {
                speculativeMask |= 1u << i;
            }

            builder.Add(value);
        }

        return builder.ToImmutable();
    }

    public static EvidenceSet EvidenceFor(DecodedInstruction instruction, string family) =>
        new(
        [
            EvidenceRef.Instruction(
                instruction.Address,
                instruction.Size,
                $"x64.lift.{family}",
                $"{instruction.Mnemonic} 逐指令提升")
        ]);

    public static MemoryRegion GetMemoryRegion(MemoryOperand? memory)
    {
        if (memory?.Base?.Class == RegisterClass.StackPointer)
        {
            return MemoryRegion.Stack;
        }

        if (memory?.Base?.CanonicalName == "rip" || memory?.Base is null)
        {
            return MemoryRegion.Global;
        }

        return MemoryRegion.UnknownHeap;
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
