using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal sealed class Arm32LiftContext(
    MachineMethod method,
    Func<ulong, uint?>? readInstruction = null,
    Func<ulong, EmptyRetCallKind>? classifyEmptyRet = null,
    bool returnsVoid = false)
{
    public Func<ulong, uint?>? ReadInstruction { get; } = readInstruction;

    public Func<ulong, EmptyRetCallKind>? ClassifyEmptyRet { get; } = classifyEmptyRet;

    public bool ReturnsVoid { get; } = returnsVoid;

    private readonly Dictionary<string, ValueId> _registers = new(StringComparer.Ordinal);
    private readonly HashSet<ValueId> _clobberValues = [];
    private readonly HashSet<int> _dirtySFromD = [];
    private readonly HashSet<int> _dirtyDFromS = [];
    private readonly List<MachineOperation> _pendingPreOperations = [];
    private readonly List<MachineOperation> _pendingPostOperations = [];
    private int _nextOperation;
    private int _nextValue;
    private int _nextMemory;
    private MemoryId _memory;

    public MachineMethod Method { get; } = method;

    public MemoryId Memory => _memory;

    public ulong CurrentAddress { get; set; }

    public bool HasPendingPostOperations => _pendingPostOperations.Count > 0;

    public void SeedDirtySFromD(uint mask)
    {
        for (var i = 0; i < 32; i++)
        {
            if ((mask & (1u << i)) != 0)
            {
                _dirtySFromD.Add(i);
            }
        }
    }

    public ImmutableArray<MachineOperation> FlushDirtyDFromS(ushort dMaskToFlush, ulong address, EvidenceSet evidence)
    {
        if (_dirtyDFromS.Count == 0 || dMaskToFlush == 0)
        {
            return [];
        }

        ImmutableArray<MachineOperation>.Builder? flushed = null;
        for (var dIdx = 0; dIdx < 16; dIdx++)
        {
            if ((dMaskToFlush & (1 << dIdx)) == 0 || !_dirtyDFromS.Remove(dIdx))
            {
                continue;
            }

            var sLo = ResolveSingleForDAssembly(dIdx, dIdx * 2, 0UL, address, evidence, flushed ??= ImmutableArray.CreateBuilder<MachineOperation>());
            var sHi = ResolveSingleForDAssembly(dIdx, dIdx * 2 + 1, 4UL, address, evidence, flushed);

            var dReg = Arm32RegisterModel.D(dIdx);
            var opId = NextOperation();
            var dOut = NewValue(
                64,
                MachineValueKind.OperationResult,
                register: dReg.CanonicalName,
                definition: opId,
                reason: "vfp.s-to-d.alias",
                evidence: evidence,
                shape: MachineValueShape.Float(64, 64));
            flushed.Add(MachineOperation.Create(
                opId,
                address,
                0,
                "vfp.piece",
                MachineOpcode.Piece,
                [sHi, sLo],
                [dOut],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["synthetic-micro-op"] = "true"
                },
                evidence: evidence));
            _registers[dReg.CanonicalName] = dOut;
        }

        return flushed is null ? [] : flushed.ToImmutable();
    }

    public void BeginBlock()
    {
        _registers.Clear();
        _clobberValues.Clear();
        _dirtySFromD.Clear();
        _dirtyDFromS.Clear();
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

    public static MachineValueShape ShapeForRegister(Register register) =>
        register.Class switch
        {
            RegisterClass.GeneralPurpose => MachineValueShape.Integer(32, 32),
            RegisterClass.StackPointer => MachineValueShape.Address(32, 32),
            RegisterClass.Flags => MachineValueShape.Flags(4),
            RegisterClass.Vector when register.Width <= 64 => MachineValueShape.Float(register.Width, 64),
            RegisterClass.Vector => MachineValueShape.SimdVector(0, 0, 128),
            _ => MachineValueShape.Unknown
        };

    public ValueId ReadRegister(Register register, EvidenceSet evidence)
    {
        SyncVfpAliasBeforeRead(register, evidence);

        var key = register.CanonicalName;
        var shape = ShapeForRegister(register);
        if (_registers.TryGetValue(key, out var existing))
        {
            Method.WidenRegisterInput(existing, Math.Max(register.Width, 1), shape);
            return existing;
        }

        var value = NewValue(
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
        SyncVfpAliasBeforeRead(register, evidence);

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

    public ValueId ReadFlags(EvidenceSet evidence) => ReadRegister(Arm32RegisterModel.Cpsr, evidence);

    public ValueId Constant(ulong value, int width, EvidenceSet evidence, MachineValueShape? shape = null) =>
        NewValue(
            width,
            MachineValueKind.Constant,
            constant: value,
            evidence: evidence,
            shape: shape ?? MachineValueShape.Integer(width, Math.Max(width, 32)));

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
            var value = NewValue(
                Math.Max(register.Width, 1),
                MachineValueKind.OperationResult,
                register: register.CanonicalName,
                definition: definition,
                evidence: evidence,
                shape: ShapeForRegister(register));
            _registers[register.CanonicalName] = value;
            UpdateVfpAliasOnWrite(register);
            outputs.Add(value);
        }

        return outputs.ToImmutable();
    }

    public ValueId WriteFlags(OperationId definition, EvidenceSet evidence)
    {
        var outputs = WriteRegisters([Arm32RegisterModel.Cpsr], definition, evidence);
        return outputs[0];
    }

    public ValueId WriteFpscr(OperationId definition, EvidenceSet evidence)
    {
        var outputs = WriteRegisters([Arm32RegisterModel.Fpscr], definition, evidence);
        return outputs[0];
    }

    public ImmutableArray<ValueId> ReadOperands(
        IEnumerable<Operand> operands,
        EvidenceSet evidence,
        int immediateWidth = 32)
    {
        var values = ImmutableArray.CreateBuilder<ValueId>();
        foreach (var operand in operands)
        {
            switch (operand.Kind)
            {
                case OperandKind.Register when operand.Register is not null:
                    values.Add(ReadRegister(operand.Register, evidence));
                    break;
                case OperandKind.RegisterList when !operand.RegisterList.IsDefaultOrEmpty:
                    foreach (var reg in operand.RegisterList)
                    {
                        values.Add(ReadRegister(reg, evidence));
                    }
                    break;
                case OperandKind.Immediate when operand.Immediate is not null:
                    values.Add(Constant(unchecked((ulong)operand.Immediate.Value), immediateWidth, evidence));
                    break;
                case OperandKind.Memory when operand.Memory is not null:
                    if (operand.Memory.Base is not null)
                    {
                        values.Add(ReadRegister(operand.Memory.Base, evidence));
                    }

                    if (operand.Memory.Index is not null)
                    {
                        values.Add(ReadRegister(operand.Memory.Index, evidence));
                    }
                    break;
                case OperandKind.Condition:
                    values.Add(ReadFlags(evidence));
                    break;
            }
        }

        return values.ToImmutable();
    }

    public static ImmutableArray<Register> CallerSavedRegisters { get; } =
    [
        Arm32RegisterModel.Gpr(0),
        Arm32RegisterModel.Gpr(1),
        Arm32RegisterModel.Gpr(2),
        Arm32RegisterModel.Gpr(3),
        Arm32RegisterModel.Gpr(12),
        Arm32RegisterModel.Lr,
        .. Enumerable.Range(0, 16).Select(Arm32RegisterModel.S),
        .. Enumerable.Range(0, 8).Select(Arm32RegisterModel.D),
        .. Enumerable.Range(16, 16).Select(Arm32RegisterModel.D),
        Arm32RegisterModel.Cpsr
    ];

    public ImmutableArray<ValueId> ClobberCallerSaved(
        OperationId definition,
        EvidenceSet evidence)
    {
        var values = WriteRegisters(CallerSavedRegisters, definition, evidence);
        for (var i = 0; i < CallerSavedRegisters.Length && i < values.Length; i++)
        {
            if (CallerSavedRegisters[i].CanonicalName is not ("r0" or "r1" or "s0" or "d0"))
            {
                _clobberValues.Add(values[i]);
            }
        }

        return values;
    }

    public ImmutableArray<ValueId> ReadCallArguments(EvidenceSet evidence, out uint speculativeMask)
    {
        speculativeMask = 0;
        var builder = ImmutableArray.CreateBuilder<ValueId>(20);
        var slot = 0;
        for (var i = 0; i < 4; i++)
        {
            var value = ReadSpeculativeRegister(Arm32RegisterModel.Gpr(i), evidence, out var isSpec);
            if (isSpec && slot < 32)
            {
                speculativeMask |= 1u << slot;
            }

            builder.Add(value);
            slot++;
        }

        for (var i = 0; i < 16; i++)
        {
            var value = ReadSpeculativeRegister(Arm32RegisterModel.S(i), evidence, out var isSpec);
            if (isSpec && slot < 32)
            {
                speculativeMask |= 1u << slot;
            }

            builder.Add(value);
            slot++;
        }

        return builder.ToImmutable();
    }

    public static EvidenceSet EvidenceFor(DecodedInstruction instruction, string family) =>
        new(
        [
            EvidenceRef.Instruction(
                instruction.Address,
                instruction.Size,
                $"arm32.lift.{family}",
                $"{instruction.Mnemonic} 逐指令提升")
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

        if (memory?.Base?.Index == 15)
        {
            return MemoryRegion.Global;
        }

        return memory?.Base is null ? MemoryRegion.Global : MemoryRegion.UnknownHeap;
    }

    private void UpdateVfpAliasOnWrite(Register register)
    {
        if (register.Class != RegisterClass.Vector || register.Index < 0)
        {
            return;
        }

        if (register.Width == 32 && register.Index is >= 0 and < 32)
        {
            _dirtySFromD.Remove(register.Index);
            _dirtyDFromS.Add(register.Index / 2);
        }
        else if (register.Width == 64 && register.Index is >= 0 and < 16)
        {
            _dirtyDFromS.Remove(register.Index);
            _dirtySFromD.Add(register.Index * 2);
            _dirtySFromD.Add(register.Index * 2 + 1);
        }
    }

    private void SyncVfpAliasBeforeRead(Register register, EvidenceSet evidence)
    {
        if (register.Class != RegisterClass.Vector || register.Index < 0)
        {
            return;
        }

        if (register.Width == 32 && register.Index is >= 0 and < 32 && _dirtySFromD.Remove(register.Index))
        {
            var dIdx = register.Index / 2;
            var dReg = Arm32RegisterModel.D(dIdx);
            if (!_registers.TryGetValue(dReg.CanonicalName, out var dVal))
            {
                dVal = NewValue(64, MachineValueKind.RegisterInput, register: dReg.CanonicalName, evidence: evidence, shape: ShapeForRegister(dReg));
                _registers[dReg.CanonicalName] = dVal;
            }

            {
                var byteOffset = (ulong)((register.Index % 2) * 4);
                var opId = NextOperation();
                var sOut = NewValue(
                    32,
                    MachineValueKind.OperationResult,
                    register: register.CanonicalName,
                    definition: opId,
                    reason: "vfp.d-to-s.alias",
                    evidence: evidence,
                    shape: MachineValueShape.Float(32, 64));
                EmitPreOperation(MachineOperation.Create(
                    opId,
                    CurrentAddress,
                    0,
                    "vfp.subpiece",
                    MachineOpcode.Subpiece,
                    [dVal, Constant(byteOffset, 32, evidence)],
                    [sOut],
                    attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                    {
                        ["offset"] = byteOffset.ToString(CultureInfo.InvariantCulture),
                        ["synthetic-micro-op"] = "true"
                    },
                    evidence: evidence));
                _registers[register.CanonicalName] = sOut;
                if (_clobberValues.Contains(dVal))
                {
                    _clobberValues.Add(sOut);
                }
            }
        }
        else if (register.Width == 64 && register.Index is >= 0 and < 16 && _dirtyDFromS.Remove(register.Index))
        {
            var sLo = ResolveSingleForDAssembly(register.Index, register.Index * 2, 0UL, CurrentAddress, evidence, flushedTarget: null);
            var sHi = ResolveSingleForDAssembly(register.Index, register.Index * 2 + 1, 4UL, CurrentAddress, evidence, flushedTarget: null);

            var opId = NextOperation();
            var dOut = NewValue(
                64,
                MachineValueKind.OperationResult,
                register: register.CanonicalName,
                definition: opId,
                reason: "vfp.s-to-d.alias",
                evidence: evidence,
                shape: MachineValueShape.Float(64, 64));
            EmitPreOperation(MachineOperation.Create(
                opId,
                CurrentAddress,
                0,
                "vfp.piece",
                MachineOpcode.Piece,
                [sHi, sLo],
                [dOut],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["synthetic-micro-op"] = "true"
                },
                evidence: evidence));
            _registers[register.CanonicalName] = dOut;
        }
    }

    private ValueId ResolveSingleForDAssembly(
        int dIdx,
        int sIdx,
        ulong byteOffset,
        ulong address,
        EvidenceSet evidence,
        ImmutableArray<MachineOperation>.Builder? flushedTarget)
    {
        var sReg = Arm32RegisterModel.S(sIdx);
        if (_dirtySFromD.Remove(sIdx))
        {
            var dReg = Arm32RegisterModel.D(dIdx);
            var dVal = ReadRegister(dReg, evidence);
            var opId = NextOperation();
            var sOut = NewValue(
                32,
                MachineValueKind.OperationResult,
                register: sReg.CanonicalName,
                definition: opId,
                reason: "vfp.d-to-s.alias",
                evidence: evidence,
                shape: MachineValueShape.Float(32, 64));
            var subpieceOp = MachineOperation.Create(
                opId,
                address,
                0,
                "vfp.subpiece",
                MachineOpcode.Subpiece,
                [dVal, Constant(byteOffset, 32, evidence)],
                [sOut],
                attributes: new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["offset"] = byteOffset.ToString(CultureInfo.InvariantCulture),
                    ["synthetic-micro-op"] = "true"
                },
                evidence: evidence);
            if (flushedTarget is not null)
            {
                flushedTarget.Add(subpieceOp);
            }
            else
            {
                EmitPreOperation(subpieceOp);
            }

            _registers[sReg.CanonicalName] = sOut;
            if (_clobberValues.Contains(dVal))
            {
                _clobberValues.Add(sOut);
            }

            return sOut;
        }

        if (_registers.TryGetValue(sReg.CanonicalName, out var existingS))
        {
            return existingS;
        }

        var fallback = NewValue(
            32,
            MachineValueKind.RegisterInput,
            register: sReg.CanonicalName,
            evidence: evidence,
            shape: ShapeForRegister(sReg));
        _registers.TryAdd(sReg.CanonicalName, fallback);
        return fallback;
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
