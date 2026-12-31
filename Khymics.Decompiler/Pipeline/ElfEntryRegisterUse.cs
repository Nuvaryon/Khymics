using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按机器码判被调函数入口上哪几个传参寄存器（如 AAPCS64 <c>x0–x8</c>/<c>v0–v7</c>、AAPCS32 <c>r0–r3</c>/<c>s0–s15</c>、
/// x64 <c>rdi/rsi/rdx/rcx/r8/r9</c>/<c>xmm0–xmm7</c> 等）的值会被用到。
///
/// 从入口顺着控制流往下走，带着「到这里还原封不动的入口寄存器」这个集合：指令读到其中哪颗，哪颗就是被用了；写掉的从集合里拿走；
/// 条件分支两边都走，汇合处取并集。集合空了，或者剩下的都已经算读了，这条路就不用再走。
/// AArch64 走快速解码路径；ARM32 / x64 经 <see cref="IMachineAnalysisBackend"/> 与 <see cref="TargetAbiDescriptor"/> 走通用扫描路径，
/// 底层读取统一经 <see cref="IBinaryImage"/>（兼容 ELF / PE / Mach-O）。
/// </summary>
internal sealed class ElfEntryRegisterUse(
    IBinaryImage image,
    Func<ulong, string?>? importName = null,
    int maximumInstructions = 1024,
    IInstructionDecoder? decoder = null,
    Func<ulong, (uint General, uint Vector)?>? signatureBound = null,
    Func<ulong, ulong, (uint General, uint Vector)?>? indirectTargetBound = null,
    IMachineAnalysisBackend? backend = null,
    IUnwindReader? unwindReader = null) : IEntryRegisterUse
{
    /// <summary>导入函数的名字取镜像自己的多格式导入桩 / GOT 表。</summary>
    public static ElfEntryRegisterUse ForImage(
        IBinaryImage image,
        IInstructionDecoder? decoder = null,
        Func<ulong, (uint General, uint Vector)?>? signatureBound = null,
        Func<ulong, ulong, (uint General, uint Vector)?>? indirectTargetBound = null,
        IMachineAnalysisBackend? backend = null,
        IUnwindReader? unwindReader = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var resolver = new PltImportedSymbolResolver(image);
        return new ElfEntryRegisterUse(
            image,
            address => resolver.TryGetName(address, out var name) ? name : null,
            decoder: decoder,
            signatureBound: signatureBound,
            indirectTargetBound: indirectTargetBound,
            backend: backend,
            unwindReader: unwindReader);
    }

    private const uint Arm64Generals = 0x1FF;
    private const uint Arm64Vectors = 0xFF;
    private const uint Arm64ReturnGenerals = 0x3;
    private const uint Arm64ReturnVectors = 0xF;
    private const int VectorShift = 16;
    private const uint Everything = Arm64Generals | Arm64Vectors << VectorShift;

    /// <summary>只为护住调用栈：一条「入口寄存器还没死就又调下去」的链长不到这个数。</summary>
    private const int MaximumDepth = 64;

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));
    private readonly IMachineAnalysisBackend? _backend = backend;
    private readonly IUnwindReader? _unwindReader = unwindReader;
    private readonly ConcurrentDictionary<ulong, DecodedInstruction?> _genericInstructions = new();

    /// <summary>直接问到的入口的答案。</summary>
    private readonly ConcurrentDictionary<ulong, EntryRegisterUse?> _answers = new();

    /// <summary>
    /// 一路上没碰到递归算出来的：从哪个入口问到它都是这个结果，可以给别的入口当被调方用。
    /// 够得着递归环的函数，结果随「从谁问起」而变（环在哪一层合上，哪一层就保守），只当那一次的答案，不进这张表——
    /// 不然同一份镜像先问谁后问谁会得出不同的输出。
    /// </summary>
    private readonly ConcurrentDictionary<ulong, EntryRegisterUse?> _settled = new();

    /// <summary>IL2CPP_TRACE_ENTRYUSE=1：每个问到的入口打一行结果，连同把寄存器保守算成读的原因（间接调用、没认的导入、不认识的编码、截断）。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ENTRYUSE") == "1";

    public EntryRegisterUse? EntryUse(ulong target) => _answers.GetOrAdd(target, Answer);

    private EntryRegisterUse? Answer(ulong entry)
    {
        var why = s_trace ? new List<string>() : null;
        var use = Use(entry, [], out _, why);
        if (why is not null)
        {
            Console.Error.WriteLine(
                $"[entry-use] 0x{entry:X} "
                + (use is { } known ? $"x={known.General:X} v={known.Vector:X} 带回 x={known.ReturnedGeneral:X} v={known.ReturnedVector:X} 写过 x={known.WrittenGeneral:X} v={known.WrittenVector:X}" : "判不出")
                + (why.Count > 0 ? "  " + string.Join(" ", why.Distinct().Take(6)) : ""));
        }

        return use;
    }

    private EntryRegisterUse? Use(ulong entry, HashSet<ulong> active, out bool truncated, List<string>? why)
    {
        truncated = false;
        if (_settled.TryGetValue(entry, out var settled))
        {
            return settled;
        }

        if (importName?.Invoke(entry) is { } import)
        {
            var imported = ImportUse(import);
            if (imported is null)
            {
                why?.Add($"导入:{import}");
            }

            return _settled[entry] = imported;
        }

        if (active.Count >= MaximumDepth || !active.Add(entry))
        {
            why?.Add(active.Contains(entry) ? $"递归@0x{entry:X}" : $"太深@0x{entry:X}");
            truncated = true;
            return signatureBound?.Invoke(entry) is { } bounded
                ? new EntryRegisterUse(bounded.General & 0xFFFFu, bounded.Vector & 0xFFFFu, 0, 0, Arm64ReturnGenerals, Arm64ReturnVectors)
                : null;
        }

        var use = _image.Architecture == BinaryArchitecture.AArch64
            ? Scan(entry, active, out truncated, why)
            : ScanGeneric(entry, active, out truncated, why);
        active.Remove(entry);
        if (!truncated)
        {
            _settled[entry] = use;
        }

        return use;
    }

    private EntryRegisterUse? Scan(ulong entry, HashSet<ulong> active, out bool truncated, List<string>? why)
    {
        truncated = false;
        uint read = 0;
        uint returned = 0;
        uint written = 0;
        var count = 0;
        var seen = new Dictionary<ulong, uint>();
        // 当前栈帧内各条调用边共享同一个祖先集合与深度，可以复用遇环或超深的答案。
        // 离开本帧就丢弃，不能把依赖截断位置的结果放入跨入口的 _settled。
        Dictionary<ulong, EntryRegisterUse?>? contextual = null;
        var pending = new Stack<(ulong Address, uint Intact)>();
        pending.Push((entry, Everything));
        while (pending.TryPop(out var path))
        {
            var (address, intact) = path;
            while (true)
            {
                // 每颗寄存器各走各的：这一处已经带着它走过，或者它已经算读了，就不用再带。
                seen.TryGetValue(address, out var before);
                intact &= ~(before | read);
                if (intact == 0)
                {
                    break;
                }

                seen[address] = before | intact;
                if (++count > maximumInstructions)
                {
                    why?.Add($"指令太多@0x{entry:X}");
                    return signatureBound?.Invoke(entry) is { } bounded
                        ? new EntryRegisterUse(bounded.General & Arm64Generals, bounded.Vector & Arm64Vectors, 0, 0, Arm64ReturnGenerals, Arm64ReturnVectors)
                        : null;
                }

                if (!_image.TryReadUInt32(address, out var word)
                    || Arm64RegisterAccess.Classify(word, address) is not { Flow: not Arm64RegisterFlow.Unknown } access)
                {
                    why?.Add($"不认识@0x{address:X}");
                    read |= intact;
                    break;
                }

                read |= intact & Pack(access.GeneralReads, access.VectorReads);
                intact &= ~Pack(access.GeneralWrites, access.VectorWrites);
                written |= Pack(access.GeneralWrites, access.VectorWrites);
                if (access.Flow == Arm64RegisterFlow.Next)
                {
                    address += 4;
                    continue;
                }

                if (access.Flow == Arm64RegisterFlow.ConditionalJump)
                {
                    pending.Push((access.Target, intact));
                    address += 4;
                    continue;
                }

                if (access.Flow == Arm64RegisterFlow.Jump
                    && importName?.Invoke(access.Target) is null
                    && (access.Target == entry || signatureBound?.Invoke(access.Target) is null))
                {
                    address = access.Target;
                    continue;
                }

                if (access.Flow is Arm64RegisterFlow.Jump or Arm64RegisterFlow.Call)
                {
                    if (contextual is null || !contextual.TryGetValue(access.Target, out var known))
                    {
                        known = Use(access.Target, active, out var cut, why);
                        if (cut)
                        {
                            truncated = true;
                            (contextual ??= [])[access.Target] = known;
                        }
                    }

                    if (known is not { } callee)
                    {
                        why?.Add($"被调方判不出@0x{address:X}");
                        read |= intact;
                        break;
                    }

                    read |= intact & Pack(callee.General, callee.Vector);
                    intact &= Pack(callee.ReturnedGeneral, callee.ReturnedVector);
                    written |= Pack(callee.WrittenGeneral, callee.WrittenVector);
                    if (access.Flow == Arm64RegisterFlow.Call)
                    {
                        address += 4;
                        continue;
                    }

                    returned |= intact;
                    break;
                }

                if (access.Flow == Arm64RegisterFlow.Return)
                {
                    returned |= intact;
                }
                else if (access.Flow == Arm64RegisterFlow.IndirectJump && JumpTableTargets(entry, address) is { } cases)
                {
                    // switch 的跳转表：每个 case 的目标都接着走，和条件分支一样（default 那一路是前面的 b.hi，已经在走了）。
                    foreach (var target in cases)
                    {
                        pending.Push((target, intact));
                    }
                }
                else if (access.Flow == Arm64RegisterFlow.IndirectJump && indirectTargetBound?.Invoke(entry, address) is { } targetMask)
                {
                    read |= intact & Pack(targetMask.General, targetMask.Vector);
                }
                else if (access.Flow == Arm64RegisterFlow.IndirectCall && indirectTargetBound?.Invoke(entry, address) is { } callMask)
                {
                    // 已知目标签名的间接虚/委托调用（blr）：最多读取其签名的传参寄存器；AAPCS64 下全部传参寄存器
                    // x0–x8 / v0–v7 皆为 caller-saved，多态间接调用后不可能再保留入口原值（intact 归零）。
                    read |= intact & Pack(callMask.General, callMask.Vector);
                    written |= Pack(Arm64ReturnGenerals, Arm64ReturnVectors);
                }
                else if (access.Flow != Arm64RegisterFlow.Trap)
                {
                    why?.Add($"间接@0x{address:X}");
                    read |= intact;
                }

                break;
            }
        }

        if (signatureBound?.Invoke(entry) is { } entryBound)
        {
            read &= Pack(entryBound.General, entryBound.Vector);
        }

        returned &= ~read;
        return new EntryRegisterUse(
            read & Arm64Generals,
            read >> VectorShift & Arm64Vectors,
            returned & Arm64ReturnGenerals,
            returned >> VectorShift & Arm64ReturnVectors,
            written & Arm64ReturnGenerals,
            written >> VectorShift & Arm64ReturnVectors);
    }

    private static uint Pack(uint general, uint vector) => general & Arm64Generals | (vector & Arm64Vectors) << VectorShift;

    private static uint PackGeneric(uint general, uint vector) => (general & 0xFFFFu) | ((vector & 0xFFFFu) << VectorShift);

    private EntryRegisterUse? ScanGeneric(ulong entry, HashSet<ulong> active, out bool truncated, List<string>? why)
    {
        truncated = false;
        var createdBackend = false;
        var activeBackend = _backend;
        if (activeBackend is null)
        {
            var abiDefault = TargetAbiSpec.From(_image.Format, _image.Architecture, _image.IsLittleEndian).Abi;
            activeBackend = MachineAnalysisBackendRegistry.TryCreate(_image.Architecture, abiDefault);
            createdBackend = activeBackend is not null;
        }

        var effectiveDecoder = decoder ?? activeBackend?.Decoder;
        var flowClassifier = activeBackend?.FlowClassifier ?? MachineAnalysisBackendRegistry.TryGetFlowClassifier(_image.Architecture);
        if (effectiveDecoder is null || flowClassifier is null)
        {
            if (createdBackend)
            {
                activeBackend?.Dispose();
            }

            why?.Add($"未注册架构后端:{_image.Architecture}");
            return signatureBound?.Invoke(entry) is { } bounded
                ? new EntryRegisterUse(bounded.General & 0xFFFFu, bounded.Vector & 0xFFFFu, 0, 0)
                : null;
        }

        try
        {
            var abiSpec = TargetAbiSpec.From(_image.Format, _image.Architecture, _image.IsLittleEndian);
            var abiDesc = TargetAbiDescriptor.For(abiSpec.Abi);

            var genMaskAll = abiSpec.IntArgumentRegisters.Count == 0
                ? 0u
                : (1u << Math.Min(16, abiSpec.IntArgumentRegisters.Count)) - 1u;
            if (!string.IsNullOrEmpty(abiSpec.IndirectReturnRegister) && abiDesc.IndirectReturnInputIndex is >= 0 and < 16)
            {
                genMaskAll |= 1u << abiDesc.IndirectReturnInputIndex;
            }

            var vecMaskAll = abiSpec.FloatArgumentRegisters.Count == 0
                ? 0u
                : (1u << Math.Min(16, abiSpec.FloatArgumentRegisters.Count)) - 1u;
            var allTracked = PackGeneric(genMaskAll, vecMaskAll);
            if (allTracked == 0)
            {
                return new EntryRegisterUse(0, 0, 0, 0);
            }

            uint callerSavedGen = 0;
            uint callerSavedVec = 0;
            foreach (var regInfo in abiDesc.CallerSavedRegisters)
            {
                var bit = MapRegisterBit(regInfo.CanonicalName, abiSpec, abiDesc, out var isVec);
                if (bit is >= 0 and < 16)
                {
                    if (isVec) callerSavedVec |= 1u << bit;
                    else callerSavedGen |= 1u << bit;
                }
            }

            var retGenMask = 0u;
            var retVecMask = 0u;
            foreach (var retName in new[] { abiSpec.IntReturnRegister, abiSpec.SecondIntReturnRegister, abiSpec.FloatReturnRegister })
            {
                if (string.IsNullOrEmpty(retName))
                {
                    continue;
                }

                var bit = MapRegisterBit(retName, abiSpec, abiDesc, out var isVec);
                if (bit is >= 0 and < 16)
                {
                    if (isVec) retVecMask |= 1u << bit;
                    else retGenMask |= 1u << bit;
                }
            }

            uint read = 0;
            uint returned = 0;
            uint written = 0;
            var count = 0;
            var seen = new Dictionary<ulong, uint>();
            var pending = new Stack<(ulong Address, uint Intact)>();
            pending.Push((entry, allTracked));
            while (pending.TryPop(out var path))
            {
                var (address, intact) = path;
                while (true)
                {
                    seen.TryGetValue(address, out var before);
                    intact &= ~(before | read);
                    if (intact == 0)
                    {
                        break;
                    }

                    seen[address] = before | intact;
                    if (++count > maximumInstructions)
                    {
                        why?.Add($"指令太多@0x{entry:X}");
                        return signatureBound?.Invoke(entry) is { } bounded
                            ? new EntryRegisterUse(bounded.General & genMaskAll, bounded.Vector & vecMaskAll, 0, 0, retGenMask, retVecMask)
                            : null;
                    }

                    if (DecodeAt(effectiveDecoder, address) is not { } instruction)
                    {
                        why?.Add($"不认识@0x{address:X}");
                        read |= intact;
                        break;
                    }

                    var flow = flowClassifier.Classify(instruction);
                    var (genRead, vecRead, genWrite, vecWrite) = ClassifyGenericInstruction(instruction, flow, abiSpec, abiDesc);
                    read |= intact & PackGeneric(genRead, vecRead);
                    intact &= ~PackGeneric(genWrite, vecWrite);
                    written |= PackGeneric(genWrite, vecWrite);

                    if (flow == MachineFlowKind.Normal)
                    {
                        address = instruction.NextAddress;
                        continue;
                    }

                    if (flow == MachineFlowKind.Conditional)
                    {
                        if ((flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is { } target)
                        {
                            pending.Push((target, intact));
                        }
                        else
                        {
                            read |= intact;
                            break;
                        }

                        address = instruction.NextAddress;
                        continue;
                    }

                    if (flow == MachineFlowKind.DirectBranch
                        && (flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is { } jumpTarget
                        && importName?.Invoke(jumpTarget) is null
                        && (jumpTarget == entry || signatureBound?.Invoke(jumpTarget) is null))
                    {
                        address = jumpTarget;
                        continue;
                    }

                    if (flow is MachineFlowKind.DirectBranch or MachineFlowKind.DirectCall
                        && (flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is { } callTarget)
                    {
                        var known = Use(callTarget, active, out var cut, why);
                        truncated |= cut;
                        if (known is not { } callee)
                        {
                            why?.Add($"被调方判不出@0x{address:X}");
                            read |= intact;
                            break;
                        }

                        read |= intact & PackGeneric(callee.General, callee.Vector);
                        intact &= PackGeneric(callee.ReturnedGeneral, callee.ReturnedVector)
                            | ~PackGeneric(callerSavedGen, callerSavedVec);
                        written |= PackGeneric(callee.WrittenGeneral, callee.WrittenVector);
                        if (flow == MachineFlowKind.DirectCall)
                        {
                            address = instruction.NextAddress;
                            continue;
                        }

                        returned |= intact;
                        break;
                    }

                    if (flow == MachineFlowKind.Return)
                    {
                        returned |= intact;
                    }
                    else if (flow is MachineFlowKind.IndirectBranch or MachineFlowKind.IndirectCall
                        && indirectTargetBound?.Invoke(entry, address) is { } targetMask)
                    {
                        read |= intact & PackGeneric(targetMask.General, targetMask.Vector);
                        if (flow == MachineFlowKind.IndirectCall)
                        {
                            intact &= ~PackGeneric(callerSavedGen, callerSavedVec);
                            written |= PackGeneric(retGenMask, retVecMask);
                            if (intact != 0)
                            {
                                address = instruction.NextAddress;
                                continue;
                            }
                        }
                    }
                    else if (flow != MachineFlowKind.Trap)
                    {
                        why?.Add($"间接@0x{address:X}");
                        read |= intact;
                    }

                    break;
                }
            }

            if (signatureBound?.Invoke(entry) is { } entryBound)
            {
                read &= PackGeneric(entryBound.General, entryBound.Vector);
            }

            returned &= ~read;
            return new EntryRegisterUse(
                read & genMaskAll,
                (read >> VectorShift) & vecMaskAll,
                returned & retGenMask,
                (returned >> VectorShift) & retVecMask,
                written & retGenMask,
                (written >> VectorShift) & retVecMask);
        }
        finally
        {
            if (createdBackend)
            {
                activeBackend?.Dispose();
            }
        }
    }

    private DecodedInstruction? DecodeAt(IInstructionDecoder effectiveDecoder, ulong address)
    {
        if (_genericInstructions.TryGetValue(address, out var cached))
        {
            return cached;
        }

        ReadOnlyMemory<byte> slice = ReadOnlyMemory<byte>.Empty;
        foreach (var len in new[] { 16, 8, 4, 2 })
        {
            try
            {
                slice = _image.ReadBytes(address, len);
                if (slice.Length > 0)
                {
                    break;
                }
            }
            catch (Exception ex) when (ex is InvalidDataException or ArgumentOutOfRangeException or ArgumentException or OverflowException)
            {
            }
        }

        if (slice.IsEmpty)
        {
            return _genericInstructions.GetOrAdd(address, (DecodedInstruction?)null);
        }

        var decoded = effectiveDecoder.Decode(slice.Span, address, maxInstructions: 1);
        var insn = decoded.Instructions.Length > 0 && decoded.Instructions[0].Address == address
            ? decoded.Instructions[0]
            : null;
        return _genericInstructions.GetOrAdd(address, insn);
    }

    private static (uint GenRead, uint VecRead, uint GenWrite, uint VecWrite) ClassifyGenericInstruction(
        DecodedInstruction instruction,
        MachineFlowKind flow,
        TargetAbiSpec abiSpec,
        TargetAbiDescriptor abiDesc)
    {
        uint genRead = 0, vecRead = 0, genWrite = 0, vecWrite = 0;

        void MarkRead(Register? reg)
        {
            if (reg is null) return;
            var bit = MapRegisterBit(reg.CanonicalName, abiSpec, abiDesc, out var isVec);
            if (bit is >= 0 and < 16)
            {
                if (isVec) vecRead |= 1u << bit;
                else genRead |= 1u << bit;
            }
        }

        void MarkWrite(Register? reg)
        {
            if (reg is null) return;
            var bit = MapRegisterBit(reg.CanonicalName, abiSpec, abiDesc, out var isVec);
            if (bit is >= 0 and < 16)
            {
                if (isVec) vecWrite |= 1u << bit;
                else genWrite |= 1u << bit;
            }
        }

        var mnem = instruction.NormalizedMnemonic;
        var isCompare = mnem is "cmp" or "cmn" or "tst" or "teq" or "test" or "ucomiss" or "ucomisd" or "comiss" or "comisd";
        var isStore = mnem.StartsWith("str", StringComparison.Ordinal)
            || mnem.StartsWith("stm", StringComparison.Ordinal)
            || mnem.StartsWith("vst", StringComparison.Ordinal)
            || mnem == "push";

        if (flow != MachineFlowKind.Normal || isCompare)
        {
            foreach (var op in instruction.Operands)
            {
                MarkRead(op.Register);
                if (op.Memory is { } mem)
                {
                    MarkRead(mem.Base);
                    MarkRead(mem.Index);
                }

                foreach (var item in op.RegisterList)
                {
                    MarkRead(item);
                }
            }

            if (mnem is "pop" or "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb")
            {
                foreach (var op in instruction.Operands)
                {
                    MarkWrite(op.Register);
                    foreach (var item in op.RegisterList)
                    {
                        MarkWrite(item);
                    }
                }
            }

            return (genRead, vecRead, genWrite, vecWrite);
        }

        if (isStore)
        {
            foreach (var op in instruction.Operands)
            {
                MarkRead(op.Register);
                if (op.Memory is { } mem)
                {
                    MarkRead(mem.Base);
                    MarkRead(mem.Index);
                    if (mem.WriteBack || mem.PostIndexed)
                    {
                        MarkWrite(mem.Base);
                    }
                }

                foreach (var item in op.RegisterList)
                {
                    MarkRead(item);
                }
            }

            return (genRead, vecRead, genWrite, vecWrite);
        }

        // X64 two-operand memory write: `mov [mem], reg` / `add [mem], reg` -> op[0] is Memory, rest are sources
        if (instruction.Operands.Length > 0 && instruction.Operands[0].Kind == OperandKind.Memory)
        {
            foreach (var op in instruction.Operands)
            {
                MarkRead(op.Register);
                if (op.Memory is { } mem)
                {
                    MarkRead(mem.Base);
                    MarkRead(mem.Index);
                }
            }

            return (genRead, vecRead, genWrite, vecWrite);
        }

        // General data-processing / load: op[0] is destination (plus optional op[1] for ldm/ldrd), remaining operands are sources
        var isTwoOperandRmw = abiSpec.Abi.Architecture == TargetArchitecture.X64
            && instruction.Operands.Length >= 2
            && instruction.Operands[0].Kind == OperandKind.Register
            && !(mnem is "mov" or "movabs" or "movzx" or "movsx" or "movsxd" or "lea" or "pop"
                or "movss" or "movsd" or "movaps" or "movups" or "movd" or "movq" or "cvtsi2ss" or "cvtsi2sd"
                || mnem.StartsWith("set", StringComparison.Ordinal))
            && !(mnem is "xor" or "pxor" or "xorps" or "xorpd"
                && instruction.Operands[1].Kind == OperandKind.Register
                && string.Equals(instruction.Operands[0].Register?.CanonicalName, instruction.Operands[1].Register?.CanonicalName, StringComparison.OrdinalIgnoreCase));

        for (var i = 0; i < instruction.Operands.Length; i++)
        {
            var op = instruction.Operands[i];
            if (i == 0 && op.Kind == OperandKind.Register)
            {
                if (isTwoOperandRmw)
                {
                    MarkRead(op.Register);
                }

                MarkWrite(op.Register);
                continue;
            }

            if (i == 0 && op.Kind == OperandKind.RegisterList)
            {
                foreach (var item in op.RegisterList)
                {
                    MarkWrite(item);
                }

                continue;
            }

            MarkRead(op.Register);
            if (op.Memory is { } mem)
            {
                MarkRead(mem.Base);
                MarkRead(mem.Index);
                if (mem.WriteBack || mem.PostIndexed)
                {
                    MarkWrite(mem.Base);
                }
            }

            foreach (var item in op.RegisterList)
            {
                if (mnem is "ldm" or "ldmia" or "ldmib" or "ldmda" or "ldmdb")
                {
                    MarkWrite(item);
                }
                else
                {
                    MarkRead(item);
                }
            }
        }

        return (genRead, vecRead, genWrite, vecWrite);
    }

    private static int MapRegisterBit(string registerName, TargetAbiSpec abiSpec, TargetAbiDescriptor abiDesc, out bool isVector)
    {
        isVector = false;
        var canonical = abiDesc.CanonicalArgumentRegister(registerName) ?? registerName;
        for (var i = 0; i < abiSpec.IntArgumentRegisters.Count && i < 16; i++)
        {
            if (string.Equals(abiSpec.IntArgumentRegisters[i], canonical, StringComparison.OrdinalIgnoreCase))
            {
                return i;
            }
        }

        if (!string.IsNullOrEmpty(abiSpec.IndirectReturnRegister)
            && string.Equals(abiSpec.IndirectReturnRegister, canonical, StringComparison.OrdinalIgnoreCase)
            && abiDesc.IndirectReturnInputIndex is >= 0 and < 16)
        {
            return abiDesc.IndirectReturnInputIndex;
        }

        for (var i = 0; i < abiSpec.FloatArgumentRegisters.Count && i < 16; i++)
        {
            if (string.Equals(abiSpec.FloatArgumentRegisters[i], canonical, StringComparison.OrdinalIgnoreCase))
            {
                isVector = true;
                return i;
            }
        }

        return -1;
    }

    /// <summary>解跳转表时往回看的指令条数：<c>cmp / b.hi / adrp / add / adr / ldrb / add / br</c> 八条，中间常夹几条别的。</summary>
    private const int JumpTableWindow = 24;

    /// <summary>
    /// <c>br</c> 是 clang 的紧凑跳转表（switch）时各 case 的目标；不是（经指针的尾调用）或解不出为 null——那时照旧把还没死的入口寄存器全算读。
    /// 认表用解方法体时的同一份实现（<see cref="Arm64JumpTableResolver"/>：上界取自 <c>cmp</c>、表项从镜像里读、目标必须在函数里），
    /// 这里只给它 <c>br</c> 之前的一段指令。以前凡是有 switch 的被调方，走到 <c>br</c> 就把 x0–x7 全算成读：
    /// 「被调方读 this」于是成了真的，调用点上明明没给值的接收者（上一次调用留在 x0 里的东西）被当成真接收者留着
    /// （Json.NET SerializeDictionary：<c>GetPropertyName(writer, …)</c> 写成 <c>contract.GetPropertyName(writer, …)</c>）。
    /// </summary>
    private IReadOnlyList<ulong>? JumpTableTargets(ulong entry, ulong branch)
    {
        if (decoder is null || branch < entry)
        {
            return null;
        }

        var start = branch - entry >= (JumpTableWindow - 1) * 4UL ? branch - (JumpTableWindow - 1) * 4UL : entry;
        ImmutableArray<DecodedInstruction> window;
        try
        {
            window = decoder.Decode(_image.ReadBytes(start, checked((int)(branch + 4 - start))).Span, start).Instructions;
        }
        catch (InvalidDataException)
        {
            return null;
        }

        if (window.IsDefaultOrEmpty || window[^1].Address != branch)
        {
            return null;
        }

        // 函数到哪里结束这里不知道：目标不许落在入口之前，也不许离入口太远（1 MiB 以外的不是同一个函数）。
        var table = Arm64JumpTableResolver.TryResolve(_image, window, new MethodBoundary(entry, entry + (1UL << 20)));
        return table is null ? null : [.. table.Cases.Select(item => item.Target).Distinct()];
    }

    /// <summary>
    /// 原型由平台定死的导入函数各收几个整数 / 浮点实参（C 库的内存、字串、线程、时间、数学函数，C++ 的分配与异常 ABI）。
    /// PLT 桩自己是一次间接跳转，看不出来；变参的（<c>snprintf</c>、<c>__android_log_print</c>）和不在这张表里的照旧判不出。
    /// </summary>
    private static EntryRegisterUse? ImportUse(string name)
    {
        if (NativeImportSignatures.TryGet(name, out var count))
        {
            return new EntryRegisterUse((1u << count.General) - 1, (1u << count.Vector) - 1, 0, 0);
        }

        // Android NDK libc++ 容器抛异常辅助（`__throw_length_error` / `__throw_out_of_range` 等）：仅收 this（x0），不读浮点寄存器。
        if (name.StartsWith("_ZNKSt6__ndk1", StringComparison.Ordinal)
            && name.Contains("__throw_", StringComparison.Ordinal)
            && name.EndsWith("Ev", StringComparison.Ordinal))
        {
            return new EntryRegisterUse(1u, 0u, 0, 0);
        }

        return null;
    }

}
