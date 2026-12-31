using System.Collections.Concurrent;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按机器码判：被调函数经某个传参寄存器收到的指针 p，它（连同它原样再交给的直接被调方）只碰 [p, p + 范围) 这一段。
///
/// 底层内存读取统一经 <see cref="IBinaryImage"/>（兼容 ELF / PE / Mach-O），AArch64 走快速解码路径，
/// ARM32 / x64 经 <see cref="IMachineAnalysisBackend"/> 与 <see cref="TargetAbiDescriptor"/> 走通用扫描路径。
/// </summary>
internal sealed class ElfPointerExtent(
    IBinaryImage image,
    Func<ulong, string?>? importName = null,
    int maximumInstructions = 4096,
    IMachineAnalysisBackend? backend = null,
    TargetAbiDescriptor? abi = null)
{
    public static ElfPointerExtent ForImage(
        IBinaryImage image,
        IMachineAnalysisBackend? backend = null,
        TargetAbiDescriptor? abi = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var resolver = new PltImportedSymbolResolver(image);
        return new(image, address => resolver.TryGetName(address, out var name) ? name : null, backend: backend, abi: abi);
    }

    private const int MaximumDepth = 8;

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));
    private readonly IMachineAnalysisBackend? _backend = backend;
    private readonly TargetAbiDescriptor _abi = abi ?? TargetAbiDescriptor.For(
        TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian).Abi);

    private readonly ConcurrentDictionary<(ulong Target, int Register), PointerExtent?> _answers = new();
    private readonly ConcurrentDictionary<(ulong Target, string Register), PointerExtent?> _genericAnswers = new();
    private readonly ConcurrentDictionary<ulong, DecodedInstruction?> _genericInstructions = new();

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PTREXTENT") == "1";

    /// <summary><paramref name="register"/> 是传参寄存器名（如 AArch64 <c>x0</c>–<c>x8</c>、ARM32 <c>r0</c>–<c>r3</c>、x64 <c>rdi/rcx/...</c>）；不是的、或说不清时为 null。</summary>
    public PointerExtent? Extent(ulong target, string register)
    {
        if (_image.Architecture == BinaryArchitecture.AArch64)
        {
            return register is { Length: 2 } && register[0] is 'x' or 'w' && register[1] is >= '0' and <= '8'
                ? Extent(target, register[1] - '0')
                : null;
        }

        if (_abi.CanonicalArgumentRegister(register) is not { } canonical)
        {
            return null;
        }

        return _genericAnswers.GetOrAdd((target, canonical), key => ScanGeneric(key.Target, key.Register, [], why: null));
    }

    public PointerExtent? Extent(ulong target, int register) =>
        _answers.GetOrAdd((target, register), key =>
        {
            var why = s_trace ? new List<string>() : null;
            var answer = Scan(key.Target, key.Register, [], why);
            if (why is not null)
            {
                Console.Error.WriteLine($"[ptr-extent] 0x{key.Target:X} x{key.Register} → {(answer is { } known ? $"{known.Bytes}{(known.MayReturn ? $"（可能带回 x0+{known.InX0} x1+{known.InX1}）" : "")}" : "说不清")} {string.Join(" ", why.Take(4))}");
            }

            return answer;
        });

    private PointerExtent? Query(ulong target, int register, HashSet<(ulong, int)> active, List<string>? why)
    {
        if (_answers.TryGetValue((target, register), out var known))
        {
            return known;
        }

        if (active.Count >= MaximumDepth || !active.Add((target, register)))
        {
            why?.Add($"递归@0x{target:X}");
            return null;
        }

        var answer = Scan(target, register, active, why);
        active.Remove((target, register));
        _answers.TryAdd((target, register), answer);
        return answer;
    }

    private PointerExtent? Scan(ulong entry, int register, HashSet<(ulong, int)> active, List<string>? why)
    {
        if (importName?.Invoke(entry) is { } import)
        {
            why?.Add($"导入:{import}");
            return null;
        }

        active.Add((entry, register));
        try
        {
            long end = 0;
            long? inX0 = null;
            long? inX1 = null;
            var count = 0;
            var seen = new Dictionary<ulong, Dictionary<int, long>>();
            var pending = new Stack<(ulong Address, Dictionary<int, long> State)>();
            pending.Push((entry, new Dictionary<int, long> { [register] = 0 }));
            while (pending.TryPop(out var item))
            {
                var (address, state) = item;
                while (state.Count > 0)
                {
                    if (seen.TryGetValue(address, out var before))
                    {
                        // 汇合：两边都带着的寄存器位移要相同；只一边带着的照样带（可能是这颗指针就得按它算）。
                        var merged = new Dictionary<int, long>(before);
                        foreach (var (tracked, offset) in state)
                        {
                            if (merged.TryGetValue(tracked, out var other) && other != offset)
                            {
                                why?.Add($"位移不一致@0x{address:X}");
                                return null;
                            }

                            merged[tracked] = offset;
                        }

                        if (merged.Count == before.Count)
                        {
                            break;
                        }

                        state = merged;
                    }

                    seen[address] = new Dictionary<int, long>(state);
                    if (++count > maximumInstructions)
                    {
                        why?.Add("指令太多");
                        return null;
                    }

                    if (!_image.TryReadUInt32(address, out var word)
                        || Arm64RegisterAccess.Classify(word, address) is not { Flow: not Arm64RegisterFlow.Unknown } access)
                    {
                        why?.Add($"不认识@0x{address:X}");
                        return null;
                    }

                    if (!Step(word, access, state, ref end, ref inX0, ref inX1, active, why))
                    {
                        return null;
                    }

                    switch (access.Flow)
                    {
                        case Arm64RegisterFlow.Next:
                        case Arm64RegisterFlow.Call:
                            address += 4;
                            continue;
                        case Arm64RegisterFlow.ConditionalJump:
                            pending.Push((access.Target, new Dictionary<int, long>(state)));
                            address += 4;
                            continue;
                        case Arm64RegisterFlow.Jump:
                            address = access.Target;
                            continue;
                        case Arm64RegisterFlow.Return:
                        case Arm64RegisterFlow.Trap:
                            state.Clear();
                            continue;
                        default:
                            why?.Add($"间接跳转@0x{address:X}");
                            return null;
                    }
                }
            }

            return new PointerExtent(end, inX0, inX1);
        }
        finally
        {
            active.Remove((entry, register));
        }
    }

    /// <summary>
    /// 一条指令对「装着 p + 位移」的寄存器集合的作用。返回 false 表示说不清（指针逃出了可数的用法）。
    /// </summary>
    private bool Step(
        uint word,
        Arm64RegisterAccess access,
        Dictionary<int, long> state,
        ref long end,
        ref long? inX0,
        ref long? inX1,
        HashSet<(ulong, int)> active,
        List<string>? why)
    {
        var reads = TrackedReads(access.GeneralReads, state);
        if (Memory(word) is { } memory)
        {
            if (memory.Index)
            {
                if (state.ContainsKey(memory.Base))
                {
                    why?.Add("下标访问");
                    return false;
                }
            }
            else if (state.TryGetValue(memory.Base, out var baseOffset))
            {
                var at = baseOffset + (memory.PostIndex ? 0 : memory.Offset);
                if (at < 0)
                {
                    why?.Add("负位移");
                    return false;
                }

                end = Math.Max(end, at + memory.Size);
                if (memory.Writeback)
                {
                    state[memory.Base] = baseOffset + memory.Offset;
                }
            }

            // 指针本身被当数据存出去：别处可以经它访问，说不清。
            if (memory.Store && (state.ContainsKey(memory.Data) || memory.Data2 is { } second && state.ContainsKey(second)))
            {
                why?.Add("指针被存起来");
                return false;
            }

            foreach (var written in Bits(access.GeneralWrites))
            {
                if (!(memory.Writeback && written == memory.Base))
                {
                    state.Remove(written);
                }
            }

            return true;
        }

        if (AddSubImmediate(word) is { } arithmetic)
        {
            if (arithmetic.FlagsOnly)
            {
                return true;
            }

            if (state.TryGetValue(arithmetic.Source, out var sourceOffset))
            {
                state[arithmetic.Destination] = sourceOffset + arithmetic.Delta;
                return true;
            }

            state.Remove(arithmetic.Destination);
            return true;
        }

        if (MoveRegister(word) is var (destination, source))
        {
            if (state.TryGetValue(source, out var moved))
            {
                state[destination] = moved;
            }
            else
            {
                state.Remove(destination);
            }

            return true;
        }

        // 判空（cbz / cbnz）与只设标志的比较不碰内存。
        if (IsCompareOnly(word))
        {
            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Call)
        {
            var comesBack = new Dictionary<int, long>();
            foreach (var (tracked, offset) in state.Where(pair => pair.Key <= 8).ToList())
            {
                if (offset < 0 || Query(access.Target, tracked, active, why) is not { } callee)
                {
                    why?.Add($"被调方说不清@0x{access.Target:X}");
                    return false;
                }

                end = Math.Max(end, offset + callee.Bytes);
                foreach (var (result, delta) in new[] { (0, callee.InX0), (1, callee.InX1) })
                {
                    if (delta is not { } moved)
                    {
                        continue;
                    }

                    if (comesBack.TryGetValue(result, out var other) && other != offset + moved)
                    {
                        why?.Add("几颗指针都可能带回");
                        return false;
                    }

                    comesBack[result] = offset + moved;
                }
            }

            // 调用方保存的寄存器在调用之后不作数了；被调方可能原样带回的在 x0 / x1 里接着算。
            foreach (var clobbered in state.Keys.Where(key => key <= 18 || key == 30).ToList())
            {
                state.Remove(clobbered);
            }

            foreach (var (result, offset) in comesBack)
            {
                state[result] = offset;
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.IndirectCall)
        {
            if (state.Keys.Any(key => key <= 8))
            {
                why?.Add("交给间接调用");
                return false;
            }

            foreach (var clobbered in state.Keys.Where(key => key <= 18 || key == 30).ToList())
            {
                state.Remove(clobbered);
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Return && (state.ContainsKey(0) || state.ContainsKey(1)))
        {
            foreach (var (result, offset) in state.Where(pair => pair.Key <= 1))
            {
                ref var slot = ref result == 0 ? ref inX0 : ref inX1;
                if (slot is { } other && other != offset)
                {
                    why?.Add("各处带回的位移不一致");
                    return false;
                }

                slot = offset;
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Jump && importName?.Invoke(access.Target) is not null && state.Count > 0)
        {
            why?.Add("尾调用导入");
            return false;
        }

        if (reads.Count > 0)
        {
            why?.Add($"别的用法 0x{word:X8}");
            return false;
        }

        foreach (var written in Bits(access.GeneralWrites))
        {
            state.Remove(written);
        }

        return true;
    }

    private static List<int> TrackedReads(uint reads, Dictionary<int, long> state) =>
        [.. Bits(reads).Where(state.ContainsKey)];

    private static IEnumerable<int> Bits(uint mask)
    {
        for (var index = 0; index < 31; index++)
        {
            if ((mask & (1u << index)) != 0)
            {
                yield return index;
            }
        }
    }

    private readonly record struct MemoryAccess(int Base, long Offset, int Size, bool Store, int Data, int? Data2, bool Writeback, bool PostIndex, bool Index);

    /// <summary>A64 的寄存器访存：无符号立即数、非缩放 / 前后变址、寄存器下标、成对。</summary>
    private static MemoryAccess? Memory(uint word)
    {
        var rn = (int)((word >> 5) & 0x1F);
        var rt = (int)(word & 0x1F);
        var size = (int)(word >> 30);
        var vector = ((word >> 26) & 1) != 0;
        var opc = (int)((word >> 22) & 3);
        // 无符号立即数位移：size 111 V 01 opc imm12 Rn Rt
        if ((word & 0x3B000000) == 0x39000000)
        {
            var (bytes, store) = ScalarAccess(size, vector, opc);
            if (bytes == 0)
            {
                return null;
            }

            var imm12 = (long)((word >> 10) & 0xFFF);
            return new MemoryAccess(rn, imm12 * bytes, bytes, store, vector ? -1 : rt, null, false, false, false);
        }

        // 非缩放立即数 / 前后变址 / 下标：size 111 V 00 opc ...
        if ((word & 0x3B000000) == 0x38000000)
        {
            var (bytes, store) = ScalarAccess(size, vector, opc);
            if (bytes == 0)
            {
                return null;
            }

            if ((word & 0x00200C00) == 0x00200800)
            {
                return new MemoryAccess(rn, 0, bytes, store, vector ? -1 : rt, null, false, false, true);
            }

            if ((word & 0x00200000) != 0)
            {
                return null;
            }

            var imm9 = (long)(((int)((word >> 12) & 0x1FF) << 23) >> 23);
            var mode = (word >> 10) & 3;
            return mode switch
            {
                0 or 2 => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, false, false, false),
                1 => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, true, true, false),
                _ => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, true, false, false)
            };
        }

        // 成对：opc 101 V idx L imm7 Rt2 Rn Rt（idx 001 后变址、010 位移、011 前变址、000 不分配）
        if ((word & 0x38000000) == 0x28000000)
        {
            var index = (word >> 23) & 7;
            if (index is not (0 or 1 or 2 or 3))
            {
                return null;
            }

            var pairOpc = (int)(word >> 30);
            var bytes = vector
                ? pairOpc switch { 0 => 4, 1 => 8, 2 => 16, _ => 0 }
                : pairOpc switch { 0 => 4, 1 => 4, 2 => 8, _ => 0 };
            if (bytes == 0)
            {
                return null;
            }

            var load = ((word >> 22) & 1) != 0;
            var imm7 = (long)(((int)((word >> 15) & 0x7F) << 25) >> 25) * bytes;
            var rt2 = (int)((word >> 10) & 0x1F);
            return index switch
            {
                1 => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, true, true, false),
                3 => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, true, false, false),
                _ => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, false, false, false)
            };
        }

        return null;
    }

    /// <summary>单寄存器访存的字节数与读写方向；预取等不访存的编码为 0。</summary>
    private static (int Bytes, bool Store) ScalarAccess(int size, bool vector, int opc)
    {
        if (vector)
        {
            var quad = size == 0 && (opc & 2) != 0;
            return (quad ? 16 : 1 << size, (opc & 1) == 0);
        }

        if (size == 3 && opc == 2)
        {
            return (0, false);
        }

        return (1 << size, opc == 0);
    }

    /// <summary><c>add / sub (s) Rd, Rn, #imm{, lsl #12}</c>；Rd 是 zr 的 adds / subs 是只设标志的比较。</summary>
    private static (int Destination, int Source, long Delta, bool FlagsOnly)? AddSubImmediate(uint word)
    {
        if ((word & 0x1F800000) != 0x11000000)
        {
            return null;
        }

        var subtract = ((word >> 30) & 1) != 0;
        var setsFlags = ((word >> 29) & 1) != 0;
        var shift = ((word >> 22) & 1) != 0 ? 12 : 0;
        var imm = (long)((word >> 10) & 0xFFF) << shift;
        var rd = (int)(word & 0x1F);
        var rn = (int)((word >> 5) & 0x1F);
        var is64 = (word >> 31) != 0;
        if (setsFlags && rd == 31)
        {
            return (rd, rn, 0, true);
        }

        // 32 位的地址运算把指针截断了：结果不再是这颗指针。
        return is64 ? (rd, rn, subtract ? -imm : imm, false) : (rd, 32, 0, false);
    }

    /// <summary><c>mov Xd, Xm</c>（orr Xd, xzr, Xm）。</summary>
    private static (int Destination, int Source)? MoveRegister(uint word) =>
        (word & 0xFFE0FFE0) == 0xAA0003E0
            ? ((int)(word & 0x1F), (int)((word >> 16) & 0x1F))
            : null;

    /// <summary>判空跳转（cbz / cbnz）与 Rd 为 zr 的 subs / adds（寄存器形）：只读值、不访存。</summary>
    private static bool IsCompareOnly(uint word) =>
        (word & 0x7E000000) == 0x34000000
        || (word & 0x5F20001F) == 0x4B00001F && ((word >> 29) & 1) != 0;

    private PointerExtent? QueryGeneric(ulong target, string register, HashSet<(ulong, string)> active, List<string>? why)
    {
        if (_genericAnswers.TryGetValue((target, register), out var known))
        {
            return known;
        }

        if (active.Count >= MaximumDepth || !active.Add((target, register)))
        {
            why?.Add($"递归@0x{target:X}");
            return null;
        }

        var answer = ScanGeneric(target, register, active, why);
        active.Remove((target, register));
        _genericAnswers.TryAdd((target, register), answer);
        return answer;
    }

    private PointerExtent? ScanGeneric(ulong entry, string register, HashSet<(ulong, string)> active, List<string>? why)
    {
        if (importName?.Invoke(entry) is { } import)
        {
            why?.Add($"导入:{import}");
            return null;
        }

        var createdBackend = false;
        var activeBackend = _backend;
        if (activeBackend is null)
        {
            activeBackend = MachineAnalysisBackendRegistry.TryCreate(_image.Architecture, _abi.Abi);
            createdBackend = activeBackend is not null;
        }

        var decoder = activeBackend?.Decoder;
        var flowClassifier = activeBackend?.FlowClassifier ?? MachineAnalysisBackendRegistry.TryGetFlowClassifier(_image.Architecture);
        if (decoder is null || flowClassifier is null)
        {
            if (createdBackend)
            {
                activeBackend?.Dispose();
            }

            why?.Add($"未支持架构:{_abi.Architecture}");
            return null;
        }

        var callerSaved = _abi.CallerSavedRegisters
            .Where(r => r.Domain == AbiRegisterDomain.Integer)
            .Select(r => r.CanonicalName)
            .ToHashSet(StringComparer.OrdinalIgnoreCase);
        var callArgRegs = _abi.CallArgumentRegisters
            .Where(name => _abi.IsGeneralPurposeRegister(name))
            .ToHashSet(StringComparer.OrdinalIgnoreCase);
        var primaryRet = _abi.IntReturnRegister;
        var secondaryRet = _abi.SecondIntReturnRegister;

        active.Add((entry, register));
        try
        {
            long end = 0;
            long? inPrimary = null;
            long? inSecondary = null;
            var count = 0;
            var seen = new Dictionary<ulong, Dictionary<string, long>>( );
            var pending = new Stack<(ulong Address, Dictionary<string, long> State)>();
            pending.Push((entry, new Dictionary<string, long>(StringComparer.OrdinalIgnoreCase) { [register] = 0 }));
            while (pending.TryPop(out var item))
            {
                var (address, state) = item;
                while (state.Count > 0)
                {
                    if (seen.TryGetValue(address, out var before))
                    {
                        var merged = new Dictionary<string, long>(before, StringComparer.OrdinalIgnoreCase);
                        foreach (var (tracked, offset) in state)
                        {
                            if (merged.TryGetValue(tracked, out var other) && other != offset)
                            {
                                why?.Add($"位移不一致@0x{address:X}");
                                return null;
                            }

                            merged[tracked] = offset;
                        }

                        if (merged.Count == before.Count)
                        {
                            break;
                        }

                        state = merged;
                    }

                    seen[address] = new Dictionary<string, long>(state, StringComparer.OrdinalIgnoreCase);
                    if (++count > maximumInstructions)
                    {
                        why?.Add("指令太多");
                        return null;
                    }

                    if (DecodeGenericAt(decoder, address) is not { } instruction)
                    {
                        why?.Add($"不认识@0x{address:X}");
                        return null;
                    }

                    var flow = flowClassifier.Classify(instruction);
                    if (!StepGeneric(instruction, flow, flowClassifier, state, callArgRegs, callerSaved, primaryRet, secondaryRet, ref end, ref inPrimary, ref inSecondary, active, why))
                    {
                        return null;
                    }

                    switch (flow)
                    {
                        case MachineFlowKind.Normal:
                        case MachineFlowKind.DirectCall:
                            address = instruction.NextAddress;
                            continue;
                        case MachineFlowKind.Conditional:
                            if ((flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is not { } condTarget)
                            {
                                why?.Add($"间接跳转@0x{address:X}");
                                return null;
                            }

                            pending.Push((condTarget, new Dictionary<string, long>(state, StringComparer.OrdinalIgnoreCase)));
                            address = instruction.NextAddress;
                            continue;
                        case MachineFlowKind.DirectBranch:
                            if ((flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is not { } branchTarget)
                            {
                                why?.Add($"间接跳转@0x{address:X}");
                                return null;
                            }

                            address = branchTarget;
                            continue;
                        case MachineFlowKind.Return:
                        case MachineFlowKind.Trap:
                            state.Clear();
                            continue;
                        default:
                            why?.Add($"间接跳转@0x{address:X}");
                            return null;
                    }
                }
            }

            return new PointerExtent(end, inPrimary, inSecondary);
        }
        finally
        {
            active.Remove((entry, register));
            if (createdBackend)
            {
                activeBackend?.Dispose();
            }
        }
    }

    private bool StepGeneric(
        DecodedInstruction instruction,
        MachineFlowKind flow,
        IInstructionFlowClassifier flowClassifier,
        Dictionary<string, long> state,
        HashSet<string> callArgRegs,
        HashSet<string> callerSaved,
        string primaryRet,
        string? secondaryRet,
        ref long end,
        ref long? inPrimary,
        ref long? inSecondary,
        HashSet<(ulong, string)> active,
        List<string>? why)
    {
        var mnem = instruction.NormalizedMnemonic;
        var ptrBytes = Math.Max(1, _abi.PointerSize);

        var memOp = instruction.Operands.FirstOrDefault(o => o.Memory is not null)?.Memory;
        if (memOp is not null && mnem != "lea")
        {
            var isStore = mnem.StartsWith("str", StringComparison.Ordinal)
                || (instruction.Operands.Length > 0 && instruction.Operands[0].Kind == OperandKind.Memory);
            var isLoad = !isStore;

            if (memOp.Base is { } baseReg && state.TryGetValue(baseReg.CanonicalName, out var baseOffset))
            {
                if (memOp.Index is not null)
                {
                    why?.Add("下标访问");
                    return false;
                }

                var at = baseOffset + (memOp.PostIndexed ? 0 : memOp.Displacement);
                if (at < 0)
                {
                    why?.Add("负位移");
                    return false;
                }

                var width = ptrBytes;
                if (instruction.Operands.Length > 0 && instruction.Operands[0].Register is { Width: > 0 } widthReg)
                {
                    width = Math.Max(1, widthReg.Width / 8);
                }

                end = Math.Max(end, at + width);
                if (memOp.WriteBack || memOp.PostIndexed)
                {
                    state[baseReg.CanonicalName] = baseOffset + memOp.Displacement;
                }
            }

            if (isStore)
            {
                foreach (var op in instruction.Operands)
                {
                    if (op.Kind == OperandKind.Register && op.Register is { } dataReg && state.ContainsKey(dataReg.CanonicalName))
                    {
                        why?.Add("指针被存起来");
                        return false;
                    }
                }
            }

            if (isLoad)
            {
                foreach (var op in instruction.Operands.TakeWhile(o => o.Memory is null))
                {
                    if (op.Register is { } destReg && !(memOp.WriteBack && memOp.Base?.CanonicalName == destReg.CanonicalName))
                    {
                        state.Remove(destReg.CanonicalName);
                    }
                }
            }

            return true;
        }

        if (mnem == "lea" && memOp is not null && instruction.Operands.Length > 0 && instruction.Operands[0].Register is { } leaDest)
        {
            if (memOp.Index is null && memOp.Base is { } baseReg && state.TryGetValue(baseReg.CanonicalName, out var baseOffset))
            {
                state[leaDest.CanonicalName] = baseOffset + memOp.Displacement;
            }
            else
            {
                state.Remove(leaDest.CanonicalName);
            }

            return true;
        }

        if (mnem is "add" or "sub" && instruction.Operands.Length >= 2 && instruction.Operands[0].Register is { } arithDest && instruction.Operands[^1].Immediate is { } imm)
        {
            var srcReg = instruction.Operands.Length == 2 ? arithDest : instruction.Operands[1].Register;
            var delta = mnem == "sub" ? -imm : imm;
            if (srcReg is not null && state.TryGetValue(srcReg.CanonicalName, out var srcOffset))
            {
                state[arithDest.CanonicalName] = srcOffset + delta;
            }
            else
            {
                state.Remove(arithDest.CanonicalName);
            }

            return true;
        }

        if (mnem == "mov" && instruction.Operands.Length >= 2 && instruction.Operands[0].Register is { } movDest && instruction.Operands[1].Register is { } movSrc)
        {
            if (state.TryGetValue(movSrc.CanonicalName, out var moved))
            {
                state[movDest.CanonicalName] = moved;
            }
            else
            {
                state.Remove(movDest.CanonicalName);
            }

            return true;
        }

        if (mnem is "cmp" or "cmn" or "tst" or "teq" or "test")
        {
            return true;
        }

        if (flow == MachineFlowKind.DirectCall && (flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is { } callTarget)
        {
            var comesBack = new Dictionary<string, long>(StringComparer.OrdinalIgnoreCase);
            foreach (var (tracked, offset) in state.Where(p => callArgRegs.Contains(p.Key)).ToList())
            {
                if (offset < 0 || QueryGeneric(callTarget, tracked, active, why) is not { } callee)
                {
                    why?.Add($"被调方说不清@0x{callTarget:X}");
                    return false;
                }

                end = Math.Max(end, offset + callee.Bytes);
                if (callee.InX0 is { } moved0)
                {
                    if (comesBack.TryGetValue(primaryRet, out var other) && other != offset + moved0)
                    {
                        return false;
                    }

                    comesBack[primaryRet] = offset + moved0;
                }

                if (secondaryRet is not null && callee.InX1 is { } moved1)
                {
                    if (comesBack.TryGetValue(secondaryRet, out var other) && other != offset + moved1)
                    {
                        return false;
                    }

                    comesBack[secondaryRet] = offset + moved1;
                }
            }

            foreach (var clobbered in state.Keys.Where(callerSaved.Contains).ToList())
            {
                state.Remove(clobbered);
            }

            foreach (var (retReg, retOffset) in comesBack)
            {
                state[retReg] = retOffset;
            }

            return true;
        }

        if (flow == MachineFlowKind.IndirectCall)
        {
            if (state.Keys.Any(callArgRegs.Contains))
            {
                why?.Add("交给间接调用");
                return false;
            }

            foreach (var clobbered in state.Keys.Where(callerSaved.Contains).ToList())
            {
                state.Remove(clobbered);
            }

            return true;
        }

        if (flow == MachineFlowKind.Return)
        {
            if (state.TryGetValue(primaryRet, out var off0))
            {
                if (inPrimary is { } other && other != off0)
                {
                    return false;
                }

                inPrimary = off0;
            }

            if (secondaryRet is not null && state.TryGetValue(secondaryRet, out var off1))
            {
                if (inSecondary is { } other && other != off1)
                {
                    return false;
                }

                inSecondary = off1;
            }

            return true;
        }

        if (flow == MachineFlowKind.DirectBranch && (flowClassifier.GetTarget(instruction) ?? instruction.BranchTarget) is { } tailTarget && importName?.Invoke(tailTarget) is not null && state.Count > 0)
        {
            why?.Add("尾调用导入");
            return false;
        }

        if (flow != MachineFlowKind.Normal)
        {
            return true;
        }

        foreach (var op in instruction.Operands.Skip(1))
        {
            if (op.Register is { } src && state.ContainsKey(src.CanonicalName))
            {
                why?.Add($"别的用法 {instruction.Mnemonic}");
                return false;
            }
        }

        if (instruction.Operands.Length > 0 && instruction.Operands[0].Register is { } writtenReg)
        {
            state.Remove(writtenReg.CanonicalName);
        }

        return true;
    }

    private DecodedInstruction? DecodeGenericAt(IInstructionDecoder decoder, ulong address)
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

        var decoded = decoder.Decode(slice.Span, address, maxInstructions: 1);
        var insn = decoded.Instructions.Length > 0 && decoded.Instructions[0].Address == address
            ? decoded.Instructions[0]
            : null;
        return _genericInstructions.GetOrAdd(address, insn);
    }
}
