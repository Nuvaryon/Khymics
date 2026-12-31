using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

/// <summary>解表得到的原始结果：case 值到目标地址。</summary>
public sealed record DecodedJumpTable(
    ulong BranchAddress,
    ulong TableAddress,
    ImmutableArray<(long Case, ulong Target)> Cases)
{
    /// <summary>索引自身已有范围证明时，取索引 SSA 值的表读取指令地址。</summary>
    public ulong? BoundedIndexLoad { get; init; }
}

/// <summary>分块之后的跳转表：case 值到目标块号，外加 default 块。</summary>
public sealed record ResolvedJumpTable(
    ulong BranchAddress,
    ulong TableAddress,
    ImmutableArray<(long Case, BlockId Target)> Cases,
    BlockId Default)
{
    /// <summary>
    /// 由选择子直接分发（比较树或索引已有限制的紧凑表）：
    /// <see cref="Cases"/> 的值就是选择子的取值（可以稀疏）、<see cref="Default"/> 是其余值的去处，没有上界守卫。
    /// 比较树用原比较常量的类型（字符、枚举）生成标签，自限索引使用整数标签。有独立范围守卫的表为 null。
    /// </summary>
    public SemanticExpression? SparseLabel { get; init; }

    public ulong? BoundedIndexLoad { get; init; }
}

/// <summary>
/// 跨层传递已解出的跳转表。机器层建图时写入（那里才有指令与 <see cref="ElfImage"/>），
/// 结构化层的 switch provider 按分支指令地址取回——语义节点的证据里带着这个地址。
/// </summary>
public sealed class JumpTableRegistry
{
    private readonly Dictionary<ulong, ResolvedJumpTable> _tables = [];
    private readonly Lock _gate = new();
    private long _revision;
    internal long Revision => Volatile.Read(ref _revision);

    public void Add(ResolvedJumpTable table)
    {
        ArgumentNullException.ThrowIfNull(table);
        lock (_gate)
        {
            _tables[table.BranchAddress] = table;
            Interlocked.Increment(ref _revision);
        }
    }

    public bool TryGet(ulong branchAddress, out ResolvedJumpTable table)
    {
        lock (_gate)
        {
            return _tables.TryGetValue(branchAddress, out table!);
        }
    }

    private static long s_synthetic;

    /// <summary>
    /// 给结构化层收出来的分发（<see cref="ResolvedJumpTable.SparseLabel"/>）发一个登记用的键。表按分支指令地址登记，这种分发没有
    /// 自己的 <c>br</c> 指令（根上那条条件分支的地址在内联进别的方法、同一个被调方内联两次时会重复），键取在任何镜像都不会用到的
    /// 高位区间里，全进程不重。
    /// </summary>
    public static ulong AllocateSyntheticAddress() =>
        0xFFFF_0000_0000_0000UL + (ulong)Interlocked.Increment(ref s_synthetic);

    /// <summary>
    /// 只改一张表（按分支指令地址找）的 case 目标：尾巴复制给某个分发块单独发了一份拷贝，
    /// 别的表若也指向原块，仍指原块。
    /// </summary>
    public void RemapCases(ulong branchAddress, IReadOnlyDictionary<int, int> remap)
    {
        ArgumentNullException.ThrowIfNull(remap);
        lock (_gate)
        {
            if (!_tables.TryGetValue(branchAddress, out var table))
            {
                return;
            }

            _tables[branchAddress] = table with
            {
                Cases = table.Cases
                    .Select(item => (item.Case, new BlockId(remap.GetValueOrDefault(item.Target.Id, item.Target.Id))))
                    .ToImmutableArray(),
                Default = new BlockId(remap.GetValueOrDefault(table.Default.Id, table.Default.Id))
            };
            Interlocked.Increment(ref _revision);
        }
    }

    /// <summary>
    /// 空 <c>goto</c> 跳板折叠会删掉块号。jump table 在机器层按当时的块号登记，
    /// 不跟着改的话结构化层会看到「case 目标不在方法里」，整张表作废。
    /// 折叠把 B 接到 T，这里把表里的 B 一并改成 T。
    /// 会话里攒着很多方法的表，块号是各方法自己的：只改 <paramref name="branchAddresses"/>
    /// （当前方法自己的 <c>br</c> 指令地址）那几张，同号的别人的表不能碰——按块号是否「像本方法的」
    /// 去猜，会把被调函数模板里同号的 case 目标改到无关的块上，整个 switch 丢掉。
    /// </summary>
    public void RemapBlocks(
        IReadOnlyDictionary<int, int> remap,
        IReadOnlySet<ulong> branchAddresses)
    {
        ArgumentNullException.ThrowIfNull(remap);
        ArgumentNullException.ThrowIfNull(branchAddresses);
        if (remap.Count == 0 || branchAddresses.Count == 0)
        {
            return;
        }

        int Resolve(int id)
        {
            var current = id;
            var seen = new HashSet<int>();
            while (seen.Add(current) && remap.TryGetValue(current, out var next))
            {
                current = next;
            }

            return current;
        }

        lock (_gate)
        {
            foreach (var branch in branchAddresses)
            {
                if (!_tables.TryGetValue(branch, out var table))
                {
                    continue;
                }

                var cases = table.Cases
                    .Select(item => (item.Case, new BlockId(Resolve(item.Target.Id))))
                    .ToImmutableArray();
                _tables[branch] = table with
                {
                    Cases = cases,
                    Default = new BlockId(Resolve(table.Default.Id))
                };
                Interlocked.Increment(ref _revision);
            }
        }
    }
}

/// <summary>按块解出跳转表；实现方持有目标镜像。</summary>
public interface IJumpTableResolver
{
    /// <param name="methodInstructions">
    /// 整个方法的指令（按地址）。表基址 <c>adrp/add</c> 被编译器提到循环外时，窗口里只剩
    /// <c>ldrh wE, [xT, xIdx, lsl #1]</c>，得回头在方法里找 <c>xT</c> 最后一次的定义。
    /// </param>
    DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null);

    DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries) =>
        TryResolve(blockInstructions, method, methodInstructions);
}

public sealed class ImageJumpTableResolver(IBinaryImage image) : IJumpTableResolver
{
    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));
    internal IBinaryImage Image => _image;

    public ImageJumpTableResolver(ElfImage image)
        : this((IBinaryImage)(image ?? throw new ArgumentNullException(nameof(image))))
    {
    }

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null) =>
        _image.Architecture switch
        {
            BinaryArchitecture.Arm32 => Arm32JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions),
            BinaryArchitecture.X64 => X64JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions),
            _ => Arm64JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions)
        };

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries) =>
        _image.Architecture switch
        {
            BinaryArchitecture.Arm32 => Arm32JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions, maxEntries),
            BinaryArchitecture.X64 => X64JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions, maxEntries),
            _ => Arm64JumpTableResolver.TryResolve(_image, blockInstructions, method, methodInstructions, maxEntries)
        };
}

/// <summary>
/// 识别 clang 在 ARM64 上发的紧凑跳转表：
/// <code>
///   cmp   wIdx, #count      / b.hi default
///   adrp  xT, page          / add xT, xT, #offset     ; 偏移表
///   adr   xB, base                                    ; 目标基址
///   ldrb  wE, [xT, xIdx]                              ; 取一项
///   add   xB, xB, wE, lsl #2                          ; 目标 = 基址 + 项×4
///   br    xB
/// </code>
/// 表项以指令数计，宽度随方法体大小变化（LLVM 的 JumpTableDest8 / 16 / 32）：
/// <c>ldrb</c> 一字节、<c>ldrh</c> 两字节（<c>[xT, xIdx, lsl #1]</c>）、
/// <c>ldrsw</c> 四字节有符号（<c>[xT, xIdx, lsl #2]</c>）。宽度必须照取数指令来：
/// 把两字节表当一字节读，每个 case 都会落到方法开头附近某个碰巧存在的块上，
/// 整段 switch 体从入口不可达，SSA 里读到的全是入口 live-in。
/// 每一项都必须从目标二进制读出并落在方法体内，否则整表判失败——宁可保留显式的
/// "间接分支未解析"，也不发一个猜出来的 switch。
/// <para>
/// 窗口常带着前一个直线段（循环前置块里一串 <c>adrp xN / ldr</c>、别的 <c>add</c>），所以每个量都按寄存器追定义：
/// 表基址是取数指令基址寄存器最后一次的 <c>adrp/add</c>，目标基址是写 <c>br</c> 寄存器的 <c>adr</c>，
/// case 偏置是比较寄存器最后一次的 <c>sub/add #imm</c>。只按助记符拼凑时，TMP_PhoneNumberValidator.Validate 的
/// <c>adrp x28</c> 和无关的 <c>add w29, w22, #1</c> 被拼成表地址，读到的全是 0，十四个 case 全指向同一块。
/// </para>
/// </summary>
public static partial class Arm64JumpTableResolver
{
    public const int DefaultMaxJumpTableEntries = 65536;

    /// <summary>
    /// 解出 case 值到目标地址的映射。块号要等分块完成才知道，所以这里只出地址。
    /// </summary>
    public static DecodedJumpTable? TryResolve(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null) =>
        TryResolve(image, blockInstructions, method, methodInstructions, DefaultMaxJumpTableEntries);

    public static DecodedJumpTable? TryResolve(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries) =>
        ResolveWindow(image, blockInstructions, method,
            methodInstructions is null ? null : new InstructionFlow(methodInstructions, image), maxEntries);

    private static DecodedJumpTable? ResolveWindow(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        InstructionFlow? flow,
        int maxEntries)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(blockInstructions);
        ArgumentNullException.ThrowIfNull(method);
        if (maxEntries <= 0 || blockInstructions.Count == 0)
        {
            return null;
        }

        var shape = Match(blockInstructions, knownBound: null, image: image, flow: flow, maxEntries: maxEntries);
        if (shape is null || shape.EntryCount <= 0 || shape.EntryCount > maxEntries)
        {
            return null;
        }

        if (!shape.IsDirectBranchSlots && shape.TableAddress == 0)
        {
            // 表基址不在窗口里：循环里的 switch 常把 `adrp/add` 提到循环外，块布局还可能把它排到 br 之后。
            if (shape.TableRegister is null
                || flow?.PageAddressReaching(blockInstructions[0].Address, shape.TableRegister) is not { } hoisted)
            {
                return null;
            }

            shape = shape with { TableAddress = hoisted };
        }

        var jumpBase = shape.JumpBase != 0 ? shape.JumpBase : shape.TableAddress;
        if (shape.IsDirectBranchSlots)
        {
            if (jumpBase < method.StartAddress || jumpBase >= method.EndAddress)
            {
                return null;
            }

            var maxMethodEntries = (method.EndAddress - jumpBase) / (ulong)shape.EntryScale;
            if ((ulong)shape.EntryCount > maxMethodEntries)
            {
                return null;
            }
        }
        else if (!TryValidateTableRange(image, shape.TableAddress, shape.EntryCount, shape.EntryWidth))
        {
            return null;
        }

        var cases = ImmutableArray.CreateBuilder<(long Case, ulong Target)>(shape.EntryCount);
        bool IsValidCaseTarget(ref ulong candidate)
        {
            if ((candidate >= method.StartAddress && candidate < method.EndAddress)
                || flow?.Contains(candidate) == true)
            {
                return true;
            }

            if (VeneerResolver.TryDecodeSingleHop(image, candidate, out var hopped)
                && ((hopped >= method.StartAddress && hopped < method.EndAddress)
                    || flow?.Contains(hopped) == true))
            {
                candidate = hopped;
                return true;
            }

            return false;
        }

        if (shape.IsDirectBranchSlots)
        {
            // 直接 PC 相对分支槽表（`adr xB, slots; add xB, xB, xIdx, lsl #2; br xB`）：
            // 每个槽位于 `jumpBase + index * entryScale`，落在方法体内（若是直接 `b target` 则进一步解析其目标）。
            for (var index = 0; index < shape.EntryCount; index++)
            {
                if (!SafeNumerics.TryMulUInt64((ulong)index, (ulong)shape.EntryScale, out var slotDisp)
                    || !SafeNumerics.TryAddUInt64(jumpBase, slotDisp, out var slotAddress))
                {
                    return null;
                }

                if (slotAddress < method.StartAddress || slotAddress >= method.EndAddress)
                {
                    return null;
                }

                var target = slotAddress;
                if (image.TryReadUInt32(slotAddress, out var slotWord)
                    && RawArm64Decoder.ClassifyControlFlow(slotWord, slotAddress, out var branchDest) == RawControlFlow.Branch
                    && IsValidCaseTarget(ref branchDest))
                {
                    target = branchDest;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }
        else if (shape.IsAbsolutePointer)
        {
            for (var index = 0; index < shape.EntryCount; index++)
            {
                if (!SafeNumerics.TryMulUInt64((ulong)index, (ulong)shape.EntryWidth, out var ptrDisp)
                    || !SafeNumerics.TryAddUInt64(shape.TableAddress, ptrDisp, out var ptrAddr)
                    || !image.TryReadRelocatedPointer(ptrAddr, out var target))
                {
                    return null;
                }

                if (!IsValidCaseTarget(ref target))
                {
                    return null;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }
        else
        {
            byte[] entries;
            try
            {
                entries = image.ReadBytes(shape.TableAddress, shape.EntryCount * shape.EntryWidth).ToArray();
            }
            catch (InvalidDataException)
            {
                return null;
            }

            for (var index = 0; index < shape.EntryCount; index++)
            {
                var entry = ReadEntry(entries, index * shape.EntryWidth, shape.EntryWidth, shape.SignedEntries);
                var computed = (Int128)jumpBase + (Int128)entry * shape.EntryScale;
                if (computed < 0 || computed > ulong.MaxValue)
                {
                    return null;
                }

                var target = (ulong)computed;

                // 自证：每个目标都必须落在本方法体或已并入外联岛内，有一个越界就整表作废。
                if (!IsValidCaseTarget(ref target))
                {
                    return null;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }

        if (shape.BoundedIndexLoad.HasValue && cases.Any(item =>
            (item.Target & 3) != 0 || flow is not null && !flow.Contains(item.Target)))
        {
            return null;
        }

        if (shape.BoundedIndexLoad.HasValue && flow is not null
            && !flow.VerifyBoundedEdges(shape, cases.Select(item => item.Target), blockInstructions))
        {
            return null;
        }

        return cases.Count == 0
            ? null
            : new DecodedJumpTable(
                shape.BranchAddress,
                shape.TableAddress,
                cases.ToImmutable()) { BoundedIndexLoad = shape.BoundedIndexLoad };
    }

    private static bool TryValidateTableRange(
        IBinaryImage image,
        ulong tableAddress,
        int entryCount,
        int entryWidth)
    {
        if (entryCount <= 0 || entryWidth <= 0)
        {
            return false;
        }

        ulong? remainingBytes = null;
        if (image.Sections.Length > 0)
        {
            foreach (var section in image.Sections)
            {
                if (section.VirtualAddress != 0
                    && section.Size > 0
                    && !section.IsNoBits
                    && tableAddress >= section.VirtualAddress
                    && tableAddress - section.VirtualAddress < section.Size)
                {
                    remainingBytes = section.Size - (tableAddress - section.VirtualAddress);
                    break;
                }
            }
        }

        if (remainingBytes is null)
        {
            foreach (var segment in image.ReadableMemoryRanges)
            {
                if (segment.IsReadable && segment.ContainsFileAddress(tableAddress))
                {
                    remainingBytes = segment.FileSize - (tableAddress - segment.VirtualAddress);
                    break;
                }
            }
        }

        if (remainingBytes is not { } available)
        {
            return false;
        }

        return (ulong)entryCount <= available / (ulong)entryWidth;
    }

    private static long ReadEntry(byte[] entries, int offset, int width, bool signed) =>
        width switch
        {
            1 => signed ? (sbyte)entries[offset] : entries[offset],
            2 => signed
                ? BinaryPrimitives.ReadInt16LittleEndian(entries.AsSpan(offset, 2))
                : BinaryPrimitives.ReadUInt16LittleEndian(entries.AsSpan(offset, 2)),
            8 => BinaryPrimitives.ReadInt64LittleEndian(entries.AsSpan(offset, 8)),
            _ => signed
                ? BinaryPrimitives.ReadInt32LittleEndian(entries.AsSpan(offset, 4))
                : BinaryPrimitives.ReadUInt32LittleEndian(entries.AsSpan(offset, 4))
        };

    /// <param name="TableAddress">为 0 表示窗口里没有 <c>adrp/add</c>，要按 <paramref name="TableRegister"/> 回头找。</param>
    public sealed record TableShape(
        ulong BranchAddress,
        ulong TableAddress,
        ulong JumpBase,
        int EntryCount,
        long CaseBias,
        int EntryWidth = 1,
        bool SignedEntries = false,
        string? TableRegister = null,
        int EntryScale = 4,
        bool IsAbsolutePointer = false,
        bool IsDirectBranchSlots = false)
    {
        public ulong? BoundedIndexLoad { get; init; }
        internal bool RequiresStateProof { get; init; }
        internal int IndexLoadPosition { get; init; }
        internal int AddPosition { get; init; }
    }

    /// <summary>
    /// <paramref name="register"/> 在 <paramref name="end"/>（不含）之前最后一次的定义求出的地址：
    /// 支持 <c>adrp/add</c>、<c>adr</c> 以及 GOT 间接取表基址（<c>adrp xT, got_page; ldr xT, [xT, #got_off]</c>）。
    /// </summary>
    private static ulong? PageAddressBefore(
        IReadOnlyList<DecodedInstruction> instructions,
        int end,
        string register,
        out bool written,
        IBinaryImage? image = null,
        int start = 0)
    {
        written = false;
        ulong? offset = null;
        for (var index = end - 1; index >= start; index--)
        {
            var instruction = instructions[index];
            if (!WritesRegister(instruction, register))
            {
                continue;
            }

            written = true;
            var text = Texts(instruction);
            var mnemonic = instruction.NormalizedMnemonic;
            if (offset is null
                && mnemonic == "add"
                && text.Length >= 3
                && SameRegister(text[1], register)
                && TryImmediate(text[2], out var added))
            {
                offset = added;
                continue;
            }

            if (mnemonic == "adr" && text.Length >= 2 && TryImmediate(text[1], out var direct))
            {
                return SafeNumerics.TryAddUInt64(direct, offset ?? 0, out var directAddr) ? directAddr : null;
            }

            if (mnemonic == "adrp" && text.Length >= 2 && TryImmediate(text[1], out var page))
            {
                return SafeNumerics.TryAddUInt64(page, offset ?? 0, out var pageAddr) ? pageAddr : null;
            }

            // GOT 间接跳转表基址：`adrp xT, got_page; ldr xT, [xT, #got_off]`。
            if (mnemonic == "ldr"
                && image is not null
                && TryGetGotMemoryOperand(instruction, out var gotBase, out var gotDisp)
                && PageAddressBefore(instructions, index, gotBase, out _, image, start) is { } gotPage)
            {
                var gotSlot = unchecked((ulong)((long)gotPage + gotDisp));
                if (image.TryGetRelocationTarget(gotSlot, out var tableAddress))
                {
                    return SafeNumerics.TryAddUInt64(tableAddress, offset ?? 0, out var tableAddr) ? tableAddr : null;
                }
            }

            return null;
        }

        return null;
    }

    private static bool TryGetGotMemoryOperand(
        DecodedInstruction instruction,
        out string baseRegister,
        out long displacement)
    {
        baseRegister = string.Empty;
        displacement = 0;
        var memory = instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        if (memory is null && instruction.Operands.Any(o => (o.Text ?? string.Empty).TrimStart().StartsWith('[')))
        {
            var operandText = !string.IsNullOrWhiteSpace(instruction.OperandText)
                ? instruction.OperandText
                : string.Join(", ", Texts(instruction));
            memory = Arm64OperandParser.Parse(operandText)
                .FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
        }

        if (memory is { Base: { } baseReg, Index: null, PostIndexed: false, WriteBack: false }
            && IsGeneralRegister(baseReg.Name))
        {
            baseRegister = baseReg.Name;
            displacement = memory.Displacement;
            return true;
        }

        return false;
    }

    private static bool TryResolveRegisterConstant(
        IReadOnlyList<DecodedInstruction> block,
        int beforeIndex,
        string register,
        out long value,
        Func<int, bool>? isJoinPoint = null)
    {
        value = 0;
        var movks = new List<(ulong Imm, int Shift)>();
        for (var i = beforeIndex - 1; i >= 0; i--)
        {
            if (isJoinPoint?.Invoke(i + 1) == true
                || i + 1 < block.Count && block[i].NextAddress != block[i + 1].Address)
            {
                return false;
            }

            var ins = block[i];
            if (Arm64InstructionClassifier.Classify(ins) is not Arm64FlowInstructionKind.Normal)
            {
                return false;
            }
            if (!WritesRegister(ins, register))
            {
                continue;
            }

            var mnemonic = ins.NormalizedMnemonic;
            var text = Texts(ins);
            if (mnemonic == "movk" && text.Length >= 2 && TryImmediate(text[1], out var kImm))
            {
                var kShift = text.Length >= 3 ? ParseShiftAmount(text[2]) : 0;
                movks.Add((kImm & 0xFFFFUL, kShift));
                continue;
            }

            if (mnemonic is "mov" or "movz" or "movn" && text.Length >= 2)
            {
                if (TryImmediateSigned(text[1], out var baseVal))
                {
                    var bShift = text.Length >= 3 ? ParseShiftAmount(text[2]) : 0;
                    ulong acc = mnemonic == "movn"
                        ? ~(unchecked((ulong)baseVal) << bShift)
                        : unchecked((ulong)baseVal) << bShift;
                    for (var k = movks.Count - 1; k >= 0; k--)
                    {
                        var (imm, sh) = movks[k];
                        acc = (acc & ~(0xFFFFUL << sh)) | (imm << sh);
                    }

                    value = register.StartsWith('w') || register.StartsWith('W')
                        ? unchecked((int)(uint)acc)
                        : unchecked((long)acc);
                    return true;
                }
            }

            return false;
        }

        return false;
    }

    private static int ParseShiftAmount(string text)
    {
        var hash = text.IndexOf('#');
        if (hash < 0)
        {
            return 0;
        }

        var num = text[(hash + 1)..].Trim();
        var ok = num.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? int.TryParse(num[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var shift)
            : int.TryParse(num, NumberStyles.Integer, CultureInfo.InvariantCulture, out shift);
        return ok && shift is >= 0 and < 64 ? shift : 0;
    }

    private static bool TryImmediateSigned(string text, out long value)
    {
        value = 0;
        var span = text.AsSpan().Trim();
        if (span.StartsWith("#"))
        {
            span = span[1..];
        }

        var negative = span.StartsWith("-");
        if (negative)
        {
            span = span[1..];
        }

        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var hex))
        {
            value = negative ? unchecked(-(long)hex) : unchecked((long)hex);
            return true;
        }

        if (long.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out var dec))
        {
            value = negative ? -dec : dec;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 这条指令写不写 <paramref name="register"/>（w/x 同号算同一个）：目的寄存器是第一个操作数，成对取数还写第二个；
    /// 独占存写状态寄存器 Operands[0]，LSE 原子读写写 Operands[1]；存储、比较、测试、分支、返回、屏障不写目标寄存器。
    /// </summary>
    internal static bool WritesRegister(DecodedInstruction instruction, string register)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic is "cmp" or "cmn" or "tst" or "ccmp" or "ccmn" or "fcmp" or "fcmpe" or "fccmp" or "fccmpe"
            or "prfm" or "ret" or "retaa" or "retab" or "msr" or "dc" or "ic" or "at" or "tlbi"
            or "setf8" or "setf16" or "rmif" or "cfinv" or "axflag" or "xaflag"
            or "nop" or "yield" or "dmb" or "dsb" or "isb" or "clrex"
            || mnemonic is "b" or "bl" or "br" or "blr" or "braa" or "brab" or "braaz" or "brabz" or "blraa" or "blrab" or "blraaz" or "blrabz" or "brk" or "bti"
            || mnemonic.StartsWith("b.", StringComparison.Ordinal)
            || mnemonic.StartsWith("bc.", StringComparison.Ordinal)
            || mnemonic.StartsWith("tb", StringComparison.Ordinal)
            || mnemonic.StartsWith("cb", StringComparison.Ordinal)
            || instruction.Operands.Length == 0)
        {
            return false;
        }

        var text = Texts(instruction);
        if (instruction.Operands.Any(o => o.Memory is { Base: { } basis } memory
            && (memory.WriteBack || memory.PostIndexed) && SameRegister(basis.Name, register)))
        {
            return true;
        }

        if (mnemonic.StartsWith("stxr", StringComparison.Ordinal)
            || mnemonic.StartsWith("stlxr", StringComparison.Ordinal)
            || mnemonic is "stxp" or "stlxp")
        {
            return SameRegister(text[0], register);
        }

        if (mnemonic.StartsWith("st", StringComparison.Ordinal))
        {
            return false;
        }

        if (mnemonic.StartsWith("ldadd", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldclr", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldeor", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldset", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldsmax", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldsmin", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldumax", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldumin", StringComparison.Ordinal)
            || mnemonic.StartsWith("swp", StringComparison.Ordinal))
        {
            return text.Length >= 2 && SameRegister(text[1], register);
        }

        return SameRegister(text[0], register)
            || ((mnemonic.StartsWith("ldp", StringComparison.Ordinal) || mnemonic is "ldnp" or "ldxp" or "ldaxp")
                && text.Length >= 2 && SameRegister(text[1], register));
    }

    private static string[] Texts(DecodedInstruction instruction) =>
        [.. instruction.Operands.Select(item => item.Text ?? string.Empty)];

    /// <summary>通用寄存器 <c>wN</c> / <c>xN</c>（N 为 0–30）。</summary>
    private static bool IsGeneralRegister(string text) => RegisterNumber(text) is not null;

    /// <summary>同一个通用寄存器：<c>w8</c> 与 <c>x8</c> 是同一个（写 w 清零高 32 位）。</summary>
    private static bool SameRegister(string left, string right) =>
        RegisterNumber(left) is { } number && number == RegisterNumber(right);

    private static int? RegisterNumber(string text)
    {
        var span = text.AsSpan().Trim();
        return span.Length >= 2
            && (span[0] is 'w' or 'x' or 'W' or 'X')
            && int.TryParse(span[1..], NumberStyles.None, CultureInfo.InvariantCulture, out var number)
            && number <= 30
                ? number
                : null;
    }

    /// <summary><c>[x24, x11, lsl #1]</c> 里的基址寄存器。</summary>
    private static string? BaseRegister(DecodedInstruction load)
    {
        foreach (var operand in load.Operands)
        {
            var text = operand.Text ?? string.Empty;
            if (!text.StartsWith('['))
            {
                continue;
            }

            var inner = text.TrimStart('[').TrimEnd(']');
            var comma = inner.IndexOf(',');
            var register = (comma >= 0 ? inner[..comma] : inner).Trim();
            return register.Length > 0 ? register : null;
        }

        return null;
    }

    /// <summary>判断 <c>ldr</c> 是否是带索引寄存器的查表加载（<c>[xT, xIdx, lsl #N]</c>），排除普通常量位移加载。</summary>
    private static bool IsIndexedTableLoad(DecodedInstruction instruction)
    {
        foreach (var operand in instruction.Operands)
        {
            if (operand.Memory is { Base: not null, Index: not null })
            {
                return true;
            }

            var text = operand.Text ?? string.Empty;
            if (!text.StartsWith('['))
            {
                continue;
            }

            var inner = text.TrimStart('[').TrimEnd(']');
            var parts = inner.Split(',');
            if (parts.Length >= 2 && IsGeneralRegister(parts[1]))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryCompareBound(
        IReadOnlyList<DecodedInstruction> instructions,
        int index,
        out ulong bound,
        Func<int, bool>? isJoinPoint = null)
    {
        bound = 0;
        if (index < 0 || index >= instructions.Count)
        {
            return false;
        }

        var ins = instructions[index];
        var mnemonic = ins.NormalizedMnemonic;
        var text = Texts(ins);
        var source = mnemonic switch { "cmp" => 0, "subs" => 1, _ => -1 };
        return source >= 0 && text.Length > source + 1 && IsGeneralRegister(text[source])
            && TryArithmeticConstant(instructions, index, source, text, out bound, isJoinPoint);
    }

    private static bool TryArithmeticConstant(IReadOnlyList<DecodedInstruction> instructions, int index,
        int source, string[] text, out ulong constant, Func<int, bool>? isJoinPoint)
    {
        constant = 0;
        var rhs = text[source + 1];
        var width = text[source].Trim().StartsWith("w", StringComparison.OrdinalIgnoreCase) ? 32 : 64;
        var modifier = OperandModifier.None;
        if (text.Length > source + 3 || text.Length == source + 3
            && !Arm64OperandParser.TryParseShiftOrExtendModifier(text[source + 2], out modifier))
        {
            return false;
        }

        ulong bits;
        if (TryImmediate(rhs, out bits))
        {
            if (!modifier.IsNone && modifier is not { Kind: OperandShiftKind.Lsl, Amount: 12 })
            {
                return false;
            }
        }
        else
        {
            if (!IsGeneralRegister(rhs)
                || !TryResolveRegisterConstant(instructions, index, rhs, out var value, isJoinPoint))
            {
                return false;
            }
            bits = unchecked((ulong)value);
        }
        if (modifier.Amount >= width || modifier.Kind is OperandShiftKind.Ror or OperandShiftKind.Msl
            || !modifier.TryEvaluate(bits, width, out var adjusted, out _))
        {
            return false;
        }
        constant = width == 32 ? adjusted & uint.MaxValue : adjusted;
        return true;
    }

    /// <summary>
    /// 只做形态识别，不读镜像。支持：
    /// 1) LLVM 紧凑偏移表（<c>adr xB; ldrb/ldrsb/ldrh/ldrsh/ldrsw/ldr wE; add xB, xB, wE, lsl #2; br xB</c>）；
    /// 2) 表基址相对 32 位偏移表（<c>adrp/add xT; ldrsw xE, [xT, xIdx, lsl #2]; add xB, xT, xE; br xB</c>）；
    /// 3) 64 位绝对指针表（<c>adrp/add xT; ldr xB, [xT, xIdx, lsl #3]; br xB</c>）；
    /// 同时兼容 PAC 间接分支 <c>braa / brab / braaz / brabz</c>。
    /// </summary>
    /// <summary><c>[x24, x11, lsl #1]</c> 里的索引寄存器。</summary>
    private static string? IndexRegister(DecodedInstruction load)
    {
        foreach (var operand in load.Operands)
        {
            if (operand.Memory is { Index: { } idx })
            {
                return idx.Name;
            }

            var text = operand.Text ?? string.Empty;
            if (!text.StartsWith('['))
            {
                continue;
            }

            var inner = text.TrimStart('[').TrimEnd(']');
            var parts = inner.Split(',');
            if (parts.Length >= 2 && IsGeneralRegister(parts[1]))
            {
                return parts[1].Trim();
            }
        }

        return null;
    }

    public static TableShape? Match(IReadOnlyList<DecodedInstruction> block, FlowBound? knownBound = null, IBinaryImage? image = null) =>
        Match(block, knownBound, image, flow: null, maxEntries: DefaultMaxJumpTableEntries);

    public static TableShape? Match(IReadOnlyList<DecodedInstruction> block, FlowBound? knownBound, IBinaryImage? image, int maxEntries) =>
        Match(block, knownBound, image, flow: null, maxEntries: maxEntries);

    private static TableShape? Match(
        IReadOnlyList<DecodedInstruction> block,
        FlowBound? knownBound,
        IBinaryImage? image,
        InstructionFlow? flow,
        int maxEntries = DefaultMaxJumpTableEntries)
    {
        if (block.Count == 0 || maxEntries <= 0)
        {
            return null;
        }

        var branch = block[^1];
        if (branch.NormalizedMnemonic is not ("br" or "braa" or "brab" or "braaz" or "brabz")
            || branch.Operands.Length == 0)
        {
            return null;
        }

        var branchRegister = branch.Operands[0].Text ?? string.Empty;
        var effectiveBranchRegister = ResolveEffectiveBranchRegister(block, branchRegister);
        ulong? jumpBase = null;
        var domain = flow ?? new InstructionFlow(block, image);
        var load = -1;
        var addAfterLoad = -1;
        var addToBranch = -1;

        for (var index = 0; index < block.Count - 1; index++)
        {
            var text = Texts(block[index]);
            switch (block[index].NormalizedMnemonic)
            {
                case "adr" when text.Length >= 2 && SameRegister(text[0], effectiveBranchRegister) && TryImmediate(text[1], out var target):
                    // JumpTableDest 展开成 adr xD / 取一项 / add xD, xD, wE, lsl #2 / br xD：目标基址是写 br 寄存器的那条 adr。
                    jumpBase = target;
                    break;
                case "ldrb" or "ldrsb" or "ldrh" or "ldrsh" or "ldrsw" when load < 0 || IsIndexedTableLoad(block[index]):
                    load = index;
                    break;
                case "ldr" when IsIndexedTableLoad(block[index]):
                    load = index;
                    break;
                case "add" when text.Length >= 3 && SameRegister(text[0], effectiveBranchRegister):
                    addToBranch = index;
                    if (load >= 0)
                    {
                        addAfterLoad = index;
                    }
                    break;
            }
        }

        // 形态 4：直接 PC 相对分支槽表（无 ldr，如 `adr / adrp+add xB, table; add xB, xB, xIdx, lsl #2; br xB`）。
        if (load < 0 && addToBranch >= 0)
        {
            var addText = Texts(block[addToBranch]);
            var lhs = addText.Length >= 2 ? addText[1].Split(',')[0].Trim() : string.Empty;
            var rhs = addText.Length >= 3 ? addText[2].Split(',')[0].Trim() : string.Empty;
            string? idxReg = null;
            if (jumpBase is null)
            {
                var primary = SameRegister(lhs, effectiveBranchRegister) ? lhs : rhs;
                var secondary = SameRegister(primary, lhs) ? rhs : lhs;
                if (IsGeneralRegister(primary))
                {
                    jumpBase = PageAddressBefore(block, addToBranch, primary, out _, image)
                        ?? flow?.PageAddressReaching(block[addToBranch].Address, primary);
                    if (jumpBase is not null)
                    {
                        idxReg = secondary;
                    }
                }

                if (jumpBase is null && IsGeneralRegister(secondary))
                {
                    jumpBase = PageAddressBefore(block, addToBranch, secondary, out _, image)
                        ?? flow?.PageAddressReaching(block[addToBranch].Address, secondary);
                    if (jumpBase is not null)
                    {
                        idxReg = primary;
                    }
                }
            }
            else
            {
                idxReg = addText.Length >= 3
                    ? (SameRegister(lhs, effectiveBranchRegister) ? rhs : lhs)
                    : null;
            }

            if (jumpBase is { } directBase)
            {
                var direct = knownBound ?? domain.GuardReaching(block[addToBranch].Address, idxReg, maxEntries);
                var directCount = direct?.Count;
                var directScale = ParseAddEntryScale(block[addToBranch], defaultScale: 1);
                if (directCount is > 0 && directCount.Value <= maxEntries && directScale is 4 or 8 or 16)
                {
                    var directBias = direct!.Value.Bias;
                    return new TableShape(
                        branch.Address,
                        directBase,
                        directBase,
                        directCount.Value,
                        directBias,
                        EntryWidth: directScale,
                        SignedEntries: false,
                        TableRegister: null,
                        EntryScale: directScale,
                        IsAbsolutePointer: false,
                        IsDirectBranchSlots: true);
                }
            }

            return null;
        }

        if (load < 0 || BaseRegister(block[load]) is not { } tableRegister)
        {
            return null;
        }

        var indexReg = IndexRegister(block[load]);
        var boundedCount = indexReg is not null ? MaskedEntryCount(block, load, indexReg, flow, maxEntries) : null;
        var guard = boundedCount.HasValue ? null : knownBound ?? domain.GuardReaching(block[load].Address, indexReg, maxEntries);
        int? count = boundedCount ?? guard?.Count;

        var fromState = false;
        if (count is null && indexReg is not null && flow?.StateCount(block[load].Address, indexReg, maxEntries) is { } states)
        {
            count = boundedCount = states;
            fromState = true;
        }

        if (count is not > 0 || count.Value > maxEntries)
        {
            return null;
        }

        var loadInstruction = block[load];
        var loadText = Texts(loadInstruction);
        var loaded = loadInstruction.NormalizedMnemonic;
        var isAbsolutePointer = false;
        var entryScale = 1;
        int entryWidth;
        bool signedEntries;

        if (loaded == "ldr")
        {
            var destText = loadText.Length > 0 ? loadText[0].Trim() : string.Empty;
            var is64BitLoad = destText.StartsWith('x') || destText.StartsWith('X');
            if (is64BitLoad && SameRegister(destText, effectiveBranchRegister) && jumpBase is null && addAfterLoad < 0)
            {
                isAbsolutePointer = true;
                entryWidth = 8;
                signedEntries = false;
                entryScale = 1;
            }
            else if (!is64BitLoad)
            {
                entryWidth = 4;
                signedEntries = false;
            }
            else
            {
                return null;
            }
        }
        else
        {
            entryWidth = loaded switch
            {
                "ldrh" or "ldrsh" => 2,
                "ldrsw" => 4,
                _ => 1
            };
            signedEntries = loaded is "ldrsb" or "ldrsh" or "ldrsw";
        }

        // 无 adr 时：接受 64 位绝对指针表、表基址相对偏移表（add xB, xT, xE [, lsl #s]）或 adrp+add 独立基址偏移表（add xB, xBase, xE [, lsl #s]）。
        var resolvedJumpBase = jumpBase ?? 0UL;
        if (!isAbsolutePointer && jumpBase is null)
        {
            if (addAfterLoad < 0)
            {
                return null;
            }

            var addText = Texts(block[addAfterLoad]);
            var usesTableBase = addText.Length >= 3
                && (SameRegister(addText[1], tableRegister) || SameRegister(addText[2], tableRegister));
            if (!usesTableBase)
            {
                var loadDest = loadText.Length > 0 ? loadText[0].Trim() : string.Empty;
                var addLhs = addText.Length >= 2 ? addText[1].Split(',')[0].Trim() : string.Empty;
                var addRhs = addText.Length >= 3 ? addText[2].Split(',')[0].Trim() : string.Empty;
                var baseReg = SameRegister(addLhs, loadDest) ? addRhs : addLhs;
                if (!IsGeneralRegister(baseReg))
                {
                    return null;
                }

                var adrpJumpBase = PageAddressBefore(block, addAfterLoad, baseReg, out _, image)
                    ?? flow?.PageAddressReaching(block[addAfterLoad].Address, baseReg);
                if (adrpJumpBase is null)
                {
                    return null;
                }

                resolvedJumpBase = adrpJumpBase.Value;
            }

            entryScale = ParseAddEntryScale(block[addAfterLoad], defaultScale: 1);
        }
        else if (!isAbsolutePointer && addAfterLoad >= 0)
        {
            // AArch64 `add xB, xB, xE` 无移位时缩放必为 1（字节偏移表），带 `lsl #2`/`uxtw #2`/`sxtw #2` 才是 4。
            entryScale = ParseAddEntryScale(block[addAfterLoad], defaultScale: 1);
        }

        if (boundedCount.HasValue && !ProvesBranchDependency(block, load, addAfterLoad, isAbsolutePointer, entryWidth, jumpBase, flow))
        {
            return null;
        }

        // 表基址：取数指令基址寄存器在它之前最后一次的 adrp/add（或 GOT 间接加载）。
        var table = PageAddressBefore(block, load, tableRegister, out var written, image);
        if (written && table is null)
        {
            table = flow?.PageAddressReaching(block[load].Address, tableRegister);
            if (table is null)
            {
                return null;
            }
        }

        if (fromState)
        {
            table ??= flow?.PageAddressReaching(loadInstruction.Address, tableRegister);
            if (image is null || table is not { } address
                || !HasIndependentTableExtent(image, address, entryWidth, count.Value))
            {
                return null;
            }
        }

        var tableBias = guard?.Bias ?? 0;
        return new TableShape(
            branch.Address,
            table ?? 0,
            resolvedJumpBase,
            count.Value,
            tableBias,
            entryWidth,
            signedEntries,
            tableRegister,
            entryScale,
            isAbsolutePointer)
        {
            BoundedIndexLoad = boundedCount.HasValue ? loadInstruction.Address : null,
            IndexLoadPosition = load,
            AddPosition = addAfterLoad,
            RequiresStateProof = fromState
        };
    }

    private static bool ProvesBranchDependency(
        IReadOnlyList<DecodedInstruction> block,
        int load,
        int add,
        bool absolute,
        int entryWidth,
        ulong? jumpBase,
        InstructionFlow? flow)
    {
        var read = block[load];
        var memory = read.Operands.FirstOrDefault(o => o.Memory is not null)?.Memory
            ?? Arm64OperandParser.Parse(string.Join(", ", Texts(read))).FirstOrDefault(o => o.Memory is not null)?.Memory;
        if (memory is not { Index: not null, PostIndexed: false, WriteBack: false, Displacement: 0 }
            || memory.Shift is < 0 or > 3 || 1 << memory.Shift != entryWidth)
        {
            return false;
        }

        // 无范围守卫时必须证明 br 的值实际来自这次读取。中途的入口可能跳过读表。
        var required = Texts(block[^1])[0];
        var combined = absolute;
        for (var i = block.Count - 2; i >= load; i--)
        {
            var instruction = block[i];
            if (flow?.IsJumpTarget(block[i + 1].Address) == true
                || instruction.NextAddress != block[i + 1].Address
                || Arm64InstructionClassifier.Classify(instruction) != Arm64FlowInstructionKind.Normal)
            {
                return false;
            }

            if (!WritesRegister(instruction, required))
            {
                continue;
            }

            var text = Texts(instruction);
            if (i == load)
            {
                return combined && SameRegister(text[0], required);
            }

            if (!combined && i == add && text.Length >= 3)
            {
                // 带移位的右操作数是偏移，下标与基址不可使用同一寄存器。
                required = text[2].Split(',')[0].Trim();
                if (SameRegister(required, text[1]) || !SameRegister(required, Texts(read)[0])
                    || jumpBase.HasValue && PageAddressBefore(block, i, text[1], out _) != jumpBase)
                {
                    return false;
                }

                combined = true;
            }
            else if (instruction.NormalizedMnemonic == "mov" && text.Length == 2 && IsGeneralRegister(text[1]))
            {
                required = text[1];
            }
            else
            {
                return false;
            }
        }

        return false;
    }

    private static int? MaskedEntryCount(
        IReadOnlyList<DecodedInstruction> block,
        int load,
        string index,
        InstructionFlow? flow,
        int maxEntries)
    {
        // 只用低位连续掩码证明完整的 [0, mask] 域。中途有别的入口或重定义时不能用这个证明。
        for (var i = load - 1; i >= 0; i--)
        {
            var instruction = block[i];
            if (flow?.IsJumpTarget(block[i + 1].Address) == true
                || instruction.NextAddress != block[i + 1].Address
                || Arm64InstructionClassifier.Classify(instruction) != Arm64FlowInstructionKind.Normal)
            {
                return null;
            }

            if (!WritesRegister(instruction, index))
            {
                continue;
            }

            if (instruction.NormalizedMnemonic != "and"
                || Texts(instruction) is not [_, var source, var immediate]
                || !IsGeneralRegister(source) || !TryImmediate(immediate, out var mask)
                || mask == 0 || mask >= uint.MaxValue || (mask & (mask + 1)) != 0)
            {
                return null;
            }

            var tighter = (flow ?? new InstructionFlow(block)).GuardReaching(instruction.Address, source, maxEntries, mask);
            var count = tighter is { } bound ? Math.Min(mask + 1, (ulong)bound.Count) : mask + 1;
            return count <= (ulong)maxEntries ? (int)count : null;
        }

        return null;
    }

    private static string ResolveEffectiveBranchRegister(
        IReadOnlyList<DecodedInstruction> block,
        string branchRegister)
    {
        var current = branchRegister;
        for (var i = block.Count - 2; i >= 0; i--)
        {
            var ins = block[i];
            if (Arm64InstructionClassifier.Classify(ins) != Arm64FlowInstructionKind.Normal)
            {
                break;
            }

            if (!WritesRegister(ins, current))
            {
                continue;
            }

            var text = Texts(ins);
            if (ins.NormalizedMnemonic == "mov" && text.Length >= 2 && IsGeneralRegister(text[1]))
            {
                current = text[1];
                continue;
            }

            if (ins.NormalizedMnemonic == "orr"
                && text.Length >= 3
                && text[1].Trim().ToLowerInvariant() is "xzr" or "wzr"
                && IsGeneralRegister(text[2]))
            {
                current = text[2];
                continue;
            }

            break;
        }

        return current;
    }

    private static int ParseAddEntryScale(DecodedInstruction addInstruction, int defaultScale = 1)
    {
        var modifier = Arm64LiftContext.ExtractRegisterModifier(addInstruction.Operands);
        if (!modifier.IsNone && modifier.Amount is >= 0 and <= 4)
        {
            return 1 << modifier.Amount;
        }

        var text = !string.IsNullOrWhiteSpace(addInstruction.OperandText)
            ? addInstruction.OperandText
            : string.Join(", ", addInstruction.Operands.Select(o => o.Text ?? string.Empty));
        if (!string.IsNullOrWhiteSpace(text))
        {
            var hash = text.LastIndexOf('#');
            if (hash >= 0)
            {
                var raw = text[(hash + 1)..].Trim();
                var parsed = raw.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                    ? int.TryParse(raw[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var shift)
                    : int.TryParse(raw, NumberStyles.Integer, CultureInfo.InvariantCulture, out shift);
                if (parsed && shift is >= 0 and <= 4)
                {
                    return 1 << shift;
                }
            }
        }

        return defaultScale;
    }

    /// <summary>沿控制流找到的索引上界：<c>cmp</c> 的立即数 + 1 与 case 偏置。</summary>
    public readonly record struct FlowBound(int Count, long Bias);

    /// <summary>
    /// 方法指令上的控制流（还没切块）：顺序落下 + 直接分支。到达定义按路径走，不按地址：地址顺序不是控制流顺序，
    /// <c>adrp</c> 可能排在 <c>br</c> 之后，<c>cmp</c> 可能隔着别的 <c>br</c>。所有路径的答案一致才算数。
    /// </summary>
    private sealed partial class InstructionFlow
    {
        private const int MaximumVisited = 4096;

        private readonly IReadOnlyList<DecodedInstruction> _instructions;
        private readonly IBinaryImage? _image;
        private readonly Dictionary<ulong, int> _indexByAddress = [];
        private readonly Dictionary<int, List<int>> _jumpsTo = [];

        public InstructionFlow(IReadOnlyList<DecodedInstruction> instructions, IBinaryImage? image = null)
        {
            _instructions = instructions;
            _image = image;
            for (var index = 0; index < instructions.Count; index++)
            {
                _indexByAddress[instructions[index].Address] = index;
            }

            for (var index = 0; index < instructions.Count; index++)
            {
                var kind = Arm64InstructionClassifier.Classify(instructions[index]);
                if (kind is Arm64FlowInstructionKind.Conditional or Arm64FlowInstructionKind.DirectBranch
                    && Arm64InstructionClassifier.GetTarget(instructions[index]) is { } target
                    && _indexByAddress.TryGetValue(target, out var destination))
                {
                    AddEdge(index, destination);
                }
            }
        }

        public bool Contains(ulong address) => _indexByAddress.ContainsKey(address);

        public bool IsJumpTarget(ulong address) =>
            _indexByAddress.TryGetValue(address, out var index) && _jumpsTo.ContainsKey(index);

        private bool FallsThroughTo(int index)
        {
            var prev = _instructions[index - 1];
            var curr = _instructions[index];
            return curr.Address == prev.NextAddress
                && InstructionSubstitutions.IsIslandAddress(prev.Address) == InstructionSubstitutions.IsIslandAddress(curr.Address)
                && Arm64InstructionClassifier.Classify(prev) is not (Arm64FlowInstructionKind.DirectBranch or Arm64FlowInstructionKind.IndirectBranch or Arm64FlowInstructionKind.Return);
        }

        private IEnumerable<int> Predecessors(int index, bool includePending = false)
        {
            // Until a dispatch is solved, its new targets cannot contribute facts
            // to an already reachable instruction. Recheck them in the next round.
            var filter = !includePending && _reachable?[index] == true;
            if (index > 0 && (!filter || _reachable![index - 1]) && FallsThroughTo(index))
            {
                yield return index - 1;
            }

            if (_jumpsTo.TryGetValue(index, out var sources))
            {
                foreach (var source in sources)
                {
                    if (!filter || _reachable![source])
                    {
                        yield return source;
                    }
                }
            }
        }

        /// <summary>
        /// 跨基本块到达定义解析跳转表索引偏置（<c>sub w8, w0, #bias</c> / <c>add w8, w0, #neg</c>）：
        /// Clang 常在 <c>sub w8, w0, #bias</c> 与 <c>cmp w8, #N; b.hi default</c> 之间插入空判/守卫分支，
        /// 单块回扫在块边界截断返回 0 会造成静默偏移错 case。本方法沿 CFG 前驱工作表跨块回溯，
        /// 要求所有到达路径给出一致偏置（任一路径冲突或未定义则保守退回 0）。
        /// </summary>
        public long IndexBiasReaching(int compareIndex)
        {
            if (compareIndex < 0 || compareIndex >= _instructions.Count || compareIndex == _entry)
            {
                return 0;
            }

            var compareIns = _instructions[compareIndex];
            var compareTexts = Texts(compareIns);
            if (compareTexts.Length == 0)
            {
                return 0;
            }

            // `subs wDst, wSrc, #imm` 首操作数是目标寄存器，比较源是 compareTexts[1]；`cmp wSrc, #imm` 首操作数即比较源。
            var initialReg = compareIns.NormalizedMnemonic is "subs" or "adds" && compareTexts.Length >= 3
                ? compareTexts[1]
                : compareTexts[0];
            long? agreedBias = null;
            var visited = new HashSet<(int Index, string Reg)>();
            var pending = new Stack<(int Index, string Reg)>();
            foreach (var pred in Predecessors(compareIndex))
            {
                pending.Push((pred, initialReg));
            }

            if (pending.Count == 0)
            {
                return 0;
            }

            while (pending.TryPop(out var state))
            {
                if (!visited.Add(state))
                {
                    continue;
                }

                if (visited.Count > MaximumVisited)
                {
                    return 0;
                }

                var (idx, reg) = state;
                var ins = _instructions[idx];
                var calleeSaved = RegisterNumber(reg) is >= 19 and <= 29;
                if (!calleeSaved
                    && Arm64InstructionClassifier.Classify(ins) is Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.IndirectCall)
                {
                    return 0;
                }

                if (WritesRegister(ins, reg))
                {
                    var text = Texts(ins);
                    long? pathBias;
                    switch (ins.NormalizedMnemonic)
                    {
                        case "sub" or "subs" or "add" or "adds" when text.Length >= 3
                            && TryArithmeticConstant(_instructions, idx, 1, text, out var raw, _jumpsTo.ContainsKey):
                            var offset = Width(text[1]) == uint.MaxValue ? unchecked((int)raw) : unchecked((long)raw);
                            if (offset == long.MinValue)
                            {
                                return 0;
                            }
                            pathBias = ins.NormalizedMnemonic is "sub" or "subs" ? offset : -offset;
                            break;
                        case "mov" or "uxtw" when text.Length >= 2 && IsGeneralRegister(text[1]):
                            if (idx == _entry)
                            {
                                return 0;
                            }
                            var beforeCopy = pending.Count;
                            foreach (var pred in Predecessors(idx))
                            {
                                pending.Push((pred, text[1]));
                            }

                            if (pending.Count == beforeCopy)
                            {
                                return 0;
                            }
                            continue;
                        default:
                            return 0;
                    }

                    if (agreedBias is { } prev && prev != pathBias)
                    {
                        return 0;
                    }

                    agreedBias = pathBias;
                    continue;
                }

                var predCount = 0;
                foreach (var pred in Predecessors(idx))
                {
                    predCount++;
                    pending.Push((pred, reg));
                }

                if (predCount == 0 || idx == _entry)
                {
                    return 0;
                }
            }

            return agreedBias ?? 0;
        }

        private static bool WritesFlags(DecodedInstruction instruction) =>
            instruction.NormalizedMnemonic is "cmp" or "cmn" or "tst" or "ccmp" or "ccmn" or "fcmp" or "fcmpe" or "fccmp" or "fccmpe"
                or "adds" or "subs" or "ands" or "bics" or "adcs" or "sbcs" or "negs" or "ngcs"
                or "rmif" or "setf8" or "setf16" or "cfinv" or "axflag" or "xaflag"
                || instruction.NormalizedMnemonic == "msr" && Texts(instruction) is [var flag, ..]
                    && flag.Equals("nzcv", StringComparison.OrdinalIgnoreCase);

        /// <summary>
        /// <paramref name="address"/> 之前（按控制流）基址寄存器的到达定义：每条路径上最后一次写都得是同一对 <c>adrp/add</c>（含跨基本块拆分的 <c>adrp</c> + GOT <c>ldr</c>/<c>add</c>）。
        /// x19–x29 跨调用不变（AAPCS64；省帧指针时 x29 就是普通的被调保存寄存器），别的寄存器遇到调用算没找到。
        /// </summary>
        public ulong? PageAddressReaching(ulong address, string register) =>
            PageAddressReaching(address, register, memo: []);

        private ulong? PageAddressReaching(
            ulong address,
            string register,
            Dictionary<(ulong Address, string Register), ulong?> memo)
        {
            var regKey = RegisterNumber(register) is { } regNum ? $"r{regNum}" : register.ToLowerInvariant();
            var memoKey = (address, regKey);
            if (memo.TryGetValue(memoKey, out var cached))
            {
                return cached;
            }

            if (!_indexByAddress.TryGetValue(address, out var start) || start == _entry)
            {
                return null;
            }

            // 置 null 哨兵以拦截递归环形路径（如循环内自写 `ldr x19, [x19, #off]`）。
            memo[memoKey] = null;

            ulong? found = null;
            var seen = new HashSet<int>();
            var pending = new Stack<int>(Predecessors(start));
            var calleeSaved = RegisterNumber(register) is >= 19 and <= 29;
            while (pending.TryPop(out var index))
            {
                if (!seen.Add(index))
                {
                    continue;
                }

                if (seen.Count > MaximumVisited)
                {
                    return null;
                }

                var instruction = _instructions[index];
                if (!calleeSaved
                    && Arm64InstructionClassifier.Classify(instruction) is Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.IndirectCall)
                {
                    return null;
                }

                if (WritesRegister(instruction, register))
                {
                    var blockStart = ContiguousBlockStart(index);
                    var value = PageAddressBefore(_instructions, index + 1, register, out _, _image, blockStart);
                    if (value is null)
                    {
                        var text = Texts(instruction);
                        var mnemonic = instruction.NormalizedMnemonic;
                        if (mnemonic == "ldr"
                            && _image is not null
                            && text.Length >= 2
                            && SameRegister(text[0], register)
                            && TryGetGotMemoryOperand(instruction, out var gotBase, out var gotDisp)
                            && PageAddressReaching(instruction.Address, gotBase, memo) is { } gotPage)
                        {
                            var gotSlot = unchecked((ulong)((long)gotPage + gotDisp));
                            if (_image.TryGetRelocationTarget(gotSlot, out var resolvedTarget))
                            {
                                value = resolvedTarget;
                            }
                        }
                        else if (mnemonic == "add"
                            && text.Length >= 3
                            && SameRegister(text[0], register)
                            && IsGeneralRegister(text[1])
                            && TryImmediate(text[2], out var added)
                            && PageAddressReaching(instruction.Address, text[1], memo) is { } baseAddr)
                        {
                            var shift = text.Length >= 4 && text[3].Equals("lsl #12", StringComparison.OrdinalIgnoreCase) ? 12 : 0;
                            if (added <= (ulong.MaxValue >> shift)
                                && SafeNumerics.TryAddUInt64(baseAddr, added << shift, out var resolvedAddr))
                            {
                                value = resolvedAddr;
                            }
                        }
                    }

                    if (value is not { } resolved
                        || (found is { } other && other != resolved))
                    {
                        return null;
                    }

                    found = resolved;
                    continue;
                }

                // 没有前驱的只可能是入口（没定义就读，不认），或还没解出的跳转表目标、落地点（这条路径答不了，答案靠别的路径和读表自证）。
                var predecessors = 0;
                foreach (var predecessor in Predecessors(index))
                {
                    predecessors++;
                    pending.Push(predecessor);
                }

                if (index == _entry || predecessors == 0 && _reachable?[index] == true)
                {
                    return null;
                }
            }

            memo[memoKey] = found;
            return found;
        }

        private int ContiguousBlockStart(int index)
        {
            var blockStart = index;
            while (blockStart > 0
                && blockStart != _entry
                && !_jumpsTo.ContainsKey(blockStart)
                && Arm64InstructionClassifier.Classify(_instructions[blockStart - 1]) is Arm64FlowInstructionKind.Normal)
            {
                var prev = _instructions[blockStart - 1];
                var curr = _instructions[blockStart];
                if (curr.Address != prev.NextAddress)
                {
                    break;
                }

                blockStart--;
            }

            return blockStart;
        }
    }

    private static bool TryImmediate(string text, out ulong value)
    {
        value = 0;
        var span = text.AsSpan().Trim();
        if (span.StartsWith("#"))
        {
            span = span[1..];
        }

        var negative = span.StartsWith("-");
        if (negative)
        {
            return false;
        }

        return span.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out value)
            : ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }
}
