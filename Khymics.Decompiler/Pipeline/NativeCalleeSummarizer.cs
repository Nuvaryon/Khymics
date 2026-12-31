using System.Collections.Concurrent;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Pipeline;

/// <summary>原生被调方的静态行为摘要种类。</summary>
public enum NativeCalleeBehaviorKind
{
    Unknown = 0,
    /// <summary>空操作返回（单条 <c>ret</c> / <c>bx lr</c>）。</summary>
    NoOp,
    /// <summary>尾跳转包装桩（<c>b target</c> / <c>jmp target</c>，可带 1–2 条常量实参装载）。</summary>
    TailThunk,
    /// <summary>返回编译期常数的纯叶函数（<c>mov w0, #k; ret</c> / <c>xor eax, eax; ret</c>）。</summary>
    ConstantReturn,
    /// <summary>无内存写、无调用、无间接跳转的轻量纯叶谓词/读取函数。</summary>
    PureLeaf,
}

/// <summary>
/// 单个原生被调方地址的行为摘要（与具体游戏/地址无关，纯粹由二进制指令流推导）。
/// </summary>
public sealed record NativeCalleeSummary(
    ulong Address,
    NativeCalleeBehaviorKind Kind,
    ulong? TailTarget = null,
    int? InjectedArgRegister = null,
    long? InjectedArgConstant = null,
    long? ConstantReturn = null,
    int InstructionCount = 0);

/// <summary>
/// 通用跨架构（ARM64 / x64 / ARM32）小型原生被调方行为摘要器（Dimension 8A）：
/// 在不硬编码任何二进制地址或符号名的前提下，直接扫描被调方入口指令（至多 32 条指令，并发缓存）：
/// <list type="bullet">
/// <item>穿透 1–4 跳尾分支包装桩（如 ARM64 <c>b #target</c> 或 <c>mov w1, #1; b #target</c>、x64 <c>jmp rel32</c>、ARM32 <c>b #target</c>），
/// 让运行时辅助分类器、来源引擎与调用折叠自动穿透 <c>il2cpp_codegen_*</c> 包装表；</item>
/// <item>识别纯空返回、纯常量返回与无副作用叶谓词（如 <c>Il2CppClass</c> 标志位查询），减少未知调用保守杀伤。</item>
/// </list>
/// </summary>
public sealed class NativeCalleeSummarizer
{
    private const int MaxThunkHops = 4;
    private const int MaxLeafInstructions = 32;

    private readonly IBinaryImage _image;
    private readonly TargetArchitecture _architecture;
    private readonly ConcurrentDictionary<ulong, NativeCalleeSummary> _cache = new();

    public NativeCalleeSummarizer(IBinaryImage image, TargetArchitecture architecture)
    {
        ArgumentNullException.ThrowIfNull(image);
        _image = image;
        _architecture = architecture;
    }

    public NativeCalleeSummary Summarize(ulong address)
    {
        if (address == 0)
        {
            return new NativeCalleeSummary(0, NativeCalleeBehaviorKind.Unknown);
        }

        return _cache.GetOrAdd(address, static (addr, self) => self.AnalyzeSingle(addr), this);
    }

    /// <summary>
    /// 沿无条件尾分支包装桩（不含注入常量参数改写）穿透至最终规范目标地址；无尾桩则返回原地址。
    /// </summary>
    public ulong ResolveCanonicalTarget(ulong address)
    {
        var current = address;
        for (var hop = 0; hop < MaxThunkHops; hop++)
        {
            var summary = Summarize(current);
            if (summary.Kind == NativeCalleeBehaviorKind.TailThunk
                && summary.TailTarget is { } next
                && summary.InjectedArgRegister is null
                && next != 0
                && next != current)
            {
                current = next;
                continue;
            }

            break;
        }

        return current;
    }

    private NativeCalleeSummary AnalyzeSingle(ulong address) => _architecture switch
    {
        TargetArchitecture.Arm64 => AnalyzeArm64(address),
        TargetArchitecture.X64 => AnalyzeX64(address),
        TargetArchitecture.Arm32 => AnalyzeArm32(address),
        _ => new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown)
    };

    private NativeCalleeSummary AnalyzeArm64(ulong address)
    {
        if (!VeneerResolver.IsValidExecutableTarget(_image, address)
            || !TryReadUInt32(address, out var first))
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown);
        }

        // 0. 通用 veneer / 无条件跳转跳板（支持可选 bti/paciasp/nop 前导、b #imm26、12B adrp+add+br 与镜像内 GOT 跳板）
        if (VeneerResolver.TryDecodeSingleHop(_image, address, out var veneerTarget))
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.TailThunk, TailTarget: veneerTarget, InstructionCount: 1);
        }

        // 1. 裸 `ret` (0xD65F03C0)
        if (first == 0xD65F03C0u)
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.NoOp, InstructionCount: 1);
        }

        // 2. 单指令无条件尾分支 `b #imm26` (opcode 000101 imm26)
        if (TryDecodeArm64UnconditionalBranch(address, first, out var directTarget)
            && VeneerResolver.IsValidExecutableTarget(_image, directTarget))
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.TailThunk, TailTarget: directTarget, InstructionCount: 1);
        }

        // 3. `movz wN/xN, #imm16; b #target` 或 `mov w0/x0, #imm; ret`
        if (TryDecodeArm64MovImmediate(first, out var reg, out var imm)
            && TryReadUInt32(address + 4, out var second))
        {
            if (second == 0xD65F03C0u && reg == 0)
            {
                return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.ConstantReturn, ConstantReturn: imm, InstructionCount: 2);
            }

            if (TryDecodeArm64UnconditionalBranch(address + 4, second, out var thunkTarget)
                && VeneerResolver.IsValidExecutableTarget(_image, thunkTarget))
            {
                return new NativeCalleeSummary(
                    address,
                    NativeCalleeBehaviorKind.TailThunk,
                    TailTarget: thunkTarget,
                    InjectedArgRegister: reg,
                    InjectedArgConstant: imm,
                    InstructionCount: 2);
            }
        }

        // 4. 轻量纯叶函数扫描：无内存写、无 bl/blr/br、无栈帧调整，且在 32 条指令内以 ret 结束。
        var sawRet = false;
        var count = 0;
        for (var i = 0; i < MaxLeafInstructions; i++)
        {
            var pc = address + (ulong)(i * 4);
            if (!TryReadUInt32(pc, out var word))
            {
                break;
            }

            count++;
            if (word == 0xD65F03C0u)
            {
                sawRet = true;
                // 若下一条仍属于本叶函数的第二返回臂（如 `mov w0, wzr; ret`），继续扫完小块，否则结束。
                if (i + 1 < MaxLeafInstructions && TryReadUInt32(pc + 4, out var nextWord)
                    && (nextWord == 0xD65F03C0u || TryDecodeArm64MovImmediate(nextWord, out var nr, out _) && nr == 0 || nextWord == 0x2A1F03E0u))
                {
                    continue;
                }

                break;
            }

            // 拒绝调用（bl = 100101, blr/br = 1101011000x11111...）、尾分支与任何 store 指令。
            if ((word & 0xFC00_0000u) == 0x9400_0000u
                || (word & 0xFC00_0000u) == 0x1400_0000u
                || (word & 0xFF8F_FC1Fu) == 0xD60F_0000u
                || IsArm64StoreInstruction(word))
            {
                return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown, InstructionCount: count);
            }
        }

        return sawRet
            ? new NativeCalleeSummary(address, NativeCalleeBehaviorKind.PureLeaf, InstructionCount: count)
            : new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown, InstructionCount: count);
    }

    private NativeCalleeSummary AnalyzeX64(ulong address)
    {
        // 支持紧贴代码段末尾的短函数（1B ret / 3B xor+ret / 5B jmp / 6B mov+ret），依次降级读取可用字节数。
        ReadOnlyMemory<byte> mem = default;
        var read = false;
        foreach (var probe in new[] { 8, 6, 5, 3, 1 })
        {
            if (_image.TryReadBytes(address, probe, out mem) && mem.Length > 0)
            {
                read = true;
                break;
            }
        }

        if (!read)
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown);
        }

        var bytes = mem.Span;

        // `ret` (0xC3)
        if (bytes[0] == 0xC3)
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.NoOp, InstructionCount: 1);
        }

        // `jmp rel32` (0xE9 disp32)
        if (bytes[0] == 0xE9 && bytes.Length >= 5)
        {
            var rel = BitConverter.ToInt32(bytes.Slice(1, 4));
            var target = unchecked((ulong)((long)(address + 5) + rel));
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.TailThunk, TailTarget: target, InstructionCount: 1);
        }

        // `xor eax, eax; ret` (31 C0 C3)
        if (bytes.Length >= 3 && bytes[0] == 0x31 && bytes[1] == 0xC0 && bytes[2] == 0xC3)
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.ConstantReturn, ConstantReturn: 0, InstructionCount: 2);
        }

        // `mov eax, imm32; ret` (B8 imm32 C3)
        if (bytes.Length >= 6 && bytes[0] == 0xB8 && bytes[5] == 0xC3)
        {
            var imm = BitConverter.ToInt32(bytes.Slice(1, 4));
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.ConstantReturn, ConstantReturn: imm, InstructionCount: 2);
        }

        return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown);
    }

    private NativeCalleeSummary AnalyzeArm32(ulong address)
    {
        var aligned = address & ~1UL;
        if ((address & 1UL) != 0 || !TryReadUInt32(aligned, out var first))
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown);
        }

        // `bx lr` (0xE12FFF1E)
        if (first == 0xE12FFF1Eu)
        {
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.NoOp, InstructionCount: 1);
        }

        // 无条件 ARM32 `b #imm24` (0xEAxxxxxx)
        if ((first & 0xFF00_0000u) == 0xEA00_0000u)
        {
            var imm24 = (int)(first & 0x00FF_FFFFu);
            if ((imm24 & 0x0080_0000) != 0)
            {
                imm24 |= unchecked((int)0xFF00_0000);
            }

            var target = unchecked((ulong)((long)aligned + 8 + ((long)imm24 << 2)));
            return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.TailThunk, TailTarget: target, InstructionCount: 1);
        }

        return new NativeCalleeSummary(address, NativeCalleeBehaviorKind.Unknown);
    }

    private bool TryReadUInt32(ulong address, out uint value) =>
        _image.TryReadUInt32(address, out value);

    private static bool TryDecodeArm64UnconditionalBranch(ulong pc, uint word, out ulong target)
    {
        target = 0;
        if ((word & 0xFC00_0000u) != 0x1400_0000u)
        {
            return false;
        }

        var imm26 = (int)(word & 0x03FF_FFFFu);
        if ((imm26 & 0x0200_0000) != 0)
        {
            imm26 |= unchecked((int)0xFC00_0000);
        }

        target = unchecked((ulong)((long)pc + ((long)imm26 << 2)));
        return true;
    }

    private static bool TryDecodeArm64MovImmediate(uint word, out int register, out long immediate)
    {
        register = -1;
        immediate = 0;
        // MOVZ (sf 10 100101 hw imm16 Rd), hw == 0
        if ((word & 0x7FE0_0000u) == 0x5280_0000u)
        {
            register = (int)(word & 0x1Fu);
            immediate = (word >> 5) & 0xFFFFu;
            return register < 31;
        }

        // `mov wD, wzr` (0x2A1F03E0 | Rd) / `mov xD, xzr` (0xAA1F03E0 | Rd)
        if ((word & 0x7FFF_FFE0u) == 0x2A1F_03E0u)
        {
            register = (int)(word & 0x1Fu);
            immediate = 0;
            return register < 31;
        }

        return false;
    }

    private static bool IsArm64StoreInstruction(uint word)
    {
        // Load/store register (unsigned imm / unscaled / pre-post / register): bits[27:25] == 100/101/110/111 -> bit 27=1, bit 25=0
        var op0 = (word >> 28) & 0xFu;
        var op1 = (word >> 26) & 0x1u;
        var op2 = (word >> 23) & 0x3u;
        // Load/store pair (STP): bits[29:27] == 101, bit 22 (L) == 0
        if (((word >> 27) & 0x7u) == 0b101u && ((word >> 22) & 0x1u) == 0)
        {
            return true;
        }

        // Load/store register (STR/STUR/STRB/STRH): bits[29:27] == 111, opc bits[23:22] == 00
        if (((word >> 27) & 0x7u) == 0b111u && ((word >> 22) & 0x3u) == 0 && (op0 & 0x3u) == 0b11u && (op1 == 0 || op2 is 0 or 1))
        {
            return true;
        }

        // Atomic/exclusive store (STXR/STLR/LDADD etc.): bits[29:24] == 001000
        if (((word >> 24) & 0x3Fu) == 0b001000u)
        {
            return true;
        }

        return false;
    }
}
