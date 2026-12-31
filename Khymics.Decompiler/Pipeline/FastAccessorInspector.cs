using System.Collections.Concurrent;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// Tier-0 原生指令级访问器快速预审器（<see cref="IFastAccessorInspector"/>）：
/// 在 <see cref="NativeDecompilerSession"/> 调用昂贵的完整语义管线 / 特化（<c>AnalyzeAccessorSemantic</c>）之前，
/// 对候选访问器 / 转发器 / 重载执行单趟 <c>O(CodeBytes / 4)</c>（约 5–15 μs）ARM64 原始机器码扫描：
/// <list type="bullet">
/// <item><b>零误杀快速否决</b>：含回边循环、间接跳转/调用、非平凡运行时 helper（装箱/分配/类型检查/异常构造）、
/// 或大于 16 字节体内含非 <c>.cctor</c> 托管调用的候选体，数学上不可能通过 <see cref="InlinedAccessorBodies"/> 核验，直接拒绝；</item>
/// <item><b>零误判快速证实</b>：4 字节裸 <c>ret</c> 直接证实 <c>ReturnsItsParameter</c>；8 字节单条
/// <c>ldr/ldrb/ldrh/ldrsb/ldrsh/ldrsw/ldur [x0, #off]; ret</c> 经字段偏移反向核验后直接证实平凡实例 getter。</item>
/// </list>
/// 其余不确定候选全部回退至完整语义核验，保证零语义回退。线程安全且跨并行工作会话共享只读缓存。
/// </summary>
public sealed class FastAccessorInspector : IFastAccessorInspector
{
    private const uint ReturnInstruction = 0xD65F03C0u;

    private readonly Func<ulong, uint?> _readInstruction;
    private readonly Func<ulong, int, ReadOnlyMemory<byte>?>? _readBytes;
    private readonly IReadOnlyDictionary<(string Image, uint Token), ScriptMethodRecord> _accessorRecords;
    private readonly IMethodBoundaryProvider _boundaries;
    private readonly HelperAddressBindingTable? _helperBindings;
    private readonly HashSet<ulong> _nonCctorManagedAddresses;
    private readonly TargetArchitecture _architecture;
    private readonly int _maxAccessorBytes;
    private readonly ConcurrentDictionary<ulong, RawArm64Summary> _summaryCache = new();

    public FastAccessorInspector(
        Func<ulong, uint?> readInstruction,
        IReadOnlyDictionary<(string Image, uint Token), ScriptMethodRecord> accessorRecords,
        IMethodBoundaryProvider boundaries,
        HelperAddressBindingTable? helperBindings,
        IEnumerable<ScriptMethodRecord> allMethods,
        TargetArchitecture architecture,
        int maxAccessorBytes = 2048,
        Func<ulong, int, ReadOnlyMemory<byte>?>? readBytes = null)
    {
        ArgumentNullException.ThrowIfNull(readInstruction);
        ArgumentNullException.ThrowIfNull(accessorRecords);
        ArgumentNullException.ThrowIfNull(boundaries);
        ArgumentNullException.ThrowIfNull(allMethods);

        _readInstruction = readInstruction;
        _readBytes = readBytes;
        _accessorRecords = accessorRecords;
        _boundaries = boundaries;
        _helperBindings = helperBindings;
        _architecture = architecture;
        _maxAccessorBytes = maxAccessorBytes;
        _nonCctorManagedAddresses = [];
        foreach (var record in allMethods)
        {
            if (record.Address != 0
                && !record.Name.EndsWith("$$.cctor", StringComparison.Ordinal)
                && !record.Name.EndsWith("::.cctor", StringComparison.Ordinal))
            {
                _nonCctorManagedAddresses.Add(record.Address);
            }
        }
    }

    public readonly record struct RawArm64Summary(
        int CodeBytes,
        bool Readable,
        bool IsBareReturn,
        bool HasBackwardBranch,
        bool HasIndirectBranchOrCall,
        bool HasNonTrivialHelperCall,
        bool HasManagedCall,
        bool HasAnyCall,
        long? SimpleX0LoadOffset,
        int SimpleX0LoadWidth,
        bool SimpleX0LoadIsFloat);

    public FastAccessorResult Inspect(
        MethodKey accessor,
        FastAccessorQueryKind kind,
        IInstanceFieldLookup? fieldLookup = null,
        TypeKey? expectedDeclaringType = null,
        string? expectedFieldName = null,
        bool isStatic = false)
    {
        if (accessor.Token is not { } token
            || !_accessorRecords.TryGetValue((StripDll(accessor.DeclaringType.Assembly), token), out var record)
            || !_boundaries.TryGetMethod(record.Address, out var boundary)
            || boundary.StartAddress != record.Address
            || boundary.Size > (ulong)_maxAccessorBytes)
        {
            return new FastAccessorResult(FastAccessorVerdict.Rejected);
        }

        if (_architecture is not (TargetArchitecture.Arm64 or TargetArchitecture.X64 or TargetArchitecture.Arm32))
        {
            return new FastAccessorResult(FastAccessorVerdict.Unknown);
        }

        var summary = _summaryCache.GetOrAdd(
            record.Address,
            static (addr, state) => state.Inspector.ScanForArchitecture(addr, state.Size),
            (Inspector: this, Size: (int)boundary.Size));

        return EvaluateSummary(summary, accessor, record, kind, fieldLookup, expectedDeclaringType, expectedFieldName, isStatic);
    }

    private RawArm64Summary ScanForArchitecture(ulong start, int codeBytes) => _architecture switch
    {
        TargetArchitecture.Arm64 => ScanArm64(start, codeBytes),
        TargetArchitecture.X64 => ScanX64(start, codeBytes),
        TargetArchitecture.Arm32 => ScanArm32(start, codeBytes),
        _ => new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false)
    };

    private RawArm64Summary ScanX64(ulong start, int codeBytes)
    {
        if (_readBytes is null || _readBytes(start, codeBytes) is not { } mem)
        {
            return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
        }

        return ScanX64Bytes(mem.Span, start, _helperBindings, _nonCctorManagedAddresses);
    }

    private RawArm64Summary ScanArm32(ulong start, int codeBytes) =>
        ScanArm32Words(_readInstruction, start, codeBytes, _helperBindings, _nonCctorManagedAddresses);

    /// <summary>纯字节级 x64 访问器快速扫描入口（供运行时与跨架构单测共用）。</summary>
    public static RawArm64Summary ScanX64Bytes(
        ReadOnlySpan<byte> code,
        ulong start,
        HelperAddressBindingTable? helperBindings = null,
        IReadOnlySet<ulong>? nonCctorManagedAddresses = null)
    {
        var codeBytes = code.Length;
        if (codeBytes == 0)
        {
            return new RawArm64Summary(0, false, false, false, false, false, false, false, null, 0, false);
        }

        // 1 字节裸 `ret` (0xC3)
        if (codeBytes == 1 && code[0] == 0xC3)
        {
            return new RawArm64Summary(1, true, true, false, false, false, false, false, null, 0, false);
        }

        // 紧凑单条 `mov rax/eax, [rcx/rdi + disp8/32]; ret` 平凡实例字段 getter：
        // - 48 8B 41/47 disp8 C3 (mov rax, [rcx/rdi + disp8]; ret) -> 5 字节, width=8
        // - 48 8B 81/87 disp32 C3 (mov rax, [rcx/rdi + disp32]; ret) -> 8 字节, width=8
        // - 8B 41/47 disp8 C3 (mov eax, [rcx/rdi + disp8]; ret) -> 4 字节, width=4
        // - 8B 81/87 disp32 C3 (mov eax, [rcx/rdi + disp32]; ret) -> 7 字节, width=4
        long? simpleLoadOff = null;
        var simpleLoadWidth = 0;
        if (codeBytes == 5 && code[0] == 0x48 && code[1] == 0x8B && code[2] is 0x41 or 0x47 && code[4] == 0xC3)
        {
            simpleLoadOff = (sbyte)code[3];
            simpleLoadWidth = 8;
        }
        else if (codeBytes == 8 && code[0] == 0x48 && code[1] == 0x8B && code[2] is 0x81 or 0x87 && code[7] == 0xC3)
        {
            simpleLoadOff = BitConverter.ToInt32(code.Slice(3, 4));
            simpleLoadWidth = 8;
        }
        else if (codeBytes == 4 && code[0] == 0x8B && code[1] is 0x41 or 0x47 && code[3] == 0xC3)
        {
            simpleLoadOff = (sbyte)code[2];
            simpleLoadWidth = 4;
        }
        else if (codeBytes == 7 && code[0] == 0x8B && code[1] is 0x81 or 0x87 && code[6] == 0xC3)
        {
            simpleLoadOff = BitConverter.ToInt32(code.Slice(2, 4));
            simpleLoadWidth = 4;
        }

        if (simpleLoadOff is { } off && off >= 0)
        {
            return new RawArm64Summary(codeBytes, true, false, false, false, false, false, false, off, simpleLoadWidth, false);
        }

        // 5 字节单条尾跳转 `jmp rel32` (0xE9 disp32)
        if (codeBytes == 5 && code[0] == 0xE9)
        {
            var rel = BitConverter.ToInt32(code.Slice(1, 4));
            var target = unchecked((ulong)((long)(start + 5) + rel));
            var hasNonTrivial = false;
            var hasManaged = false;
            ClassifyCallTarget(target, helperBindings, nonCctorManagedAddresses, ref hasNonTrivial, ref hasManaged);
            return new RawArm64Summary(codeBytes, true, false, false, false, hasNonTrivial, hasManaged, true, null, 0, false);
        }

        // 保守回退至完整语义核验（避免对变长 x64 指令做误判）
        return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
    }

    /// <summary>纯指令字级 ARM32 访问器快速扫描入口（供运行时与跨架构单测共用）。</summary>
    public static RawArm64Summary ScanArm32Words(
        Func<ulong, uint?> readWord,
        ulong start,
        int codeBytes,
        HelperAddressBindingTable? helperBindings = null,
        IReadOnlySet<ulong>? nonCctorManagedAddresses = null)
    {
        // Thumb (bit 0 == 1) 或非 4 字节对齐块交回完整语义核验。
        if ((start & 1UL) != 0 || codeBytes < 4 || (codeBytes & 3) != 0)
        {
            return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
        }

        var end = start + (ulong)codeBytes;
        var hasBackwardBranch = false;
        var hasIndirectBranchOrCall = false;
        var hasNonTrivialHelperCall = false;
        var hasManagedCall = false;
        var hasAnyCall = false;
        uint firstWord = 0;
        uint secondWord = 0;

        for (var offset = 0; offset < codeBytes; offset += 4)
        {
            var pc = start + (ulong)offset;
            if (readWord(pc) is not { } word)
            {
                return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
            }

            if (offset == 0)
            {
                firstWord = word;
            }
            else if (offset == 4)
            {
                secondWord = word;
            }

            // `bx lr` (0xE12FFF1E)
            if (word == 0xE12FFF1Eu)
            {
                continue;
            }

            // `bx rN` / `blx rN` (indirect branch / call)
            if ((word & 0x0FFF_FFD0u) == 0x012F_FF10u)
            {
                hasIndirectBranchOrCall = true;
                hasAnyCall = true;
                continue;
            }

            // `b` / `bl` (bits[27:25] == 101)
            if (((word >> 25) & 0x7u) == 0b101u)
            {
                var cond = (word >> 28) & 0xFu;
                var isLink = ((word >> 24) & 0x1u) != 0;
                var imm24 = (int)(word & 0x00FF_FFFFu);
                if ((imm24 & 0x0080_0000) != 0)
                {
                    imm24 |= unchecked((int)0xFF00_0000);
                }

                var rel = (long)imm24 << 2;
                var target = unchecked((ulong)((long)pc + 8 + rel));
                if (isLink)
                {
                    hasAnyCall = true;
                    ClassifyCallTarget(target, helperBindings, nonCctorManagedAddresses, ref hasNonTrivialHelperCall, ref hasManagedCall);
                }
                else if (target >= start && target < end)
                {
                    if (rel + 8 <= 0)
                    {
                        hasBackwardBranch = true;
                    }
                }
                else if (cond == 0xEu)
                {
                    // 无条件外部尾调用
                    hasAnyCall = true;
                    ClassifyCallTarget(target, helperBindings, nonCctorManagedAddresses, ref hasNonTrivialHelperCall, ref hasManagedCall);
                }
            }
        }

        var isBareReturn = codeBytes == 4 && firstWord == 0xE12FFF1Eu;
        long? simpleLoadOff = null;
        var simpleLoadWidth = 0;
        // 8 字节 `ldr r0, [r0, #imm12]; bx lr` (0xE5900xxx, 0xE12FFF1E) 或 `ldrb r0, [r0, #imm12]; bx lr` (0xE5D00xxx)
        if (codeBytes == 8 && secondWord == 0xE12FFF1Eu)
        {
            if ((firstWord & 0xFFFF_F000u) == 0xE590_0000u)
            {
                simpleLoadOff = firstWord & 0xFFFu;
                simpleLoadWidth = 4;
            }
            else if ((firstWord & 0xFFFF_F000u) == 0xE5D0_0000u)
            {
                simpleLoadOff = firstWord & 0xFFFu;
                simpleLoadWidth = 1;
            }
        }

        return new RawArm64Summary(
            codeBytes,
            true,
            isBareReturn,
            hasBackwardBranch,
            hasIndirectBranchOrCall,
            hasNonTrivialHelperCall,
            hasManagedCall,
            hasAnyCall,
            simpleLoadOff,
            simpleLoadWidth,
            SimpleX0LoadIsFloat: false);
    }

    internal static FastAccessorResult EvaluateSummary(
        RawArm64Summary summary,
        MethodKey accessor,
        ScriptMethodRecord? record,
        FastAccessorQueryKind kind,
        IInstanceFieldLookup? fieldLookup,
        TypeKey? expectedDeclaringType,
        string? expectedFieldName,
        bool isStatic)
    {
        if (!summary.Readable)
        {
            return new FastAccessorResult(FastAccessorVerdict.Unknown);
        }

        switch (kind)
        {
            case FastAccessorQueryKind.Forwarder:
            case FastAccessorQueryKind.ShortOverload:
                if (summary.IsBareReturn || summary.HasBackwardBranch || !summary.HasAnyCall)
                {
                    return new FastAccessorResult(FastAccessorVerdict.Rejected);
                }

                return new FastAccessorResult(FastAccessorVerdict.Unknown);

            case FastAccessorQueryKind.WrappingFactory:
                if (summary.IsBareReturn)
                {
                    return new FastAccessorResult(FastAccessorVerdict.ConfirmedIdentity);
                }

                if (summary.HasBackwardBranch
                    || summary.HasIndirectBranchOrCall
                    || summary.HasNonTrivialHelperCall
                    || (summary.HasManagedCall && summary.CodeBytes > 16))
                {
                    return new FastAccessorResult(FastAccessorVerdict.Rejected);
                }

                return new FastAccessorResult(FastAccessorVerdict.Unknown);

            case FastAccessorQueryKind.ParameterGetter:
                if (summary.IsBareReturn)
                {
                    return new FastAccessorResult(FastAccessorVerdict.ConfirmedIdentity);
                }

                if (summary.HasBackwardBranch
                    || summary.HasIndirectBranchOrCall
                    || summary.HasNonTrivialHelperCall
                    || (summary.HasManagedCall && summary.CodeBytes > 16))
                {
                    return new FastAccessorResult(FastAccessorVerdict.Rejected);
                }

                if (summary.SimpleX0LoadOffset is { } paramLoadOff
                    && expectedDeclaringType is { } paramOwner
                    && TryConfirmSimpleFieldLoad(fieldLookup, paramOwner, paramLoadOff, summary.SimpleX0LoadWidth, summary.SimpleX0LoadIsFloat, expectedFieldName, out var paramField))
                {
                    return new FastAccessorResult(FastAccessorVerdict.ConfirmedField, paramField);
                }

                return new FastAccessorResult(FastAccessorVerdict.Unknown);

            case FastAccessorQueryKind.TrivialGetter:
                if (summary.IsBareReturn
                    || summary.HasBackwardBranch
                    || summary.HasIndirectBranchOrCall
                    || summary.HasNonTrivialHelperCall
                    || (summary.HasManagedCall && summary.CodeBytes > 16))
                {
                    return new FastAccessorResult(FastAccessorVerdict.Rejected);
                }

                // 仅对非静态、非泛型共享的 8 字节 `ldr [x0, #off]; ret` 快速证实字段名。
                if (!isStatic
                    && summary.SimpleX0LoadOffset is { } getterOff
                    && (record is null || (record.ClassArguments.IsDefaultOrEmpty && record.MethodArguments.IsDefaultOrEmpty && !record.Name.Contains('<', StringComparison.Ordinal)))
                    && TryConfirmSimpleFieldLoad(fieldLookup, expectedDeclaringType ?? accessor.DeclaringType, getterOff, summary.SimpleX0LoadWidth, summary.SimpleX0LoadIsFloat, expectedFieldName, out var getterField))
                {
                    return new FastAccessorResult(FastAccessorVerdict.ConfirmedField, getterField);
                }

                return new FastAccessorResult(FastAccessorVerdict.Unknown);

            case FastAccessorQueryKind.TrivialSetter:
                if (summary.IsBareReturn
                    || summary.HasBackwardBranch
                    || summary.HasIndirectBranchOrCall
                    || summary.HasNonTrivialHelperCall
                    || (summary.HasManagedCall && summary.CodeBytes > 16))
                {
                    return new FastAccessorResult(FastAccessorVerdict.Rejected);
                }

                return new FastAccessorResult(FastAccessorVerdict.Unknown);

            default:
                return new FastAccessorResult(FastAccessorVerdict.Unknown);
        }
    }

    internal RawArm64Summary ScanArm64(ulong start, int codeBytes) =>
        ScanArm64Words(_readInstruction, start, codeBytes, _helperBindings, _nonCctorManagedAddresses);

    /// <summary>纯指令字级 ARM64 扫描入口（便于单元测试直接注入指令序列）。</summary>
    public static RawArm64Summary ScanArm64Words(
        Func<ulong, uint?> readWord,
        ulong start,
        int codeBytes,
        HelperAddressBindingTable? helperBindings = null,
        IReadOnlySet<ulong>? nonCctorManagedAddresses = null)
    {
        if (codeBytes < 4 || (codeBytes & 3) != 0)
        {
            return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
        }

        var end = start + (ulong)codeBytes;
        var hasBackwardBranch = false;
        var hasIndirectBranchOrCall = false;
        var hasNonTrivialHelperCall = false;
        var hasManagedCall = false;
        var hasAnyCall = false;
        uint firstWord = 0;
        uint secondWord = 0;

        for (var offset = 0; offset < codeBytes; offset += 4)
        {
            var pc = start + (ulong)offset;
            var maybeWord = readWord(pc);
            if (maybeWord is not { } word)
            {
                return new RawArm64Summary(codeBytes, false, false, false, false, false, false, false, null, 0, false);
            }

            if (offset == 0)
            {
                firstWord = word;
            }
            else if (offset == 4)
            {
                secondWord = word;
            }

            // BR Xn (0xD61F0000) / BLR Xn (0xD63F0000)
            var maskedBranchReg = word & 0xFFFFFC1Fu;
            if (maskedBranchReg is 0xD61F0000u or 0xD63F0000u)
            {
                hasIndirectBranchOrCall = true;
                hasAnyCall = true;
                continue;
            }

            // BL imm26 (0x94000000)
            if ((word & 0xFC000000u) == 0x94000000u)
            {
                hasAnyCall = true;
                var target = unchecked((ulong)((long)pc + (SignExtend(word & 0x03FFFFFFu, 26) << 2)));
                ClassifyCallTarget(target, helperBindings, nonCctorManagedAddresses, ref hasNonTrivialHelperCall, ref hasManagedCall);
                continue;
            }

            // B imm26 (0x14000000)
            if ((word & 0xFC000000u) == 0x14000000u)
            {
                var rel = SignExtend(word & 0x03FFFFFFu, 26) << 2;
                var target = unchecked((ulong)((long)pc + rel));
                if (target >= start && target < end)
                {
                    if (rel <= 0)
                    {
                        hasBackwardBranch = true;
                    }
                }
                else
                {
                    // 外部尾调用
                    hasAnyCall = true;
                    ClassifyCallTarget(target, helperBindings, nonCctorManagedAddresses, ref hasNonTrivialHelperCall, ref hasManagedCall);
                }

                continue;
            }

            // B.cond (0x54000000) / CBZ / CBNZ (0x34000000)
            if ((word & 0xFF000010u) == 0x54000000u || (word & 0x7E000000u) == 0x34000000u)
            {
                var rel = SignExtend((word >> 5) & 0x7FFFFu, 19) << 2;
                var target = unchecked((ulong)((long)pc + rel));
                if (target >= start && target < end && rel <= 0)
                {
                    hasBackwardBranch = true;
                }

                continue;
            }

            // TBZ / TBNZ (0x36000000)
            if ((word & 0x7E000000u) == 0x36000000u)
            {
                var rel = SignExtend((word >> 5) & 0x3FFFu, 14) << 2;
                var target = unchecked((ulong)((long)pc + rel));
                if (target >= start && target < end && rel <= 0)
                {
                    hasBackwardBranch = true;
                }
            }
        }

        var isBareReturn = codeBytes == 4 && firstWord == ReturnInstruction;
        long? simpleX0LoadOffset = null;
        var simpleX0LoadWidth = 0;
        var simpleX0LoadIsFloat = false;
        if (codeBytes == 8
            && secondWord == ReturnInstruction
            && TryDecodeSimpleX0Load(firstWord, out var loadOffset, out var loadWidth, out var isFloat))
        {
            simpleX0LoadOffset = loadOffset;
            simpleX0LoadWidth = loadWidth;
            simpleX0LoadIsFloat = isFloat;
        }

        return new RawArm64Summary(
            codeBytes,
            Readable: true,
            IsBareReturn: isBareReturn,
            HasBackwardBranch: hasBackwardBranch,
            HasIndirectBranchOrCall: hasIndirectBranchOrCall,
            HasNonTrivialHelperCall: hasNonTrivialHelperCall,
            HasManagedCall: hasManagedCall,
            HasAnyCall: hasAnyCall,
            SimpleX0LoadOffset: simpleX0LoadOffset,
            SimpleX0LoadWidth: simpleX0LoadWidth,
            SimpleX0LoadIsFloat: simpleX0LoadIsFloat);
    }

    private static void ClassifyCallTarget(
        ulong target,
        HelperAddressBindingTable? helperBindings,
        IReadOnlySet<ulong>? nonCctorManagedAddresses,
        ref bool hasNonTrivialHelperCall,
        ref bool hasManagedCall)
    {
        if (helperBindings is not null)
        {
            var bindings = helperBindings.GetBindings(target);
            if (bindings.Count > 0)
            {
                foreach (var binding in bindings)
                {
                    if (binding.Identity.Operation is RuntimeOperation.ObjectNew
                        or RuntimeOperation.ArrayNew
                        or RuntimeOperation.Box
                        or RuntimeOperation.Unbox
                        or RuntimeOperation.IsInst
                        or RuntimeOperation.CastClass
                        or RuntimeOperation.ExceptionNew
                        or RuntimeOperation.IsAssignableFrom
                        or RuntimeOperation.CompareExchange
                        or RuntimeOperation.Exchange
                        or RuntimeOperation.Delegate)
                    {
                        hasNonTrivialHelperCall = true;
                    }
                }

                // 已识别为运行时 helper，不再按托管方法误判。
                return;
            }
        }

        if (nonCctorManagedAddresses is not null && nonCctorManagedAddresses.Contains(target))
        {
            hasManagedCall = true;
        }
    }

    /// <summary>
    /// 识别 ARM64 无符号立即数偏移单寄存器加载到返回寄存器（Rt = x0/w0/s0/d0，Rn = x0）：
    /// <c>ldrb/ldrsb/ldrh/ldrsh/ldr w0/ldrsw/ldr x0/ldr s0/ldr d0 [x0, #imm]</c>。
    /// </summary>
    private static bool TryDecodeSimpleX0Load(uint word, out long offset, out int width, out bool isFloat)
    {
        offset = 0;
        width = 0;
        isFloat = false;

        var rt = word & 0x1Fu;
        var rn = (word >> 5) & 0x1Fu;
        if (rt != 0 || rn != 0)
        {
            return false;
        }

        // Unsigned immediate offset: [29:27]=111, [25:24]=01
        if ((word & 0x3B000000u) != 0x39000000u)
        {
            return false;
        }

        var size = (int)((word >> 30) & 3u);
        var v = ((word >> 26) & 1u) != 0;
        var opc = (int)((word >> 22) & 3u);
        var imm12 = (long)((word >> 10) & 0xFFFu);

        if (!v)
        {
            // GPR loads:
            // size=0, opc=1 (ldrb), opc=2/3 (ldrsb)
            // size=1, opc=1 (ldrh), opc=2/3 (ldrsh)
            // size=2, opc=1 (ldr w0), opc=2 (ldrsw x0)
            // size=3, opc=1 (ldr x0)
            var isLoad = (size, opc) switch
            {
                (0, 1 or 2 or 3) => true,
                (1, 1 or 2 or 3) => true,
                (2, 1 or 2) => true,
                (3, 1) => true,
                _ => false
            };
            if (!isLoad)
            {
                return false;
            }

            width = 1 << size;
            offset = imm12 << size;
            isFloat = false;
            return true;
        }

        // SIMD/FP scalar loads: ldr s0 (size=2, opc=1) / ldr d0 (size=3, opc=1)
        if (opc == 1 && size is 2 or 3)
        {
            width = 1 << size;
            offset = imm12 << size;
            isFloat = true;
            return true;
        }

        return false;
    }

    private static bool TryConfirmSimpleFieldLoad(
        IInstanceFieldLookup? lookup,
        TypeKey owner,
        long offset,
        int width,
        bool isFloat,
        string? expectedFieldName,
        out FieldKey field)
    {
        field = default;
        if (lookup is null || offset < 0 || width is not (1 or 2 or 4 or 8))
        {
            return false;
        }

        if (lookup.FindInstanceField(owner, offset) is not { } binding)
        {
            return false;
        }

        if (!string.IsNullOrEmpty(expectedFieldName)
            && !string.Equals(binding.Key.Name, expectedFieldName, StringComparison.Ordinal))
        {
            return false;
        }

        // 保守校验：字段类型必须与加载宽度/浮点类匹配，且不能是大于加载宽度的嵌套值类型（避免只读结构体首字段被误当整颗字段）。
        if (!FieldTypeMatchesSimpleLoad(binding.Type, width, isFloat, lookup))
        {
            return false;
        }

        field = binding.Key;
        return true;
    }

    private static bool FieldTypeMatchesSimpleLoad(TypeConstraint type, int width, bool isFloat, IInstanceFieldLookup lookup) =>
        type switch
        {
            TypeConstraint.Float { Width: var bits } => isFloat && bits == width * 8,
            TypeConstraint.Integer { Width: var bits } => !isFloat && (bits == width * 8 || (bits == 1 && width == 1)),
            TypeConstraint.Enum { Underlying.Width: var bits } => !isFloat && bits == width * 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.FunctionPointer => !isFloat && width == 8,
            TypeConstraint.ManagedValue { Type: { Namespace: "System" } primitive } when primitive.Arguments.IsDefaultOrEmpty =>
                primitive.Name switch
                {
                    "Boolean" or "Byte" or "SByte" => !isFloat && width == 1,
                    "Int16" or "UInt16" or "Char" => !isFloat && width == 2,
                    "Int32" or "UInt32" => !isFloat && width == 4,
                    "Int64" or "UInt64" or "IntPtr" or "UIntPtr" => !isFloat && width == 8,
                    "Single" => isFloat && width == 4,
                    "Double" => isFloat && width == 8,
                    _ => false
                },
            TypeConstraint.ManagedValue { Type: var valueType } when !isFloat =>
                lookup.UnboxedInstanceSize(valueType) is { } size && size == width,
            _ => false
        };

    private static long SignExtend(uint value, int bits)
    {
        var shift = 64 - bits;
        return ((long)value << shift) >> shift;
    }

    private static string StripDll(string? name) =>
        name is null
            ? string.Empty
            : name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
                ? name[..^4]
                : name;
}
