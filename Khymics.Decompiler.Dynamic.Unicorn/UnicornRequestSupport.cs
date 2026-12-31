using System.Globalization;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal static class UnicornRequestSupport
{
    public static (UcArchitecture Architecture, UcMode Mode) GetArchitecture(
        ProbeRequest request) =>
        request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => (UcArchitecture.Arm64, UcMode.LittleEndian),
            TargetArchitecture.Arm32 => (
                UcArchitecture.Arm,
                request.Arm32Thumb ? UcMode.Thumb : UcMode.Arm),
            TargetArchitecture.X64 => (
                UcArchitecture.X86,
                UcMode.Mode64 | UcMode.LittleEndian),
            _ => throw new ArgumentException($"Unicorn 后端暂不支持架构 {request.Abi.Architecture}。")
        };

    public static bool TryGetRegister(
        ProbeRequest request,
        string name,
        out int register)
    {
        if (TryGetRegisterDescriptor(request, name, out var descriptor))
        {
            register = descriptor.RegisterId;
            return true;
        }

        register = 0;
        return false;
    }

    public static bool TryGetRegisterDescriptor(
        ProbeRequest request,
        string name,
        out (int RegisterId, int BitWidth) descriptor)
    {
        var normalized = name.Trim().ToLowerInvariant();
        switch (request.Abi.Architecture)
        {
            case TargetArchitecture.Arm64:
                if (normalized == "sp")
                {
                    descriptor = (UcRegister.Arm64Sp, 64);
                    return true;
                }

                if (normalized == "wsp")
                {
                    descriptor = (UcRegister.Arm64Wsp, 32);
                    return true;
                }

                if (normalized is "fp" or "x29")
                {
                    descriptor = (UcRegister.Arm64X29, 64);
                    return true;
                }

                if (normalized is "lr" or "x30")
                {
                    descriptor = (UcRegister.Arm64X30, 64);
                    return true;
                }

                if (normalized == "xzr")
                {
                    descriptor = (UcRegister.Arm64Xzr, 64);
                    return true;
                }

                if (normalized == "wzr")
                {
                    descriptor = (UcRegister.Arm64Wzr, 32);
                    return true;
                }

                if (normalized == "nzcv")
                {
                    descriptor = (UcRegister.Arm64Nzcv, 32);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'x', 28, out var number))
                {
                    descriptor = (UcRegister.Arm64X0 + number, 64);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'w', 30, out number))
                {
                    descriptor = (UcRegister.Arm64W0 + number, 32);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'v', 31, out number))
                {
                    descriptor = (UcRegister.Arm64V0 + number, 128);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'q', 31, out number))
                {
                    descriptor = (UcRegister.Arm64Q0 + number, 128);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'd', 31, out number))
                {
                    descriptor = (UcRegister.Arm64D0 + number, 64);
                    return true;
                }

                if (TryRegisterNumber(normalized, 's', 31, out number))
                {
                    descriptor = (UcRegister.Arm64S0 + number, 32);
                    return true;
                }

                break;

            case TargetArchitecture.Arm32:
                if (normalized is "sp" or "r13")
                {
                    descriptor = (UcRegister.ArmSp, 32);
                    return true;
                }

                if (normalized is "lr" or "r14")
                {
                    descriptor = (UcRegister.ArmLr, 32);
                    return true;
                }

                if (normalized is "pc" or "r15")
                {
                    descriptor = (UcRegister.ArmPc, 32);
                    return true;
                }

                if (normalized == "fp")
                {
                    descriptor = (UcRegister.ArmR0 + 11, 32);
                    return true;
                }

                if (normalized == "ip")
                {
                    descriptor = (UcRegister.ArmR0 + 12, 32);
                    return true;
                }

                if (normalized is "cpsr" or "apsr")
                {
                    descriptor = (UcRegister.ArmCpsr, 32);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'r', 12, out var armNumber))
                {
                    descriptor = (UcRegister.ArmR0 + armNumber, 32);
                    return true;
                }

                if (TryRegisterNumber(normalized, 'd', 31, out armNumber))
                {
                    descriptor = (UcRegister.ArmD0 + armNumber, 64);
                    return true;
                }

                if (TryRegisterNumber(normalized, 's', 31, out armNumber))
                {
                    descriptor = (UcRegister.ArmS0 + armNumber, 32);
                    return true;
                }

                break;

            case TargetArchitecture.X64:
                if (TryGetX64Register(normalized, out descriptor))
                {
                    return true;
                }

                break;
        }

        descriptor = default;
        return false;
    }

    private static bool TryGetX64Register(
        string normalized,
        out (int RegisterId, int BitWidth) descriptor)
    {
        descriptor = normalized switch
        {
            "rax" => (UcRegister.X86Rax, 64),
            "rbx" => (UcRegister.X86Rbx, 64),
            "rcx" => (UcRegister.X86Rcx, 64),
            "rdx" => (UcRegister.X86Rdx, 64),
            "rsi" => (UcRegister.X86Rsi, 64),
            "rdi" => (UcRegister.X86Rdi, 64),
            "rbp" => (UcRegister.X86Rbp, 64),
            "rsp" => (UcRegister.X86Rsp, 64),
            "rip" => (UcRegister.X86Rip, 64),
            "rflags" or "eflags" => (UcRegister.X86Eflags, 64),
            "eax" => (UcRegister.X86Eax, 32),
            "ebx" => (UcRegister.X86Ebx, 32),
            "ecx" => (UcRegister.X86Ecx, 32),
            "edx" => (UcRegister.X86Edx, 32),
            "esi" => (UcRegister.X86Esi, 32),
            "edi" => (UcRegister.X86Edi, 32),
            "ebp" => (UcRegister.X86Ebp, 32),
            "esp" => (UcRegister.X86Esp, 32),
            "eip" => (UcRegister.X86Eip, 32),
            _ => default
        };
        if (descriptor.RegisterId != 0)
        {
            return true;
        }

        if (normalized.Length >= 2 && normalized[0] == 'r')
        {
            var is32 = normalized[^1] == 'd';
            var numSpan = is32 ? normalized.AsSpan(1, normalized.Length - 2) : normalized.AsSpan(1);
            if (int.TryParse(numSpan, NumberStyles.None, CultureInfo.InvariantCulture, out var rNum)
                && rNum is >= 8 and <= 15)
            {
                descriptor = (UcRegister.X86R8 + (rNum - 8), is32 ? 32 : 64);
                return true;
            }
        }

        if (normalized.StartsWith("xmm", StringComparison.Ordinal)
            && int.TryParse(normalized.AsSpan(3), NumberStyles.None, CultureInfo.InvariantCulture, out var xmmNum)
            && xmmNum is >= 0 and <= 15)
        {
            descriptor = (UcRegister.X86Xmm0 + xmmNum, 128);
            return true;
        }

        return false;
    }

    public static byte[] ReturnMarkerBytes(ProbeRequest request) =>
        request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => [0xc0, 0x03, 0x5f, 0xd6],
            TargetArchitecture.Arm32 when request.Arm32Thumb => [0x70, 0x47],
            TargetArchitecture.Arm32 => [0x1e, 0xff, 0x2f, 0xe1],
            TargetArchitecture.X64 => [0xc3],
            _ => throw new ArgumentException($"Unicorn 后端暂不支持架构 {request.Abi.Architecture}。")
        };

    public static void Validate(ProbeRequest request)
    {
        var expectedPointerSize = request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => 8,
            TargetArchitecture.Arm32 => 4,
            TargetArchitecture.X64 => 8,
            _ => throw new ArgumentException($"Unicorn 后端暂不支持架构 {request.Abi.Architecture}。")
        };
        if (request.Abi.PointerSize != expectedPointerSize
            || request.Abi.Endianness != TargetEndianness.Little
            || request.Arm32Thumb
                && request.Abi.Architecture != TargetArchitecture.Arm32)
        {
            throw new ArgumentException("目标 ABI 的指针宽度或端序无效。");
        }

        if (string.IsNullOrWhiteSpace(request.ImageHash)
            || string.IsNullOrWhiteSpace(request.ProfileHash)
            || request.Segments.Any(segment =>
                string.IsNullOrWhiteSpace(segment.Name)
                || segment.Data is null
                || segment.MemorySize == 0 && segment.Data.Length == 0
                || segment.MemorySize != 0
                    && (ulong)segment.Data.Length > segment.MemorySize
                || segment.Permissions == ProbeMemoryPermissions.None)
            || request.Sentinels.Any(slot =>
                string.IsNullOrWhiteSpace(slot.Name)
                || slot.InitialData is null
                || slot.Size <= 0
                || slot.InitialData.Length > slot.Size)
            || request.Registers.Any(register =>
                string.IsNullOrWhiteSpace(register.Name)))
        {
            throw new ArgumentException("探针哈希、映射段、寄存器或哨兵定义无效。");
        }

        var entry = request.Arm32Thumb
            ? request.EntryAddress & ~1UL
            : request.EntryAddress;
        var alignment = request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => 4UL,
            TargetArchitecture.Arm32 => request.Arm32Thumb ? 2UL : 4UL,
            TargetArchitecture.X64 => 1UL,
            _ => 4UL
        };
        var fitsAddressSpace = request.Abi.PointerSize == 4
            ? FitsArm32(request, entry)
            : Fits64(request);
        if (!fitsAddressSpace
            || entry % alignment != 0
            || request.Segments.IsDefaultOrEmpty
            || !request.Segments.Any(segment =>
                segment.Permissions.HasFlag(ProbeMemoryPermissions.Execute)
                && entry >= segment.Address
                && entry - segment.Address < segment.EffectiveSize))
        {
            throw new ArgumentException("入口地址必须对齐并位于可执行映射段。");
        }

        if (HasDuplicateNames(request)
            || HasOverlappingSentinels(request)
            || request.Registers.Any(register => IsReservedRegister(register.Name)))
        {
            throw new ArgumentException("寄存器或映射定义存在重复、重叠或占用保留寄存器。");
        }
    }

    private static bool Fits64(ProbeRequest request) =>
        request.Segments.All(segment =>
            segment.EffectiveSize <= ulong.MaxValue - segment.Address)
        && request.Sentinels.All(slot =>
            slot.Size > 0
            && (ulong)slot.Size <= ulong.MaxValue - slot.Address);

    private static bool FitsArm32(ProbeRequest request, ulong entry)
    {
        const ulong limit = 1UL << 32;
        return entry < limit
            && request.Segments.All(segment =>
                segment.Address < limit
                && segment.EffectiveSize <= limit - segment.Address)
            && request.Sentinels.All(slot =>
                slot.Size > 0
                && slot.Address < limit
                && (ulong)slot.Size <= limit - slot.Address);
    }

    private static bool TryRegisterNumber(
        string text,
        char prefix,
        int maximum,
        out int number)
    {
        number = 0;
        return text.Length >= 2
            && text[0] == prefix
            && int.TryParse(
                text.AsSpan(1),
                NumberStyles.None,
                CultureInfo.InvariantCulture,
                out number)
            && number <= maximum;
    }

    private static bool HasDuplicateNames(ProbeRequest request) =>
        request.Segments
            .GroupBy(segment => segment.Name, StringComparer.Ordinal)
            .Any(group => group.Count() != 1)
        || request.Sentinels
            .GroupBy(slot => slot.Name, StringComparer.Ordinal)
            .Any(group => group.Count() != 1)
        || request.Registers
            .GroupBy(register => register.Name, StringComparer.OrdinalIgnoreCase)
            .Any(group => group.Count() != 1);

    private static bool HasOverlappingSentinels(ProbeRequest request)
    {
        var slots = request.Sentinels
            .OrderBy(slot => slot.Address)
            .ToArray();
        for (var index = 1; index < slots.Length; index++)
        {
            var previousEnd = checked(
                slots[index - 1].Address + (ulong)slots[index - 1].Size);
            if (slots[index].Address < previousEnd)
            {
                return true;
            }
        }

        return false;
    }

    internal static bool IsReservedRegister(string name) =>
        name.Trim().ToLowerInvariant() is
            "sp" or "wsp" or "r13" or "lr" or "r14" or "x30" or "pc" or "r15"
            or "rsp" or "esp" or "rip" or "eip";
}
