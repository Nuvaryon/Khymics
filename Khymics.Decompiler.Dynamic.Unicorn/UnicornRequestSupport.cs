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
            _ => throw new ArgumentException("Unicorn 后端仅支持 ARM64/ARM32。")
        };

    public static bool TryGetRegister(
        ProbeRequest request,
        string name,
        out int register)
    {
        var normalized = name.Trim().ToLowerInvariant();
        if (request.Abi.Architecture == TargetArchitecture.Arm64)
        {
            if (normalized == "sp")
            {
                register = UcRegister.Arm64Sp;
                return true;
            }

            if (normalized is "fp" or "x29")
            {
                register = UcRegister.Arm64X29;
                return true;
            }

            if (normalized is "lr" or "x30")
            {
                register = UcRegister.Arm64X30;
                return true;
            }

            if (TryRegisterNumber(normalized, 'x', 28, out var number))
            {
                register = UcRegister.Arm64X0 + number;
                return true;
            }

            if (TryRegisterNumber(normalized, 'w', 30, out number))
            {
                register = UcRegister.Arm64W0 + number;
                return true;
            }
        }
        else
        {
            if (normalized is "sp" or "r13")
            {
                register = UcRegister.ArmSp;
                return true;
            }

            if (normalized is "lr" or "r14")
            {
                register = UcRegister.ArmLr;
                return true;
            }

            if (TryRegisterNumber(normalized, 'r', 12, out var number))
            {
                register = UcRegister.ArmR0 + number;
                return true;
            }
        }

        register = 0;
        return false;
    }

    public static byte[] ReturnMarkerBytes(ProbeRequest request) =>
        request.Abi.Architecture == TargetArchitecture.Arm64
            ? [0xc0, 0x03, 0x5f, 0xd6]
            : request.Arm32Thumb
                ? [0x70, 0x47]
                : [0x1e, 0xff, 0x2f, 0xe1];

    public static void Validate(ProbeRequest request)
    {
        var expectedPointerSize = request.Abi.Architecture switch
        {
            TargetArchitecture.Arm64 => 8,
            TargetArchitecture.Arm32 => 4,
            _ => throw new ArgumentException("Unicorn 后端仅支持 ARM64/ARM32。")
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
        var alignment = request.Abi.Architecture == TargetArchitecture.Arm64
            || !request.Arm32Thumb
            ? 4UL
            : 2UL;
        if ((request.Abi.Architecture == TargetArchitecture.Arm32
                && !FitsArm32(request, entry))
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

    private static bool IsReservedRegister(string name) =>
        name.Trim().ToLowerInvariant() is "sp" or "r13" or "lr" or "r14" or "x30";
}
