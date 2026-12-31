using System.Collections.Immutable;
using System.Security.Cryptography;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Dynamic;

public static class ProbeSegmentFactory
{
    public static ImmutableArray<ProbeSegment> FromImage(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        var segments = ImmutableArray.CreateBuilder<ProbeSegment>();
        var usedNames = new HashSet<string>(StringComparer.Ordinal);
        var mappedRanges = new List<(ulong Start, ulong End)>();

        var orderedRanges = image.MemoryRanges
            .Where(range => range.MemorySize > 0)
            .OrderBy(range => range.VirtualAddress)
            .ThenBy(range => range.MemorySize)
            .ToArray();

        for (var index = 0; index < orderedRanges.Length; index++)
        {
            var range = orderedRanges[index];
            var permissions = ProbeMemoryPermissions.None;
            if (range.IsReadable)
            {
                permissions |= ProbeMemoryPermissions.Read;
            }

            if (range.IsWritable)
            {
                permissions |= ProbeMemoryPermissions.Write;
            }

            if (range.IsExecutable)
            {
                permissions |= ProbeMemoryPermissions.Execute;
            }

            if (permissions == ProbeMemoryPermissions.None)
            {
                continue;
            }

            var fileSize = (int)Math.Min(range.FileSize, Math.Min(range.MemorySize, (ulong)int.MaxValue));
            byte[] data = [];
            if (fileSize > 0 && image.TryReadBytes(range.VirtualAddress, fileSize, out var readBytes))
            {
                data = readBytes.ToArray();
            }

            var baseName = image.Sections
                .FirstOrDefault(section => section.VirtualAddress == range.VirtualAddress && !IsPltSectionName(section.Name))
                ?.Name;
            var name = MakeUniqueName(
                string.IsNullOrWhiteSpace(baseName)
                    ? $"seg_{index}_0x{range.VirtualAddress:x}"
                    : baseName,
                usedNames);
            segments.Add(new ProbeSegment(
                name,
                range.VirtualAddress,
                data,
                permissions,
                MemorySize: range.MemorySize,
                IsPlt: false));

            if (SafeNumerics.TryAddUInt64(range.VirtualAddress, range.MemorySize, out var end))
            {
                mappedRanges.Add((range.VirtualAddress, end));
            }
        }

        foreach (var section in image.Sections
                     .Where(section => section.Size > 0 && IsPltSectionName(section.Name))
                     .OrderBy(section => section.VirtualAddress)
                     .ThenBy(section => section.Name, StringComparer.Ordinal))
        {
            var covered = SafeNumerics.TryAddUInt64(section.VirtualAddress, section.Size, out var secEnd)
                && mappedRanges.Any(mapped => section.VirtualAddress >= mapped.Start && secEnd <= mapped.End);
            byte[] data = [];
            if (!covered && image.TryReadBytes(
                    section.VirtualAddress,
                    (int)Math.Min(section.Size, (ulong)int.MaxValue),
                    out var sectionBytes))
            {
                data = sectionBytes.ToArray();
            }

            var permissions = ProbeMemoryPermissions.None;
            if (section.IsReadable)
            {
                permissions |= ProbeMemoryPermissions.Read;
            }

            if (section.IsWritable)
            {
                permissions |= ProbeMemoryPermissions.Write;
            }

            if (section.IsExecutable)
            {
                permissions |= ProbeMemoryPermissions.Execute;
            }

            if (permissions == ProbeMemoryPermissions.None)
            {
                permissions = ProbeMemoryPermissions.Read | ProbeMemoryPermissions.Execute;
            }

            var name = MakeUniqueName(section.Name, usedNames);
            segments.Add(new ProbeSegment(
                name,
                section.VirtualAddress,
                data,
                permissions,
                MemorySize: section.Size,
                IsPlt: true));
        }

        return segments.ToImmutable();
    }

    public static (TargetAbi Abi, bool Arm32Thumb, ulong NormalizedEntry) ResolveAbiAndEntry(
        IBinaryImage image,
        ulong entryAddress)
    {
        ArgumentNullException.ThrowIfNull(image);
        var abi = TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian).Abi;
        var isThumb = image.Architecture == BinaryArchitecture.Arm32 && (entryAddress & 1UL) != 0;
        var normalizedEntry = image.Architecture == BinaryArchitecture.Arm32
            ? entryAddress & ~1UL
            : entryAddress;
        return (abi, isThumb, normalizedEntry);
    }

    public static string ComputeImageHash(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        var header = $"{image.Format}|{image.Architecture}|{image.PointerSize}|{image.IsLittleEndian}|0x{image.EntryPoint:x}\n";
        hash.AppendData(System.Text.Encoding.UTF8.GetBytes(header));
        foreach (var range in image.MemoryRanges
                     .OrderBy(item => item.VirtualAddress)
                     .ThenBy(item => item.MemorySize))
        {
            var meta = $"0x{range.VirtualAddress:x}:{range.FileSize}:{range.MemorySize}:{range.IsReadable}:{range.IsWritable}:{range.IsExecutable}:";
            hash.AppendData(System.Text.Encoding.UTF8.GetBytes(meta));
            var fileSize = (int)Math.Min(range.FileSize, Math.Min(range.MemorySize, (ulong)int.MaxValue));
            if (fileSize > 0 && image.TryReadBytes(range.VirtualAddress, fileSize, out var bytes))
            {
                hash.AppendData(SHA256.HashData(bytes.Span));
            }

            hash.AppendData("\n"u8);
        }

        return Convert.ToHexStringLower(hash.GetHashAndReset());
    }

    private static bool IsPltSectionName(string? name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        var normalized = name.Trim().ToLowerInvariant();
        return normalized is ".plt" or ".plt.got" or ".plt.sec" or ".iplt"
            or "__stubs" or "__auth_stubs" or "__stub_helper"
            or ".idata";
    }

    private static string MakeUniqueName(string candidate, HashSet<string> usedNames)
    {
        if (usedNames.Add(candidate))
        {
            return candidate;
        }

        for (var suffix = 1; ; suffix++)
        {
            var next = $"{candidate}#{suffix}";
            if (usedNames.Add(next))
            {
                return next;
            }
        }
    }
}
