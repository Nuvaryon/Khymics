using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 用 dynsym 里与源码等价的 C API 绑定 helper 地址。codegen 名（<c>il2cpp_codegen_*</c>）
/// 在 stripped so 里通常不在符号表；4 字节 <c>B</c> 蹦床跟到 VM 实现，带 try/catch 的
/// 包装（<c>il2cpp_object_new</c>）不跟内部 BL。
/// </summary>
public static class HelperSymbolBinder
{
    public static HelperAddressBindingTable Bind(
        ElfImage image,
        SourceProfileBundle profile)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(profile);
        var authorized = HelperOperationMap.AuthorizedOperations(profile.Helper.Helpers);
        if (authorized.Count == 0)
        {
            return new HelperAddressBindingTable();
        }

        var bindings = new List<HelperAddressBinding>();
        foreach (var symbol in image.DynamicSymbols)
        {
            if (string.IsNullOrEmpty(symbol.Name)
                || symbol.Value == 0
                || HelperOperationMap.FromName(symbol.Name) is not { } operation
                || !authorized.Contains(operation)
                || !image.LoadSegments.Any(segment =>
                    segment.IsExecutable
                    && segment.ContainsMemoryAddress(symbol.Value)))
            {
                continue;
            }

            var evidence = new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    "helper.dynsym",
                    $"dynsym {symbol.Name} 由 helper catalog 授权为 {operation.CanonicalName()}",
                    AddressStart: symbol.Value,
                    AddressEnd: symbol.Value,
                    UnityProfile: profile.ContentHash)
            ]);
            var identity = new HelperIdentity(
                operation,
                symbol.Name,
                HelperOperationMap.DefaultEffects(operation));
            bindings.Add(new HelperAddressBinding(
                symbol.Value,
                identity,
                EvidenceConfidence.Fact,
                evidence));
            if (symbol.Size is >= 4 and <= 12
                && TryFollowUnconditionalBranch(image, symbol.Value, out var target)
                && target != symbol.Value)
            {
                bindings.Add(new HelperAddressBinding(
                    target,
                    identity with { Name = $"{symbol.Name}+b" },
                    EvidenceConfidence.Fact,
                    evidence.Add(new EvidenceRef(
                        EvidenceSourceKind.Derived,
                        EvidenceConfidence.Fact,
                        "helper.tail-b",
                        $"4 字节 B 蹦床 {symbol.Name} → 0x{target:X}",
                        AddressStart: symbol.Value,
                        AddressEnd: target,
                        UnityProfile: profile.ContentHash))));
            }
        }

        return new HelperAddressBindingTable(bindings);
    }

    internal static bool TryFollowUnconditionalBranch(
        ElfImage image,
        ulong address,
        out ulong target)
    {
        target = 0;
        if (image.Machine != ElfMachine.AArch64)
        {
            return false;
        }

        // Android 12+ BTI/PAC 构建的导出的蹦床常带 1–2 条前导提示（bti c / paciasp / pacibsp / nop）再接 `b target`。
        var cursor = address;
        uint instruction = 0;
        for (var skip = 0; skip < 3; skip++)
        {
            if (!image.TryReadUInt32(cursor, out instruction))
            {
                return false;
            }

            if (IsPrologueHintWord(instruction))
            {
                cursor = unchecked(cursor + 4);
                continue;
            }

            break;
        }

        if (instruction >> 26 != 0b000101)
        {
            return false;
        }

        var imm26 = (int)(instruction & 0x3FFFFFF);
        if ((imm26 & (1 << 25)) != 0)
        {
            imm26 |= unchecked((int)0xFC000000);
        }

        var destination = unchecked(cursor + (ulong)((long)imm26 * 4));
        if (!image.LoadSegments.Any(segment =>
                segment.IsExecutable && segment.ContainsMemoryAddress(destination)))
        {
            return false;
        }

        target = destination;
        return true;
    }

    internal static bool IsPrologueHintWord(uint word) =>
        word == 0xD503201Fu                     // nop
        || (word & 0xFFFFFF3Fu) == 0xD503241Fu  // bti / bti c / bti j / bti jc
        || word == 0xD503233Fu                  // paciasp
        || word == 0xD503237Fu;                 // pacibsp
}
