using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// x86-64 跳转表解析器：
/// 支持 PIC 32 位偏移表（<c>lea rbase, [rip+disp]; movsxd/mov rOff, [rbase+idx*4]; add rOff, rbase; jmp rOff</c>）
/// 以及 64 位绝对指针表（<c>jmp [rbase+idx*8 (+disp)]</c> / <c>mov rT, [rbase+idx*8 (+disp)]; jmp rT</c>）。
/// </summary>
public sealed class X64JumpTableResolver(IBinaryImage image) : IJumpTableResolver
{
    public const int DefaultMaxJumpTableEntries = 65536;

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null) =>
        TryResolve(_image, blockInstructions, method, methodInstructions, DefaultMaxJumpTableEntries);

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries) =>
        TryResolve(_image, blockInstructions, method, methodInstructions, maxEntries);

    public static DecodedJumpTable? TryResolve(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null,
        int maxEntries = DefaultMaxJumpTableEntries)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(blockInstructions);
        ArgumentNullException.ThrowIfNull(method);
        if (maxEntries <= 0 || blockInstructions.Count == 0)
        {
            return null;
        }

        var last = blockInstructions[^1];
        if (last.NormalizedMnemonic != "jmp" || last.BranchTarget is not null)
        {
            return null;
        }

        if (!TryMatchTable(image, blockInstructions, methodInstructions, maxEntries, out var shape))
        {
            return null;
        }

        if (shape.EntryCount <= 0 || shape.EntryCount > maxEntries)
        {
            return null;
        }

        if (!TryValidateTableRange(image, shape.TableAddress, shape.EntryCount, shape.EntryWidth))
        {
            return null;
        }

        HashSet<ulong>? validInsAddrs = null;
        if (methodInstructions is { Count: > 0 })
        {
            validInsAddrs = methodInstructions.Select(i => i.Address).ToHashSet();
        }

        var cases = ImmutableArray.CreateBuilder<(long Case, ulong Target)>(shape.EntryCount);
        if (shape.IsPointerTable)
        {
            for (var index = 0; index < shape.EntryCount; index++)
            {
                var slotAddr = shape.TableAddress + (ulong)index * 8UL;
                if (!image.TryReadRelocatedPointer(slotAddr, out var target)
                    || target < method.StartAddress
                    || target >= method.EndAddress)
                {
                    return null;
                }

                if (validInsAddrs is not null && !validInsAddrs.Contains(target))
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
                entries = image.ReadBytes(shape.TableAddress, shape.EntryCount * 4).ToArray();
            }
            catch (InvalidDataException)
            {
                return null;
            }

            for (var index = 0; index < shape.EntryCount; index++)
            {
                long entry = shape.SignedEntries
                    ? BinaryPrimitives.ReadInt32LittleEndian(entries.AsSpan(index * 4, 4))
                    : BinaryPrimitives.ReadUInt32LittleEndian(entries.AsSpan(index * 4, 4));
                var computed = (Int128)shape.JumpBase + (Int128)entry;
                if (computed < 0 || computed > ulong.MaxValue)
                {
                    return null;
                }

                var target = (ulong)computed;
                if (target < method.StartAddress || target >= method.EndAddress)
                {
                    return null;
                }

                if (validInsAddrs is not null && !validInsAddrs.Contains(target))
                {
                    return null;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }

        return cases.Count == 0
            ? null
            : new DecodedJumpTable(last.Address, shape.TableAddress, cases.ToImmutable());
    }

    private sealed record X64TableShape(
        ulong TableAddress,
        ulong JumpBase,
        int EntryCount,
        long CaseBias,
        int EntryWidth,
        bool SignedEntries,
        bool IsPointerTable);

    private static bool TryMatchTable(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> block,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries,
        out X64TableShape shape)
    {
        shape = default!;
        var jmpIdx = block.Count - 1;
        var jmp = block[jmpIdx];
        var jmpOperand = jmp.Operands.FirstOrDefault();
        if (jmpOperand is null)
        {
            return false;
        }

        if (!TryFindBoundAndBias(block, jmpIdx, methodInstructions, jmp.Address, maxEntries, out var entryCount, out var bias, out var idxCanon))
        {
            return false;
        }

        // Case 1: direct memory jump `jmp qword ptr [rbase + idx*8 + disp]` or `jmp qword ptr [idx*8 + disp32]`
        if (jmpOperand.Kind == OperandKind.Memory && jmpOperand.Memory is { Index: { } jmpIndexReg, Shift: 3 } jmpMem)
        {
            if (idxCanon is not null && !string.Equals(jmpIndexReg.CanonicalName, idxCanon, StringComparison.OrdinalIgnoreCase))
            {
                return false;
            }

            var tableAddr = ResolveMemoryTableBase(image, block, jmpIdx, jmpMem, methodInstructions);
            if (tableAddr is not { } resolvedTable)
            {
                return false;
            }

            shape = new X64TableShape(resolvedTable, resolvedTable, entryCount, bias, 8, false, IsPointerTable: true);
            return true;
        }

        if (jmpOperand.Kind != OperandKind.Register || jmpOperand.Register is not { } targetReg)
        {
            return false;
        }

        var targetCanon = targetReg.CanonicalName;
        // Case 2a: `mov rT, [rbase + idx*8 + disp]; jmp rT`
        // Case 2b: `lea rbase, [rip+disp]; movsxd/mov rT, [rbase + idx*4]; add rT, rbase; jmp rT`
        for (var i = jmpIdx - 1; i >= 0; i--)
        {
            var ins = block[i];
            var mnem = ins.NormalizedMnemonic;
            if (ins.Operands.Length < 2 || !string.Equals(ins.Operands[0].Register?.CanonicalName, targetCanon, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            if (mnem == "mov" && ins.Operands[1].Memory is { Index: { } movIdx, Shift: 3 } movMem)
            {
                if (idxCanon is not null && !string.Equals(movIdx.CanonicalName, idxCanon, StringComparison.OrdinalIgnoreCase))
                {
                    return false;
                }

                var tableAddr = ResolveMemoryTableBase(image, block, i, movMem, methodInstructions);
                if (tableAddr is not { } resolvedTable)
                {
                    return false;
                }

                shape = new X64TableShape(resolvedTable, resolvedTable, entryCount, bias, 8, false, IsPointerTable: true);
                return true;
            }

            if (mnem == "add" && ins.Operands[1].Register is { } addSrc)
            {
                // Look back for `movsxd/mov targetCanon, dword ptr [rbase + idx*4]` (or targetCanon/addSrc swapped)
                var addSrcCanon = addSrc.CanonicalName;
                for (var j = i - 1; j >= 0; j--)
                {
                    var ld = block[j];
                    var ldMnem = ld.NormalizedMnemonic;
                    if (ldMnem is not ("movsxd" or "mov") || ld.Operands.Length < 2)
                    {
                        continue;
                    }

                    var ldDst = ld.Operands[0].Register?.CanonicalName;
                    var ldMem = ld.Operands[1].Memory;
                    if (ldDst is null || ldMem is not { Index: { } ldIdx, Shift: 2 })
                    {
                        continue;
                    }

                    string? baseRegCanon = null;
                    if (string.Equals(ldDst, targetCanon, StringComparison.OrdinalIgnoreCase))
                    {
                        baseRegCanon = addSrcCanon;
                    }
                    else if (string.Equals(ldDst, addSrcCanon, StringComparison.OrdinalIgnoreCase))
                    {
                        baseRegCanon = targetCanon;
                    }

                    if (baseRegCanon is null)
                    {
                        continue;
                    }

                    if (idxCanon is not null && !string.Equals(ldIdx.CanonicalName, idxCanon, StringComparison.OrdinalIgnoreCase))
                    {
                        return false;
                    }

                    var jumpBase = ResolveAddressRegister(image, block, i, baseRegCanon, methodInstructions);
                    var tableAddr = ldMem.Base is null
                        ? unchecked((ulong)ldMem.Displacement)
                        : string.Equals(ldMem.Base.CanonicalName, baseRegCanon, StringComparison.OrdinalIgnoreCase) && jumpBase.HasValue
                            ? unchecked((ulong)((long)jumpBase.Value + ldMem.Displacement))
                            : ResolveMemoryTableBase(image, block, j, ldMem, methodInstructions);
                    if (tableAddr is not { } resolvedTbl || jumpBase is not { } resolvedJumpBase)
                    {
                        return false;
                    }

                    shape = new X64TableShape(
                        resolvedTbl,
                        resolvedJumpBase,
                        entryCount,
                        bias,
                        4,
                        SignedEntries: ldMnem == "movsxd",
                        IsPointerTable: false);
                    return true;
                }

                return false;
            }

            return false;
        }

        return false;
    }

    private static ulong? ResolveMemoryTableBase(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> block,
        int beforeIndex,
        MemoryOperand mem,
        IReadOnlyList<DecodedInstruction>? methodInstructions)
    {
        if (mem.Base is null)
        {
            return unchecked((ulong)(uint)mem.Displacement);
        }

        var baseVal = ResolveAddressRegister(image, block, beforeIndex, mem.Base.CanonicalName, methodInstructions);
        return baseVal is { } b
            ? unchecked((ulong)((long)b + mem.Displacement))
            : null;
    }

    private static ulong? ResolveAddressRegister(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> block,
        int beforeIndex,
        string regCanon,
        IReadOnlyList<DecodedInstruction>? methodInstructions)
    {
        if (ResolveAddressInList(image, block, beforeIndex, regCanon) is { } local)
        {
            return local;
        }

        if (methodInstructions is not null)
        {
            var addr = block[beforeIndex].Address;
            for (var i = 0; i < methodInstructions.Count; i++)
            {
                if (methodInstructions[i].Address == addr)
                {
                    return ResolveAddressInList(image, methodInstructions, i, regCanon);
                }
            }
        }

        return null;
    }

    private static ulong? ResolveAddressInList(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> insns,
        int beforeIndex,
        string regCanon)
    {
        for (var i = beforeIndex - 1; i >= 0; i--)
        {
            var ins = insns[i];
            if (ins.Operands.Length < 2
                || !string.Equals(ins.Operands[0].Register?.CanonicalName, regCanon, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var mnem = ins.NormalizedMnemonic;
            if (mnem == "lea" && ins.Operands[1].Memory is { Base.CanonicalName: "rip", Index: null } ripMem)
            {
                return unchecked((ulong)((long)ins.NextAddress + ripMem.Displacement));
            }

            if (mnem is "movabs" or "mov" && ins.Operands[1].Kind == OperandKind.Immediate && ins.Operands[1].Immediate is { } imm)
            {
                return unchecked((ulong)imm);
            }

            if (mnem == "mov" && ins.Operands[1].Memory is { Base.CanonicalName: "rip", Index: null } gotMem)
            {
                var slot = unchecked((ulong)((long)ins.NextAddress + gotMem.Displacement));
                if (image.TryReadRelocatedPointer(slot, out var ptr))
                {
                    return ptr;
                }
            }

            if (mnem == "mov" && ins.Operands[1].Kind == OperandKind.Register && ins.Operands[1].Register is { } srcReg)
            {
                regCanon = srcReg.CanonicalName;
                continue;
            }

            return null;
        }

        return null;
    }

    private static bool TryFindBoundAndBias(
        IReadOnlyList<DecodedInstruction> block,
        int jmpIdx,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        ulong branchAddress,
        int maxEntries,
        out int entryCount,
        out long bias,
        out string? idxCanon)
    {
        entryCount = 0;
        bias = 0;
        idxCanon = null;

        // 1) Look inside current block for `cmp rIdx, imm`
        for (var i = jmpIdx - 1; i >= 0; i--)
        {
            var ins = block[i];
            if (ins.NormalizedMnemonic == "cmp"
                && ins.Operands.Length >= 2
                && ins.Operands[0].Register is { } cmpReg
                && ins.Operands[1].Immediate is { } bound)
            {
                // If no jcc inside block, assume inclusive/exclusive from following jcc in methodInstructions or default +1
                var jcc = i + 1 < jmpIdx && block[i + 1].NormalizedMnemonic.StartsWith('j')
                    ? block[i + 1].NormalizedMnemonic
                    : "ja";
                if (TryBoundToCount(bound, jcc, takenToSwitch: false, maxEntries, out entryCount))
                {
                    idxCanon = cmpReg.CanonicalName;
                    bias = ComputeBias(block, i, idxCanon);
                    return true;
                }
            }
        }

        // 2) Predecessor block in methodInstructions: `cmp rIdx, imm; jcc target`
        if (methodInstructions is not null)
        {
            for (var i = 1; i < methodInstructions.Count; i++)
            {
                var jcc = methodInstructions[i];
                var jMnem = jcc.NormalizedMnemonic;
                if (!jMnem.StartsWith('j') || jMnem == "jmp")
                {
                    continue;
                }

                var takenToSwitch = jcc.BranchTarget == branchAddress
                    || (jcc.BranchTarget is { } bt && bt >= block[0].Address && bt <= branchAddress);
                var fallToSwitch = jcc.NextAddress >= block[0].Address && jcc.NextAddress <= branchAddress;
                if (!takenToSwitch && !fallToSwitch)
                {
                    continue;
                }

                var cmp = methodInstructions[i - 1];
                if (cmp.NormalizedMnemonic == "cmp"
                    && cmp.Operands.Length >= 2
                    && cmp.Operands[0].Register is { } cmpReg
                    && cmp.Operands[1].Immediate is { } bound
                    && TryBoundToCount(bound, jMnem, takenToSwitch, maxEntries, out entryCount))
                {
                    idxCanon = cmpReg.CanonicalName;
                    bias = ComputeBias(methodInstructions, i - 1, idxCanon);
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryBoundToCount(
        long bound,
        string jccMnemonic,
        bool takenToSwitch,
        int maxEntries,
        out int entryCount)
    {
        entryCount = 0;
        if (bound < 0)
        {
            return false;
        }

        long count = (jccMnemonic, takenToSwitch) switch
        {
            ("ja" or "jnbe" or "jg" or "jnle", false) => bound + 1,
            ("jae" or "jnb" or "jnc" or "jge" or "jnl", false) => bound,
            ("jbe" or "jna" or "jle" or "jng", true) => bound + 1,
            ("jb" or "jnae" or "jc" or "jl" or "jnge", true) => bound,
            _ => -1
        };
        if (count <= 0 || count > maxEntries)
        {
            return false;
        }

        entryCount = (int)count;
        return true;
    }

    private static long ComputeBias(
        IReadOnlyList<DecodedInstruction> insns,
        int compareIdx,
        string regCanon)
    {
        var current = regCanon;
        for (var i = compareIdx - 1; i >= 0; i--)
        {
            var ins = insns[i];
            if (X64InstructionFlowClassifier.Instance.Classify(ins) != MachineFlowKind.Normal)
            {
                return 0;
            }

            if (ins.Operands.Length < 2
                || !string.Equals(ins.Operands[0].Register?.CanonicalName, current, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var mnem = ins.NormalizedMnemonic;
            if (mnem == "sub" && ins.Operands[1].Immediate is { } subImm)
            {
                return subImm;
            }

            if (mnem == "add" && ins.Operands[1].Immediate is { } addImm)
            {
                return -addImm;
            }

            if (mnem == "lea"
                && ins.Operands[1].Memory is { Base: { } leaBase, Index: null } leaMem)
            {
                // `lea eax, [rdi - min]`
                if (leaMem.Displacement != 0)
                {
                    return -leaMem.Displacement;
                }

                current = leaBase.CanonicalName;
                continue;
            }

            if (mnem is "mov" or "movsxd" or "movzx" && ins.Operands[1].Register is { } src)
            {
                current = src.CanonicalName;
                continue;
            }

            return 0;
        }

        return 0;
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

        ulong? remaining = null;
        foreach (var section in image.Sections)
        {
            if (section.VirtualAddress != 0
                && section.Size > 0
                && !section.IsNoBits
                && tableAddress >= section.VirtualAddress
                && tableAddress - section.VirtualAddress < section.Size)
            {
                remaining = section.Size - (tableAddress - section.VirtualAddress);
                break;
            }
        }

        if (remaining is null)
        {
            foreach (var segment in image.ReadableMemoryRanges)
            {
                if (segment.IsReadable && segment.ContainsFileAddress(tableAddress))
                {
                    remaining = segment.FileSize - (tableAddress - segment.VirtualAddress);
                    break;
                }
            }
        }

        return remaining is { } available && (ulong)entryCount <= available / (ulong)entryWidth;
    }
}
