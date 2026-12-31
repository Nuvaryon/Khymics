using System.Buffers.Binary;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// Universal zero-allocation multi-hop veneer / trampoline / range-extension thunk resolver
/// and executable segment bounds validator.
/// </summary>
public static class VeneerResolver
{
    private const ulong MaxUserSpaceAddress = 0x0001_0000_0000_0000UL;

    /// <summary>
    /// Validates that <paramref name="address"/> is a properly aligned, non-wrapped target inside
    /// an executable segment of <paramref name="image"/> (rejecting bogus wrapped 64-bit offsets
    /// such as <c>0xFFFFFFFFFA870B7C</c> produced by inline jump-table/data words).
    /// </summary>
    public static bool IsValidExecutableTarget(IBinaryImage image, ulong address)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (address == 0)
        {
            return false;
        }

        if (image.Architecture == BinaryArchitecture.AArch64 && (address & 3UL) != 0)
        {
            return false;
        }

        var ranges = image.MemoryRanges;
        if (!ranges.IsDefaultOrEmpty)
        {
            for (var i = 0; i < ranges.Length; i++)
            {
                var range = ranges[i];
                if (!range.IsExecutable || range.MemorySize == 0)
                {
                    continue;
                }

                if (range.ContainsMemoryAddress(address))
                {
                    return true;
                }
            }

            return false;
        }

        // Fallback for synthetic in-memory test images without an explicit segment table:
        if (image.PointerSize == 8 && address >= MaxUserSpaceAddress)
        {
            return false;
        }

        return image.TryReadBytes(address, 1, out var probe) && probe.Length == 1;
    }

    /// <summary>
    /// Canonicalizes <paramref name="address"/> across <c>1..maxHops</c> unconditional branch thunks,
    /// LLD/GNU 12-byte range-extension veneers (<c>adrp x16/x17; add x16/x17; br/braaz/brabz x16/x17</c>),
    /// and in-image GOT veneers (<c>adrp+ldr+br</c>), peeling optional leading <c>bti</c>/<c>paciasp</c>/<c>nop</c>
    /// landing pads with zero heap allocations and strict cycle/bounds protection.
    /// </summary>
    public static ulong ResolveTarget(IBinaryImage image, ulong address, int maxHops = 4)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (maxHops <= 0 || !IsValidExecutableTarget(image, address))
        {
            return address;
        }

        ulong v0 = address, v1 = 0, v2 = 0, v3 = 0;
        var visitedCount = 1;
        var current = address;
        var limit = Math.Min(maxHops, 8);

        for (var hop = 0; hop < limit; hop++)
        {
            if (!TryDecodeSingleHop(image, current, out var next)
                || next == current
                || !IsValidExecutableTarget(image, next))
            {
                break;
            }

            if (next == v0
                || (visitedCount > 1 && next == v1)
                || (visitedCount > 2 && next == v2)
                || (visitedCount > 3 && next == v3))
            {
                break;
            }

            switch (visitedCount)
            {
                case 1:
                    v1 = next;
                    break;
                case 2:
                    v2 = next;
                    break;
                case 3:
                    v3 = next;
                    break;
            }

            visitedCount++;
            current = next;
        }

        return current;
    }

    /// <summary>
    /// Attempts to decode a single veneer/thunk hop at <paramref name="address"/> into its target executable address.
    /// External/lazy PLT import stubs whose GOT slot is unpopulated or points back to a <c>.plt</c> resolver header
    /// return <see langword="false"/> so callers preserve the canonical <c>.plt</c> stub identity.
    /// </summary>
    public static bool TryDecodeSingleHop(IBinaryImage image, ulong address, out ulong target)
    {
        ArgumentNullException.ThrowIfNull(image);
        target = 0;
        if (!IsValidExecutableTarget(image, address))
        {
            return false;
        }

        return image.Architecture switch
        {
            BinaryArchitecture.AArch64 => TryDecodeArm64Hop(image, address, out target),
            BinaryArchitecture.X64 or BinaryArchitecture.X86 => TryDecodeX86Hop(image, address, out target),
            BinaryArchitecture.Arm32 => TryDecodeArm32Hop(image, address, out target),
            _ => false,
        };
    }

    /// <summary>
    /// Extracts the GOT slot virtual address referenced by an AArch64 12-byte (<c>.plt.got</c>) or 16-byte (<c>.plt</c>)
    /// GOT-indirect branch stub (peeling optional leading <c>bti</c>/<c>paciasp</c>/<c>nop</c>).
    /// </summary>
    public static bool TryReadArm64GotStubSlot(IBinaryImage image, ulong address, out ulong gotSlot)
    {
        ArgumentNullException.ThrowIfNull(image);
        gotSlot = 0;
        if (image.Architecture != BinaryArchitecture.AArch64 || (address & 3UL) != 0)
        {
            return false;
        }

        Span<byte> buf = stackalloc byte[24];
        var readLen = ReadAvailable(image, address, buf);
        if (readLen < 12)
        {
            return false;
        }

        var offset = PeelArm64LandingPads(buf[..readLen], maxCount: 2);
        if (readLen - offset < 12)
        {
            return false;
        }

        var pc = address + (ulong)offset;
        var w0 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset, 4));
        var w1 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset + 4, 4));
        var w2 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset + 8, 4));

        if (!TryDecodeArm64Adrp(pc, w0, out var baseReg, out var page) || baseReg is not (16u or 17u))
        {
            return false;
        }

        // ldr xTarget, [xBase, #uimm12*8]
        if ((w1 & 0xFFC00000u) != 0xF9400000u || ((w1 >> 5) & 0x1Fu) != baseReg)
        {
            return false;
        }

        var targetReg = w1 & 0x1Fu;
        if (targetReg is not (16u or 17u))
        {
            return false;
        }

        var byteOff = ((ulong)((w1 >> 10) & 0xFFFu)) * 8UL;
        // 12-byte GOT stub: adrp xR; ldr xR, [xR, #off]; br/braaz/brabz xR
        if (IsArm64IndirectBranchToReg(w2, targetReg))
        {
            gotSlot = page + byteOff;
            return true;
        }

        // 16-byte standard PLT stub: adrp x16; ldr x17, [x16, #off]; add x16, x16, #off; br/braaz/brabz/braa/brab x17
        if (readLen - offset >= 16)
        {
            var w3 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset + 12, 4));
            if (((w2 & 0xFF800000u) == 0x91000000u || w2 == 0xD503201Fu)
                && IsArm64PltBranch(w3, targetReg, baseReg))
            {
                gotSlot = page + byteOff;
                return true;
            }
        }

        return false;
    }

    private static bool TryDecodeArm64Hop(IBinaryImage image, ulong address, out ulong target)
    {
        target = 0;
        Span<byte> buf = stackalloc byte[24];
        var readLen = ReadAvailable(image, address, buf);
        if (readLen < 4)
        {
            return false;
        }

        var offset = PeelArm64LandingPads(buf[..readLen], maxCount: 2);
        var rem = readLen - offset;
        if (rem < 4)
        {
            return false;
        }

        var pc = address + (ulong)offset;
        var w0 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset, 4));

        // 1. Direct unconditional branch: b #imm26
        if ((w0 & 0xFC000000u) == 0x14000000u)
        {
            var imm26 = ((long)(int)(w0 << 6) >> 6) * 4L;
            if (imm26 < 0 && (ulong)(-imm26) > pc)
            {
                return false;
            }

            var candidate = unchecked(pc + (ulong)imm26);
            if (candidate != address && IsValidExecutableTarget(image, candidate))
            {
                target = candidate;
                return true;
            }

            return false;
        }

        if (rem < 8)
        {
            return false;
        }

        var w1 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset + 4, 4));

        // 2. 8-byte ADR veneer: adr x16/x17, #off; br/braaz/brabz x16/x17
        if (TryDecodeArm64Adr(pc, w0, out var adrReg, out var adrTarget)
            && adrReg is 16u or 17u
            && IsArm64IndirectBranchToReg(w1, adrReg)
            && adrTarget != address
            && IsValidExecutableTarget(image, adrTarget))
        {
            target = adrTarget;
            return true;
        }

        if (rem < 12)
        {
            return false;
        }

        var w2 = BinaryPrimitives.ReadUInt32LittleEndian(buf.Slice(offset + 8, 4));

        // 3. 12-byte LLD / GNU BFD range-extension veneer:
        //    adrp x16/x17, page; add x16/x17, x16/x17, #imm12[, lsl #12]; br/braaz/brabz x16/x17
        if (TryDecodeArm64Adrp(pc, w0, out var reg, out var page) && reg is 16u or 17u)
        {
            if ((w1 & 0xFF800000u) == 0x91000000u
                && (w1 & 0x1Fu) == reg
                && ((w1 >> 5) & 0x1Fu) == reg
                && IsArm64IndirectBranchToReg(w2, reg))
            {
                var shift = ((w1 >> 22) & 1u) != 0 ? 12 : 0;
                var imm12 = (ulong)((w1 >> 10) & 0xFFFu) << shift;
                var candidate = page + imm12;
                if (candidate != address && IsValidExecutableTarget(image, candidate))
                {
                    target = candidate;
                    return true;
                }

                return false;
            }

            // 4. GOT-indirect veneer to an in-image executable target (NOT an external/lazy PLT resolver stub):
            if (TryReadArm64GotStubSlot(image, address, out var gotSlot)
                && TryResolveInImageGotTarget(image, address, gotSlot, out var gotTarget))
            {
                target = gotTarget;
                return true;
            }
        }

        return false;
    }

    private static bool TryResolveInImageGotTarget(IBinaryImage image, ulong stubAddress, ulong gotSlot, out ulong target)
    {
        target = 0;
        ulong candidate = 0;
        if (image.TryGetRelocationTarget(gotSlot, out var relocTarget) && relocTarget != 0)
        {
            candidate = relocTarget;
        }
        else if (!IsGotPltSlot(image, gotSlot) && image.TryReadPointer(gotSlot, out var staticPtr) && staticPtr != 0)
        {
            candidate = staticPtr;
        }

        if (candidate == 0 || candidate == stubAddress || !IsValidExecutableTarget(image, candidate))
        {
            return false;
        }

        // Never follow lazy .got.plt pre-relocation pointers back into the .plt[0] resolver header.
        if (IsPltResolverHeader(image, candidate))
        {
            return false;
        }

        target = candidate;
        return true;
    }

    private static bool IsGotPltSlot(IBinaryImage image, ulong slot)
    {
        var sections = image.Sections;
        for (var i = 0; i < sections.Length; i++)
        {
            var sec = sections[i];
            if (slot >= sec.VirtualAddress && slot < sec.VirtualAddress + sec.Size)
            {
                return string.Equals(sec.Name, ".got.plt", StringComparison.Ordinal);
            }
        }

        return false;
    }

    private static bool IsPltResolverHeader(IBinaryImage image, ulong address)
    {
        var sections = image.Sections;
        for (var i = 0; i < sections.Length; i++)
        {
            var sec = sections[i];
            if ((string.Equals(sec.Name, ".plt", StringComparison.Ordinal)
                    || string.Equals(sec.Name, ".plt.sec", StringComparison.Ordinal))
                && address >= sec.VirtualAddress
                && address < sec.VirtualAddress + Math.Min(32UL, sec.Size))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryReadSpan(IBinaryImage image, ulong address, Span<byte> destination)
    {
        if (!image.TryReadBytes(address, destination.Length, out var memory)
            || memory.Length < destination.Length)
        {
            return false;
        }

        memory.Span[..destination.Length].CopyTo(destination);
        return true;
    }

    private static int ReadAvailable(IBinaryImage image, ulong address, Span<byte> buffer)
    {
        for (var len = buffer.Length; len >= 4; len -= 4)
        {
            if (TryReadSpan(image, address, buffer[..len]))
            {
                return len;
            }
        }

        return 0;
    }

    public static int PeelArm64LandingPads(ReadOnlySpan<byte> bytes, int maxCount = 2)
    {
        var offset = 0;
        var peeled = 0;
        while (peeled < maxCount && offset + 4 <= bytes.Length)
        {
            var insn = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(offset, 4));
            if (!IsArm64LandingPadOrNop(insn))
            {
                break;
            }

            offset += 4;
            peeled++;
        }

        return offset;
    }

    public static bool IsArm64LandingPadOrNop(uint insn) =>
        insn == 0xD503201Fu // nop
        || (insn & 0xFFFFFF3Fu) == 0xD503241Fu // bti {, c, j, jc}
        || insn is 0xD503233Fu or 0xD503237Fu // paciasp / pacibsp
        || insn is 0xD503211Fu or 0xD503215Fu; // pacia1716 / pacib1716

    public static bool TryDecodeArm64Adrp(ulong pc, uint insn, out uint rd, out ulong page)
    {
        rd = insn & 0x1Fu;
        page = 0;
        if ((insn & 0x9F000000u) != 0x90000000u)
        {
            return false;
        }

        var immlo = (long)((insn >> 29) & 0x3u);
        var immhi = (long)(int)(insn << 8) >> 13; // sign-extended 19-bit immhi
        var byteDelta = ((immhi << 2) | immlo) << 12;
        var basePage = pc & ~0xFFFUL;
        if (byteDelta < 0 && (ulong)(-byteDelta) > basePage)
        {
            return false;
        }

        page = unchecked(basePage + (ulong)byteDelta);
        return true;
    }

    private static bool TryDecodeArm64Adr(ulong pc, uint insn, out uint rd, out ulong target)
    {
        rd = insn & 0x1Fu;
        target = 0;
        if ((insn & 0x9F000000u) != 0x10000000u)
        {
            return false;
        }

        var immlo = (long)((insn >> 29) & 0x3u);
        var immhi = (long)(int)(insn << 8) >> 13;
        var byteDelta = (immhi << 2) | immlo;
        if (byteDelta < 0 && (ulong)(-byteDelta) > pc)
        {
            return false;
        }

        target = unchecked(pc + (ulong)byteDelta);
        return true;
    }

    private static bool IsArm64IndirectBranchToReg(uint insn, uint reg) =>
        ((insn >> 5) & 0x1Fu) == reg
        && ((insn & 0xFFFFFC1Fu) == 0xD61F0000u // br xN
            || (insn & 0xFFFFFC1Fu) == 0xD61F081Fu // braaz xN
            || (insn & 0xFFFFFC1Fu) == 0xD61F0C1Fu); // brabz xN

    private static bool IsArm64PltBranch(uint insn, uint targetReg, uint authReg) =>
        IsArm64IndirectBranchToReg(insn, targetReg)
        || (((insn >> 5) & 0x1Fu) == targetReg
            && (insn & 0x1Fu) == authReg
            && ((insn & 0xFFFFFC00u) == 0xD71F0800u // braa xN, xM
                || (insn & 0xFFFFFC00u) == 0xD71F0C00u)); // brab xN, xM

    private static bool TryDecodeX86Hop(IBinaryImage image, ulong address, out ulong target)
    {
        target = 0;
        Span<byte> buf = stackalloc byte[16];
        var len = ReadAvailable(image, address, buf);
        if (len < 2)
        {
            return false;
        }

        var off = 0;
        // Optional ENDBR64 / ENDBR32 landing pad (F3 0F 1E FA / FB)
        if (len >= 6 && buf[0] == 0xF3 && buf[1] == 0x0F && buf[2] == 0x1E && (buf[3] == 0xFA || buf[3] == 0xFB))
        {
            off = 4;
        }

        var pc = address + (ulong)off;
        if (len - off >= 2 && buf[off] == 0xEB)
        {
            var rel8 = (sbyte)buf[off + 1];
            target = unchecked(pc + 2UL + (ulong)(long)rel8);
            return IsValidExecutableTarget(image, target);
        }

        if (len - off >= 5 && buf[off] == 0xE9)
        {
            var rel32 = BinaryPrimitives.ReadInt32LittleEndian(buf.Slice(off + 1, 4));
            target = unchecked(pc + 5UL + (ulong)(long)rel32);
            return IsValidExecutableTarget(image, target);
        }

        if (image.Architecture == BinaryArchitecture.X64
            && len - off >= 6
            && buf[off] == 0xFF
            && buf[off + 1] == 0x25)
        {
            var disp32 = BinaryPrimitives.ReadInt32LittleEndian(buf.Slice(off + 2, 4));
            var gotSlot = unchecked(pc + 6UL + (ulong)(long)disp32);
            return TryResolveInImageGotTarget(image, address, gotSlot, out target);
        }

        return false;
    }

    private static bool TryDecodeArm32Hop(IBinaryImage image, ulong address, out ulong target)
    {
        target = 0;
        var cleanAddr = address & ~1UL;
        if ((address & 1UL) == 0)
        {
            Span<byte> buf = stackalloc byte[12];
            if (!TryReadSpan(image, cleanAddr, buf[..4]))
            {
                return false;
            }

            var w0 = BinaryPrimitives.ReadUInt32LittleEndian(buf[..4]);
            if ((w0 & 0xFF000000u) == 0xEA000000u)
            {
                var imm24 = ((int)(w0 << 8) >> 8) * 4;
                target = unchecked(cleanAddr + 8UL + (ulong)(long)imm24);
                return IsValidExecutableTarget(image, target);
            }

            // ARM32 ADRL / LDR PC veneer: add ip, pc, ...; add ip, ip, ...; ldr pc, [ip, #off] or b
            if (TryReadSpan(image, cleanAddr, buf)
                && (w0 & 0xFFFF0FFFu) == 0xE59FF000u)
            {
                // ldr pc, [pc, #imm12]
                var imm12 = w0 & 0xFFFu;
                var litAddr = cleanAddr + 8UL + imm12;
                if (image.TryReadUInt32(litAddr, out var dest) && IsValidExecutableTarget(image, dest & ~1UL))
                {
                    target = dest;
                    return true;
                }
            }
        }
        else
        {
            Span<byte> buf = stackalloc byte[4];
            if (!TryReadSpan(image, cleanAddr, buf[..2]))
            {
                return false;
            }

            var hw1 = BinaryPrimitives.ReadUInt16LittleEndian(buf[..2]);
            if ((hw1 & 0xF800u) == 0xE000u)
            {
                var imm11 = ((int)(hw1 << 21) >> 21) * 2;
                target = unchecked(cleanAddr + 4UL + (ulong)(long)imm11) | 1UL;
                return IsValidExecutableTarget(image, target & ~1UL);
            }

            if ((hw1 & 0xF800u) == 0xF000u && TryReadSpan(image, cleanAddr, buf))
            {
                var hw2 = BinaryPrimitives.ReadUInt16LittleEndian(buf.Slice(2, 2));
                if ((hw2 & 0xD000u) == 0x9000u)
                {
                    var s = (uint)((hw1 >> 10) & 1);
                    var j1 = (uint)((hw2 >> 13) & 1);
                    var j2 = (uint)((hw2 >> 11) & 1);
                    var i1 = (~(j1 ^ s)) & 1u;
                    var i2 = (~(j2 ^ s)) & 1u;
                    var imm10 = (uint)(hw1 & 0x3FF);
                    var imm11 = (uint)(hw2 & 0x7FF);
                    var raw = (s << 24) | (i1 << 23) | (i2 << 22) | (imm10 << 12) | (imm11 << 1);
                    var signedOffset = ((int)(raw << 7)) >> 7;
                    target = unchecked(cleanAddr + 4UL + (ulong)(long)signedOffset) | 1UL;
                    return IsValidExecutableTarget(image, target & ~1UL);
                }
            }
        }

        return false;
    }
}
