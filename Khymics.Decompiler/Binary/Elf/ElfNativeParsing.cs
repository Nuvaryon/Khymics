using System.Collections.Immutable;

namespace Khymics.Decompiler.Binary;

public sealed partial class ElfImage
{
    private void BuildNativeIndexes()
    {
        var symbolsBySection = new Dictionary<int, ImmutableArray<ElfSymbol>>();
        var allDynamicSymbols = ImmutableArray.CreateBuilder<ElfSymbol>();
        var allStaticSymbols = ImmutableArray.CreateBuilder<ElfSymbol>();
        foreach (var section in Sections)
        {
            if (section.Type == ElfSectionType.DynamicSymbols)
            {
                var symbols = ParseSymbolSection(section);
                symbolsBySection[section.Index] = symbols;
                allDynamicSymbols.AddRange(symbols);
            }
            else if (section.Type == ElfSectionType.SymbolTable)
            {
                try
                {
                    var symbols = ParseSymbolSection(section);
                    symbolsBySection[section.Index] = symbols;
                    allStaticSymbols.AddRange(symbols);
                }
                catch (InvalidDataException)
                {
                    // 调试符号节破损不影响动态符号与重定位。
                }
            }
        }

        _dynamicSymbols = allDynamicSymbols.ToImmutable();
        _staticSymbols = allStaticSymbols.ToImmutable();

        var parsedRelocationAddresses = new HashSet<ulong>();
        var relocations = ImmutableArray.CreateBuilder<ElfRelocation>();
        foreach (var section in Sections)
        {
            if (section.Type is ElfSectionType.Rel or ElfSectionType.Rela)
            {
                if (section.Address != 0)
                {
                    parsedRelocationAddresses.Add(section.Address);
                }

                var linkedSymbols = default(ImmutableArray<ElfSymbol>);
                if (section.Link <= int.MaxValue)
                {
                    symbolsBySection.TryGetValue((int)section.Link, out linkedSymbols);
                }

                relocations.AddRange(ParseRelocations(section, linkedSymbols));
            }
            else if (section.Type is ElfSectionType.Relr or ElfSectionType.GnuRelr)
            {
                if (section.Address != 0)
                {
                    parsedRelocationAddresses.Add(section.Address);
                }

                relocations.AddRange(ParseRelrSection(section.Name, section.FileOffset, section.Size));
            }
            else if (section.Type is ElfSectionType.AndroidRel or ElfSectionType.AndroidRela)
            {
                if (section.Address != 0)
                {
                    parsedRelocationAddresses.Add(section.Address);
                }

                var linkedSymbols = default(ImmutableArray<ElfSymbol>);
                if (section.Link <= int.MaxValue)
                {
                    symbolsBySection.TryGetValue((int)section.Link, out linkedSymbols);
                }

                relocations.AddRange(ParseAndroidPackedRelocations(
                    section.Name,
                    section.FileOffset,
                    section.Size,
                    section.Type == ElfSectionType.AndroidRela,
                    linkedSymbols));
            }
        }

        // 去节表（section-stripped）/ 部分节头缺失（如节头缺少 DT_RELR / DT_ANDROID_RELA / DT_JMPREL）：
        // 始终检查 PT_DYNAMIC 补充节头未覆盖的符号表与重定位表。
        if (DynamicSegment is { } dynamicSegment)
        {
            ParseFromDynamicSegment(dynamicSegment, relocations, parsedRelocationAddresses);
        }

        _relocations = relocations.ToImmutable();
        BuildGotAndPltIndexes();
    }

    private ImmutableArray<ElfSymbol> ParseSymbolSection(ElfSection section) =>
        ParseDynamicSymbols(section);

    private ImmutableArray<ElfSymbol> ParseDynamicSymbols(ElfSection section)
    {
        var minimum = Class == ElfClass.Elf64 ? 24UL : 16UL;
        var entrySize = section.EntrySize;
        if (entrySize < minimum || section.Size % entrySize != 0)
        {
            throw new InvalidDataException(
                $"动态符号节 {section.Name} 的 entry size/总长度不合法。");
        }

        if (section.Link >= (uint)Sections.Length)
        {
            throw new InvalidDataException($"动态符号节 {section.Name} 的 sh_link 越界。");
        }

        var strings = Sections[(int)section.Link];
        if (strings.Type != ElfSectionType.StringTable)
        {
            throw new InvalidDataException($"动态符号节 {section.Name} 未链接到字符串表。");
        }

        var count = checked((int)(section.Size / entrySize));
        var result = ImmutableArray.CreateBuilder<ElfSymbol>(count);
        for (var index = 0; index < count; index++)
        {
            var at = checked(section.FileOffset + (ulong)index * entrySize);
            var nameOffset = _view.U32(at, $"{section.Name} st_name");
            byte info;
            byte other;
            ushort sectionIndex;
            ulong value;
            ulong size;
            if (Class == ElfClass.Elf64)
            {
                info = _view.U8(at + 4, $"{section.Name} st_info");
                other = _view.U8(at + 5, $"{section.Name} st_other");
                sectionIndex = _view.U16(at + 6, $"{section.Name} st_shndx");
                value = _view.U64(at + 8, $"{section.Name} st_value");
                size = _view.U64(at + 16, $"{section.Name} st_size");
            }
            else
            {
                value = _view.U32(at + 4, $"{section.Name} st_value");
                size = _view.U32(at + 8, $"{section.Name} st_size");
                info = _view.U8(at + 12, $"{section.Name} st_info");
                other = _view.U8(at + 13, $"{section.Name} st_other");
                sectionIndex = _view.U16(at + 14, $"{section.Name} st_shndx");
            }

            var name = ReadLinkedString(strings, nameOffset, $"{section.Name} symbol[{index}]");
            result.Add(new ElfSymbol(index, name, value, size, info, other, sectionIndex));
        }

        return result.MoveToImmutable();
    }

    private ImmutableArray<ElfRelocation> ParseRelocations(
        ElfSection section,
        ImmutableArray<ElfSymbol> linkedSymbols)
    {
        var isRela = section.Type == ElfSectionType.Rela;
        var minimum = (Class, isRela) switch
        {
            (ElfClass.Elf64, true) => 24UL,
            (ElfClass.Elf64, false) => 16UL,
            (ElfClass.Elf32, true) => 12UL,
            _ => 8UL
        };
        var entrySize = section.EntrySize;
        if (entrySize < minimum || section.Size % entrySize != 0)
        {
            throw new InvalidDataException(
                $"重定位节 {section.Name} 的 entry size/总长度不合法。");
        }

        var count = checked((int)(section.Size / entrySize));
        // 整节的边界先核一次（错误信息带节名）；逐条读用常量上下文。插值的上下文串每次调用都要现建，
        // 大镜像几十万条重定位、每条三次，就是上百 MB 的临时字符串。
        _ = _view.Slice(section.FileOffset, section.Size, $"重定位节 {section.Name}");
        var result = ImmutableArray.CreateBuilder<ElfRelocation>(count);
        for (var index = 0; index < count; index++)
        {
            var at = checked(section.FileOffset + (ulong)index * entrySize);
            ulong offset;
            ulong info;
            long? addend;
            uint symbolIndex;
            uint type;
            if (Class == ElfClass.Elf64)
            {
                offset = _view.U64(at, "r_offset");
                info = _view.U64(at + 8, "r_info");
                addend = isRela ? _view.I64(at + 16, "r_addend") : null;
                symbolIndex = checked((uint)(info >> 32));
                type = (uint)(info & uint.MaxValue);
            }
            else
            {
                offset = _view.U32(at, "r_offset");
                info = _view.U32(at + 4, "r_info");
                addend = isRela ? _view.I32(at + 8, "r_addend") : null;
                symbolIndex = checked((uint)(info >> 8));
                type = checked((uint)(info & 0xFF));
            }

            string? symbolName = null;
            ulong symbolValue = 0;
            if (symbolIndex != 0)
            {
                if (linkedSymbols.IsDefaultOrEmpty
                    || symbolIndex >= checked((uint)linkedSymbols.Length))
                {
                    Diagnostics.Warn(
                        "ELF_RELOC_SYMBOL",
                        $"重定位节 {section.Name} 的符号索引 {symbolIndex} 无法由动态符号表确认。",
                        offset);
                }
                else
                {
                    var sym = linkedSymbols[checked((int)symbolIndex)];
                    symbolName = sym.Name;
                    symbolValue = sym.Value;
                }
            }

            result.Add(new ElfRelocation(
                section.Name,
                offset,
                info,
                type,
                symbolIndex,
                symbolName,
                addend,
                symbolValue));
        }

        return result.MoveToImmutable();
    }

    private uint RelativeRelocationType => Machine switch
    {
        ElfMachine.AArch64 => 1027u, // R_AARCH64_RELATIVE
        ElfMachine.X64 => 8u,        // R_X86_64_RELATIVE
        ElfMachine.Arm => 23u,       // R_ARM_RELATIVE
        ElfMachine.X86 => 8u,        // R_386_RELATIVE
        ElfMachine.RiscV => 3u,      // R_RISCV_RELATIVE
        _ => 1027u
    };

    /// <summary>
    /// 解码 ELF <c>SHT_RELR</c> / <c>DT_RELR</c> 压缩相对重定位（Android NDK <c>lld --pack-dyn-relocs=relr</c> 默认格式）：
    /// 偶数项设定基址并产生一条位于该地址的 RELATIVE 重定位；奇数项低位为 1，其余 (wordBits - 1) 位为位图，
    /// 每一位对应基址起连续步进 <see cref="PointerSize"/> 的相对重定位槽。
    /// </summary>
    private ImmutableArray<ElfRelocation> ParseRelrSection(string sectionName, ulong fileOffset, ulong size)
    {
        var wordSize = (ulong)PointerSize;
        if (size < wordSize || size % wordSize != 0)
        {
            return [];
        }

        var count = checked((int)(size / wordSize));
        var wordBits = PointerSize * 8;
        var relType = RelativeRelocationType;
        var result = ImmutableArray.CreateBuilder<ElfRelocation>();
        ulong where = 0;

        for (var i = 0; i < count; i++)
        {
            var entry = Class == ElfClass.Elf64
                ? _view.U64(fileOffset + (ulong)i * wordSize, "RELR entry")
                : _view.U32(fileOffset + (ulong)i * wordSize, "RELR entry");
            if ((entry & 1UL) == 0)
            {
                where = entry;
                result.Add(new ElfRelocation(sectionName, where, relType, relType, 0, null, null));
                where += wordSize;
            }
            else
            {
                var bitmap = entry >> 1;
                for (var bit = 0; bit < wordBits - 1; bit++, bitmap >>= 1)
                {
                    if ((bitmap & 1UL) != 0)
                    {
                        var slot = where + (ulong)bit * wordSize;
                        result.Add(new ElfRelocation(sectionName, slot, relType, relType, 0, null, null));
                    }
                }

                where += (ulong)(wordBits - 1) * wordSize;
            }
        }

        return result.ToImmutable();
    }

    /// <summary>
    /// 解码 Android NDK APS2 压缩重定位（<c>SHT_ANDROID_REL</c> / <c>SHT_ANDROID_RELA</c> / <c>DT_ANDROID_RELA</c>）。
    /// </summary>
    private ImmutableArray<ElfRelocation> ParseAndroidPackedRelocations(
        string sectionName,
        ulong fileOffset,
        ulong size,
        bool isRela,
        ImmutableArray<ElfSymbol> linkedSymbols)
    {
        if (size < 6)
        {
            return [];
        }

        var bytes = _view.Slice(fileOffset, size, $"Android packed {sectionName}");
        if (bytes[0] != (byte)'A' || bytes[1] != (byte)'P' || bytes[2] != (byte)'S' || bytes[3] != (byte)'2')
        {
            return [];
        }

        var cursor = 4;
        var totalCount = ReadSleb128(bytes, ref cursor);
        var relocOffset = ReadSleb128(bytes, ref cursor);
        if (totalCount <= 0 || totalCount > 20_000_000)
        {
            return [];
        }

        const long GroupedByInfoFlag = 1;
        const long GroupedByOffsetDeltaFlag = 2;
        const long GroupedByAddendFlag = 4;
        const long GroupHasAddendFlag = 8;

        var result = ImmutableArray.CreateBuilder<ElfRelocation>((int)Math.Min(totalCount, 1_000_000));
        long relocAddend = 0;
        long remaining = totalCount;
        while (remaining > 0 && cursor < bytes.Length)
        {
            var groupSize = ReadSleb128(bytes, ref cursor);
            if (groupSize <= 0 || groupSize > remaining)
            {
                break;
            }

            var groupFlags = ReadSleb128(bytes, ref cursor);
            var groupOffsetDelta = (groupFlags & GroupedByOffsetDeltaFlag) != 0 ? ReadSleb128(bytes, ref cursor) : 0;
            var groupInfo = (groupFlags & GroupedByInfoFlag) != 0 ? ReadSleb128(bytes, ref cursor) : 0;
            if ((groupFlags & GroupHasAddendFlag) != 0 && (groupFlags & GroupedByAddendFlag) != 0)
            {
                relocAddend += ReadSleb128(bytes, ref cursor);
            }
            else if ((groupFlags & GroupHasAddendFlag) == 0)
            {
                relocAddend = 0;
            }

            for (long i = 0; i < groupSize && cursor < bytes.Length; i++)
            {
                relocOffset += (groupFlags & GroupedByOffsetDeltaFlag) != 0
                    ? groupOffsetDelta
                    : ReadSleb128(bytes, ref cursor);
                var info = unchecked((ulong)((groupFlags & GroupedByInfoFlag) != 0
                    ? groupInfo
                    : ReadSleb128(bytes, ref cursor)));
                if ((groupFlags & GroupHasAddendFlag) != 0 && (groupFlags & GroupedByAddendFlag) == 0)
                {
                    relocAddend += ReadSleb128(bytes, ref cursor);
                }

                var symbolIndex = Class == ElfClass.Elf64 ? (uint)(info >> 32) : (uint)((info >> 8) & uint.MaxValue);
                var type = Class == ElfClass.Elf64 ? (uint)(info & uint.MaxValue) : (uint)(info & 0xFF);
                string? symbolName = null;
                ulong symbolValue = 0;
                if (symbolIndex != 0 && !linkedSymbols.IsDefaultOrEmpty && symbolIndex < (uint)linkedSymbols.Length)
                {
                    var sym = linkedSymbols[(int)symbolIndex];
                    symbolName = sym.Name;
                    symbolValue = sym.Value;
                }

                result.Add(new ElfRelocation(
                    sectionName,
                    unchecked((ulong)relocOffset),
                    info,
                    type,
                    symbolIndex,
                    symbolName,
                    isRela ? relocAddend : null,
                    symbolValue));
            }

            remaining -= groupSize;
        }

        return result.ToImmutable();
    }

    private static long ReadSleb128(ReadOnlySpan<byte> data, ref int cursor)
    {
        ulong result = 0;
        var shift = 0;
        byte b = 0;
        while (cursor < data.Length)
        {
            b = data[cursor++];
            if (shift < 64)
            {
                result |= (ulong)(b & 0x7F) << shift;
            }

            shift += 7;
            if ((b & 0x80) == 0 || shift >= 70)
            {
                break;
            }
        }

        if (shift < 64 && (b & 0x40) != 0)
        {
            result |= ulong.MaxValue << shift;
        }

        return unchecked((long)result);
    }

    /// <summary>
    /// 从 <c>PT_DYNAMIC</c> 段直接恢复或补充动态符号表与重定位表，使去节表（<c>e_shnum == 0</c>）或部分节头缺失二进制照常工作。
    /// </summary>
    private void ParseFromDynamicSegment(
        ElfLoadSegment dynamic,
        ImmutableArray<ElfRelocation>.Builder relocations,
        HashSet<ulong> parsedRelocationAddresses)
    {
        var stride = Class == ElfClass.Elf64 ? 16UL : 8UL;
        if (dynamic.FileSize < stride)
        {
            return;
        }

        ulong symtabVa = 0, strtabVa = 0, strsz = 0, syment = Class == ElfClass.Elf64 ? 24UL : 16UL;
        ulong relaVa = 0, relaSz = 0, relaEnt = Class == ElfClass.Elf64 ? 24UL : 12UL;
        ulong relVa = 0, relSz = 0, relEnt = Class == ElfClass.Elf64 ? 16UL : 8UL;
        ulong jmprelVa = 0, pltrelSz = 0, pltrelKind = 7;
        ulong relrVa = 0, relrSz = 0;
        ulong androidRelaVa = 0, androidRelaSz = 0;
        ulong androidRelVa = 0, androidRelSz = 0;
        ulong hashVa = 0, gnuHashVa = 0;

        for (ulong off = 0; off + stride <= dynamic.FileSize; off += stride)
        {
            var at = dynamic.FileOffset + off;
            long tag = Class == ElfClass.Elf64 ? _view.I64(at, "d_tag") : _view.I32(at, "d_tag");
            ulong val = Class == ElfClass.Elf64 ? _view.U64(at + 8, "d_val") : _view.U32(at + 4, "d_val");
            if (tag == 0)
            {
                break;
            }

            switch (tag)
            {
                case 2: pltrelSz = val; break;        // DT_PLTRELSZ
                case 3: PltGotAddress = val; break;   // DT_PLTGOT
                case 4: hashVa = val; break;          // DT_HASH
                case 5: strtabVa = val; break;        // DT_STRTAB
                case 6: symtabVa = val; break;        // DT_SYMTAB
                case 7: relaVa = val; break;          // DT_RELA
                case 8: relaSz = val; break;          // DT_RELASZ
                case 9: relaEnt = val; break;         // DT_RELAENT
                case 10: strsz = val; break;          // DT_STRSZ
                case 11: syment = val; break;         // DT_SYMENT
                case 17: relVa = val; break;          // DT_REL
                case 18: relSz = val; break;          // DT_RELSZ
                case 19: relEnt = val; break;         // DT_RELENT
                case 20: pltrelKind = val; break;     // DT_PLTREL
                case 23: jmprelVa = val; break;       // DT_JMPREL
                case 35: relrSz = val; break;         // DT_RELRSZ
                case 36: relrVa = val; break;         // DT_RELR
                case 0x6000000F: androidRelVa = val; break;   // DT_ANDROID_REL
                case 0x60000010: androidRelSz = val; break;   // DT_ANDROID_RELSZ
                case 0x60000011: androidRelaVa = val; break;  // DT_ANDROID_RELA
                case 0x60000012: androidRelaSz = val; break;  // DT_ANDROID_RELASZ
                case 0x6FFFFEF5: gnuHashVa = val; break;      // DT_GNU_HASH
                case 0x6FFFE000: if (relrVa == 0) relrVa = val; break;
                case 0x6FFFE001: if (relrSz == 0) relrSz = val; break;
            }
        }

        var minSymEnt = (ulong)(Class == ElfClass.Elf64 ? 24 : 16);
        if (_dynamicSymbols.IsDefaultOrEmpty && symtabVa != 0 && strtabVa != 0 && strsz != 0 && syment >= minSymEnt
            && TryMapVirtualRange(symtabVa, syment, out var symFileOff)
            && TryMapVirtualRange(strtabVa, strsz, out var strFileOff))
        {
            ulong symCount = 0;
            if (hashVa != 0 && TryMapVirtualRange(hashVa, 8, out var hashFileOff))
            {
                symCount = _view.U32(hashFileOff + 4, "DT_HASH nchain");
            }
            else if (gnuHashVa != 0 && TryCountSymbolsFromGnuHash(gnuHashVa, out var gnuCount))
            {
                symCount = gnuCount;
            }
            else
            {
                var maxRelocSym = FindMaxRelocationSymbolIndex(
                    relaVa, relaSz, relaEnt,
                    relVa, relSz, relEnt,
                    jmprelVa, pltrelSz, pltrelKind,
                    androidRelaVa, androidRelaSz,
                    androidRelVa, androidRelSz);
                if (maxRelocSym is { } maxIdx)
                {
                    var relocBound = (ulong)maxIdx + 1;
                    symCount = strtabVa > symtabVa
                        ? Math.Min(relocBound, (strtabVa - symtabVa) / syment)
                        : relocBound;
                }
                else if (strtabVa > symtabVa)
                {
                    symCount = (strtabVa - symtabVa) / syment;
                }
            }

            if (symCount > 0
                && symCount <= 500_000
                && symCount <= ulong.MaxValue / syment
                && TryMapVirtualRange(symtabVa, symCount * syment, out _))
            {
                var syms = ImmutableArray.CreateBuilder<ElfSymbol>((int)symCount);
                for (var i = 0; i < (int)symCount; i++)
                {
                    var at = symFileOff + (ulong)i * syment;
                    var nameOffset = _view.U32(at, "dyn st_name");
                    byte info, other;
                    ushort shndx;
                    ulong value, sz;
                    if (Class == ElfClass.Elf64)
                    {
                        info = _view.U8(at + 4, "dyn st_info");
                        other = _view.U8(at + 5, "dyn st_other");
                        shndx = _view.U16(at + 6, "dyn st_shndx");
                        value = _view.U64(at + 8, "dyn st_value");
                        sz = _view.U64(at + 16, "dyn st_size");
                    }
                    else
                    {
                        value = _view.U32(at + 4, "dyn st_value");
                        sz = _view.U32(at + 8, "dyn st_size");
                        info = _view.U8(at + 12, "dyn st_info");
                        other = _view.U8(at + 13, "dyn st_other");
                        shndx = _view.U16(at + 14, "dyn st_shndx");
                    }

                    // 与 .strtab 保持同一 1 MB 上限；同时用 TryReadUtf8CString 避免截断/破损 .dynstr 抛异常。
                    var name = nameOffset != 0
                        && nameOffset < strsz
                        && _view.TryReadUtf8CString(strFileOff + nameOffset, strFileOff + strsz, 1024 * 1024, out var parsedName)
                        ? parsedName!
                        : string.Empty;
                    syms.Add(new ElfSymbol(i, name, value, sz, info, other, shndx));
                }

                _dynamicSymbols = syms.MoveToImmutable();
            }
        }

        if (relaVa != 0 && relaSz > 0 && !parsedRelocationAddresses.Contains(relaVa) && TryMapVirtualRange(relaVa, relaSz, out var relaOff))
        {
            parsedRelocationAddresses.Add(relaVa);
            relocations.AddRange(ParseRelocations(
                new ElfSection(-1, ".rela.dyn", ElfSectionType.Rela, 0, relaVa, relaOff, relaSz, 0, 0, (ulong)PointerSize, relaEnt),
                _dynamicSymbols));
        }

        if (relVa != 0 && relSz > 0 && !parsedRelocationAddresses.Contains(relVa) && TryMapVirtualRange(relVa, relSz, out var relOff))
        {
            parsedRelocationAddresses.Add(relVa);
            relocations.AddRange(ParseRelocations(
                new ElfSection(-1, ".rel.dyn", ElfSectionType.Rel, 0, relVa, relOff, relSz, 0, 0, (ulong)PointerSize, relEnt),
                _dynamicSymbols));
        }

        if (jmprelVa != 0 && pltrelSz > 0 && !parsedRelocationAddresses.Contains(jmprelVa) && TryMapVirtualRange(jmprelVa, pltrelSz, out var jmpOff))
        {
            parsedRelocationAddresses.Add(jmprelVa);
            var isRela = pltrelKind == 7;
            relocations.AddRange(ParseRelocations(
                new ElfSection(-1, isRela ? ".rela.plt" : ".rel.plt", isRela ? ElfSectionType.Rela : ElfSectionType.Rel, 0, jmprelVa, jmpOff, pltrelSz, 0, 0, (ulong)PointerSize, isRela ? relaEnt : relEnt),
                _dynamicSymbols));
        }

        if (relrVa != 0 && relrSz > 0 && !parsedRelocationAddresses.Contains(relrVa) && TryMapVirtualRange(relrVa, relrSz, out var relrOff))
        {
            parsedRelocationAddresses.Add(relrVa);
            relocations.AddRange(ParseRelrSection(".relr.dyn", relrOff, relrSz));
        }

        if (androidRelaVa != 0 && androidRelaSz > 0 && !parsedRelocationAddresses.Contains(androidRelaVa) && TryMapVirtualRange(androidRelaVa, androidRelaSz, out var aRelaOff))
        {
            parsedRelocationAddresses.Add(androidRelaVa);
            relocations.AddRange(ParseAndroidPackedRelocations(".rela.dyn", aRelaOff, androidRelaSz, isRela: true, _dynamicSymbols));
        }

        if (androidRelVa != 0 && androidRelSz > 0 && !parsedRelocationAddresses.Contains(androidRelVa) && TryMapVirtualRange(androidRelVa, androidRelSz, out var aRelOff))
        {
            parsedRelocationAddresses.Add(androidRelVa);
            relocations.AddRange(ParseAndroidPackedRelocations(".rel.dyn", aRelOff, androidRelSz, isRela: false, _dynamicSymbols));
        }
    }

    private uint? FindMaxRelocationSymbolIndex(
        ulong relaVa, ulong relaSz, ulong relaEnt,
        ulong relVa, ulong relSz, ulong relEnt,
        ulong jmprelVa, ulong pltrelSz, ulong pltrelKind,
        ulong androidRelaVa, ulong androidRelaSz,
        ulong androidRelVa, ulong androidRelSz)
    {
        uint? maxSym = null;

        void ScanTable(ulong va, ulong sz, ulong ent, bool isRela)
        {
            var minEnt = (Class, isRela) switch
            {
                (ElfClass.Elf64, true) => 24UL,
                (ElfClass.Elf64, false) => 16UL,
                (ElfClass.Elf32, true) => 12UL,
                _ => 8UL
            };
            if (va == 0 || sz == 0 || ent < minEnt || sz % ent != 0 || !TryMapVirtualRange(va, sz, out var fileOff))
            {
                return;
            }

            var count = Math.Min(sz / ent, 5_000_000UL);
            for (ulong i = 0; i < count; i++)
            {
                var at = fileOff + i * ent;
                var sym = Class == ElfClass.Elf64
                    ? checked((uint)(_view.U64(at + 8, "r_info") >> 32))
                    : checked((uint)(_view.U32(at + 4, "r_info") >> 8));
                if (maxSym is null || sym > maxSym.Value)
                {
                    maxSym = sym;
                }
            }
        }

        void ScanAndroid(ulong va, ulong sz, bool isRela)
        {
            if (va == 0 || sz < 6 || !TryMapVirtualRange(va, sz, out var fileOff))
            {
                return;
            }

            foreach (var r in ParseAndroidPackedRelocations(".dynsym.scan", fileOff, sz, isRela, default))
            {
                if (maxSym is null || r.SymbolIndex > maxSym.Value)
                {
                    maxSym = r.SymbolIndex;
                }
            }
        }

        ScanTable(relaVa, relaSz, relaEnt, isRela: true);
        ScanTable(relVa, relSz, relEnt, isRela: false);
        ScanTable(jmprelVa, pltrelSz, pltrelKind == 7 ? relaEnt : relEnt, isRela: pltrelKind == 7);
        ScanAndroid(androidRelaVa, androidRelaSz, isRela: true);
        ScanAndroid(androidRelVa, androidRelSz, isRela: false);
        return maxSym;
    }

    /// <summary>
    /// 从现代 Android NDK / LLD 默认发出的 <c>DT_GNU_HASH</c> 精确推算动态符号表条目数（即使无 <c>DT_HASH</c> 且无节表）：
    /// 取所有 bucket 中的最大符号索引并沿对应 chain 推进到终止位（bit 0 == 1），<c>symCount = maxIdx + 1</c>。
    /// </summary>
    private bool TryCountSymbolsFromGnuHash(ulong gnuHashVa, out ulong count)
    {
        count = 0;
        if (!TryMapVirtualRange(gnuHashVa, 16, out var headerOff))
        {
            return false;
        }

        var nbuckets = _view.U32(headerOff, "DT_GNU_HASH nbuckets");
        var symoffset = _view.U32(headerOff + 4, "DT_GNU_HASH symoffset");
        var bloomSize = _view.U32(headerOff + 8, "DT_GNU_HASH bloom_size");
        if (nbuckets == 0 || nbuckets > 500_000 || bloomSize > 500_000)
        {
            return false;
        }

        var bloomBytes = (ulong)bloomSize * (ulong)PointerSize;
        var bucketsVa = gnuHashVa + 16 + bloomBytes;
        var bucketsBytes = (ulong)nbuckets * 4;
        if (!TryMapVirtualRange(bucketsVa, bucketsBytes, out var bucketsOff))
        {
            return false;
        }

        uint maxSym = 0;
        for (uint i = 0; i < nbuckets; i++)
        {
            var sym = _view.U32(bucketsOff + (ulong)i * 4, "DT_GNU_HASH bucket");
            if (sym > maxSym)
            {
                maxSym = sym;
            }
        }

        if (maxSym < symoffset)
        {
            count = symoffset;
            return count > 0;
        }

        var chainsVa = bucketsVa + bucketsBytes;
        var idx = maxSym;
        for (var guard = 0; guard < 500_000; guard++)
        {
            var chainEntryVa = chainsVa + (ulong)(idx - symoffset) * 4;
            if (!TryMapVirtualRange(chainEntryVa, 4, out var chainOff))
            {
                return false;
            }

            var chainVal = _view.U32(chainOff, "DT_GNU_HASH chain");
            if ((chainVal & 1u) != 0)
            {
                count = (ulong)idx + 1;
                return true;
            }

            idx++;
        }

        return false;
    }

    private void BuildGotAndPltIndexes()
    {
        _gotRanges =
        [
            .. Sections
                .Where(section => section.Name is ".got" or ".got.plt")
                .Select(section => section.AddressRange)
        ];

        PltRanges =
        [
            .. Sections
                .Where(section => section.Name is ".plt" or ".plt.sec" or ".plt.got")
                .Select(section => section.AddressRange)
        ];
        var plt = FindSection(".plt") ?? FindSection(".plt.sec") ?? FindSection(".plt.got");
        PltRange = plt?.AddressRange;

        // 普通散列表：只在这里写一次、之后只读。ImmutableDictionary 是平衡树，每项一个节点、每次查找走二十来层，
        // 而按地址查重定位是全程序最热的读之一（GOT 槽、registration 指针、usage 槽……）。
        var relocationIndex = new Dictionary<ulong, ElfRelocation>(_relocations.Length);
        var imports = new Dictionary<ulong, string>();
        var pltRelocations = ImmutableArray.CreateBuilder<ElfRelocation>();
        foreach (var relocation in _relocations)
        {
            if (!relocationIndex.TryAdd(relocation.Offset, relocation))
            {
                Diagnostics.Warn(
                    "ELF_RELOC_DUPLICATE",
                    $"地址 0x{relocation.Offset:X} 有多条重定位；索引保留第一条。",
                    relocation.Offset);
            }

            var isPlt = relocation.SectionName.Contains(".plt", StringComparison.Ordinal);
            if (isPlt)
            {
                pltRelocations.Add(relocation);
            }

            // 仅把真正的 PLT/JUMP_SLOT 或未定义外部导入符号（SymbolValue == 0）登记为外部导入 GOT 槽；
            // 本镜像内部已定义符号（SymbolValue != 0）的 .got 槽绝不能误判成外部导入。
            // 先判 SymbolName 非空并手写循环避免每条重定位分配闭包委托。
            if (!string.IsNullOrEmpty(relocation.SymbolName))
            {
                var isJumpSlot = isPlt || IsJumpSlotRelocation(Machine, relocation.Type);
                var isExternalGotSymbol = !isJumpSlot
                    && relocation.SymbolValue == 0
                    && (IsGlobDatRelocation(Machine, relocation.Type) || IsInGotRange(relocation.Offset));
                if (isJumpSlot || isExternalGotSymbol)
                {
                    imports.TryAdd(relocation.Offset, relocation.SymbolName);
                }
            }
        }

        _relocationsByOffset = relocationIndex;
        _importsByGotSlot = imports;
        _pltRelocations = pltRelocations.ToImmutable();
    }

    private static bool IsJumpSlotRelocation(ElfMachine machine, uint type) =>
        machine switch
        {
            ElfMachine.AArch64 => type == 1026, // R_AARCH64_JUMP_SLOT
            ElfMachine.X64 => type == 7,        // R_X86_64_JUMP_SLOT
            ElfMachine.Arm => type == 22,       // R_ARM_JUMP_SLOT
            ElfMachine.X86 => type == 7,        // R_386_JMP_SLOT
            ElfMachine.RiscV => type == 5,      // R_RISCV_JUMP_SLOT
            _ => false
        };

    private static bool IsGlobDatRelocation(ElfMachine machine, uint type) =>
        machine switch
        {
            ElfMachine.AArch64 => type == 1025, // R_AARCH64_GLOB_DAT
            ElfMachine.X64 => type == 6,        // R_X86_64_GLOB_DAT
            ElfMachine.Arm => type == 21,       // R_ARM_GLOB_DAT
            ElfMachine.X86 => type == 6,        // R_386_GLOB_DAT
            _ => false
        };

    private bool IsInGotRange(ulong offset)
    {
        for (var i = 0; i < _gotRanges.Length; i++)
        {
            if (_gotRanges[i].Contains(offset))
            {
                return true;
            }
        }

        return false;
    }

    private string ReadLinkedString(ElfSection strings, uint nameOffset, string context)
    {
        if (nameOffset == 0)
        {
            return string.Empty;
        }

        if (nameOffset >= strings.Size)
        {
            throw new InvalidDataException($"{context} 的字符串偏移越过字符串表。");
        }

        return _view.ReadUtf8CString(
            checked(strings.FileOffset + nameOffset),
            checked(strings.FileOffset + strings.Size),
            1 << 20,
            context);
    }
}
