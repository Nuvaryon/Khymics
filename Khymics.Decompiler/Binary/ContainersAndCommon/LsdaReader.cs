using System.Collections.Immutable;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// 动作表里的一条记录。<paramref name="Filter"/> 大于 0 是捕获，值为类型表的 1 基下标；
/// 等于 0 是 cleanup，也就是只做清理不捕获（C++ 析构，对应托管侧的 finally）；小于 0 是
/// 异常规格列表，C# 编译不出这种东西，遇到就当解码不自证。
///
/// il2cpp 把托管异常统一包成 Il2CppExceptionWrapper 再抛，所以这里拿到的是那个 C++ 类型，
/// 托管侧的 catch 类型要到落地点代码里看类型测试才知道。
///
/// 类型信息分三种状态，不能混为一谈：表项全零是真的不带类型过滤（<c>catch(...)</c>）；
/// 表项非零且解引用成功，<paramref name="TypeInfoAddress"/> 就是类型信息地址；表项非零但
/// 编码带 indirect、而那个槽在静态镜像里是 0（等动态重定位填），此时
/// <paramref name="TypeInfoResolved"/> 为 false，<paramref name="TypeInfoAddress"/> 只是槽地址。
/// 把第三种当成第一种，就等于把"读不出来"报成"捕获任意类型"。
/// </summary>
public sealed record LsdaAction(
    long Filter,
    ulong TypeInfoAddress,
    bool TypeInfoResolved = true)
{
    /// <summary>只做清理，不捕获。</summary>
    public bool IsCleanup => Filter == 0;

    /// <summary>确证不带类型过滤：表项本身就是空的。</summary>
    public bool CatchesAnything => Filter > 0 && TypeInfoResolved && TypeInfoAddress == 0;
}

/// <summary>
/// 一条调用点记录：<paramref name="Start"/> 起、长 <paramref name="Length"/> 的区间若抛出异常，
/// 控制权转到 <paramref name="LandingPad"/>。落地点为 0 表示该区间不捕获，异常继续向上传播。
/// </summary>
public sealed record LsdaCallSite(
    ulong Start,
    ulong Length,
    ulong LandingPad,
    ulong ActionOffset,
    ImmutableArray<LsdaAction> Actions = default)
{
    /// <summary>本区间抛出时依次考察的动作。<see cref="ActionOffset"/> 为 0 时为空。</summary>
    public ImmutableArray<LsdaAction> Actions { get; init; } =
        Actions.IsDefault ? [] : Actions;

    public ulong End => checked(Start + Length);

    public bool Covers(ulong address) =>
        address >= Start && address - Start < Length;

    /// <summary>有落地点但不捕获：清理路径（含 ActionOffset == 0 或动作链全部为 Filter == 0 的显式 cleanup），托管侧就是 finally。</summary>
    public bool IsCleanupOnly =>
        LandingPad != 0
        && (ActionOffset == 0 || (Actions.Length > 0 && Actions.All(action => action.IsCleanup)));

    /// <summary>确证捕获任意类型（类型表项为空）。</summary>
    public bool CatchesAnything => Actions.Any(action => action.CatchesAnything);

    /// <summary>捕获，但类型信息落在静态镜像里读不出的间接槽上。</summary>
    public bool HasUnresolvedCatchType =>
        Actions.Any(action => action is { Filter: > 0, TypeInfoResolved: false });
}

public sealed record LsdaTable(
    ulong Address,
    ulong LandingPadBase,
    ImmutableArray<LsdaCallSite> CallSites,
    byte TypeEncoding = 0xFF,
    ulong TypeTableBase = 0)
{
    /// <summary>本函数所有互不相同的落地点地址，异常边的目标就是它们。</summary>
    public ImmutableArray<ulong> LandingPads =>
        CallSites
            .Where(site => site.LandingPad != 0)
            .Select(site => site.LandingPad)
            .Distinct()
            .Order()
            .ToImmutableArray();
}

// LSDA 的字段布局与 .eh_frame 共用一套 DWARF 指针编码，所以挂在同一个分部类里复用原语。
public static partial class EhFrameReader
{
    /// <summary>
    /// 解析 <c>.gcc_except_table</c> 中一张 LSDA 表。<paramref name="functionStart"/> 用于
    /// 在表未显式给出 lpStart 时充当调用点偏移与落地点偏移的基址（这是 DWARF 的规定默认值）。
    /// 表结构自证：调用点区间必须落在函数体内，越界即判定解码失败并返回 null，绝不猜。
    /// </summary>
    public static LsdaTable? TryReadLsda(
        IBinaryImage image,
        ulong lsdaAddress,
        ulong functionStart,
        ulong functionEnd)
    {
        ArgumentNullException.ThrowIfNull(image);
        var exceptSections = image.Sections
            .Where(s => s.Name is ".gcc_except_table" or "__gcc_except_table"
                        || s.Name.StartsWith(".gcc_except_table.", StringComparison.Ordinal))
            .ToArray();
        int available;
        if (exceptSections.Length > 0)
        {
            var matched = exceptSections.FirstOrDefault(s =>
                lsdaAddress >= s.VirtualAddress && lsdaAddress - s.VirtualAddress < s.Size);
            if (matched is null)
            {
                return null;
            }

            available = checked((int)Math.Min(matched.VirtualAddress + matched.Size - lsdaAddress, (ulong)int.MaxValue));
        }
        else
        {
            // 去节表或链接器把 LSDA 并入 .rodata 时，直接从只读内存段读取（不设 64KB 人为上限）。
            var range = image.ReadableMemoryRanges.FirstOrDefault(r => r.ContainsFileAddress(lsdaAddress));
            if (range is null)
            {
                return null;
            }

            available = checked((int)Math.Min(range.FileSize - (lsdaAddress - range.VirtualAddress), (ulong)int.MaxValue));
        }

        if (!image.TryReadBytes(lsdaAddress, available, out var mapped))
        {
            return null;
        }

        try
        {
            return ParseLsda(mapped.Span, image, lsdaAddress, functionStart, functionEnd);
        }
        catch (InvalidDataException)
        {
            return null;
        }
        catch (OverflowException)
        {
            return null;
        }
    }

    private static LsdaTable? ParseLsda(
        ReadOnlySpan<byte> data,
        IBinaryImage image,
        ulong lsdaAddress,
        ulong functionStart,
        ulong functionEnd)
    {
        var cursor = 0;
        var end = data.Length;

        var lpStartEncoding = ReadByte(data, ref cursor, end, "LSDA lpStart 编码");
        var landingPadBase = functionStart;
        if (lpStartEncoding != OmitEncoding)
        {
            landingPadBase = ReadEncodedAddress(
                data,
                ref cursor,
                end,
                lpStartEncoding,
                image.PointerSize,
                checked(lsdaAddress + (ulong)cursor),
                image,
                functionStart: functionStart);
        }

        // 类型表从 ttypeBase 往低地址生长，动作表从调用点表末尾往高地址生长，两者相向而行。
        // 记下 ttypeBase 既是为了查 catch 类型，也是为了给动作表定一个可靠的上界。
        var ttypeEncoding = ReadByte(data, ref cursor, end, "LSDA ttype 编码");
        int? typeTableBase = null;
        if (ttypeEncoding != OmitEncoding)
        {
            var ttypeOffset = ReadUleb128(data, ref cursor, end, "LSDA ttype 偏移");
            if (ttypeOffset > checked((ulong)(end - cursor)))
            {
                return null;
            }

            typeTableBase = cursor + checked((int)ttypeOffset);
        }

        var callSiteEncoding = ReadByte(data, ref cursor, end, "LSDA 调用点编码");
        if (callSiteEncoding == OmitEncoding)
        {
            return null;
        }

        var tableLength = ReadUleb128(data, ref cursor, end, "LSDA 调用点表长度");
        if (tableLength > checked((ulong)(end - cursor)))
        {
            return null;
        }

        // 调用点表里存的是相对 lpStart 的纯偏移，不参与 pcrel 之类的重定位，
        // 所以只取编码的格式位，把应用位屏蔽掉。
        var offsetEncoding = checked((byte)(callSiteEncoding & 0x0F));
        var tableEnd = cursor + checked((int)tableLength);
        var actionTableEnd = typeTableBase ?? end;
        if (actionTableEnd < tableEnd)
        {
            return null;
        }

        var sites = ImmutableArray.CreateBuilder<LsdaCallSite>();
        while (cursor < tableEnd)
        {
            var start = ReadEncodedAddress(
                data, ref cursor, tableEnd, offsetEncoding, image.PointerSize, 0, image);
            var length = ReadEncodedAddress(
                data, ref cursor, tableEnd, offsetEncoding, image.PointerSize, 0, image);
            var landingPad = ReadEncodedAddress(
                data, ref cursor, tableEnd, offsetEncoding, image.PointerSize, 0, image);
            var action = ReadUleb128(data, ref cursor, tableEnd, "LSDA 动作偏移");

            // Itanium C++ ABI（libcxxabi scan_eh_tab）：调用点 start 永远相对 functionStart，
            // 而 landingPad 相对 landingPadBase（lpStart 省略时默认为 functionStart；热冷分裂时 lpStart 为冷段基址）。
            var absoluteStart = checked(functionStart + start);
            if (absoluteStart < functionStart
                || checked(absoluteStart + length) > functionEnd)
            {
                return null;
            }

            var absoluteLandingPad = landingPad == 0
                ? 0
                : checked(landingPadBase + landingPad);
            if (absoluteLandingPad != 0
                && (absoluteLandingPad < functionStart || absoluteLandingPad >= functionEnd))
            {
                // 仅当 LSDA 显式声明了独立的 lpStart（热/冷代码分裂）时，才允许落地点落在函数外的可执行冷段；
                // 默认 lpStart 省略时落地点越界一律视为表损坏。
                if (lpStartEncoding == OmitEncoding
                    || !image.ExecutableMemoryRanges.Any(r => r.ContainsFileAddress(absoluteLandingPad)))
                {
                    return null;
                }
            }

            var actions = ReadActionChain(
                data,
                image,
                lsdaAddress,
                tableEnd,
                actionTableEnd,
                ttypeEncoding,
                typeTableBase,
                action);
            if (actions is null)
            {
                return null;
            }

            sites.Add(new LsdaCallSite(
                absoluteStart,
                length,
                absoluteLandingPad,
                action,
                actions.Value));
        }

        return cursor == tableEnd
            ? new LsdaTable(
                lsdaAddress,
                landingPadBase,
                sites.ToImmutable(),
                ttypeEncoding,
                typeTableBase is null ? 0 : checked(lsdaAddress + (ulong)typeTableBase.Value))
            : null;
    }

    /// <summary>
    /// 顺着动作链读出一个调用点的全部动作。链上每条记录是 (过滤器, 下一条的相对位移) 两个
    /// sleb128，位移以自身字段位置为基准；位移为 0 表示链结束。
    ///
    /// 返回 null 表示解码不自证——位置越界、成环、或者出现了托管代码产生不了的形态。
    /// 调用方据此整表作废，宁可当作没有异常事实，也不发出半真半假的区间。
    /// </summary>
    private static ImmutableArray<LsdaAction>? ReadActionChain(
        ReadOnlySpan<byte> data,
        IBinaryImage image,
        ulong lsdaAddress,
        int actionTableStart,
        int actionTableEnd,
        byte ttypeEncoding,
        int? typeTableBase,
        ulong actionOffset)
    {
        if (actionOffset == 0)
        {
            return ImmutableArray<LsdaAction>.Empty;
        }

        if (actionOffset > checked((ulong)(actionTableEnd - actionTableStart)))
        {
            return null;
        }

        var actions = ImmutableArray.CreateBuilder<LsdaAction>();
        var visited = new HashSet<int>();
        var position = actionTableStart + checked((int)(actionOffset - 1));
        while (true)
        {
            if (position < actionTableStart
                || position >= actionTableEnd
                || !visited.Add(position))
            {
                return null;
            }

            var cursor = position;
            var filter = ReadSleb128(data, ref cursor, actionTableEnd, "LSDA 动作过滤器");
            var nextField = cursor;
            var next = ReadSleb128(data, ref cursor, actionTableEnd, "LSDA 动作链位移");

            if (ReadTypeInfo(data, image, lsdaAddress, ttypeEncoding, typeTableBase, filter)
                is not { } typeInfo)
            {
                return null;
            }

            actions.Add(new LsdaAction(filter, typeInfo.Address, typeInfo.Resolved));
            if (next == 0)
            {
                return actions.ToImmutable();
            }

            var following = nextField + next;
            if (following < actionTableStart || following >= actionTableEnd)
            {
                return null;
            }

            position = checked((int)following);
        }
    }

    /// <summary>
    /// 取过滤器指向的类型表项。下标是 1 基的，从 ttypeBase 往低地址数。
    ///
    /// 表项为全零是合法的，意思是"不带类型过滤"，此时不能把它当地址去做 pcrel 与间接解引用，
    /// 否则会把类型表项自己的地址误当成类型。
    ///
    /// 表项非零而编码带 indirect 时，先算出槽地址再解引用。槽在静态镜像里为 0 是常态——
    /// 那是留给动态重定位填的，此时如实回报"未解析"并带上槽地址，不能顺势报成 catch(...)。
    /// </summary>
    private static (ulong Address, bool Resolved)? ReadTypeInfo(
        ReadOnlySpan<byte> data,
        IBinaryImage image,
        ulong lsdaAddress,
        byte ttypeEncoding,
        int? typeTableBase,
        long filter)
    {
        // cleanup 记录不引用类型表。
        if (filter == 0)
        {
            return (0, true);
        }

        // 负过滤器是 C++ 异常规格/noexcept 列表：保留为不可匹配托管类型的非捕获动作，不整表作废其余正常 catch/cleanup。
        if (filter < 0)
        {
            return (0, true);
        }

        if (typeTableBase is null || ttypeEncoding == OmitEncoding)
        {
            return null;
        }

        int width;
        try
        {
            width = EncodedWidth(ttypeEncoding & 0x0F, image.PointerSize);
        }
        catch (InvalidDataException)
        {
            return null;
        }

        var offset = typeTableBase.Value - checked((int)(filter * width));
        if (offset < 0 || width > data.Length - offset)
        {
            return null;
        }

        if (data.Slice(offset, width).IndexOfAnyExcept((byte)0) < 0)
        {
            return (0, true);
        }

        var entryEnd = checked(offset + width);
        var fieldAddress = checked(lsdaAddress + (ulong)offset);

        // 先不带 indirect 读一遍，拿到的是"类型信息该从哪儿取"的地址。
        var cursor = offset;
        var slot = ReadEncodedAddress(
            data,
            ref cursor,
            entryEnd,
            checked((byte)(ttypeEncoding & 0x7F)),
            image.PointerSize,
            fieldAddress,
            image);
        if ((ttypeEncoding & 0x80) == 0)
        {
            return (slot, true);
        }

        cursor = offset;
        ulong resolved;
        try
        {
            resolved = ReadEncodedAddress(
                data,
                ref cursor,
                entryEnd,
                ttypeEncoding,
                image.PointerSize,
                fieldAddress,
                image);
        }
        catch (InvalidDataException)
        {
            return (slot, false);
        }

        return resolved == 0 ? (slot, false) : (resolved, true);
    }
}
