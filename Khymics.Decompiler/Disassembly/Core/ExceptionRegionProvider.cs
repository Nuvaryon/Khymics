using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 按函数入口提供异常调用点区间（支持 ELF <c>.eh_frame</c>/<c>.gcc_except_table</c>、
/// PE <c>.pdata</c>/<c>.xdata</c> 与 Mach-O <c>__unwind_info</c>/<c>__gcc_except_table</c>）。
/// 查不到就返回空，调用方据此保持"无异常边"的现状。
/// </summary>
public interface IExceptionRegionProvider
{
    bool TryGetRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions);

    /// <summary>返回未合并的原始 LSDA 调用点表（含 LandingPad == 0 条目），供 CFG 按真实指令流精确连边并避开 nounwind 间隙。</summary>
    bool TryGetRawRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions) =>
        TryGetRegions(entryAddress, out regions);

    /// <summary>存在异常元数据但未能解出内联调用点表（如外部 funclet 或损坏的 LSDA）的函数入口集合。</summary>
    IReadOnlySet<ulong> FunctionsWithUnparsedEh => ImmutableHashSet<ulong>.Empty;

    /// <summary>该函数入口在目标二进制中是否声明了异常处理元数据（用于区分"无 EH"与"EH 解析失败"）。</summary>
    bool HasExceptionData(ulong entryAddress) => FunctionsWithUnparsedEh.Contains(entryAddress);
}

public static class ExceptionRegionProvider
{
    public static IExceptionRegionProvider Create(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        return image.Format switch
        {
            BinaryFormat.Pe => PePdataExceptionRegionProvider.Create(image),
            BinaryFormat.MachO => MachOUnwindExceptionRegionProvider.Create(image),
            _ => EhFrameExceptionRegionProvider.Create(image)
        };
    }
}

/// <summary>
/// 从 <c>.eh_frame</c> 的 FDE 找到函数的 LSDA 指针，再解出调用点表。按入口地址缓存，
/// 因为同一个方法会被反复分析。
/// </summary>
public sealed class EhFrameExceptionRegionProvider : IExceptionRegionProvider
{
    private readonly IBinaryImage _image;
    private readonly ImmutableDictionary<ulong, EhFrameFde> _fdesByStart;
    private readonly Dictionary<ulong, ImmutableArray<LsdaCallSite>> _cache = [];
    private readonly Dictionary<ulong, ImmutableArray<LsdaCallSite>> _rawCache = [];
    private readonly Lock _gate = new();

    private EhFrameExceptionRegionProvider(
        IBinaryImage image,
        ImmutableDictionary<ulong, EhFrameFde> fdesByStart)
    {
        _image = image;
        _fdesByStart = fdesByStart;
    }

    /// <summary>带 LSDA 指针的 FDE 数量，用于对账。</summary>
    public int FunctionsWithExceptionData => _fdesByStart.Count;

    public bool HasExceptionData(ulong entryAddress) => _fdesByStart.ContainsKey(entryAddress);

    public static EhFrameExceptionRegionProvider Create(ElfImage image) =>
        Create((IBinaryImage)image);

    public static EhFrameExceptionRegionProvider Create(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        // 去节表（section-stripped）ELF 或 LSDA 合并进 .rodata 的二进制没有 .gcc_except_table 节，
        // 但 EhFrameReader 支持 PT_GNU_EH_FRAME 且 LsdaReader 支持 PT_LOAD 回退——绝不能按节名短路丢弃全部 EH！
        var fdes = EhFrameReader.Parse(image).Fdes
            .Where(fde => fde.LsdaAddress.HasValue)
            // 同一起始地址重复出现时保留首个，避免歧义边。
            .GroupBy(fde => fde.StartAddress)
            .ToImmutableDictionary(group => group.Key, group => group.First());
        return new EhFrameExceptionRegionProvider(image, fdes);
    }

    public bool TryGetRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        lock (_gate)
        {
            if (_cache.TryGetValue(entryAddress, out var cached))
            {
                regions = cached;
                return !cached.IsEmpty;
            }

            var resolved = Resolve(entryAddress);
            _cache[entryAddress] = resolved;
            regions = resolved;
            return !resolved.IsEmpty;
        }
    }

    public bool TryGetRawRegions(ulong entryAddress, out ImmutableArray<LsdaCallSite> regions)
    {
        lock (_gate)
        {
            if (_rawCache.TryGetValue(entryAddress, out var cached))
            {
                regions = cached;
                return !cached.IsEmpty;
            }

            var resolved = ResolveRaw(entryAddress);
            _rawCache[entryAddress] = resolved;
            regions = resolved;
            return !resolved.IsEmpty;
        }
    }

    private ImmutableArray<LsdaCallSite> ResolveRaw(ulong entryAddress)
    {
        if (!_fdesByStart.TryGetValue(entryAddress, out var fde))
        {
            return [];
        }

        var table = EhFrameReader.TryReadLsda(
            _image,
            fde.LsdaAddress!.Value,
            fde.StartAddress,
            fde.EndAddress);
        return table is null ? [] : table.CallSites;
    }

    private ImmutableArray<LsdaCallSite> Resolve(ulong entryAddress)
    {
        var raw = _rawCache.TryGetValue(entryAddress, out var cached) ? cached : ResolveRaw(entryAddress);
        _rawCache[entryAddress] = raw;
        return raw.IsEmpty ? [] : Coalesce(raw);
    }

    internal static ImmutableArray<LsdaCallSite> Coalesce(ImmutableArray<LsdaCallSite> sites) =>
        Coalesce(sites, forbiddenGapAddresses: null);

    /// <summary>
    /// 把指向同一落地点的相邻调用点并成一个区间。
    ///
    /// LSDA 的调用点表是按「可能抛异常的调用」切分的：源码里一个 <c>try</c> 块含 N 个调用，
    /// 表里就有 N 条，落地点相同。不合并的话每个调用点各自成一个 try 块，结构化只能在它们
    /// 之间用 goto 缝起来——<c>foreach</c> 那种 <c>try/finally</c> 尤其明显，循环体会被切碎。
    ///
    /// 表按地址排序，所以「列表上相邻」就意味着两条之间没有别的调用点。但若两区间之间存在
    /// <paramref name="forbiddenGapAddresses"/>（例如未出现在调用点表中的 <c>nounwind</c> 调用，
    /// 或某落地点的非入口体指令），绝不能跨间隙合并，否则会给不抛调用或落地点体平添虚假异常边。
    /// 落地点为 0 的条目（会抛、但不在任何 try 里的调用）同样隔在中间阻止合并。
    /// 落地点或动作不同不能并——那是两个不同的 handler；区间重叠也不能并——那是嵌套。
    /// </summary>
    internal static ImmutableArray<LsdaCallSite> Coalesce(
        ImmutableArray<LsdaCallSite> sites,
        IReadOnlySet<ulong>? forbiddenGapAddresses)
    {
        if (sites.Length < 2)
        {
            return [.. sites.Where(site => site.LandingPad != 0)];
        }

        var ordered = sites.Sort((left, right) => left.Start.CompareTo(right.Start));
        var landingPads = ordered
            .Where(site => site.LandingPad != 0)
            .Select(site => site.LandingPad)
            .ToHashSet();
        var merged = ImmutableArray.CreateBuilder<LsdaCallSite>(ordered.Length);
        var current = ordered[0];
        for (var index = 1; index < ordered.Length; index++)
        {
            var next = ordered[index];
            var swallowsLandingPad = next.Start > current.End
                && landingPads.Any(pad => pad >= current.End && pad < next.Start);
            var swallowsForbidden = next.Start > current.End
                && forbiddenGapAddresses is { Count: > 0 }
                && forbiddenGapAddresses.Any(addr => addr >= current.End && addr < next.Start);
            if (current.LandingPad != 0
                && next.LandingPad == current.LandingPad
                && next.ActionOffset == current.ActionOffset
                && next.Start >= current.End
                && !swallowsLandingPad
                && !swallowsForbidden)
            {
                current = current with { Length = checked(next.End - current.Start) };
                continue;
            }

            merged.Add(current);
            current = next;
        }

        merged.Add(current);
        return [.. merged.Where(site => site.LandingPad != 0)];
    }
}
