using System.Collections.Immutable;

namespace Khymics.Decompiler.Evidence;

public enum EvidenceSourceKind
{
    Instruction,
    Metadata,
    Registration,
    SourceProfile,
    Dynamic,
    Derived
}

public enum EvidenceConfidence
{
    Unknown,
    Candidate,
    Fact
}

public sealed record EvidenceRef(
    EvidenceSourceKind SourceKind,
    EvidenceConfidence Confidence,
    string RuleId,
    string Note,
    ulong? AddressStart = null,
    ulong? AddressEnd = null,
    uint? MetadataToken = null,
    string? ImageHash = null,
    string? UnityProfile = null)
{
    // Zero for unknown widths, discarded outputs and exclusive reads.
    internal int PairElementBytes { get; init; }

    public static EvidenceRef Instruction(
        ulong address,
        int size,
        string ruleId,
        string note) =>
        new(
            EvidenceSourceKind.Instruction,
            EvidenceConfidence.Fact,
            ruleId,
            note,
            address,
            checked(address + (ulong)size));
}

public sealed record EvidenceSet
{
    public static EvidenceSet Empty { get; } = new([]);

    public EvidenceSet(IEnumerable<EvidenceRef> items)
    {
        Items = items
            .Distinct()
            .OrderBy(item => item.AddressStart ?? ulong.MaxValue)
            .ThenBy(item => item.RuleId, StringComparer.Ordinal)
            .ThenBy(item => item.SourceKind)
            .ThenBy(item => item.Confidence)
            .ThenBy(item => item.AddressEnd ?? ulong.MaxValue)
            .ThenBy(item => item.MetadataToken ?? uint.MaxValue)
            .ThenBy(item => item.ImageHash, StringComparer.Ordinal)
            .ThenBy(item => item.UnityProfile, StringComparer.Ordinal)
            .ThenBy(item => item.Note, StringComparer.Ordinal)
            .ThenBy(item => item.PairElementBytes)
            .ToImmutableArray();
        var confidence = Items.Length == 0 ? EvidenceConfidence.Unknown : EvidenceConfidence.Fact;
        foreach (var item in Items)
        {
            confidence = item.Confidence < confidence ? item.Confidence : confidence;
        }

        Confidence = confidence;
    }

    public ImmutableArray<EvidenceRef> Items { get; }

    /// <summary>
    /// 构造时算好（Items 之后不会变）：<see cref="ProvenFact{T}.CanRewrite"/> 在全表扫描里对每条事实都要问，
    /// 以前每问一次都是一个 LINQ Min 和一个装箱的枚举器。
    /// </summary>
    public EvidenceConfidence Confidence { get; }

    public EvidenceSet Add(EvidenceRef item) => new(Items.Add(item));

    public EvidenceSet Union(EvidenceSet other)
    {
        ArgumentNullException.ThrowIfNull(other);
        // 一边为空就是另一边：构造器要去重再按九个键排序，空并集不值得再排一遍。
        if (other.Items.Length == 0)
        {
            return this;
        }

        return Items.Length == 0 ? other : new EvidenceSet(Items.AddRange(other.Items));
    }

    /// <summary>
    /// 值语义相等：Items 已在构造时去重并按全序排列，必须按元素序列判等，避免 ImmutableArray 默认按引用判等导致类型格出现伪 Conflict。
    /// </summary>
    public bool Equals(EvidenceSet? other)
    {
        if (ReferenceEquals(this, other))
        {
            return true;
        }

        return other is not null
            && Confidence == other.Confidence
            && Items.Length == other.Items.Length
            && Items.AsSpan().SequenceEqual(other.Items.AsSpan());
    }

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Confidence);
        hash.Add(Items.Length);
        foreach (var item in Items)
        {
            hash.Add(item);
        }

        return hash.ToHashCode();
    }
}

public sealed record ProvenFact<T>(
    T Value,
    EvidenceConfidence Confidence,
    EvidenceSet Evidence)
{
    public bool CanRewrite =>
        Confidence == EvidenceConfidence.Fact
        && Evidence.Confidence == EvidenceConfidence.Fact;
}
