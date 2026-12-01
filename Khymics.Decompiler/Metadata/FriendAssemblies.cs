using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 程序集级的 <c>[assembly: InternalsVisibleTo("…")]</c>：委托给通用 <see cref="CustomAttributeCatalog"/>
/// 精确按构造函数与实参流解码，不再按原始字节序列猜测（避免把 <c>[AssemblyTitle]</c> 误当成友元程序集）。
/// </summary>
public static class FriendAssemblies
{
    public static ImmutableDictionary<int, ImmutableHashSet<string>> Read(GlobalMetadata metadata, MetadataMemberModel model)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(model);
        return CustomAttributeCatalog.Read(metadata, model).GetInternalsVisibleTo();
    }

    /// <summary>授权名单里有没有这个程序集（名单项可能带 <c>, PublicKey=…</c>，入参可能带 <c>.dll</c> 后缀）。</summary>
    public static bool Grants(ImmutableHashSet<string> friends, string assembly)
    {
        var normalized = assembly.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? assembly[..^4]
            : assembly;
        return friends.Any(friend =>
        {
            var candidate = friend.Split(',')[0].Trim();
            if (candidate.EndsWith(".dll", StringComparison.OrdinalIgnoreCase))
            {
                candidate = candidate[..^4];
            }

            return string.Equals(candidate, normalized, StringComparison.OrdinalIgnoreCase);
        });
    }
}
