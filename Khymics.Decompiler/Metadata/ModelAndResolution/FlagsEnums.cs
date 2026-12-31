using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 标了 <c>[System.Flags]</c> 的枚举（类型下标），委托给通用 <see cref="CustomAttributeCatalog"/>（兼容 v24–v40+）。
/// 发射层据此把组合值写成成员按位或（<c>BindingFlags.Instance | BindingFlags.NonPublic</c>），不写 <c>(BindingFlags)36</c>。
/// </summary>
public static class FlagsEnums
{
    public static ImmutableHashSet<int> Read(GlobalMetadata metadata, MetadataMemberModel model)
    {
        ArgumentNullException.ThrowIfNull(metadata);
        ArgumentNullException.ThrowIfNull(model);
        return CustomAttributeCatalog.Read(metadata, model).GetFlagsEnums();
    }
}
