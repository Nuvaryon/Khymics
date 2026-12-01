namespace Khymics.Decompiler.Profiles;

/// <summary>
/// 按 C++ 里的拼写查实测布局。<c>compiled_layouts</c> 的键是 C++ 标识符（数据，不是
/// schema），但 JSON 序列化的命名策略会把它们一起改写成 snake_case：<c>Il2CppClass</c>
/// 存进文件就成了 <c>il2_cpp_class</c>。读的时候按「去下划线 + 忽略大小写」归一化，
/// 两种拼写都认，这样新旧画像文件都能用。
/// </summary>
public static class CompiledLayoutLookup
{
    public static ClangTypeLayout? Find(
        IReadOnlyDictionary<string, ClangTypeLayout>? layouts,
        string type)
    {
        ArgumentNullException.ThrowIfNull(type);
        if (layouts is null)
        {
            return null;
        }

        if (layouts.TryGetValue(type, out var exact))
        {
            return exact;
        }

        var wanted = Normalize(type);
        foreach (var (key, layout) in layouts)
        {
            if (Normalize(key) == wanted)
            {
                return layout;
            }
        }

        return null;
    }

    public static ClangTypeLayout Required(
        IReadOnlyDictionary<string, ClangTypeLayout>? layouts,
        string type) =>
        Find(layouts, type)
        ?? throw new InvalidDataException($"source profile 未导入 {type} 的 Clang 布局。");

    public static int? SizeOf(
        IReadOnlyDictionary<string, ClangTypeLayout>? layouts,
        string type)
    {
        var layout = Find(layouts, type);
        return layout is { Size: > 0 and <= int.MaxValue }
            ? checked((int)layout.Size)
            : null;
    }

    public static bool TryOffset(ClangTypeLayout? layout, string field, out ulong offset)
    {
        ArgumentNullException.ThrowIfNull(field);
        offset = 0;
        if (layout is null)
        {
            return false;
        }

        if (layout.Fields.TryGetValue(field, out offset))
        {
            return true;
        }

        var wanted = Normalize(field);
        foreach (var (key, value) in layout.Fields)
        {
            if (Normalize(key) == wanted)
            {
                offset = value;
                return true;
            }
        }

        return false;
    }

    private static string Normalize(string name) =>
        name.Replace("_", string.Empty, StringComparison.Ordinal).ToLowerInvariant();
}
