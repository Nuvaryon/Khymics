using System.Runtime.CompilerServices;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按方法对象（<see cref="Ir.SsaMethod"/>，按引用）记的缓存：对象还活着时与 Dictionary 一样查，方法分析完、对象被回收时
/// 这一格跟着走。以前适配器里这几张表是 Dictionary，导出里分析过的每个方法连同整张 SSA 图都被它们攥到会话结束。
/// </summary>
internal sealed class PerMethodCache<TKey, TValue>
    where TKey : class
{
    private readonly ConditionalWeakTable<TKey, Entry> _entries = new();

    public bool TryGetValue(TKey key, out TValue value)
    {
        if (_entries.TryGetValue(key, out var entry))
        {
            value = entry.Value;
            return true;
        }

        value = default!;
        return false;
    }

    public TValue this[TKey key]
    {
        set => _entries.AddOrUpdate(key, new Entry(value));
    }

    public bool Remove(TKey key) => _entries.Remove(key);

    private sealed class Entry(TValue value)
    {
        public TValue Value { get; } = value;
    }
}
