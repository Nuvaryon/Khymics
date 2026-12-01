using System.Collections.Concurrent;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// IL2CPP_TRACE_STAGEHITS=1：进程结束时打出语义层每个阶段（<c>Trace</c> 点）跑过几个方法、真正改动过几个（按 <see cref="Semantics.SemanticDump"/> 的文本比），
/// 用来找从不起作用的阶段。与结构化层的 <c>PassHits</c> 同一用途；每个阶段都要渲染整份 IR，只在专门的度量运行里开。
/// </summary>
internal static class StageHits
{
    public static readonly bool Enabled = Environment.GetEnvironmentVariable("IL2CPP_TRACE_STAGEHITS") == "1";
    private static readonly ConcurrentDictionary<string, (int Runs, int Hits)> Counts = new();

    static StageHits()
    {
        if (Enabled)
        {
            AppDomain.CurrentDomain.ProcessExit += (_, _) =>
            {
                foreach (var (name, (runs, hits)) in Counts.OrderBy(item => item.Value.Hits))
                {
                    Console.Error.WriteLine($"[stage-hit] {name} {hits} {runs}");
                }
            };
        }
    }

    public static void Note(string stage, bool changed) =>
        Counts.AddOrUpdate(stage, (1, changed ? 1 : 0), (_, value) => (value.Runs + 1, value.Hits + (changed ? 1 : 0)));
}
