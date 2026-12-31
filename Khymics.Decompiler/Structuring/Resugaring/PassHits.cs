using System.Collections.Concurrent;

namespace Khymics.Decompiler.Structuring;

/// <summary>IL2CPP_TRACE_PASSHITS=1：进程结束时打出每一趟 resugaring 真正改动过多少个方法（按打印出来的文本比），用来找从不起作用的趟。</summary>
internal static class PassHits
{
    private static readonly bool Enabled = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PASSHITS") == "1";
    private static readonly ConcurrentDictionary<string, int> Hits = new();

    static PassHits()
    {
        if (Enabled)
        {
            AppDomain.CurrentDomain.ProcessExit += (_, _) =>
            {
                foreach (var (name, count) in Hits.OrderByDescending(item => item.Value))
                {
                    Console.Error.WriteLine($"[pass-hit] {name} {count}");
                }
            };
        }
    }

    public static void Note(IStructuredResugaringPass pass, StructuredStatement.Block before, StructuredStatement.Block after)
    {
        if (Enabled && Fingerprint(before) != Fingerprint(after))
        {
            Hits.AddOrUpdate(pass.GetType().Name, 1, (_, count) => count + 1);
        }
    }

    /// <summary>
    /// 结构文本加上每个表达式写出来的 C# 类型：只改类型的趟（局部重定型、枚举定型、ref / out 方向）在纯结构文本上看不出变化，
    /// 不带类型比会把它们记成零命中。
    /// </summary>
    private static string Fingerprint(StructuredStatement.Block body) =>
        StructuredDump.Render(body) + "\n" + string.Join(",", StructuredExpressionWalk.All(body).Select(node => Emit.CSharpTypeRenderer.RenderName(node.Type)));
}
