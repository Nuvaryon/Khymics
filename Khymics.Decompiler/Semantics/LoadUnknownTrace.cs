using System;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 诊断（默认关，<c>IL2CPP_TRACE_LOADUNKNOWN=1</c>）：<c>load.unknown</c> 这个名字是在**哪个折叠 pass**
/// 里被造出来的。放成函数是为了在不动语句结构的前提下替换字面量（字面量可能嵌在参数表里）。
/// </summary>
internal static class LoadUnknownTrace
{
    internal static string Name(string site, string name = "load.unknown")
    {
        // 标签模式：把生产点写进名字本身，于是**存活到发射**的那些残差自己带着来源标签，
        // 直接在产物里 grep 就能看出是哪个生产点漏出来的。
        return Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOADUNKNOWN") == "1"
            ? name + ":" + site
            : name;
    }

    internal static string Name(string site)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOADUNKNOWN") == "1")
        {
            Console.Error.WriteLine($"[loadunknown] site={site}");
        }

        return "load.unknown";
    }
}
