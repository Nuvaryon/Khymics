namespace Khymics.Decompiler.Profiles;

internal static class EffectKeywordDetector
{
    private static readonly (string Effect, string[] Markers)[] Rules =
    [
        ("allocate", ["Object::New", "Array::New", "Allocate", "CALLOC", "MALLOC", "object_new"]),
        ("throw", ["Exception::Raise", "raise_exception", "throw", "NORETURN", "NO_RETURN"]),
        ("write-barrier", ["WriteBarrier", "SETREF", "write_barrier"]),
        ("class-init", ["Class::Init", "ClassInit", "RUNTIME_CLASS_INIT"]),
        ("invoke", ["Runtime::Invoke", "Invoker", "Invoke", "methodPointer"]),
        ("metadata", ["MetadataCache", "GlobalMetadata", "metadata", "rgctx"]),
        ("thread", ["Thread::", "thread_static", "current_thread"]),
        ("synchronize", ["Mutex", "Monitor::", "Atomic", "Interlocked", "Lock"]),
        ("marshal", ["Marshal", "marshal", "pinvoke"]),
        ("memory-copy", ["memcpy", "memmove", "memset"]),
        ("type-check", ["IsInst", "Castclass", "IsAssignable", "TypeCheck"]),
        ("no-return", ["NORETURN", "NO_RETURN", "noreturn"])
    ];

    public static List<string> Detect(string text)
    {
        var effects = new List<string>();
        foreach (var rule in Rules)
        {
            if (rule.Markers.Any(marker =>
                    text.Contains(marker, StringComparison.OrdinalIgnoreCase)))
            {
                effects.Add(rule.Effect);
            }
        }

        effects.Sort(StringComparer.Ordinal);
        return effects;
    }
}
