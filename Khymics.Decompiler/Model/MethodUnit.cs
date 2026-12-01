using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Model;

public sealed class MethodUnit(MethodKey method, ulong entryAddress)
{
    public MethodKey Method { get; } = method;

    public ulong EntryAddress { get; } = entryAddress;

    public MachineMethod? Machine { get; set; }

    public SsaMethod? Ssa { get; set; }

    public SemanticMethod? Semantic { get; set; }

    public StructuredMethod? Structured { get; set; }

    public DiagnosticBag Diagnostics { get; } = new();
}
