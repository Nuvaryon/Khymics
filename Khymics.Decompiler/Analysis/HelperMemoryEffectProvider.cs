using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Analysis;

public sealed class HelperMemoryEffectProvider(HelperAddressBindingTable bindings)
{
    private readonly HelperAddressBindingTable _bindings =
        bindings ?? throw new ArgumentNullException(nameof(bindings));

    public CallMemoryEffect? Resolve(MachineOperation operation)
    {
        if (!TryTarget(operation, out var target)
            || !_bindings.TryGetFact(target, out var helper, out _))
        {
            return null;
        }

        var reads = ImmutableHashSet.CreateBuilder<MemoryRegion>();
        var writes = ImmutableHashSet.CreateBuilder<MemoryRegion>();
        if (helper.Effects.HasFlag(HelperEffect.ReadsMemory))
        {
            reads.UnionWith(Enum.GetValues<MemoryRegion>());
        }

        if (helper.Effects.HasFlag(HelperEffect.WritesMemory)
            || helper.Effects.HasFlag(HelperEffect.Allocates)
            || helper.Effects.HasFlag(HelperEffect.InitializesRuntime)
            || helper.Effects.HasFlag(HelperEffect.InvokesManagedCode))
        {
            reads.UnionWith(Enum.GetValues<MemoryRegion>());
            writes.UnionWith(Enum.GetValues<MemoryRegion>());
        }

        return new CallMemoryEffect(reads.ToImmutable(), writes.ToImmutable(), true);
    }

    private static bool TryTarget(MachineOperation operation, out ulong target)
    {
        target = 0;
        if (!operation.Attributes.TryGetValue("target", out var text))
        {
            return false;
        }

        var normalized = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? text[2..]
            : text;
        return ulong.TryParse(
            normalized,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out target);
    }
}
