using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Type and method slots in one IL2CPP generic instantiation.</summary>
internal static class GenericSlotFacts
{
    // Structured keys already carry the complete vector. Printed nested types
    // can distribute it over Outer<A>.Inner<B> or put it all on Inner<A,B>.
    internal static MethodKey Context(MethodKey caller, Func<TypeKey, TypeKey>? resolvePrinted = null) =>
        TryContext(caller, out var context, resolvePrinted) ? context :
            caller with { GenericArguments = [], DeclaringType = caller.DeclaringType with { GenericArguments = [] } };

    internal static bool TryJoin(ImmutableArray<TypeKey> structured, ImmutableArray<TypeKey> supplied,
        out ImmutableArray<TypeKey> result, Func<TypeKey, TypeKey>? resolve = null)
    {
        result = structured;
        if (supplied.IsDefaultOrEmpty) return true;
        if (!structured.IsDefaultOrEmpty && structured.Length != supplied.Length) return false;
        if (structured.IsDefaultOrEmpty && resolve is null)
        {
            result = supplied;
            return true;
        }
        var merged = ImmutableArray.CreateBuilder<TypeKey>(supplied.Length);
        for (var i = 0; i < supplied.Length; i++)
        {
            var key = resolve?.Invoke(supplied[i]) ?? supplied[i];
            if (!structured.IsDefaultOrEmpty)
            {
                if (BoxingFacts.Reconcile(structured[i], key) is not { } agreed) return false;
                key = agreed;
            }
            merged.Add(key);
        }
        result = merged.MoveToImmutable();
        return true;
    }

    internal static bool TryContext(MethodKey caller, out MethodKey context,
        Func<TypeKey, TypeKey>? resolvePrinted = null)
    {
        context = default;
        var owner = caller.DeclaringType;
        if (owner.Namespace?.Contains('<') == true || owner.Name.Contains('<'))
        {
            var arguments = ImmutableArray.CreateBuilder<TypeKey>();
            string Read(string text)
            {
                if (!text.Contains('<')) return text;
                var segments = CSharpTypeRenderer.SplitTopLevelSegments(text);
                for (var i = 0; i < segments.Count; ++i)
                {
                    var key = new TypeKey(owner.Assembly, string.Empty, segments[i]);
                    if (!PrintedGenericTypeKeys.TryParse(key, out var parsed)) continue;
                    segments[i] = parsed.Name;
                    arguments.AddRange(parsed.Arguments);
                }
                return string.Join(".", segments);
            }

            var ns = Read(owner.Namespace ?? string.Empty);
            var name = Read(owner.Name);
            if (arguments.Count > 0)
            {
                if (!TryJoin(owner.Arguments, arguments.ToImmutable(), out var joined, resolvePrinted)) return false;
                owner = new TypeKey(owner.Assembly, ns, name, joined);
            }
        }
        var printed = CSharpTypeRenderer.ParsePrintedMethodArguments(caller.Name, string.Empty, out var definition);
        if (!TryJoin(caller.Arguments, printed, out var methodArguments, resolvePrinted)
            || caller.GenericArity > 0 && !methodArguments.IsEmpty && caller.GenericArity != methodArguments.Length
            || printed.IsEmpty && caller.Name.EndsWith('>') && PrintedGenericTypeKeys.HasPrintedArguments(caller.Name))
            return false;
        context = caller with { Name = definition, DeclaringType = owner, GenericArguments = methodArguments };
        return true;
    }

    internal static ImmutableArray<TypeKey> Arguments(MethodKey context, GenericParameterOwnerKind owner) =>
        owner switch
        {
            GenericParameterOwnerKind.EnclosingType => context.DeclaringType.Arguments,
            GenericParameterOwnerKind.EnclosingMethod => context.Arguments,
            _ => []
        };

    // A physical instantiation determines layout. The declaration is a separate
    // view of the same joined evidence. An explicit closed argument (even object)
    // is authoritative. In a body name each erased slot is independent of the
    // concrete slots around it, just as in MetadataCache::GetSharedInst.
    internal static bool TryBodyContext(MethodKey source, ImmutableArray<TypeKey> classLayout,
        ImmutableArray<TypeKey> methodLayout, Func<TypeKey, TypeKey> resolvePrinted,
        out MethodKey physical, out MethodKey declaration)
    {
        physical = declaration = default;
        var effectiveClassLayout = classLayout;
        var effectiveMethodLayout = methodLayout;
        if (TryContext(source, out var printedOnly, resolvePrinted))
        {
            if (!source.DeclaringType.IsConstructed && !effectiveClassLayout.IsDefaultOrEmpty
                && printedOnly.DeclaringType.Arguments.Length == effectiveClassLayout.Length)
            {
                effectiveClassLayout = ProjectErasedBodySlots(effectiveClassLayout, printedOnly.DeclaringType.Arguments);
            }

            if (!source.IsConstructed && !effectiveMethodLayout.IsDefaultOrEmpty
                && printedOnly.Arguments.Length == effectiveMethodLayout.Length)
            {
                effectiveMethodLayout = ProjectErasedBodySlots(effectiveMethodLayout, printedOnly.Arguments);
            }
        }

        if (!TryJoin(source.DeclaringType.Arguments, effectiveClassLayout, out var classes)
            || !TryJoin(source.Arguments, effectiveMethodLayout, out var methods)
            || !TryContext(source with
                {
                    DeclaringType = source.DeclaringType with { GenericArguments = classes },
                    GenericArguments = methods
                }, out physical, resolvePrinted))
            return false;

        var owner = physical.DeclaringType;
        if (!source.DeclaringType.IsConstructed)
            owner = owner with { GenericArguments = OpenSlots(owner.Arguments, "T") };
        declaration = physical with
        {
            DeclaringType = owner,
            GenericArguments = source.IsConstructed ? physical.Arguments
                : OpenSlots(physical.Arguments, owner.Arity == 0 ? "T" : "TM")
        };
        return true;
    }

    internal static bool IsSharedPlaceholder(TypeKey argument) =>
        SharedStorageFacts.Marker(argument) || SharedGenericPlaceholders.IsPlaceholderArgument(argument);

    private static ImmutableArray<TypeKey> ProjectErasedBodySlots(
        ImmutableArray<TypeKey> layout,
        ImmutableArray<TypeKey> printed)
    {
        ImmutableArray<TypeKey>.Builder? adjusted = null;
        for (var i = 0; i < layout.Length; i++)
        {
            if (!IsSharedPlaceholder(printed[i])) continue;
            if (BoxingFacts.Reconcile(layout[i], printed[i]) is not null) continue;
            adjusted ??= layout.ToBuilder();
            adjusted[i] = printed[i];
        }

        return adjusted?.MoveToImmutable() ?? layout;
    }

    private static ImmutableArray<TypeKey> OpenSlots(ImmutableArray<TypeKey> arguments, string prefix)
    {
        ImmutableArray<TypeKey>.Builder? result = null;
        for (int i = 0; i < arguments.Length; i++)
        {
            if (!IsSharedPlaceholder(arguments[i])) continue;
            result ??= arguments.ToBuilder();
            result[i] = new TypeKey(string.Empty, string.Empty, i == 0 ? prefix : $"{prefix}{i}");
        }
        return result?.MoveToImmutable() ?? arguments;
    }

    // Without a declaration only the positional keys generated by the IR can
    // identify a slot. A method-only generic uses T, a dual generic uses TM.
    internal static ScopedGenericParameter? Positional(MethodKey context, TypeKey key)
    {
        if (FactDbSemanticAdapters.PositionalMethodTypeParameter(key) is { } method)
            return new(GenericParameterOwnerKind.EnclosingMethod, method, key.Name);
        if (FactDbSemanticAdapters.PositionalTypeParameter(key) is not { } position) return null;
        return new(context.DeclaringType.Arity == 0
            ? GenericParameterOwnerKind.EnclosingMethod : GenericParameterOwnerKind.EnclosingType, position, key.Name);
    }
}
