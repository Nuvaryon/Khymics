using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>One argument contract for value uses, address escapes and ABI lifting.</summary>
internal sealed class SharedArgumentFacts(IStaticFieldLookup layout, SharedStorageFacts storage)
{
    // A conflict invalidates the type proof, but never erases a possible write.
    private readonly record struct Contract(ImmutableArray<TypeConstraint> Parameters,
        ImmutableArray<TypeConstraint> WriteCandidates);

    private readonly Dictionary<SemanticExpression, Contract> _cache =
        new(ReferenceEqualityComparer.Instance);

    internal ImmutableArray<TypeConstraint> Parameters(SemanticExpression expression) => Resolve(expression).Parameters;

    internal bool TryReceiver(SemanticExpression.Call call, TypeKey receiver, out ImmutableArray<TypeConstraint> parameters)
    {
        parameters = default;
        if (call.Method is not { } method || !storage.ValidContext
            || !GenericSlotFacts.TryContext(method, out var context)
            || !GenericSlotFacts.TryContext(method with { DeclaringType = receiver }, out var actual)
            || !storage.AcceptsInstantiation(context.DeclaringType, actual.DeclaringType)) return false;
        var specialized = method with { DeclaringType = receiver };
        if ((layout as IMethodReturnTypeLookup)?.MethodIsStatic(specialized) == true) return false;
        var count = call.Arguments.IsDefault ? 0 : call.Arguments.Length;
        var declared = Signature(specialized, count);
        if (count == 0)
            return call.ParameterTypes.IsDefaultOrEmpty && declared is not { IsDefaultOrEmpty: false };
        parameters = Bind(specialized, count, call.ParameterTypes, declared).Parameters;
        return !parameters.IsDefaultOrEmpty;
    }

    internal ImmutableArray<TypeConstraint> WriteCandidates(SemanticExpression expression) => Resolve(expression).WriteCandidates;

    private Contract Resolve(SemanticExpression expression)
    {
        if (_cache.TryGetValue(expression, out var cached)) return cached;
        return _cache[expression] = expression switch
        {
            SemanticExpression.Call { Arguments.Length: > 0 } call => ResolveCall(call),
            SemanticExpression.NewObject { Arguments.Length: > 0 } created => Construction(created),
            _ => default
        };
    }

    private TypeKey? ResolveSpecializedReceiverOwner(TypeKey receiverType, TypeKey targetDeclaringType)
    {
        if (receiverType.IsConstructed && TypeKey.SameDefinition(targetDeclaringType, receiverType))
            return receiverType;
        if ((layout as IMethodReturnTypeLookup)?.ClosedSupertype(receiverType, targetDeclaringType) is { IsConstructed: true } closed)
            return closed;
        if (layout is IInstanceFieldLookup fields)
        {
            var current = receiverType;
            for (var depth = 0; depth < 16 && fields.DirectBaseType(current) is { } parent; depth++)
            {
                if (parent.IsConstructed && TypeKey.SameDefinition(targetDeclaringType, parent))
                    return parent;
                current = parent;
            }
        }
        return null;
    }

    private Contract ResolveCall(SemanticExpression.Call call)
    {
        if (call.Method is not { } method)
            return new(default, call.ParameterTypes);
        if (call.Receiver is { } receiver
            && ManagedArrayType.KeyOf(receiver.Type) is { } receiverType
            && (receiverType.IsConstructed || receiverType.Arity > 0)
            && !ManagedArrayType.IsArray(receiverType)
            && (FullySharedGenericAbi.IsFullySharedGenericType(method.DeclaringType)
                || !method.DeclaringType.IsConstructed && method.DeclaringType.Arity > 0)
            && ResolveSpecializedReceiverOwner(receiverType, method.DeclaringType) is { } specializedOwner
            && specializedOwner != method.DeclaringType
            && TryReceiver(call, specializedOwner, out var specialized))
            return new(specialized, specialized);
        return Bind(method, call.Arguments.Length, call.ParameterTypes, Signature(method, call.Arguments.Length));
    }

    private ImmutableArray<TypeConstraint>? Signature(MethodKey key, int count)
    {
        var lookup = layout as IMethodReturnTypeLookup;
        var signature = lookup?.MethodParameterTypesInScope(key) ?? lookup?.MethodParameterTypes(key);
        // Only an unqualified constructor can be disambiguated by arity.
        return signature ?? (key is { Name: ".ctor", Token: null } && layout is IConstructorSignatureLookup ctor
            ? ctor.ConstructorParameterTypes(key.DeclaringType, count) : null);
    }

    private Contract Construction(SemanticExpression.NewObject created)
    {
        var count = created.Arguments.Length;
        var attached = created.ParameterTypes;
        var aligned = attached.IsDefaultOrEmpty || attached.Length == count;
        // Member stores have no positional relationship to any constructor.
        if (!created.Members.IsDefaultOrEmpty)
            return new(aligned && created.Members.Length == count && created.CollectionItems.IsDefaultOrEmpty
                ? attached : default, attached);

        var ctor = layout as IConstructorSignatureLookup;
        var constructor = new MethodKey(created.ObjectType, ".ctor");
        if (created.CollectionItems.IsDefaultOrEmpty)
            return Bind(constructor, count, attached, ctor?.ConstructorParameterTypes(created.ObjectType, count));

        var prefix = count;
        foreach (var item in created.CollectionItems)
        {
            if (item.Arity <= 0 || item.Arity > prefix) return new(default, attached);
            prefix -= item.Arity;
        }
        var result = ImmutableArray.CreateBuilder<TypeConstraint>(count);
        var valid = aligned;
        if (prefix > 0) Append(constructor, prefix, ctor?.ConstructorParameterTypes(created.ObjectType, prefix));
        foreach (var item in created.CollectionItems)
            Append(item.Method, item.Arity, item.Method is { } method ? Signature(method, item.Arity) : null);
        var all = result.MoveToImmutable();
        return new(valid ? all : default, all);

        void Append(MethodKey? target, int length, ImmutableArray<TypeConstraint>? declared)
        {
            var offset = result.Count;
            var supplied = !attached.IsDefault && offset + length <= attached.Length
                ? attached.Slice(offset, length) : default;
            var segment = target is { } key ? Bind(key, length, supplied, declared) : new Contract(default, supplied);
            valid &= !segment.Parameters.IsDefaultOrEmpty;
            if (!segment.WriteCandidates.IsDefaultOrEmpty) result.AddRange(segment.WriteCandidates);
            while (result.Count < offset + length)
                result.Add(!attached.IsDefault && result.Count < attached.Length ? attached[result.Count]
                    : new TypeConstraint.Unknown(created.Evidence));
        }
    }

    private Contract Bind(MethodKey target, int count, ImmutableArray<TypeConstraint> attached,
        ImmutableArray<TypeConstraint>? declared)
    {
        var merged = Merge(target, count, attached, declared);
        if (!merged.IsDefaultOrEmpty) return new(merged, merged);
        if (declared is not { IsDefault: false } metadata || metadata.Length != count)
            return new(default, attached);
        if (attached.IsDefaultOrEmpty) return new(default, metadata);

        ImmutableArray<TypeConstraint>.Builder? writes = null;
        for (var i = 0; i < Math.Min(count, attached.Length); ++i)
            if (attached[i] is TypeConstraint.ManagedByRef && metadata[i] is not TypeConstraint.ManagedByRef)
                (writes ??= metadata.ToBuilder())[i] = attached[i];
        return new(default, writes?.MoveToImmutable() ?? metadata);
    }

    private ImmutableArray<TypeConstraint> Merge(MethodKey target, int count, ImmutableArray<TypeConstraint> attached,
        ImmutableArray<TypeConstraint>? declared)
    {
        if (!storage.ValidContext || !GenericSlotFacts.TryContext(target, out var context)
            || !attached.IsDefaultOrEmpty && attached.Length != count) return default;
        if (declared is not { IsDefault: false } metadata) return attached;
        if (metadata.Length != count) return default;
        if (attached.IsDefaultOrEmpty) return metadata;
        ImmutableArray<TypeConstraint>.Builder? merged = null;
        for (var i = 0; i < count; i++)
        {
            var current = attached[i];
            var bound = metadata[i];
            if (bound is TypeConstraint.Unknown) continue;
            if (current is TypeConstraint.Unknown
                || current is TypeConstraint.ManagedReference { Type: { } erased }
                    && bound is TypeConstraint.ManagedReference { Type: { } instantiated }
                    && SharedStorageFacts.OpenDefinitionOf(erased, instantiated)
                || storage.BindsParameter(target, context, count, i, current, bound))
                (merged ??= attached.ToBuilder())[i] = bound;
            else if (!Compatible(current, bound))
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHARED_VALUES") == "1")
                    Console.Error.WriteLine($"[shared-signature] {Describe(context.DeclaringType)}::{context.Name} argument {i}/{count}: {DescribeParameter(current)} vs {DescribeParameter(bound)}");
                return default;
            }
        }
        return merged?.MoveToImmutable() ?? attached;
    }

    internal static string DescribeParameter(TypeConstraint value) => ManagedArrayType.KeyOf(value) is { } key
        ? value.GetType().Name + " " + Describe(key) : value.ToString()!;

    private static string Describe(TypeKey key) => key.IsConstructed
        ? $"{key.Definition}<{string.Join(", ", key.Arguments.Select(Describe))}>" : key.ToString();

    private bool Compatible(TypeConstraint left, TypeConstraint right) => (left, right) switch
    {
        (TypeConstraint.ManagedByRef { Type: { } a } x, TypeConstraint.ManagedByRef { Type: { } b } y) =>
            x.Direction == y.Direction && x.ErasedReference == y.ErasedReference && CompatibleKey(a, b),
        (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => CompatibleKey(a.Type, b.Type),
        (TypeConstraint.ManagedReference { Type: { } a }, TypeConstraint.ManagedReference { Type: { } b }) =>
            CompatibleKey(a, b),
        _ => TypeConstraintShape.Same(left, right)
    };

    private bool CompatibleKey(TypeKey current, TypeKey bound) =>
        storage.Same(current, bound)
        || FullySharedGenericAbi.IsFullySharedGenericType(bound)
            && !FullySharedGenericAbi.IsFullySharedGenericType(current)
            && storage.AcceptsInstantiation(bound, current);
}
