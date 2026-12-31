using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Identity of storage in one generic body. An ABI marker carries no ordinal.</summary>
internal sealed class SharedStorageFacts(MethodKey method, IStaticFieldLookup layout)
{
    private readonly Dictionary<TypeKey, ScopedGenericParameter?> _parameters = [];
    private MethodKey? _context;
    private bool _resolved;
    private MethodKey? Context
    {
        get
        {
            if (!_resolved)
            {
                if (GenericSlotFacts.TryContext(method, out var context)) _context = context;
                _resolved = true;
            }
            return _context;
        }
    }

    internal bool ValidContext => Context is not null;

    internal static bool Marker(TypeKey key) =>
        !key.IsConstructed && key.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName
            or FullySharedGenericAbi.AnyTypedefName or FullySharedGenericAbi.StructTypedefName;

    // A signature position binds its own declared slot even if multiple
    // parameters share one ABI marker. Array wrappers are part of that proof.
    internal static bool TryBindArrayDeclaration(TypeKey abi, TypeKey declared, out bool compatible)
    {
        compatible = false;
        if (!ManagedArrayType.IsArray(abi) || abi.IsConstructed) return false;
        var match = true;
        while (ManagedArrayType.RankOf(abi.Name) is var rank and > 0)
        {
            var length = rank + 1;
            abi = abi with { Name = abi.Name[..^length] };
            match &= ManagedArrayType.RankOf(declared.Name) == rank;
            if (match) declared = declared with { Name = declared.Name[..^length] };
        }
        if (!Marker(abi) && SharedGenericPlaceholders.EnumUnderlying(abi) is null) return false;
        compatible = match && FactDbSemanticAdapters.IsBareTypeParameter(declared);
        return true;
    }

    // An enum marker carries its storage width only. The declared VAR/MVAR
    // records the identity even when multiple slots share that width.
    internal static bool BindsEnumDeclaration(TypeConstraint abi, TypeConstraint declared) =>
        declared is TypeConstraint.ManagedReference { Type: { } slot }
        && (FactDbSemanticAdapters.PositionalTypeParameter(slot) is not null
            || FactDbSemanticAdapters.PositionalMethodTypeParameter(slot) is not null)
        && abi is TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.ManagedReference
        && ManagedArrayType.KeyOf(abi) is { } marker
        && SharedGenericPlaceholders.EnumUnderlying(marker) is var (width, sign)
        && (abi is not TypeConstraint.Enum { Underlying: var integer }
            || integer.Width == width && !integer.IsNativeInteger
                && (integer.Signedness == Signedness.Unknown || integer.Signedness == sign));

    internal bool Shared(TypeKey key) => ValidContext && (Marker(key) || Slot(key) is not null);

    internal bool BindsParameter(MethodKey target, MethodKey context, int count, int index,
        TypeConstraint abi, TypeConstraint bound)
    {
        if (abi is TypeConstraint.ManagedByRef { Type: { } abiTarget } abiRef
            && bound is TypeConstraint.ManagedByRef { Type: { } boundTarget } boundRef)
        {
            if (abiRef.Direction != boundRef.Direction || abiRef.ErasedReference != boundRef.ErasedReference)
                return false;
            abi = abiRef.ErasedReference
                ? new TypeConstraint.ManagedReference(abiTarget, abiRef.Evidence)
                : new TypeConstraint.ManagedValue(abiTarget, abiRef.Evidence);
            bound = boundRef.ErasedReference
                ? new TypeConstraint.ManagedReference(boundTarget, boundRef.Evidence)
                : new TypeConstraint.ManagedValue(boundTarget, boundRef.Evidence);
        }

        if (bound is TypeConstraint.ManagedReference { Type: { } array } && ManagedArrayType.IsArray(array)
            && abi is TypeConstraint.ManagedReference { Type: { } wrapper })
            return TryBindArrayDeclaration(wrapper, array, out var compatible) && compatible;

        // A marker has no ordinal. A declared VAR/MVAR establishes which
        // instantiation argument to check, including its nested arguments.
        if (abi is not TypeConstraint.ManagedValue value || !Marker(value.Type)
            || layout is not IParameterSlotLookup slots
            || slots.ParameterSlot(target, count, index) is not { } slot
            || !TryGetEffectiveContextArgument(context, slot, out var argument)) return false;
        return bound switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } =>
                (!Kind(value.Type) && ManagedArrayType.IsArray(reference)
                    || AcceptsSlot(value.Type, reference)
                    || AcceptsConcreteForMarker(value.Type, reference))
                && (Marker(argument) && Marker(reference)
                    ? Kind(argument) == Kind(reference)
                    : Same(argument, reference)),
            TypeConstraint.ManagedValue { Type: var aggregate } =>
                (SharedAggregate(aggregate)
                    || AcceptsSlot(value.Type, aggregate)
                    || AcceptsConcreteForMarker(value.Type, aggregate))
                && (Marker(argument) && Marker(aggregate)
                    ? Kind(argument) == Kind(aggregate)
                    : Same(argument, aggregate)),
            _ => false
        };
    }

    private bool ContainsSlot(TypeKey key) => key.IsConstructed
        ? key.Arguments.Any(ContainsSlot) : Slot(key) is not null;

    private bool SharedAggregate(TypeKey key) => key.IsConstructed && ContainsSlot(key)
        && (layout as IInstanceFieldLookup)?.IsValueType(key, method.DeclaringType) != false;

    private bool AcceptsSlot(TypeKey marker, TypeKey actual) => Slot(actual) is { } slot
        && (!Kind(marker) || slot.HasValueTypeConstraint || Context is { } context
            && TryGetEffectiveContextArgument(context, slot, out var effArg) && Kind(effArg));

    private bool InScopeTypeParameter(TypeKey key, out ScopedGenericParameter scoped)
    {
        scoped = default;
        if (!FactDbSemanticAdapters.IsBareTypeParameter(key) || Context is not { } context) return false;
        var resolved = (layout as IGenericConstraintLookup)?.ResolveScopedParameter(key, method)
            ?? GenericSlotFacts.Positional(context, key);
        if (resolved is not { } found) return false;
        if (!TryGetEffectiveContextArgument(context, found, out _)) return false;
        scoped = found;
        return true;
    }

    private bool AcceptsConcreteForMarker(TypeKey marker, TypeKey actual)
    {
        actual = PrintedGenericTypeKeys.Normalize(actual);
        if (actual is { Namespace: "System", Name: "Void" }) return false;
        if (Marker(actual)) return !Kind(marker) || Kind(actual);
        if (FactDbSemanticAdapters.IsBareTypeParameter(actual))
        {
            return InScopeTypeParameter(actual, out var scoped)
                && (!Kind(marker)
                    || scoped.HasValueTypeConstraint
                    || Context is { } ctx && TryGetEffectiveContextArgument(ctx, scoped, out var ctxArg) && Kind(ctxArg));
        }

        if (Kind(marker))
        {
            if (ManagedArrayType.IsArray(actual)
                || (layout as IInstanceFieldLookup)?.IsValueType(actual, method.DeclaringType) != true)
                return false;
        }

        if (!actual.IsConstructed && ManagedArrayType.IsArray(actual))
        {
            var element = actual;
            while (ManagedArrayType.RankOf(element.Name) is var rank and > 0)
                element = element with { Name = element.Name[..^(rank + 1)] };
            return !FactDbSemanticAdapters.IsBareTypeParameter(element) || InScopeTypeParameter(element, out _);
        }

        var anyMarker = new TypeKey("", "", FullySharedGenericAbi.AnyTypeName);
        foreach (var arg in actual.Arguments)
            if (!AcceptsInstantiation(anyMarker, arg)) return false;
        return true;
    }

    private bool IsReferenceSharedParameter(TypeKey key) =>
        InScopeTypeParameter(key, out var scoped)
        && !scoped.HasValueTypeConstraint
        && Context is { } context
        && GenericSlotFacts.Arguments(context, scoped.OwnerKind) is var ctxArgs
        && (uint)scoped.Position < (uint)ctxArgs.Length
        && SharedGenericUseFolding.IsSystemObject(ctxArgs[scoped.Position]);

    internal bool AcceptsInstantiation(TypeKey declared, TypeKey actual)
    {
        declared = PrintedGenericTypeKeys.Normalize(declared);
        actual = PrintedGenericTypeKeys.Normalize(actual);
        if (Marker(declared))
            return AcceptsSlot(declared, actual) || SharedAggregate(actual) || AcceptsConcreteForMarker(declared, actual);
        if (SharedGenericUseFolding.IsSystemObject(declared) && IsReferenceSharedParameter(actual))
            return true;
        if (OpenDefinitionOf(declared, actual)) return true;
        if (!declared.IsConstructed) return Same(declared, actual);
        if (declared.Arguments.Length != actual.Arguments.Length
            || !TypeKey.SameDefinition(declared, actual)
            || !TypeKey.SameAssemblyOrCoreLib(declared.Assembly, actual.Assembly)) return false;
        for (var i = 0; i < declared.Arguments.Length; ++i)
            if (!AcceptsInstantiation(declared.Arguments[i], actual.Arguments[i])) return false;
        return true;
    }

    internal static bool OpenDefinitionOf(TypeKey declared, TypeKey actual) =>
        actual.IsConstructed && !declared.IsConstructed && declared.Arity == actual.Arguments.Length
        && !PrintedGenericTypeKeys.HasPrintedArguments(declared.Name)
        && TypeKey.SameDefinition(declared, actual)
        && TypeKey.SameAssemblyOrCoreLib(declared.Assembly, actual.Assembly);

    private bool IsOpenTypeParameterArgument(TypeKey effArg, ScopedGenericParameter slot, MethodKey context) =>
        FactDbSemanticAdapters.IsBareTypeParameter(effArg)
        && ((layout as IGenericConstraintLookup)?.ResolveScopedParameter(effArg, method) is { } resolved
                && SameSlot(resolved, slot)
            || GenericSlotFacts.Positional(context, effArg) is { } positional
                && SameSlot(positional, slot));

    private bool IsSharedContextArgument(TypeKey effArg, ScopedGenericParameter slot, MethodKey context) =>
        Marker(effArg)
        || layout.ClassStackSlotSizeDisplacement is > 0
            && !slot.HasReferenceTypeConstraint
            && IsOpenTypeParameterArgument(effArg, slot, context);

    private bool TryGetEffectiveContextArgument(MethodKey context, ScopedGenericParameter slot, out TypeKey argument)
    {
        argument = default;
        if (slot.Position < 0) return false;
        var arguments = GenericSlotFacts.Arguments(context, slot.OwnerKind);
        if ((uint)slot.Position < (uint)arguments.Length)
        {
            argument = arguments[slot.Position];
            return true;
        }

        if (arguments.IsEmpty && layout.ClassStackSlotSizeDisplacement is > 0)
        {
            var openArity = OpenOwnerArity(context, slot.OwnerKind);
            if (slot.Position < openArity)
            {
                if (slot.HasReferenceTypeConstraint)
                {
                    argument = new TypeKey("mscorlib.dll", "System", "Object");
                    return true;
                }

                if (!string.IsNullOrEmpty(slot.Name)
                    && FactDbSemanticAdapters.IsBareTypeParameter(new TypeKey(string.Empty, string.Empty, slot.Name)))
                {
                    argument = new TypeKey(string.Empty, string.Empty, slot.Name);
                    return true;
                }

                argument = new TypeKey(
                    string.Empty,
                    string.Empty,
                    slot.HasValueTypeConstraint ? FullySharedGenericAbi.StructTypeName : FullySharedGenericAbi.AnyTypeName);
                return true;
            }
        }

        return false;
    }

    private int OpenOwnerArity(MethodKey context, GenericParameterOwnerKind ownerKind) =>
        ownerKind switch
        {
            GenericParameterOwnerKind.EnclosingMethod => Math.Max(context.GenericArity, method.GenericArity),
            GenericParameterOwnerKind.EnclosingType => Math.Max(context.DeclaringType.Arity, method.DeclaringType.Arity),
            _ => 0
        };

    internal ScopedGenericParameter? Slot(TypeKey key)
    {
        if (!FactDbSemanticAdapters.IsBareTypeParameter(key) || Context is not { } context) return null;
        if (_parameters.TryGetValue(key, out var cached)) return cached;
        var scoped = (layout as IGenericConstraintLookup)?.ResolveScopedParameter(key, method)
            ?? GenericSlotFacts.Positional(context, key);
        ScopedGenericParameter? result = null;
        if (scoped is { HasReferenceTypeConstraint: false } slot
            && TryGetEffectiveContextArgument(context, slot, out var effArg)
            && IsSharedContextArgument(effArg, slot, context)
            && (layout as IInstanceFieldLookup)?.LayoutVariesWithGenericParameter(key, method.DeclaringType) != false)
        {
            result = slot;
        }
        return _parameters[key] = result;
    }

    internal bool Same(TypeKey left, TypeKey right) => Same(left, right, this);

    internal static bool Same(TypeKey left, TypeKey right, SharedStorageFacts? scope)
    {
        left = PrintedGenericTypeKeys.Normalize(left);
        right = PrintedGenericTypeKeys.Normalize(right);
        if (Marker(left) || Marker(right))
        {
            // Only a unique compatible occurrence can supply the missing ordinal.
            var marker = Marker(left) ? left : right;
            if (scope is null || !scope.Unique(marker, out var sole)) return false;
            var other = Marker(left) ? right : left;
            return Marker(other) ? Kind(other) == Kind(marker)
                : scope.Slot(other) is { } resolved && SameSlot(sole, resolved);
        }
        if (left.IsConstructed || right.IsConstructed)
        {
            if (left.Arguments.Length != right.Arguments.Length || !TypeKey.SameAssemblyOrCoreLib(left.Assembly, right.Assembly)
                || !TypeKey.SameDefinition(left, right)) return false;
            for (var i = 0; i < left.Arguments.Length; i++)
            {
                var la = PrintedGenericTypeKeys.Normalize(left.Arguments[i]);
                var ra = PrintedGenericTypeKeys.Normalize(right.Arguments[i]);
                if (Same(la, ra, scope)) continue;
                if (scope is not null
                    && (Marker(la) && scope.AcceptsSlot(la, ra)
                        || Marker(ra) && scope.AcceptsSlot(ra, la)
                        || SharedGenericUseFolding.IsSystemObject(la) && (scope.IsReferenceSharedParameter(ra) || scope.Slot(ra) is not null)
                        || SharedGenericUseFolding.IsSystemObject(ra) && (scope.IsReferenceSharedParameter(la) || scope.Slot(la) is not null)))
                    continue;
                return false;
            }
            return true;
        }
        return left == right || left.Namespace == right.Namespace && left.Name == right.Name
            && TypeKey.SameAssemblyOrCoreLib(left.Assembly, right.Assembly)
            || scope is not null && scope.Slot(left) is { } a && scope.Slot(right) is { } b && SameSlot(a, b);
    }

    private static bool SameSlot(ScopedGenericParameter a, ScopedGenericParameter b) =>
        a.OwnerKind == b.OwnerKind && a.Position == b.Position;

    private static bool Kind(TypeKey marker) =>
        marker.Name is FullySharedGenericAbi.StructTypeName or FullySharedGenericAbi.StructTypedefName;

    private bool Unique(TypeKey marker, out ScopedGenericParameter sole)
    {
        sole = default;
        if (Context is not { } context) return false;
        var found = false;
        foreach (var owner in Owners)
        {
            var arguments = GenericSlotFacts.Arguments(context, owner);
            if (!arguments.IsEmpty)
            {
                for (var i = 0; i < arguments.Length; i++)
                {
                    var arg = arguments[i];
                    var candidateSlot = new ScopedGenericParameter(owner, i, arg.Name);
                    if (layout.ClassStackSlotSizeDisplacement is > 0
                        && IsOpenTypeParameterArgument(arg, candidateSlot, context))
                    {
                        var syntheticSlot = (layout as IGenericConstraintLookup)?.ResolveScopedParameter(arg, method)
                            ?? candidateSlot;
                        if (syntheticSlot.HasReferenceTypeConstraint) continue;
                        arg = new TypeKey(
                            string.Empty,
                            string.Empty,
                            syntheticSlot.HasValueTypeConstraint ? FullySharedGenericAbi.StructTypeName : FullySharedGenericAbi.AnyTypeName);
                    }

                    if (!Marker(arg) || Kind(arg) != Kind(marker)) continue;
                    if (found) return false;
                    sole = new(owner, i, marker.Name);
                    found = true;
                }
            }
            else if (layout.ClassStackSlotSizeDisplacement is > 0)
            {
                var arity = OpenOwnerArity(context, owner);
                for (var i = 0; i < arity; i++)
                {
                    var probeName = owner == GenericParameterOwnerKind.EnclosingMethod && OpenOwnerArity(context, GenericParameterOwnerKind.EnclosingType) > 0
                        ? (i == 0 ? "TM" : $"TM{i}")
                        : (i == 0 ? "T" : $"T{i}");
                    var probeSlot = (layout as IGenericConstraintLookup)?.ResolveScopedParameter(new TypeKey(string.Empty, string.Empty, probeName), method)
                        ?? new ScopedGenericParameter(owner, i, probeName);
                    if (probeSlot.HasReferenceTypeConstraint) continue;
                    var isStructSlot = probeSlot.HasValueTypeConstraint;
                    if (isStructSlot != Kind(marker)) continue;
                    if (found) return false;
                    sole = new(owner, i, marker.Name);
                    found = true;
                }
            }
        }
        return found;
    }

    private static readonly GenericParameterOwnerKind[] Owners =
        [GenericParameterOwnerKind.EnclosingType, GenericParameterOwnerKind.EnclosingMethod];
}
