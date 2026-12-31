using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters : IOperatorDeclarationLookup, IMethodDeclarationLookup
{
    /// <inheritdoc cref="IMethodDeclarationLookup.DeclaresMethod"/>
    public bool DeclaresMethod(TypeKey owner, string name, bool isStatic, IReadOnlyList<TypeConstraint?> parameters)
    {
        var normalizedOwner = PrintedGenericTypeKeys.Normalize(owner);
        var type = MatchUniqueType(normalizedOwner)
            ?? (LooksGeneric(normalizedOwner) ? TryParsePrintedGenericDefinition(normalizedOwner) : null);
        if (type is null)
        {
            return false;
        }

        var methodContext = normalizedOwner.IsConstructed ? new MethodKey(normalizedOwner, name) : (MethodKey?)null;
        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != name
                || (method.Value.IsStatic == true) != isStatic
                || (method.Value.ParameterTypeIndices.IsDefault ? 0 : method.Value.ParameterTypeIndices.Length) != parameters.Count)
            {
                continue;
            }

            var matches = true;
            for (var slot = 0; slot < parameters.Count && matches; slot++)
            {
                var paramIndex = method.Value.ParameterTypeIndices[slot];
                var declared = methodContext is { } ctx
                    && _facts.TypeModels.TryGetValue(paramIndex, out var pModel)
                    ? SubstitutedType(paramIndex, pModel, ctx, method.Evidence, parametersInScope: true) ?? ResolveType(paramIndex)
                    : ResolveType(paramIndex);
                if (_facts.TypeModels.TryGetValue(paramIndex, out var pm) && pm.Value.Kind != 0x10 && pm.Value.ByRef)
                {
                    declared = WrapByRef(declared, pm.Value.Attributes, declared.Evidence);
                }

                matches = MatchesParameterConstraint(parameters[slot], declared, type);
            }

            if (matches)
            {
                return true;
            }
        }

        return false;
    }

    private static bool MatchesParameterConstraint(TypeConstraint? expected, TypeConstraint declared, TypeDefinition ownerDefinition) =>
        expected switch
        {
            null => IsType(declared, ownerDefinition),
            TypeConstraint.Float { Width: var width } =>
                declared is TypeConstraint.Float { Width: var declaredWidth } && declaredWidth == width,
            TypeConstraint.Integer { Width: var width } =>
                declared is TypeConstraint.Integer { Width: var declaredWidth } && declaredWidth == width
                || width == 1 && declared is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } },
            TypeConstraint.Enum { Type: var expectedEnum } =>
                declared switch
                {
                    TypeConstraint.Enum { Type: var actualEnum } => SameOperatorTypeKey(actualEnum, expectedEnum),
                    TypeConstraint.ManagedValue { Type: var actualMv } => SameOperatorTypeKey(actualMv, expectedEnum),
                    _ => false
                },
            TypeConstraint.ManagedValue { Type: var expectedVal } =>
                declared switch
                {
                    TypeConstraint.ManagedValue { Type: var actualVal } => SameOperatorTypeKey(actualVal, expectedVal),
                    TypeConstraint.Enum { Type: var actualEnum } => SameOperatorTypeKey(actualEnum, expectedVal),
                    _ => false
                },
            TypeConstraint.ManagedReference { Type: var expectedRef } =>
                declared is TypeConstraint.ManagedReference { Type: var actualRef }
                && (expectedRef is null || actualRef is { } ar && SameOperatorTypeKey(ar, expectedRef.Value)),
            TypeConstraint.ManagedByRef { Type: var expectedByRef } =>
                declared is TypeConstraint.ManagedByRef { Type: var actualByRef }
                && (expectedByRef is null || actualByRef is { } ab && SameOperatorTypeKey(ab, expectedByRef.Value)),
            _ => false
        };

    private static bool SameOperatorTypeKey(TypeKey left, TypeKey right)
    {
        var a = PrintedGenericTypeKeys.Normalize(left);
        var b = PrintedGenericTypeKeys.Normalize(right);
        if (!TypeKey.SameDefinition(a, b))
        {
            return false;
        }

        if (a.Arguments.Length != b.Arguments.Length)
        {
            return a.Arguments.IsDefaultOrEmpty || b.Arguments.IsDefaultOrEmpty;
        }

        for (var i = 0; i < a.Arguments.Length; i++)
        {
            if (!SameOperatorTypeKey(a.Arguments[i], b.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    /// <inheritdoc cref="IOperatorDeclarationLookup.DeclaresOperator"/>
    public bool DeclaresOperator(TypeKey owner, string name, IReadOnlyList<TypeConstraint.Float?> operands)
    {
        var normalizedOwner = PrintedGenericTypeKeys.Normalize(owner);
        var type = MatchUniqueType(normalizedOwner)
            ?? (LooksGeneric(normalizedOwner) ? TryParsePrintedGenericDefinition(normalizedOwner) : null);
        if (type is null)
        {
            return false;
        }

        var methodContext = normalizedOwner.IsConstructed ? new MethodKey(normalizedOwner, name) : (MethodKey?)null;
        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != name
                || method.Value.IsStatic != true
                || method.Value.ParameterTypeIndices.IsDefault
                || method.Value.ParameterTypeIndices.Length != operands.Count
                || method.Value.ReturnTypeIndex is not { } returned)
            {
                continue;
            }

            var returnType = methodContext is { } rCtx && _facts.TypeModels.TryGetValue(returned, out var rModel)
                ? SubstitutedType(returned, rModel, rCtx, method.Evidence, parametersInScope: true) ?? ResolveType(returned)
                : ResolveType(returned);
            if (returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } })
            {
                continue;
            }

            var matches = true;
            for (var slot = 0; slot < operands.Count && matches; slot++)
            {
                var paramIndex = method.Value.ParameterTypeIndices[slot];
                var declared = methodContext is { } ctx && _facts.TypeModels.TryGetValue(paramIndex, out var pModel)
                    ? SubstitutedType(paramIndex, pModel, ctx, method.Evidence, parametersInScope: true) ?? ResolveType(paramIndex)
                    : ResolveType(paramIndex);
                matches = operands[slot] is { } scalar
                    ? declared is TypeConstraint.Float { Width: var width } && width == scalar.Width
                    : IsType(declared, type);
            }

            if (matches)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsType(TypeConstraint type, TypeDefinition definition) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && (key.Name == definition.Name && key.Namespace == definition.Namespace
            || TypeKey.SameDefinition(key, new TypeKey(definition.AssemblyName, definition.Namespace, definition.Name)));
}
