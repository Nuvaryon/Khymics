using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters : IOperatorDeclarationLookup, IMethodDeclarationLookup
{
    /// <inheritdoc cref="IMethodDeclarationLookup.DeclaresMethod"/>
    public bool DeclaresMethod(TypeKey owner, string name, bool isStatic, IReadOnlyList<TypeConstraint?> parameters)
    {
        if (MatchUniqueType(owner) is not { } type)
        {
            return false;
        }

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
                var declared = ResolveType(method.Value.ParameterTypeIndices[slot]);
                matches = parameters[slot] switch
                {
                    null => IsType(declared, type),
                    TypeConstraint.Float { Width: var width } => declared is TypeConstraint.Float { Width: var declaredWidth } && declaredWidth == width,
                    TypeConstraint.Integer { Width: var width } => declared is TypeConstraint.Integer { Width: var declaredWidth } && declaredWidth == width,
                    TypeConstraint.ManagedValue { Type: var expected } => declared is TypeConstraint.ManagedValue { Type: var actual }
                        && actual.Name == expected.Name
                        && actual.Namespace == expected.Namespace,
                    _ => false
                };
            }

            if (matches)
            {
                return true;
            }
        }

        return false;
    }

    /// <inheritdoc cref="IOperatorDeclarationLookup.DeclaresOperator"/>
    public bool DeclaresOperator(TypeKey owner, string name, IReadOnlyList<TypeConstraint.Float?> operands)
    {
        if (MatchUniqueType(owner) is not { } type)
        {
            return false;
        }

        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != name
                || method.Value.IsStatic != true
                || method.Value.ParameterTypeIndices.IsDefault
                || method.Value.ParameterTypeIndices.Length != operands.Count
                || method.Value.ReturnTypeIndex is not { } returned
                || !IsType(ResolveType(returned), type))
            {
                continue;
            }

            var matches = true;
            for (var slot = 0; slot < operands.Count && matches; slot++)
            {
                var declared = ResolveType(method.Value.ParameterTypeIndices[slot]);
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
        && key.Name == definition.Name
        && key.Namespace == definition.Namespace;
}
