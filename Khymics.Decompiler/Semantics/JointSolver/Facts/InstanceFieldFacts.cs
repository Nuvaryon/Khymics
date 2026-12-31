using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static class InstanceFieldFacts
{
    // Always substitute the declaration. Substituting the previous result again can
    // capture a method parameter whose name happens to match a type parameter.
    internal static SemanticExpression.Field Bind(SemanticExpression.Field field, IInstanceFieldLookup? fields, TypeKey context)
    {
        if (fields is null || field.IsStatic) return field;
        var owner = field.Receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } key } => key,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } key } => key,
            _ => (TypeKey?)null
        };
        if (owner is not { } instance || !TypeKey.SameDefinition(field.Key.DeclaringType, instance)
            || fields.FindInstanceFieldByName(instance, field.Key.Name, context) is not { } binding
            || !FieldKey.SameDefinition(binding.Key, field.Key)
            || binding.Type is TypeConstraint.Unknown || TypeConstraintShape.Same(binding.Type, field.Type))
            return field;

        return field with { Type = binding.Type };
    }
}
