using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters : IStateMachineAttributeLookup
{
    /// <inheritdoc />
    public bool TryGetStateMachine(
        MethodKey hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType)
    {
        kind = default;
        stateMachineType = default;
        if (CustomAttributes is null)
        {
            return false;
        }

        foreach (var definition in MethodDefinitionsFor(hostMethod))
        {
            if (definition.Token is not { } methodToken)
            {
                continue;
            }

            if (!CustomAttributes.TryGetStateMachineType(
                    definition.DeclaringTypeIndex,
                    methodToken,
                    out var attrName,
                    out var typeIndex))
            {
                continue;
            }

            var resolved = ResolveType(typeIndex);
            var key = resolved switch
            {
                TypeConstraint.ManagedValue { Type: { } val } => val,
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
                _ => (TypeKey?)null
            };
            if (key is not { } machineKey || string.IsNullOrEmpty(machineKey.Name))
            {
                continue;
            }

            kind = attrName switch
            {
                "AsyncStateMachineAttribute" => StateMachineAttributeKind.Async,
                "IteratorStateMachineAttribute" => StateMachineAttributeKind.Iterator,
                "AsyncIteratorStateMachineAttribute" => StateMachineAttributeKind.AsyncIterator,
                _ => default
            };
            if (kind == default)
            {
                continue;
            }

            stateMachineType = machineKey;
            return true;
        }

        return false;
    }
}
