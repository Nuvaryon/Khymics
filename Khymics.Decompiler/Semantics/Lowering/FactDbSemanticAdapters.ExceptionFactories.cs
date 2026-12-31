using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters
{
    internal bool CanConstructExceptionWithMessage(TypeKey owner, TypeKey context, out EvidenceSet proof)
    {
        proof = EvidenceSet.Empty;
        if (ConstructorOwners(owner) is not [var definition]
            || UniqueConstructorToken(definition, 1) is not { } token
            || !TypeChain(owner).Any(t => t.FullName == "System.Exception" && TypeKey.SameAssemblyOrCoreLib(t.Assembly, owner.Assembly))
            || ConstructorParameterTypes(owner, 1) is not { IsDefaultOrEmpty: false } parameters
            || parameters is not [TypeConstraint.ManagedReference { Type.FullName: "System.String" }]
            || !CanCallUniqueConstructorDirectly(owner, 1, context))
            return false;

        // A one-string constructor may take a parameter name or file name instead of a message.
        for (var i = definition.Methods.Start; i < definition.Methods.End; i++)
        {
            if (_facts.Methods.TryGetValue(i, out var ctor) && ctor.CanRewrite
                && ctor.Value.Token == token && !ctor.Value.ParameterNames.IsDefaultOrEmpty
                && ctor.Value.ParameterNames is ["message"])
            {
                proof = ctor.Evidence;
                return true;
            }
        }
        return false;
    }
}
