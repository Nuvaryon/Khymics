using System.Reflection;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters
{
    internal sealed record RuntimeDelegateSignature(
        TypeDefinition Owner, MethodDefinition Member, MethodDefinition Invoke, uint BeginToken, uint EndToken);

    // A delegate declaration synthesizes all four members. One matching
    // BeginInvoke or EndInvoke in isolation is not enough to justify it.
    internal RuntimeDelegateSignature? RuntimeDelegate(MethodKey key)
    {
        if (key.Name is not ("BeginInvoke" or "EndInvoke") || key.Token is null
            || key.IsConstructed || key.GenericArity != 0 || key.DeclaringType.Arity != 0
            || _abiDescriptor.Abi.Architecture != TargetArchitecture.Arm64
            || MatchUniqueType(key.DeclaringType) is not { ParentTypeIndex: int parent, Methods.Count: 4 } owner
            || !_facts.Types.TryGetValue(owner.Index, out var type) || !type.CanRewrite
            || !_facts.Types.TryGetValue(parent, out var baseType) || !baseType.CanRewrite
            || baseType.Value is not { Namespace: "System", Name: "MulticastDelegate" }
            || !TypeKey.IsCoreLibAssembly(baseType.Value.AssemblyName)
            || TypeKeyFor(owner.Index) != key.DeclaringType)
            return null;

        var tokens = new HashSet<uint>();
        var members = new Dictionary<string, MethodDefinition>(StringComparer.Ordinal);
        for (var i = owner.Methods.Start; i < owner.Methods.End; i++)
        {
            if (!_facts.Methods.TryGetValue(i, out var entry) || !entry.CanRewrite
                || entry.Value is not { Token: > 0 and uint token, IsStatic: false, GenericArity: 0,
                    ImplementationFlags: ushort flags, ReturnTypeIndex: int result } method
                || method.Index != i || method.DeclaringTypeIndex != owner.Index
                || (MethodImplAttributes)flags != MethodImplAttributes.Runtime
                || !tokens.Add(token) || !members.TryAdd(method.Name, method)
                || method.Parameters.Count != method.ParameterTypeIndices.AsSpan().Length
                || !Known(result) || method.Parameters.Count > 0 && !method.ParameterTypeIndices.All(Known))
                return null;
        }
        if (!members.TryGetValue(".ctor", out var ctor)
            || !members.TryGetValue("Invoke", out var invoke)
            || !members.TryGetValue("BeginInvoke", out var begin)
            || !members.TryGetValue("EndInvoke", out var end)
            || members[key.Name].Token != key.Token
            || invoke.ParameterNames.AsSpan().Length != invoke.Parameters.Count
            || !Valid(ctor) || !Valid(begin) || !Valid(end))
            return null;

        if (invoke.Parameters.Count == 0)
            invoke = invoke with { ParameterNames = [], ParameterTypeIndices = [] };
        return new(owner, members[key.Name], invoke, begin.Token!.Value, end.Token!.Value);

        bool Valid(MethodDefinition member) => ((IRuntimeDelegateLookup)this).IsRuntimeDelegateMethod(
            new MethodKey(key.DeclaringType, member.Name, member.Token));
        bool Known(int index) => _facts.TypeModels.TryGetValue(index, out var typeFact)
            && typeFact.CanRewrite && !typeFact.Value.ByRef
            && TypeFromIndex(index) is not (TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.ManagedByRef);
    }

    internal TypeDefinition? RuntimeDelegateParent(int index) =>
        _facts.Types.TryGetValue(index, out var type) && type.CanRewrite ? type.Value : null;
}
