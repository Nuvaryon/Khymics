using System.Reflection;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Emit;

internal sealed partial class MethodSignatureIndex
{
    private readonly Dictionary<int, string?> _accessors = [];
    private readonly HashSet<string> _accessorNames = new(StringComparer.Ordinal);
    private readonly HashSet<string> _explicitNames = new(StringComparer.Ordinal);

    // Property and event method slots are relative to the declaring type's first method.
    // Keep method identity unchanged for signature, argument and receiver checks.
    private void IndexAccessors(MetadataTypeMembers type)
    {
        if (type.InterfaceOffsets.Count > 0 && !type.IsValueType && (type.Flags & TypeSealed) != 0)
        {
            for (var i = type.Methods.Start; i >= 0 && i < type.Methods.End && i < _model.Methods.Length; i++)
            {
                if (ExplicitInterfaceBinding.IsCandidate(_model.Methods[i]))
                {
                    _explicitNames.Add(_model.Methods[i].Name);
                }
            }
        }

        for (int i = type.Properties.Start; i >= 0 && i < type.Properties.End && i < _model.Properties.Length; ++i)
        {
            var property = _model.Properties[i];
            Register(property.Get, "get_", property.Name);
            Register(property.Set, "set_", property.Name);
        }

        for (int i = type.Events.Start; i >= 0 && i < type.Events.End && i < _model.Events.Length; ++i)
        {
            var item = _model.Events[i];
            if (Valid(item.Add) && Valid(item.Remove))
            {
                Register(item.Add, "add_", item.Name);
                Register(item.Remove, "remove_", item.Name);
            }
        }

        bool Valid(int slot) => slot >= 0 && slot < type.Methods.Count
            && (uint)(type.Methods.Start + slot) < (uint)_model.Methods.Length
            && _model.Methods[type.Methods.Start + slot].DeclaringTypeIndex == type.Index;

        void Register(int slot, string prefix, string name)
        {
            if (!Valid(slot) || string.IsNullOrEmpty(name) || name.Contains('.', StringComparison.Ordinal))
            {
                return;
            }

            var method = _model.Methods[type.Methods.Start + slot];
            if (method.Name.Contains('.', StringComparison.Ordinal))
            {
                // Explicit implementations require an interface-qualified receiver.
                return;
            }

            _accessorNames.Add(method.Name);
            if (!_accessors.TryAdd(method.Index, prefix + name))
            {
                _accessors[method.Index] = null;
            }
        }
    }

    public string? DeclaredAccessorName(MethodKey method, int parameterCount, bool isStatic)
    {
        if (!_accessorNames.Contains(method.Name) || method.GenericArity != 0 || method.IsConstructed)
        {
            return null;
        }

        return DeclaredMethod(method, parameterCount, isStatic) is { } found
            ? _accessors.GetValueOrDefault(found.Index) : null;
    }

    public MethodKey? ExplicitInterfaceMethod(MethodKey method, TypeKey receiver, int parameterCount)
    {
        // A derived class could reimplement the interface. Casting a mutable struct would operate on a copy.
        if (!_explicitNames.Contains(method.Name)
            || DeclaredMethod(method, parameterCount, false) is not { } found
            || TypeIndex(receiver) != found.DeclaringTypeIndex
            || !string.IsNullOrEmpty(receiver.Assembly)
                && _typeAssembly.TryGetValue(found.DeclaringTypeIndex, out var assembly)
                && !TypeKey.SameAssemblyOrCoreLib(assembly, receiver.Assembly)
            || method.DeclaringType.IsConstructed && !method.DeclaringType.Arguments.SequenceEqual(receiver.Arguments)
            || _model.TypeAt(found.DeclaringTypeIndex) is not { IsValueType: false } owner
            || (owner.Flags & TypeSealed) == 0
            || ExplicitInterfaceBinding.Resolve(_model, _decode, found) is not { } binding
            || Render(binding.Interface, ClassArguments(owner.Index, receiver), []) is not { } typeName)
        {
            return null;
        }

        var contract = binding.Declaration;
        var iface = ManagedTypeParser.ParseTypeKey(typeName, _typeAssembly.GetValueOrDefault(contract.DeclaringTypeIndex));
        return new(iface, contract.Name, contract.Token, method.GenericArity, method.Arguments);
    }

    private MetadataMethodMember? DeclaredMethod(MethodKey method, int parameterCount, bool isStatic)
    {
        if (TypeIndex(method.DeclaringType) is not { } host
            || !string.IsNullOrEmpty(method.DeclaringType.Assembly)
                && _typeAssembly.TryGetValue(host, out var assembly)
                && !TypeKey.SameAssemblyOrCoreLib(assembly, method.DeclaringType.Assembly))
        {
            return null;
        }

        MetadataMethodMember? found = null;
        var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        var range = _model.Types[host].Methods;
        // A generic explicit qualifier is part of the metadata name, not a method type argument.
        for (var i = range.Start; i >= 0 && i < range.End && i < _model.Methods.Length; i++)
        {
            var candidate = _model.Methods[i];
            if (candidate.DeclaringTypeIndex != host || candidate.Name != method.Name
                || candidate.ParameterCount != parameterCount || Arity(candidate) != arity
                || ((candidate.Flags & (int)MethodAttributes.Static) != 0) != isStatic
                || method.Token is > 0 && method.Token != candidate.Token)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = candidate;
        }

        return found;
    }
}
