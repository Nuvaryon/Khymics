using System.Reflection;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Emit;

/// <summary>Resolve an explicit implementation by identity, even when its name has been rewritten.</summary>
internal sealed record ExplicitInterfaceBinding(
    int InterfaceTypeIndex,
    Il2CppTypeNode Interface,
    MetadataMethodMember Declaration,
    int? PairedMethod,
    int? PairedDeclaration,
    string MemberName)
{
    private const MethodAttributes Implementation =
        MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot;

    internal static bool IsCandidate(MetadataMethodMember method) =>
        method.Slot != ushort.MaxValue
        && ((MethodAttributes)method.Flags & (Implementation | MethodAttributes.MemberAccessMask
            | MethodAttributes.Static | MethodAttributes.Abstract)) == Implementation;

    // Direct calls to a struct implementation must keep the receiver by reference.
    // Within a private nested type a public member is still confined to the host.
    internal bool CanImplementDirectly(MetadataMemberModel model, MetadataTypeMembers owner, MetadataMethodMember method)
    {
        if (!owner.IsValueType || (owner.Flags & (uint)TypeAttributes.VisibilityMask) != (uint)TypeAttributes.NestedPrivate
            || !model.DeclaringTypes.ContainsKey(owner.Index)
            || MemberName != method.Name || Declaration.Name != method.Name || method.Name.Contains('.')
            || method.GenericContainerIndex >= 0 || (method.Flags & (int)MethodAttributes.SpecialName) != 0)
            return false;

        foreach (var other in model.Methods.AsSpan(owner.Methods.Start, owner.Methods.Count))
            if (other.Index != method.Index && other.Name == method.Name && other.ParameterCount == method.ParameterCount)
                return false;
        return true;
    }

    internal static ExplicitInterfaceBinding? Resolve(
        MetadataMemberModel model, Func<int, Il2CppTypeNode?> decode, MetadataMethodMember method)
    {
        var binding = ResolveSlot(model, decode, method);
        if (binding?.PairedMethod is not { } other)
        {
            return binding;
        }

        // Both accessors must belong to the same declaration on the same constructed interface.
        return (uint)other < (uint)model.Methods.Length
            && ResolveSlot(model, decode, model.Methods[other]) is { } partner
            && partner.InterfaceTypeIndex == binding.InterfaceTypeIndex
            && partner.Declaration.Index == binding.PairedDeclaration
            && partner.PairedDeclaration == binding.Declaration.Index
            && partner.PairedMethod == method.Index
            ? binding : null;
    }

    private static ExplicitInterfaceBinding? ResolveSlot(
        MetadataMemberModel model, Func<int, Il2CppTypeNode?> decode, MetadataMethodMember method)
    {
        if (!IsCandidate(method) || model.TypeAt(method.DeclaringTypeIndex) is not { } owner
            || (owner.Flags & (uint)TypeAttributes.Interface) != 0
            || !Valid(owner.Methods, model.Methods.Length) || method.Index < owner.Methods.Start || method.Index >= owner.Methods.End
            || !Valid(owner.InterfaceOffsets, model.InterfaceOffsetPairs.Length)
            || !Valid(owner.VTableMethods, model.VTableMethodTokens.Length)
            || !Valid(owner.Interfaces, model.InterfaceTypeIndices.Length)
            || method.Slot >= owner.VTableMethods.Count)
        {
            return null;
        }

        var encoded = model.VTableMethodTokens[owner.VTableMethods.Start + method.Slot];
        if (RgctxBinder.DecodedConstrainedMethod(unchecked((int)encoded), model.Version)
            is not (MetadataUsageKind.Method, var target) || target != method.Index)
        {
            return null;
        }

        ExplicitInterfaceBinding? result = null;
        foreach (var pair in model.InterfaceOffsetPairs.AsSpan(owner.InterfaceOffsets.Start, owner.InterfaceOffsets.Count))
        {
            if (pair.Offset < 0
                || !model.InterfaceTypeIndices.AsSpan(owner.Interfaces.Start, owner.Interfaces.Count).Contains(pair.InterfaceTypeIndex)
                || decode(pair.InterfaceTypeIndex) is not { TypeDefinitionIndex: { } definition } node
                || model.TypeAt(definition) is not { } iface
                || (iface.Flags & (uint)TypeAttributes.Interface) == 0
                || !Valid(iface.Methods, model.Methods.Length)
                || Arity(iface.GenericContainerIndex) != node.Arguments.Length)
            {
                continue;
            }

            foreach (var contract in model.Methods.AsSpan(iface.Methods.Start, iface.Methods.Count))
            {
                var flags = (MethodAttributes)contract.Flags;
                if (contract.Slot == ushort.MaxValue || (flags & (MethodAttributes.Virtual | MethodAttributes.Static)) != MethodAttributes.Virtual
                    || (flags & MethodAttributes.MemberAccessMask) != MethodAttributes.Public
                    || contract.DeclaringTypeIndex != definition || pair.Offset >= owner.VTableMethods.Count - contract.Slot)
                {
                    continue;
                }

                var slot = pair.Offset + contract.Slot;
                if (slot != method.Slot)
                {
                    // One body can implement several interfaces. A single explicit declaration cannot represent them.
                    var token = model.VTableMethodTokens[owner.VTableMethods.Start + slot];
                    if (RgctxBinder.DecodedConstrainedMethod(unchecked((int)token), model.Version)
                        is (MetadataUsageKind.Method, var index) && index == method.Index)
                    {
                        return null;
                    }

                    continue;
                }

                if (result is not null || contract.ParameterCount != method.ParameterCount || Arity(method.GenericContainerIndex) < 0
                    || Arity(contract.GenericContainerIndex) != Arity(method.GenericContainerIndex)
                    || !Matches(method.ReturnTypeIndex, contract.ReturnTypeIndex, node)
                    || !ParametersMatch(contract, node))
                {
                    return null;
                }

                var accessor = Accessor(model, iface, contract);
                var implementation = Accessor(model, owner, method);
                if (accessor.Prefix != implementation.Prefix || accessor.Ambiguous || implementation.Ambiguous
                    || accessor.Partner.HasValue != implementation.Partner.HasValue)
                {
                    return null;
                }

                result = new(pair.InterfaceTypeIndex, node, contract, implementation.Partner, accessor.Partner,
                    accessor.Name ?? contract.Name);
            }
        }

        return result;

        int Arity(int container) => container == -1 ? 0
            : (uint)container < (uint)model.GenericContainers.Length ? model.GenericContainers[container].TypeArgumentCount : -1;

        bool ParametersMatch(MetadataMethodMember contract, Il2CppTypeNode node)
        {
            if (method.ParameterCount == 0)
            {
                return true;
            }

            if (!Valid(new(method.ParameterStart, method.ParameterCount), model.Parameters.Length)
                || !Valid(new(contract.ParameterStart, contract.ParameterCount), model.Parameters.Length))
            {
                return false;
            }

            for (var i = 0; i < method.ParameterCount; i++)
            {
                if (!Matches(model.Parameters[method.ParameterStart + i].TypeIndex,
                    model.Parameters[contract.ParameterStart + i].TypeIndex, node))
                {
                    return false;
                }
            }

            return true;
        }

        bool Matches(int actual, int expected, Il2CppTypeNode node) =>
            decode(actual) is { } left && decode(expected) is { } right
            && left.ByRef == right.ByRef && (!left.ByRef || ((left.Attributes ^ right.Attributes) & 3) == 0)
            && MethodSignatureIndex.SameNodeSubstituted(model, left, right, node.Arguments);
    }

    private static bool Valid(DefinitionRange range, int length) =>
        range.Start >= 0 && range.Count >= 0 && range.Start <= length - range.Count;

    private static (string? Prefix, string? Name, int? Partner, bool Ambiguous) Accessor(
        MetadataMemberModel model, MetadataTypeMembers owner, MetadataMethodMember method)
    {
        var slot = method.Index - owner.Methods.Start;
        (string? Prefix, string? Name, int? Partner, bool Ambiguous) found = default;
        if (Valid(owner.Properties, model.Properties.Length))
        {
            foreach (var item in model.Properties.AsSpan(owner.Properties.Start, owner.Properties.Count))
            {
                Match(item.Get, item.Set, "get_", item.Name);
                Match(item.Set, item.Get, "set_", item.Name);
            }
        }

        if (Valid(owner.Events, model.Events.Length))
        {
            foreach (var item in model.Events.AsSpan(owner.Events.Start, owner.Events.Count))
            {
                Match(item.Add, item.Remove, "add_", item.Name);
                Match(item.Remove, item.Add, "remove_", item.Name);
            }
        }

        return found;

        void Match(int offset, int partner, string prefix, string name)
        {
            if (offset == slot)
            {
                found = (prefix, name, partner >= 0 ? owner.Methods.Start + partner : null,
                    found.Prefix is not null || partner >= owner.Methods.Count);
            }
        }
    }
}
