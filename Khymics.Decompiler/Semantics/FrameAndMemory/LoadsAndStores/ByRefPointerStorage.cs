using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// ManagedByRef uses a TypeKey for the stored value. Keep pointer indirection on the
/// key, as in the metadata generic layout, and restore the typed pointer on reads.
/// </summary>
internal static class ByRefPointerStorage
{
    public static TypeKey? KeyOf(TypeConstraint type)
    {
        if (type is not TypeConstraint.NativePointer pointer || !UnmanagedPointerTyping.IsTypedPointer(pointer))
        {
            return null;
        }

        var depth = 0;
        while (type is TypeConstraint.NativePointer level)
        {
            if (level.Pointee is null)
            {
                return null;
            }

            depth++;
            type = level.Pointee;
        }

        return ManagedArrayType.KeyOf(type) is { } element
            ? element with { Name = element.Name + new string('*', depth) }
            : null;
    }

    public static bool IsPointer(TypeKey key) => key.Name is [_, .., '*'];

    public static TypeConstraint.NativePointer? View(TypeKey key, EvidenceSet evidence, int pointerSize = 8)
    {
        if (!IsPointer(key))
        {
            return null;
        }

        var stem = key.Name.TrimEnd('*');
        var depth = key.Name.Length - stem.Length;
        if (stem.Length == 0)
        {
            return null;
        }

        var element = key with { Name = stem };
        var value = ByRefParameterAccessFolding.ScalarView(element, evidence, pointerSize)
            ?? new TypeConstraint.ManagedValue(element, evidence);
        while (depth-- > 0)
        {
            if (!UnmanagedPointerTyping.IsElement(value))
            {
                return null;
            }

            value = new TypeConstraint.NativePointer(value, MemoryRegion.UnknownHeap, evidence);
        }

        return value as TypeConstraint.NativePointer;
    }
}
