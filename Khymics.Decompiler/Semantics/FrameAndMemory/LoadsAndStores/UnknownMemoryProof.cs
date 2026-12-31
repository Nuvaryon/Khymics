using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// A small, machine-readable proof attached to a recovered memory access.
///
/// Unknown loads/stores used to lose the information that made a field recovery
/// safe at the point where the intrinsic was lowered.  Keep that information in
/// the evidence stream: the pointer origin, effective displacement, metadata
/// field width, access width and a conservative lifetime class.  This is
/// deliberately proof-only; it never invents a field when metadata is absent.
/// The same evidence is useful to residual-audit and to the local analyst, while
/// remaining valid for Unity 2020 through 6000 (all values come from the active
/// metadata lookup and the IR expression shape).
/// </summary>
internal static class UnknownMemoryProof
{
    public static EvidenceSet ForField(
        EvidenceSet evidence,
        SemanticExpression pointer,
        TypeKey owner,
        long offset,
        TypeConstraint fieldType,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        int accessWidth = 0,
        string? fieldName = null,
        int pointerSize = 8)
    {
        var fieldWidth = FieldWidth(fieldType, lookup, context, pointerSize);
        var widthState = accessWidth > 0 && fieldWidth is > 0
            ? accessWidth == fieldWidth.Value ? "exact" : "partial"
            : "unknown";
        var layoutState = fieldWidth is > 0 ? "metadata" : "type-only";
        var origin = PointerOrigin(pointer);
        var lifetime = Lifetime(pointer);
        var note = string.Create(
            CultureInfo.InvariantCulture,
            $"pointer={origin};owner={owner};field={fieldName ?? "?"};offset={offset};access_width={accessWidth};"
            + $"field_width={fieldWidth?.ToString(CultureInfo.InvariantCulture) ?? "?"};"
            + $"width={widthState};layout={layoutState};lifetime={lifetime.Label}");
        return evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Derived,
            lifetime.Proven
                && fieldWidth is > 0
                && (accessWidth <= 0 || widthState == "exact")
                ? EvidenceConfidence.Fact
                : EvidenceConfidence.Candidate,
            "memory.access-proof",
            note));
    }

    private static string PointerOrigin(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter parameter => $"parameter[{parameter.Index}]",
        SemanticExpression.Local local => $"local[{local.Id}]",
        SemanticExpression.Field field => field.IsStatic ? "static-field" : "field",
        SemanticExpression.ArrayElement => "array-element",
        SemanticExpression.NewObject => "new-object",
        SemanticExpression.NewArray => "new-array",
        SemanticExpression.Call => "call-result",
        SemanticExpression.RuntimeIntrinsic intrinsic => "intrinsic:" + intrinsic.Name,
        SemanticExpression.Binary => "address-arithmetic",
        SemanticExpression.Unary => "address-conversion",
        SemanticExpression.Constant { Value: null or 0 or 0L or 0UL } => "null",
        SemanticExpression.Unknown => "unknown",
        _ => "expression"
    };

    private static (string Label, bool Proven) Lifetime(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter => ("entry-live", true),
        SemanticExpression.Local => ("flow-local", false),
        SemanticExpression.Field or SemanticExpression.ArrayElement => ("owner-live", true),
        SemanticExpression.NewObject or SemanticExpression.NewArray => ("temporary-live", true),
        SemanticExpression.Call => ("call-result-live", true),
        SemanticExpression.RuntimeIntrinsic => ("runtime-derived", false),
        SemanticExpression.Constant => ("constant", true),
        _ => ("unproven", false)
    };

    private static int? FieldWidth(
        TypeConstraint type,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        int pointerSize = 8) => type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context),
            TypeConstraint.ManagedReference
                or TypeConstraint.ManagedByRef
                or TypeConstraint.NativePointer => pointerSize == 4 ? 4 : 8,
            TypeConstraint.Float { Width: > 0 } real => (real.Width + 7) / 8,
            TypeConstraint.Integer { Width: > 0 } integer => (integer.Width + 7) / 8,
            TypeConstraint.Enum { Underlying.Width: > 0 } enumeration =>
                (enumeration.Underlying.Width + 7) / 8,
            _ => null
        };
}
