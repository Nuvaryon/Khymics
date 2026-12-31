using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static class MetadataTypeConstraints
{
    public static bool Apply(
        SsaPassContext context,
        IReadOnlyDictionary<string, TypeConstraint> constraints)
    {
        ArgumentNullException.ThrowIfNull(context);
        ArgumentNullException.ThrowIfNull(constraints);
        var updates = new Dictionary<SsaValueId, TypeConstraint>();
        foreach (var value in context.Method.Values.Values)
        {
            if (!constraints.TryGetValue(value.Variable, out var constraint))
            {
                continue;
            }

            var merged = MergeHard(value.Type, constraint);
            updates[value.Id] = merged;
            if (merged is TypeConstraint.Conflict && value.Type is not TypeConstraint.Conflict)
            {
                context.Method.Diagnostics.Warn(
                    "TYPE002",
                    $"{value.Variable} 的 metadata 硬约束与数据流类型冲突。");
            }
        }

        return context.UpdateTypes(updates);
    }

    private static TypeConstraint MergeHard(
        TypeConstraint inferred,
        TypeConstraint hard) =>
        (inferred, hard) switch
        {
            (TypeConstraint.Unknown, _) => hard,
            (TypeConstraint.Conflict conflict, _) => conflict,
            (TypeConstraint.Integer a, TypeConstraint.Integer b) when a.Width == b.Width =>
                b with
                {
                    Signedness = b.Signedness == Signedness.Unknown
                        ? a.Signedness
                        : b.Signedness,
                    IsCharacter = b.IsCharacter
                        || (b.Width == 16 && b.Signedness == Signedness.Unknown && a.IsCharacter),
                    Evidence = a.Evidence.Union(b.Evidence)
                },
            (TypeConstraint.Float a, TypeConstraint.Float b) when a.Width == b.Width =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.NativePointer a, TypeConstraint.NativePointer b)
                when a.AddressSpace == b.AddressSpace && TypeConstraintShape.Same(a.Pointee, b.Pointee) =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.ManagedReference a, TypeConstraint.ManagedReference b)
                when Equals(a.Type, b.Type) =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.ManagedByRef a, TypeConstraint.ManagedByRef b)
                when Equals(a.Type, b.Type) && a.Direction == b.Direction && a.ErasedReference == b.ErasedReference =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b)
                when Equals(a.Type, b.Type) =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.Enum a, TypeConstraint.Enum b)
                when Equals(a.Type, b.Type) && a.Underlying.Width == b.Underlying.Width =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            (TypeConstraint.FunctionPointer a, TypeConstraint.FunctionPointer b)
                when TypeConstraintShape.Same(a, b) =>
                b with { Evidence = a.Evidence.Union(b.Evidence) },
            _ when TypeConstraintShape.Same(inferred, hard) => hard with { Evidence = inferred.Evidence.Union(hard.Evidence) },
            _ => new TypeConstraint.Conflict(
                inferred,
                hard,
                inferred.Evidence.Union(hard.Evidence))
        };
}
