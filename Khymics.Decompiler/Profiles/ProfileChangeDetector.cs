namespace Khymics.Decompiler.Profiles;

public static class ProfileChangeDetector
{
    public static SourceProfileBundle Apply(
        SourceProfileBundle current,
        SourceProfileBundle? previous,
        SourceProfileBundle? next)
    {
        var currentFeatures = Features(current);
        var previousFeatures = previous is null
            ? new Dictionary<string, FeatureValue>(StringComparer.Ordinal)
            : Features(previous);
        var nextFeatures = next is null ? null : Features(next);

        var introduced = currentFeatures
            .Where(pair => !previousFeatures.ContainsKey(pair.Key))
            .Select(pair => new ProfileFeatureChange(
                pair.Value.Layer,
                pair.Value.Feature,
                new(previous?.UnityVersion, current.UnityVersion)))
            .OrderBy(item => item.Layer, StringComparer.Ordinal)
            .ThenBy(item => item.Feature, StringComparer.Ordinal)
            .ToList();

        List<ProfileFeatureChange> removed = nextFeatures is null
            ? []
            : currentFeatures
                .Where(pair => !nextFeatures.ContainsKey(pair.Key))
                .Select(pair => new ProfileFeatureChange(
                    pair.Value.Layer,
                    pair.Value.Feature,
                    new(current.UnityVersion, next!.UnityVersion)))
                .OrderBy(item => item.Layer, StringComparer.Ordinal)
                .ThenBy(item => item.Feature, StringComparer.Ordinal)
                .ToList();

        var changes = new AdjacentChangeProfile(
            previous?.UnityVersion,
            next?.UnityVersion,
            introduced,
            removed);
        return SourceProfileJson.WithContentHash(current with { Changes = changes });
    }

    private static Dictionary<string, FeatureValue> Features(
        SourceProfileBundle bundle)
    {
        var result = new Dictionary<string, FeatureValue>(StringComparer.Ordinal);
        AddStructs(result, "layout", bundle.Layout.Structs);
        AddStructs(result, "registration", bundle.Registration.Structs);

        foreach (var field in bundle.Metadata.HeaderFields)
        {
            Add(result, "metadata",
                $"header/{field.Ordinal}/{field.Name}:{FieldShape(field)}");
        }

        foreach (var section in bundle.Metadata.Sections)
        {
            Add(result, "metadata",
                $"section/{section.Name}:{section.OffsetField}:{section.LengthField}:{section.LengthKind}");
        }

        Add(result, "helper", $"epoch/{bundle.Helper.CodegenEpoch}");
        foreach (var path in bundle.Helper.HeaderPaths)
        {
            Add(result, "helper", $"header/{path}");
        }

        foreach (var helper in bundle.Helper.Helpers)
        {
            Add(result, "helper",
                $"{helper.Kind}/{helper.Name}:{helper.Declaration}:" +
                $"inline={helper.IsInline}:noreturn={helper.IsNoReturn}");
        }

        foreach (var implementation in bundle.Helper.VmImplementations)
        {
            Add(result, "helper",
                $"vm/{implementation.Name}@{implementation.SourcePath}:" +
                string.Join(",", implementation.Effects));
        }

        return result;
    }

    private static void AddStructs(
        IDictionary<string, FeatureValue> target,
        string layer,
        IEnumerable<CppStructProfile> structs)
    {
        foreach (var item in structs)
        {
            foreach (var field in item.Fields)
            {
                Add(target, layer,
                    $"struct/{item.Name}/{field.Ordinal}/{field.Name}:{FieldShape(field)}");
            }
        }
    }

    private static string FieldShape(CppFieldProfile field) =>
        $"{field.Type}{field.ArrayExtent}" +
        (field.BitWidth is null ? string.Empty : $":{field.BitWidth}");

    private static void Add(
        IDictionary<string, FeatureValue> target,
        string layer,
        string feature)
    {
        var key = $"{layer}\0{feature}";
        target[key] = new(layer, feature);
    }

    private sealed record FeatureValue(string Layer, string Feature);
}
