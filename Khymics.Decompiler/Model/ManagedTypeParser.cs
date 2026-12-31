using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Model;

public static class ManagedTypeParser
{
    public static TypeConstraint Parse(
        string? name,
        EvidenceSet? evidence = null,
        Func<string, string, string?>? assemblyResolver = null)
    {
        var source = evidence ?? EvidenceSet.Empty;
        if (string.IsNullOrWhiteSpace(name))
        {
            return new TypeConstraint.Unknown(source);
        }

        var normalized = StripLeadingQualifiers(name.Trim());
        if (normalized.Length == 0)
        {
            return new TypeConstraint.Unknown(source);
        }

        return normalized switch
        {
            "void" or "System.Void" => new TypeConstraint.ManagedValue(
                new TypeKey(ResolveCoreLib(assemblyResolver, "System", "Void"), "System", "Void"),
                source),
            "bool" or "System.Boolean" => Integer(1, Signedness.Unsigned, source),
            "int8_t" or "sbyte" or "System.SByte" => Integer(8, Signedness.Signed, source),
            "uint8_t" or "byte" or "System.Byte" => Integer(8, Signedness.Unsigned, source),
            "int16_t" or "short" or "System.Int16" => Integer(16, Signedness.Signed, source),
            "uint16_t" or "ushort" or "System.UInt16" => Integer(16, Signedness.Unsigned, source),
            "char" or "Il2CppChar" or "System.Char" => Integer(16, Signedness.Unsigned, source, isCharacter: true),
            "int32_t" or "int" or "System.Int32" => Integer(32, Signedness.Signed, source),
            "uint32_t" or "uint" or "System.UInt32" => Integer(32, Signedness.Unsigned, source),
            "int64_t" or "long" or "System.Int64" => Integer(64, Signedness.Signed, source),
            "uint64_t" or "ulong" or "System.UInt64" => Integer(64, Signedness.Unsigned, source),
            "float" or "System.Single" => new TypeConstraint.Float(32, source),
            "double" or "System.Double" => new TypeConstraint.Float(64, source),
            "intptr_t" or "System.IntPtr" => new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, source),
            "uintptr_t" or "System.UIntPtr" => new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, source),
            "System_String_o*" or "string" or "System.String" =>
                new TypeConstraint.ManagedReference(
                    new TypeKey(ResolveCoreLib(assemblyResolver, "System", "String"), "System", "String"),
                    source),
            "Il2CppObject*" or "object" or "System.Object" =>
                new TypeConstraint.ManagedReference(
                    new TypeKey(ResolveCoreLib(assemblyResolver, "System", "Object"), "System", "Object"),
                    source),
            _ => ParseNamed(normalized, source, assemblyResolver)
        };
    }

    public static TypeKey ParseTypeKey(
        string name,
        string? assembly = null,
        Func<string, string, string?>? assemblyResolver = null)
    {
        var cleaned = Clean(StripLeadingQualifiers(name));
        var split = LastTopLevelDot(cleaned);
        var ns = split < 0 ? string.Empty : cleaned[..split];
        var typeName = split < 0 ? cleaned : cleaned[(split + 1)..];
        var resolvedAssembly = assembly ?? assemblyResolver?.Invoke(ns, typeName);
        if (string.IsNullOrEmpty(resolvedAssembly))
        {
            resolvedAssembly = IsSystemNamespace(ns) ? "System.Private.CoreLib" : string.Empty;
        }

        return new TypeKey(resolvedAssembly, ns, typeName);
    }

    private static TypeConstraint ParseNamed(
        string name,
        EvidenceSet evidence,
        Func<string, string, string?>? assemblyResolver)
    {
        var byRef = name.EndsWith('&');
        var pointer = name.EndsWith('*');
        if (byRef)
        {
            var cleaned = Clean(name);
            return new TypeConstraint.ManagedByRef(ParseTypeKey(cleaned, assembly: null, assemblyResolver), evidence);
        }

        if (pointer)
        {
            var inner = StripLeadingQualifiers(name[..^1].TrimEnd());
            // IL2CPP C++ 托管对象指针以 `_o*` / `_array*` 结尾（如 `UnityEngine_Transform_o*`、`System_Int32_array*`），
            // 在托管语义中表示引用类型；其余 C/C# 原生指针（如 `void*`、`byte*`、`int*`、`double**`、`MyStruct*`）
            // 保留为 NativePointer(pointee)，不再错误伪装成 ManagedReference。
            var isIl2CppObjectPointer = inner.EndsWith("_o", StringComparison.Ordinal)
                || inner.EndsWith("_array", StringComparison.Ordinal);
            if (!isIl2CppObjectPointer)
            {
                if (inner is "void" or "System.Void")
                {
                    return new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
                }

                var pointee = Parse(inner, evidence, assemblyResolver);
                return new TypeConstraint.NativePointer(pointee, MemoryRegion.UnknownHeap, evidence);
            }

            var cleanedPointer = Clean(name);
            return new TypeConstraint.ManagedReference(ParseTypeKey(cleanedPointer, assembly: null, assemblyResolver), evidence);
        }

        var key = ParseTypeKey(Clean(name), assembly: null, assemblyResolver);
        return new TypeConstraint.ManagedReference(key, evidence);
    }

    private static string ResolveCoreLib(
        Func<string, string, string?>? assemblyResolver,
        string ns,
        string typeName)
    {
        var resolved = assemblyResolver?.Invoke(ns, typeName);
        return string.IsNullOrEmpty(resolved) ? "System.Private.CoreLib" : resolved;
    }

    private static bool IsSystemNamespace(string ns) =>
        ns == "System" || ns.StartsWith("System.", StringComparison.Ordinal);

    private static string StripLeadingQualifiers(string name)
    {
        var span = name.AsSpan().Trim();
        while (true)
        {
            var stripped = false;
            foreach (var qualifier in LeadingQualifiers)
            {
                if (span.StartsWith(qualifier, StringComparison.Ordinal)
                    && span.Length > qualifier.Length
                    && char.IsWhiteSpace(span[qualifier.Length]))
                {
                    span = span[qualifier.Length..].TrimStart();
                    stripped = true;
                    break;
                }
            }

            if (!stripped)
            {
                return span.ToString();
            }
        }
    }

    private static readonly string[] LeadingQualifiers = ["const", "volatile", "struct", "class"];

    private static int LastTopLevelDot(string name)
    {
        var angleDepth = 0;
        var squareDepth = 0;
        for (var i = name.Length - 1; i >= 0; i--)
        {
            switch (name[i])
            {
                case '>':
                    angleDepth++;
                    break;
                case '<':
                    if (angleDepth > 0)
                    {
                        angleDepth--;
                    }

                    break;
                case ']':
                    squareDepth++;
                    break;
                case '[':
                    if (squareDepth > 0)
                    {
                        squareDepth--;
                    }

                    break;
                case '.' when angleDepth == 0 && squareDepth == 0:
                    return i;
            }
        }

        return -1;
    }

    private static string Clean(string name)
    {
        var trimmed = name.Trim().TrimEnd('*', '&').TrimEnd();
        var isIl2CppMangled = false;
        if (trimmed.EndsWith("_o", StringComparison.Ordinal))
        {
            trimmed = trimmed[..^2];
            isIl2CppMangled = true;
        }
        else if (trimmed.EndsWith("_array", StringComparison.Ordinal))
        {
            trimmed = trimmed[..^6];
            isIl2CppMangled = true;
        }

        // 仅对无点号的 IL2CPP C++ 修饰名（如 UnityEngine_Transform_o）将 '_' 转为 '.'，
        // 绝不用全串 Replace("_o", "") 误毁含 "_o" 的标识符（如 my_object_o -> mybject），也不破坏已是点分 C# 名里的用户下划线。
        return isIl2CppMangled && !trimmed.Contains('.', StringComparison.Ordinal)
            ? trimmed.Replace('_', '.')
            : trimmed;
    }

    private static TypeConstraint.Integer Integer(
        int width,
        Signedness signedness,
        EvidenceSet evidence,
        bool isCharacter = false) =>
        new(width, signedness, evidence, isCharacter);
}
