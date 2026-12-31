using System.Collections.Immutable;
using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using static Khymics.Decompiler.Compatibility.LegacyJson;

namespace Khymics.Decompiler.Compatibility;

internal sealed class LegacyValueReader(
    TypeKey declaringType,
    IReadOnlyList<SemanticExpression.Parameter> parameters)
{
    private readonly Dictionary<(string Kind, int RawId), SemanticExpression.Local> _locals = [];
    private int _nextLocalId;

    public SemanticExpression Read(JsonElement value, ulong fallbackAddress)
    {
        var kind = RequiredString(value, "kind");
        var evidence = EvidenceAt(value, fallbackAddress, $"legacy.value.{kind}");
        var type = ManagedTypeParser.Parse(OptionalString(value, "type_name"), evidence);
        return kind switch
        {
            "const" => new SemanticExpression.Constant(
                value.TryGetProperty("const", out var number)
                    ? number.TryGetInt64(out var i64)
                        ? (object)i64
                        : number.TryGetUInt64(out var u64)
                            ? (object)u64
                            : (object)number.GetDouble()
                    : 0L,
                type,
                evidence),
            "fconst" => new SemanticExpression.Constant(
                value.TryGetProperty("float_const", out var number) ? number.GetDouble() : 0d,
                type,
                evidence),
            "null" => new SemanticExpression.Constant(null, type, evidence),
            "string_literal" => new SemanticExpression.Constant(
                OptionalString(value, "symbol") ?? string.Empty,
                ManagedTypeParser.Parse("System.String", evidence),
                evidence),
            "argument" => ReadArgument(value, type, evidence),
            "this" => new SemanticExpression.Parameter(
                -1,
                "this",
                new TypeConstraint.ManagedReference(declaringType, evidence),
                evidence),
            "binary" or "compare" => ReadBinary(value, type, evidence, fallbackAddress),
            "unary" => ReadUnary(value, type, evidence, fallbackAddress),
            "select" => Intrinsic(value, "Select", type, evidence, fallbackAddress, "condition", "lhs", "rhs"),
            "field" => ReadField(value, type, evidence, fallbackAddress, false),
            "global" => ReadGlobal(value, type, evidence, fallbackAddress),
            "element" => ReadElement(value, type, evidence, fallbackAddress),
            "array_length" => Intrinsic(value, "ArrayLength", type, evidence, fallbackAddress, "obj"),
            "new_object" or "struct_init" or "object_init" =>
                ReadNewObject(value, type, evidence, fallbackAddress),
            "new_array" => ReadNewArray(value, type, evidence, fallbackAddress),
            "call_result" => ReadLocal(value, type, evidence, "call", "call"),
            "phi" => ReadLocal(value, type, evidence, "phi", "phi"),
            "out_ref" => ReadLocal(value, type, evidence, $"out:{OptionalString(value, "op") ?? "ref"}", OptionalString(value, "op") ?? "ref"),
            "method_ref" => Intrinsic(value, "MethodRef", type, evidence, fallbackAddress),
            "return_buffer" => Intrinsic(value, "ReturnBuffer", type, evidence, fallbackAddress),
            "stack_slot" => Intrinsic(value, "StackSlot", type, evidence, fallbackAddress, "obj"),
            "thread_pointer" => Intrinsic(value, "ThreadPointer", type, evidence, fallbackAddress),
            "vector" => Intrinsic(value, OptionalString(value, "op") ?? "Vector", type, evidence, fallbackAddress, "lhs", "rhs", "operand"),
            "struct_lane" => Intrinsic(value, "StructLane", type, evidence, fallbackAddress, "obj"),
            "default_value" => Intrinsic(value, "Default", type, evidence, fallbackAddress),
            "unknown" => new SemanticExpression.Unknown(
                OptionalString(value, "reason") ?? "旧 IR 未提供原因",
                OptionalUInt64(value, "address") ?? fallbackAddress,
                type,
                evidence),
            _ => new SemanticExpression.Unknown(
                $"不支持的旧 IR 值种类：{kind}",
                fallbackAddress,
                type,
                evidence)
        };
    }

    private SemanticExpression ReadArgument(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        var index = OptionalInt32(value, "index") ?? 0;
        if (index >= 0 && index < parameters.Count)
        {
            return parameters[index];
        }

        return new SemanticExpression.Parameter(index, $"arg{index}", type, evidence);
    }

    private SemanticExpression ReadBinary(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address)
    {
        var rawOp = OptionalString(value, "op") ?? "?";
        var lhs = ReadChild(value, "lhs", address);
        var rhs = ReadChild(value, "rhs", address);
        if (rawOp is "ult" or "ule" or "ugt" or "uge" or "udiv" or "urem")
        {
            lhs = EnsureUnsignedOperand(lhs, evidence);
            rhs = EnsureUnsignedOperand(rhs, evidence);
        }

        return new SemanticExpression.Binary(
            Operator(rawOp),
            lhs,
            rhs,
            type,
            evidence);
    }

    private static SemanticExpression EnsureUnsignedOperand(SemanticExpression operand, EvidenceSet evidence) =>
        operand.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned } integer
            ? new SemanticExpression.Unary(
                "cast",
                operand,
                integer with { Signedness = Signedness.Unsigned },
                evidence)
            : operand;

    private SemanticExpression ReadUnary(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address) =>
        new SemanticExpression.Unary(
            Operator(OptionalString(value, "op") ?? "?"),
            ReadChild(value, "operand", address),
            type,
            evidence);

    private SemanticExpression ReadField(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address,
        bool isStatic)
    {
        var rawSymbol = OptionalString(value, "symbol")
            ?? $"field_0x{OptionalInt32(value, "offset") ?? 0:X}";
        var receiver = isStatic ? null : ReadOptionalChild(value, "obj", address);
        var (owner, name) = ResolveFieldOwnerAndName(value, rawSymbol, receiver, declaringType);
        return new SemanticExpression.Field(
            new FieldKey(owner, name),
            receiver,
            isStatic,
            type,
            evidence);
    }

    internal static (TypeKey Owner, string Name) ResolveFieldOwnerAndName(
        JsonElement node,
        string rawSymbol,
        SemanticExpression? receiver,
        TypeKey fallbackDeclaringType)
    {
        var name = rawSymbol;
        TypeKey? qualifiedOwner = null;
        var separator = rawSymbol.LastIndexOf("::", StringComparison.Ordinal);
        if (separator > 0)
        {
            qualifiedOwner = ManagedTypeParser.ParseTypeKey(rawSymbol[..separator], assembly: null);
            name = rawSymbol[(separator + 2)..];
        }

        var explicitOwner = OptionalString(node, "owner_type") ?? OptionalString(node, "declaring_type");
        if (!string.IsNullOrWhiteSpace(explicitOwner))
        {
            return (ManagedTypeParser.ParseTypeKey(explicitOwner, assembly: null), name);
        }

        if (qualifiedOwner is { } parsedQualified)
        {
            return (parsedQualified, name);
        }

        if (receiver is not null && TryExtractTypeKey(receiver.Type) is { } receiverType)
        {
            return (receiverType, name);
        }

        return (fallbackDeclaringType, name);
    }

    private static TypeKey? TryExtractTypeKey(TypeConstraint constraint) => constraint switch
    {
        TypeConstraint.ManagedReference reference => reference.Type,
        TypeConstraint.ManagedValue valueType => valueType.Type,
        TypeConstraint.ManagedByRef byRef => byRef.Type,
        TypeConstraint.NativePointer { Pointee: { } pointee } => TryExtractTypeKey(pointee),
        _ => null
    };

    private SemanticExpression ReadGlobal(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address)
    {
        if (value.TryGetProperty("offset", out _))
        {
            return ReadField(value, type, evidence, address, true);
        }

        var literalAddress = OptionalUInt64(value, "address") ?? 0;
        return new SemanticExpression.RuntimeIntrinsic(
            "ReadGlobal",
            [new SemanticExpression.Constant(literalAddress, ManagedTypeParser.Parse("ulong"), evidence)],
            type,
            evidence);
    }

    private SemanticExpression ReadElement(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address) =>
        new SemanticExpression.ArrayElement(
            ReadChild(value, "base", address),
            ReadChild(value, "index_value", address),
            type,
            evidence);

    private SemanticExpression ReadNewObject(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address)
    {
        var typeName = OptionalString(value, "type_name") ?? "System.Object";
        return new SemanticExpression.NewObject(
            ManagedTypeParser.ParseTypeKey(typeName, assembly: null),
            ReadArray(value, "arguments", address),
            type,
            evidence);
    }

    private SemanticExpression ReadNewArray(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address) =>
        new SemanticExpression.NewArray(
            ManagedTypeParser.ParseTypeKey(OptionalString(value, "type_name") ?? "System.Object", assembly: null),
            ReadChild(value, "index_value", address),
            type,
            evidence);

    private SemanticExpression ReadLocal(
        JsonElement value,
        TypeConstraint type,
        EvidenceSet evidence,
        string kindSpace,
        string prefix)
    {
        var rawId = kindSpace switch
        {
            "call" => OptionalInt32(value, "call_index") ?? OptionalInt32(value, "index") ?? 0,
            "phi" => OptionalInt32(value, "phi_slot") ?? OptionalInt32(value, "index") ?? 0,
            _ => OptionalInt32(value, "index") ?? OptionalInt32(value, "call_index") ?? OptionalInt32(value, "phi_slot") ?? 0
        };
        return GetLocal(kindSpace, rawId, type, evidence, prefix);
    }

    internal SemanticExpression.Local GetLocal(
        string kindSpace,
        int rawId,
        TypeConstraint type,
        EvidenceSet evidence,
        string prefix)
    {
        var key = (kindSpace, rawId);
        if (_locals.TryGetValue(key, out var local))
        {
            return local;
        }

        var uniqueId = _nextLocalId++;
        local = new SemanticExpression.Local(uniqueId, $"{prefix}{rawId}", type, evidence);
        _locals.Add(key, local);
        return local;
    }

    private SemanticExpression Intrinsic(
        JsonElement value,
        string name,
        TypeConstraint type,
        EvidenceSet evidence,
        ulong address,
        params string[] children) =>
        new SemanticExpression.RuntimeIntrinsic(
            name,
            children
                .Select(child => ReadOptionalChild(value, child, address))
                .Where(child => child is not null)
                .Cast<SemanticExpression>()
                .ToImmutableArray(),
            type,
            evidence);

    private SemanticExpression ReadChild(JsonElement value, string name, ulong address) =>
        ReadOptionalChild(value, name, address)
        ?? new SemanticExpression.Unknown(
            $"旧 IR 缺少 {name}",
            address,
            new TypeConstraint.Unknown(EvidenceSet.Empty),
            EvidenceSet.Empty);

    private SemanticExpression? ReadOptionalChild(
        JsonElement value,
        string name,
        ulong address) =>
        value.TryGetProperty(name, out var child) && child.ValueKind == JsonValueKind.Object
            ? Read(child, address)
            : null;

    private ImmutableArray<SemanticExpression> ReadArray(
        JsonElement value,
        string name,
        ulong address) =>
        value.TryGetProperty(name, out var array) && array.ValueKind == JsonValueKind.Array
            ? array.EnumerateArray().Select(item => Read(item, address)).ToImmutableArray()
            : [];

}
