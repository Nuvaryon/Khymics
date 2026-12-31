using System.Collections.Immutable;
using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Compatibility;

internal sealed partial class LegacyStatementReader
{
    private readonly List<SemanticStatement> _flatStatements = [];
    private readonly TypeKey _declaringType;
    private readonly LegacyValueReader _values;
    private readonly DiagnosticBag _diagnostics;

    public LegacyStatementReader(
        TypeKey declaringType,
        LegacyValueReader values,
        DiagnosticBag diagnostics)
    {
        _declaringType = declaringType;
        _values = values;
        _diagnostics = diagnostics;
    }

    public IReadOnlyList<SemanticStatement> FlatStatements => _flatStatements;

    public StructuredStatement.Block ReadBlock(JsonElement statements)
    {
        var result = statements.ValueKind == JsonValueKind.Array
            ? statements.EnumerateArray().Select(Read).Where(item => item is not null)
                .Cast<StructuredStatement>().ToImmutableArray()
            : ImmutableArray<StructuredStatement>.Empty;
        return new StructuredStatement.Block(result, EvidenceSet.Empty);
    }

    private StructuredStatement? Read(JsonElement statement)
    {
        var kind = LegacyJson.RequiredString(statement, "kind");
        var address = LegacyJson.OptionalUInt64(statement, "address") ?? 0;
        var evidence = new EvidenceSet(
            [EvidenceRef.Instruction(address, 0, $"legacy.statement.{kind}", "由旧 Python IR 导入")]);

        return kind switch
        {
            "nop" => null,
            "label" => new StructuredStatement.Label(
                $"L{LegacyJson.OptionalInt32(statement, "label") ?? 0}",
                evidence),
            "goto" => new StructuredStatement.Goto(
                $"L{LegacyJson.OptionalInt32(statement, "label") ?? 0}",
                evidence),
            "goto_if" => ReadGotoIf(statement, address, evidence),
            "field_store" => Wrap(ReadFieldStore(statement, address, evidence)),
            "static_store" => Wrap(ReadStaticStore(statement, address, evidence)),
            "element_store" => Wrap(ReadElementStore(statement, address, evidence)),
            "materialize" => Wrap(ReadMaterialize(statement, address, evidence)),
            "call" => Wrap(ReadCall(statement, address, evidence)),
            "return" => Wrap(ReadReturn(statement, address, evidence)),
            "throw" => Wrap(ReadThrow(statement, address, evidence)),
            "if" => ReadIf(statement, address, evidence),
            "while" => ReadWhile(statement, address, evidence),
            "loop" => ReadDoWhile(statement, address, evidence),
            "break" => new StructuredStatement.Break(evidence),
            "continue" => new StructuredStatement.Continue(evidence),
            "unsupported" => ReadUnsupported(statement, address, evidence),
            _ => ReadUnknownKind(kind, address, evidence)
        };
    }

    private StructuredStatement ReadGotoIf(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var target = $"L{LegacyJson.OptionalInt32(statement, "label") ?? 0}";
        var body = new StructuredStatement.Block(
            [new StructuredStatement.Goto(target, evidence)],
            evidence);
        return new StructuredStatement.If(
            ReadValue(statement, "condition", address),
            body,
            null,
            evidence);
    }

    private SemanticStatement ReadFieldStore(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var rawSymbol = LegacyJson.OptionalString(statement, "symbol")
            ?? $"field_0x{LegacyJson.OptionalInt32(statement, "offset") ?? 0:X}";
        var value = ReadValue(statement, "value", address);
        var receiver = ReadOptionalValue(statement, "obj", address);
        var (owner, name) = LegacyValueReader.ResolveFieldOwnerAndName(statement, rawSymbol, receiver, _declaringType);
        var target = new SemanticExpression.Field(
            new FieldKey(owner, name),
            receiver,
            false,
            value.Type,
            evidence);
        return Track(new SemanticStatement.Assign(target, value, evidence));
    }

    private SemanticStatement ReadStaticStore(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var target = ReadValue(statement, "obj", address);
        var value = ReadValue(statement, "value", address);
        return Track(new SemanticStatement.Assign(target, value, evidence));
    }

    private SemanticStatement ReadElementStore(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var value = ReadValue(statement, "value", address);
        var target = new SemanticExpression.ArrayElement(
            ReadValue(statement, "obj", address),
            ReadValue(statement, "index_value", address),
            value.Type,
            evidence);
        return Track(new SemanticStatement.Assign(target, value, evidence));
    }

    private SemanticStatement ReadMaterialize(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var value = ReadValue(statement, "value", address);
        var slot = LegacyJson.OptionalInt32(statement, "phi_slot") ?? 0;
        var target = _values.GetLocal("phi", slot, value.Type, evidence, "phi");
        return Track(new SemanticStatement.Assign(target, value, evidence));
    }

    private SemanticStatement ReadCall(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var name = LegacyJson.OptionalString(statement, "target_name")
            ?? $"func_0x{LegacyJson.OptionalUInt64(statement, "target_address") ?? 0:X}";
        var result = ReadOptionalValue(statement, "result", address);
        var call = new SemanticExpression.Call(
            ParseMethod(name),
            name,
            ReadOptionalValue(statement, "receiver", address),
            ReadArray(statement, "arguments", address),
            statement.TryGetProperty("is_virtual", out var virtualFlag) && virtualFlag.GetBoolean()
                ? CallDispatch.Virtual
                : CallDispatch.Direct,
            result?.Type ?? ManagedTypeParser.Parse("void", evidence),
            evidence);

        return result is null
            ? Track(new SemanticStatement.Expression(call, evidence))
            : Track(new SemanticStatement.Assign(result, call, evidence));
    }

    private SemanticStatement ReadReturn(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence) =>
        Track(new SemanticStatement.Return(
            ReadOptionalValue(statement, "result", address),
            evidence));

    private SemanticStatement ReadThrow(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence) =>
        Track(new SemanticStatement.Throw(
            ReadOptionalValue(statement, "value", address)
                ?? ReadValue(statement, "result", address),
            evidence));

    private SemanticExpression ReadValue(JsonElement statement, string name, ulong address) =>
        ReadOptionalValue(statement, name, address)
        ?? new SemanticExpression.Unknown(
            $"旧 IR 语句缺少 {name}",
            address,
            new TypeConstraint.Unknown(EvidenceSet.Empty),
            EvidenceSet.Empty);

    private SemanticExpression? ReadOptionalValue(
        JsonElement statement,
        string name,
        ulong address) =>
        statement.TryGetProperty(name, out var value) && value.ValueKind == JsonValueKind.Object
            ? _values.Read(value, address)
            : null;

    private ImmutableArray<SemanticExpression> ReadArray(
        JsonElement statement,
        string name,
        ulong address) =>
        statement.TryGetProperty(name, out var array) && array.ValueKind == JsonValueKind.Array
            ? array.EnumerateArray().Select(item => _values.Read(item, address)).ToImmutableArray()
            : [];

    private MethodKey? ParseMethod(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator < 0)
        {
            return null;
        }

        var owner = ManagedTypeParser.ParseTypeKey(name[..separator], assembly: null);
        return new MethodKey(owner, name[(separator + 2)..]);
    }

    private SemanticStatement Track(SemanticStatement statement)
    {
        _flatStatements.Add(statement);
        return statement;
    }

    private static StructuredStatement Wrap(SemanticStatement statement) =>
        new StructuredStatement.Semantic(statement, statement.Evidence);
}
