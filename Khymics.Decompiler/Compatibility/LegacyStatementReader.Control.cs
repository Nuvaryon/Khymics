using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Compatibility;

internal sealed partial class LegacyStatementReader
{
    private StructuredStatement ReadIf(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence) =>
        new StructuredStatement.If(
            ReadValue(statement, "condition", address),
            ReadNested(statement, "then_body"),
            statement.TryGetProperty("else_body", out var elseBody)
                && elseBody.ValueKind == JsonValueKind.Array
                && elseBody.GetArrayLength() > 0
                    ? ReadBlock(elseBody)
                    : null,
            evidence);

    private StructuredStatement ReadWhile(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence) =>
        new StructuredStatement.While(
            ReadValue(statement, "condition", address),
            ReadNested(statement, "then_body"),
            evidence);

    private StructuredStatement ReadDoWhile(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence) =>
        new StructuredStatement.DoWhile(
            ReadNested(statement, "then_body"),
            ReadValue(statement, "condition", address),
            evidence);

    private StructuredStatement ReadUnsupported(
        JsonElement statement,
        ulong address,
        EvidenceSet evidence)
    {
        var mnemonic = LegacyJson.OptionalString(statement, "mnemonic") ?? "?";
        var reason = LegacyJson.OptionalString(statement, "reason") ?? "未提供原因";
        _diagnostics.Warn(
            "LEGACY_UNSUPPORTED",
            $"旧 IR 含未支持指令 {mnemonic}：{reason}",
            address);
        var unknown = new SemanticExpression.Unknown(
            $"{mnemonic}: {reason}",
            address,
            new TypeConstraint.Unknown(evidence),
            evidence);
        return Wrap(Track(new SemanticStatement.Expression(unknown, evidence)));
    }

    private StructuredStatement ReadUnknownKind(
        string kind,
        ulong address,
        EvidenceSet evidence)
    {
        _diagnostics.Warn(
            "LEGACY_STATEMENT_KIND",
            $"未知旧 IR 语句：{kind}",
            address);
        var unknown = new SemanticExpression.Unknown(
            $"未知旧 IR 语句：{kind}",
            address,
            new TypeConstraint.Unknown(evidence),
            evidence);
        return Wrap(Track(new SemanticStatement.Expression(unknown, evidence)));
    }

    private StructuredStatement.Block ReadNested(JsonElement statement, string name) =>
        statement.TryGetProperty(name, out var nested)
            ? ReadBlock(nested)
            : new StructuredStatement.Block([], EvidenceSet.Empty);
}
