using System.Text.Json;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Compatibility;

internal static class LegacyJson
{
    public static string RequiredString(JsonElement value, string name) =>
        value.TryGetProperty(name, out var property)
            ? property.GetString() ?? throw new InvalidDataException($"字段 {name} 为空。")
            : throw new InvalidDataException($"缺少字段 {name}。");

    public static string? OptionalString(JsonElement value, string name) =>
        value.TryGetProperty(name, out var property) && property.ValueKind == JsonValueKind.String
            ? property.GetString()
            : null;

    public static int? OptionalInt32(JsonElement value, string name) =>
        value.TryGetProperty(name, out var property) && property.TryGetInt32(out var result)
            ? result
            : null;

    public static ulong? OptionalUInt64(JsonElement value, string name) =>
        value.TryGetProperty(name, out var property) && property.TryGetUInt64(out var result)
            ? result
            : null;

    public static EvidenceSet EvidenceAt(
        JsonElement value,
        ulong fallback,
        string ruleId)
    {
        var address = OptionalUInt64(value, "address") ?? fallback;
        return new EvidenceSet(
            [EvidenceRef.Instruction(address, 0, ruleId, "由旧 Python IR 导入")]);
    }

    public static string Operator(string operation) => operation switch
    {
        "add" or "fadd" => "+",
        "sub" or "fsub" => "-",
        "mul" or "fmul" => "*",
        "sdiv" or "udiv" or "fdiv" => "/",
        "srem" or "urem" or "frem" => "%",
        "and" => "&",
        "or" => "|",
        "xor" => "^",
        "logical_and" => "&&",
        "logical_or" => "||",
        "shl" => "<<",
        "shr" => ">>>",
        "asr" => ">>",
        "eq" => "==",
        "ne" => "!=",
        "lt" or "ult" => "<",
        "le" or "ule" => "<=",
        "gt" or "ugt" => ">",
        "ge" or "uge" => ">=",
        "neg" or "fneg" => "-",
        "not" => "~",
        "logical_not" => "!",
        _ => operation
    };
}
