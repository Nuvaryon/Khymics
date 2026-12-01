namespace Khymics.Decompiler.Ir;

/// <summary>
/// lowering 给已证 noreturn 的调用补的终结符。源码没有这句，发射层也不写；
/// 结构化若把它当成「下一句」，会挡住 switch 汇合、跳到下一句等相邻判断。
/// 文案与 Unity / metadata 版本无关，只是本仓库的标记。
/// </summary>
internal static class SyntheticNoreturn
{
    public const string MessageMarker = "以已证不返回的调用收尾";

    public static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Throw { Value: { } value }
        && IsThrowValue(value);

    public static bool IsThrowValue(SemanticExpression value) =>
        value is SemanticExpression.NewObject
        {
            ObjectType.Name: "InvalidOperationException",
            Arguments: [{ } message]
        }
        && MessageOf(message) is { } text
        && text.Contains(MessageMarker, StringComparison.Ordinal);

    private static string? MessageOf(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: string text } ? text : null;
}
