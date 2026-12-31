using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// lowering 给已证 noreturn 的调用补的终结符。源码没有这句，发射层也不写；
/// 结构化若把它当成「下一句」，会挡住 switch 汇合、跳到下一句等相邻判断。
/// 优先识别结构化 <see cref="SemanticStatement.Throw.IsSyntheticNoreturn"/>，未置位时回退历史中文标记。
/// </summary>
internal static class SyntheticNoreturn
{
    public const string MessageMarker = "以已证不返回的调用收尾";

    public static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Throw thrown
        && (thrown.IsSyntheticNoreturn
            || (thrown.Value is { } value && IsThrowValue(value)));

    public static bool IsThrowValue(SemanticExpression value) =>
        value is SemanticExpression.NewObject
        {
            ObjectType.Name: "InvalidOperationException",
            Arguments: [{ } message]
        }
        && MessageOf(message) is { } text
        && text.Contains(MessageMarker, StringComparison.Ordinal);

    public static SemanticStatement.Throw CreateTerminator(int blockId, EvidenceSet evidence)
    {
        var stringType = new TypeConstraint.ManagedReference(
            new TypeKey("System.Private.CoreLib", "System", "String"),
            evidence);
        var exceptionKey = new TypeKey("System.Private.CoreLib", "System", "InvalidOperationException");
        var exceptionType = new TypeConstraint.ManagedReference(exceptionKey, evidence);
        return new SemanticStatement.Throw(
            new SemanticExpression.NewObject(
                exceptionKey,
                [new SemanticExpression.Constant($"B{blockId} {MessageMarker}", stringType, evidence)],
                exceptionType,
                evidence),
            evidence)
        {
            IsSyntheticNoreturn = true
        };
    }

    private static string? MessageOf(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: string text } ? text : null;
}
