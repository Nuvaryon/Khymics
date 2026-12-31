using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 一条语句 / 一个表达式里带结构化体的 lambda 的体。发射层各个按结构树走的收集器（局部定义、定型、命名）
/// 在 <see cref="StructuredStatement.Semantic"/> 处顺带把这些体也走一遍，嵌套 lambda 里的局部才有名字和类型。
/// </summary>
public static class NestedLambdaBodies
{
    public static IEnumerable<StructuredStatement.Block> Of(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Lambda>()
            .Select(lambda => lambda.StructuredBody)
            .Where(body => body is not null)!;

    public static IEnumerable<StructuredStatement.Block> Of(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Lambda>()
            .Select(lambda => lambda.StructuredBody)
            .Where(body => body is not null)!;
}
