namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义表达式的自底向上重写：先重写子表达式，再把结果交给 <c>rewrite</c>。
/// 统一委托给 <see cref="SemanticExpressionMap"/> 实现（默认不进入 lambda 体，保持既有调用方契约）。
/// </summary>
public static class SemanticExpressionRewrite
{
    public static SemanticStatement Statement(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false) =>
        SemanticExpressionMap.Map(statement, rewrite, descendIntoLambdas);

    /// <summary>
    /// 只重写语句中被「读取」的表达式位置：当语句是向裸局部/参数或值类型接收者字段链赋值（如 <c>assign local = rhs</c>、
    /// <c>s.inner.x = rhs</c>）时，绝不改写作为被修改存储的左值本身；
    /// 对引用类型接收者、数组下标（含 2D/3D+ <c>Second</c>/<c>ExtraIndices</c>）与解引用地址则正常重写其被读取的子表达式。
    /// </summary>
    public static SemanticStatement StatementReads(
        SemanticStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false) =>
        SemanticExpressionMap.MapReads(statement, rewrite, written: null, descendIntoLambdas);

    public static SemanticExpression Expression(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> rewrite,
        bool descendIntoLambdas = false) =>
        SemanticExpressionMap.Map(expression, rewrite, descendIntoLambdas);
}
