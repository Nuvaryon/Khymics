namespace Khymics.Decompiler.Ir;

/// <summary>
/// 解除 <c>Ir/</c> 对 <c>Structuring/</c> 的静态调用环：由 <c>Structuring/</c> 在模块加载时注册适配器，
/// <see cref="SemanticExpressionWalk"/> 与 <see cref="SemanticExpressionMap"/> 仅通过此桥接接口访问
/// <see cref="SemanticExpression.Lambda.StructuredBody"/>；未注册时安全回退到未结构化体或保持原值不变。
/// </summary>
public interface IStructuredBodyAdapter
{
    IEnumerable<SemanticExpression> DirectRoots(object structuredBody);

    object Map(
        object structuredBody,
        Func<SemanticExpression, SemanticExpression> map,
        bool readsOnly,
        bool descendIntoLambdas);
}

public static class StructuredBodyBridge
{
    private static volatile IStructuredBodyAdapter? s_adapter;

    public static IStructuredBodyAdapter? Adapter => s_adapter;

    public static void Register(IStructuredBodyAdapter? adapter) => s_adapter = adapter;
}
