using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// C# 编译器把不捕获循环变量的 lambda 缓存在显示类的 <c>&lt;&gt;9__N</c> 字段里：<c>if (dc.&lt;&gt;9__3 == null) dc.&lt;&gt;9__3 = new D(dc.&lt;b__3&gt;); use(dc.&lt;&gt;9__3)</c>。
/// 显示类拆成局部之后剩下 <c>if (cb == null) { cb = () =&gt; …; } use(cb)</c>，读写常在内层 lambda 里，外层没有它的声明（CS0103），源码写的是 <c>use(() =&gt; …)</c>。
/// 这个字段源码里碰不到，除了缓存那一句只有显示类构造时的清零：整个方法（连同各层 lambda 的体）里对它的写只有这两种时，读换成那个 lambda，判空的那句和清零都去掉。
/// </summary>
public sealed class StructuredCachedLambdaPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Fold(body);
    }

    public static StructuredStatement.Block Fold(StructuredStatement.Block body)
    {
        if (!StructuredExpressionWalk.All(body).Any(node => node is SemanticExpression.Lambda))
        {
            return body;
        }

        var cached = new Dictionary<int, SemanticExpression>();
        var rejected = new HashSet<int>();
        Scan(body, cached, rejected);
        foreach (var id in rejected)
        {
            cached.Remove(id);
        }

        return cached.Count == 0 ? body : Apply(body, cached);
    }

    /// <summary>找出所有缓存判空的那句；别的写（既不是同一个 lambda 也不是清零）记进 <paramref name="rejected"/>。连同各层 lambda 的体。</summary>
    private static void Scan(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached, HashSet<int> rejected)
    {
        Collect(body, cached);
        foreach (var assign in StructuredExpressionWalk.Semantics(body).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local { Id: var id }
                && !IsCleared(assign.Value)
                && Lambda(assign.Value) is null)
            {
                rejected.Add(id);
            }
        }

        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            if (lambda.StructuredBody is { } inner)
            {
                Scan(inner, cached, rejected);
            }
        }
    }

    /// <summary>先在各层体里去掉判空和清零，再把读换成 lambda（先换的话判空那句就认不出来了）。</summary>
    private static StructuredStatement.Block Apply(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        Replace(StripAll(body, cached), cached);

    private static StructuredStatement.Block StripAll(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        StructuredExpressionMap.Map(
            (StructuredStatement.Block)Strip(body, cached),
            node => node is SemanticExpression.Lambda { StructuredBody: { } inner } nested ? nested with { StructuredBody = StripAll(inner, cached) } : node);

    private static StructuredStatement.Block Replace(StructuredStatement.Block body, Dictionary<int, SemanticExpression> cached) =>
        StructuredExpressionMap.Map(body, node => node switch
        {
            SemanticExpression.Local { Id: var id } when cached.TryGetValue(id, out var lambda) => lambda,
            SemanticExpression.Lambda { StructuredBody: { } inner } nested => nested with { StructuredBody = Replace(inner, cached) },
            _ => node
        });

    private static (int Id, SemanticExpression Lambda)? Cache(StructuredStatement statement)
    {
        if (statement is not StructuredStatement.If
            {
                Else: null,
                Condition: SemanticExpression.Binary { Operator: "==", Left: SemanticExpression.Local { Id: var id }, Right: var nothing },
                Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var made } }]
            }
            || assigned != id
            || !IsCleared(nothing)
            || Lambda(made) is null)
        {
            return null;
        }

        return (id, made);
    }

    /// <summary>赋的值是 lambda，或包着 lambda 的委托构造。</summary>
    private static SemanticExpression? Lambda(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Lambda => value,
            SemanticExpression.NewObject { Arguments: [SemanticExpression.Lambda] } => value,
            _ => null
        };

    private static bool IsCleared(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }
        || value is SemanticExpression.Constant constant && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);

    private static void Collect(StructuredStatement statement, Dictionary<int, SemanticExpression> cached)
    {
        if (Cache(statement) is var (id, lambda))
        {
            cached.TryAdd(id, lambda);
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var item in block.Statements)
            {
                Collect(item, cached);
            }

            return;
        }

        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            Collect(child, cached);
            return child;
        });
    }

    private static StructuredStatement Strip(StructuredStatement statement, Dictionary<int, SemanticExpression> cached)
    {
        if (statement is StructuredStatement.Block block)
        {
            return block with
            {
                Statements = [.. block.Statements
                    .Where(item => !(Cache(item) is var (id, _) && cached.ContainsKey(id))
                        && !(item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var cleared }, Value: var value } } && cached.ContainsKey(cleared) && IsCleared(value)))
                    .Select(item => Strip(item, cached))]
            };
        }

        return StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)Strip(child, cached));
    }
}
