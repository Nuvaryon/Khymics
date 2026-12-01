using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 刚构造出来的引用判空恒有结论：委托创建（lambda）与引用类型的 <c>new</c> 按 CLR 不变式不为 null。
/// C# 把无状态 lambda 记忆化在 <c>&lt;&gt;c.&lt;&gt;9__M_N</c> 里（读出来为空才新建并回写）；语义层把缓存读折成 lambda 之后，
/// 判空那一支（未命中时再建一次）有时没跟着折掉——sanandreas 的 OptionsWindow 一类一百六十多处：
/// <c>Func&lt;Input, string&gt; func = (i) =&gt; i.category; if (func == null) { func = (i) =&gt; i.category; } … Select(inputs, func)</c>，
/// 源码 <c>Select(inputs, i =&gt; i.category)</c>。
/// 判据：同一层里 <c>if (L == null)</c> / <c>if (L != null)</c>（L 是局部），它前面最近一句提到 L 的是 <c>L = E</c>，E 是 lambda 或引用类型的 new
/// （E 读不读 L 都一样，结果是新对象）；两句之间没有标签（别处跳进来时 L 不一定是 E）；丢掉的那一臂里没有标签——if 换成留下的那一臂（判空恒假留 else，判非空恒真留 then）。
/// 删完 L 常只剩一处定义，后面的内联把 lambda 代回使用点。
/// </summary>
public sealed class StructuredConstructedNullTestPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var changed = false;
        var rewritten = Block(body, ref changed);
        return changed ? rewritten : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, ref bool changed)
    {
        var flag = changed;
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Block(child, ref flag)))
            .ToList();
        changed = flag;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.If { Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test } branch
                || Tested(test) is not { } local)
            {
                continue;
            }

            // 往前最近一句提到 L 的就得是这句构造：中间读它、按地址交出去（构造器的 out 实参不一定认得出）都不行。
            var definition = index == 0
                ? -1
                : statements.FindLastIndex(index - 1, index, statement => StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && id == local.Id));
            if (definition < 0
                || statements[definition] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
                }
                || target != local.Id
                || !IsConstructed(value)
                || statements.Skip(definition + 1).Take(index - definition - 1).Any(HasLabel))
            {
                continue;
            }

            // L == null 恒假（留 else），L != null 恒真（留 then）。
            var (kept, dropped) = test.Operator == "==" ? (branch.Else, branch.Then) : (branch.Then, branch.Else);
            if (dropped is not null && HasLabel(dropped))
            {
                continue;
            }

            statements.RemoveAt(index);
            if (kept is not null)
            {
                statements.InsertRange(index, kept.Statements);
            }

            index--;
            changed = true;
        }

        return block with { Statements = [.. statements] };
    }

    /// <summary><c>L == null</c> / <c>null == L</c>（!= 同）里的局部 L；不是与 null 比较的局部时为 null。</summary>
    private static SemanticExpression.Local? Tested(SemanticExpression.Binary test) => (test.Left, test.Right) switch
    {
        (SemanticExpression.Local local, var other) when IsNull(other) => local,
        (var other, SemanticExpression.Local local) when IsNull(other) => local,
        _ => null
    };

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.Constant && SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    /// <summary>不会是 null 的构造：委托创建（lambda）、引用类型的 new（值类型的 new 可能是 <c>new int?()</c>，那是 null）。</summary>
    private static bool IsConstructed(SemanticExpression value) =>
        value is SemanticExpression.Lambda
        || value is SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference };

    private static bool HasLabel(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Label => true,
        StructuredStatement.Block block => block.Statements.Any(HasLabel),
        StructuredStatement.If branch => HasLabel(branch.Then) || branch.Else is { } otherwise && HasLabel(otherwise),
        StructuredStatement.While loop => HasLabel(loop.Body),
        StructuredStatement.DoWhile loop => HasLabel(loop.Body),
        StructuredStatement.For loop => HasLabel(loop.Body),
        StructuredStatement.ForEach loop => HasLabel(loop.Body),
        StructuredStatement.Using scoped => HasLabel(scoped.Body),
        StructuredStatement.Switch selection => selection.Cases.Any(item => HasLabel(item.Body)) || HasLabel(selection.Default),
        StructuredStatement.Try guarded => HasLabel(guarded.Body) || HasLabel(guarded.Handler),
        _ => false
    };
}
