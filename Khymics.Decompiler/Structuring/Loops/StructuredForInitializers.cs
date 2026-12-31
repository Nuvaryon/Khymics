using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// for 头里「重述」的初值：走到 for 时循环变量已经是这个值，头部那句执行不执行都一样。两处会造出这种头：
/// 循环之后还读计数器（查找循环）时 <see cref="ForLoopResugaringPass"/> 把初值句留在循环前、头部挂同一句；
/// 回边 goto 收成 for 时 <see cref="StructuredGotoLatchLoopPass"/> 找不到初值，头部写自赋值 <c>i = i</c>。
/// <para>
/// 判据：自赋值；或者从 for 往前，第一句提到循环变量的就是给它整句赋同一个值的那句，中间的语句不提初值读到的局部 / 形参，
/// 初值不只是常量与局部 / 形参的算术时（读字段、调用）中间不许有语句；隔着标签不算（别处可能跳进来）。
/// 发射层只在重述时不写头部初值（<c>int i = 0; … for (; i &lt; n; i++)</c>），不是重述而变量已经声明过的照写 <c>for (i = 0; …)</c>；
/// 按到达定义拆网时重述的初值只是读，不起新值（<see cref="StructuredValueWebSplitPass"/>）。
/// </para>
/// </summary>
internal static class StructuredForInitializers
{
    /// <summary><paramref name="statements"/> 里第 <paramref name="index"/> 句是 for、头部初值是重述。</summary>
    public static bool Restates(IReadOnlyList<StructuredStatement> statements, int index)
    {
        if (statements[index] is not StructuredStatement.For
            {
                Initializer: { Target: SemanticExpression.Local counter } initializer,
                ExtraInitializers.IsDefaultOrEmpty: true
            })
        {
            return false;
        }

        if (initializer.Value is SemanticExpression.Local { Id: var self } && self == counter.Id)
        {
            return true;
        }

        var read = SemanticExpressionWalk.All(initializer.Value).ToList();
        var writesMemory = read.Any(Semantics.EvaluationEffects.WritesMemory);
        var arithmetic = !writesMemory && read.All(IsPureRegisterNode);
        bool Touches(SemanticExpression node) =>
            node is SemanticExpression.Local { Id: var id }
                && (id == counter.Id || read.Any(item => item is SemanticExpression.Local { Id: var used } && used == id))
            || node is SemanticExpression.Parameter { Index: var parameter }
                && read.Any(item => item is SemanticExpression.Parameter { Index: var used } && used == parameter);
        for (var at = index - 1; at >= 0; at--)
        {
            if (statements[at] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var stored }
                }
                && target.Id == counter.Id)
            {
                return StructuralEquality.Equal(stored, initializer.Value)
                    && (arithmetic || (at == index - 1 && !writesMemory));
            }

            if (StructuredLabels.ContainsLabel(statements[at]) || StructuredExpressionWalk.All(statements[at]).Any(Touches))
            {
                return false;
            }
        }

        return false;
    }

    private static bool IsPureRegisterNode(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Constant
                or SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && binary.Left.Type is not TypeConstraint.Integer
                && binary.Right.Type is not TypeConstraint.Integer,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "box"),
            _ => false
        };

    /// <summary>树里头部初值是重述的那些 for（按对象认）。</summary>
    public static HashSet<StructuredStatement.For> Restated(StructuredStatement.Block body)
    {
        var restated = new HashSet<StructuredStatement.For>(ReferenceEqualityComparer.Instance);
        void Visit(StructuredStatement.Block block)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is StructuredStatement.For loop && Restates(block.Statements, index))
                {
                    restated.Add(loop);
                }

                StructuredRewrite.MapChildren(block.Statements[index], JumpScope.Root(null), (child, _) =>
                {
                    Visit(child);
                    return child;
                });
            }
        }

        Visit(body);
        return restated;
    }
}
