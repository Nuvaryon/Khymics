using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 体一开头就是 <c>x = p</c>（按值形参拷进局部）、之后 p 再没人读：x 就是 p 本身的后续版本，源码里写的是给形参重新赋值。
/// 把 x 全部写回 p、删掉这句拷贝。出 SSA 的局部合并（<see cref="LocalCopyCoalescing"/>）把形参物化成局部之后由这里收尾，
/// 原本就是这个形状的也一并收（<c>text3 = Path; … text3 = text3.Substring(…)</c> → <c>Path = Path.Substring(…)</c>）。
/// x 出现在 lambda 里、是 foreach / using / catch 声明的变量、与 p 类型不同时不动。只在所有结构化改写之后、补声明之前跑。
/// <para>
/// 拷贝之外，体顶层（只执行一次）的 <c>x = E(p)</c> 同理：p 只在这一句里读（之前之后都不再出现），x 在这句之前没出现过——
/// x 就是 p 改过之后的值（EasingFunction：<c>float num = t + -1f; return num * num * num + 1f;</c> 成 <c>t = t + -1f; …</c>，源码 <c>t = t - 1f</c>）。
/// 在循环、分支里的不收：每圈用的会变成上一圈改过的 p，另一条路径上读 x 的初值会变成读 p。
/// </para>
/// </summary>
internal static class ParameterLocalFusion
{
    public static StructuredStatement.Block Apply(StructuredStatement.Block body)
    {
        ArgumentNullException.ThrowIfNull(body);
        var current = body;
        foreach (var (local, parameter) in LeadingCopies(body))
        {
            if (parameter.Index < 0
                || parameter.Name == "this"
                || parameter.Type is TypeConstraint.ManagedByRef or TypeConstraint.Unknown
                || !TypeConstraintShape.Same(local.Type, parameter.Type)
                || !CanFuse(current, local.Id, parameter.Index))
            {
                continue;
            }

            var copy = new SemanticStatement.Assign(local, parameter, local.Evidence);
            current = Remove(current, copy);
            current = RemoveDeclaration(current, local.Id);
            current = StructuredExpressionMap.Map(
                current,
                expression => expression is SemanticExpression.Local found && found.Id == local.Id
                    ? parameter with { Evidence = found.Evidence }
                    : expression);
        }

        return Versions(current);
    }

    /// <summary>体顶层的 <c>x = E(p)</c>：p 只在这一句里出现、x 在这句之前没出现过（作用域提升补的声明除外），同类型——x 写回 p。</summary>
    private static StructuredStatement.Block Versions(StructuredStatement.Block body)
    {
        var current = body;
        // 含 goto / 标签的方法体可能向回跳到 `x = E(p)` 之前重读已改写的形参 `p`，禁止做顶层版本融合。
        if (StructuredLabels.ContainsJumpOrLabel(current))
        {
            return current;
        }

        for (var index = 0; index < current.Statements.Length; index++)
        {
            if (current.Statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                }
                || current.Statements.Take(index).Any(statement => !IsDeclaration(statement, out _) && Mentions(statement, local.Id))
                || DeclaresOrCaptures(current, local.Id))
            {
                continue;
            }

            int Occurrences(StructuredStatement statement, int parameter) =>
                StructuredExpressionWalk.All(statement).Count(node => node is SemanticExpression.Parameter { Index: var read } && read == parameter);

            // 只认 lambda 体外的形参：lambda 的形参是它自己的（`x = First(list, f => f.frame == n)` 的 f 不是方法的形参）；
            // 若该候选形参同时也在当前语句的 lambda 体内部被捕获，写回它会让回调读到新值。
            var parameter = OutsideLambdas(value)
                .OfType<SemanticExpression.Parameter>()
                .FirstOrDefault(candidate => candidate.Index >= 0
                    && candidate.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.Unknown)
                    && TypeConstraintShape.Same(local.Type, candidate.Type)
                    && !InLambdas(value, candidate.Index)
                    && !StructuredLocalWrites.Writes(
                        current.Statements[index],
                        expr => expr is SemanticExpression.Parameter param && param.Index == candidate.Index)
                    && Occurrences(current, candidate.Index) == Occurrences(current.Statements[index], candidate.Index));
            if (parameter is null)
            {
                continue;
            }

            // 这句就是一次拷贝（前面还有别的语句，不算开头的形参拷贝）：写回之后成了 p = p，不留。
            if (value is SemanticExpression.Parameter)
            {
                current = current with { Statements = current.Statements.RemoveAt(index) };
            }

            current = RemoveDeclaration(current, local.Id);
            current = StructuredExpressionMap.Map(
                current,
                expression => expression is SemanticExpression.Local found && found.Id == local.Id
                    ? parameter with { Evidence = found.Evidence }
                    : expression);

            // 删了前面的声明，位置变了：从头再看（每次收掉一个局部，有限）。
            index = -1;
        }

        return current;
    }

    /// <summary>表达式里不在 lambda 体里的节点（lambda 本身算，它的体不算）。</summary>
    private static IEnumerable<SemanticExpression> OutsideLambdas(SemanticExpression expression)
    {
        yield return expression;
        if (expression is SemanticExpression.Lambda)
        {
            yield break;
        }

        foreach (var node in SemanticExpressionWalk.Children(expression).SelectMany(OutsideLambdas))
        {
            yield return node;
        }
    }

    private static bool InLambdas(SemanticExpression expression, int parameterIndex) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => !lambda.Parameters.Any(own => own.Index == parameterIndex)
                && (lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Parameter>()
                        .Any(inner => inner.Index == parameterIndex)
                    || (lambda.StructuredBody is { } structured
                        && StructuredExpressionWalk.All(structured)
                            .OfType<SemanticExpression.Parameter>()
                            .Any(inner => inner.Index == parameterIndex))));

    private static bool Mentions(StructuredStatement statement, int local) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local found && found.Id == local);

    /// <summary>
    /// 方法一进来就执行的那几句形参拷贝：体开头的，以及开头那条 try 的体开头的（进 try 本身不执行任何东西）。
    /// </summary>
    private static List<(SemanticExpression.Local Local, SemanticExpression.Parameter Parameter)> LeadingCopies(
        StructuredStatement.Block block)
    {
        var result = new List<(SemanticExpression.Local, SemanticExpression.Parameter)>();
        foreach (var statement in block.Statements)
        {
            if (IsDeclaration(statement, out _))
            {
                continue;
            }

            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.Parameter parameter
                    }
                }:
                    result.Add((local, parameter));
                    continue;
                case StructuredStatement.Try region:
                    result.AddRange(LeadingCopies(region.Body));
                    return result;
                case StructuredStatement.Block nested:
                    result.AddRange(LeadingCopies(nested));
                    return result;
            }

            return result;
        }

        return result;
    }

    /// <summary>删掉 <see cref="LeadingCopies"/> 找到的那一句（同一条路径上的第一处）。</summary>
    private static StructuredStatement.Block Remove(StructuredStatement.Block block, SemanticStatement.Assign copy)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }
                    when StructuralEquality.Equal(assign, copy):
                    return block with { Statements = block.Statements.RemoveAt(index) };
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: SemanticExpression.Parameter } }:
                    continue;
                case var declaration when IsDeclaration(declaration, out _):
                    continue;
                case StructuredStatement.Try region:
                    return block with { Statements = block.Statements.SetItem(index, region with { Body = Remove(region.Body, copy) }) };
                case StructuredStatement.Block nested:
                    return block with { Statements = block.Statements.SetItem(index, Remove(nested, copy)) };
            }

            return block;
        }

        return block;
    }

    /// <summary>作用域提升补的声明（<c>x = Default()</c> / <c>Uninitialized()</c>）。</summary>
    private static bool IsDeclaration(StructuredStatement statement, out int local)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true }
                }
            })
        {
            local = target.Id;
            return true;
        }

        local = -1;
        return false;
    }

    /// <summary>体开头那段声明里给 <paramref name="local"/> 的那一句：它马上被形参拷贝覆盖，融合后不能变成给形参赋默认值。</summary>
    private static StructuredStatement.Block RemoveDeclaration(StructuredStatement.Block block, int local)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (!IsDeclaration(block.Statements[index], out var declared))
            {
                break;
            }

            if (declared == local)
            {
                return block with { Statements = block.Statements.RemoveAt(index) };
            }
        }

        return block;
    }

    /// <summary>形参只在那一句拷贝里出现一次；局部不由 foreach / using / catch 声明、不进 lambda。</summary>
    private static bool CanFuse(StructuredStatement.Block body, int local, int parameter)
    {
        var reads = StructuredExpressionWalk.All(body).Count(expression =>
            expression is SemanticExpression.Parameter read && read.Index == parameter);
        return reads == 1 && !DeclaresOrCaptures(body, local);
    }

    /// <summary>x 由 foreach / using / catch 声明，或出现在 lambda 里。</summary>
    private static bool DeclaresOrCaptures(StructuredStatement statement, int local)
    {
        switch (statement)
        {
            case StructuredStatement.ForEach { Item: { } item } when item.Id == local:
            case StructuredStatement.Using { Resource: var resource } when resource.Id == local:
            case StructuredStatement.Try guarded
                when (guarded.Exception is { } exception && exception.Id == local)
                    || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Exception is { } ce && ce.Id == local)):
                return true;
        }

        foreach (var expression in StructuredExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Lambda lambda
                && (lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All).Any(inner =>
                        inner is SemanticExpression.Local captured && captured.Id == local)
                    || (lambda.StructuredBody is { } structuredLambda
                        && StructuredExpressionWalk.All(structuredLambda).Any(inner =>
                            inner is SemanticExpression.Local captured && captured.Id == local))))
            {
                return true;
            }
        }

        return statement is StructuredStatement.Block block
            ? block.Statements.Any(item => DeclaresOrCaptures(item, local))
            : StructuredBlocks.Children(statement).Any(child => DeclaresOrCaptures(child, local));
    }
}
