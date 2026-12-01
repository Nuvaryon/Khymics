using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环头上的读被 clang 的循环旋转拆成「循环前一份 + 回边上一份」，合回循环头：
/// <c>DataAds data = DataAds.data; while (true) { … data.… ; if (c) break; …; data = DataAds.data; }</c>
/// → <c>while (true) { DataAds data = DataAds.data; … }</c>（AdsRewardsManager / BonusLevelsManager）。
/// <para>
/// 体末最后几句（每次走回边之前都执行）的 <c>v = e</c> 与循环前同一块里同式的 <c>v = e</c> 是同一次求值的两份，挪到每圈开头
/// 求值取到的值相同：第一圈，循环前那份到循环入口之间只有不读写 v、不改写 e 所读的局部的局部赋值；之后每圈，上一圈末尾到这一圈开头之间
/// 什么也没有。还要求：v 在整个方法里只有这两处定义、没被取址；循环里没有本层的 continue（它回到头上，原来那条路不重读）；
/// e 只读局部 / 形参 / 字段 / 常量（没有调用、数组、运算）。几处这样的拷贝按原来的先后一起挪。
/// </para>
/// </summary>
public sealed class StructuredLatchReloadPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var definitions = new Dictionary<int, int>();
        foreach (var id in Definitions(body))
        {
            definitions[id] = definitions.GetValueOrDefault(id) + 1;
        }

        return new Rewriter(definitions, Taken(body)).Block(body);
    }

    /// <summary>
    /// 树里每一次对局部的整句定义（赋值、for 初值 / 步进、foreach / using / catch 的变量）。字段写不算：体里对 v 的字段写
    /// 都在挪到头上的那句之后，两种写法每圈都是「先 v = e、再改字段」；取址另由 <see cref="Taken"/> 排除。
    /// </summary>
    private static List<int> Definitions(StructuredStatement root)
    {
        var found = new List<int>();
        void Visit(StructuredStatement current)
        {
            switch (current)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local written } }:
                    found.Add(written.Id);
                    return;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        Visit(child);
                    }

                    return;
                case StructuredStatement.If conditional:
                    Visit(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Visit(otherwise);
                    }

                    return;
                case StructuredStatement.While loop:
                    Visit(loop.Body);
                    return;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    return;
                case StructuredStatement.For loop:
                    Visit(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence));
                    Visit(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence));
                    Visit(loop.Body);
                    return;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } element)
                    {
                        found.Add(element.Id);
                    }

                    Visit(loop.Body);
                    return;
                case StructuredStatement.Using scope:
                    found.Add(scope.Resource.Id);
                    Visit(scope.Body);
                    return;
                case StructuredStatement.Switch selection:
                    foreach (var arm in selection.Cases)
                    {
                        Visit(arm.Body);
                    }

                    Visit(selection.Default);
                    return;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } exception)
                    {
                        found.Add(exception.Id);
                    }

                    Visit(guarded.Body);
                    Visit(guarded.Handler);
                    return;
            }
        }

        Visit(root);
        return found;
    }

    /// <summary>取址 / ref / out 交出去的局部，以及 lambda 里提到的局部（都可能被别处改写）。</summary>
    private static HashSet<int> Taken(StructuredStatement root) =>
        StructuredExpressionWalk.All(root)
            .SelectMany(expression => expression switch
            {
                SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local taken } => [taken.Id],
                SemanticExpression.Lambda lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id),
                _ => []
            })
            .ToHashSet();

    private sealed class Rewriter(Dictionary<int, int> definitions, HashSet<int> taken)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var statements = block.Statements.Select(Statement).ToList();
            var changed = !statements.SequenceEqual(block.Statements);
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                    || Hoist(statements, index, loop) is not { } hoisted)
                {
                    continue;
                }

                statements[index] = hoisted.Loop;
                foreach (var removed in hoisted.Removed.OrderDescending())
                {
                    statements.RemoveAt(removed);
                    index--;
                }

                changed = true;
            }

            return changed ? block with { Statements = [.. statements] } : block;
        }

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with { Body = Block(guarded.Body), Handler = Block(guarded.Handler) },
                _ => statement
            };

        private (StructuredStatement.While Loop, List<int> Removed)? Hoist(
            List<StructuredStatement> siblings,
            int at,
            StructuredStatement.While loop)
        {
            var body = loop.Body.Statements;
            var start = body.Length;
            while (start > 0 && Reload(body[start - 1]) is not null)
            {
                start--;
            }

            if (start == body.Length
                || start == 0
                || ContainsOwnContinue(body))
            {
                return null;
            }

            var tail = body.Skip(start).Select(statement => Reload(statement)!.Value).ToList();
            var ids = tail.Select(item => item.Local.Id).ToHashSet();
            if (ids.Count != tail.Count)
            {
                return null;
            }

            // 每个 v 在整个方法里只有两处定义（循环前那一句、体末这一句），没被取址。循环之后的读不影响：
            // while (true) 一定先执行挪到头上的这句再走到任何 break，出循环时 v 仍是最后一圈开头取到的那份。
            foreach (var (local, _) in tail)
            {
                if (definitions.GetValueOrDefault(local.Id) != 2
                    || taken.Contains(local.Id)
                    || Defines(body.Take(start), local.Id))
                {
                    return null;
                }
            }

            // 循环前：倒着找同式的定义（与体末同序），中间只许不碰 v、不改写 e 所读局部的局部赋值。
            var reads = tail.SelectMany(item => SemanticExpressionWalk.All(item.Value))
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            var removed = new List<int>();
            var next = tail.Count - 1;
            for (var index = at - 1; index >= 0 && next >= 0; index--)
            {
                if (Reload(siblings[index]) is { } earlier
                    && earlier.Local.Id == tail[next].Local.Id
                    && StructuralEquality.Equal(earlier.Value, tail[next].Value))
                {
                    removed.Add(index);
                    next--;
                    continue;
                }

                if (!Quiet(siblings[index], ids, reads))
                {
                    return null;
                }
            }

            if (next >= 0)
            {
                return null;
            }

            return (loop with { Body = loop.Body with { Statements = [.. body.Skip(start), .. body.Take(start)] } }, removed);
        }

        /// <summary>体末 / 循环前的一句 <c>v = e</c>：v 是普通局部，e 只读局部 / 形参 / 字段 / 常量。</summary>
        private static (SemanticExpression.Local Local, SemanticExpression Value)? Reload(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
            }
            && Readable(value)
                ? (local, value)
                : null;

        private static bool Readable(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Constant { Value: not string } => true,
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } receiver } => Readable(receiver),
                _ => false
            };

        /// <summary>循环前夹着的一句：给别的局部赋一个可读值（不碰 v、不改写 e 读的局部），或声明占位。</summary>
        private static bool Quiet(StructuredStatement statement, IReadOnlySet<int> ids, IReadOnlySet<int> reads) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            }
            && !ids.Contains(target.Id)
            && !reads.Contains(target.Id)
            && (Readable(value) || value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true })
            && !SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(local => ids.Contains(local.Id));

        /// <summary>这些语句里对局部 id 的整句赋值。</summary>
        private static bool Defines(IEnumerable<StructuredStatement> statements, int id) =>
            statements.Any(statement => Definitions(statement).Contains(id));

        /// <summary>作用于这层循环的 continue（不进内层循环；switch / try / using 里的照算）。</summary>
        private static bool ContainsOwnContinue(IEnumerable<StructuredStatement> statements) =>
            statements.Any(statement => statement switch
            {
                StructuredStatement.Continue => true,
                StructuredStatement.Block block => ContainsOwnContinue(block.Statements),
                StructuredStatement.If conditional => ContainsOwnContinue(conditional.Then.Statements)
                    || conditional.Else is { } otherwise && ContainsOwnContinue(otherwise.Statements),
                StructuredStatement.Switch selection => selection.Cases.Any(item => ContainsOwnContinue(item.Body.Statements))
                    || ContainsOwnContinue(selection.Default.Statements),
                StructuredStatement.Try guarded => ContainsOwnContinue(guarded.Body.Statements) || ContainsOwnContinue(guarded.Handler.Statements),
                StructuredStatement.Using scope => ContainsOwnContinue(scope.Body.Statements),
                StructuredStatement.Label or StructuredStatement.Goto => true,
                _ => false
            });
    }
}
