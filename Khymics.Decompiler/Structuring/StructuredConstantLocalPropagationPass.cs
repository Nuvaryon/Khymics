using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只赋一次、值是数值 / 字串字面量、之后从未改写的局部，把字面量回填到各个读处并删掉声明。
///
/// clang 会把多处出现的同一个常量放进常量池、装进一个寄存器复用（<c>fmov d8, #500.0</c> 然后
/// 十几处 <c>str d8</c>），结构化之后就成了 <c>double num = 500.0;</c> 加一串 <c>num</c>。源码里写的是
/// 字面量本身。单次使用的已经由 <see cref="ExpressionInliningPass"/> 内联，这里补多次使用的那一类。
/// 只动纯读：被当赋值目标、<c>++</c>/<c>--</c> 操作数、byref 实参的都算改写，不碰。
///
/// 赋了不止一次、但每次都是同一个字面量（值与类型都相同）的局部同理：clang 把各臂里同一个常数实参合并成汇合处的 φ
/// （ChainOffer.RefreshChainState 三个臂里都是 <c>text3 = "%"</c>，汇合处 <c>text2.Replace(text3, text)</c>）。
/// 每次读时 C# 都能证明已赋值（<see cref="StructuredDefiniteAssignment"/>），读到的就只能是那个字面量。声明占位
/// （<c>v = Uninitialized()</c>）不算写——它发射成不带初值的声明，定值分析也不把它当写。
/// </summary>
public sealed class StructuredConstantLocalPropagationPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);

        var state = new Scan();
        state.Block(body, []);
        // 没有读的常量写不是这里的事（留给 UnusedAssign 按它的规矩判）。
        var propagate = state.Constants
            .Where(entry => state.Writes.GetValueOrDefault(entry.Key) == 1
                && state.Reads.GetValueOrDefault(entry.Key) > 0
                && !state.Mutated.Contains(entry.Key)
                && !state.ReadOutsideDominance.Contains(entry.Key))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
        var repeated = state.Constants
            .Where(entry => state.Writes.GetValueOrDefault(entry.Key) > 1
                && state.Reads.GetValueOrDefault(entry.Key) > 0
                && !state.Mutated.Contains(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
        if (repeated.Count > 0)
        {
            var unproven = StructuredDefiniteAssignment.Unproven(body, repeated, out var supported);
            foreach (var id in supported ? repeated.Except(unproven) : [])
            {
                propagate[id] = state.Constants[id];
            }
        }

        if (propagate.Count == 0)
        {
            return body;
        }

        return RewriteBlock(body, propagate);
    }

    /// <summary>
    /// 一遍扫描：每个局部的写次数、首个字面量写、被改写的、以及"有读不在写的支配范围内"的。
    /// 支配按结构判：写在块 B 第 i 句，读必须落在 B 的第 j 句（j &gt; i）之内（含嵌套），
    /// 且第 i 句之后到读之间没有 goto 的落点（从标签进来的路径没走过那句写）。
    /// 循环里先读后写、写在 if 一臂而读在另一臂 / 之后，都不算被支配。
    /// </summary>
    private sealed class Scan
    {
        public Dictionary<int, int> Writes { get; } = [];

        public Dictionary<int, SemanticExpression.Constant> Constants { get; } = [];

        public HashSet<int> Mutated { get; } = [];

        public HashSet<int> ReadOutsideDominance { get; } = [];

        public Dictionary<int, int> Reads { get; } = [];

        private readonly Dictionary<int, (StructuredStatement.Block Block, int Index)> _writeSite = [];

        public void Block(StructuredStatement.Block block, List<(StructuredStatement.Block Block, int Index)> path)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                path.Add((block, index));
                Statement(block.Statements[index], path);
                path.RemoveAt(path.Count - 1);
            }
        }

        private void Statement(StructuredStatement statement, List<(StructuredStatement.Block Block, int Index)> path)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }:
                    Semantic(semantic, path);
                    break;
                case StructuredStatement.Block block:
                    Block(block, path);
                    break;
                case StructuredStatement.If conditional:
                    Expression(conditional.Condition, path);
                    Block(conditional.Then, path);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise, path);
                    }

                    break;
                case StructuredStatement.While loop:
                    // 条件在体之后也会再算：先按体扫，再扫条件，才能发现"循环里先读后写"。
                    Expression(loop.Condition, path);
                    Block(loop.Body, path);
                    Expression(loop.Condition, path);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body, path);
                    Expression(loop.Condition, path);
                    Block(loop.Body, path);
                    break;
                case StructuredStatement.For loop:
                    if (loop.Initializer.Target is SemanticExpression.Local induction)
                    {
                        Mutated.Add(induction.Id);
                    }

                    Semantic(loop.Initializer, path);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            if (extra.Target is SemanticExpression.Local extraInit)
                            {
                                Mutated.Add(extraInit.Id);
                            }

                            Semantic(extra, path);
                        }
                    }

                    Expression(loop.Condition, path);
                    Block(loop.Body, path);
                    Semantic(loop.Iterator, path);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            if (extra.Target is SemanticExpression.Local extraStep)
                            {
                                Mutated.Add(extraStep.Id);
                            }

                            Semantic(extra, path);
                        }
                    }

                    Expression(loop.Condition, path);
                    break;
                case StructuredStatement.ForEach loop:
                    Expression(loop.Collection, path);
                    if (loop.Item is { } item)
                    {
                        Mutated.Add(item.Id);
                    }

                    Block(loop.Body, path);
                    break;
                case StructuredStatement.Using scope:
                    Expression(scope.Initializer, path);
                    Mutated.Add(scope.Resource.Id);
                    Block(scope.Body, path);
                    break;
                case StructuredStatement.GotoCase { CaseValue: { } label }:
                    Expression(label, path);
                    break;
                case StructuredStatement.Switch selection:
                    Expression(selection.Selector, path);
                    foreach (var caseItem in selection.Cases)
                    {
                        Block(caseItem.Body, path);
                    }

                    Block(selection.Default, path);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body, path);
                    foreach (var clause in guarded.AllCatches())
                    {
                        if (clause.Exception is { } ex)
                        {
                            Mutated.Add(ex.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            Expression(filter, path);
                        }

                        Block(clause.Body, path);
                    }

                    if (guarded.EffectiveFinally is { } fin)
                    {
                        Block(fin, path);
                    }

                    break;
            }
        }

        private void Semantic(SemanticStatement statement, List<(StructuredStatement.Block Block, int Index)> path)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                // 声明占位不是写（发射成不带初值的声明）。
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 })
                {
                    return;
                }

                Expression(assign.Value, path);
                Writes[target.Id] = Writes.GetValueOrDefault(target.Id) + 1;
                if (assign.Value is SemanticExpression.Constant { Value: not null } constant
                    && IsLiteralValue(constant.Value)
                    && !Constants.ContainsKey(target.Id)
                    && path.Count > 0)
                {
                    Constants[target.Id] = constant;
                    _writeSite[target.Id] = path[^1];
                }
                else if (assign.Value is not SemanticExpression.Constant again
                    || !Constants.TryGetValue(target.Id, out var first)
                    || !Equals(first.Value, again.Value)
                    || CSharpTypeRenderer.RenderName(first.Type) != CSharpTypeRenderer.RenderName(again.Type))
                {
                    Mutated.Add(target.Id);
                }

                return;
            }

            switch (statement)
            {
                case SemanticStatement.Assign other:
                    Expression(other.Target, path);
                    Expression(other.Value, path);
                    break;
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var argument in store.Arguments)
                    {
                        Expression(argument, path);
                    }

                    break;
                default:
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        Expression(expression, path);
                        break;
                    }

                    break;
            }
        }

        /// <summary>读：记下不在写支配范围内的；被 <c>++</c>/<c>--</c>、byref 实参、lambda 体内改写的算改写。</summary>
        private void Expression(SemanticExpression expression, List<(StructuredStatement.Block Block, int Index)> path)
        {
            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                switch (node)
                {
                    case SemanticExpression.Local local:
                        Reads[local.Id] = Reads.GetValueOrDefault(local.Id) + 1;
                        if (!Dominated(local.Id, path))
                        {
                            ReadOutsideDominance.Add(local.Id);
                        }

                        break;
                    case SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec", Operand: SemanticExpression.Local operand }:
                        Mutated.Add(operand.Id);
                        break;
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }:
                        Mutated.Add(addrLocal.Id);
                        break;
                    case SemanticExpression.Call call:
                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (call.Arguments[index] is SemanticExpression.Local byRef
                                && (call.ParameterTypes.IsDefaultOrEmpty || index >= call.ParameterTypes.Length
                                    ? byRef.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                                    : call.ParameterTypes[index] is TypeConstraint.ManagedByRef))
                            {
                                Mutated.Add(byRef.Id);
                            }
                        }

                        break;
                    case SemanticExpression.NewObject created:
                        for (var index = 0; index < created.Arguments.Length; index++)
                        {
                            if (created.Arguments[index] is SemanticExpression.Local byRef
                                && !created.ParameterTypes.IsDefaultOrEmpty
                                && index < created.ParameterTypes.Length
                                && created.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                            {
                                Mutated.Add(byRef.Id);
                            }
                        }

                        break;
                    case SemanticExpression.Lambda lambda:
                        if (lambda.StructuredBody is { } structuredLambda)
                        {
                            foreach (var captured in StructuredExpressionWalk.All(structuredLambda).OfType<SemanticExpression.Local>())
                            {
                                Mutated.Add(captured.Id);
                            }
                        }
                        else
                        {
                            foreach (var captured in lambda.BodyStatements
                                         .OfType<SemanticStatement.Assign>()
                                         .Select(item => item.Target)
                                         .OfType<SemanticExpression.Local>())
                            {
                                Mutated.Add(captured.Id);
                            }
                        }

                        break;
                }
            }
        }

        /// <summary>读点的路径要经过写所在的块、且在写那一句之后。写还没见到（读在前）也不算。</summary>
        private bool Dominated(int localId, List<(StructuredStatement.Block Block, int Index)> path)
        {
            // 还没见到字面量写就先读到了：读在写之前，不受支配（不是候选的局部记进去也无妨）。
            if (!_writeSite.TryGetValue(localId, out var site))
            {
                return false;
            }

            foreach (var (block, index) in path)
            {
                if (ReferenceEquals(block, site.Block))
                {
                    if (index <= site.Index)
                    {
                        return false;
                    }

                    // 写和读之间有 goto 的落点：别的路径从标签进来，没有走过那句写。
                    var labels = new List<string>();
                    for (var between = site.Index + 1; between <= index; between++)
                    {
                        StructuredLabels.CollectLabels(block.Statements[between], labels);
                    }

                    return labels.Count == 0;
                }
            }

            return false;
        }
    }

    private static bool IsLiteralValue(object value) =>
        value is string or double or float or long or ulong or int or uint or short or ushort or byte or sbyte or bool or char;

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, SemanticExpression.Constant> propagate)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local declared }
                }
                && propagate.ContainsKey(declared.Id))
            {
                continue;
            }

            output.Add(RewriteStatement(statement, propagate));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Constant> propagate)
    {
        SemanticExpression Substitute(SemanticExpression expression) =>
            expression is SemanticExpression.Local local && propagate.TryGetValue(local.Id, out var constant)
                ? constant with { Evidence = constant.Evidence.Union(local.Evidence) }
                : expression;

        SemanticStatement RewriteSemantic(SemanticStatement semantic) =>
            SemanticExpressionRewrite.StatementReads(semantic, Substitute);

        return statement switch
        {
            StructuredStatement.Semantic semantic => semantic with { Statement = RewriteSemantic(semantic.Statement) },
            StructuredStatement.Block nested => RewriteBlock(nested, propagate),
            StructuredStatement.If conditional => new StructuredStatement.If(
                SemanticExpressionRewrite.Expression(conditional.Condition, Substitute),
                RewriteBlock(conditional.Then, propagate),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, propagate) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)RewriteSemantic(loop.Initializer),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(init => (SemanticStatement.Assign)RewriteSemantic(init))],
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, Substitute),
                Iterator = (SemanticStatement.Assign)RewriteSemantic(loop.Iterator),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(iter => (SemanticStatement.Assign)RewriteSemantic(iter))],
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = SemanticExpressionRewrite.Expression(loop.Collection, Substitute),
                Body = RewriteBlock(loop.Body, propagate)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = SemanticExpressionRewrite.Expression(scope.Initializer, Substitute),
                Body = RewriteBlock(scope.Body, propagate)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = SemanticExpressionRewrite.Expression(selection.Selector, Substitute),
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, propagate) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, propagate)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, propagate),
                Handler = RewriteBlock(guarded.Handler, propagate),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? SemanticExpressionRewrite.Expression(f, Substitute) : null,
                        Body = RewriteBlock(clause.Body, propagate)
                    })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, propagate) : null
            },
            _ => statement
        };
    }
}
