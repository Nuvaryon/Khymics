using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 方法头上把形参 / 局部原样抄一份的别名写回原名。被调方要跨调用保住形参时，clang 把它从 x1 抄进 callee-saved 的 x20，
/// 两个寄存器各被用到一次就成了两个局部：TaskCenterManager.AnyTasksReady 的 <c>int type_id2 = type_id; … tasksMaxCount[type_id2] …</c>，
/// 源码只有 <c>type_id</c>（g3 这种拷贝有两百多处）。
///
/// 方法体顶层的 <c>b = a;</c>：a 是从没被写过的形参，或只在这句之前的顶层赋过一次的局部；b 只有这一次定义、这句之前没被读；
/// 两者都没被取址 / 按引用传出；类型写法相同。顶层语句按顺序执行（方法里没有标签 / goto），这次拷贝支配 b 之后的每次读，
/// 而 a 从此不再变，所以 b 处处等于 a：读 b 换成读 a，拷贝删掉。
/// </summary>
public sealed class StructuredAliasCopyPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (StructuredLabels.ContainsJumpOrLabel(body))
        {
            return body;
        }

        var writes = new Writes();
        writes.Statement(body);
        SemanticAliasing.CollectAliased(
            body,
            AliasPinOptions.ForStructuringAliasPinning,
            writes.Taken,
            writes.Parameters,
            excludeLambdaOwnParams: false);
        var lambdaLocals = new HashSet<int>(
            StructuredExpressionWalk.All(body)
                .OfType<SemanticExpression.Lambda>()
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id));
        var aliases = new Dictionary<int, SemanticExpression>();
        var copies = new HashSet<int>();
        for (var index = 0; index < body.Statements.Length; index++)
        {
            if (body.Statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var source }
                }
                || writes.Definitions.GetValueOrDefault(copy.Id) != 1
                || writes.Taken.Contains(copy.Id)
                || !Stable(source, writes, body, index)
                || (source is SemanticExpression.Parameter && (!context.FuseParameterLocals || lambdaLocals.Contains(copy.Id)))
                || CSharpTypeRenderer.RenderName(copy.Type) != CSharpTypeRenderer.RenderName(source.Type)
                || body.Statements.Take(index).Any(statement => Reads(statement, copy.Id)))
            {
                continue;
            }

            aliases[copy.Id] = source is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var earlier) ? earlier : source;
            copies.Add(index);
        }

        if (aliases.Count == 0)
        {
            return body;
        }

        var kept = body with { Statements = [.. body.Statements.Where((_, index) => !copies.Contains(index))] };
        return StructuredExpressionMap.Map(kept, expression =>
            expression is SemanticExpression.Local read && aliases.TryGetValue(read.Id, out var original) ? original : expression);
    }

    /// <summary>a 从这句起不再变：没被写过的形参，或只在这句之前的顶层赋过一次（本身不是别的形参 / 局部的别名链之外的东西）的局部。</summary>
    private static bool Stable(SemanticExpression source, Writes writes, StructuredStatement.Block body, int index) =>
        source switch
        {
            SemanticExpression.Parameter parameter => !writes.Parameters.Contains(parameter.Index),
            SemanticExpression.Local local => writes.Definitions.GetValueOrDefault(local.Id) == 1
                && !writes.Taken.Contains(local.Id)
                && body.Statements.Take(index).Any(statement => statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local defined }
                } && defined.Id == local.Id),
            _ => false
        };

    private static bool Reads(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local local && local.Id == id);

    /// <summary>全树里的写：局部的整句定义次数（含 for 初值 / 步进、foreach / using / catch 声明的局部）、被写的形参、被取址或按引用传出的局部。</summary>
    private sealed class Writes
    {
        public Dictionary<int, int> Definitions { get; } = [];

        public HashSet<int> Parameters { get; } = [];

        public HashSet<int> Taken { get; } = [];

        public void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Semantic(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        Statement(child);
                    }

                    break;
                case StructuredStatement.If conditional:
                    Expressions(conditional.Condition);
                    Statement(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Statement(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Expressions(loop.Condition);
                    Statement(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Expressions(loop.Condition);
                    Statement(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Semantic(extra);
                        }
                    }

                    Expressions(loop.Condition);
                    Semantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Semantic(extra);
                        }
                    }

                    Statement(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Define(loop.Item);
                    Expressions(loop.Collection);
                    Statement(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Define(scope.Resource);
                    Expressions(scope.Initializer);
                    Statement(scope.Body);
                    break;
                case StructuredStatement.GotoCase jumped:
                    Expressions(jumped.CaseValue);
                    break;
                case StructuredStatement.Switch selection:
                    Expressions(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        foreach (var match in item.Matches)
                        {
                            Expressions(match);
                        }

                        Statement(item.Body);
                    }

                    Statement(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Define(guarded.Exception);
                    Statement(guarded.Body);
                    Statement(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            Define(clause.Exception);
                            Expressions(clause.Filter);
                            Statement(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Statement(fin);
                    }

                    break;
            }
        }

        private void Semantic(SemanticStatement? statement)
        {
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                var root = target;
                while (root is SemanticExpression.Field { Receiver: { } receiver })
                {
                    root = receiver;
                }

                switch (root)
                {
                    case SemanticExpression.Local local when ReferenceEquals(root, target):
                        Define(local);
                        break;
                    case SemanticExpression.Local local:
                        // 往值类型局部的字段里写也改了它。
                        Define(local);
                        Taken.Add(local.Id);
                        break;
                    case SemanticExpression.Parameter parameter:
                        Parameters.Add(parameter.Index);
                        break;
                }
            }

            if (statement is not null)
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    Expressions(root);
                }
            }
        }

        private void Define(SemanticExpression? expression)
        {
            if (expression is SemanticExpression.Local local)
            {
                Definitions[local.Id] = Definitions.GetValueOrDefault(local.Id) + 1;
            }
        }

        /// <summary>取址 / ref / out、按引用或传法不明传出、作值类型方法接收者（可能改写 this）的局部与形参都算被写。</summary>
        private void Expressions(SemanticExpression? expression)
        {
            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                switch (item)
                {
                    case SemanticExpression.Unary unary
                        when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary):
                        Mark(unary.Operand);
                        break;
                    case SemanticExpression.AddressOf addressOf:
                        Mark(addressOf.Target);
                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { Type: TypeConstraint.ManagedValue } receiver && call.InlinedAccessor != InlinedAccessorKind.Getter)
                        {
                            Mark(receiver);
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (call.ParameterTypes.IsDefault
                                || index >= call.ParameterTypes.Length
                                || call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                            {
                                if (call.Arguments[index] is SemanticExpression.Local or SemanticExpression.Parameter)
                                {
                                    Mark(call.Arguments[index]);
                                }
                            }
                        }

                        break;
                    case SemanticExpression.Lambda lambda:
                        // lambda 里对外层局部的写同样算。
                        foreach (var nested in lambda.BodyStatements)
                        {
                            Semantic(nested);
                        }

                        if (lambda.StructuredBody is { } structuredBody)
                        {
                            Statement(structuredBody);
                        }

                        break;
                }
            }
        }

        private void Mark(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    Taken.Add(local.Id);
                    break;
                case SemanticExpression.Parameter parameter:
                    Parameters.Add(parameter.Index);
                    break;
            }
        }
    }
}
