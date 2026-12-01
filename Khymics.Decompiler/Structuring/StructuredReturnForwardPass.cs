using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 同一块里紧挨着的 <c>v = e; return v;</c> 写成 <c>return e;</c>。守卫子句定形（<see cref="StructuredReduceNestingPass"/>）
/// 会把汇合处的 <c>return v;</c> 抄进提前离开的那一臂，之后不再有内联：
/// <c>if (t == null) { flag = false; return flag; } … flag = a &amp; b; return flag;</c>，源码是 <c>return false;</c> / <c>return a &amp; b;</c>。
/// 返回之后这条路就结束了，这次写入不会再被读到；e 里读 v 读的是写入前的值，<c>return e</c> 求的正是它。
/// v 只认普通局部（out / ref 形参的写入调用方看得见）；try 里不动（finally / catch 可能读 v）；v 在 lambda 里出现的不动。
///
/// 同理推广到返回值里别的写法：<c>v = e; return R</c> 里 R 不读 v、e 既无副作用也不会抛时，这次写入是死的，删掉
/// （TaskCenterManager.AnyTasksReady 的 <c>num = (long)taskState; return taskState != 0;</c>）；R 只读一次 v、e 不会抛或 R 的其余部分不会抛时，
/// 把 e 代进 R（<c>num = 0; return num != 0;</c> → <c>return 0 != 0;</c>），两边都是整数常数的比较顺手算出来（<c>return false;</c>）。
/// </summary>
public sealed class StructuredReturnForwardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.Children(lambda).SelectMany(SemanticExpressionWalk.All))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        return DropOrphanDeclarations(Block(body, captured));
    }

    /// <summary>
    /// 只剩声明占位（<c>v = Uninitialized()</c> / <c>v = Default()</c>，作用域整理物化的声明）的局部——前推把它最后的用处去掉了——
    /// 占位一并删掉，否则发射出一句没人用的 <c>bool flag;</c>。这样的局部从来没人读，删掉不改行为。
    /// </summary>
    private static StructuredStatement.Block DropOrphanDeclarations(StructuredStatement.Block body)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        var placeholders = new Dictionary<int, int>();
        foreach (var statement in StructuredStatements(body))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 }
                    }
                })
            {
                placeholders[local.Id] = placeholders.GetValueOrDefault(local.Id) + 1;
            }
        }

        var orphans = placeholders.Where(item => counts.GetValueOrDefault(item.Key) == item.Value).Select(item => item.Key).ToHashSet();
        return orphans.Count == 0 ? body : Prune(body, orphans);
    }

    private static IEnumerable<StructuredStatement> StructuredStatements(StructuredStatement statement)
    {
        yield return statement;
        IEnumerable<StructuredStatement> children = statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => (StructuredStatement)item.Body), selection.Default],
            StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
            _ => []
        };
        foreach (var child in children.SelectMany(StructuredStatements))
        {
            yield return child;
        }
    }

    private static StructuredStatement.Block Prune(StructuredStatement.Block block, IReadOnlySet<int> orphans) =>
        block with
        {
            Statements =
            [
                .. block.Statements
                    .Where(statement => statement is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    } || !orphans.Contains(local.Id))
                    .Select(statement => statement switch
                    {
                        StructuredStatement.Block inner => Prune(inner, orphans),
                        StructuredStatement.If conditional => conditional with
                        {
                            Then = Prune(conditional.Then, orphans),
                            Else = conditional.Else is { } otherwise ? Prune(otherwise, orphans) : null
                        },
                        StructuredStatement.While loop => loop with { Body = Prune(loop.Body, orphans) },
                        StructuredStatement.DoWhile loop => loop with { Body = Prune(loop.Body, orphans) },
                        StructuredStatement.For loop => loop with { Body = Prune(loop.Body, orphans) },
                        StructuredStatement.ForEach loop => loop with { Body = Prune(loop.Body, orphans) },
                        StructuredStatement.Using scope => scope with { Body = Prune(scope.Body, orphans) },
                        StructuredStatement.Switch selection => selection with
                        {
                            Cases = [.. selection.Cases.Select(item => item with { Body = Prune(item.Body, orphans) })],
                            Default = Prune(selection.Default, orphans)
                        },
                        StructuredStatement.Try guarded => guarded with { Body = Prune(guarded.Body, orphans), Handler = Prune(guarded.Handler, orphans) },
                        _ => statement
                    })
            ]
        };

    private static StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlySet<int> captured)
    {
        var statements = block.Statements.Select(statement => Statement(statement, captured)).ToList();
        for (var index = statements.Count - 2; index >= 0; index--)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } assign
                }
                || statements[index + 1] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return { Value: var result } exit
                } semantic
                || captured.Contains(local.Id))
            {
                continue;
            }

            var occurrences = result is null ? 0 : SemanticExpressionWalk.All(result).Count(expression => expression is SemanticExpression.Local read && read.Id == local.Id);
            if (result is SemanticExpression.Local returned && returned.Id == local.Id
                || occurrences == 1
                    && !RequiresVariableStorage(result!, local.Id)
                    && (Quiet(value) || Quiet(result!, local.Id)))
            {
                var forwarded = SemanticExpressionMap.Map(result!, expression => expression is SemanticExpression.Local read && read.Id == local.Id ? value : Fold(expression));
                statements[index] = semantic with { Statement = exit with { Value = forwarded, Evidence = assign.Evidence } };
                statements.RemoveAt(index + 1);
            }
            else if (occurrences == 0 && Quiet(value))
            {
                statements.RemoveAt(index);
            }
        }

        return block with { Statements = [.. statements] };
    }

    /// <summary>
    /// 返回表达式里这个局部位于必须保持变量存储的位置（<c>ref</c> / <c>out</c> 实参、取址一元运算、值类型实例方法的接收者）：
    /// 代入字面量会造成 CS1510/ToPointer(null)（如 <c>byte[] bytes = null; return StructArrayToBytes(array, ref bytes, 0);</c>），
    /// 代入别的变量则会原地改写源变量。
    /// </summary>
    private static bool RequiresVariableStorage(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Call call =>
                call.Receiver is SemanticExpression.Local { Id: var recvId, Type: TypeConstraint.ManagedValue }
                    && recvId == localId
                    && call.InlinedAccessor != InlinedAccessorKind.Getter
                    && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                || !call.ParameterTypes.IsDefaultOrEmpty
                    && call.Arguments.Zip(call.ParameterTypes).Any(pair =>
                        pair.Second is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                        && pair.First is SemanticExpression.Local { Id: var argId }
                        && argId == localId),
            SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created =>
                created.Arguments.Zip(created.ParameterTypes).Any(pair =>
                    pair.Second is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                    && pair.First is SemanticExpression.Local { Id: var argId }
                    && argId == localId),
            SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local { Id: var opId } } =>
                opId == localId,
            _ => false
        });

    /// <summary>
    /// 既无副作用也不会抛的值：字面量、局部、形参、值类型局部 / 形参上的字段、零值占位，以及它们的宽度转换、数值转换与不会抛的运算
    /// （整数除 / 取余会抛，不算）。<paramref name="except"/> 那个局部的出现不看（它就是要被代换的位置）。
    /// </summary>
    private static bool Quiet(SemanticExpression expression, int except = -1) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter => true,
            SemanticExpression.Local => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => Quiet(inner, except),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local or SemanticExpression.Parameter } field =>
                field.Receiver.Type is TypeConstraint.ManagedValue,
            SemanticExpression.Unary { Operator: "cast" } unary => unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum && Quiet(unary.Operand, except),
            SemanticExpression.Unary unary => unary.Operator is not ("&" or "ref" or "out") && Quiet(unary.Operand, except),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" } binary =>
                binary.Type is TypeConstraint.Float && Quiet(binary.Left, except) && Quiet(binary.Right, except),
            SemanticExpression.Binary binary => Quiet(binary.Left, except) && Quiet(binary.Right, except),
            _ => false
        };

    /// <summary>两侧都是整数常数（可带宽度转换）的比较算出来。</summary>
    private static SemanticExpression Fold(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" } comparison
            || !SemanticConstants.TryInt64(Unwrap(comparison.Left), out var left)
            || !SemanticConstants.TryInt64(Unwrap(comparison.Right), out var right)
            || Unwrap(comparison.Left) is SemanticExpression.Constant { Value: float or double }
            || Unwrap(comparison.Right) is SemanticExpression.Constant { Value: float or double })
        {
            return expression;
        }

        var truth = comparison.Operator switch
        {
            "==" => left == right,
            "!=" => left != right,
            "<" => left < right,
            "<=" => left <= right,
            ">" => left > right,
            _ => left >= right
        };
        return new SemanticExpression.Constant(truth, new TypeConstraint.Integer(1, Signedness.Unsigned, comparison.Evidence), comparison.Evidence);
    }

    private static SemanticExpression Unwrap(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" } unary
            ? Unwrap(unary.Operand)
            : expression;

    private static StructuredStatement Statement(StructuredStatement statement, IReadOnlySet<int> captured) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, captured),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, captured),
                Else = conditional.Else is { } otherwise ? Block(otherwise, captured) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, captured) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, captured) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, captured) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, captured) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, captured) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, captured) })],
                Default = Block(selection.Default, captured)
            },
            _ => statement
        };
}
