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
        if (!context.AllowSingleUseInlining)
        {
            return body;
        }
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.Children(lambda).SelectMany(SemanticExpressionWalk.All))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        foreach (var sym in context.Semantic.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                captured.Add(sym.Id);
            }
        }

        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        return DropOrphanDeclarations(Block(body, captured, aliasedLocals, aliasedParams), captured);
    }

    /// <summary>
    /// 只剩声明占位（<c>v = Uninitialized()</c> / <c>v = Default()</c>，作用域整理物化的声明）的局部——前推把它最后的用处去掉了——
    /// 占位一并删掉，否则发射出一句没人用的 <c>bool flag;</c>。这样的局部从来没人读，删掉不改行为。
    /// </summary>
    private static StructuredStatement.Block DropOrphanDeclarations(StructuredStatement.Block body, IReadOnlySet<int> captured)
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

        var orphans = placeholders
            .Where(item => !captured.Contains(item.Key) && counts.GetValueOrDefault(item.Key) == item.Value)
            .Select(item => item.Key)
            .ToHashSet();
        return orphans.Count == 0 ? body : Prune(body, orphans);
    }

    private static IEnumerable<StructuredStatement> StructuredStatements(StructuredStatement statement)
    {
        yield return statement;
        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements.SelectMany(StructuredStatements))
            {
                yield return child;
            }

            yield break;
        }

        foreach (var child in StructuredBlocks.Children(statement).SelectMany(StructuredStatements))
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
                    .Select(statement => StructuredRewrite.MapBlocks(statement, inner => Prune(inner, orphans)))
            ]
        };

    private static StructuredStatement.Block Block(
        StructuredStatement.Block block,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        var statements = block.Statements.Select(statement => Statement(statement, captured, aliasedLocals, aliasedParams)).ToList();
        for (var index = statements.Count - 2; index >= 0; index--)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local,
                        Value: var value
                    } assign
                }
                || statements[index + 1] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return { Value: var result } exit
                } semantic
                || captured.Contains(local.Id)
                || value.Type is TypeConstraint.ManagedByRef)
            {
                continue;
            }

            var occurrences = result is null ? 0 : SemanticExpressionWalk.All(result).Count(expression => expression is SemanticExpression.Local read && read.Id == local.Id);
            if (result is SemanticExpression.Local returned && returned.Id == local.Id
                || occurrences == 1
                    && !RequiresVariableStorage(result!, local.Id)
                    && CanForward(assign, value, result!, local.Id, aliasedLocals, aliasedParams))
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

    private static bool CanForward(
        SemanticStatement.Assign assign,
        SemanticExpression value,
        SemanticExpression result,
        int localId,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        if (Quiet(value))
        {
            // value 无副作用不会抛，只要 result 里在求值 localId 前/同句不会改写 value 读到的局部或字段即可。
            if (Quiet(result, localId) && !(aliasedLocals.Contains(localId) && CanMutateAliases(result)))
            {
                return true;
            }

            return !(aliasedLocals.Contains(localId) && CanMutateAliases(result))
                && !MutatesReadOf(result, value, aliasedLocals, aliasedParams);
        }

        // value 可能有副作用或抛异常：必须保证 result 在最左求值路径上无条件先走到 localId 且其余部分安静、不读被 value 改写的位置。
        if (!Quiet(result, localId))
        {
            return false;
        }

        return !MutatesReadOf(assign, result, localId, aliasedLocals, aliasedParams);
    }

    private static bool MutatesReadOf(
        SemanticExpression mutatingExpr,
        SemanticExpression readExpr,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        var readLocals = SemanticExpressionWalk.All(readExpr).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var readParams = SemanticExpressionWalk.All(readExpr).OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
        var readsField = SemanticExpressionWalk.All(readExpr).Any(n => n is SemanticExpression.Field or SemanticExpression.ArrayElement);
        var mutatingStmt = new SemanticStatement.Expression(mutatingExpr, mutatingExpr.Evidence);
        if (readLocals.Any(id => StructuredLocalWrites.Writes(mutatingStmt, id))
            || readParams.Any(idx => StructuredLocalWrites.Writes(mutatingStmt, expr => expr is SemanticExpression.Parameter p && p.Index == idx)))
        {
            return true;
        }

        if ((readsField || readLocals.Any(aliasedLocals.Contains) || readParams.Any(aliasedParams.Contains))
            && CanMutateAliases(mutatingExpr))
        {
            return true;
        }

        return false;
    }

    private static bool MutatesReadOf(
        SemanticStatement.Assign assign,
        SemanticExpression result,
        int exceptLocalId,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        var readLocals = SemanticExpressionWalk.All(result)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .Where(id => id != exceptLocalId)
            .ToHashSet();
        var readParams = SemanticExpressionWalk.All(result)
            .OfType<SemanticExpression.Parameter>()
            .Select(p => p.Index)
            .ToHashSet();
        var valueStatement = new SemanticStatement.Expression(assign.Value, assign.Evidence);
        if (readLocals.Any(id => StructuredLocalWrites.Writes(assign.Value, id))
            || readParams.Any(idx => StructuredLocalWrites.Writes(valueStatement, expr => expr is SemanticExpression.Parameter p && p.Index == idx)))
        {
            return true;
        }

        return (readLocals.Any(aliasedLocals.Contains) || readParams.Any(aliasedParams.Contains))
            && CanMutateAliases(assign.Value);
    }

    private static bool CanMutateAliases(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(n =>
            n is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call) && call.InlinedAccessor != InlinedAccessorKind.Getter
            || n is SemanticExpression.NewObject created && !KnownPureCalls.IsPure(created)
            || n is SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.AddressOf or SemanticExpression.Dereference
            || n is SemanticExpression.RuntimeIntrinsic intrinsic && (SemanticAliasing.IsCallIntrinsic(intrinsic) || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
            || n is SemanticExpression.Unary u && (SemanticAliasing.IsAddressTakenUnary(u) || SemanticAliasing.IsMutatingUnary(u)));

    /// <summary>
    /// 返回表达式里这个局部位于必须保持变量存储的位置（<c>ref</c> / <c>out</c> 实参、取址、值类型实例方法的接收者、byref 局部）：
    /// 代入字面量会造成 CS1510/ToPointer(null)，代入别的变量则会原地改写源变量。
    /// </summary>
    private static bool RequiresVariableStorage(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Local { Id: var id, Type: TypeConstraint.ManagedByRef } => id == localId,
            SemanticExpression.AddressOf { Target: var target } =>
                SemanticExpressionWalk.All(target).Any(n => n is SemanticExpression.Local { Id: var id } && id == localId),
            SemanticExpression.Call call =>
                call.Receiver is SemanticExpression.Local { Id: var recvId, Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown }
                    && recvId == localId
                    && call.InlinedAccessor != InlinedAccessorKind.Getter
                    && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                || call.StructureReturn is SemanticExpression.Local { Id: var sretId } && sretId == localId
                || ContainsByRefLocalArg(call.Arguments, call.ParameterTypes, localId),
            SemanticExpression.NewObject created =>
                ContainsByRefLocalArg(created.Arguments, created.ParameterTypes, localId),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.StructureReturn is SemanticExpression.Local { Id: var sretId } && sretId == localId
                || (SemanticAliasing.IsCallIntrinsic(intrinsic) || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal))
                    && intrinsic.Arguments.Any(arg => arg is SemanticExpression.Local { Id: var argId } && argId == localId),
            SemanticExpression.Unary unary when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary) =>
                SemanticExpressionWalk.All(unary.Operand).Any(n => n is SemanticExpression.Local { Id: var opId } && opId == localId),
            _ => false
        });

    private static bool ContainsByRefLocalArg(
        System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
        System.Collections.Immutable.ImmutableArray<TypeConstraint> parameterTypes,
        int localId)
    {
        for (var i = 0; i < arguments.Length; i++)
        {
            if (arguments[i] is SemanticExpression.Local { Id: var argId } && argId == localId
                && SemanticAliasing.IsCallArgumentByRef(arguments[i], i, parameterTypes))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 既无副作用也不会抛的值：字面量、非 byref 局部 / 形参、值类型局部 / 形参上的字段、零值占位，以及它们的宽度转换、数值转换与不会抛的运算
    /// （整数除 / 取余会抛，不算）。<paramref name="except"/> ≥ 0 时不看该局部本身，同时拒绝短路运算和可能受副作用影响的字段读。
    /// </summary>
    private static bool Quiet(SemanticExpression expression, int except = -1) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local local => (except >= 0 && local.Id == except) || local.Type is not TypeConstraint.ManagedByRef,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => Quiet(inner, except),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local or SemanticExpression.Parameter } field =>
                except < 0 && field.Receiver.Type is TypeConstraint.ManagedValue,
            SemanticExpression.Unary { Operator: "cast" } unary =>
                unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum && Quiet(unary.Operand, except),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsAddressTakenUnary(unary)
                && !SemanticAliasing.IsMutatingUnary(unary)
                && unary.Operator is not ("unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && Quiet(unary.Operand, except),
            SemanticExpression.Binary { Operator: "&&" or "||" or "??" } when except >= 0 => false,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && Quiet(binary.Left, except)
                && Quiet(binary.Right, except),
            SemanticExpression.Binary binary => Quiet(binary.Left, except) && Quiet(binary.Right, except),
            _ => false
        };

    /// <summary>两侧都是整数常数（含截断/扩展转换）的比较算出来。</summary>
    private static SemanticExpression Fold(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } comparison
            || !EvaluateConstantInt64(comparison.Left, out var left)
            || !EvaluateConstantInt64(comparison.Right, out var right))
        {
            return expression;
        }

        var lt = UnwrapInteger(comparison.Left.Type);
        var rt = UnwrapInteger(comparison.Right.Type);
        bool unsigned;
        if (comparison.Operator.EndsWith('u'))
        {
            unsigned = true;
            if (lt is { Width: <= 32 } && rt is { Width: <= 32 })
            {
                left = (uint)left;
                right = (uint)right;
            }
        }
        else if ((lt is { Width: 64, Signedness: Signedness.Signed } && rt is { Width: 64, Signedness: Signedness.Unsigned })
            || (rt is { Width: 64, Signedness: Signedness.Signed } && lt is { Width: 64, Signedness: Signedness.Unsigned }))
        {
            return expression;
        }
        else if (lt is { Width: 64, Signedness: Signedness.Unsigned } && rt is { Width: < 64, Signedness: Signedness.Signed })
        {
            if (right < 0)
            {
                return expression;
            }

            unsigned = true;
        }
        else if (rt is { Width: 64, Signedness: Signedness.Unsigned } && lt is { Width: < 64, Signedness: Signedness.Signed })
        {
            if (left < 0)
            {
                return expression;
            }

            unsigned = true;
        }
        else if ((lt is { Width: 64, Signedness: Signedness.Unsigned } && rt is { Width: < 64, Signedness: Signedness.Unsigned })
            || (rt is { Width: 64, Signedness: Signedness.Unsigned } && lt is { Width: < 64, Signedness: Signedness.Unsigned }))
        {
            unsigned = true;
        }
        else
        {
            unsigned = lt is { Width: >= 32, Signedness: Signedness.Unsigned }
                && rt is { Width: >= 32, Signedness: Signedness.Unsigned };
        }

        var op = comparison.Operator.EndsWith('u') ? comparison.Operator[..^1] : comparison.Operator;
        var truth = op switch
        {
            "==" => left == right,
            "!=" => left != right,
            "<" => unsigned ? unchecked((ulong)left) < unchecked((ulong)right) : left < right,
            "<=" => unsigned ? unchecked((ulong)left) <= unchecked((ulong)right) : left <= right,
            ">" => unsigned ? unchecked((ulong)left) > unchecked((ulong)right) : left > right,
            _ => unsigned ? unchecked((ulong)left) >= unchecked((ulong)right) : left >= right
        };
        return new SemanticExpression.Constant(truth, new TypeConstraint.Integer(1, Signedness.Unsigned, comparison.Evidence), comparison.Evidence);
    }

    private static TypeConstraint.Integer? UnwrapInteger(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer => integer,
        TypeConstraint.Enum { Underlying: var underlying } => underlying,
        _ => null
    };

    private static bool EvaluateConstantInt64(SemanticExpression expression, out long value)
    {
        if (expression is SemanticExpression.Constant { Value: not (float or double) }
            && SemanticConstants.TryInt64(expression, out value))
        {
            var signedness = UnwrapInteger(expression.Type)?.Signedness ?? Signedness.Signed;
            value = MaskToType(value, expression.Type, forceUnsigned: signedness == Signedness.Unsigned, forceSigned: false);
            return true;
        }

        if (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                Operand: var operand
            } unary
            && EvaluateConstantInt64(operand, out var inner))
        {
            var masked = MaskToType(
                inner,
                operand.Type,
                forceUnsigned: unary.Operator is "zero_extend" or "uint_convert",
                forceSigned: unary.Operator == "sign_extend");
            value = MaskToType(
                masked,
                unary.Type,
                forceUnsigned: unary.Operator is "zero_extend" or "uint_convert",
                forceSigned: false);
            return true;
        }

        value = 0;
        return false;
    }

    private static long MaskToType(long value, TypeConstraint type, bool forceUnsigned, bool forceSigned)
    {
        if (UnwrapInteger(type) is not { Width: > 0 and <= 64 and var width, Signedness: var signedness })
        {
            return value;
        }

        if (width == 64)
        {
            return value;
        }

        var unsigned = forceUnsigned || (!forceSigned && signedness == Signedness.Unsigned);
        return unsigned
            ? value & ((1L << width) - 1)
            : (value << (64 - width)) >> (64 - width);
    }

    private static StructuredStatement Statement(
        StructuredStatement statement,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, captured, aliasedLocals, aliasedParams),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, captured, aliasedLocals, aliasedParams),
                Else = conditional.Else is { } otherwise ? Block(otherwise, captured, aliasedLocals, aliasedParams) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, captured, aliasedLocals, aliasedParams) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, captured, aliasedLocals, aliasedParams) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, captured, aliasedLocals, aliasedParams) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, captured, aliasedLocals, aliasedParams) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, captured, aliasedLocals, aliasedParams) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, captured, aliasedLocals, aliasedParams) })],
                Default = Block(selection.Default, captured, aliasedLocals, aliasedParams)
            },
            _ => statement
        };
}
