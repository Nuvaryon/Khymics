using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环前提出来的上界局部折回 for 条件：<c>n = arr.Length; for (i = 0; i &lt; n; i++)</c> → <c>for (i = 0; i &lt; arr.Length; i++)</c>。
///
/// Roslyn 不会把条件里的 <c>arr.Length</c> / <c>list.Count</c> 提进局部（每一圈照读），局部是 LLVM 循环不变量外提、或入口守卫读出来的那份
/// （MenuShop.RefreshShop、BombMul、ObjectController，源码都是 <c>i &lt; arr.Length</c>）。判据：上界局部在整个方法里只出现在紧挨着的这句定义
/// 和这条 for 的条件里；定义是 <c>Length</c> / <c>Count</c> 这种上界读；它在循环里不变——数组长度只要数组引用不变（根局部不写，读的是字段时
/// 链上的字段不写、体里没有调用），别的（<c>list.Count</c>）还要求体里没有调用。调用（<c>Random.Range(…)</c>）每一圈求一次就不是同一个值，不折。
/// <para>
/// 折完之后入口守卫可能正好是首轮条件：<c>if (arr.Length &gt;= 1) { for (i = 0; i &lt; arr.Length; i++) … }</c>（守卫里原来还夹着
/// <c>n = arr.Length</c>，for 那一趟拆不掉守卫——SplineComputer.UnsetPointsDirty）。守卫没有 else、里面只有这条 for、初值是常数 c0、
/// 条件是 <c>i &lt; E</c>，守卫是同一个 E 与 c0 + 1 的有符号比较（<c>E &gt;= c0 + 1</c>、<c>E &gt; c0</c>、<c>c0 &lt; E</c>、<c>c0 + 1 &lt;= E</c>），
/// E 是没有副作用的读：守卫拆掉，for 的首轮测试就是它。
/// </para>
/// </summary>
public sealed class StructuredHoistedBoundPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var folded = RewriteBlock(body, StructuredExpressionWalk.CountLocals(body));
        var liveness = new StructuredLiveness(folded);
        return UnwrapGuards(folded, liveness);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, IReadOnlyDictionary<int, int> counts)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => RewriteBlock(child, counts)))
            .ToList();
        for (var index = 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.For loop
                || loop.Condition is not SemanticExpression.Binary { Right: SemanticExpression.Local { Id: var boundId } })
            {
                continue;
            }

            // 定义与 for 之间可以夹着只在寄存器上算、不写上界读的局部的赋值（BombManager 的 `double num6 = 50L;`）。
            var definition = index - 1;
            while (definition >= 0 && IsRegisterAssignment(statements[definition], boundId))
            {
                definition--;
            }

            if (definition < 0
                || statements[definition] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local bound, Value: var value }
                }
                || counts.GetValueOrDefault(bound.Id) != 2
                || statements.Skip(definition + 1).Take(index - definition - 1).Any(between =>
                    SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(read => StructuredLocalWrites.Writes(between, read.Id)))
                || loop.Initializer.Target is not SemanticExpression.Local iterator
                || loop.Condition is not SemanticExpression.Binary { Operator: "<" or "<=" } compare
                || compare.Left is not SemanticExpression.Local { Id: var counter }
                || counter != iterator.Id
                || compare.Right is not SemanticExpression.Local { Id: var tested }
                || tested != bound.Id
                || !IsBoundRead(value)
                || !Invariant(value, loop))
            {
                continue;
            }

            statements[index] = loop with { Condition = compare with { Right = value } };
            statements.RemoveAt(definition);
            index--;
        }

        return statements.Count == block.Statements.Length && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? block
            : StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement.Block UnwrapGuards(StructuredStatement.Block block, StructuredLiveness liveness)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        var changed = false;
        foreach (var original in block.Statements)
        {
            var mapped = StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => UnwrapGuards(child, liveness));
            if (mapped is StructuredStatement.If
                {
                    Then.Statements: [StructuredStatement.For guarded]
                } guard
                && guard.Else is null or { Statements.IsEmpty: true }
                && GuardIsFirstTest(guard.Condition, guarded, original, liveness))
            {
                statements.Add(guarded);
                changed = true;
                continue;
            }

            if (!ReferenceEquals(mapped, original))
            {
                changed = true;
            }

            statements.Add(mapped);
        }

        return changed ? StructuredStatementFactory.Block(statements) : block;
    }

    /// <summary>给别的局部赋一个只在寄存器上算的值（常量、非 byref 局部/形参与它们的运算）：不读写内存、不调用、不碰 <paramref name="boundId"/>。</summary>
    private static bool IsRegisterAssignment(StructuredStatement statement, int boundId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
        }
        && target.Id != boundId
        && SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div =>
                div.Operator is "/" or "%" or "div" or "rem" && div.Type is TypeConstraint.Float,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*"),
            _ => false
        })
        && !SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local { Id: var id } && id == boundId);

    private static bool GuardIsFirstTest(
        SemanticExpression guard,
        StructuredStatement.For loop,
        StructuredStatement originalGuard,
        StructuredLiveness liveness)
    {
        if (!loop.ExtraInitializers.IsDefaultOrEmpty
            || loop.Initializer is not { Target: SemanticExpression.Local iterator, Value: SemanticExpression.Constant start }
            || liveness.LiveAfter(originalGuard, iterator.Id)
            || !Semantics.SemanticConstants.TryInt64(start, out var first)
            || first == long.MaxValue
            || loop.Condition is not SemanticExpression.Binary { Operator: "<", Left: SemanticExpression.Local counter, Right: var bound }
            || counter.Id != iterator.Id
            || !IsSideEffectFree(bound)
            || SemanticExpressionWalk.All(bound).Any(node => node is SemanticExpression.Local { Id: var id } && id == iterator.Id)
            || guard is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } test
            || !IsSignedComparison(test))
        {
            return false;
        }

        // 都化成「E 与常数 k」：E ≥ c0 + 1 等价的四种写法。
        return (test.Operator, test.Left, test.Right) switch
        {
            (">=", var left, SemanticExpression.Constant k) => Same(left, bound) && Value(k) == first + 1,
            (">", var left, SemanticExpression.Constant k) => Same(left, bound) && Value(k) == first,
            ("<", SemanticExpression.Constant k, var right) => Same(right, bound) && Value(k) == first,
            ("<=", SemanticExpression.Constant k, var right) => Same(right, bound) && Value(k) == first + 1,
            _ => false
        };

        static long? Value(SemanticExpression.Constant constant) =>
            Semantics.SemanticConstants.TryInt64(constant, out var value) ? value : null;

        static bool Same(SemanticExpression left, SemanticExpression right) => StructuralEquality.Equal(left, right);
    }

    /// <summary>有符号整数比较：两侧都是明确的有符号整数。</summary>
    private static bool IsSignedComparison(SemanticExpression.Binary compare) =>
        compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Signed }
        && compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Signed };

    /// <summary>读两遍与读一遍没有差别：非 byref 局部/形参、常量、字段 / 数组长度读与它们的纯运算，以及内联 getter 折回的调用。</summary>
    private static bool IsSideEffectFree(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div =>
                div.Operator is "/" or "%" or "div" or "rem" && div.Type is TypeConstraint.Float,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*"),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter } => true,
            _ => false
        });

    /// <summary><c>x.Length</c> / <c>x.Count</c>（字段，或不带实参的 getter），接收者是局部 / 形参 / 它们上的字段链。</summary>
    private static bool IsBoundRead(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Field { Key.Name: "Length" or "Count", IsStatic: false, Receiver: { } receiver } => IsPath(receiver),
            SemanticExpression.Call { DisplayName: "get_Length" or "get_Count" or "Length" or "Count", Arguments.IsDefaultOrEmpty: true, Receiver: { } receiver } =>
                IsPath(receiver),
            _ => false
        };

    private static bool IsPath(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPath(receiver),
            SemanticExpression.Field { IsStatic: true } => true,
            _ => false
        };

    /// <summary>
    /// 循环里（体、步进）上界不变：读到的局部不写；读到的字段不写（也没有经指针的存储）；数组长度之外的上界、或数组引用来自字段时，
    /// 还要求体里没有调用——被调方能改任何字段、任何集合。内联 getter 折回的调用只是一次字段读，不算。
    /// </summary>
    private static bool Invariant(SemanticExpression value, StructuredStatement.For loop)
    {
        var reads = SemanticExpressionWalk.All(value).ToList();
        if (reads.OfType<SemanticExpression.Local>().Any(local => StructuredLocalWrites.Writes(loop, local.Id))
            || reads.OfType<SemanticExpression.Parameter>().Any(param => StructuredLocalWrites.Writes(loop, expr => expr is SemanticExpression.Parameter other && other.Index == param.Index)))
        {
            return false;
        }

        var fields = reads.OfType<SemanticExpression.Field>().Select(field => field.Key)
            .Concat(reads.OfType<SemanticExpression.Call>().Select(call => call.InlinedField).OfType<Model.FieldKey>())
            .ToHashSet();
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(loop, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        var arrayLength = value is SemanticExpression.Field
            {
                Key.Name: "Length",
                Receiver: var arrayReceiver and (SemanticExpression.Local or SemanticExpression.Parameter)
            } length
            && (length.Key.DeclaringType is { Namespace: "System", Name: "Array" }
                || ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1)
            && arrayReceiver switch
            {
                SemanticExpression.Local loc => !aliasedLocals.Contains(loc.Id),
                SemanticExpression.Parameter param => !aliasedParams.Contains(param.Index),
                _ => false
            };
        var headerExpressions = SemanticExpressionWalk.All(loop.Initializer)
            .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.All))
            .Concat(SemanticExpressionWalk.All(loop.Iterator))
            .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.All));
        if (!arrayLength
            && StructuredExpressionWalk.All(loop.Body).Concat(headerExpressions).Any(IsCall))
        {
            return false;
        }

        var written = false;
        VisitHeader(loop.Initializer);
        if (!loop.ExtraInitializers.IsDefaultOrEmpty)
        {
            foreach (var extraInit in loop.ExtraInitializers)
            {
                VisitHeader(extraInit);
            }
        }

        VisitHeader(loop.Iterator);
        if (!loop.ExtraIterators.IsDefaultOrEmpty)
        {
            foreach (var extraIter in loop.ExtraIterators)
            {
                VisitHeader(extraIter);
            }
        }

        Visit(loop.Body);
        return !written;

        void VisitHeader(SemanticStatement inner)
        {
            if (inner is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                || inner is SemanticStatement.Assign { Target: SemanticExpression.Dereference }
                || inner is SemanticStatement.Assign { Target: SemanticExpression.Field writtenField }
                    && fields.Contains(writtenField.Key))
            {
                written = true;
            }
        }

        void Visit(StructuredStatement statement)
        {
            // 块的「子块」就是它自己：直接走里面的语句。
            if (statement is StructuredStatement.Block block)
            {
                foreach (var item in block.Statements)
                {
                    Visit(item);
                }

                return;
            }

            if (statement is StructuredStatement.Semantic { Statement: var inner }
                && (inner is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                    || inner is SemanticStatement.Assign { Target: SemanticExpression.Dereference }
                    || inner is SemanticStatement.Assign { Target: SemanticExpression.Field writtenField }
                        && fields.Contains(writtenField.Key)))
            {
                written = true;
            }

            StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
            {
                Visit(child);
                return child;
            });
        }
    }

    private static bool IsCall(SemanticExpression node) =>
        node is SemanticExpression.Call { InlinedAccessor: not InlinedAccessorKind.Getter }
            or SemanticExpression.NewObject
            or SemanticExpression.Lambda
        || node is SemanticExpression.RuntimeIntrinsic intrinsic
            && !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
            && !intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal);
}
