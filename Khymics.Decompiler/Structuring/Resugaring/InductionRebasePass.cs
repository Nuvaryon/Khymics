using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把循环变量的基准挪回源码的 0（寄存器分配常把索引和某个偏置合在一个寄存器里递增）：<c>for (int i = 4; i - 4 &lt; cards.Length; i++) { int num = i - 3; … cards[i - 4] … }</c> →
/// <c>for (int i = 0; i &lt; cards.Length; i++) { int num = i + 1; … cards[i] … }</c>（MenuGemsAdd、MenuShop、ObjectBender，源码都从 0 数）。
///
/// LLVM 的强度削减让计数器直接参与寻址：元素在 <c>base + 32 + 8i</c> = <c>base + 8(i + 4)</c>，计数器就成了 i + 4，还原出的下标、条件、
/// 实参都带着 <c>- 4</c>（16 字节元素是 2，int 数组是 8；轮转出来的还有 <c>k + 1 &lt; n</c>）。
/// 判据：初值是整数常数、步进只是 <c>k = k ± 常数</c>、条件一侧是 <c>k ± e</c> 另一侧不读 k；循环走完之后 k 不再被读——k 只在这条 for 里出现，
/// 或之后要用先整句重写（同一个寄存器局部常被下一条 for 接着当计数器）——、体里不写 k、体里没有标签 / goto（跳进跳出的路径看到的不是定基后的值）、
/// 没有 lambda（捕获的读不归这里改写）。改写是精确的：新计数器是 k + e，初值加 e，每处读 k 换成「新计数器 - e」再与外层的常数偏移合并，
/// 步进不变（模运算下 (j - e) ± s + e ≡ j ± s）。只在改完之后带常数偏移的读变少时改。
/// 循环之后同一块里还读 k（TournamentManager.AnyRankRewardReady 的 <c>for (; i + 1 &lt; n; i++) { if (a[i + 1] == 1) break; } return i + 1 &lt; n;</c>）
/// 也行：k 只出现在这一块里、循环之后不再写 k、那几句里没有标签和 lambda——循环之后 k 恒等于「新计数器 - e」，那几句的读一样换掉。
/// <para>
/// 条件里的计数器不带偏移、偏移只在体里（旋转回来的倒数循环 <c>for (int i = list.Count; i &gt; 0; i--) { int index = i - 1; … }</c>，
/// CoinsScreen.StepGemParticles，源码 <c>for (int i = list.Count - 1; i &gt;= 0; i--)</c>）时，偏移取体里出现最多的那个，且要有一处在体的顶层
/// （每一圈都算一次 k + e，新计数器的值原程序都算过）；初值不是常数时写成 <c>初值 + e</c>（仍只求值一次）。大小比较两边的常数合并
/// （<c>j + 1 &gt; 0</c> → <c>j &gt;= 0</c>）与 clang 一样不考虑有符号溢出：LSR 造出这个带偏移的计数器时就假定了计数器不回绕（nsw）。
/// </para>
/// </summary>
public sealed class InductionRebasePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, new Scope(StructuredExpressionWalk.CountLocals(body), new StructuredLiveness(body)));
    }

    /// <summary>整个方法里各局部的出现次数，以及原树上的活跃性。</summary>
    private sealed record Scope(IReadOnlyDictionary<int, int> Counts, StructuredLiveness Liveness);

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, Scope scope)
    {
        // 活跃性按原树里的语句对象查（体里的循环先改过，外层的 For 会是新对象）。
        var statements = block.Statements
            .Select(original => StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => RewriteBlock(child, scope)))
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.For loop
                || TryRebase(loop, block.Statements[index], scope, statements.Take(index).ToList(), statements.Skip(index + 1).ToList()) is not { } rebased)
            {
                continue;
            }

            // 循环变量在循环之后还要用时，for 前面留着一句同值的初值（声明放在循环外，for 的初值发射时省掉）：一起改成新初值。
            // 那句是前面最近一次写计数器的语句，其间不读它（读到的还是旧值，不能改）。
            var counterId = ((SemanticExpression.Local)loop.Initializer.Target).Id;
            var previous = index > 0 ? statements.FindLastIndex(index - 1, statement => StructuredExpressionWalk.CountLocals(statement).ContainsKey(counterId)) : -1;
            if (previous >= 0
                && statements[previous] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var declared }, Value: var initial } assign } semantic
                && declared == counterId
                && SameConstant(initial, loop.Initializer.Value))
            {
                statements[previous] = semantic with { Statement = assign with { Value = rebased.Loop.Initializer.Value } };
            }

            statements[index] = rebased.Loop;
            for (var after = index + 1; after < statements.Count && rebased.After is { } map; after++)
            {
                statements[after] = StructuredExpressionMap.Map(statements[after], map);
            }
        }

        return statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? block
            : StructuredStatementFactory.Block(statements);
    }

    private static bool SameConstant(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Constant && right is SemanticExpression.Constant
        && Semantics.SemanticConstants.TryInt64(left, out var a)
        && Semantics.SemanticConstants.TryInt64(right, out var b)
        && a == b;

    /// <summary>
    /// 循环之后的读也换（见类说明）：k 的全部出现都在这一块里，之后那几句不写 k、没有标签与 lambda。
    /// </summary>
    private static bool FollowingReadsRewritable(int counter, StructuredStatement loop, IReadOnlyList<StructuredStatement> before, IReadOnlyList<StructuredStatement> following, Scope scope)
    {
        var inBlock = StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(counter)
            + before.Sum(statement => StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(counter))
            + following.Sum(statement => StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(counter));
        return scope.Counts.GetValueOrDefault(counter) == inBlock
            && following.All(statement => !StructuredLocalWrites.Writes(statement, counter)
                && !HasJump(statement)
                && !StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Lambda));
    }

    private static (StructuredStatement.For Loop, Func<SemanticExpression, SemanticExpression>? After)? TryRebase(
        StructuredStatement.For loop,
        StructuredStatement original,
        Scope scope,
        IReadOnlyList<StructuredStatement> before,
        IReadOnlyList<StructuredStatement> following)
    {
        if (loop.Initializer is not { Target: SemanticExpression.Local counter, Value: var start }
            || !loop.ExtraInitializers.IsDefaultOrEmpty
            || !loop.ExtraIterators.IsDefaultOrEmpty
            || counter.Type is not TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned } integer
            || !IsStep(loop.Iterator, counter.Id)
            || loop.Condition is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "!=" } compare
            || compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || (Offset(compare.Left, counter.Id) is { } left ? (left, compare.Right)
                    : Offset(compare.Right, counter.Id) is { } right ? (right, compare.Left)
                    : IsCounter(compare.Left, counter.Id) && BodyShift(loop.Body, counter.Id) is { } fromLeft ? (fromLeft, compare.Right)
                    : IsCounter(compare.Right, counter.Id) && BodyShift(loop.Body, counter.Id) is { } fromRight ? (fromRight, compare.Left)
                    : default)
                is not ({ } shift, { } bound)
            || Reads(bound, counter.Id)
            || StructuredLocalWrites.Writes(loop.Body, counter.Id)
            || scope.Counts.GetValueOrDefault(counter.Id) != StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(counter.Id)
                && scope.Liveness.LiveAfter(original, counter.Id)
                && !FollowingReadsRewritable(counter.Id, loop, before, following, scope)
            || HasJump(loop.Body)
            || StructuredExpressionWalk.All(loop.Body).Any(node => node is SemanticExpression.Lambda)
            || RebasedStart(start, shift, counter, integer) is not { } rebasedStart)
        {
            return null;
        }

        // 旧计数器 = 新计数器 - shift：每处读先换成 j + (-shift)，再在外层的 ± 常数上合并（自底向上，父节点看到的已是换过的子节点）。
        SemanticExpression Map(SemanticExpression node)
        {
            if (node is SemanticExpression.Local { Id: var id } local && id == counter.Id)
            {
                return Shifted(local, -shift, local.Type);
            }

            if (node is SemanticExpression.Binary { Operator: "+" or "-", Right: SemanticExpression.Constant outer } binary
                && Delta(binary.Left, counter.Id) is { } shifted
                && Semantics.SemanticConstants.TryInt64(outer, out var amount))
            {
                return Shifted(shifted.Local, shifted.Delta + (binary.Operator == "+" ? amount : -amount), binary.Type);
            }

            if (node is SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant before } sum
                && Delta(sum.Right, counter.Id) is { } added
                && Semantics.SemanticConstants.TryInt64(before, out var amountBefore))
            {
                return Shifted(added.Local, added.Delta + amountBefore, sum.Type);
            }

            // 大小比较：k + d op c 写成 k op (c - d)（不考虑有符号溢出，见类注释）；c - d 放不进计数器的宽度就不合。
            // 对称情形：c op k + d 写成 k flip(op) (c - d)。
            // 合完之后 j > -1 写成 j >= 0（源码惯用写法）。
            if (node is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } relation
                && Delta(relation.Left, counter.Id) is { } moved
                && relation.Right is SemanticExpression.Constant limit
                && Semantics.SemanticConstants.TryInt64(limit, out var limitValue)
                && Fit(InWidth(limitValue, moved.Local) - moved.Delta, integer) is { } merged)
            {
                return relation.Operator == ">" && merged == -1
                    ? relation with { Operator = ">=", Left = moved.Local, Right = limit with { Value = Box(0, limit.Value) } }
                    : relation with { Left = moved.Local, Right = limit with { Value = Box(merged, limit.Value) } };
            }

            if (node is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } symmetricRelation
                && symmetricRelation.Left is SemanticExpression.Constant leftLimit
                && Delta(symmetricRelation.Right, counter.Id) is { } movedRight
                && Semantics.SemanticConstants.TryInt64(leftLimit, out var leftLimitValue)
                && Fit(InWidth(leftLimitValue, movedRight.Local) - movedRight.Delta, integer) is { } mergedLeft)
            {
                var flipped = FlipComparison(symmetricRelation.Operator);
                return flipped == ">" && mergedLeft == -1
                    ? symmetricRelation with { Operator = ">=", Left = movedRight.Local, Right = leftLimit with { Value = Box(0, leftLimit.Value) } }
                    : symmetricRelation with { Operator = flipped, Left = movedRight.Local, Right = leftLimit with { Value = Box(mergedLeft, leftLimit.Value) } };
            }

            // 另一侧也带常数偏移：k + d op e ± c 写成 k op e ± (c - d)，两边的常数约掉（LFTR 写回的上界一侧带着偏移，
            // g2 ScreenSpaceOutline 的 `for (j = 2; j < count + 1; j++) { … list[j - 1] … }` 定基成 `for (j = 1; j < count; j++)`）。
            if (node is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } shiftedRelation
                && Delta(shiftedRelation.Left, counter.Id) is { } shiftedCounter
                && shiftedRelation.Right is SemanticExpression.Binary { Operator: "+" or "-", Right: SemanticExpression.Constant extra } bounded
                && !Reads(bounded.Left, counter.Id)
                && Semantics.SemanticConstants.TryInt64(extra, out var extraValue))
            {
                var rest = (bounded.Operator == "+" ? extraValue : -extraValue) - shiftedCounter.Delta;
                if (rest == 0)
                {
                    return shiftedRelation with { Left = shiftedCounter.Local, Right = bounded.Left };
                }

                if (rest != long.MinValue && Fit(Math.Abs(rest), integer) is { } absRest)
                {
                    return shiftedRelation with
                    {
                        Left = shiftedCounter.Local,
                        Right = bounded with { Operator = rest > 0 ? "+" : "-", Right = extra with { Value = Box(absRest, extra.Value) } }
                    };
                }
            }

            if (node is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } symmetricShiftedRelation
                && symmetricShiftedRelation.Left is SemanticExpression.Binary { Operator: "+" or "-", Right: SemanticExpression.Constant symExtra } symBounded
                && !Reads(symBounded.Left, counter.Id)
                && Delta(symmetricShiftedRelation.Right, counter.Id) is { } symShiftedCounter
                && Semantics.SemanticConstants.TryInt64(symExtra, out var symExtraValue))
            {
                var rest = (symBounded.Operator == "+" ? symExtraValue : -symExtraValue) - symShiftedCounter.Delta;
                var flipped = FlipComparison(symmetricShiftedRelation.Operator);
                if (rest == 0)
                {
                    return symmetricShiftedRelation with { Operator = flipped, Left = symShiftedCounter.Local, Right = symBounded.Left };
                }

                if (rest != long.MinValue && Fit(Math.Abs(rest), integer) is { } absRest)
                {
                    return symmetricShiftedRelation with
                    {
                        Operator = flipped,
                        Left = symShiftedCounter.Local,
                        Right = symBounded with { Operator = rest > 0 ? "+" : "-", Right = symExtra with { Value = Box(absRest, symExtra.Value) } }
                    };
                }
            }

            // 相等比较两边同减一个常数仍是同一个真值（模运算下 k + d == c 当且仅当 k == c - d）：`if (j + 4 == 4)` 写成 `if (j == 0)`。
            if (node is SemanticExpression.Binary { Operator: "==" or "!=" } equality)
            {
                var onLeft = Delta(equality.Left, counter.Id);
                var offset = onLeft ?? Delta(equality.Right, counter.Id);
                var compared = (onLeft is not null ? equality.Right : equality.Left) as SemanticExpression.Constant;
                if (offset is { } found
                    && compared is not null
                    && Semantics.SemanticConstants.TryInt64(compared, out var value))
                {
                    return equality with
                    {
                        Left = found.Local,
                        Right = compared with { Value = Box(InWidth(value - found.Delta, found.Local), compared.Value) }
                    };
                }
            }

            return node;
        }

        var condition = SemanticExpressionMap.Map(loop.Condition, Map);
        var body = StructuredExpressionMap.Map(loop.Body, Map);
        // 改完从 0 数、条件也干净了（`for (int j = 1; j - 1 < n; j++) { a[j - 1] … a[j] … }` → `for (j = 0; j < n; j++) { a[j] … a[j + 1] … }`）：
        // 带偏移的读哪怕多几处也是源码的写法。
        var bare = new StructuredStatement.Block([], loop.Body.Evidence);
        // 已经从 0 数、条件也干净（`for (j = 0; j < n; j++) { a[j] … a[j + 1] … }`）：体里 j + 1 再多也是源码的写法，挪了条件反而带上偏移。
        if (Semantics.SemanticConstants.TryInt64(start, out var from) && from == 0 && Offsets(loop.Condition, bare, counter.Id) == 0)
        {
            return null;
        }

        var fromZero = Semantics.SemanticConstants.TryInt64(rebasedStart, out var first)
            && first == 0
            && Offsets(condition, bare, counter.Id) == 0
            // 体里一处带偏移的读都没有时（变量本身传了出去）没有 j - 1 可省，不改基准。
            && Offsets(loop.Condition, loop.Body, counter.Id) > Offsets(loop.Condition, bare, counter.Id);
        if (!fromZero && Offsets(condition, body, counter.Id) >= Offsets(loop.Condition, loop.Body, counter.Id))
        {
            return null;
        }

        var live = scope.Counts.GetValueOrDefault(counter.Id) != StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(counter.Id)
            && scope.Liveness.LiveAfter(original, counter.Id);
        return (loop with
        {
            Initializer = loop.Initializer with { Value = rebasedStart },
            Condition = condition,
            Body = WithoutCounterCopy(body, counter, scope)
        }, live ? Map : null);
    }

    /// <summary>
    /// 定基后体的顶层只剩一句计数器的拷贝 <c>index = i</c>（原来是 <c>index = i - 1</c>）：index 在整个方法里只出现在这条 for 的体里、
    /// 只有这一次定义、这句之前没被读，计数器在体里又不被写——读 index 就是读 i，换掉、拷贝删掉（源码 <c>list[i]</c>）。
    /// </summary>
    private static StructuredStatement.Block WithoutCounterCopy(StructuredStatement.Block body, SemanticExpression.Local counter, Scope scope)
    {
        var at = body.Statements.IndexOf(body.Statements.FirstOrDefault(statement => statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local { Id: var source } }
        } && source == counter.Id)!);
        if (at < 0
            || body.Statements[at] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy } }
            || copy.Type is not TypeConstraint.Integer { Width: var copyWidth, Signedness: var copySigned, IsCharacter: var copyChar }
            || counter.Type is not TypeConstraint.Integer { Width: var counterWidth, Signedness: var counterSigned, IsCharacter: var counterChar }
            || copyWidth != counterWidth
            || copySigned != counterSigned
            || copyChar != counterChar
            || scope.Counts.GetValueOrDefault(copy.Id) != StructuredExpressionWalk.CountLocals(body).GetValueOrDefault(copy.Id)
            || StructuredLocalWrites.Writes(StructuredStatementFactory.Block(body.Statements.RemoveAt(at)), copy.Id)
            || body.Statements.Take(at).Any(statement => StructuredExpressionWalk.CountLocals(statement).ContainsKey(copy.Id)))
        {
            return body;
        }

        var rest = StructuredStatementFactory.Block(body.Statements.RemoveAt(at));
        return StructuredExpressionMap.Map(rest, node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? counter : node);
    }

    /// <summary>
    /// 定基后的初值：常数初值加 e（放不进计数器的宽度就不改，int 计数器的初值仍得是 int）；别的初值写成 <c>初值 ± e</c>，
    /// 初值本身是 <c>x ± c</c> 时并进那个常数。
    /// </summary>
    private static SemanticExpression? RebasedStart(SemanticExpression start, long shift, SemanticExpression.Local counter, TypeConstraint.Integer integer)
    {
        if (start is SemanticExpression.Constant constant)
        {
            return Semantics.SemanticConstants.TryInt64(constant, out var first) && Fit(InWidth(first, integer.Width) + shift, integer) is { } value
                ? constant with { Value = Box(value, constant.Value) }
                : null;
        }

        if (start is SemanticExpression.Binary { Operator: "+" or "-", Right: SemanticExpression.Constant { } amount } offset
            && Semantics.SemanticConstants.TryInt64(amount, out var already))
        {
            var total = (offset.Operator == "+" ? InWidth(already, integer.Width) : -InWidth(already, integer.Width)) + shift;
            return total == 0
                ? offset.Left
                : Fit(Math.Abs(total), integer) is { } magnitude
                    ? offset with { Operator = total > 0 ? "+" : "-", Right = amount with { Value = Box(magnitude, amount.Value) } }
                    : null;
        }

        return new SemanticExpression.Binary(
            shift > 0 ? "+" : "-",
            start,
            Literal(Math.Abs(shift), counter),
            start.Type,
            start.Evidence);
    }

    private static bool IsCounter(SemanticExpression side, int counter) =>
        side is SemanticExpression.Local { Id: var id } && id == counter;

    /// <summary>
    /// 条件里计数器不带偏移时，体里读计数器出现最多的那个非零偏移；要有一处在体的顶层语句里（每一圈都算），否则不定基。
    /// </summary>
    private static long? BodyShift(StructuredStatement.Block body, int counter)
    {
        var offsets = StructuredExpressionWalk.All(body)
            .Select(node => Delta(node, counter))
            .OfType<(SemanticExpression.Local Local, long Delta)>()
            .Where(found => found.Delta != 0)
            .GroupBy(found => found.Delta)
            .OrderByDescending(group => group.Count())
            .ThenBy(group => Math.Abs(group.Key))
            .Select(group => group.Key)
            .ToList();
        var topLevel = body.Statements
            .OfType<StructuredStatement.Semantic>()
            .SelectMany(statement => SemanticExpressionWalk.All(statement.Statement))
            .Select(node => Delta(node, counter))
            .OfType<(SemanticExpression.Local Local, long Delta)>()
            .Select(found => found.Delta)
            .ToHashSet();
        return offsets.FirstOrDefault(topLevel.Contains) is var chosen && chosen != 0 ? chosen : null;
    }

    /// <summary>步进只是 <c>k = k ± 常数</c>（或 <c>k = 常数 + k</c>）：定基不改步长，原样留着。</summary>
    private static bool IsStep(SemanticStatement.Assign iterator, int counter) =>
        iterator is { Target: SemanticExpression.Local { Id: var target } }
        && target == counter
        && iterator.Value switch
        {
            SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local { Id: var id }, Right: SemanticExpression.Constant } => id == counter,
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant, Right: SemanticExpression.Local { Id: var id } } => id == counter,
            _ => false
        };

    /// <summary><c>k + c</c> / <c>k - c</c> / <c>c + k</c> 里的常数偏移（带符号）；别的形状或偏移为 0 返回空。</summary>
    private static long? Offset(SemanticExpression side, int counter) =>
        Delta(side, counter) is { } found && found.Delta != 0 ? found.Delta : null;

    private static string FlipComparison(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "int_convert" or "cast",
                    Operand: var inner
                } unary
                && unary.Type is TypeConstraint.Integer { Width: var dstWidth and > 0, Signedness: not Signedness.Unsigned }
                && inner.Type is TypeConstraint.Integer { Width: var srcWidth and > 0, Signedness: not Signedness.Unsigned }
                && dstWidth >= srcWidth)
            {
                expression = inner;
                continue;
            }

            if (expression is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "uint_convert",
                    Operand: var uInner
                } uUnary
                && uUnary.Type is TypeConstraint.Integer { Width: var uDst and > 0 }
                && uInner.Type is TypeConstraint.Integer { Width: var uSrc and > 0, Signedness: Signedness.Unsigned }
                && uDst > uSrc)
            {
                expression = uInner;
                continue;
            }

            return expression;
        }

        return expression;
    }

    private static (SemanticExpression.Local Local, long Delta)? Delta(SemanticExpression expression, int counter)
    {
        switch (Peel(expression))
        {
            case SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: SemanticExpression.Constant constant } binary
                when Peel(left) is SemanticExpression.Local { Id: var id } local
                && id == counter
                && Semantics.SemanticConstants.TryInt64(constant, out var value):
                value = InWidth(value, local);
                return (local, binary.Operator == "+" ? value : -value);
            case SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant constant, Right: var right }
                when Peel(right) is SemanticExpression.Local { Id: var id } local
                && id == counter
                && Semantics.SemanticConstants.TryInt64(constant, out var value):
                return (local, InWidth(value, local));
            default:
                return null;
        }
    }

    private static SemanticExpression Shifted(SemanticExpression.Local local, long delta, TypeConstraint type) =>
        delta switch
        {
            0 => local,
            > 0 => new SemanticExpression.Binary("+", local, Literal(delta, local), type, local.Evidence),
            _ when delta == long.MinValue => new SemanticExpression.Binary("+", local, Literal(delta, local), type, local.Evidence),
            _ => new SemanticExpression.Binary("-", local, Literal(-delta, local), type, local.Evidence)
        };

    private static SemanticExpression.Constant Literal(long value, SemanticExpression.Local local) =>
        new(local.Type is TypeConstraint.Integer { Width: 32 } && value is >= int.MinValue and <= int.MaxValue ? (object)(int)value : value, local.Type, local.Evidence);

    /// <summary>
    /// 常数按计数器的宽度读成有符号数：w 寄存器的 <c>mov w8, #-1</c> 落成的立即数是 <c>0xFFFFFFFF</c>，32 位计数器上就是 -1
    /// （运算本来就按 2^32 取模，换成同余的小数值不改值）。
    /// </summary>
    private static long InWidth(long value, int width) => width == 32 ? unchecked((int)value) : value;

    private static long InWidth(long value, SemanticExpression.Local local) =>
        InWidth(value, local.Type is TypeConstraint.Integer { Width: 32 } ? 32 : 64);

    /// <summary>定基后的初值放不进计数器的宽度就不改（int 计数器的初值仍得是 int）。</summary>
    private static long? Fit(long value, TypeConstraint.Integer type) =>
        type.Width == 64 || value is >= int.MinValue and <= int.MaxValue ? value : null;

    private static object Box(long value, object? like) =>
        like switch
        {
            int => (int)value,
            uint when value >= 0 => (uint)value,
            ulong when value >= 0 => (ulong)value,
            _ => value
        };

    private static bool HasJump(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Label or StructuredStatement.Goto)
        {
            return true;
        }

        // 块的「子块」就是它自己：直接看里面的语句。
        if (statement is StructuredStatement.Block block)
        {
            return block.Statements.Any(HasJump);
        }

        var found = false;
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            found |= HasJump(child);
            return child;
        });
        return found;
    }

    private static bool Reads(SemanticExpression expression, int counter) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var id } && id == counter);

    /// <summary>条件与体里带常数偏移的计数器读（<c>k ± c</c>）有几处。</summary>
    private static int Offsets(SemanticExpression condition, StructuredStatement.Block body, int counter) =>
        SemanticExpressionWalk.All(condition).Concat(StructuredExpressionWalk.All(body)).Count(node => Delta(node, counter) is not null);
}
