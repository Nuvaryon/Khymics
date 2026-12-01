using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 没有伙伴下标的字节偏移计数器换回元素下标。LLVM 的强度削弱把 <c>arr[i]</c> 的 i 换成每圈加一个元素宽 s 的偏移 p，源码里的 i 没了，
/// 只剩 p：g1 BloomComponent.Prepare 的 <c>for (long j = 0; j != 128; j += 8) { … m_BlurBuffer1[(int)(j / 8)] … }</c>（源码
/// <c>for (int i = 0; i &lt; kMaxPyramidBlurLevel; i++)</c>），blockdefenders DynamicTail.Update 的
/// <c>num = 0; do { … positions[num / 12 + 1] … num += 12; } while (num &lt; tailPoints * 12 - 12);</c>（源码 <c>i &lt; tailPoints - 1</c>）。
/// 有伙伴下标的那种由 <see cref="StructuredPairedInductionPass"/> 先收。
/// <para>
/// 判据：p 是整数局部，循环前紧挨着（或 for 的初值）赋常数 p0，循环里只写一次、就是顶层的步进 <c>p = p + s</c>（s ≥ 2 的常数，或 for 的迭代器），
/// p0 是 s 的倍数；循环里别的每处读都是 <c>p / s</c> 或 <c>(p ± c) / s</c>（c 是 s 的倍数），循环条件里的读是 p 与 E 的比较，
/// E 按语法是 s 的倍数（常数、<c>X * s</c>、<c>X &lt;&lt; k</c>、它们的和差与加宽转换）、循环里不写 E 读的局部、E 不调用；
/// p 在初值与这条循环之外不出现，不在 lambda 里、不在 try 里赋值。
/// 于是 p 始终等于 s·i：初值写 p0 / s、步进写 1，<c>p / s</c> 换成 i，<c>p op E</c> 换成 <c>i op E / s</c>（s &gt; 0 时比较方向不变、整除精确）。
/// E 里的乘法在机器上可能按 32 位回绕，换成 E / s 之后不回绕：那个乘法是强度削弱自己造的（源码的 int 运算溢出在 il2cpp 的 C++ 里是未定义行为，
/// LLVM 才这样改写），与 <see cref="StructuredWidenedCounterPass"/> 的 nsw 论据相同。判据只看数据流与运算，不看名字。
/// </para>
/// </summary>
public sealed class StructuredScaledCounterPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var pinned = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            .Select(local => local.Id)
            .ToHashSet();
        var counts = StructuredExpressionWalk.CountLocals(body);
        var changed = false;

        StructuredStatement.Block Visit(StructuredStatement.Block block)
        {
            var statements = block.Statements.Select(Nested).ToList();
            for (var index = 0; index < statements.Count; index++)
            {
                if (Scaled(statements, index) is { } rewritten)
                {
                    statements[index] = rewritten.Loop;
                    if (rewritten.Initial is { } initial)
                    {
                        statements[index - 1] = initial;
                    }

                    changed = true;
                }
            }

            return block with { Statements = [.. statements] };
        }

        StructuredStatement Nested(StructuredStatement statement) =>
            statement is StructuredStatement.Try
                ? statement
                : StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Visit(child));

        (StructuredStatement Loop, StructuredStatement? Initial)? Scaled(List<StructuredStatement> statements, int index)
        {
            var loop = statements[index];
            if (loop is not (StructuredStatement.For or StructuredStatement.While or StructuredStatement.DoWhile))
            {
                return null;
            }

            // for 的初值就在循环里；while / do-while 看紧挨着的前一句。
            var (initial, step, condition, loopBody) = loop switch
            {
                StructuredStatement.For counted => ((SemanticStatement.Assign?)counted.Initializer, (SemanticStatement.Assign?)counted.Iterator, counted.Condition, counted.Body),
                StructuredStatement.While pre => (Previous(statements, index), null, pre.Condition, pre.Body),
                StructuredStatement.DoWhile post => (Previous(statements, index), null, post.Condition, post.Body),
                _ => default
            };
            if (initial is not { Target: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: > 1 } } counter, Value: SemanticExpression.Constant start }
                || pinned.Contains(counter.Id)
                || !SemanticConstants.TryInt64(start, out var origin))
            {
                return null;
            }

            // 循环体里只写一次 p，就是顶层的步进（for 的迭代器另算）。
            var stepAt = -1;
            if (step is null)
            {
                for (var position = 0; position < loopBody.Statements.Length; position++)
                {
                    if (!StructuredLocalWrites.Writes(loopBody.Statements[position], counter.Id))
                    {
                        continue;
                    }

                    if (stepAt >= 0
                        || loopBody.Statements[position] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } assign }
                        || target != counter.Id)
                    {
                        return null;
                    }

                    stepAt = position;
                    step = assign;
                }
            }
            else if (StructuredLocalWrites.Writes(loopBody, counter.Id))
            {
                return null;
            }

            // p0 可以带一个余数 r（0 ≤ r < s，p0 ≥ 0）：p 始终是 s·i + r，往上走、不会变负，p / s 仍是 i（g3 DataManager 的 `for (long j = 8; j != 88; j += 16) … [(int)(j / 16)]`）。
            if (step is null
                || Stride(step.Value, counter.Id) is not { } stride
                || stride < 2
                || origin < 0 && origin % stride != 0)
            {
                return null;
            }

            var residue = origin % stride;

            // 循环（含初值、步进）之外不出现 p：换完之后 p 的值变了，外面的读会错。
            var inLoop = StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(counter.Id)
                + (loop is StructuredStatement.For ? 0 : 1);
            if (counts.GetValueOrDefault(counter.Id) != inLoop)
            {
                return null;
            }

            // 要换掉的读：除去初值的那次写、步进的写与读，其余每处。
            var written = Written(loopBody, step);
            var remaining = inLoop - 3;
            var converted = 0;
            // 记录已由 Read 将 `p / stride` 化简成 `p` 的节点，防止外层自底向上比较再次将另一侧除以 stride（双重除步长）！
            var alreadyScaled = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
            SemanticExpression Read(SemanticExpression node)
            {
                if (Quotient(node, counter.Id, stride, residue) is { } index)
                {
                    converted++;
                    alreadyScaled.Add(index);
                    return index;
                }

                return node;
            }

            SemanticExpression Compare(SemanticExpression node)
            {
                if (node is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } comparison)
                {
                    if (comparison.Left is SemanticExpression.Local { Id: var left } && left == counter.Id
                        && !alreadyScaled.Contains(comparison.Left)
                        && Invariant(comparison.Right, written) && Bound(comparison.Right, stride, residue) is { } bound)
                    {
                        converted++;
                        return comparison with { Right = bound };
                    }

                    if (comparison.Right is SemanticExpression.Local { Id: var right } && right == counter.Id
                        && !alreadyScaled.Contains(comparison.Right)
                        && Invariant(comparison.Left, written) && Bound(comparison.Left, stride, residue) is { } other)
                    {
                        converted++;
                        return comparison with { Left = other };
                    }
                }

                return Read(node);
            }

            var newCondition = SemanticExpressionMap.Map(condition, Compare);
            var newBody = StructuredExpressionMap.Map(
                stepAt >= 0 ? loopBody with { Statements = loopBody.Statements.RemoveAt(stepAt) } : loopBody,
                Read);
            if (converted != remaining)
            {
                return null;
            }

            var one = new SemanticExpression.Constant(1, new TypeConstraint.Integer(32, Signedness.Signed, step.Evidence), step.Evidence);
            var newStep = step with { Value = new SemanticExpression.Binary("+", counter, one, counter.Type, step.Value.Evidence) };
            var newInitial = initial with { Value = start with { Value = Rebox(start.Value, (origin - residue) / stride) } };
            switch (loop)
            {
                case StructuredStatement.For counted:
                    return (counted with { Initializer = newInitial, Condition = newCondition, Iterator = newStep, Body = newBody }, null);
                case StructuredStatement.While pre:
                    return (pre with { Condition = newCondition, Body = Insert(newBody, stepAt, newStep) }, statements[index - 1] is StructuredStatement.Semantic init ? init with { Statement = newInitial } : null);
                case StructuredStatement.DoWhile post:
                    return (post with { Condition = newCondition, Body = Insert(newBody, stepAt, newStep) }, statements[index - 1] is StructuredStatement.Semantic init2 ? init2 with { Statement = newInitial } : null);
                default:
                    return null;
            }
        }

        var result = Visit(body);
        return changed ? result : body;
    }

    private static StructuredStatement.Block Insert(StructuredStatement.Block body, int at, SemanticStatement.Assign step) =>
        body with { Statements = body.Statements.Insert(at, new StructuredStatement.Semantic(step, step.Evidence)) };

    private static SemanticStatement.Assign? Previous(List<StructuredStatement> statements, int index) =>
        index > 0 && statements[index - 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } ? assign : null;

    /// <summary>步进 <c>p + s</c> / <c>s + p</c> 的 s。</summary>
    private static long? Stride(SemanticExpression value, int counter) => value switch
    {
        SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var id }, Right: SemanticExpression.Constant step }
            when id == counter && SemanticConstants.TryInt64(step, out var amount) => amount,
        SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant step, Right: SemanticExpression.Local { Id: var id } }
            when id == counter && SemanticConstants.TryInt64(step, out var amount) => amount,
        _ => null
    };

    /// <summary>
    /// 比较的另一边换成 i 的界：没有余数时是 E / s（<see cref="Divided"/>）；有余数 r 时只认常数 E，且 E - r 是 s 的倍数（s·i + r op E 恰是 i op (E - r) / s）。
    /// </summary>
    private static SemanticExpression? Bound(SemanticExpression expression, long stride, long residue) =>
        residue == 0
            ? Divided(expression, stride)
            : expression is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var value) && (value - residue) % stride == 0
                ? constant with { Value = Rebox(constant.Value, (value - residue) / stride) }
                : null;

    /// <summary>
    /// <c>p / s</c> → p；<c>(p ± c) / s</c>（c 是 s 的倍数）→ <c>p ± c / s</c>。别的为 null。
    /// 有余数时 p ± c 可能变负、截断方向就不对了，只认加非负的 c。
    /// </summary>
    private static SemanticExpression? Quotient(SemanticExpression node, int counter, long stride, long residue)
    {
        if (node is not SemanticExpression.Binary { Operator: "/", Right: SemanticExpression.Constant divisor } division
            || !SemanticConstants.TryInt64(divisor, out var by)
            || by != stride)
        {
            return null;
        }

        return division.Left switch
        {
            SemanticExpression.Local { Id: var id } local when id == counter => local,
            SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local { Id: var id } local, Right: SemanticExpression.Constant offset } shifted
                when id == counter && SemanticConstants.TryInt64(offset, out var amount) && amount % stride == 0
                    && (residue == 0 || (shifted.Operator == "+" ? amount : -amount) >= 0) =>
                shifted with { Right = offset with { Value = Rebox(offset.Value, amount / stride) } },
            _ => null
        };
    }

    /// <summary>E / s，E 按语法是 s 的倍数时（常数、<c>X * s</c>、<c>X &lt;&lt; k</c>、它们的和差、加宽转换）；否则 null。</summary>
    private static SemanticExpression? Divided(SemanticExpression expression, long stride)
    {
        switch (expression)
        {
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var value) && value % stride == 0:
                return constant with { Value = Rebox(constant.Value, value / stride) };
            case SemanticExpression.Binary { Operator: "*", Right: SemanticExpression.Constant factor } product
                when SemanticConstants.TryInt64(factor, out var right) && right == stride:
                return product.Left;
            case SemanticExpression.Binary { Operator: "*", Left: SemanticExpression.Constant factor } product
                when SemanticConstants.TryInt64(factor, out var left) && left == stride:
                return product.Right;
            case SemanticExpression.Binary { Operator: "<<", Right: SemanticExpression.Constant shift } shifted
                when SemanticConstants.TryInt64(shift, out var bits) && bits is > 0 and < 63 && 1L << (int)bits == stride:
                return shifted.Left;
            case SemanticExpression.Binary { Operator: "+" or "-" } sum
                when Divided(sum.Left, stride) is { } left && Divided(sum.Right, stride) is { } right:
                return sum with { Left = left, Right = right };
            case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "int_convert", Type: TypeConstraint.Integer { Width: var outer } } widened
                when widened.Operand.Type is TypeConstraint.Integer { Width: var inner } && outer >= inner
                    && Divided(widened.Operand, stride) is { } operand:
                return widened with { Operand = operand };
            default:
                return null;
        }
    }

    /// <summary>E 在循环里不变：只读常数、形参和循环里不写的局部、字段（不调用、不读数组元素）。</summary>
    private static bool Invariant(SemanticExpression expression, IReadOnlySet<int> written) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Local local => !written.Contains(local.Id),
            SemanticExpression.Call or SemanticExpression.ArrayElement or SemanticExpression.RuntimeIntrinsic => false,
            _ => true
        });

    /// <summary>循环体与步进里被写的局部。</summary>
    private static HashSet<int> Written(StructuredStatement.Block body, SemanticStatement.Assign step)
    {
        var result = StructuredExpressionWalk.CountLocals(body).Keys
            .Where(id => StructuredLocalWrites.Writes(body, id))
            .ToHashSet();
        if (step.Target is SemanticExpression.Local target)
        {
            result.Add(target.Id);
        }

        return result;
    }

    /// <summary>新值按原来的装箱种类装（立即数从哪种寄存器来的痕迹）。</summary>
    private static object Rebox(object? original, long value) => original switch
    {
        int => (int)value,
        uint => (uint)value,
        ulong => (ulong)value,
        short => (short)value,
        ushort => (ushort)value,
        byte => (byte)value,
        sbyte => (sbyte)value,
        char => (char)value,
        _ => value
    };
}
