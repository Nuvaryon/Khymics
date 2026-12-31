using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联掉的 Lerp 写回去。Unity 的 <c>Mathf.Lerp(a, b, t)</c> 就是 <c>a + (b - a) * Clamp01(t)</c>，<c>Vector2 / Vector3 / Vector4 / Color.Lerp</c>
/// 逐分量同式（t 先 Clamp01），2020–6000 同一实现。il2cpp 内联之后标量剩 <c>+f / -f / *f</c>，向量剩运算符（<c>op_Addition(a, op_Multiply(b - a, Clamp01(t)))</c>，
/// 分量式要等 <see cref="StructuredComponentwiseVectorPass"/> 收成整颗运算，所以后期再跑一趟）：g2 的淡入淡出 / 滚动阻尼 / 位移动画二十多处。
/// clang 的改写也认：b 是 0 时 <c>0 - a</c> 写成 <c>-a</c>（只差 0 的符号，加回 a 之后一样）；a 是常数 c 时 <c>b - c</c> 写成 <c>b + -c</c>（IEEE 里两者逐位相同）。
/// 权重可以是一个每次写都是 <c>Clamp01(…)</c> 的局部：值已在 [0, 1]，Lerp 里再夹一次是恒等。
/// 改写前后要一样：原式里 a 算两次、a / b / t 的先后可能与 <c>Lerp(a, b, t)</c> 不同，见 <see cref="SameEvaluation"/>。
/// </summary>
public sealed class StructuredLerpPass : IStructuredResugaringPass
{
    private static readonly TypeKey Mathf = new("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var clamped = new Dictionary<int, bool>();
        bool Clamped(int id) => clamped.TryGetValue(id, out var known) ? known : clamped[id] = ClampedEverywhere(body, id);
        var captured = new Lazy<Captured>(() => Capture(body));
        return StructuredExpressionMap.Map(body, expression => Lerp(expression, Clamped, captured));
    }

    /// <summary>lambda 体里出现的局部 / 形参：调用可能经委托改写它们，读它们的值不算稳定。</summary>
    private sealed record Captured(HashSet<int> Locals, HashSet<int> Parameters);

    private static Captured Capture(StructuredStatement.Block body)
    {
        var inside = StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>().SelectMany(SemanticExpressionWalk.All).ToList();
        return new Captured(
            [.. inside.OfType<SemanticExpression.Local>().Select(local => local.Id)],
            [.. inside.OfType<SemanticExpression.Parameter>().Select(parameter => parameter.Index)]);
    }

    private enum Operand
    {
        Start,
        End,
        Weight
    }

    private static SemanticExpression Lerp(SemanticExpression expression, Func<int, bool> clamped, Lazy<Captured> captured)
    {
        // 权重局部（见 ClampedEverywhere）代回之后：Lerp 自己就夹，外面这层是恒等。
        if (expression is SemanticExpression.Call
            {
                Method: { Name: "Lerp", DeclaringType: var lerpOwner },
                Arguments: [var from, var to, SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "Clamp01" },
                    Arguments: [var unclamped]
                }]
            } lerp
            && Owner(expression.Type) is { } lerpType
            && TypeKey.SameDefinition(lerpType, lerpOwner))
        {
            return lerp with { Arguments = [from, to, unclamped] };
        }

        if (Owner(expression.Type) is not { } owner || Operands(expression, "+", "op_Addition", owner) is not ({ } left, { } right))
        {
            return expression;
        }

        foreach (var (start, step, swappedSum) in new[] { (left, right, false), (right, left, true) })
        {
            if (Operands(step, "*", "op_Multiply", owner) is not ({ } first, { } second))
            {
                continue;
            }

            foreach (var (span, weight, swappedProduct) in new[] { (first, second, false), (second, first, true) })
            {
                if (Weight(weight, clamped) is not { } t || End(span, start, owner) is not ({ } end, { } spanOrder))
                {
                    continue;
                }

                // 原式的求值顺序：a + (span) * w 或其对调；span 自己是 b、a（相减）/ a（取负）/ b（常数起点）。
                Operand[] product = swappedProduct ? [Operand.Weight, .. spanOrder] : [.. spanOrder, Operand.Weight];
                Operand[] order = swappedSum ? [.. product, Operand.Start] : [Operand.Start, .. product];
                var values = new Dictionary<Operand, SemanticExpression> { [Operand.Start] = start, [Operand.End] = end, [Operand.Weight] = t };
                if (!SameEvaluation(order, values, captured.Value))
                {
                    continue;
                }

                var parameter = owner == Mathf ? new TypeConstraint.Float(32, expression.Evidence) : start.Type;
                return new SemanticExpression.Call(
                    new MethodKey(owner, "Lerp"),
                    "Lerp",
                    null,
                    [start, end, t],
                    CallDispatch.Direct,
                    expression.Type,
                    expression.Evidence,
                    [parameter, parameter, new TypeConstraint.Float(32, expression.Evidence)]);
            }
        }

        return expression;
    }

    /// <summary>
    /// 原式按 <paramref name="order"/> 求值（a 可能出现两次），<c>Lerp(a, b, t)</c> 按 a、b、t 各一次。两者一样要：
    /// 后一次 a 能去掉——a 没有副作用，且两次读到同一个值（a 是稳定值，或两次之间求值的都没有副作用）；
    /// 剩下的先后里与 a、b、t 颠倒的每一对都可交换（<see cref="Commute"/>）。
    /// </summary>
    private static bool SameEvaluation(Operand[] order, Dictionary<Operand, SemanticExpression> values, Captured captured)
    {
        var sequence = order.ToList();
        var first = sequence.IndexOf(Operand.Start);
        var again = sequence.LastIndexOf(Operand.Start);
        if (again != first)
        {
            var between = sequence.Skip(first + 1).Take(again - first - 1).Select(item => values[item]).ToList();
            if (SemanticSubstitution.Writes(values[Operand.Start])
                || !Stable(values[Operand.Start], between, captured) && between.Any(item => SemanticSubstitution.Writes(item)))
            {
                return false;
            }

            sequence.RemoveAt(again);
        }

        for (var i = 0; i < sequence.Count; i++)
        {
            for (var j = i + 1; j < sequence.Count; j++)
            {
                if (sequence[i] > sequence[j] && !Commute(values[sequence[i]], values[sequence[j]], captured))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 先后对调看不出差别：一方是稳定值（不抛、无副作用、读的东西另一方改不到），或两方都没有副作用且至少一方不会抛（先抛的仍是同一个）。
    /// </summary>
    private static bool Commute(SemanticExpression x, SemanticExpression y, Captured captured) =>
        Stable(x, [y], captured)
        || Stable(y, [x], captured)
        || !SemanticSubstitution.Writes(x) && !SemanticSubstitution.Writes(y)
        && (SemanticSubstitution.CannotThrow(x) || SemanticSubstitution.CannotThrow(y));

    /// <summary>
    /// 不抛、无副作用，且只读 <paramref name="others"/> 改不到的东西：局部 / 形参（没被 lambda 捕获、没被它们按地址交出或当可变接收者）、
    /// 常数、栈上值类型的字段、按契约不变的静态字段与纯数学调用（<see cref="SemanticSubstitution.CannotThrow"/> 认的就这些，外加 this 的字段——那在堆上，不算）。
    /// </summary>
    private static bool Stable(SemanticExpression value, IReadOnlyList<SemanticExpression> others, Captured captured) =>
        SemanticSubstitution.CannotThrow(value)
        && SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => false,
            SemanticExpression.Local local => !captured.Locals.Contains(local.Id) && !others.Any(other => HandsOut(other, local)),
            SemanticExpression.Parameter parameter =>
                !captured.Parameters.Contains(parameter.Index) && !others.Any(other => HandsOut(other, parameter)),
            _ => true
        });

    private static bool HandsOut(SemanticExpression other, SemanticExpression root)
    {
        var statement = new SemanticStatement.Expression(other, other.Evidence);
        return StructuredLocalWrites.HandsOut(statement, root)
            || StructuredLocalWrites.Writes(statement, node => node switch
            {
                SemanticExpression.Local local => root is SemanticExpression.Local rooted && rooted.Id == local.Id,
                SemanticExpression.Parameter parameter => root is SemanticExpression.Parameter rooted && rooted.Index == parameter.Index,
                _ => false
            });
    }

    /// <summary>结果的类型决定写哪个 Lerp：单精度是 Mathf，Unity 的向量 / 颜色值类型是它自己。</summary>
    private static TypeKey? Owner(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: 32 } => Mathf,
            TypeConstraint.ManagedValue { Type: { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" or "Color" } key } => key,
            _ => null
        };

    /// <summary>二元运算的两边：标量的 <c>+ / +f</c>，或那个值类型自己的运算符方法（<c>Vector2.op_Addition(a, b)</c>）。</summary>
    private static (SemanticExpression Left, SemanticExpression Right)? Operands(SemanticExpression expression, string op, string method, TypeKey owner) =>
        expression switch
        {
            SemanticExpression.Binary binary when binary.Operator == op || binary.Operator == op + "f" => (binary.Left, binary.Right),
            SemanticExpression.Call { Method: { } key, Arguments: [var left, var right] }
                when key.Name == method && TypeKey.SameDefinition(key.DeclaringType, owner) => (left, right),
            _ => null
        };

    /// <summary><c>Clamp01(t)</c> 里的 t；或每次写都是 Clamp01 的局部本身。</summary>
    private static SemanticExpression? Weight(SemanticExpression weight, Func<int, bool> clamped) =>
        weight switch
        {
            SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "Clamp01" },
                Arguments: [var t]
            } => t,
            SemanticExpression.Local local when clamped(local.Id) => local,
            _ => null
        };

    /// <summary>
    /// span 里的 b 与 span 自己的求值顺序：<c>b - a</c>；标量的 <c>-a</c> 是 b = 0；a 是常数 c 时的 <c>b + -c</c>。
    /// </summary>
    private static (SemanticExpression End, Operand[] Order)? End(SemanticExpression span, SemanticExpression start, TypeKey owner)
    {
        if (Operands(span, "-", "op_Subtraction", owner) is ({ } end, { } subtracted) && StructuralEquality.Equal(subtracted, start))
        {
            return (end, [Operand.End, Operand.Start]);
        }

        if (owner != Mathf)
        {
            return null;
        }

        if (span is SemanticExpression.Unary { Operator: "-", Operand: var negated } && StructuralEquality.Equal(negated, start))
        {
            return (new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, span.Evidence), span.Evidence), [Operand.Start]);
        }

        return start is SemanticExpression.Constant { Value: float origin }
            && span is SemanticExpression.Binary { Operator: "+" or "+f", Left: var shifted, Right: SemanticExpression.Constant { Value: float offset } }
            && BitConverter.SingleToInt32Bits(offset) == BitConverter.SingleToInt32Bits(-origin)
                ? (shifted, [Operand.End])
                : null;
    }

    /// <summary>
    /// 局部的每一次写都是 <c>x = Mathf.Clamp01(…)</c>：把这些赋值换成只求值的语句之后，体里就再没有写它的地方
    /// （<see cref="StructuredLocalWrites"/> 也认按地址交出、值类型字段写、foreach / using / catch 的声明）。
    /// </summary>
    private static bool ClampedEverywhere(StructuredStatement.Block body, int id)
    {
        var writes = 0;
        var rest = Unclamped(body, id, ref writes);
        return writes > 0 && !StructuredLocalWrites.Writes(rest, id);
    }

    private static StructuredStatement.Block Unclamped(StructuredStatement.Block block, int id, ref int writes)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var target },
                        Value: SemanticExpression.Call
                        {
                            Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "Clamp01" }
                        } value
                    } assign
                } semantic
                && target == id)
            {
                writes++;
                statements.Add(semantic with { Statement = new SemanticStatement.Expression(value, assign.Evidence) });
                continue;
            }

            var count = 0;
            statements.Add(StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Unclamped(child, id, ref count)));
            writes += count;
        }

        return StructuredStatementFactory.Block(statements);
    }
}
