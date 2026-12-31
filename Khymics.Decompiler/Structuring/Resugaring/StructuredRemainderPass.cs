using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 除数是变量的取余写回 <c>%</c>：ARM64 没有取余指令，<c>n % d</c> 编成 <c>sdiv q, n, d; msub r, q, d, n</c>，
/// 内联之后是 <c>n - n / d * d</c>（乘法两边可对调；无符号的 <c>/u</c> 对 <c>%u</c>）。C# 的 <c>%</c> 正是按这个式子定义的
/// （商向零截断），除数为 0 时两种写法在同一处抛。两处 n、两处 d 结构相同、求值不写任何东西（多出来的那份只是同一个值又读一遍）、
/// 商与差同宽才收；常数除数先由 <see cref="Semantics.IntegerStrengthFolding"/> 从 magic 乘法收成 <c>n % 7</c>，不经过这里。
/// （colordots RepeatLevelSO、g2 Slingshot / LevelSequenceData、sa MiniMap 的 <c>i - i / length * length</c>。）
/// 反过来减（<c>n / d * d - n + c</c>，InstCombine 把 <c>c - n % d</c> 的两次减法摊开）是 <c>c - n % d</c>。
/// 有符号数除以 2 的幂：负数要先加 2^k - 1（<c>csel</c> 选）再移位 / 清低位，<c>(x &lt; 0 ? x + 3 : x) &amp; -4</c> 是 <c>x / 4 * 4</c>，<c>&gt;&gt; 2</c> 是 <c>x / 4</c>；
/// <c>x - …</c> 接着就是 <c>x % 4</c>。x 经过常数偏移的局部时（<c>y = n - 1; (y &lt; 0 ? n + 6 : y)</c>，LSR 留下的）按偏移比。
/// </summary>
public sealed class StructuredRemainderPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var census = StructuredComponentwiseVectorPass.Count(body);
        return StructuredExpressionMap.Map(body, expression => Remainder(PowerOfTwoDivision(IntegerStrengthFolding.RewriteConstantDivision(expression), census) ?? IntegerStrengthFolding.RewriteConstantDivision(expression)));
    }

    /// <summary><c>(x &lt; 0 ? x + 2^k - 1 : x) &amp; -2^k</c> → <c>x / 2^k * 2^k</c>；<c>&gt;&gt; k</c> → <c>x / 2^k</c>。</summary>
    private static SemanticExpression? PowerOfTwoDivision(SemanticExpression expression, StructuredComponentwiseVectorPass.Census census)
    {
        var (selected, amount) = expression switch
        {
            SemanticExpression.Binary { Operator: "&" or ">>", Left: var left, Right: var right } when SelectBehind(left, census) is { } select => (select, right),
            SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right } when SelectBehind(right, census) is { } select => (select, left),
            _ => (null, null)
        };
        if (selected is not { Name: "ssa.select" or "cselect", Arguments: [SemanticExpression.Binary { Operator: "<" or ">=", Left: var tested, Right: var zero } condition, var yes, var no] }
            || expression is not SemanticExpression.Binary rounded
            || !SemanticConstants.TryInt64(amount!, out var constant)
            || !SemanticConstants.TryInt64(zero, out var nothing)
            || nothing != 0)
        {
            return null;
        }

        // `x < 0 ? x + 3 : x` 和 `x >= 0 ? x : x + 3` 是同一回事。
        var (whenTrue, whenFalse) = condition.Operator == "<" ? (yes, no) : (no, yes);
        if (whenFalse.Type is not TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: var width }
            || !StructuralEquality.Equal(Unconverted(tested), Unconverted(whenFalse))
            || !StructuredRemainderPass.ReadsOnly(whenFalse))
        {
            return null;
        }

        // 掩码可能按 32 位无符号记（4294967294 就是 -2）。
        var mask = width == 32 ? (long)unchecked((int)constant) : constant;
        var (divisor, multiple) = rounded.Operator == "&"
            ? (mask < 0 && (-mask & (-mask - 1)) == 0 ? -mask : 0L, true)
            : (constant is > 0 and < 63 ? 1L << (int)constant : 0L, false);
        if (divisor < 2
            || Offset(whenTrue, census) is not var (biasedRoot, biased)
            || Offset(whenFalse, census) is not var (plainRoot, plain)
            || !StructuralEquality.Equal(biasedRoot, plainRoot)
            || biased - plain != divisor - 1)
        {
            return null;
        }

        var size = new SemanticExpression.Constant(divisor, new TypeConstraint.Integer(32, Signedness.Signed, rounded.Evidence), rounded.Evidence);
        var quotient = new SemanticExpression.Binary("/", whenFalse, size, rounded.Type, rounded.Evidence);
        return multiple ? new SemanticExpression.Binary("*", quotient, size, rounded.Type, rounded.Evidence) : quotient;
    }

    /// <summary>
    /// 这个操作数就是一次选择，或者是只赋值一次、值是选择的局部（选择算好之后隔了几句才移位，<c>int n2 = (n &gt;= 0) ? n : (len + 1); … n2 &gt;&gt; 2</c>）：
    /// 选择读到的东西也都只赋值一次时，在移位这里重新读还是同一个值。
    /// </summary>
    private static SemanticExpression.RuntimeIntrinsic? SelectBehind(SemanticExpression operand, StructuredComponentwiseVectorPass.Census census) =>
        operand switch
        {
            SemanticExpression.RuntimeIntrinsic select => select,
            SemanticExpression.Local local
                when census.Writes.GetValueOrDefault(local.Id) == 1
                    && census.Values.TryGetValue(local.Id, out var value)
                    && value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var yes, var no] } select
                    && ReadsUnchanging(yes, census)
                    && ReadsUnchanging(no, census) => select,
            _ => null
        };

    /// <summary>整数之间不比 32 位窄的转换去掉：<c>w</c> 上的测试常写成 <c>truncate(x) &lt; 0</c>。</summary>
    private static SemanticExpression Unconverted(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "sign_extend" or "zero_extend", Operand: var operand, Type: TypeConstraint.Integer { Width: >= 32 } }
            && operand.Type is TypeConstraint.Integer { Width: >= 32 })
        {
            expression = operand;
        }

        return expression;
    }

    private static bool ReadsUnchanging(SemanticExpression expression, StructuredComponentwiseVectorPass.Census census) =>
        expression switch
        {
            SemanticExpression.Local local => census.Writes.GetValueOrDefault(local.Id) <= 1,
            SemanticExpression.Parameter parameter => !census.Parameters.Contains(parameter.Index),
            SemanticExpression.Constant => true,
            SemanticExpression.Binary { Left: var left, Right: var right } => ReadsUnchanging(left, census) && ReadsUnchanging(right, census),
            SemanticExpression.Unary { Operand: var operand } => ReadsUnchanging(operand, census),
            // 数组长度不会变，只要手里还是那个数组。
            SemanticExpression.Field { Key.Name: "Length", IsStatic: false, Receiver: { } array } => ReadsUnchanging(array, census),
            _ => false
        };

    /// <summary>式子写成「根 + 常数」：穿过只赋值一次、值是常数偏移的局部。</summary>
    private static (SemanticExpression Root, long Offset)? Offset(SemanticExpression expression, StructuredComponentwiseVectorPass.Census census)
    {
        var offset = 0L;
        for (var depth = 0; depth < 4; depth++)
        {
            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var added):
                    expression = left;
                    offset += added;
                    continue;
                case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(left, out var added):
                    expression = right;
                    offset += added;
                    continue;
                case SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var taken):
                    expression = left;
                    offset -= taken;
                    continue;
                case SemanticExpression.Local local
                    when census.Writes.GetValueOrDefault(local.Id) == 1
                        && census.Values.TryGetValue(local.Id, out var value)
                        && value is SemanticExpression.Binary { Operator: "+" or "-" }:
                    expression = value;
                    continue;
                // `(int)(long)(n + 1)`：整数之间的转换不比式子窄就没有改值（加减都按模算）。
                case SemanticExpression.Unary when !ReferenceEquals(Unconverted(expression), expression):
                    expression = Unconverted(expression);
                    continue;
            }

            break;
        }

        return (expression, offset);
    }

    private static SemanticExpression Remainder(SemanticExpression expression)
    {
        // c + (n / d * d - n)、(n / d * d - n) + c 都是 c - n % d。
        if (expression is SemanticExpression.Binary { Operator: "+" } sum)
        {
            foreach (var (constant, rest) in new[] { (sum.Left, sum.Right), (sum.Right, sum.Left) })
            {
                if (constant is SemanticExpression.Constant
                    && rest is SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Binary { Operator: "*" } reversed, Right: var dividend } negative
                    && OfQuotient(reversed, dividend, negative.Type) is { } remainder)
                {
                    return sum with { Operator = "-", Left = constant, Right = remainder };
                }
            }

            return expression;
        }

        // n == n / d * d 问的是整除：n % d == 0。
        if (expression is SemanticExpression.Binary { Operator: "==" or "!=", Left: var compared, Right: SemanticExpression.Binary { Operator: "*" } multiple } test
            && compared.Type is TypeConstraint.Integer
            && OfQuotient(multiple, compared, compared.Type) is { } divisibility)
        {
            return test with { Left = divisibility, Right = new SemanticExpression.Constant(0, compared.Type, test.Evidence) };
        }

        return expression is SemanticExpression.Binary { Operator: "-", Right: SemanticExpression.Binary { Operator: "*" } product } difference
            && OfQuotient(product, difference.Left, difference.Type) is { } result
                ? result
                : expression;
    }

    /// <summary><paramref name="product"/> 是 <c>n / d * d</c>（两边可对调）、n 是 <paramref name="dividend"/> 时给出 <c>n % d</c>。</summary>
    private static SemanticExpression? OfQuotient(SemanticExpression.Binary product, SemanticExpression dividend, TypeConstraint type)
    {
        if (type is not TypeConstraint.Integer { Width: var width } || !ReadsOnly(dividend))
        {
            return null;
        }

        foreach (var (quotient, divisor) in new[] { (product.Left, product.Right), (product.Right, product.Left) })
        {
            if (quotient is SemanticExpression.Binary { Operator: "/" or "/u", Type: TypeConstraint.Integer { Width: var quotientWidth } } division
                && quotientWidth == width
                && StructuralEquality.Equal(division.Left, dividend)
                && StructuralEquality.Equal(division.Right, divisor)
                && ReadsOnly(divisor))
            {
                return new SemanticExpression.Binary(division.Operator == "/u" ? "%u" : "%", dividend, divisor, type, product.Evidence);
            }
        }

        return null;
    }

    /// <summary>求值不写任何东西：常数、局部、形参，字段 / 元素读，getter 折出的读，以及它们上的非变异运算（排除 <c>++</c>/<c>--</c>）。</summary>
    internal static bool ReadsOnly(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field => field.Receiver is null || ReadsOnly(field.Receiver),
            SemanticExpression.ArrayElement element =>
                ReadsOnly(element.Array)
                && ReadsOnly(element.Index)
                && (element.Second is null || ReadsOnly(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(ReadsOnly)),
            SemanticExpression.Binary binary => ReadsOnly(binary.Left) && ReadsOnly(binary.Right),
            SemanticExpression.Unary { Operator: not ("++" or "--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec") } unary =>
                ReadsOnly(unary.Operand),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments: [] } getter =>
                getter.Receiver is null || ReadsOnly(getter.Receiver),
            _ => false
        };

    /// <summary>既不写也不可能抛异常的纯读表达式（用于安全删除 <c>left &amp;&amp; false</c> / <c>left || true</c>）。</summary>
    internal static bool ReadsOnlyNonThrowing(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            // 静态字段读可能触发 .cctor 副作用或抛 TypeInitializationException，不可静默删除。
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } recv } => ReadsOnlyNonThrowing(recv),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") } binary =>
                ReadsOnlyNonThrowing(binary.Left) && ReadsOnlyNonThrowing(binary.Right),
            SemanticExpression.Unary { Operator: not ("cast" or "unbox" or "++" or "--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec") } unary =>
                ReadsOnlyNonThrowing(unary.Operand),
            _ => false
        };
}
