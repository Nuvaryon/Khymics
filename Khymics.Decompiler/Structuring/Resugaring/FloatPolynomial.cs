using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 浮点式子按加法、乘法展开成的多项式：SLP 把同一个值换着操作数顺序算两遍（<c>a * b + c * d</c> 与 <c>d * c + b * a</c>）、中间拆出局部（<c>t = a * b; t + c * d</c>）之后，
/// 结构上不同的式子在这里才是同一个值。项是若干原子的积（原子按键排序），系数是常数；展开的项太多、读到认不出的东西时为 null，调用方按「不知道」处理。
/// </summary>
internal sealed class FloatPolynomial
{
    private const int MaximumTerms = 96;
    private const double Tolerance = 1e-9;

    private readonly Dictionary<string, double> _terms;

    private FloatPolynomial(Dictionary<string, double> terms) => _terms = terms;

    /// <summary>两颗式子是不是同一个多项式。<paramref name="resolve"/> 把局部换成它的值（换不了就原样返回）。</summary>
    public static bool Same(SemanticExpression left, SemanticExpression right, Func<SemanticExpression, SemanticExpression> resolve) =>
        Of(left, resolve) is { } a && Of(right, resolve) is { } b && a.Equals(b);

    public static FloatPolynomial? Of(SemanticExpression expression, Func<SemanticExpression, SemanticExpression> resolve)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(resolve);
        return Expand(expression, resolve, 0);
    }

    public bool Equals(FloatPolynomial other)
    {
        foreach (var (term, coefficient) in _terms)
        {
            var otherValue = other._terms.GetValueOrDefault(term);
            if (!double.IsFinite(coefficient)
                || !double.IsFinite(otherValue)
                || Math.Abs(coefficient - otherValue) > Tolerance)
            {
                return false;
            }
        }

        return other._terms.Keys.All(_terms.ContainsKey);
    }

    private static FloatPolynomial? Expand(SemanticExpression expression, Func<SemanticExpression, SemanticExpression> resolve, int depth)
    {
        if (depth > 24)
        {
            return null;
        }

        var value = resolve(expression);
        switch (value)
        {
            case SemanticExpression.Constant when TryNumber(value, out var number):
                return Scalar(number);
            case SemanticExpression.Unary { Operator: "-", Operand: var operand }:
                return Expand(operand, resolve, depth + 1)?.Scaled(-1);
            case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } binary:
            {
                if (Expand(binary.Left, resolve, depth + 1) is not { } left)
                {
                    return null;
                }

                if (binary.Operator == "/f")
                {
                    // 除以常数是乘系数；除以别的东西，除数整颗算一个原子（`a / m` 与 `a * (1 / m)` 不合并，这里不需要）。
                    if (TryNumber(resolve(binary.Right), out var divisor))
                    {
                        return divisor == 0 ? null : left.Scaled(1 / divisor);
                    }

                    return Key(binary.Right, resolve, depth + 1) is { } denominator ? left.Times(Atom("1/" + denominator)) : null;
                }

                if (Expand(binary.Right, resolve, depth + 1) is not { } right)
                {
                    return null;
                }

                return binary.Operator switch
                {
                    "+f" => left.Plus(right, 1),
                    "-f" => left.Plus(right, -1),
                    _ => left.Times(right)
                };
            }
            default:
                return Key(value, resolve, depth + 1) is { } key ? Atom(key) : null;
        }
    }

    /// <summary>原子的键：相同的键读到相同的值（局部按编号，字段按接收者和名字，数学函数按名字和实参的多项式）。</summary>
    private static string? Key(SemanticExpression expression, Func<SemanticExpression, SemanticExpression> resolve, int depth)
    {
        var value = resolve(expression);
        switch (value)
        {
            case SemanticExpression.Local local:
                return "L" + local.Id.ToString(CultureInfo.InvariantCulture);
            case SemanticExpression.Parameter parameter:
                return "P" + parameter.Index.ToString(CultureInfo.InvariantCulture);
            case SemanticExpression.Field { IsStatic: true } field:
                return field.Key.DeclaringType.Name + "::" + field.Key.Name;
            case SemanticExpression.Field { Receiver: { } receiver } field:
                return Key(receiver, resolve, depth + 1) is { } owner ? owner + "." + field.Key.Name : null;
            case SemanticExpression.Call { Receiver: { } receiver, Arguments.Length: 0 } getter when Semantics.InlinedAccessorPurity.IsPureLoad(getter):
                return Key(receiver, resolve, depth + 1) is { } target ? target + "." + (getter.Method?.Name ?? getter.DisplayName) + "()" : null;
            case SemanticExpression.Call math when ValueFunctionTemplates.IsMath(math):
            {
                var arguments = new List<string>();
                foreach (var argument in math.Arguments)
                {
                    if (Expand(argument, resolve, depth + 1) is not { } expanded)
                    {
                        return null;
                    }

                    arguments.Add(expanded.ToString());
                }

                if (math.Method?.Name is "Min" or "Max")
                {
                    arguments.Sort(StringComparer.Ordinal);
                }

                return (math.Method?.Name ?? math.DisplayName) + "(" + string.Join(",", arguments) + ")";
            }
            default:
                return null;
        }
    }

    public override string ToString() =>
        string.Join("+", _terms.OrderBy(pair => pair.Key, StringComparer.Ordinal).Select(pair => pair.Value.ToString("R", CultureInfo.InvariantCulture) + "*" + pair.Key));

    private static FloatPolynomial Scalar(double number) => new(number == 0 ? [] : new Dictionary<string, double> { [""] = number });

    private static FloatPolynomial Atom(string key) => new(new Dictionary<string, double> { [key] = 1 });

    private FloatPolynomial? Scaled(double factor)
    {
        if (!double.IsFinite(factor))
        {
            return null;
        }

        var scaled = new Dictionary<string, double>(_terms.Count);
        foreach (var pair in _terms)
        {
            var next = pair.Value * factor;
            if (!double.IsFinite(next))
            {
                return null;
            }

            if (Math.Abs(next) > Tolerance)
            {
                scaled[pair.Key] = next;
            }
        }

        return new FloatPolynomial(scaled);
    }

    private FloatPolynomial? Plus(FloatPolynomial other, double sign)
    {
        var sum = new Dictionary<string, double>(_terms);
        foreach (var (term, coefficient) in other._terms)
        {
            var next = sum.GetValueOrDefault(term) + sign * coefficient;
            if (!double.IsFinite(next))
            {
                return null;
            }

            if (Math.Abs(next) <= Tolerance)
            {
                sum.Remove(term);
            }
            else
            {
                sum[term] = next;
            }
        }

        return sum.Count > MaximumTerms ? null : new FloatPolynomial(sum);
    }

    private FloatPolynomial? Times(FloatPolynomial other)
    {
        if (_terms.Count * other._terms.Count > MaximumTerms)
        {
            return null;
        }

        var product = new Dictionary<string, double>();
        foreach (var (left, a) in _terms)
        {
            foreach (var (right, b) in other._terms)
            {
                var term = Join(left, right);
                var next = product.GetValueOrDefault(term) + a * b;
                if (!double.IsFinite(next))
                {
                    return null;
                }

                if (Math.Abs(next) <= Tolerance)
                {
                    product.Remove(term);
                }
                else
                {
                    product[term] = next;
                }
            }
        }

        return new FloatPolynomial(product);
    }

    private static string Join(string left, string right)
    {
        if (left.Length == 0)
        {
            return right;
        }

        if (right.Length == 0)
        {
            return left;
        }

        var atoms = left.Split('·').Concat(right.Split('·')).ToArray();
        Array.Sort(atoms, StringComparer.Ordinal);
        return string.Join('·', atoms);
    }

    private static bool TryNumber(SemanticExpression expression, out double number)
    {
        number = 0;
        if (expression is not SemanticExpression.Constant { Value: var value })
        {
            return false;
        }

        switch (value)
        {
            case float single:
                number = single;
                return double.IsFinite(number);
            case double wide:
                number = wide;
                return double.IsFinite(number);
            case int or long or short or sbyte or byte:
                number = Convert.ToDouble(value, CultureInfo.InvariantCulture);
                return double.IsFinite(number);
            default:
                return false;
        }
    }
}
