using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 整数比较的保守区间证明：一组已知成立的事实（<c>n &gt;= 1</c>、<c>x - 1 &gt;= 2</c>、<c>k &lt; 10</c>……）给局部 / 形参定上下界，
/// 再对目标比较两侧做区间运算，整段区间都满足时才算证得。
///
/// 只认有符号整数：常量、局部、形参、加减、取负、乘常数、符号扩展，以及语义层由 smax / smin 合成的整数 Math.Max / Math.Min；
/// 符号未定的整数只在不看符号的地方按有符号读——<c>==</c> / <c>!=</c> 的两侧（比的是位模式）、smax / smin 的实参（指令本身就是有符号的）、
/// 两侧区间都不为负的有序比较（符号位为 0，两种读法同一个数）；别的有序比较和事实仍要明确有符号（无符号条件码折出的也是普通运算符，靠操作数类型区分）。
/// 值不落在类型范围里（可能溢出回绕）就当证不出。数组的 <c>Length</c> 也是原子（ECMA-335 数组长度非负，起点就是
/// [0, int.MaxValue]），数组按访问路径（局部、形参、字段链）认；事实在求值点成立由调用方负责，与读到的局部一样。
/// 截断只在区间已经落在窄类型里时当作不变。常数长度新建数组的 <c>Length</c> 就是那个常数。无符号比较、调用、别的字段一律未知。证不出只会让调用方保持原来的写法。
/// </summary>
internal static class IntegerIntervals
{
    internal readonly record struct UnsignedRange(SemanticExpression Subject, int Width, ulong Low, ulong High)
    {
        public ulong Mask => ulong.MaxValue >> (64 - Width);
    }

    // Collect either outcome in the unsigned word domain before mapping it into
    // the source type's order. Keep strict endpoints in Int128 until clipped.
    internal static UnsignedRange? UnsignedComparison(SemanticExpression expression, bool whenTrue = true)
    {
        if (expression is not SemanticExpression.Binary
            { Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare)
            return null;
        var subject = compare.Left;
        var limit = compare.Right;
        var below = compare.Operator[0] == '<';
        if (!SemanticConstants.TryInt64(limit, out var constant))
        {
            if (!SemanticConstants.TryInt64(subject, out constant))
                return null;
            (subject, limit) = (limit, subject);
            below = !below;
        }
        if (subject.Type is not TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer
            || limit.Type is not TypeConstraint.Integer other || other.Width != integer.Width
            || !compare.Operator.EndsWith('u') && integer.Signedness != Signedness.Unsigned && !integer.IsCharacter)
            return null;

        var width = integer.Width;
        var mask = ulong.MaxValue >> (64 - width);
        Int128 bound = unchecked((ulong)constant) & mask;
        var inclusive = compare.Operator.Contains('=') == whenTrue;
        var lower = below == whenTrue;
        Int128 low = lower ? 0 : inclusive ? bound : bound + 1;
        Int128 high = lower ? inclusive ? bound : bound - 1 : mask;
        return low > high || low == 0 && high == mask ? null
            : new UnsignedRange(subject, width, (ulong)low, (ulong)high);
    }

    private readonly record struct Range(long Low, long High)
    {
        public static Range Of(long value) => new(value, value);
    }

    public static bool Proves(SemanticExpression goal, IEnumerable<SemanticExpression> facts)
    {
        ArgumentNullException.ThrowIfNull(goal);
        ArgumentNullException.ThrowIfNull(facts);
        var known = new Dictionary<string, Range>();
        foreach (var fact in facts)
        {
            Constrain(fact, known);
        }

        // 相等 / 不等比的是位模式，与符号性无关：一侧是（经截断 / 扩展的）常量时按它宽度的补码取值，符号性未定也行。
        // 有序比较两侧符号未定（64 位比较的条件码符号不记在操作数上）：两侧区间都不为负时符号位都是 0，按有符号、无符号读是同一个数，也能比。
        if (goal is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } compare)
        {
            return false;
        }

        var bitwise = compare.Operator is "==" or "!=";
        var agnostic = !bitwise
            && !(IsSigned(compare.Left) && IsSigned(compare.Right))
            && IsSigned(compare.Left, unknown: true)
            && IsSigned(compare.Right, unknown: true);
        return (bitwise ? Folded(compare.Left) is not null || IsSigned(compare.Left, unknown: true) : IsSigned(compare.Left) || agnostic)
            && (bitwise ? Folded(compare.Right) is not null || IsSigned(compare.Right, unknown: true) : IsSigned(compare.Right) || agnostic)
            && (Folded(compare.Left) is { } leftConstant ? Range.Of(leftConstant) : Evaluate(compare.Left, known)) is { } left
            && (Folded(compare.Right) is { } rightConstant ? Range.Of(rightConstant) : Evaluate(compare.Right, known)) is { } right
            && (!agnostic || left.Low >= 0 && right.Low >= 0)
            && compare.Operator switch
            {
                "<" => left.High < right.Low,
                "<=" => left.High <= right.Low,
                ">" => left.Low > right.High,
                ">=" => left.Low >= right.High,
                "!=" => left.High < right.Low || left.Low > right.High,
                "==" => left.Low == left.High && right.Low == right.High && left.Low == right.Low,
                _ => false
            };
    }

    /// <summary>事实 <c>atom + k op c</c>（两侧可对调）收紧那个局部 / 形参的界。</summary>
    private static void Constrain(SemanticExpression fact, Dictionary<string, Range> known)
    {
        if (fact is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" } compare
            || !IsSigned(compare.Left)
            || !IsSigned(compare.Right))
        {
            return;
        }

        var (side, constant, op) = Constant(compare.Right) is { } right
            ? (compare.Left, right, compare.Operator)
            : Constant(compare.Left) is { } left
                ? (compare.Right, left, Flip(compare.Operator))
                : (null, 0L, "");
        if (side is null || Split(side) is not { } split || AtomRange(split.Atom) is not { } type)
        {
            return;
        }

        // atom + offset op constant → atom op constant - offset。
        long limit;
        try
        {
            limit = checked(constant - split.Offset);
        }
        catch (OverflowException)
        {
            return;
        }

        var key = Key(split.Atom)!;
        var current = known.TryGetValue(key, out var existing) ? existing : type;
        var (low, high) = op switch
        {
            ">=" => (Math.Max(current.Low, limit), current.High),
            ">" => (limit == long.MaxValue ? current.Low : Math.Max(current.Low, limit + 1), current.High),
            "<=" => (current.Low, Math.Min(current.High, limit)),
            "<" => (current.Low, limit == long.MinValue ? current.High : Math.Min(current.High, limit - 1)),
            "==" => (Math.Max(current.Low, limit), Math.Min(current.High, limit)),
            _ => (current.Low, current.High)
        };
        if (low <= high)
        {
            known[key] = new Range(low, high);
        }
    }

    private static Range? Evaluate(SemanticExpression expression, Dictionary<string, Range> known)
    {
        var type = TypeRange(expression);
        Range? value = expression switch
        {
            SemanticExpression.Constant => Constant(expression) is { } number ? Range.Of(number) : null,
            // 刚分配的数组：长度就是分配时的常数（DataShop 的 `new int[6]`，定义代进来之后条件读的就是它的 Length）。
            SemanticExpression.Field { Key.Name: "Length", Receiver: SemanticExpression.NewArray { Rank: 1, Length: var allocated } }
                when Folded(allocated) is { } count && count >= 0 => Range.Of(count),
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field when Key(expression) is { } key =>
                known.TryGetValue(key, out var bound) ? bound : AtomRange(expression),
            SemanticExpression.Unary { Operator: "-" } negate =>
                Evaluate(negate.Operand, known) is { } operand && operand.Low != long.MinValue ? new Range(-operand.High, -operand.Low) : null,
            SemanticExpression.Unary { Operator: "sign_extend" } widen => Evaluate(widen.Operand, known),
            // 截断：区间已经落在窄类型里时值不变，否则回绕，未知。
            SemanticExpression.Unary { Operator: "truncate" } narrow =>
                Evaluate(narrow.Operand, known) is { } wide && type is { } target && wide.Low >= target.Low && wide.High <= target.High ? wide : null,
            SemanticExpression.Binary { Operator: "+" } add =>
                Evaluate(add.Left, known) is { } a && Evaluate(add.Right, known) is { } b ? Sum(a, b) : null,
            SemanticExpression.Binary { Operator: "-" } subtract =>
                Evaluate(subtract.Left, known) is { } a && Evaluate(subtract.Right, known) is { } b && b.Low != long.MinValue
                    ? Sum(a, new Range(-b.High, -b.Low))
                    : null,
            // 整数的 Math.Max / Math.Min 是语义层从 smax / smin（或 cmp + csel gt/lt）合成的规范节点，语义就是那条指令。
            SemanticExpression.Call { Receiver: null, Method: { DeclaringType: { Namespace: "System", Name: "Math" } }, DisplayName: "Max" or "Min", Arguments: [var first, var second] } extreme
                when IsSigned(first, unknown: true) && IsSigned(second, unknown: true) =>
                Evaluate(first, known) is { } a && Evaluate(second, known) is { } b
                    ? extreme.DisplayName == "Max"
                        ? new Range(Math.Max(a.Low, b.Low), Math.Max(a.High, b.High))
                        : new Range(Math.Min(a.Low, b.Low), Math.Min(a.High, b.High))
                    : null,
            SemanticExpression.Binary { Operator: "*" } multiply when Constant(multiply.Right) is { } factor =>
                Evaluate(multiply.Left, known) is { } a ? Scale(a, factor) : null,
            SemanticExpression.Binary { Operator: "*" } multiply when Constant(multiply.Left) is { } factor =>
                Evaluate(multiply.Right, known) is { } a ? Scale(a, factor) : null,
            _ => type
        };

        // 落到类型范围之外就是会回绕：不再可信。
        return value is { } result && type is { } bounds && result.Low >= bounds.Low && result.High <= bounds.High ? result : null;
    }

    private static Range? Sum(Range a, Range b)
    {
        try
        {
            return new Range(checked(a.Low + b.Low), checked(a.High + b.High));
        }
        catch (OverflowException)
        {
            return null;
        }
    }

    private static Range? Scale(Range a, long factor)
    {
        try
        {
            var x = checked(a.Low * factor);
            var y = checked(a.High * factor);
            return new Range(Math.Min(x, y), Math.Max(x, y));
        }
        catch (OverflowException)
        {
            return null;
        }
    }

    /// <summary>
    /// 常量，或对常量做的截断 / 零扩展 / 符号扩展 / 整数转换：按结果宽度取补码值（宽度未知或不是整数时为空）。
    /// </summary>
    private static long? Folded(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Constant)
        {
            return Constant(expression);
        }

        if (expression is not SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast" } conversion
            || conversion.Type is not TypeConstraint.Integer { Width: > 1 and <= 64 and var width }
            || conversion.Operand.Type is not TypeConstraint.Integer { Width: > 1 and <= 64 and var sourceWidth }
            || Folded(conversion.Operand) is not { } value)
        {
            return null;
        }

        // 先按源宽度取位（零扩展取无符号、其余取补码），再截到结果宽度按补码读。
        var source = sourceWidth == 64 ? value : conversion.Operator == "zero_extend"
            ? value & ((1L << sourceWidth) - 1)
            : (value << (64 - sourceWidth)) >> (64 - sourceWidth);
        return width == 64 ? source : (source << (64 - width)) >> (64 - width);
    }

    private static (SemanticExpression Atom, long Offset)? Split(SemanticExpression expression)
    {
        var peeled = expression is SemanticExpression.Unary { Operator: "sign_extend" } widen ? widen.Operand : expression;
        if (Key(peeled) is not null)
        {
            return (peeled, 0);
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" or "-" } binary && Key(binary.Left) is not null && Constant(binary.Right) is { } offset)
        {
            return binary.Operator == "+" ? (binary.Left, offset) : offset == long.MinValue ? null : (binary.Left, -offset);
        }

        return peeled is SemanticExpression.Binary { Operator: "+" } sum && Key(sum.Right) is not null && Constant(sum.Left) is { } leading
            ? (sum.Right, leading)
            : null;
    }

    private static string? Key(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => "L" + local.Id.ToString(System.Globalization.CultureInfo.InvariantCulture),
            SemanticExpression.Parameter parameter => "P" + parameter.Index.ToString(System.Globalization.CultureInfo.InvariantCulture),
            SemanticExpression.Field { IsStatic: false, Receiver: { } array, Key.Name: "Length" } length
                when ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1 && Path(array) is { } path => "N" + path,
            _ => null
        };

    /// <summary>
    /// 访问路径（局部、形参、静态字段，及其上的实例字段链）的结构键；别的表达式不算。字段按声明类型和名字认，不带 token
    /// （同一字段的键有的带 token、有的不带，见 <see cref="Model.FieldKey.Equals(Model.FieldKey)"/>）。
    /// </summary>
    private static string? Path(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => Key(expression),
            SemanticExpression.Field { IsStatic: true } field => "S" + (field.Key with { Token = null }),
            SemanticExpression.Field { Receiver: { } receiver } field when Path(receiver) is { } owner => owner + "." + (field.Key with { Token = null }),
            _ => null
        };

    /// <summary>原子没有事实时的取值范围：数组长度非负，别的按类型。</summary>
    private static Range? AtomRange(SemanticExpression atom) =>
        Key(atom) is ['N', ..] ? new Range(0, int.MaxValue) : TypeRange(atom);

    private static long? Constant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: not bool } && SemanticConstants.TryInt64(expression, out var value) ? value : null;

    /// <summary>有符号整数（<paramref name="unknown"/> 时符号未定的也算，见类注释）。</summary>
    private static bool IsSigned(SemanticExpression expression, bool unknown = false) =>
        expression is SemanticExpression.Constant { Value: not bool }
        || expression.Type is TypeConstraint.Integer { Width: > 1 and <= 64, IsCharacter: false } integer
            && (integer.Signedness == Signedness.Signed || unknown && integer.Signedness == Signedness.Unknown);

    /// <summary>有符号整数类型的取值范围（符号未定的按有符号：只当「什么值都可能」用，收紧它的事实仍要明确有符号）；常量按 64 位算。</summary>
    private static Range? TypeRange(SemanticExpression expression) =>
        expression.Type switch
        {
            TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: 64, IsCharacter: false } => new Range(long.MinValue, long.MaxValue),
            TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: > 1 and < 64 and var width, IsCharacter: false } =>
                new Range(-(1L << (width - 1)), (1L << (width - 1)) - 1),
            _ when expression is SemanticExpression.Constant => new Range(long.MinValue, long.MaxValue),
            _ => null
        };

    private static string Flip(string op) =>
        op switch
        {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            _ => op
        };
}
