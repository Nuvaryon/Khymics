using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 浮点 → 整数转换在 ARM 上的 +Inf 哨兵，一般形。
/// <para>
/// <c>il2cpp_codegen_cast_double_to_int&lt;T&gt;</c>（2021.2–6000：<c>value == HUGE_VAL ? INT_MIN : (T)value</c>，int64 取 INT64_MIN，
/// 更窄的有符号类型取 0；2020.3 写成 <c>(T)-value</c>，取值相同）内联之后，clang 常把用到转换结果的纯运算 F 提进两臂，并在常数那一臂上
/// 算掉：<c>x == +Inf ? F(INT_MIN) : F((int)x)</c>。实测 F 有 <c>Math.Max(1, ·)</c>（常数臂 1）、<c>· / 60</c>（-35791394）、
/// <c>· * 5</c>（INT_MIN）、<c>(double)·</c>（-2147483648.0 的位型）、<c>(· &amp; 255) / 255f</c>（0f），F 为空时就是
/// <c>INT_MIN</c> 本身。C# 里 <c>(int)x</c> 对 ±Inf 得 INT_MIN（il2cpp 加这条比较正是为了在 ARM 上做出这个值），所以整个选择就是
/// F((int)x) 那一臂。
/// </para>
/// <para>
/// 判据：条件是 <c>x == 特殊值</c> / <c>x != 特殊值</c>（IEEE 位型或 ±Inf / NaN 常数；后者两臂对调）；转换臂里至少一处是对 x 的
/// 浮点 → 整数转换，转换的操作数与 x 只差取整 / 浮点加宽（<c>(int)Math.Floor(y)</c> 的 <c>fcvtms(y)</c> 对比较的 <c>Math.Floor(y)</c>；
/// 取整、加宽都不改变「是不是 ±Inf」）；把每一处换成该宽度的最小值后，转换臂按 IEEE / C# 的运算语义算得出常数，并与常数臂逐位相同
/// （选择本身是逐位的：浮点臂对整数常数比位型）。算不出（有别的变量、未知调用、除零、会抛异常的溢出）就不收。
/// 返回转换臂本身，不做替换。只看 IR 形状，不绑 Unity 版本、脚本或方法名。
/// </para>
/// </summary>
public static class FloatToIntSentinelFold
{
    /// <summary><c>ssa.select</c> / <c>cselect</c> 形的入口；<paramref name="resolve"/> 把局部换成它的定义（缺省不换）。</summary>
    public static SemanticExpression? TryFoldSelect(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression>? resolve = null)
    {
        ArgumentNullException.ThrowIfNull(expression);
        return expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ssa.select" or "cselect",
            Arguments: [var condition, var whenTrue, var whenFalse]
        }
            ? TryFold(condition, whenTrue, whenFalse, resolve)
            : null;
    }

    public static SemanticExpression? TryFold(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        Func<SemanticExpression, SemanticExpression>? resolve = null)
    {
        ArgumentNullException.ThrowIfNull(condition);
        ArgumentNullException.ThrowIfNull(whenTrue);
        ArgumentNullException.ThrowIfNull(whenFalse);
        resolve ??= static expression => expression;
        if (!TrySpecialCompare(condition, resolve, out var compared, out var equal))
        {
            return null;
        }

        var (constant, converted) = equal ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        if (Evaluate(constant, new Scan(null, resolve), 0) is not { } expected)
        {
            return null;
        }

        var scan = new Scan(Core(compared, resolve), resolve);
        if (Evaluate(converted, scan, 0) is { } actual
            && scan.Occurrences > 0
            && SameBits(actual, expected))
        {
            return converted;
        }

        // LLVM 可以把 i32 的 fptosi 放宽成 64 位的转换（越界的结果本就是 poison），哨兵臂仍是 32 位的 INT_MIN
        // （<c>mov w, #0x80000000</c>，零扩展进 x）：转换臂就是那次转换本身、它的 64 位只来自寄存器（符号未定）时，按 32 位的哨兵比。
        return ConversionWidth(converted, Core(compared, resolve), resolve) == 64
            && resolve(converted).Type is TypeConstraint.Integer { Signedness: Signedness.Unknown }
            && SameBits(Bits.Integer(int.MinValue, 32), expected)
                ? converted
                : null;
    }

    /// <summary>
    /// <c>x == S</c> / <c>x != S</c> / <c>!(…)</c>，或 NZCV 上的 <c>eq</c> / <c>ne</c>（标志来自浮点比较）；S 是 IEEE 特殊值。
    /// <paramref name="equal"/> 为 true 时条件成立那一臂是常数臂。
    /// </summary>
    private static bool TrySpecialCompare(
        SemanticExpression condition,
        Func<SemanticExpression, SemanticExpression> resolve,
        out SemanticExpression compared,
        out bool equal)
    {
        compared = condition;
        equal = true;
        var current = resolve(condition);
        while (current is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            equal = !equal;
            current = resolve(negated);
        }

        SemanticExpression left;
        SemanticExpression right;
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "==" or "eq" or "ceq" or "!=" or "ne" } binary:
                equal ^= binary.Operator is "!=" or "ne";
                left = binary.Left;
                right = binary.Right;
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.condition.eq" or "arm64.condition.ne",
                Arguments: [var flags]
            } code when FloatCompare(resolve(flags)) is { } operands:
                equal ^= code.Name == "arm64.condition.ne";
                (left, right) = operands;
                break;
            default:
                return false;
        }

        if (FloatToIntSentinel.IsIeee754Special(resolve(right)))
        {
            compared = left;
            return true;
        }

        if (FloatToIntSentinel.IsIeee754Special(resolve(left)))
        {
            compared = right;
            return true;
        }

        return false;
    }

    private static (SemanticExpression Left, SemanticExpression Right)? FloatCompare(SemanticExpression flags) =>
        flags switch
        {
            SemanticExpression.Binary { Operator: "compare.f" or "arm64.fcmp" or "ssa.floatcompare" } binary =>
                (binary.Left, binary.Right),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "compare.f" or "arm64.fcmp" or "ssa.floatcompare",
                Arguments: [var first, var second]
            } => (first, second),
            _ => null
        };

    /// <summary>求值时的上下文：被比较的值（剥过取整 / 加宽），以及见到的转换处数。</summary>
    private sealed class Scan(SemanticExpression? compared, Func<SemanticExpression, SemanticExpression> resolve)
    {
        public SemanticExpression? Compared { get; } = compared;

        public Func<SemanticExpression, SemanticExpression> Resolve { get; } = resolve;

        public int Occurrences { get; set; }
    }

    /// <summary>算出来的位：整数取低 <see cref="Width"/> 位；浮点是 <see cref="Width"/> 位的 IEEE 位型。</summary>
    private readonly record struct Bits(ulong Raw, int Width, bool Real)
    {
        public static Bits Integer(ulong raw, int width) => new(Low(raw, width), width, false);

        public static Bits Integer(long raw, int width) => Integer(unchecked((ulong)raw), width);

        public static Bits Floating(double value, int width) =>
            width == 32
                ? new(BitConverter.SingleToUInt32Bits((float)value), 32, true)
                : new(BitConverter.DoubleToUInt64Bits(value), 64, true);

        public double Number => Width == 32
            ? BitConverter.UInt32BitsToSingle(unchecked((uint)Raw))
            : BitConverter.UInt64BitsToDouble(Raw);

        public long Signed => SignedAt(Raw, Width);
    }

    private static ulong Low(ulong raw, int width) =>
        width >= 64 ? raw : raw & ((1UL << width) - 1);

    private static long SignedAt(ulong raw, int width) =>
        width >= 64 ? unchecked((long)raw) : unchecked((long)(raw << (64 - width))) >> (64 - width);

    private static Bits? Evaluate(SemanticExpression expression, Scan scan, int depth)
    {
        if (depth > 24)
        {
            return null;
        }

        if (scan.Compared is { } compared && ConversionWidth(expression, compared, scan.Resolve) is { } width)
        {
            scan.Occurrences++;
            return Bits.Integer(width >= 64 ? long.MinValue : int.MinValue, width);
        }

        switch (expression)
        {
            case SemanticExpression.Constant constant:
                return Constant(constant);
            case SemanticExpression.Unary unary:
                return Unary(unary, scan, depth);
            case SemanticExpression.Binary binary:
                return Binary(binary, scan, depth);
            case SemanticExpression.Call call:
                return MinMax(call, scan, depth);
            // 标量读广播立即数（movi / dup）读到的就是那个立即数；宽度对不上时 SameBits 不认。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [var lane] }:
                return Evaluate(lane, scan, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var test, var first, var second]
            }:
                return Evaluate(test, scan, depth + 1) is { Real: false } truth
                    ? Evaluate(truth.Raw != 0 ? first : second, scan, depth + 1)
                    : null;
            default:
                var resolved = scan.Resolve(expression);
                return ReferenceEquals(resolved, expression) ? null : Evaluate(resolved, scan, depth + 1);
        }
    }

    private static Bits? Constant(SemanticExpression.Constant constant)
    {
        var real = FloatWidth(constant.Type);
        switch (constant.Value)
        {
            case float single:
                return Bits.Floating(single, real ?? 32);
            case double number:
                return Bits.Floating(number, real ?? 64);
            case bool flag:
                return Bits.Integer(flag ? 1UL : 0UL, 1);
            case char:
                return null;
            case { } raw when SemanticConstants.TryInt64(raw, out var value):
                // 浮点类型上的整数立即数是 fmov 搬进来的位型。
                return real is { } width
                    ? new Bits(Low(unchecked((ulong)value), width), width, true)
                    : Bits.Integer(value, IntegerWidth(constant.Type) ?? RawWidth(raw));
            default:
                return null;
        }
    }

    private static int RawWidth(object raw) => raw switch
    {
        long or ulong => 64,
        int or uint => 32,
        short or ushort => 16,
        _ => 8
    };

    private static Bits? Unary(SemanticExpression.Unary unary, Scan scan, int depth)
    {
        if (Evaluate(unary.Operand, scan, depth + 1) is not { } operand)
        {
            return null;
        }

        var toReal = FloatWidth(unary.Type);
        var toInteger = IntegerWidth(unary.Type);
        var from = IntegerWidth(unary.Operand.Type) is { } typed && typed <= operand.Width ? typed : operand.Width;
        return unary.Operator switch
        {
            "float_convert" or "int_convert" or "uint_convert" or "cast" =>
                Convert(operand, unary.Operand.Type, toReal, toInteger, unary.Operator == "uint_convert", IsUnsigned(unary.Type) || unary.Operator == "uint_convert"),
            "sign_extend" when !operand.Real && toInteger is { } wide => Bits.Integer(SignedAt(operand.Raw, from), wide),
            "zero_extend" when !operand.Real && toInteger is { } wide => Bits.Integer(Low(operand.Raw, from), wide),
            "truncate" when !operand.Real && toInteger is { } narrow => Bits.Integer(operand.Raw, narrow),
            "-" when operand.Real => Bits.Floating(-operand.Number, operand.Width),
            "-" => Bits.Integer(0UL - operand.Raw, toInteger ?? operand.Width),
            "~" when !operand.Real => Bits.Integer(~operand.Raw, toInteger ?? operand.Width),
            _ => null
        };
    }

    private static Bits? Convert(Bits operand, TypeConstraint from, int? toReal, int? toInteger, bool unsignedSource, bool unsignedTarget)
    {
        if (toReal is { } real)
        {
            if (operand.Real)
            {
                return Bits.Floating(operand.Number, real);
            }

            // 整数 → 浮点直接舍入到目标宽度（long → float 不经 double，免得二次舍入）。
            var unsigned = unsignedSource || IsUnsigned(from);
            return real == 32
                ? new Bits(BitConverter.SingleToUInt32Bits(unsigned ? (float)operand.Raw : (float)operand.Signed), 32, true)
                : new Bits(BitConverter.DoubleToUInt64Bits(unsigned ? (double)operand.Raw : (double)operand.Signed), 64, true);
        }

        if (toInteger is not { } integer)
        {
            return null;
        }

        if (!operand.Real)
        {
            return Bits.Integer(IsUnsigned(from) ? operand.Raw : unchecked((ulong)operand.Signed), integer);
        }

        // 常数浮点转整数（不是被比较的那个值）：只认有限、落在目标范围里的值，越界的结果各平台不一。
        var whole = Math.Truncate(operand.Number);
        if (unsignedTarget)
        {
            if (!double.IsFinite(whole)
                || whole < 0
                || whole >= (integer >= 64 ? 18446744073709551616.0 : (double)(1UL << integer)))
            {
                return null;
            }

            return Bits.Integer((ulong)whole, integer);
        }

        if (!double.IsFinite(whole)
            || whole < -(double)(1L << Math.Min(integer - 1, 62))
            || whole >= (double)(1L << Math.Min(integer - 1, 62)))
        {
            return null;
        }

        return Bits.Integer((long)whole, integer);
    }

    private static Bits? Binary(SemanticExpression.Binary binary, Scan scan, int depth)
    {
        if (Evaluate(binary.Left, scan, depth + 1) is not { } left
            || Evaluate(binary.Right, scan, depth + 1) is not { } right)
        {
            return null;
        }

        if (binary.Operator is "+f" or "-f" or "*f" or "/f")
        {
            return left.Real && right.Real
                ? Floating(binary.Operator, left, right, FloatWidth(binary.Type) ?? Math.Max(left.Width, right.Width))
                : null;
        }

        if (left.Real || right.Real)
        {
            return null;
        }

        if (binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">=")
        {
            return Order(left, binary.Left.Type, right, binary.Right.Type) is { } order
                ? Bits.Integer(
                    binary.Operator switch
                    {
                        "==" => order == 0,
                        "!=" => order != 0,
                        "<" => order < 0,
                        "<=" => order <= 0,
                        ">" => order > 0,
                        _ => order >= 0
                    }
                        ? 1UL
                        : 0UL,
                    1)
                : null;
        }

        var width = IntegerWidth(binary.Type) is { } typed and > 1 ? typed : Math.Max(left.Width, right.Width);
        var shift = (int)(right.Raw & (width <= 32 ? 31UL : 63UL));
        switch (binary.Operator)
        {
            case "+":
                return Bits.Integer(left.Raw + right.Raw, width);
            case "-":
                return Bits.Integer(left.Raw - right.Raw, width);
            case "*":
                return Bits.Integer(left.Raw * right.Raw, width);
            case "&":
                return Bits.Integer(left.Raw & right.Raw, width);
            case "|":
                return Bits.Integer(left.Raw | right.Raw, width);
            case "^":
                return Bits.Integer(left.Raw ^ right.Raw, width);
            case "<<":
                return Bits.Integer(left.Raw << shift, width);
            case ">>":
                return Bits.Integer(SignedAt(left.Raw, width) >> shift, width);
            case ">>u":
                return Bits.Integer(Low(left.Raw, width) >> shift, width);
            case "/" or "%":
            {
                var dividend = SignedAt(left.Raw, width);
                var divisor = SignedAt(right.Raw, width);
                // 除零、MinValue / -1 在 C# 里抛异常，机器上不抛：两边不是同一个值。
                if (divisor == 0 || divisor == -1 && dividend == SignedAt(1UL << (width - 1), width))
                {
                    return null;
                }

                return Bits.Integer(binary.Operator == "/" ? dividend / divisor : dividend % divisor, width);
            }
            case "/u" or "%u":
            {
                var dividend = Low(left.Raw, width);
                var divisor = Low(right.Raw, width);
                if (divisor == 0)
                {
                    return null;
                }

                return Bits.Integer(binary.Operator == "/u" ? dividend / divisor : dividend % divisor, width);
            }
            default:
                return null;
        }
    }

    private static Bits Floating(string @operator, Bits left, Bits right, int width)
    {
        if (width == 32)
        {
            var a = (float)left.Number;
            var b = (float)right.Number;
            var single = @operator switch
            {
                "+f" => a + b,
                "-f" => a - b,
                "*f" => a * b,
                _ => a / b
            };
            return new Bits(BitConverter.SingleToUInt32Bits(single), 32, true);
        }

        var x = left.Number;
        var y = right.Number;
        var number = @operator switch
        {
            "+f" => x + y,
            "-f" => x - y,
            "*f" => x * y,
            _ => x / y
        };
        return new Bits(BitConverter.DoubleToUInt64Bits(number), 64, true);
    }

    /// <summary><c>Math</c> / <c>MathF</c> / <c>Mathf</c> 的 <c>Max</c> / <c>Min</c>；别的调用语义未知，不算。</summary>
    private static Bits? MinMax(SemanticExpression.Call call, Scan scan, int depth)
    {
        if (call is not
            {
                Receiver: null,
                Arguments: [var first, var second],
                Method: { Name: "Max" or "Min" } method
            }
            || !IsMathOwner(method.DeclaringType)
            || Evaluate(first, scan, depth + 1) is not { } a
            || Evaluate(second, scan, depth + 1) is not { } b)
        {
            return null;
        }

        var max = method.Name == "Max";
        if (a.Real && b.Real)
        {
            if (double.IsNaN(a.Number) || double.IsNaN(b.Number))
            {
                return null;
            }

            return Bits.Floating(
                max ? Math.Max(a.Number, b.Number) : Math.Min(a.Number, b.Number),
                FloatWidth(call.Type) ?? Math.Max(a.Width, b.Width));
        }

        if (a.Real || b.Real || Order(a, first.Type, b, second.Type) is not { } order)
        {
            return null;
        }

        var width = IntegerWidth(call.Type) ?? Math.Max(a.Width, b.Width);
        var (picked, type) = (max ? order >= 0 : order <= 0) ? (a, first.Type) : (b, second.Type);
        return Bits.Integer(IsUnsigned(type) ? picked.Raw : unchecked((ulong)picked.Signed), width);
    }

    /// <summary>
    /// 整数比较的次序：符号性取自操作数类型（ARM 的条件码把它留在类型上）；两边都没标、而有符号 / 无符号比出来不一样时不认。
    /// </summary>
    private static int? Order(Bits left, TypeConstraint leftType, Bits right, TypeConstraint rightType)
    {
        var signed = left.Signed.CompareTo(right.Signed);
        var unsigned = left.Raw.CompareTo(right.Raw);
        var kinds = new[] { Sign(leftType), Sign(rightType) }
            .Where(kind => kind is not Signedness.Unknown)
            .Distinct()
            .ToArray();
        return kinds switch
        {
            [Signedness.Signed] => signed,
            [Signedness.Unsigned] => unsigned,
            _ => signed == unsigned ? signed : null
        };
    }

    private static Signedness Sign(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer => integer.Signedness,
        TypeConstraint.Enum enumeration => enumeration.Underlying.Signedness,
        _ => Signedness.Unknown
    };

    /// <summary>
    /// 这里是不是一次对被比较值的浮点 → 整数转换（局部按定义看）：<c>fcvtzs</c> 形的 <c>float_convert</c> / <c>cast</c>，
    /// 或带取整的 <c>fcvtms / fcvtps / fcvtns / fcvtas</c>。返回结果的整数宽度。
    /// </summary>
    private static int? ConversionWidth(
        SemanticExpression expression,
        SemanticExpression compared,
        Func<SemanticExpression, SemanticExpression> resolve)
    {
        var current = resolve(expression);
        if (IntegerWidth(current.Type) is not { } width || width < 8)
        {
            return null;
        }

        return current switch
        {
            SemanticExpression.Unary { Operator: "float_convert" or "int_convert" or "cast", Operand: var operand }
                when Sign(current.Type) != Signedness.Unsigned
                    && (FloatWidth(operand.Type) is not null || FloatWidth(resolve(operand).Type) is not null) =>
                SameCore(operand, compared, resolve) ? width : null,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.fcvtzs" or "arm64.fcvtms" or "arm64.fcvtps" or "arm64.fcvtns" or "arm64.fcvtas",
                Arguments: [var operand]
            } => SameCore(operand, compared, resolve) ? width : null,
            _ => null
        };
    }

    private static bool SameCore(
        SemanticExpression operand,
        SemanticExpression compared,
        Func<SemanticExpression, SemanticExpression> resolve)
    {
        var core = Core(operand, resolve);
        return Same(core, compared) || Same(resolve(core), resolve(compared));
    }

    /// <summary>
    /// 同一个值：只认没有调用 / 分配的纯表达式（同一选择里读两次，中间没有别的写）。比较的值常是一整棵算式
    /// （<c>_posTile.x * 10000f</c>），比较那一份和转换那一份证据不同，按树比（运算、局部号、字段、常量、转换宽度）。
    /// </summary>
    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        (FloatToIntSentinel.SameValue(left, right) || SameTree(left, right))
        && SemanticExpressionWalk.All(left).All(node => node is SemanticExpression.Constant
            or SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Unary
            or SemanticExpression.Binary
            || node is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal));

    private static bool SameTree(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) => first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) => Equals(first.Value, second.Value),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null
                    ? second.Receiver is null
                    : second.Receiver is not null && SameTree(first.Receiver, second.Receiver)),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator && SameTree(first.Left, second.Left) && SameTree(first.Right, second.Right),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && FloatWidth(first.Type) == FloatWidth(second.Type)
                && IntegerWidth(first.Type) == IntegerWidth(second.Type)
                && SameTree(first.Operand, second.Operand),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameTree(first.Array, second.Array)
                && SameTree(first.Index, second.Index)
                && (first.Second is null
                    ? second.Second is null
                    : second.Second is not null && SameTree(first.Second, second.Second)),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments.Zip(second.Arguments, SameTree).All(same => same),
            _ => false
        };

    /// <summary>剥掉取整（<c>frint*</c> / <c>Math.Floor</c> 一类）与浮点加宽：它们都不改变「是不是 ±Inf」。</summary>
    private static SemanticExpression Core(
        SemanticExpression expression,
        Func<SemanticExpression, SemanticExpression> resolve)
    {
        var current = expression;
        for (var guard = 0; guard < 8; guard++)
        {
            var resolved = resolve(current);
            SemanticExpression? inner = resolved switch
            {
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.frintm" or "arm64.frintp" or "arm64.frintn" or "arm64.frinta"
                        or "arm64.frintz" or "arm64.frintx" or "arm64.frinti",
                    Arguments: [var operand]
                } => operand,
                SemanticExpression.Call
                {
                    Receiver: null,
                    Arguments: [var operand],
                    Method: { Name: "Floor" or "Ceiling" or "Ceil" or "Round" or "Truncate" } method
                } when IsMathOwner(method.DeclaringType) => operand,
                SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var operand }
                    when FloatWidth(resolved.Type) is { } to
                        && (FloatWidth(operand.Type) ?? FloatWidth(resolve(operand).Type)) is { } source
                        && to >= source => operand,
                _ => null
            };
            if (inner is null)
            {
                return current;
            }

            current = inner;
        }

        return current;
    }

    private static bool IsMathOwner(TypeKey owner) =>
        owner.Namespace == "System" && owner.Name is "Math" or "MathF"
        || owner.Namespace == "UnityEngine" && owner.Name == "Mathf";

    private static bool SameBits(Bits actual, Bits expected)
    {
        if (actual.Real && expected.Real)
        {
            return actual.Width == expected.Width
                ? actual.Raw == expected.Raw
                : Bits.Floating(expected.Number, actual.Width).Raw == actual.Raw
                    && Bits.Floating(actual.Number, expected.Width).Raw == expected.Raw;
        }

        // 整数常数对浮点臂比位型；对整数臂比低位。高出转换臂宽度的位只许是零扩展或符号扩展。
        return !expected.Real
            && Fits(expected, actual.Width)
            && Low(expected.Raw, actual.Width) == Low(actual.Raw, actual.Width);
    }

    private static bool Fits(Bits value, int width)
    {
        if (value.Width <= width)
        {
            return true;
        }

        var high = value.Raw >> width;
        var ones = value.Width >= 64 ? ulong.MaxValue >> width : (1UL << (value.Width - width)) - 1;
        return high == 0 || high == ones && ((value.Raw >> (width - 1)) & 1) == 1;
    }

    private static int? IntegerWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and <= 64 } integer => integer.Width,
        TypeConstraint.Enum enumeration => enumeration.Underlying.Width,
        TypeConstraint.ManagedValue { Type: { Namespace: "System" } key } => key.Name switch
        {
            "SByte" or "Byte" => 8,
            "Int16" or "UInt16" => 16,
            "Int32" or "UInt32" => 32,
            "Int64" or "UInt64" => 64,
            _ => null
        },
        _ => null
    };

    private static int? FloatWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: 32 or 64 } real => real.Width,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } => 32,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } => 64,
        _ => null
    };

    private static bool IsUnsigned(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Signedness: Signedness.Unsigned } => true,
        TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned } => true,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" or "UInt16" or "UInt32" or "UInt64" } } => true,
        _ => false
    };
}
