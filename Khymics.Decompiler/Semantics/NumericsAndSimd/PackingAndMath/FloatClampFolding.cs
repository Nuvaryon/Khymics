using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FloatClampFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把内联的 <c>[0, 1]</c> 浮点夹取收成 <c>Mathf.Clamp01</c>。
///
/// Unity 的 <c>Mathf.Clamp01</c> 就是
/// <c>value &lt; 0 ? 0 : (value &gt; 1 ? 1 : value)</c>，ARM64 上是两层
/// <c>csel</c>。1.0f 在寄存器里常还是 <c>1065353216</c> 的位型。这是引擎 API
/// 的内联形状，不是某个脚本的算法。
/// </summary>
public static class FloatClampFolding
{
    private readonly record struct MathTypes(TypeKey Mathf, TypeKey SystemMath);

    /// <param name="exactMinMax">
    /// 末趟才把剩下的单侧选择写回 <c>Mathf.Min / Max</c>：早写的话，后面才露出来的外层选择就认不成 Clamp 了。
    /// </param>
    public static FloatClampFoldingResult Apply(SemanticMethod method, bool exactMinMax = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
        var unityAssembly = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(e => e is SemanticExpression.Call { Method.DeclaringType.Assembly: "UnityEngine.dll" }
                or SemanticExpression.Field { Key.DeclaringType.Assembly: "UnityEngine.dll" })
            ? "UnityEngine.dll"
            : "UnityEngine.CoreModule.dll";
        var mathTypes = new MathTypes(
            new TypeKey(unityAssembly, "UnityEngine", "Mathf"),
            new TypeKey(coreLib, "System", "Math"));
        return ApplyCore(method, exactMinMax, mathTypes);
    }

    private static FloatClampFoldingResult ApplyCore(SemanticMethod method, bool exactMinMax, MathTypes mathTypes)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], definitions, mathTypes, ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                // 定义刚认成 Clamp01，后面的使用就得看见它：Lerp(a, b, Clamp01(t)) 内联后外层 Clamp01 只剩 `c < 0 ? 0 : c`
                // （clang 看穿了 `c > 1`），按旧定义 c 还是两层 select，认不出它已在 [0, 1]，就成了 `Max(Clamp01(t), 0f)`。
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var after }
                    && definitions.ContainsKey(local.Id))
                {
                    definitions[local.Id] = after;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var clamped = folded == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        return new FloatClampFoldingResult(exactMinMax ? RewriteNaNTests(RewriteMinMax(clamped, mathTypes, ref folded), ref folded) : clamped, folded);
    }

    /// <summary>
    /// 夹取都认完之后，剩下的 NaN 位测写回 <c>float.IsNaN</c> / <c>double.IsNaN</c>：<c>(bits(x) &amp; 0x7FFFFFFF) &gt; 0x7F800000</c>
    /// （double 是 0x7FFF…FFFF / 0x7FF0…0）正是 x 为 NaN（sa VehicleInput.Validate 内联进 Vehicle.set_Input 的
    /// <c>float.IsNaN(value.steering) ? 0f : value.steering</c>）。早写的话带 NaN 检查的夹取认不出；留着位运算，发射出来的
    /// <c>(uint)x &amp; 2147483647U</c> 在 C# 里是数值转换、不是取位，值就错了。只认 x 是浮点、掩码与 +Inf 的宽度和 x 一致；<c>&lt;=</c> 是取反。
    /// </summary>
    private static SemanticMethod RewriteNaNTests(SemanticMethod method, ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var tests = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionMap.Map(statements[index], expression => NaNTest(expression, definitions) ?? expression);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                    tests++;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        folded += tests;
        return tests == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? NaNTest(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: ">" or "<=" or ">u" or "<=u" } compare)
        {
            return null;
        }

        var bits = compare.Left;
        while (bits is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" or "unsigned_view" or "signed_view" } wrapped)
        {
            bits = wrapped.Operand;
        }

        if (SemanticDefinitions.Deref(bits, definitions) is not SemanticExpression.Binary { Operator: "&" } masked)
        {
            return null;
        }

        var (rawValue, mask) = IsAbsMask(masked.Right) ? (masked.Left, masked.Right) : (masked.Right, masked.Left);
        var value = UnwrapFloatBits(SemanticDefinitions.Deref(rawValue, definitions));
        if (value.Type is not TypeConstraint.Float { Width: 32 or 64 } floating
            || !SemanticConstants.TryInt64(mask, out var maskBits)
            || !SemanticConstants.TryInt64(compare.Right, out var infinityBits)
            || (maskBits, infinityBits) != (floating.Width == 64 ? (0x7fffffffffffffffL, 0x7ff0000000000000L) : (0x7fffffffL, 0x7f800000L)))
        {
            return null;
        }

        var flag = new TypeConstraint.Integer(1, Signedness.Unsigned, compare.Evidence);
        var isNaN = new SemanticExpression.Call(
            new MethodKey(new TypeKey("mscorlib.dll", "System", floating.Width == 64 ? "Double" : "Single"), "IsNaN"),
            "IsNaN",
            null,
            [value],
            CallDispatch.Direct,
            flag,
            compare.Evidence)
        {
            ParameterTypes = [floating]
        };
        return compare.Operator is ">" or ">u" ? isNaN : new SemanticExpression.Unary("!", isNaN, flag, compare.Evidence);
    }

    private static SemanticExpression UnwrapFloatBits(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Unary { Operator: FloatBitPatternFolding.BitCast, Operand: var operand } => operand,
        SemanticExpression.Call
        {
            Method: { Name: "SingleToInt32Bits" or "DoubleToInt64Bits", DeclaringType: { Namespace: "System", Name: "BitConverter" } },
            Arguments: [var arg]
        } => arg,
        _ => expression
    };

    /// <summary>
    /// 夹取都认完之后，剩下的单侧选择若正好是 <c>Mathf.Max(a, b)</c> = <c>a &gt; b ? a : b</c> 或
    /// <c>Mathf.Min(a, b)</c> = <c>a &lt; b ? a : b</c> 的内联形状就写回调用。两式对 NaN 的行为与选择逐位相同
    /// （比较为假时取第二个）。比较的两边必须正好是两臂；<c>&gt;=</c> / <c>&lt;=</c> 在两值相等时取的臂不同（±0），不收。
    /// </summary>
    private static SemanticMethod RewriteMinMax(SemanticMethod method, MathTypes mathTypes, ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var count = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var before = count;
                var next = SemanticExpressionMap.Map(statements[index], expression =>
                {
                    if (TryExactMinMax(expression, mathTypes) is not { } call)
                    {
                        return expression;
                    }

                    count++;
                    return call;
                });
                if (count != before)
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        if (count == 0)
        {
            return method;
        }

        folded += count;
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? TryExactMinMax(SemanticExpression expression, MathTypes mathTypes)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [SemanticExpression.Binary { Operator: "<" or ">" or "<u" or ">u" } compare, var whenTrue, var whenFalse]
            } select)
        {
            return null;
        }

        var floating = select.Type is TypeConstraint.Float;
        int width;
        var isUnsigned = false;
        if (floating)
        {
            if (compare.Operator is "<u" or ">u")
            {
                return null;
            }

            width = ((TypeConstraint.Float)select.Type).Width;
            if (width is not (32 or 64))
            {
                return null;
            }
        }
        else
        {
            if (select.Type is not TypeConstraint.Integer integer)
            {
                return null;
            }

            isUnsigned = integer.Signedness == Signedness.Unsigned
                || IsUnsigned(compare.Left.Type)
                || IsUnsigned(compare.Right.Type);
            if (isUnsigned != (compare.Operator is "<u" or ">u"))
            {
                return null;
            }

            width = integer.Width;
        }

        var normalizedCompareOp = compare.Operator is "<" or "<u" ? "<" : ">";
        var first = Normalize(whenTrue, floating, width);
        var second = Normalize(whenFalse, floating, width);
        var left = Normalize(compare.Left, floating, width);
        var right = Normalize(compare.Right, floating, width);
        string op;
        if (SameExact(left, first) && SameExact(right, second))
        {
            op = normalizedCompareOp;
        }
        else if (SameExact(left, second) && SameExact(right, first))
        {
            op = normalizedCompareOp == "<" ? ">" : "<";
        }
        else
        {
            return null;
        }

        var name = op == ">" ? "Max" : "Min";
        // UnityEngine.Mathf 只有 32 位 float / int 重载；64 位 double / long 与无符号 uint / ulong 必须用 System.Math。
        var owner = width == 64 || isUnsigned ? mathTypes.SystemMath : mathTypes.Mathf;
        return new SemanticExpression.Call(
            new MethodKey(owner, name),
            name,
            null,
            [first, second],
            CallDispatch.Direct,
            select.Type,
            select.Evidence);
    }

    private static bool IsUnsigned(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };

    /// <summary>浮点选择里的整数常量是寄存器位型（<c>fmov</c> 搬进来的），按对应宽度（32 位 float / 64 位 double）解释。</summary>
    private static SemanticExpression Normalize(SemanticExpression expression, bool floating, int width)
    {
        if (!floating || expression is not SemanticExpression.Constant { Value: not (float or double) } constant)
        {
            return expression;
        }

        if (width == 64 && SemanticConstants.TryInt64(constant.Value, out var rawBits))
        {
            var d = BitConverter.Int64BitsToDouble(rawBits);
            if (double.IsFinite(d))
            {
                return new SemanticExpression.Constant(d, new TypeConstraint.Float(64, constant.Evidence), constant.Evidence);
            }

            return expression;
        }

        return width == 32 && TryFloatBits(constant, out var value)
            ? new SemanticExpression.Constant(value, new TypeConstraint.Float(32, constant.Evidence), constant.Evidence)
            : expression;
    }

    private static bool SameExact(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Constant { Value: { } a }, SemanticExpression.Constant { Value: { } b }) =>
                TryDouble(a, out var x)
                && TryDouble(b, out var y)
                && !double.IsNaN(x)
                && !double.IsNaN(y)
                && BitConverter.DoubleToInt64Bits(x) == BitConverter.DoubleToInt64Bits(y),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key) && a.IsStatic == b.IsStatic
                && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && SameExact(a.Receiver, b.Receiver)),
            _ => false
        };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, mathTypes, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, mathTypes, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, mathTypes, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, definitions, mathTypes, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, mathTypes, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, mathTypes, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, mathTypes, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes,
        ref int folded)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, mathTypes, ref folded),
                Right = Rewrite(binary.Right, definitions, mathTypes, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, mathTypes, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, mathTypes, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, definitions, mathTypes, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, mathTypes, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, mathTypes, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, mathTypes, ref folded),
                Index = Rewrite(element.Index, definitions, mathTypes, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, mathTypes, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, definitions, mathTypes, ref folded)
            },
            _ => expression
        };

        // 读一个局部不是夹取发生的地方：下面几种形状都会顺着定义把局部解引用成 select，在这里认就把定义那份
        // 夹取在每个使用点抄一遍（UniversesScreen.MoveUniverseUI 的一次 fcsel 成了 5 份 Clamp01）。只在 select 本身出现处改写。
        if (rewritten is SemanticExpression.Local)
        {
            return rewritten;
        }

        // il2cpp / Burst 的 math.clamp 先用指数位判断 NaN：
        // `(bits & 0x7fffffff) > 0x7f800000 || x > hi ? hi : x`。
        // 这就是 Mathf.Min / Max；两层叠起来是 Clamp。2020–6000 的浮点夹取都带这层。
        if (TryNaNAwareClamp(rewritten, definitions, mathTypes) is { } nanAware)
        {
            folded++;
            return nanAware;
        }

        // Clamp01 已经在 [0, 1]。再写 `x < 0 ? 0 : x` / `x > 1 ? 1 : x` 是编译器
        // 没看穿范围的第二次夹取，结果还是这一次调用。
        if (TryAlreadyInRange(rewritten, definitions) is { } kept)
        {
            folded++;
            return kept;
        }

        if (TryClamp01(rewritten, definitions, mathTypes) is not { } clamp)
        {
            return rewritten;
        }

        folded++;
        return clamp;
    }

    private static SemanticExpression? TryAlreadyInRange(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TrySelect(expression, definitions, out var condition, out var whenTrue, out var whenFalse)
            || !TryCompare(condition, definitions, out var compared, out var op, out var bound)
            || !IsClamp01(whenFalse, definitions)
            || !Same(compared, whenFalse, definitions))
        {
            return null;
        }

        if (IsLess(op) && TryZero(bound) && TryZero(whenTrue))
        {
            return whenFalse;
        }

        return IsGreater(op) && TryUnit(bound) && TryUnit(whenTrue) ? whenFalse : null;
    }

    private static bool IsClamp01(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Call
            {
                DisplayName: "Clamp01",
                Receiver: null,
                Arguments.Length: 1
            } call)
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } type)
        {
            return true;
        }

        return type.Name == "Mathf" && type.Namespace == "UnityEngine"
            || type.Name is "Math" or "MathF" && type.Namespace == "System";
    }

    /// <summary>
    /// <c>select(NaN(x) || x &gt; hi, hi, x)</c> 是 <c>Min</c>，
    /// <c>select(NaN(x) || x &lt; lo, lo, x)</c> 是 <c>Max</c>。
    /// 被夹的值本身又是另一方向的同形选择时，合成 <c>Clamp</c>。
    /// <c>fccmp</c> 把无序标志写成 <c>8</c>（N=1）再读 <c>mi</c>，和 NaN 取边界是同一件事。
    /// </summary>
    private static SemanticExpression? TryNaNAwareClamp(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes)
    {
        if (!TryNaNBound(
                expression,
                definitions,
                out var value,
                out var bound,
                out var isLow))
        {
            return null;
        }

        if (TryOppositeBound(value, definitions, out var inner, out var innerBound, out var innerIsLow)
            && isLow != innerIsLow
            && !Same(bound, innerBound, definitions))
        {
            var (low, high) = isLow ? (bound, innerBound) : (innerBound, bound);
            return TryZero(low) && TryUnit(high)
                ? Clamp01(inner, expression, mathTypes)
                : Clamp(inner, low, high, expression, mathTypes);
        }

        return isLow
            ? MinMax("Max", value, bound, expression, mathTypes)
            : MinMax("Min", value, bound, expression, mathTypes);
    }

    private static bool TryOppositeBound(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression inner,
        out SemanticExpression innerBound,
        out bool innerIsLow)
    {
        if (TryNaNBound(
                SemanticDefinitions.Deref(value, definitions),
                definitions,
                out inner,
                out innerBound,
                out innerIsLow))
        {
            return true;
        }

        var current = SemanticDefinitions.Deref(value, definitions);
        if (current is SemanticExpression.Call { Arguments.Length: 2 } call
            && call.DisplayName is "Min" or "Max")
        {
            // 选择收成的 Min / Max 按真臂在前排，被限的值不一定是第 0 个（见 SemanticExpression.Call.LimitedArgument）。
            var limited = call.LimitedArgument ?? 0;
            inner = call.Arguments[limited];
            innerBound = call.Arguments[1 - limited];
            innerIsLow = call.DisplayName == "Max";
            return true;
        }

        inner = innerBound = null!;
        innerIsLow = false;
        return false;
    }

    private static bool TryNaNBound(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out SemanticExpression bound,
        out bool isLow)
    {
        value = bound = null!;
        isLow = false;
        if (!TrySelect(expression, definitions, out var condition, out var whenTrue, out var whenFalse)
            || !TryRelational(condition, definitions, out var left, out var op, out var right))
        {
            return false;
        }

        // 真臂是界、假臂是被夹的值：低于界时取界就是下界。
        if (Same(whenFalse, left, definitions)
            && SameBound(whenTrue, right, definitions)
            && IsLess(op))
        {
            value = left;
            bound = right;
            isLow = true;
            return !Same(value, bound, definitions);
        }

        if (Same(whenFalse, left, definitions)
            && SameBound(whenTrue, right, definitions)
            && IsGreater(op))
        {
            value = left;
            bound = right;
            isLow = false;
            return !Same(value, bound, definitions);
        }

        if (Same(whenFalse, right, definitions)
            && SameBound(whenTrue, left, definitions)
            && IsGreater(op))
        {
            value = right;
            bound = left;
            isLow = true;
            return !Same(value, bound, definitions);
        }

        if (Same(whenFalse, right, definitions)
            && SameBound(whenTrue, left, definitions)
            && IsLess(op))
        {
            value = right;
            bound = left;
            isLow = false;
            return !Same(value, bound, definitions);
        }

        return false;
    }

    /// <summary>
    /// 条件必须带 NaN/无序检查。普通 <c>x &gt; 1 ? 1 : x</c> 在 NaN 上留下 x，
    /// 不是 <c>Min</c>，这里不收。
    /// </summary>
    private static bool TryRelational(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out string op,
        out SemanticExpression right)
    {
        left = right = null!;
        op = "";
        var current = SemanticDefinitions.Deref(condition, definitions);
        if (current is SemanticExpression.Binary { Operator: "||" or "|" } disjunct)
        {
            if (IsNaNTest(disjunct.Left, definitions, out var nan)
                && TryCompare(disjunct.Right, definitions, out left, out op, out right)
                && Uses(nan, left, right, definitions))
            {
                return true;
            }

            if (IsNaNTest(disjunct.Right, definitions, out nan)
                && TryCompare(disjunct.Left, definitions, out left, out op, out right)
                && Uses(nan, left, right, definitions))
            {
                return true;
            }

            return false;
        }

        return TryUnorderedLess(current, definitions, out left, out op, out right);
    }

    private static bool Uses(
        SemanticExpression nan,
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Same(nan, left, definitions) || Same(nan, right, definitions);

    private static bool IsNaNTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value)
    {
        value = null!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        var negated = false;
        if (current is SemanticExpression.Unary { Operator: "!" } not)
        {
            negated = true;
            current = SemanticDefinitions.Deref(not.Operand, definitions);
        }

        if (current is not SemanticExpression.Binary compare
            || !TryMaskedAbs(compare.Left, definitions, out value)
            || !IsInfBits(compare.Right))
        {
            return false;
        }

        // `(absBits <= +Inf)` 为真表示不是 NaN；严格 `absBits > +Inf`（或 `!(absBits <= +Inf)`）才是 NaN，
        // `>= +Inf` / `!(< +Inf)` 会把 ±Infinity 也错当成 NaN！
        return negated
            ? compare.Operator == "<="
            : compare.Operator == ">";
    }

    /// <summary>
    /// <c>mi(select(isFinite(x), compare.f(x, bound), 8))</c>。
    /// 8 是 N=1，无序时 <c>mi</c> 成立，和 <c>x &lt; bound</c> 在 NaN 上取「小于」同一侧。
    /// </summary>
    private static bool TryUnorderedLess(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out string op,
        out SemanticExpression right)
    {
        left = right = null!;
        op = "";
        if (condition is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.condition.mi",
                Arguments: [var flags]
            })
        {
            return false;
        }

        if (SemanticDefinitions.Deref(flags, definitions) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var finite, var compared, var fallback]
            }
            || !IsNzcvNegative(fallback)
            || !IsFiniteTest(finite, definitions, out var finiteValue)
            || SemanticDefinitions.Deref(compared, definitions) is not SemanticExpression.Binary compare
            || compare.Operator is not ("compare.f" or "compare"))
        {
            return false;
        }

        if (!Same(finiteValue, compare.Left, definitions)
            && !Same(finiteValue, compare.Right, definitions))
        {
            return false;
        }

        left = compare.Left;
        right = compare.Right;
        op = "<";
        return true;
    }

    private static bool IsFiniteTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value)
    {
        value = null!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Binary compare
            && compare.Operator is "<=" or "<"
            && TryMaskedAbs(compare.Left, definitions, out value)
            && IsInfBits(compare.Right);
    }

    private static bool TryMaskedAbs(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value)
    {
        value = null!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (IsAbsMask(mask.Right))
        {
            value = mask.Left;
            return true;
        }

        if (IsAbsMask(mask.Left))
        {
            value = mask.Right;
            return true;
        }

        return false;
    }

    private static bool IsAbsMask(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            int bits => bits == 0x7fffffff,
            uint bits => bits == 0x7fffffff,
            long bits => bits is 0x7fffffff or 0x7fffffffffffffffL,
            ulong bits => bits is 0x7fffffff or 0x7fffffffffffffffUL,
            _ => false
        };

    private static bool IsInfBits(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            int bits => bits == 0x7f800000,
            uint bits => bits == 0x7f800000,
            long bits => bits is 0x7f800000 or 0x7ff0000000000000L,
            ulong bits => bits is 0x7f800000 or 0x7ff0000000000000UL,
            _ => false
        };

    private static bool IsNzcvNegative(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            int bits => bits == 8,
            uint bits => bits == 8,
            long bits => bits == 8,
            ulong bits => bits == 8,
            _ => false
        };

    private static SemanticExpression MinMax(
        string name,
        SemanticExpression value,
        SemanticExpression bound,
        SemanticExpression origin,
        MathTypes mathTypes)
    {
        var resultType = origin.Type is TypeConstraint.Float
            ? origin.Type
            : new TypeConstraint.Float(32, origin.Evidence);
        var owner = resultType is TypeConstraint.Float { Width: 64 }
            || value.Type is TypeConstraint.Float { Width: 64 }
            || bound.Type is TypeConstraint.Float { Width: 64 }
            ? mathTypes.SystemMath
            : mathTypes.Mathf;
        return new SemanticExpression.Call(
            new MethodKey(owner, name),
            name,
            null,
            [value, bound],
            CallDispatch.Direct,
            resultType,
            origin.Evidence);
    }

    private static SemanticExpression Clamp(
        SemanticExpression value,
        SemanticExpression low,
        SemanticExpression high,
        SemanticExpression origin,
        MathTypes mathTypes)
    {
        var resultType = origin.Type is TypeConstraint.Float
            ? origin.Type
            : new TypeConstraint.Float(32, origin.Evidence);
        var owner = resultType is TypeConstraint.Float { Width: 64 }
            || value.Type is TypeConstraint.Float { Width: 64 }
            ? mathTypes.SystemMath
            : mathTypes.Mathf;
        return new SemanticExpression.Call(
            new MethodKey(owner, "Clamp"),
            "Clamp",
            null,
            [value, low, high],
            CallDispatch.Direct,
            resultType,
            origin.Evidence);
    }

    private static SemanticExpression? TryClamp01(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes)
    {
        if (!TrySelect(expression, definitions, out var condition, out var whenTrue, out var whenFalse))
        {
            return null;
        }

        if (TryCompare(condition, definitions, out var compared, out var op, out var bound)
            && TryZero(bound)
            && IsLess(op)
            && TryZero(whenTrue)
            && TryHighClamp(whenFalse, compared, definitions))
        {
            return Clamp01(compared, expression, mathTypes);
        }

        if (TryCompare(condition, definitions, out compared, out op, out bound)
            && TryUnit(bound)
            && IsGreater(op)
            && TryUnit(whenTrue)
            && TryLowClamp(whenFalse, compared, definitions))
        {
            return Clamp01(compared, expression, mathTypes);
        }

        return TryClamp(expression, condition, whenTrue, whenFalse, definitions, mathTypes);
    }

    /// <summary>
    /// 一般的 <c>Mathf.Clamp(value, min, max)</c>：Unity 的实现是
    /// <c>if (value &lt; min) value = min; else if (value &gt; max) value = max;</c>，内联后是两层 <c>csel</c>：
    /// 外层拿 value 比一个界、一臂就是那个界、另一臂是内层；内层拿 value 比另一个界、一臂是界、另一臂是 value。
    /// 哪个界是 min 由比较方向定（value 低于它时选它的是 min），两层顺序与四种极性都认。float / int 同形。
    /// </summary>
    private static SemanticExpression? TryClamp(
        SemanticExpression expression,
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes)
    {
        if (!TryBoundArm(condition, whenTrue, whenFalse, definitions, out var value, out var outerBound, out var outerIsLow, out var rest)
            || !TrySelect(rest, definitions, out var innerCondition, out var innerTrue, out var innerFalse)
            || !TryBoundArm(innerCondition, innerTrue, innerFalse, definitions, out var innerValue, out var innerBound, out var innerIsLow, out var innerRest)
            || outerIsLow == innerIsLow
            || !Same(value, innerValue, definitions)
            || !Same(innerRest, value, definitions)
            || Same(outerBound, innerBound, definitions))
        {
            return null;
        }

        var (low, high) = outerIsLow ? (outerBound, innerBound) : (innerBound, outerBound);
        var valueType = value.Type is TypeConstraint.Float or TypeConstraint.Integer
            ? value.Type
            : expression.Type is TypeConstraint.Float or TypeConstraint.Integer
                ? expression.Type
                : new TypeConstraint.Float(32, expression.Evidence);
        var owner = valueType is TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 }
            ? mathTypes.SystemMath
            : mathTypes.Mathf;
        return new SemanticExpression.Call(
            new MethodKey(owner, "Clamp"),
            "Clamp",
            null,
            [value, low, high],
            CallDispatch.Direct,
            valueType,
            expression.Evidence);
    }

    /// <summary>
    /// <c>select(value ∘ bound, a, b)</c> 里恰有一臂就是 bound：给出被夹的 value、那个界、它是下界还是上界
    /// （value 低于界时选界 → 下界）、以及另一臂。比较写成 <c>bound ∘ value</c> 时先翻方向。
    /// </summary>
    private static bool TryBoundArm(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out SemanticExpression bound,
        out bool isLow,
        out SemanticExpression rest)
    {
        value = bound = rest = null!;
        isLow = false;
        if (!TryCompare(condition, definitions, out var left, out var op, out var right))
        {
            return false;
        }

        // 界在哪一臂：与比较的某一侧结构相同、且另一侧就是 value。
        bool boundWhenTrue;
        if (Same(whenTrue, right, definitions) && !Same(whenFalse, right, definitions))
        {
            value = left;
            bound = right;
            boundWhenTrue = true;
        }
        else if (Same(whenFalse, right, definitions) && !Same(whenTrue, right, definitions))
        {
            value = left;
            bound = right;
            boundWhenTrue = false;
        }
        else if (Same(whenTrue, left, definitions) && !Same(whenFalse, left, definitions))
        {
            value = right;
            bound = left;
            op = Flip(op);
            boundWhenTrue = true;
        }
        else if (Same(whenFalse, left, definitions) && !Same(whenTrue, left, definitions))
        {
            value = right;
            bound = left;
            op = Flip(op);
            boundWhenTrue = false;
        }
        else
        {
            return false;
        }

        // 界被选中的条件：value op bound（在 true 臂）或其否定（在 false 臂）。value 低于界时选界 → 下界。
        var chosenWhenBelow = IsLess(op) == boundWhenTrue;
        isLow = chosenWhenBelow;
        rest = boundWhenTrue ? whenFalse : whenTrue;
        return value is not SemanticExpression.Constant;
    }

    private static string Flip(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    private static bool TryLowClamp(
        SemanticExpression expression,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TrySelect(
                SemanticDefinitions.Deref(expression, definitions),
                definitions,
                out var condition,
                out var whenTrue,
                out var whenFalse)
            || !TryCompare(condition, definitions, out var compared, out var op, out var bound)
            || !Same(compared, value, definitions)
            || !TryZero(bound)
            || !IsLess(op)
            || !TryZero(whenTrue))
        {
            return false;
        }

        return Same(whenFalse, value, definitions);
    }

    private static bool TryHighClamp(
        SemanticExpression expression,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // clang 把 `value > 1 ? 1 : value` 那一层并成一条 fminnm（`Mathf.Min(value, 1f)`），只剩下界的 csel。
        if (SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Call { DisplayName: "Min", Arguments: [var first, var second] }
            && (TryUnit(second) && Same(first, value, definitions) || TryUnit(first) && Same(second, value, definitions)))
        {
            return true;
        }

        // 只有一侧夹取（`x < 0 ? 0 : x`）是 Mathf.Max(0, x)，不是 Clamp01：上界不在，结果可以大于 1。
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (!TrySelect(current, definitions, out var condition, out var whenTrue, out var whenFalse)
            || !TryCompare(condition, definitions, out var compared, out var op, out var bound)
            || !Same(compared, value, definitions)
            || !TryUnit(bound)
            || !IsGreater(op)
            || !TryUnit(whenTrue))
        {
            return false;
        }

        return Same(whenFalse, value, definitions);
    }

    private static bool TrySelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression condition,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse)
    {
        condition = whenTrue = whenFalse = null!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments.Length: 3
            } select)
        {
            return false;
        }

        condition = select.Arguments[0];
        whenTrue = select.Arguments[1];
        whenFalse = select.Arguments[2];
        // `!(v < 0) ? a : b` 与 `v < 0 ? b : a` 选的是同一颗：条件折叠常留下取反的写法。
        while (condition is SemanticExpression.Unary { Operator: "!", Operand: var positive })
        {
            condition = positive;
            (whenTrue, whenFalse) = (whenFalse, whenTrue);
        }

        return true;
    }

    private static bool TryCompare(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out string op,
        out SemanticExpression right)
    {
        left = right = null!;
        op = "";
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary binary
            || binary.Operator is not ("<" or "<=" or ">" or ">="))
        {
            return false;
        }

        left = binary.Left;
        op = binary.Operator;
        right = binary.Right;
        return true;
    }

    private static bool IsGreater(string op) => op is ">" or ">=";

    private static bool IsLess(string op) => op is "<" or "<=";

    private static SemanticExpression Clamp01(SemanticExpression value, SemanticExpression origin, MathTypes mathTypes) =>
        new SemanticExpression.Call(
            new MethodKey(mathTypes.Mathf, "Clamp01"),
            "Clamp01",
            null,
            [value],
            CallDispatch.Direct,
            origin.Type is TypeConstraint.Float
                ? origin.Type
                : new TypeConstraint.Float(32, origin.Evidence),
            origin.Evidence);

    private static bool SameBound(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (Same(left, right, definitions))
        {
            return true;
        }

        if (TryUnit(left) && TryUnit(right) || TryZero(left) && TryZero(right))
        {
            return true;
        }

        return TryFloatBits(left, out var first)
            && TryFloatBits(right, out var second)
            && first.Equals(second);
    }

    private static bool TryFloatBits(SemanticExpression expression, out float result)
    {
        result = 0;
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return false;
        }

        switch (value)
        {
            case float number:
                result = number;
                return true;
            case double number when number is >= float.MinValue and <= float.MaxValue:
                result = (float)number;
                return true;
            case int bits:
                result = BitConverter.Int32BitsToSingle(bits);
                return true;
            case uint bits:
                result = BitConverter.Int32BitsToSingle(unchecked((int)bits));
                return true;
            case long bits when bits is >= int.MinValue and <= uint.MaxValue:
                result = BitConverter.Int32BitsToSingle(unchecked((int)bits));
                return true;
            case ulong bits when bits <= uint.MaxValue:
                result = BitConverter.Int32BitsToSingle(unchecked((int)bits));
                return true;
            default:
                return false;
        }
    }

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var a = SemanticDefinitions.Deref(left, definitions);
        var b = SemanticDefinitions.Deref(right, definitions);
        if (a.Equals(b))
        {
            return true;
        }

        // 同宽的同一运算、两边逐项相同（常数定型可不同）；可交换的两边对调也算：Clamp(i + 1, 0, n) 比较用 `1 + i`，
        // csinc 那一臂算的是 `i + 1`。宽度不同的加法回绕处不同，不是同一个值。
        if (a is SemanticExpression.Binary one
            && b is SemanticExpression.Binary other
            && one.Operator == other.Operator
            && SameWidth(one.Type, other.Type)
            && (Same(one.Left, other.Left, definitions) && Same(one.Right, other.Right, definitions)
                || one.Operator is "+" or "*" or "+f" or "*f"
                && Same(one.Left, other.Right, definitions)
                && Same(one.Right, other.Left, definitions)))
        {
            return true;
        }

        // 同一次 Clamp01 写了两遍，Evidence 不同，record 相等对不上。
        if (a is SemanticExpression.Call first
            && b is SemanticExpression.Call second
            && first.DisplayName == second.DisplayName
            && first.Arguments.Length == second.Arguments.Length
            && first.Arguments.Zip(second.Arguments).All(pair => Same(pair.First, pair.Second, definitions)))
        {
            return true;
        }

        // 同一个界在两处的定型不同（`UInt64/Float=0` 与 `Single/Float=0`）：按 IEEE 位精确比（区分 -0.0 与 +0.0）。
        return a is SemanticExpression.Constant { Value: { } x }
            && b is SemanticExpression.Constant { Value: { } y }
            && TryDouble(x, out var dx)
            && TryDouble(y, out var dy)
            && !double.IsNaN(dx)
            && !double.IsNaN(dy)
            && BitConverter.DoubleToInt64Bits(dx) == BitConverter.DoubleToInt64Bits(dy);
    }

    private static bool SameWidth(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer x, TypeConstraint.Integer y) => x.Width == y.Width,
            (TypeConstraint.Float x, TypeConstraint.Float y) => x.Width == y.Width,
            _ => false
        };

    private static bool TryDouble(object value, out double result)
    {
        switch (value)
        {
            case float f: result = f; return true;
            case double d: result = d; return true;
            case int i: result = i; return true;
            case long l: result = l; return true;
            case uint u: result = u; return true;
            case ulong ul: result = ul; return true;
            case short s: result = s; return true;
            case ushort us: result = us; return true;
            case byte b: result = b; return true;
            case sbyte sb: result = sb; return true;
            default: result = 0; return false;
        }
    }

    private static bool TryZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            0 or 0L or 0UL => true,
            float f => BitConverter.SingleToInt32Bits(f) == 0,
            double d => BitConverter.DoubleToInt64Bits(d) == 0,
            _ => false
        };

    private static bool TryUnit(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return false;
        }

        return value switch
        {
            1f or 1d => true,
            1 or 1L or 1UL => true,
            uint bits when bits == BitConverter.SingleToUInt32Bits(1f) => true,
            int bits when bits == unchecked((int)BitConverter.SingleToUInt32Bits(1f)) => true,
            long bits when bits == BitConverter.SingleToUInt32Bits(1f)
                || (ulong)bits == BitConverter.DoubleToUInt64Bits(1d) => true,
            ulong bits when bits == BitConverter.SingleToUInt32Bits(1f)
                || bits == BitConverter.DoubleToUInt64Bits(1d) => true,
            _ => false
        };
    }
}
