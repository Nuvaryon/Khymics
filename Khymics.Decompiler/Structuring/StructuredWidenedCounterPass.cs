using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 被 LLVM 加宽成 64 位的 int 局部收回 int。il2cpp 的 C++ 里 C# 的 int 是 <c>int32_t</c>，有符号溢出是未定义行为，
/// 归纳变量加宽（IndVarSimplify）据此把计数器整个搬进 x 寄存器：
/// <c>long num = 0L; for (; (int)num &lt; arr.Length &amp;&amp; arr[num].activeSelf; num++) { } return (int)num &gt;= arr.Length;</c>，
/// 源码是 <c>int</c>。
/// <para>
/// 一个 64 位整数局部能收成 int，要同时满足（不动点，互相赋值的局部一起判）：
/// <list type="bullet">
/// <item>每次赋值都是 int 值：放得进 int 的字面量、32 位及更窄的整数（符号扩展过来的也算）、另一个可收的局部，或它们的加减乘与位运算；</item>
/// <item>每次读都在两类位置之一：「只用低 32 位」（截成 32 位、存进 32 位及更窄的地方、当 32 位形参的实参、作 int 方法的返回值、
/// 一维数组的下标，以及这些位置上的加减乘与位运算的操作数）或「用整个值、另一侧也是 int 值」（64 位比较、多维数组下标、long 形参、
/// long 存储、整数转浮点）；</item>
/// <item>用到整个值的局部，赋值里的运算只能是步进（<c>v ± 常数</c>）。</item>
/// </list>
/// 只用低 32 位时收窄按模 2^32 运算精确保值（加减乘与位运算的低 32 位只取决于操作数的低 32 位）。用到整个值时，
/// 靠的是 nsw：步进的计数器在 int 范围内走，64 位值就是那个 int 的符号扩展；累加器（<c>sum += x</c>）不满足这一条，
/// 拿去和 int 比较、传给 long 形参的累加器保持 long。指针算术、字节偏移、除法、被右移、无符号大小比较这类位置一处就不动；
/// 当移位量用（<c>width &gt;&gt; i</c>，只取低几位）算只用低 32 位。一维数组的下标也只用低 32 位：il2cpp 的越界检查
/// <c>IL2CPP_ARRAY_BOUNDS_CHECK</c> 按 <c>(uint32_t)index &gt;= (uint32_t)length</c> 比，访问会不会抛只取决于低 32 位；通过之后低 32 位在
/// [0, length) 里，下标就是它（高位与之一致，clang 用零扩展还是符号扩展的寄存器都一样）。C# 的 <c>arr[int]</c> 查的是同一个区间。
/// 于是 <c>mov w8, #-1</c> 写进 x 寄存器的 <c>4294967295L</c>（零扩展的 -1）当下标用时也收回 int 的 -1（SpecialOffersManager.ActivateNewOffer）。
/// 判据只看数据流与运算的位宽语义，不按名字。
/// </para>
/// </summary>
public sealed class StructuredWidenedCounterPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = StructuredExpressionMap.Map(body, IntMinMax);
        var counting = NonNegativeCounters(body);
        var candidates = Candidates(body);
        if (candidates.Count == 0)
        {
            return CounterComparisons(body, counting);
        }

        var lookup = context.FieldLookup;
        var returned = ReturnUse(Underlying(context.Semantic.ReturnType, lookup));
        while (candidates.Count > 0)
        {
            var checker = new Checker(candidates, returned, lookup);
            checker.Statement(body);
            var rejected = checker.Rejected();
            if (rejected.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(rejected);
        }

        if (candidates.Count == 0)
        {
            return CounterComparisons(body, counting);
        }

        // 每次出现都要改到：漏掉一处，声明按最宽的出现定型还是 long，那就整个不动。
        var rewritten = new Rewriter(candidates, returned, lookup).Block(body);
        return CounterComparisons(
            StructuredExpressionWalk.All(rewritten)
                .OfType<SemanticExpression.Local>()
                .Where(local => candidates.Contains(local.Id))
                .All(local => local.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed })
                ? rewritten
                : body,
            counting);
    }

    /// <summary>
    /// int 型的非负计数器与 32 位值的零扩展判等（见 <see cref="CounterEqualityWord"/>）按 32 位比：<c>k != list[0]</c>，
    /// 不写成 <c>(ulong)k != (ulong)((ulong)list[0] &amp; 4294967295UL)</c>（g3 RFShatterAdvanced.IsCoplanar）。
    /// </summary>
    private static StructuredStatement.Block CounterComparisons(StructuredStatement.Block body, IReadOnlySet<int> counting)
    {
        if (counting.Count == 0)
        {
            return body;
        }

        static bool IsInt(SemanticExpression expression) =>
            expression is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false } };

        return StructuredExpressionMap.Map(body, expression =>
            expression is SemanticExpression.Binary { Operator: "==" or "!=" } comparison
                ? IsInt(comparison.Left) && CounterEqualityWord(comparison, comparison.Left, comparison.Right, counting) is { } right
                    ? comparison with { Right = right }
                    : IsInt(comparison.Right) && CounterEqualityWord(comparison, comparison.Right, comparison.Left, counting) is { } left
                        ? comparison with { Left = left }
                        : expression
                : expression);
    }

    /// <summary>
    /// x 寄存器上比两个符号扩展的 int 选出来的 <c>Math.Min</c> / <c>Math.Max</c>，就是那两个 int 的 Min / Max 的符号扩展：
    /// 按 int 重载写（<c>Math.Min(11, papersCount)</c>，不是 <c>Math.Min(11L, papersCount)</c>），结果是 int 值，
    /// 接它的局部才收得回 int。实参里有 64 位运算（可能越过 int）的不动。截成 int 的 int 去掉截断。
    /// </summary>
    private static SemanticExpression IntMinMax(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "System", Name: "Math" }, Name: "Min" or "Max" },
                Arguments: [var left, var right],
                Type: TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned } type
            } call when IsExactInt(left) && IsExactInt(right) =>
                call with { Arguments = [AsInt(left), AsInt(right)], Type = Int(type) },
            SemanticExpression.Unary unary
                when IsTruncation(unary)
                    && unary.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false }
                    && unary.Operand.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false } =>
                unary.Operand,
            _ => expression
        };

    /// <summary>不经 64 位运算的 int 值：int 范围的字面量、32 位及更窄的整数（含其上的 32 位运算）、它们的符号扩展。</summary>
    private static bool IsExactInt(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Unary { Operator: "sign_extend" } extend => IsExactInt(extend.Operand),
            SemanticExpression.Binary { Type: TypeConstraint.Integer { Width: 64 } } => false,
            _ => IntValued(value, ImmutableHashSet<int>.Empty)
        };

    /// <summary>出现处都是整数（不是字符、不是 bool）、至少一处是 64 位的局部。</summary>
    private static HashSet<int> Candidates(StructuredStatement.Block body)
    {
        var wide = new HashSet<int>();
        var other = new HashSet<int>();
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            switch (local.Type)
            {
                case TypeConstraint.Integer { Width: 64, IsCharacter: false }:
                    wide.Add(local.Id);
                    break;
                case TypeConstraint.Integer { Width: > 1 and <= 32, IsCharacter: false }:
                    break;
                default:
                    other.Add(local.Id);
                    break;
            }
        }

        wide.ExceptWith(other);
        wide.ExceptWith(NarrowValueHolders(body, wide));
        return wide;
    }

    /// <summary>
    /// 只装着同一种比 int 窄的值的 64 位局部（<c>x0 = reader.ReadBlittable&lt;byte&gt;()</c>，定型停在返回寄存器的宽度上）不是被加宽的计数器：
    /// 窄值在寄存器里的高位不归它管（AAPCS64 不要求加宽窄返回值），源码的局部就是那个窄类型，发射层按赋值收窄
    /// （<c>DeclaredMemberCollector.NarrowRegisterWidthIntegers</c>）。在这里收成 int，交给枚举形参时就少了那次显式转换
    /// （Mirror SyncList.OnDeserializeDelta 的 <c>Callback.Invoke(op, …)</c>，CS1503）。字面量要在那个窄类型里放得下；按引用交出去的不算。
    /// </summary>
    private static HashSet<int> NarrowValueHolders(StructuredStatement.Block body, HashSet<int> wide)
    {
        var narrow = new Dictionary<int, TypeConstraint.Integer>();
        var constants = new Dictionary<int, List<long>>();
        var mixed = new HashSet<int>();
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value } && wide.Contains(id))
            {
                if (SemanticConstants.TryInt64(value, out var literal))
                {
                    if (!constants.TryGetValue(id, out var list))
                    {
                        constants[id] = list = [];
                    }

                    list.Add(literal);
                    continue;
                }

                if (value.Type is TypeConstraint.Integer { Width: > 1 and < 32, Signedness: not Signedness.Unknown } type
                    && (!narrow.TryGetValue(id, out var seen)
                        || seen.Width == type.Width && seen.Signedness == type.Signedness && seen.IsCharacter == type.IsCharacter))
                {
                    narrow[id] = type;
                    continue;
                }

                mixed.Add(id);
                continue;
            }

            foreach (var local in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                if (wide.Contains(local.Id) && StructuredLocalWrites.Writes(statement, local.Id))
                {
                    mixed.Add(local.Id);
                }
            }
        }

        return narrow
            .Where(entry => !mixed.Contains(entry.Key)
                && (!constants.TryGetValue(entry.Key, out var literals) || literals.All(literal => Fits(literal, entry.Value))))
            .Select(entry => entry.Key)
            .ToHashSet();

        static bool Fits(long literal, TypeConstraint.Integer type) =>
            type.Signedness == Signedness.Unsigned
                ? literal >= 0 && literal < 1L << type.Width
                : literal >= -(1L << (type.Width - 1)) && literal < 1L << (type.Width - 1);
    }

    private enum Use
    {
        /// <summary>高 32 位有影响、或根本不是整数位置：出现一次就不收。</summary>
        None,

        /// <summary>只用低 32 位。</summary>
        Low,

        /// <summary>用整个 64 位值，而那个值就是一个 int（另一侧也是 int 值、或 long 位置接收 int）。</summary>
        Value,

        /// <summary>赋给另一个候选局部：跟随那个局部的用法。</summary>
        Flow
    }

    private static Use ReturnUse(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 1 and <= 32 } => Use.Low,
            TypeConstraint.Integer { Width: 64 } => Use.Value,
            _ => Use.None
        };

    /// <summary>整数存储（局部、字段、数组元素、形参）接收一个值时这个值的用法。</summary>
    private static Use StorageUse(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 1 and <= 32, IsCharacter: false } => Use.Low,
            TypeConstraint.Integer { Width: 64, IsCharacter: false } => Use.Value,
            _ => Use.None
        };

    /// <summary>
    /// 枚举按底层整数类型算：约束上带着的，或 metadata 里偏移 0 的 <c>value__</c> 字段的类型（返回 / 存进 int 枚举只用低 32 位）。
    /// 查不到底层类型的不改。
    /// </summary>
    private static TypeConstraint Underlying(TypeConstraint type, IInstanceFieldLookup? lookup) =>
        type switch
        {
            TypeConstraint.Enum { Underlying: var integer } => integer,
            TypeConstraint.ManagedValue { Type: var key }
                when lookup?.FindInstanceField(key, 0) is { Key.Name: "value__", Type: TypeConstraint.Integer integer } => integer,
            _ => type
        };

    private static bool IsNarrowInteger(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 and <= 32 };

    /// <summary>截成 32 位及更窄：结果只取操作数的低位。</summary>
    private static bool IsTruncation(SemanticExpression.Unary unary) =>
        unary is { Operator: "truncate" or "int_convert" or "uint_convert" or "cast" } && IsNarrowInteger(unary.Type);

    private static bool IsLowBitsOperator(string name) => name is "+" or "-" or "*" or "&" or "|" or "^";

    private static bool IsComparison(string name) => name is "<" or "<=" or ">" or ">=" or "==" or "!=";

    private static bool IsInt32Constant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
        && SemanticConstants.TryInt64(constant, out var value)
        && value is >= int.MinValue and <= int.MaxValue;

    /// <summary>值放得进 int：字面量在 int 范围内、本来就是 32 位及更窄的整数、可收的局部、或它们的加减乘与位运算。</summary>
    private static bool IntValued(SemanticExpression expression, IReadOnlySet<int> candidates) =>
        expression switch
        {
            SemanticExpression.Constant => IsInt32Constant(expression),
            SemanticExpression.Local local when candidates.Contains(local.Id) => true,
            SemanticExpression.Binary { Operator: "&" } mask when MaskedNonNegative(mask.Left, mask.Right) is not null => true,
            // 两臂都是 int 值的选择（csel 按 64 位定型）：选出来的就是其中一个 int。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                IntValued(whenTrue, candidates) && IntValued(whenFalse, candidates),
            SemanticExpression.Unary { Operator: "sign_extend" } extend => IntValued(extend.Operand, candidates),
            SemanticExpression.Unary { Operator: "zero_extend", Operand.Type: TypeConstraint.Integer { Width: < 32 } } => true,
            // 位运算 & | ^ 保持 32 位有符号范围；64 位下的 + / - / * 仅当明确 ≤32 位有符号运算、或属于归纳步进（IsStep）、或区间分析证得仍在 int 范围内（InIntRange）时才算 IntValued。
            SemanticExpression.Binary { Operator: "&" or "|" or "^" } bitwise =>
                IntValued(bitwise.Left, candidates) && IntValued(bitwise.Right, candidates),
            SemanticExpression.Binary { Operator: "+" or "-" or "*" } arith
                when arith.Type is TypeConstraint.Integer { Width: <= 32, Signedness: not Signedness.Unsigned }
                    || IsStep(arith, candidates)
                    || InIntRange(arith) =>
                IntValued(arith.Left, candidates) && IntValued(arith.Right, candidates),
            _ => expression.Type is TypeConstraint.Integer { Width: > 1 and <= 32 } integer
                && !(integer is { Width: 32, Signedness: Signedness.Unsigned })
        };

    /// <summary>
    /// 只看低 32 位时的 int 值：<see cref="IntValued"/> 之外，放不进 int 的 64 位字面量（按模 2^32 就是它的低 32 位：
    /// int 方法里 <c>mov x0, #0xffffffff</c> 的 -1）以及由它们组成的选择、加减乘与位运算。定义里有这种值的局部按
    /// 「值无界」处理：只要有一处用到整个值就不收。
    /// </summary>
    private static bool LowValued(SemanticExpression expression, IReadOnlySet<int> candidates) =>
        IntValued(expression, candidates)
        || expression switch
        {
            SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant =>
                SemanticConstants.TryInt64(constant, out _),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                LowValued(whenTrue, candidates) && LowValued(whenFalse, candidates),
            SemanticExpression.Binary binary when IsLowBitsOperator(binary.Operator) =>
                LowValued(binary.Left, candidates) && LowValued(binary.Right, candidates),
            _ => false
        };

    /// <summary>
    /// uxtw 的零扩展 <c>x &amp; 0xFFFFFFFF</c>：x 是非负的 32 位值（区间在 [0, int.Max]）时它就是 x，返回 x；否则 null。
    /// 数组长度（<c>(arr.Length &amp; 4294967295L) - 1</c>）是最常见的来源。
    /// </summary>
    private static SemanticExpression? MaskedNonNegative(SemanticExpression left, SemanticExpression right) =>
        IsLow32Mask(right) && Range(left) is { Low: >= 0, High: <= int.MaxValue } ? left
        : IsLow32Mask(left) && Range(right) is { Low: >= 0, High: <= int.MaxValue } ? right
        : null;

    private static bool IsLow32Mask(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
        && SemanticConstants.TryInt64(constant, out var value)
        && value == uint.MaxValue;

    /// <summary>
    /// 不会是负数的计数器：每次赋值都是非负的字面量、或它自己加一个正的字面量（<c>for (k = 0; …; k++)</c>），不经 ref / out 写、不进 lambda。
    /// 有符号溢出是未定义行为（IndVarSimplify 正是据此加宽），步进不会绕回负数。
    /// </summary>
    private static HashSet<int> NonNegativeCounters(StructuredStatement.Block body)
    {
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            .Select(local => local.Id)
            .ToHashSet();
        var counting = new HashSet<int>();
        var broken = new HashSet<int>(captured);
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id, Type: var localType }, Value: var value })
            {
                if (localType is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    broken.Add(id);
                }
                else if (SemanticConstants.TryInt64(value, out var initial)
                    ? initial is >= 0 and <= int.MaxValue && value.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    : IsPositiveStep(value, id))
                {
                    counting.Add(id);
                }
                else
                {
                    broken.Add(id);
                }
            }

            foreach (var local in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } || target != local.Id)
                {
                    if (StructuredLocalWrites.Writes(statement, local.Id))
                    {
                        broken.Add(local.Id);
                    }
                }
            }
        }

        counting.ExceptWith(broken);
        return counting;

        static bool IsPositiveStep(SemanticExpression value, int id) =>
            value is SemanticExpression.Binary { Operator: "+" } sum
            && (sum.Left is SemanticExpression.Local { Id: var left } && left == id && SemanticConstants.TryInt64(sum.Right, out var step) && step > 0
                || sum.Right is SemanticExpression.Local { Id: var right } && right == id && SemanticConstants.TryInt64(sum.Left, out var leading) && leading > 0);
    }

    /// <summary>
    /// 32 位值的零扩展 <c>x &amp; 0xFFFFFFFF</c>（<c>cmp x22, w0, uxtw</c> 的那一侧）里的 x；不是时为 null。
    /// </summary>
    private static SemanticExpression? ZeroExtendedWord(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "&" } mask
        && (IsLow32Mask(mask.Right) ? mask.Left : IsLow32Mask(mask.Left) ? mask.Right : null) is { } word
        && word.Type is TypeConstraint.Integer { Width: 32, IsCharacter: false }
            ? word
            : null;

    /// <summary>
    /// 非负计数器和一个 32 位值的零扩展判等（clang 把 <c>k != list[0]</c> 里加宽的 k 和零扩展的 list[0] 比，因为它知道 k 在 [0, int.Max]）：
    /// k 非负时，按 64 位比相等与按 32 位比相等是一回事——x 为负时零扩展落在 [2^31, 2^32)，k 到不了，32 位的 x 也不等于非负的 k。
    /// 返回换成 x 的另一侧；不是这种比较时为 null。
    /// </summary>
    private static SemanticExpression? CounterEqualityWord(SemanticExpression.Binary comparison, SemanticExpression counter, SemanticExpression other, IReadOnlySet<int> counting) =>
        comparison.Operator is "==" or "!="
        && counter is SemanticExpression.Local { Id: var id }
        && counting.Contains(id)
            ? ZeroExtendedWord(other)
            : null;

    /// <summary>落在 int 范围里的值（按区间算得出、且在 [int.Min, int.Max] 内）：收成 int 不改值。</summary>
    private static bool InIntRange(SemanticExpression expression) =>
        Range(expression) is { Low: >= int.MinValue, High: <= int.MaxValue };

    /// <summary>
    /// 值的区间（64 位上算，不溢出时）：字面量；数组长度 [0, int.Max]；窄整数按宽度与符号；扩展取被扩展值的区间；
    /// 与非负常数相与在 [0, 常数] 内（被与的值已知非负且不超过常数时取它的区间）；加减按区间算。算不出给 null。
    /// </summary>
    private static (long Low, long High)? Range(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var value):
                return (value, value);
            case SemanticExpression.Field { Key.Name: "Length" } field when ManagedArrayType.RankOf(field.Key.DeclaringType.Name) >= 1:
                return (0, int.MaxValue);
            case SemanticExpression.Unary { Operator: "sign_extend" } extend:
                return Range(extend.Operand);
            case SemanticExpression.Unary { Operator: "zero_extend" } extend:
            {
                var inner = Range(extend.Operand);
                if (inner is { Low: >= 0 })
                {
                    return inner;
                }

                return extend.Operand.Type is TypeConstraint.Integer { Width: >= 1 and <= 32 and var w }
                    ? (0L, (1L << w) - 1L)
                    : null;
            }
            case SemanticExpression.Binary { Operator: "&" } mask:
            {
                var (bound, other) = mask.Right is SemanticExpression.Constant ? (mask.Right, mask.Left) : (mask.Left, mask.Right);
                if (bound is not SemanticExpression.Constant || !SemanticConstants.TryInt64(bound, out var limit) || limit < 0)
                {
                    return Width(expression.Type);
                }

                return Range(other) is { Low: >= 0 } known && known.High <= limit ? known : (0, limit);
            }

            case SemanticExpression.Binary { Operator: "+" or "-" } sum
                when Range(sum.Left) is { } left && Range(sum.Right) is { } right:
                try
                {
                    return sum.Operator == "+"
                        ? (checked(left.Low + right.Low), checked(left.High + right.High))
                        : (checked(left.Low - right.High), checked(left.High - right.Low));
                }
                catch (OverflowException)
                {
                    return null;
                }

            default:
                return Width(expression.Type);
        }
    }

    /// <summary>32 位及更窄的整数按宽度与符号给区间（bool、char 也在内）；更宽的给 null。</summary>
    private static (long Low, long High)? Width(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => (0, 1),
            TypeConstraint.Integer { IsCharacter: true } => (0, ushort.MaxValue),
            TypeConstraint.Integer { Width: > 1 and <= 32 and var width, Signedness: Signedness.Unsigned } => (0, (1L << width) - 1),
            TypeConstraint.Integer { Width: > 1 and <= 32 and var width } => (-(1L << (width - 1)), (1L << (width - 1)) - 1),
            _ => null
        };

    /// <summary>
    /// 步进：<c>v + c</c>、<c>c + v</c>、<c>v - c</c>，c 是 int 范围的字面量，v 是可收的局部或本来就是 int 的局部。
    /// 后者是同一个归纳变量拆成的两个名字（LTUtility.reverse：<c>next = last - 1; … last = next; while (i &lt; next)</c>，
    /// last 处处是 int，next 只在 64 位比较里按整值用）：il2cpp 的 C++ 里 int 运算溢出是未定义行为，LLVM 才敢把它加宽成 64 位，
    /// 与步进同一条 nsw 论据。自引用的累加器（<c>sum = sum + x</c>）不是常数步长，照旧不算。
    /// </summary>
    private static bool IsStep(SemanticExpression value, IReadOnlySet<int> candidates) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "+" } add =>
                IsStepped(add.Left, candidates) && IsInt32Constant(add.Right)
                || IsStepped(add.Right, candidates) && IsInt32Constant(add.Left),
            SemanticExpression.Binary { Operator: "-" } subtract =>
                IsStepped(subtract.Left, candidates) && IsInt32Constant(subtract.Right),
            _ => false
        };

    private static bool IsStepped(SemanticExpression operand, IReadOnlySet<int> candidates) =>
        operand is SemanticExpression.Local local
        && (candidates.Contains(local.Id)
            || local.Type is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned, IsCharacter: false });

    /// <summary>不含运算的 int 值：字面量、窄整数、符号扩展、另一个候选。值就是那个 int。</summary>
    private static bool IsExact(SemanticExpression value, IReadOnlySet<int> candidates) =>
        value is not SemanticExpression.Binary && IntValued(value, candidates);

    private static TypeConstraint Int(TypeConstraint original) =>
        new TypeConstraint.Integer(32, Signedness.Signed, original.Evidence);

    /// <summary>和 int 一起算的操作数按 int 写：<c>sign_extend(x)</c> 就是 x，64 位字面量写成 int 字面量。</summary>
    private static SemanticExpression AsInt(SemanticExpression operand) =>
        operand switch
        {
            SemanticExpression.Unary { Operator: "sign_extend", Operand: var inner } when IsNarrowInteger(inner.Type) => inner,
            SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: 64 } } constant when IsInt32Constant(constant) =>
                constant with { Type = Int(constant.Type) },
            _ => operand
        };

    /// <summary>自顶向下走一遍：每个候选局部的每次出现，看它在哪一类位置。</summary>
    private sealed class Checker(IReadOnlySet<int> candidates, Use returned, IInstanceFieldLookup? lookup)
    {
        private readonly HashSet<int> _violations = [];
        private readonly HashSet<int> _valueUses = [];
        private readonly HashSet<int> _unbounded = [];
        private readonly Dictionary<int, HashSet<int>> _flows = [];
        private int _flowTarget = -1;

        /// <summary>不收的候选：出现在不能收的位置的；用到整个值、赋值里却有非步进运算的（含经赋值传过去的用法）。</summary>
        public HashSet<int> Rejected()
        {
            var valued = new HashSet<int>(_valueUses);
            var pending = new Stack<int>(valued);
            while (pending.Count > 0)
            {
                if (!_flows.TryGetValue(pending.Pop(), out var sources))
                {
                    continue;
                }

                foreach (var source in sources)
                {
                    if (valued.Add(source))
                    {
                        pending.Push(source);
                    }
                }
            }

            valued.IntersectWith(_unbounded);
            valued.UnionWith(_violations);
            return valued;
        }

        public void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }:
                    Semantic(semantic);
                    return;
                case StructuredStatement.Block block:
                    foreach (var item in block.Statements)
                    {
                        Statement(item);
                    }

                    return;
                case StructuredStatement.If conditional:
                    Expression(conditional.Condition, Use.None);
                    Statement(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Statement(otherwise);
                    }

                    return;
                case StructuredStatement.While loop:
                    Expression(loop.Condition, Use.None);
                    Statement(loop.Body);
                    return;
                case StructuredStatement.DoWhile loop:
                    Statement(loop.Body);
                    Expression(loop.Condition, Use.None);
                    return;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Semantic(extra);
                        }
                    }

                    Expression(loop.Condition, Use.None);
                    Semantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Semantic(extra);
                        }
                    }

                    Statement(loop.Body);
                    return;
                case StructuredStatement.Switch selection:
                    Expression(selection.Selector, Use.Value);
                    foreach (var item in selection.Cases)
                    {
                        Statement(item.Body);
                    }

                    Statement(selection.Default);
                    return;
                case StructuredStatement.Try guarded:
                    Statement(guarded.Body);
                    Statement(guarded.Handler);
                    Reject(guarded.Exception);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            Reject(clause.Exception);
                            if (clause.Filter is { } filter)
                            {
                                Expression(filter, Use.None);
                            }

                            Statement(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Statement(fin);
                    }

                    return;
                case StructuredStatement.ForEach loop:
                    Reject(loop.Item);
                    Expression(loop.Collection, Use.None);
                    Statement(loop.Body);
                    return;
                case StructuredStatement.Using scope:
                    Reject(scope.Resource);
                    Expression(scope.Initializer, Use.None);
                    Statement(scope.Body);
                    return;
                default:
                    foreach (var local in StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                    {
                        Reject(local);
                    }

                    return;
            }
        }

        private void Reject(SemanticExpression.Local? local)
        {
            if (local is not null && candidates.Contains(local.Id))
            {
                _violations.Add(local.Id);
            }
        }

        private void Semantic(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    when candidates.Contains(target.Id):
                    if (!IntValued(value, candidates))
                    {
                        if (LowValued(value, candidates))
                        {
                            _unbounded.Add(target.Id);
                        }
                        else
                        {
                            _violations.Add(target.Id);
                        }
                    }
                    else if (!IsExact(value, candidates) && !IsStep(value, candidates) && !InIntRange(value))
                    {
                        _unbounded.Add(target.Id);
                    }

                    var outer = _flowTarget;
                    _flowTarget = target.Id;
                    Expression(value, Use.Flow);
                    _flowTarget = outer;
                    return;
                case SemanticStatement.Assign assign:
                    Target(assign.Target);
                    Expression(assign.Value, StorageUse(Underlying(assign.Target.Type, lookup)));
                    return;
                case SemanticStatement.Return { Value: { } value }:
                    Expression(value, returned);
                    return;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Expression(root, Use.None);
                    }

                    return;
            }
        }

        private void Target(SemanticExpression target)
        {
            switch (target)
            {
                case SemanticExpression.Local:
                    return;
                case SemanticExpression.ArrayElement element:
                    Expression(element.Array, Use.None);
                    var multiDim = element.Second is not null || !element.ExtraIndices.IsDefaultOrEmpty;
                    Expression(element.Index, multiDim ? Use.Value : Use.Low);
                    if (element.Second is { } second)
                    {
                        Expression(second, Use.Value);
                    }

                    if (!element.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in element.ExtraIndices)
                        {
                            Expression(extra, Use.Value);
                        }
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(target))
                    {
                        Expression(child, Use.None);
                    }

                    return;
            }
        }

        private void Expression(SemanticExpression expression, Use use)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    if (!candidates.Contains(local.Id))
                    {
                        return;
                    }

                    switch (use)
                    {
                        case Use.None:
                            _violations.Add(local.Id);
                            break;
                        case Use.Value:
                            _valueUses.Add(local.Id);
                            break;
                        case Use.Flow:
                            if (!_flows.TryGetValue(_flowTarget, out var sources))
                            {
                                _flows[_flowTarget] = sources = [];
                            }

                            sources.Add(local.Id);
                            break;
                    }

                    return;
                case SemanticExpression.Unary unary when IsTruncation(unary):
                    Expression(unary.Operand, Use.Low);
                    return;
                case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "-" or "~" } unary:
                    Expression(unary.Operand, use);
                    return;
                case SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float } unary:
                    Expression(unary.Operand, Use.Value);
                    return;
                case SemanticExpression.Binary binary when IsLowBitsOperator(binary.Operator):
                    Expression(binary.Left, use);
                    Expression(binary.Right, use);
                    return;
                // 移位量只取低几位（A64 的 LSLV / ASRV / LSRV 按寄存器宽度取模，C# 的移位也一样）：只用低 32 位。
                // 被移的值：64 位 << 的移位量按 mod 64 取模而 32 位 << 按 mod 32 取模，仅当移位结果 ≤32 位或移位量是 [0, 31] 常量时才可按低 32 位收窄；
                // >> / >>u 要看高位，照旧不收。
                case SemanticExpression.Binary { Operator: "<<" or ">>" or ">>u" } shift:
                {
                    var canNarrowLeft = shift.Operator == "<<"
                        && use == Use.Low
                        && (shift.Type is TypeConstraint.Integer { Width: <= 32 }
                            || SemanticConstants.TryInt64(shift.Right, out var sc) && sc is >= 0 and < 32);
                    Expression(shift.Left, canNarrowLeft ? Use.Low : Use.None);
                    Expression(shift.Right, Use.Low);
                    return;
                }
                case SemanticExpression.Binary binary when IsComparison(binary.Operator):
                {
                    // 两侧都是 int 值时，64 位比较和 32 位比较结果相同；无符号大小比较不在此列（负数的次序不同）。
                    var relational = binary.Operator is not ("==" or "!=");
                    var unsigned = binary.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                        || binary.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
                    var side = IntValued(binary.Left, candidates) && IntValued(binary.Right, candidates) && !(relational && unsigned)
                        ? Use.Value
                        : Use.None;
                    Expression(binary.Left, side);
                    Expression(binary.Right, side);
                    return;
                }

                case SemanticExpression.ArrayElement element:
                    Target(element);
                    return;
                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver)
                    {
                        Expression(receiver, Use.None);
                    }

                    Arguments(call.Arguments, call.ParameterTypes);
                    if (call.StructureReturn is { } structure)
                    {
                        Expression(structure, Use.None);
                    }

                    return;
                case SemanticExpression.NewObject created:
                    Arguments(created.Arguments, created.ParameterTypes);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returnedValue] } cast:
                    Expression(
                        returnedValue,
                        IsNarrowInteger(Underlying(cast.Type, lookup)) ? Use.Low : cast.Type is TypeConstraint.Integer { Width: 64 } ? use : Use.None);
                    return;
                // 条件选择：选出来的就是其中一臂，两臂跟着这次选择本身的用法；条件照常看（TextureDetector 的
                // <c>num = (num3 &gt; num2) ? i : num; … return (int)num;</c>，取最大值的下标）。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }:
                    Expression(condition, Use.None);
                    Expression(whenTrue, use);
                    Expression(whenFalse, use);
                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Expression(child, Use.None);
                    }

                    return;
            }
        }

        private void Arguments(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameters)
        {
            for (var index = 0; index < arguments.Length; index++)
            {
                Expression(
                    arguments[index],
                    !parameters.IsDefaultOrEmpty && index < parameters.Length ? StorageUse(Underlying(parameters[index], lookup)) : Use.None);
            }
        }
    }

    /// <summary>
    /// 把可收的局部定成 int，按位置改写：只用低 32 位的位置上（含一维数组的下标），和它一起算的加减乘与位运算按 int 算（模 2^32 精确），
    /// 截成 int 的转换去掉；用整个值的位置上（比较、多维下标、long 存储），步进 <c>v ± c</c> 按 int 算（计数器在 int 范围内走），
    /// 别的运算保持 64 位、收窄的操作数显式扩展回 long——<c>long n2 = (long)num * length</c> 不能变成会溢出的 int 乘法。
    /// 和它比较的符号扩展与 64 位字面量按 int 写。
    /// </summary>
    private sealed class Rewriter(IReadOnlySet<int> narrowed, Use returned, IInstanceFieldLookup? lookup)
    {

        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => semantic with { Statement = Semantic(semantic.Statement) },
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Condition = Expression(conditional.Condition, Use.None),
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with
                {
                    Condition = Expression(loop.Condition, Use.None),
                    Body = Block(loop.Body)
                },
                StructuredStatement.DoWhile loop => loop with
                {
                    Body = Block(loop.Body),
                    Condition = Expression(loop.Condition, Use.None)
                },
                StructuredStatement.For loop => loop with
                {
                    Initializer = (SemanticStatement.Assign)Semantic(loop.Initializer),
                    ExtraInitializers = loop.ExtraInitializers.IsDefault
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(e => (SemanticStatement.Assign)Semantic(e))],
                    Condition = Expression(loop.Condition, Use.None),
                    Iterator = (SemanticStatement.Assign)Semantic(loop.Iterator),
                    ExtraIterators = loop.ExtraIterators.IsDefault
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(e => (SemanticStatement.Assign)Semantic(e))],
                    Body = Block(loop.Body)
                },
                StructuredStatement.Switch selection => Switch(selection),
                StructuredStatement.ForEach loop => loop with
                {
                    Collection = Expression(loop.Collection, Use.None),
                    Body = Block(loop.Body)
                },
                StructuredStatement.Using scope => scope with
                {
                    Initializer = Expression(scope.Initializer, Use.None),
                    Body = Block(scope.Body)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body),
                    Handler = Block(guarded.Handler),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with
                        {
                            Filter = c.Filter is { } f ? Expression(f, Use.None) : null,
                            Body = Block(c.Body)
                        })],
                    Finally = guarded.Finally is { } fin ? Block(fin) : null
                },
                _ => statement
            };

        private StructuredStatement.Switch Switch(StructuredStatement.Switch selection)
        {
            var selector = Expression(selection.Selector, Use.Value);
            var narrow = IsNarrowed(selector);
            return selection with
            {
                Selector = selector,
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Matches = narrow ? [.. item.Matches.Select(AsInt)] : item.Matches,
                        Body = Block(item.Body)
                    })
                ],
                Default = Block(selection.Default)
            };
        }

        private SemanticStatement Semantic(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign when narrowed.Contains(target.Id):
                    // 收窄局部的用法要么只用低 32 位，要么它的定义都是精确值或步进：按低 32 位改写赋值的值都精确。
                    return assign with { Target = Expression(target, Use.Low), Value = Lowered(assign.Value) };
                case SemanticStatement.Assign assign:
                    return assign with
                    {
                        Target = Target(assign.Target),
                        Value = Expression(assign.Value, StorageUse(Underlying(assign.Target.Type, lookup)))
                    };
                case SemanticStatement.Return { Value: { } value } result:
                    return result with { Value = Expression(value, returned) };
                case SemanticStatement.Expression expression:
                    return expression with { Value = Expression(expression.Value, Use.None) };
                case SemanticStatement.Throw thrown:
                    return thrown with { Value = Expression(thrown.Value, Use.None) };
                case SemanticStatement.StoreIntrinsic store:
                    return store with { Arguments = [.. store.Arguments.Select(argument => Expression(argument, Use.None))] };
                case SemanticStatement.ConditionalBranch branch:
                    return branch with { Condition = Expression(branch.Condition, Use.None) };
                default:
                    return statement;
            }
        }

        private SemanticExpression Target(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.ArrayElement element => Element(element),
                _ => Children(target, Use.None)
            };

        private SemanticExpression.ArrayElement Element(SemanticExpression.ArrayElement element)
        {
            var multiDim = element.Second is not null || !element.ExtraIndices.IsDefaultOrEmpty;
            return element with
            {
                Array = Expression(element.Array, Use.None),
                Index = Expression(element.Index, multiDim ? Use.Value : Use.Low),
                Second = element.Second is { } second ? Expression(second, Use.Value) : null,
                ExtraIndices = element.ExtraIndices.IsDefault
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(extra => Expression(extra, Use.Value))]
            };
        }

        /// <summary>
        /// 收窄局部的定义按 int 写：值里没有收窄的局部也要把 64 位的加减乘与位运算按低 32 位改写（非负值的掩码零扩展去掉、
        /// 扩展去掉、字面量写 int）。定义的值都是 int 值（否则这个局部收不了），低 32 位上算就是原值。
        /// </summary>
        private SemanticExpression Lowered(SemanticExpression value) =>
            value switch
            {
                SemanticExpression.Binary { Type: TypeConstraint.Integer { Width: 64 } } binary when IsLowBitsOperator(binary.Operator) =>
                    binary.Operator == "&" && MaskedNonNegative(binary.Left, binary.Right) is { } kept
                        ? Lowered(kept)
                        : binary with { Left = Lowered(binary.Left), Right = Lowered(binary.Right), Type = Int(binary.Type) },
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse], Type: TypeConstraint.Integer { Width: 64 } } select =>
                    select with { Arguments = [Expression(condition, Use.None), Lowered(whenTrue), Lowered(whenFalse)], Type = Int(select.Type) },
                // 放不进 int 的字面量只出现在「只用低 32 位」的局部的定义里（见 LowValued）：写它的低 32 位。
                SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
                    when !IsInt32Constant(constant) && SemanticConstants.TryInt64(constant, out var raw) =>
                    constant with { Value = SemanticConstants.LowBits(raw, 32, signExtend: true), Type = Int(constant.Type) },
                _ => AsInt(Expression(value, Use.Low))
            };

        private SemanticExpression Expression(SemanticExpression expression, Use use)
        {
            if (!Mentions(expression))
            {
                return expression;
            }

            switch (expression)
            {
                case SemanticExpression.Local local:
                    return narrowed.Contains(local.Id) ? local with { Type = Int(local.Type) } : local;
                case SemanticExpression.Unary unary when IsTruncation(unary):
                {
                    var operand = Expression(unary.Operand, Use.Low);
                    return unary.Type is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned, IsCharacter: false }
                        && IsNarrowed(operand)
                            ? operand
                            : unary with { Operand = operand };
                }

                case SemanticExpression.Unary { Operator: "-" or "~" } unary:
                {
                    var operand = Expression(unary.Operand, use);
                    if (unary.Type is TypeConstraint.Integer { Width: 64 } && IsNarrowed(operand))
                    {
                        // `-int.MinValue` 在 64 位上是 +2147483648L 而 32 位上是 -2147483648；仅当只用低 32 位（或按位取反 ~）时才可收窄。
                        if (unary.Operator == "~" || use is Use.Low or Use.Flow)
                        {
                            return unary with { Operand = operand, Type = Int(unary.Type) };
                        }

                        return unary with { Operand = AsLong(operand) };
                    }

                    return unary with { Operand = operand };
                }

                case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" } unary:
                    return unary with { Operand = Expression(unary.Operand, use) };
                case SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float } unary:
                    return unary with { Operand = Expression(unary.Operand, Use.Value) };
                case SemanticExpression.Binary binary when IsLowBitsOperator(binary.Operator):
                    return Arithmetic(binary, use);
                case SemanticExpression.Binary { Operator: "<<" or ">>" or ">>u" } shift:
                {
                    var canNarrowLeft = shift.Operator == "<<"
                        && use == Use.Low
                        && (shift.Type is TypeConstraint.Integer { Width: <= 32 }
                            || SemanticConstants.TryInt64(shift.Right, out var sc) && sc is >= 0 and < 32);
                    var left = Expression(shift.Left, canNarrowLeft ? Use.Low : Use.None);
                    var right = Expression(shift.Right, Use.Low);
                    return shift.Type is TypeConstraint.Integer { Width: 64 } && !canNarrowLeft
                        ? shift with { Left = AsLong(left), Right = right }
                        : shift with { Left = left, Right = right };
                }
                case SemanticExpression.Binary binary when IsComparison(binary.Operator):
                {
                    var left = Expression(binary.Left, Use.Value);
                    var right = Expression(binary.Right, Use.Value);
                    return IsNarrowed(left) || IsNarrowed(right)
                        ? binary with { Left = AsInt(left), Right = AsInt(right) }
                        : binary with { Left = left, Right = right };
                }

                case SemanticExpression.ArrayElement element:
                    return Element(element);
                case SemanticExpression.Call call:
                    return call with
                    {
                        Receiver = call.Receiver is { } receiver ? Expression(receiver, Use.None) : null,
                        Arguments = Arguments(call.Arguments, call.ParameterTypes),
                        StructureReturn = call.StructureReturn is { } structure ? Expression(structure, Use.None) : null
                    };
                case SemanticExpression.NewObject created:
                    return created with { Arguments = Arguments(created.Arguments, created.ParameterTypes) };
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var value] } cast:
                    return cast with
                    {
                        Arguments =
                        [
                            Expression(value, IsNarrowInteger(Underlying(cast.Type, lookup)) ? Use.Low : cast.Type is TypeConstraint.Integer { Width: 64 } ? use : Use.None)
                        ]
                    };
                // 与 Checker 一致：两臂跟着选择的用法改写；只用低 32 位、两臂又都是 int 值时整个选择按 int 写，否则保持 64 位、收窄的臂扩展回 long。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select:
                {
                    var test = Expression(condition, Use.None);
                    var yes = Expression(whenTrue, use);
                    var no = Expression(whenFalse, use);
                    if (select.Type is not TypeConstraint.Integer { Width: 64 })
                    {
                        return select with { Arguments = [test, yes, no] };
                    }

                    return use is Use.Low or Use.Flow && IntValued(yes, narrowed) && IntValued(no, narrowed)
                        ? select with { Arguments = [test, AsInt(yes), AsInt(no)], Type = Int(select.Type) }
                        : select with { Arguments = [test, AsLong(yes), AsLong(no)] };
                }

                default:
                    return Children(expression, Use.None);
            }
        }

        private SemanticExpression Arithmetic(SemanticExpression.Binary binary, Use use)
        {
            var left = Expression(binary.Left, use);
            var right = Expression(binary.Right, use);
            if (binary.Type is not TypeConstraint.Integer { Width: 64 })
            {
                return binary with { Left = left, Right = right };
            }

            var low = use is Use.Low or Use.Flow;

            // 非负 32 位值的零扩展（x & 0xFFFFFFFF）就是 x：按 int 用时写 x，按 long 用时写它的扩展。
            if (binary.Operator == "&" && MaskedNonNegative(left, right) is { } kept)
            {
                return low ? AsInt(kept) : AsLong(kept);
            }

            if (low && IntValued(left, narrowed) && IntValued(right, narrowed)
                || IsStep(binary with { Left = left, Right = right }, narrowed))
            {
                return binary with { Left = AsInt(left), Right = AsInt(right), Type = Int(binary.Type) };
            }

            // 用整个值的位置上的非步进运算：保持 64 位，收窄后的 int 操作数显式扩展回 long。
            return binary with { Left = AsLong(left), Right = AsLong(right) };
        }

        private ImmutableArray<SemanticExpression> Arguments(
            ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> parameters) =>
            [
                .. arguments.Select((argument, index) => Expression(
                    argument,
                    !parameters.IsDefaultOrEmpty && index < parameters.Length ? StorageUse(Underlying(parameters[index], lookup)) : Use.None))
            ];

        /// <summary>只换直接子表达式（用法一律按「不能收」位置走——那里本来就没有收窄的局部，只为走到更深处的比较、下标）。</summary>
        private SemanticExpression Children(SemanticExpression expression, Use use) =>
            expression switch
            {
                SemanticExpression.Field { Receiver: { } receiver } field => field with { Receiver = Expression(receiver, use) },
                SemanticExpression.Binary binary => binary with
                {
                    Left = Expression(binary.Left, use),
                    Right = Expression(binary.Right, use)
                },
                SemanticExpression.Unary unary => unary with { Operand = Expression(unary.Operand, use) },
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
                {
                    Arguments = [.. intrinsic.Arguments.Select(argument => Expression(argument, use))],
                    StructureReturn = intrinsic.StructureReturn is { } structure ? Expression(structure, use) : null
                },
                SemanticExpression.Await awaited => awaited with { Expression = Expression(awaited.Expression, use) },
                SemanticExpression.NewArray array => array with
                {
                    Length = Expression(array.Length, use),
                    ExtraLengths = array.ExtraLengths.IsDefaultOrEmpty ? array.ExtraLengths : [.. array.ExtraLengths.Select(length => Expression(length, use))],
                    Elements = array.Elements.IsDefaultOrEmpty ? array.Elements : [.. array.Elements.Select(element => Expression(element, use))]
                },
                _ => expression
            };

        /// <summary>保持 64 位的运算里，收窄后的 int 操作数扩展回 long。</summary>
        private SemanticExpression AsLong(SemanticExpression operand) =>
            IsNarrowed(operand)
                ? new SemanticExpression.Unary(
                    "sign_extend",
                    operand,
                    new TypeConstraint.Integer(64, Signedness.Signed, operand.Evidence),
                    operand.Evidence)
                : operand;

        /// <summary>这个操作数是收窄后的 int（局部本身或按 int 算的运算）。</summary>
        private bool IsNarrowed(SemanticExpression operand) =>
            operand.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } && Mentions(operand);

        private bool Mentions(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local local && narrowed.Contains(local.Id));
    }
}
