using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.Analyst;

/// <summary>
/// 一个地址的线性形：Σ 系数 × 原子 + 常数。
/// 原子是不再往下拆的值：局部、形参、字段读、调用结果，以及入口 <c>sp</c>（<see cref="FrameAtom"/>）。
/// 只沿纯地址运算（加减、左移常数、乘常数、符号扩展）展开定义；读内存、调用、φ 都停下当原子。
/// 两个地址的线性形逐项相等，就是同一个地址——这是 AArch64 地址运算本身的代数，不认任何访问形状。
/// </summary>
internal sealed class AddressForm
{
    public const string FrameAtom = "SP0";

    private AddressForm(ImmutableSortedDictionary<string, long> terms, long constant, ImmutableDictionary<string, SemanticExpression> atoms)
    {
        Terms = terms;
        Constant = constant;
        Atoms = atoms;
    }

    /// <summary>原子键 → 系数。系数为 0 的项不出现。</summary>
    public ImmutableSortedDictionary<string, long> Terms { get; }

    public long Constant { get; }

    /// <summary>原子键 → 它代表的 IR 值（取第一次见到的那颗）。</summary>
    public ImmutableDictionary<string, SemanticExpression> Atoms { get; }

    public static AddressForm Zero { get; } = new(
        ImmutableSortedDictionary<string, long>.Empty.WithComparers(StringComparer.Ordinal),
        0,
        ImmutableDictionary<string, SemanticExpression>.Empty);

    public static AddressForm Const(long value) => new(Zero.Terms, value, Zero.Atoms);

    public static AddressForm Atom(string key, SemanticExpression value) =>
        new(Zero.Terms.Add(key, 1), 0, Zero.Atoms.Add(key, value));

    public bool IsFrame => Terms.Count == 1 && Terms.TryGetValue(FrameAtom, out var scale) && scale == 1;

    public bool IsConstant => Terms.Count == 0;

    /// <summary>只有一个系数为 1 的原子（基址）加常数位移。</summary>
    public bool TrySingleBase(out string key, out SemanticExpression value, out long offset)
    {
        key = "";
        value = null!;
        offset = Constant;
        if (Terms.Count != 1 || Terms.First().Value != 1)
        {
            return false;
        }

        key = Terms.First().Key;
        value = Atoms[key];
        return true;
    }

    public AddressForm Plus(AddressForm other)
    {
        var terms = Terms.ToBuilder();
        var atoms = Atoms.ToBuilder();
        foreach (var (key, scale) in other.Terms)
        {
            var next = terms.GetValueOrDefault(key) + scale;
            if (next == 0)
            {
                terms.Remove(key);
            }
            else
            {
                terms[key] = next;
            }

            if (!atoms.ContainsKey(key))
            {
                atoms[key] = other.Atoms[key];
            }
        }

        return new AddressForm(terms.ToImmutable(), unchecked(Constant + other.Constant), atoms.ToImmutable());
    }

    public AddressForm Times(long factor)
    {
        if (factor == 0)
        {
            return Zero;
        }

        var terms = Terms.ToBuilder();
        foreach (var key in Terms.Keys)
        {
            terms[key] = unchecked(Terms[key] * factor);
        }

        return new AddressForm(terms.ToImmutable(), unchecked(Constant * factor), Atoms);
    }

    public AddressForm Minus(AddressForm other) => Plus(other.Times(-1));

    public AddressForm Offset(long delta) => new(Terms, unchecked(Constant + delta), Atoms);

    public bool SameAs(AddressForm other) =>
        Constant == other.Constant
        && Terms.Count == other.Terms.Count
        && Terms.All(pair => other.Terms.TryGetValue(pair.Key, out var scale) && scale == pair.Value);

    /// <summary>两个地址的差是常数时给出差（this − other）。</summary>
    public bool TryDistance(AddressForm other, out long distance)
    {
        var difference = Minus(other);
        distance = difference.Constant;
        return difference.IsConstant;
    }

    public override string ToString()
    {
        var text = new StringBuilder();
        foreach (var (key, scale) in Terms)
        {
            if (text.Length > 0)
            {
                text.Append(scale < 0 ? " - " : " + ");
            }
            else if (scale < 0)
            {
                text.Append('-');
            }

            var magnitude = SafeNumerics.UnsignedAbs(scale);
            if (magnitude != 1)
            {
                text.Append(magnitude).Append('*');
            }

            text.Append(key);
        }

        if (Constant != 0 || text.Length == 0)
        {
            if (text.Length > 0)
            {
                text.Append(Constant < 0 ? " - " : " + ");
                text.Append("0x").Append(SafeNumerics.UnsignedAbs(Constant).ToString("X"));
            }
            else
            {
                text.Append(SafeNumerics.FormatSignedHex(Constant));
            }
        }

        return text.ToString();
    }

    /// <summary>
    /// 把一颗表达式化成线性形。<paramref name="definitions"/> 是单赋值局部的定义（<see cref="SemanticDefinitions.Collect"/>）。
    /// </summary>
    public static AddressForm Of(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize = 8) =>
        Of(expression, definitions, new HashSet<int>(), new Dictionary<int, AddressForm>(), 0, pointerSize);

    /// <summary>
    /// 同上，调用方自带按局部记的记忆表：在同一张定义表上问很多个地址时，每条定义链只展开一次。
    /// </summary>
    public static AddressForm Of(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, AddressForm> expanded,
        int pointerSize = 8) =>
        Of(expression, definitions, new HashSet<int>(), expanded, 0, pointerSize);

    /// <summary>
    /// 递归深度的保险（不是语义上的截断）。以前是 24：FGS 体里每开一块 alloca 是两层减法（<c>p - n - n</c>），六七个类型形参的方法
    /// 地址链就超过 24 层，算到一半停在中间某个局部上，认不出那是栈地址（game_10 UniTask WhenAnyPromise`6 续体出参区的压栈）。
    /// 单赋值局部的定义不成环，按局部记忆化之后链有多长都只展开一次。
    /// </summary>
    private const int MaxDepth = 512;

    private static AddressForm Of(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> expanding,
        Dictionary<int, AddressForm> expanded,
        int depth,
        int pointerSize)
    {
        if (depth > MaxDepth)
        {
            return Atom(AtomKey(expression), expression);
        }

        if (FramePointerAddressFolding.TryLostStackPointer(expression, out var lostFrame))
        {
            return Atom(FrameAtom, expression).Offset(lostFrame);
        }

        if (SemanticConstants.TryConstantInt64(expression, out var constant))
        {
            return Const(constant);
        }

        if (FramePointerAddressFolding.TryFrameOffset(expression, definitions, out var frame))
        {
            return Atom(FrameAtom, expression).Offset(frame);
        }

        switch (expression)
        {
            case SemanticExpression.Local known when expanded.TryGetValue(known.Id, out var form):
                return form;

            case SemanticExpression.Local local
                when definitions.TryGetValue(local.Id, out var defined)
                     && IsAddressArithmetic(defined, pointerSize)
                     && expanding.Add(local.Id):
            {
                var result = Of(defined, definitions, expanding, expanded, depth + 1, pointerSize);
                expanding.Remove(local.Id);
                expanded[local.Id] = result;
                return result;
            }

            case SemanticExpression.Binary { Operator: "+" or "add" } sum:
                return Of(sum.Left, definitions, expanding, expanded, depth + 1, pointerSize)
                    .Plus(Of(sum.Right, definitions, expanding, expanded, depth + 1, pointerSize));

            case SemanticExpression.Binary { Operator: "-" or "sub" } difference:
                return Of(difference.Left, definitions, expanding, expanded, depth + 1, pointerSize)
                    .Minus(Of(difference.Right, definitions, expanding, expanded, depth + 1, pointerSize));

            case SemanticExpression.Binary { Operator: "<<" } shift
                when SemanticConstants.TryConstantInt64(shift.Right, out var amount) && amount is >= 0 and < 62:
                return Of(shift.Left, definitions, expanding, expanded, depth + 1, pointerSize).Times(1L << (int)amount);

            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryConstantInt64(product.Right, out var right):
                return Of(product.Left, definitions, expanding, expanded, depth + 1, pointerSize).Times(right);

            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryConstantInt64(product.Left, out var left):
                return Of(product.Right, definitions, expanding, expanded, depth + 1, pointerSize).Times(left);

            case SemanticExpression.Unary { Operator: "-" } negated:
                return Of(negated.Operand, definitions, expanding, expanded, depth + 1, pointerSize).Times(-1);

            // 下标进地址前的 sxtw / zero_extend / 不改值宽度的整/指针 cast：只剥离保值转换，绝不剥离 truncate 或浮点<->整数转换。
            case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" } widened
                when widened.Operand.Type is not TypeConstraint.Float
                    && widened.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer:
                return Of(widened.Operand, definitions, expanding, expanded, depth + 1, pointerSize);

            case SemanticExpression.Unary { Operator: "cast" } cast
                when cast.Operand.Type is not TypeConstraint.Float
                    && cast.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer
                        or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                    && !IsNarrowingCast(cast.Operand.Type, cast.Type, pointerSize):
                return Of(cast.Operand, definitions, expanding, expanded, depth + 1, pointerSize);

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }:
                return Of(left, definitions, expanding, expanded, depth + 1, pointerSize)
                    .Plus(Of(right, definitions, expanding, expanded, depth + 1, pointerSize));

            // 只化简访存后的基址寄存器。预变址和后变址的实际访存位置由各自的 load/store 保留。
            case SemanticExpression.RuntimeIntrinsic writeback when TryWriteback(writeback, out var basis, out var delta):
                return Of(basis, definitions, expanding, expanded, depth + 1, pointerSize).Offset(delta);

            // sbfiz x, #k, #w（w ≥ 32）：x 的低 w 位符号扩展再左移 k，就是下标进地址前的 sxtw + lsl，与上面同一条约定。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz", Arguments: [var value, var lsb, var width] }
                when SemanticConstants.TryConstantInt64(lsb, out var shift) && shift is >= 0 and < 62
                    && SemanticConstants.TryConstantInt64(width, out var bits) && bits >= 32:
                return Of(value, definitions, expanding, expanded, depth + 1, pointerSize).Times(1L << (int)shift);

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var left, var right] }:
                return Of(left, definitions, expanding, expanded, depth + 1, pointerSize)
                    .Minus(Of(right, definitions, expanding, expanded, depth + 1, pointerSize));
        }

        return Atom(AtomKey(expression), expression);
    }

    private static bool TryWriteback(SemanticExpression.RuntimeIntrinsic intrinsic, out SemanticExpression basis, out long delta)
    {
        basis = null!;
        delta = 0;
        if (!SemanticMethodWalk.IsWritebackIntrinsic(intrinsic.Name)
            || intrinsic.Arguments is not [var original, var displacement]
            || !SemanticConstants.TryConstantInt64(displacement, out delta))
        {
            return false;
        }

        basis = original;
        return true;
    }

    private static bool IsNarrowingCast(TypeConstraint from, TypeConstraint to, int pointerSize = 8)
    {
        var fromWidth = ProposalVerifier.WidthOf(from, pointerSize);
        var toWidth = ProposalVerifier.WidthOf(to, pointerSize);
        return fromWidth > 0 && toWidth > 0 && toWidth < fromWidth;
    }

    private static bool IsAddressArithmetic(SemanticExpression expression, int pointerSize = 8) => expression switch
    {
        SemanticExpression.Constant => true,
        SemanticExpression.Local => true,
        SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" or "<<" or "*" } => true,
        SemanticExpression.Unary { Operator: "-" or "sign_extend" or "zero_extend" } unary => unary.Operand.Type is not TypeConstraint.Float,
        SemanticExpression.Unary { Operator: "cast" } cast =>
            cast.Operand.Type is not TypeConstraint.Float
            && cast.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer
                or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
            && !IsNarrowingCast(cast.Operand.Type, cast.Type, pointerSize),
        SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or "arm64.sbfiz" } => true,
        SemanticExpression.RuntimeIntrinsic intrinsic => TryWriteback(intrinsic, out _, out _),
        SemanticExpression.Unknown unknown => unknown.Reason.Contains("sp#0", StringComparison.Ordinal),
        _ => false
    };

    /// <summary>
    /// 原子的规范键：局部按编号、形参按下标、字段按字段键加接收者的键；别的退回去掉类型注记的转储。
    /// 同一颗值从两条路走到这里（题面里的 IR 与模型写的提案）得到同一个键。
    /// </summary>
    public static string AtomKey(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => "v" + local.Id,
        SemanticExpression.Parameter { Index: -1 } => "this",
        SemanticExpression.Parameter parameter => "arg" + parameter.Index,
        SemanticExpression.Field { IsStatic: true } field => field.Key.DeclaringType.FullName + "::" + field.Key.Name,
        SemanticExpression.Field { Receiver: { } receiver } field =>
            "(" + AtomKey(receiver) + ")." + field.Key.DeclaringType.FullName + "::" + field.Key.Name,
        SemanticExpression.ArrayElement element =>
            "(" + AtomKey(element.Array) + ")[" + AtomKey(element.Index) + (element.Second is { } trailing ? "," + AtomKey(trailing) : string.Empty) + "]",
        SemanticExpression.Constant constant => "#" + constant.Value,
        _ => "{" + SemanticDump.Expression(expression) + "}"
    };
}
