using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 根：一颗 SSA 值的来历里不能再往前化简的那一头（设计见 docs/ORIGIN_ENGINE.md）。
/// </summary>
public enum OriginRootKind
{
    /// <summary>入口时寄存器里的值（形参、隐藏实参、x8、lr、被调方保存的寄存器）。</summary>
    Entry,

    /// <summary>入口 sp。<c>EntryStack + 常数</c> 是帧地址；再减去运行期的量是 alloca 区 / 挪过的出参区。</summary>
    EntryStack,

    /// <summary>一次读出来的值。地址的线性形在访存点表里（<see cref="OriginFacts.Sites"/>）。</summary>
    Memory,

    /// <summary>调用结果寄存器里的值。</summary>
    Call,

    /// <summary>汇合。各路来源查 φ 的输入。</summary>
    Phi,

    /// <summary>条件选择（csel）。两路来源查它的输入。</summary>
    Select,

    /// <summary>低 32 位符号扩展 / 零扩展到 64 位的值（<c>sxtw</c> / <c>uxtw</c>、扩展寄存器操作数）：对被扩展的值不是线性的，自己当根，源可查。</summary>
    SignExtended,

    /// <inheritdoc cref="SignExtended"/>
    ZeroExtended,

    /// <summary>线性形之外的运算（非常数乘、右移、位运算、截断、浮点、lane 拼接、不透明指令）的结果。定义运算可查。</summary>
    Computed,

    /// <summary>没有值：被调用破坏的寄存器、没有定义也不是入口值的活入。</summary>
    Undefined
}

/// <summary>根的身份：种类 + 承载它的 SSA 值（扩展根是被扩展的那颗值）。</summary>
public readonly record struct OriginRoot(OriginRootKind Kind, SsaValueId Value) : IComparable<OriginRoot>
{
    public int CompareTo(OriginRoot other) =>
        Value.Id != other.Value.Id ? Value.Id.CompareTo(other.Value.Id) : Kind.CompareTo(other.Kind);

    public override string ToString() => Kind switch
    {
        OriginRootKind.EntryStack => "SP0",
        OriginRootKind.SignExtended => $"sext({Value})",
        OriginRootKind.ZeroExtended => $"zext({Value})",
        _ => $"{Kind}:{Value}"
    };
}

/// <summary>
/// 线性形：<c>常数 + Σ 系数 × 根</c>，在 2^<see cref="Width"/> 的环里（指令是 64 位就模 2⁶⁴，w 寄存器运算模 2³²）。
/// 加、减、乘常数、左移常数在环里都是精确的；其余运算的结果自己成根。同一颗值无论从哪条指令序列算出来，线性形相同。
/// </summary>
public sealed class LinearForm : IEquatable<LinearForm>
{
    private LinearForm(int width, long constant, ImmutableSortedDictionary<OriginRoot, long> terms)
    {
        Width = width;
        Constant = Wrap(constant, width);
        Terms = terms;
    }

    public int Width { get; }

    /// <summary>常数项，按 <see cref="Width"/> 截断后符号扩展到 64 位（位移常是负的）。</summary>
    public long Constant { get; }

    public ImmutableSortedDictionary<OriginRoot, long> Terms { get; }

    public bool IsConstant => Terms.Count == 0;

    public static LinearForm Const(long value, int width) =>
        new(width, value, ImmutableSortedDictionary<OriginRoot, long>.Empty);

    public static LinearForm Root(OriginRoot root, int width) =>
        new(width, 0, ImmutableSortedDictionary<OriginRoot, long>.Empty.Add(root, 1));

    /// <summary>只有一个根、系数是 1：<c>根 + 常数</c>。</summary>
    public bool TrySingleRoot(out OriginRoot root, out long offset)
    {
        root = default;
        offset = Constant;
        if (Terms.Count != 1)
        {
            return false;
        }

        var (key, coefficient) = Terms.First();
        root = key;
        return coefficient == 1;
    }

    public LinearForm Plus(LinearForm other) => Combine(other, 1);

    public LinearForm Minus(LinearForm other) => Combine(other, -1);

    public LinearForm Offset(long delta) => new(Width, unchecked(Constant + delta), Terms);

    public LinearForm Times(long factor)
    {
        if (factor == 0)
        {
            return Const(0, Width);
        }

        var builder = ImmutableSortedDictionary.CreateBuilder<OriginRoot, long>();
        foreach (var (root, coefficient) in Terms)
        {
            var scaled = Wrap(unchecked(coefficient * factor), Width);
            if (scaled != 0)
            {
                builder[root] = scaled;
            }
        }

        return new LinearForm(Width, unchecked(Constant * factor), builder.ToImmutable());
    }

    private LinearForm Combine(LinearForm other, long sign)
    {
        if (Width != other.Width)
        {
            throw new ArgumentException($"LinearForm 宽度不匹配：{Width} 与 {other.Width}。", nameof(other));
        }

        var builder = Terms.ToBuilder();
        foreach (var (root, coefficient) in other.Terms)
        {
            var sum = Wrap(unchecked(builder.GetValueOrDefault(root) + sign * coefficient), Width);
            if (sum == 0)
            {
                builder.Remove(root);
            }
            else
            {
                builder[root] = sum;
            }
        }

        return new LinearForm(Width, unchecked(Constant + sign * other.Constant), builder.ToImmutable());
    }

    /// <summary>按宽度截断，再符号扩展回 64 位：系数和常数都按环里的代表元 [-2^(w-1), 2^(w-1)) 存。</summary>
    private static long Wrap(long value, int width) =>
        width is > 0 and < 64 ? (value << (64 - width)) >> (64 - width) : value;

    public bool Equals(LinearForm? other) =>
        other is not null
        && Width == other.Width
        && Constant == other.Constant
        && Terms.Count == other.Terms.Count
        && Terms.SequenceEqual(other.Terms);

    public override bool Equals(object? obj) => Equals(obj as LinearForm);

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Width);
        hash.Add(Constant);
        foreach (var (root, coefficient) in Terms)
        {
            hash.Add(root);
            hash.Add(coefficient);
        }

        return hash.ToHashCode();
    }

    public override string ToString()
    {
        var text = new StringBuilder();
        foreach (var (root, coefficient) in Terms)
        {
            if (text.Length > 0 || coefficient < 0)
            {
                text.Append(coefficient < 0 ? " - " : " + ");
            }

            var magnitude = SafeNumerics.UnsignedAbs(coefficient);
            if (magnitude != 1)
            {
                text.Append(magnitude.ToString(CultureInfo.InvariantCulture)).Append('*');
            }

            text.Append(root);
        }

        if (Constant != 0 || text.Length == 0)
        {
            if (text.Length > 0)
            {
                text.Append(Constant < 0 ? " - " : " + ");
                text.Append("0x").Append(SafeNumerics.UnsignedAbs(Constant).ToString("X", CultureInfo.InvariantCulture));
            }
            else
            {
                text.Append(SafeNumerics.FormatSignedHex(Constant));
            }
        }

        return Width == 64 ? text.ToString() : $"({text}):{Width}";
    }
}
