using System.Collections.Immutable;

namespace Khymics.Decompiler.Ir;

/// <summary>沿值求某件事时，每个值上走的一步。</summary>
public enum PhiWebStepKind
{
    /// <summary>这个值认不出：整张网都不认。</summary>
    Unknown,

    /// <summary>这个值就是 <see cref="PhiWebStep{T}.Value"/>。</summary>
    Known,

    /// <summary>这个值与 <see cref="PhiWebStep{T}.Same"/> 相等（拷贝、原样返回实参的调用），接着看那一个。</summary>
    Same
}

public readonly record struct PhiWebStep<T>(PhiWebStepKind Kind, T Value, SsaValueId Same)
{
    public static PhiWebStep<T> Unknown => default;

    public static PhiWebStep<T> Known(T value) => new(PhiWebStepKind.Known, value, default);

    public static PhiWebStep<T> SameAs(SsaValueId other) => new(PhiWebStepKind.Same, default!, other);
}

/// <summary>
/// 值的相等网：从一个值出发，沿 φ 的入值以及 <see cref="PhiWebStepKind.Same"/>（拷贝、原样返回实参的调用）能走到的全部值。
/// 网里每个值在每次执行时都等于某个来源（既不是 φ、也不与别的值相等的那些）最近一次的定义值——对执行步数归纳：
/// φ 取的是它那条入边上的入值，入值要么是来源，要么是网里的另一个值。在网里转圈的那几路不带新信息：
/// 循环头的 φ 绕回自己、两颗 φ 互为入值、<c>k' = Init(k)</c> 原样返回 k 再回到 φ。
/// 所以「这个值是不是某个 X」按网判：每个来源都是同一个 X，网里每个值就都是它。
/// 以前十几处各自沿 φ 递归、各写各的：递归到深度上限就放弃的（回边那一路永远认不出）、把「入值全是回边的内层 φ」
/// 当失败的（Newtonsoft CreateObjectUsingCreatorWithParameters 循环里两次 GOT 读汇成的隐藏 MethodInfo，
/// 泛型调用的实例因此没认出来，返回值留成 object）、带环又没有上限的。
/// </summary>
public static class PhiWeb
{
    /// <summary>网里最多走这么多个值：病态输入的上限，超过就不认。</summary>
    public const int MaximumValues = 512;

    /// <summary>
    /// 网的值：每个来源都由 <paramref name="step"/> 认出、两两 <paramref name="agree"/>；<paramref name="combine"/> 合并
    /// 一致的两份（合并证据之类），省略时取先认出的那份。网里只有环、没有来源时不认。
    /// </summary>
    public static bool TryAgree<T>(
        SsaValueId value,
        Func<SsaValueId, SsaOperation?> producer,
        Func<SsaValueId, SsaOperation?, PhiWebStep<T>> step,
        Func<T, T, bool> agree,
        out T result,
        Func<T, T, T>? combine = null)
    {
        ArgumentNullException.ThrowIfNull(producer);
        ArgumentNullException.ThrowIfNull(step);
        ArgumentNullException.ThrowIfNull(agree);
        result = default!;
        var found = false;
        HashSet<SsaValueId>? seen = null;
        Stack<SsaValueId>? pending = null;
        var current = value;
        while (true)
        {
            var definition = producer(current);
            if (definition is { Opcode: MachineOpcode.Phi } phi)
            {
                var inputs = Inputs(phi);
                if (inputs.IsDefaultOrEmpty)
                {
                    result = default!;
                    return false;
                }

                seen ??= [current];
                pending ??= new Stack<SsaValueId>();
                foreach (var input in inputs)
                {
                    pending.Push(input);
                }
            }
            else
            {
                var next = step(current, definition);
                switch (next.Kind)
                {
                    case PhiWebStepKind.Known:
                        if (found && !agree(result, next.Value))
                        {
                            result = default!;
                            return false;
                        }

                        result = found && combine is not null ? combine(result, next.Value) : found ? result : next.Value;
                        found = true;
                        break;
                    case PhiWebStepKind.Same:
                        seen ??= [current];
                        pending ??= new Stack<SsaValueId>();
                        pending.Push(next.Same);
                        break;
                    default:
                        result = default!;
                        return false;
                }
            }

            if (!TryNext(seen, pending, out current))
            {
                return found;
            }

            if (seen!.Count > MaximumValues)
            {
                result = default!;
                return false;
            }
        }
    }

    /// <summary>网里每个来源都满足 <paramref name="holds"/>（<see cref="PhiWebStepKind.Same"/> 的那几步由 <paramref name="same"/> 给）。</summary>
    public static bool All(
        SsaValueId value,
        Func<SsaValueId, SsaOperation?> producer,
        Func<SsaValueId, SsaOperation?, bool> holds,
        Func<SsaValueId, SsaOperation?, SsaValueId?>? same = null) =>
        TryAgree<bool>(
            value,
            producer,
            (current, definition) => same?.Invoke(current, definition) is { } other
                ? PhiWebStep<bool>.SameAs(other)
                : holds(current, definition) ? PhiWebStep<bool>.Known(true) : PhiWebStep<bool>.Unknown,
            static (_, _) => true,
            out _);

    /// <summary>网的来源（不是 φ 的那些值）；网太大时为 default。</summary>
    public static ImmutableArray<SsaValueId> Sources(SsaValueId value, Func<SsaValueId, SsaOperation?> producer)
    {
        var sources = ImmutableArray.CreateBuilder<SsaValueId>();
        return TryAgree<bool>(
                value,
                producer,
                (current, _) =>
                {
                    sources.Add(current);
                    return PhiWebStep<bool>.Known(true);
                },
                static (_, _) => true,
                out _)
            ? sources.ToImmutable()
            : default;
    }

    private static bool TryNext(HashSet<SsaValueId>? seen, Stack<SsaValueId>? pending, out SsaValueId next)
    {
        next = default;
        if (seen is null || pending is null)
        {
            return false;
        }

        while (pending.TryPop(out var candidate))
        {
            if (seen.Add(candidate))
            {
                next = candidate;
                return true;
            }
        }

        return false;
    }

    private static ImmutableArray<SsaValueId> Inputs(SsaOperation phi) =>
        phi.PhiInputs.IsDefaultOrEmpty
            ? phi.Inputs
            : phi.PhiInputs.Select(input => input.Value).ToImmutableArray();
}
