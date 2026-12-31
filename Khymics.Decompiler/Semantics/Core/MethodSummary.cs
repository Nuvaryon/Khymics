using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static class SummaryCanonical
{
    public static string Literal(object? value)
    {
        if (value is null)
        {
            return "null";
        }

        var text = value is IFormattable formattable
            ? formattable.ToString(null, CultureInfo.InvariantCulture) ?? string.Empty
            : value.ToString() ?? string.Empty;
        var typed = $"{value.GetType().FullName}|{text}";
        return Convert.ToBase64String(Encoding.UTF8.GetBytes(typed));
    }

    public static string Type(TypeConstraint type) => type switch
    {
        TypeConstraint.Unknown => "unknown",
        TypeConstraint.Integer integer =>
            $"int:{integer.Width}:{integer.Signedness}",
        TypeConstraint.Float floating => $"float:{floating.Width}",
        TypeConstraint.NativePointer pointer =>
            $"ptr:{pointer.AddressSpace}:"
            + (pointer.Pointee is null ? "-" : Type(pointer.Pointee)),
        TypeConstraint.ManagedReference managed =>
            $"ref:{managed.Type?.ToString() ?? "-"}",
        TypeConstraint.ManagedByRef managed =>
            $"byref:{managed.Type?.ToString() ?? "-"}",
        TypeConstraint.ManagedValue managed => $"value:{managed.Type}",
        TypeConstraint.Enum @enum =>
            $"enum:{@enum.Type}:{@enum.Underlying.Width}:{@enum.Underlying.Signedness}",
        TypeConstraint.Conflict conflict =>
            $"conflict:{Type(conflict.Left)}:{Type(conflict.Right)}",
        _ => type.GetType().Name
    };
}

[Flags]
public enum SummaryParameterUse
{
    None = 0,
    Read = 1 << 0,
    Written = 1 << 1,
    Returned = 1 << 2,
    PassedToCall = 1 << 3,
    Escapes = 1 << 4
}

public sealed record SummaryParameter(
    int Index,
    string Name,
    TypeConstraint Type,
    SummaryParameterUse Uses);

public enum SummaryLocationKind
{
    Parameter,
    InstanceField,
    StaticField,
    ArrayElement,
    UnknownHeap
}

/// <summary>
/// RootParameter 使用 -1 表示 this，非负值表示普通参数。
/// </summary>
public sealed record SummaryLocation(
    SummaryLocationKind Kind,
    int? RootParameter = null,
    FieldKey? Field = null,
    string? Identity = null)
{
    public string CanonicalKey =>
        $"{Kind}|{RootParameter?.ToString() ?? "-"}|{Field?.ToString() ?? "-"}|{Identity ?? "-"}";
}

public enum SummaryValueKind
{
    Unknown,
    Parameter,
    Constant,
    Location,
    Allocated,
    CallResult,
    Computed
}

public sealed record SummaryValue(
    SummaryValueKind Kind,
    int? ParameterIndex = null,
    SummaryLocation? Location = null,
    TypeKey? Type = null,
    string? Literal = null)
{
    public string CanonicalKey =>
        $"{Kind}|{ParameterIndex?.ToString() ?? "-"}|"
        + $"{Location?.CanonicalKey ?? "-"}|{Type?.ToString() ?? "-"}|{Literal ?? "-"}";
}

public sealed record SummaryMemoryEffect(
    SummaryLocation Location,
    SummaryValue? Value = null)
{
    public string CanonicalKey =>
        $"{Location.CanonicalKey}|{Value?.CanonicalKey ?? "-"}";
}

public sealed record SummaryAllocationEffect(
    TypeKey? Type,
    string DisplayName,
    ImmutableArray<SummaryValue> Inputs = default)
{
    public string CanonicalKey =>
        $"{Type?.ToString() ?? "-"}|{DisplayName}|{ValuesKey(Inputs)}";

    private static string ValuesKey(ImmutableArray<SummaryValue> values) =>
        values.IsDefaultOrEmpty
            ? "-"
            : string.Join(",", values.Select(value => value.CanonicalKey));
}

public sealed record SummaryThrowEffect(
    TypeKey? Type,
    string DisplayName,
    SummaryValue? Value = null)
{
    public string CanonicalKey =>
        $"{Type?.ToString() ?? "-"}|{DisplayName}|{Value?.CanonicalKey ?? "-"}";
}

public sealed record SummaryCallEffect(
    MethodKey? Target,
    string DisplayName,
    CallDispatch Dispatch,
    bool MayThrow,
    SummaryValue? Receiver = null,
    ImmutableArray<SummaryValue> Arguments = default)
{
    public string CanonicalKey =>
        $"{Target?.ToString() ?? "-"}|{DisplayName}|{Dispatch}|{MayThrow}|"
        + $"{Receiver?.CanonicalKey ?? "-"}|"
        + (Arguments.IsDefaultOrEmpty
            ? "-"
            : string.Join(",", Arguments.Select(value => value.CanonicalKey)));
}

public enum MethodEffectKind
{
    Read,
    Write,
    Allocate,
    Throw,
    Call,
    Unknown
}

/// <summary>
/// 规范化集合用于比较“有哪些 effect”，本序列单独保留异常和副作用顺序。
/// </summary>
public sealed record OrderedMethodEffect(
    int Order,
    MethodEffectKind Kind,
    SummaryLocation? Location = null,
    SummaryValue? Value = null,
    TypeKey? Type = null,
    MethodKey? CallTarget = null,
    string? DisplayName = null,
    CallDispatch? Dispatch = null,
    bool MayThrow = false,
    SummaryValue? Receiver = null,
    ImmutableArray<SummaryValue> Inputs = default)
{
    public string CanonicalSubject =>
        $"{Kind}|{Location?.CanonicalKey ?? "-"}|{Value?.CanonicalKey ?? "-"}|"
        + $"{Type?.ToString() ?? "-"}|"
        + $"{CallTarget?.ToString() ?? "-"}|{DisplayName ?? "-"}|{Dispatch?.ToString() ?? "-"}|"
        + $"{Receiver?.CanonicalKey ?? "-"}|"
        + (Inputs.IsDefaultOrEmpty
            ? "-"
            : string.Join(",", Inputs.Select(value => value.CanonicalKey)));
}

/// <summary>
/// 构造时完成去重和稳定排序，避免规则依赖遍历或字典顺序。
/// </summary>
public sealed class MethodSummary
{
    public MethodSummary(
        MethodKey method,
        IEnumerable<SummaryParameter> parameters,
        IEnumerable<SummaryValue> returns,
        IEnumerable<SummaryMemoryEffect> reads,
        IEnumerable<SummaryMemoryEffect> writes,
        IEnumerable<SummaryAllocationEffect> allocations,
        IEnumerable<SummaryThrowEffect> throws,
        IEnumerable<SummaryCallEffect> calls,
        IEnumerable<OrderedMethodEffect> orderedEffects,
        bool isExact,
        EvidenceSet evidence,
        bool? isStatic = null,
        TypeConstraint? returnType = null)
    {
        Method = method;
        Parameters = parameters
            .GroupBy(parameter => parameter.Index)
            .Select(group =>
            {
                var first = group.First();
                var uses = group.Aggregate(
                    SummaryParameterUse.None,
                    (current, parameter) => current | parameter.Uses);
                return first with { Uses = uses };
            })
            .OrderBy(parameter => parameter.Index)
            .ToImmutableArray();
        Returns = Normalize(returns, value => value.CanonicalKey);
        Reads = Normalize(reads, effect => effect.CanonicalKey);
        Writes = Normalize(writes, effect => effect.CanonicalKey);
        Allocations = Normalize(allocations, effect => effect.CanonicalKey);
        Throws = Normalize(throws, effect => effect.CanonicalKey);
        Calls = Normalize(calls, effect => effect.CanonicalKey);
        OrderedEffects = orderedEffects
            .OrderBy(effect => effect.Order)
            .ThenBy(effect => effect.CanonicalSubject, StringComparer.Ordinal)
            .ToImmutableArray();
        IsExact = isExact;
        Evidence = evidence;
        IsStatic = isStatic;
        ReturnType = returnType;
    }

    public MethodKey Method { get; }

    public ImmutableArray<SummaryParameter> Parameters { get; }

    public ImmutableArray<SummaryValue> Returns { get; }

    public ImmutableArray<SummaryMemoryEffect> Reads { get; }

    public ImmutableArray<SummaryMemoryEffect> Writes { get; }

    public ImmutableArray<SummaryAllocationEffect> Allocations { get; }

    public ImmutableArray<SummaryThrowEffect> Throws { get; }

    public ImmutableArray<SummaryCallEffect> Calls { get; }

    public ImmutableArray<OrderedMethodEffect> OrderedEffects { get; }

    public bool IsExact { get; }

    public EvidenceSet Evidence { get; }

    public bool? IsStatic { get; }

    public TypeConstraint? ReturnType { get; }

    private static ImmutableArray<T> Normalize<T>(
        IEnumerable<T> values,
        Func<T, string> keySelector) =>
        values
            .GroupBy(keySelector, StringComparer.Ordinal)
            .OrderBy(group => group.Key, StringComparer.Ordinal)
            .Select(group => group.First())
            .ToImmutableArray();
}
