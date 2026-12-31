using System.Runtime.CompilerServices;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 每个方法一份「抄尾巴」的累计额度。
///
/// 共享 goto 尾巴内联、continue 尾巴内联、skip-goto 把 rest 推进各臂、switch 私有标签内联，
/// 都是把同一段语句抄进多个入口。单次改写各有上限，可 <see cref="GotoCleanupPass"/> 一个方法要跑七八趟，
/// 每趟都在上一趟抄出来的副本上再抄，层层叠起来能把几十句的方法抄成上千句。
///
/// 基线是第一次取额度时（原始结构化之后、第一趟抄写之前）方法体的语句数。所有抄写的累计净增长
/// 不超过基线的 1/4，小方法至少留 <see cref="MinimumAllowance"/> 句；超出就把 goto 如实留下。
/// 额度挂在本方法的 <see cref="StructuredResugaringContext"/> 上，换方法（包括嵌套 lambda 的块图）就是新的一份。
/// 判据只数语句，跟 Unity / metadata 版本无关。
/// </summary>
internal sealed class StructuredDuplicationBudget
{
    private const int MinimumAllowance = 8;

    private static readonly ConditionalWeakTable<StructuredResugaringContext, StructuredDuplicationBudget> Budgets = new();

    /// <summary>IL2CPP_TRACE_DUPBUDGET=1：额度不够、留下 goto 时打到 stderr。</summary>
    private static readonly bool Trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_DUPBUDGET") == "1";

    private readonly string _method;

    private StructuredDuplicationBudget(int baseline, string method)
    {
        Baseline = baseline;
        Allowance = Math.Max(baseline / 4, MinimumAllowance);
        _method = method;
    }

    public int Baseline { get; }

    public int Allowance { get; }

    public int Spent { get; private set; }

    public int Remaining => Allowance - Spent;

    public static StructuredDuplicationBudget For(
        StructuredResugaringContext context,
        StructuredStatement.Block body)
    {
        ArgumentNullException.ThrowIfNull(context);
        ArgumentNullException.ThrowIfNull(body);
        return Budgets.GetValue(
            context,
            item => new StructuredDuplicationBudget(Count(body), item.Semantic.Method.ToString()));
    }

    /// <summary>净增长放得下就记账并返回真；不增长的改写（只有一个入口、原处删掉）不占额度。</summary>
    public bool TrySpend(int growth)
    {
        if (growth <= 0)
        {
            return true;
        }

        if (growth > Remaining)
        {
            Deny(growth);
            return false;
        }

        Spent += growth;
        return true;
    }

    /// <summary>挑选阶段放弃一次抄写时调用，只用于追踪。</summary>
    public void Deny(int growth)
    {
        if (Trace)
        {
            Console.Error.WriteLine(
                $"[dupbudget] {_method} baseline={Baseline} spent={Spent}/{Allowance} denied={growth}");
        }
    }

    /// <summary>事后按实测增长记账（估算与实测有出入时以实测为准，可能略超额度）。</summary>
    public void Charge(int growth)
    {
        if (growth > 0)
        {
            Spent += growth;
        }
    }

    public static int Count(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(Count),
            StructuredStatement.If conditional =>
                1 + Count(conditional.Then)
                + (conditional.Else is { } otherwise ? Count(otherwise) : 0),
            StructuredStatement.While loop => 1 + Count(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Count(loop.Body),
            StructuredStatement.For loop => 1 + Count(loop.Body),
            StructuredStatement.ForEach loop => 1 + Count(loop.Body),
            StructuredStatement.Using resource => 1 + Count(resource.Body),
            StructuredStatement.Switch selection =>
                1 + selection.Cases.Sum(item => Count(item.Body))
                + Count(selection.Default),
            StructuredStatement.Try guarded =>
                1 + guarded.AllBlocks().Sum(Count),
            _ => 1
        };
}
