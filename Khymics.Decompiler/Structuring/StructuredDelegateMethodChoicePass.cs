using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 委托构造的方法在运行时才选定：clang 把各分支末尾一样的 <c>X(new D(this, M))</c> 合并成一份，方法指针成了分支里各赋一次的局部
/// （MainMenu.InitializeMainMenu：<c>if (mix) x2 = LoadMixLevels; else if (lock) x2 = LoadLockLevels; …; mode.InitializeUI(new UnityAction(this, x2));</c>），
/// 或者成了一次选择（GameUI.Initialize：<c>new UnityAction(this, isChallengeMode ? GoForDirectHomeScreen : OnNextClick)</c>）。
/// C# 没有「方法指针」值：发射出来是 <c>object x2 = …; new UnityAction(this, (long)x2)</c>，编不过（CS0428 / CS0149 / CS8917）。
/// <para>
/// 把委托构造分到每一个方法上：局部的每次赋值改成 <c>x2 = new D(this, M)</c>（局部随之定成委托类型，唯一的那次构造换成 x2）；
/// 选择改成两颗委托的选择。委托构造没有副作用，目标只求一次（选择只走一臂；局部各赋值处的目标与构造处是同一个值：this、
/// 静态方法的空目标、没被改写过的形参），换个位置看不出差别。
/// 判据只看 IR：方法实参是 <c>metadata.method</c> 用法（只有委托构造才拿方法指针当实参），局部的其余赋值只能是 Uninitialized / Default 占位。
/// </para>
/// </summary>
public sealed class StructuredDelegateMethodChoicePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var choices = Choices(body);
        if (choices.Count == 0 && !StructuredExpressionWalk.All(body).Any(IsSelectedDelegate))
        {
            return body;
        }

        var mapped = StructuredExpressionMap.Map(body, expression => expression switch
        {
            SemanticExpression.NewObject creation when IsSelectedDelegate(creation) => SplitSelect(creation),
            SemanticExpression.NewObject { Arguments: [_, SemanticExpression.Local local] } creation when choices.ContainsKey(local.Id) =>
                local with { Type = creation.Type },
            SemanticExpression.Local local when choices.TryGetValue(local.Id, out var creation) => local with { Type = creation.Type },
            _ => expression
        });
        return choices.Count == 0
            ? mapped
            : MapAssignments(mapped, assign => assign is { Target: SemanticExpression.Local target, Value: var value }
                && choices.TryGetValue(target.Id, out var creation)
                && (IsMethodUsage(value) || IsSelectedMethod(value))
                    ? assign with { Value = IsMethodUsage(value) ? creation with { Arguments = [creation.Arguments[0], value] } : SplitSelect(creation with { Arguments = [creation.Arguments[0], value] }) }
                    : assign);
    }

    /// <summary>
    /// 每次赋值都是方法用法（至少一次）、方法用法的选择或占位，所有的读都是同一种委托、同一目标的构造的方法实参（两个分支各自构造好几颗、只有方法不同，
    /// clang 合成一份，方法选一次）、构造的目标稳定的局部 → 那次构造。构造好几次的共用一颗委托：委托按目标和方法比较，看不出差别。
    /// </summary>
    private static Dictionary<int, SemanticExpression.NewObject> Choices(StructuredStatement.Block body)
    {
        var assignments = Assignments(body).ToList();
        var fits = new Dictionary<int, bool>();
        var usages = new HashSet<int>();
        foreach (var assign in assignments)
        {
            if (assign.Target is not SemanticExpression.Local local)
            {
                continue;
            }

            var usage = IsMethodUsage(assign.Value) || IsSelectedMethod(assign.Value);
            if (usage)
            {
                usages.Add(local.Id);
            }

            fits[local.Id] = fits.GetValueOrDefault(local.Id, true) && (usage || IsPlaceholder(assign.Value));
        }

        var reassigned = assignments
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        var definitions = assignments
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var counts = StructuredExpressionWalk.CountLocals(body);
        var choices = new Dictionary<int, SemanticExpression.NewObject>();
        foreach (var group in StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.NewObject>()
            .Where(creation => creation is { Arguments: [_, SemanticExpression.Local], Members.IsDefault: true })
            .GroupBy(creation => ((SemanticExpression.Local)creation.Arguments[1]).Id))
        {
            var first = group.First();
            if (fits.GetValueOrDefault(group.Key)
                && usages.Contains(group.Key)
                && counts.GetValueOrDefault(group.Key) == definitions.GetValueOrDefault(group.Key) + group.Count()
                && IsStableTarget(first.Arguments[0], reassigned)
                && group.All(creation => creation.ObjectType == first.ObjectType && StructuralEquality.Equal(creation.Arguments[0], first.Arguments[0])))
            {
                choices[group.Key] = first;
            }
        }

        return choices;
    }

    /// <summary>赋给局部的一次选择，两臂都是方法用法。</summary>
    private static bool IsSelectedMethod(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, var whenFalse], Name: var name }
        && SemanticSubstitution.IsSelect(name)
        && IsMethodUsage(whenTrue)
        && IsMethodUsage(whenFalse);

    /// <summary>委托的目标在各赋值处与构造处是同一个值：this / 没被改写过的形参，或常量（静态方法的空目标）。</summary>
    private static bool IsStableTarget(SemanticExpression target, IReadOnlySet<int> reassigned) =>
        target switch
        {
            SemanticExpression.Parameter parameter => !reassigned.Contains(parameter.Index),
            SemanticExpression.Constant => true,
            _ => false
        };

    /// <summary><c>new D(t, c ? M1 : M2)</c>：两臂都是方法用法（目标求一次：选择只走一臂）。</summary>
    private static bool IsSelectedDelegate(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject
        {
            Arguments: [_, SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, var whenFalse] } select],
            Members.IsDefault: true
        }
        && SemanticSubstitution.IsSelect(select.Name)
        && IsMethodUsage(whenTrue)
        && IsMethodUsage(whenFalse);

    private static SemanticExpression SplitSelect(SemanticExpression.NewObject creation)
    {
        var select = (SemanticExpression.RuntimeIntrinsic)creation.Arguments[1];
        return select with
        {
            Arguments =
            [
                select.Arguments[0],
                creation with { Arguments = [creation.Arguments[0], select.Arguments[1]] },
                creation with { Arguments = [creation.Arguments[0], select.Arguments[2]] }
            ],
            Type = creation.Type
        };
    }

    private static bool IsMethodUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsPlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 };

    private static IEnumerable<SemanticStatement.Assign> Assignments(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } => [assign],
            StructuredStatement.Block block => block.Statements.SelectMany(Assignments),
            StructuredStatement.For loop => [loop.Initializer, loop.Iterator, .. Assignments(loop.Body)],
            _ => Children(statement).SelectMany(Assignments)
        };

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement)
    {
        var children = new List<StructuredStatement>();
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            children.Add(child);
            return child;
        });
        return children;
    }

    private static StructuredStatement.Block MapAssignments(StructuredStatement.Block block, Func<SemanticStatement.Assign, SemanticStatement.Assign> map) =>
        StructuredStatementFactory.Block([.. block.Statements.Select(statement => statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic => semantic with { Statement = map(assign) },
            StructuredStatement.For loop => loop with { Initializer = map(loop.Initializer), Iterator = map(loop.Iterator), Body = MapAssignments(loop.Body, map) },
            _ => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => MapAssignments(child, map))
        })]);
}
