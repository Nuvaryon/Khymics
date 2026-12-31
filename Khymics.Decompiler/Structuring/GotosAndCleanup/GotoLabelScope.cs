using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// C# 的标签作用域：<c>goto</c> 只能跳到它所在块或外层块里的标签（CS0159），也不能跳出
/// <c>finally</c>（CS0157）。归约和 resugaring 在 CFG 上都讲得通的树，写成 C# 可能违反这条规则。
///
/// <see cref="CountViolations"/> 按发射时的花括号核对；<see cref="Repair"/> 把标签连同它后面的
/// 语句提到外层，直到所有 goto 都看得见它。只跨 if 臂和普通块：循环体、switch 段、try / catch /
/// finally、foreach / using 的边界不跨——跨了会改变 break / continue 的目标，或造成多入口循环。
/// 判据只看树形，与 Unity 版本、类型名无关。
/// </summary>
internal static class GotoLabelScope
{
    private const int MaximumRepairSteps = 256;

    public static bool HasGoto(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.Block block => block.Statements.Any(HasGoto),
            _ => StructuredBlocks.Children(statement).Any(HasGoto)
        };

    /// <summary>作用域外的 goto 条数。switch 各段按各自的块算（比 C# 保守）。</summary>
    public static int CountViolations(StructuredStatement.Block body) =>
        Violations(body).Values.Sum();

    /// <summary>
    /// 把作用域外 goto 的目标标签逐层外提。每次只提一个标签，提完总违规数必须下降，
    /// 否则撤回这一次。提不动的标签原样保留，调用方再按违规数决定取舍。
    /// </summary>
    public static StructuredStatement.Block Repair(StructuredStatement.Block body)
    {
        var current = body;
        var total = CountViolations(current);
        if (total == 0 || HasDuplicateLabels(current))
        {
            return body;
        }

        var used = LabelNames(current);
        var steps = 0;
        while (total > 0 && steps < MaximumRepairSteps)
        {
            var progressed = false;
            foreach (var label in Violations(current).Keys.Order(StringComparer.Ordinal))
            {
                var candidate = current;
                while (steps < MaximumRepairSteps
                       && Violations(candidate).ContainsKey(label)
                       && HoistStep(candidate, label, used, isRoot: true) is { } next)
                {
                    candidate = next;
                    steps++;
                }

                var remaining = CountViolations(candidate);
                if (!ReferenceEquals(candidate, current) && remaining < total)
                {
                    current = candidate;
                    total = remaining;
                    progressed = true;
                    break;
                }
            }

            if (!progressed)
            {
                break;
            }
        }

        return current;
    }

    private static Dictionary<string, int> Violations(StructuredStatement.Block body)
    {
        var found = new Dictionary<string, int>(StringComparer.Ordinal);
        Visit(body, [], found);
        return found;
    }

    private static void Visit(
        StructuredStatement statement,
        ImmutableHashSet<string> visible,
        Dictionary<string, int> found)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                var inner = visible.Union(block.Statements
                    .OfType<StructuredStatement.Label>()
                    .Select(label => label.Name));
                foreach (var child in block.Statements)
                {
                    Visit(child, inner, found);
                }

                break;
            case StructuredStatement.Goto jump when !visible.Contains(jump.TargetLabel):
                found[jump.TargetLabel] = found.GetValueOrDefault(jump.TargetLabel) + 1;
                break;
            case StructuredStatement.Try guarded:
                Visit(guarded.Body, visible, found);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        Visit(clause.Body, visible, found);
                    }
                }
                else if (!guarded.IsFinally)
                {
                    Visit(guarded.Handler, visible, found);
                }

                // 控制不能离开 finally（CS0157）：finally 体内的 goto 只看得见 finally 自己的标签。
                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    Visit(finallyBlock, [], found);
                }

                break;
            default:
                foreach (var child in StructuredBlocks.Children(statement))
                {
                    Visit(child, visible, found);
                }

                break;
        }
    }

    /// <summary>语句直属的块；普通块就是它自己。</summary>
    private static IEnumerable<StructuredStatement.Block> Nested(StructuredStatement.Block block) =>
        block.Statements.SelectMany(StructuredBlocks.Children);

    private static bool HasDuplicateLabels(StructuredStatement.Block body)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var pending = new Stack<StructuredStatement.Block>();
        pending.Push(body);
        while (pending.Count > 0)
        {
            var block = pending.Pop();
            foreach (var statement in block.Statements)
            {
                if (statement is StructuredStatement.Label label && !seen.Add(label.Name))
                {
                    return true;
                }
            }

            foreach (var child in Nested(block))
            {
                pending.Push(child);
            }
        }

        return false;
    }

    private static HashSet<string> LabelNames(StructuredStatement.Block body)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        var pending = new Stack<StructuredStatement.Block>();
        pending.Push(body);
        while (pending.Count > 0)
        {
            var block = pending.Pop();
            foreach (var statement in block.Statements.OfType<StructuredStatement.Label>())
            {
                names.Add(statement.Name);
            }

            foreach (var child in Nested(block))
            {
                pending.Push(child);
            }
        }

        return names;
    }

    private static int DirectIndex(StructuredStatement.Block block, string label)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is StructuredStatement.Label item && item.Name == label)
            {
                return index;
            }
        }

        return -1;
    }

    private static bool Contains(StructuredStatement.Block block, string label) =>
        DirectIndex(block, label) >= 0 || Nested(block).Any(child => Contains(child, label));

    /// <summary>
    /// 标签往外提一层。<paramref name="parent"/> 里第 j 句是 if / 普通块、它的某个直属块 B 里
    /// 直接放着标签 L 时，把 B 中从 L 起的后缀挪到第 j 句之后：
    /// B 的前缀落空时照样经块尾落进 L；后缀落空时照样接第 j+1 句。
    /// if 的另一臂（含没写出的空 else）若会正常走完，原本接第 j+1 句，现在会掉进 L，
    /// 给它补一条跳过后缀的 goto 和紧接后缀的新标签。
    /// 标签在循环体、switch 段、try / finally、foreach / using 里时不提。
    /// 返回 null 表示 L 不在这棵树里、已在最外层或不能再提。
    /// </summary>
    private static StructuredStatement.Block? HoistStep(
        StructuredStatement.Block parent,
        string label,
        HashSet<string> used,
        bool isRoot)
    {
        if (isRoot && DirectIndex(parent, label) >= 0)
        {
            return null;
        }

        var statements = parent.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            var statement = statements[index];
            switch (statement)
            {
                case StructuredStatement.Block nested when DirectIndex(nested, label) is var at and >= 0:
                    return Splice(
                        parent,
                        index,
                        at == 0 ? null : StructuredStatementFactory.Block(nested.Statements.Take(at)),
                        nested.Statements.Skip(at),
                        skip: null);
                case StructuredStatement.If conditional
                    when DirectIndex(conditional.Then, label) is var at and >= 0:
                    return HoistOutOfArm(parent, index, conditional, conditional.Then, at, inThen: true, used);
                case StructuredStatement.If { Else: { } otherwise } conditional
                    when DirectIndex(otherwise, label) is var at and >= 0:
                    return HoistOutOfArm(parent, index, conditional, otherwise, at, inThen: false, used);
            }

            var children = StructuredBlocks.Children(statement).ToArray();
            if (statement is StructuredStatement.Block or StructuredStatement.If)
            {
                foreach (var child in children)
                {
                    if (!Contains(child, label))
                    {
                        continue;
                    }

                    if (HoistStep(child, label, used, isRoot: false) is not { } rewritten)
                    {
                        return null;
                    }

                    return ReplaceStatement(parent, index, ReplaceChild(statement, child, rewritten));
                }
            }
            else if (children.Any(child => Contains(child, label)))
            {
                // 循环体、switch 段、try、foreach / using 的边界不跨；在它们内部提也帮不了外面的 goto。
                return null;
            }
        }

        return null;
    }

    private static StructuredStatement.Block HoistOutOfArm(
        StructuredStatement.Block parent,
        int index,
        StructuredStatement.If conditional,
        StructuredStatement.Block arm,
        int at,
        bool inThen,
        HashSet<string> used)
    {
        var prefix = StructuredStatementFactory.Block(arm.Statements.Take(at));
        var other = inThen ? conditional.Else : conditional.Then;
        string? skip = null;
        if (other is null || !EndsNeverCompleting(other, inSwitch: false))
        {
            skip = FreshLabel(used, ((StructuredStatement.Label)arm.Statements[at]).Name);
            var evidence = (other ?? arm).Evidence;
            other = StructuredStatementFactory.Block(
                (other?.Statements ?? [])
                    .Append(new StructuredStatement.Goto(skip, evidence)));
        }

        var rewritten = inThen
            ? conditional with { Then = prefix, Else = other }
            : conditional with { Then = other!, Else = prefix };
        return Splice(parent, index, rewritten, arm.Statements.Skip(at), skip);
    }

    /// <summary>
    /// 块的最后一句不会正常走完：goto / break / continue / return / throw，两臂都走不完的 if，
    /// 带 default、每段都走不完的 switch，两边都走不完的 try / catch。switch 段里的 break
    /// 是走完 switch，在段里不算。
    /// </summary>
    private static bool EndsNeverCompleting(StructuredStatement.Block block, bool inSwitch)
    {
        var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
        return last >= 0 && NeverCompletes(block.Statements[last], inSwitch);
    }

    private static bool NeverCompletes(StructuredStatement statement, bool inSwitch) =>
        statement switch
        {
            StructuredStatement.Break => !inSwitch,
            StructuredStatement.Goto or StructuredStatement.Continue => true,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Block block => EndsNeverCompleting(block, inSwitch),
            StructuredStatement.If { Else: { } otherwise } conditional =>
                EndsNeverCompleting(conditional.Then, inSwitch) && EndsNeverCompleting(otherwise, inSwitch),
            StructuredStatement.Switch selection =>
                (selection.Default.Statements.Length > 0
                    ? EndsNeverCompleting(selection.Default, inSwitch: true)
                    : selection.Cases.Any(item => item.IncludesDefault))
                && selection.Cases.All(item => EndsNeverCompleting(item.Body, inSwitch: true)),
            StructuredStatement.Try { IsFinally: false } guarded =>
                EndsNeverCompleting(guarded.Body, inSwitch) && EndsNeverCompleting(guarded.Handler, inSwitch),
            _ => false
        };

    private static StructuredStatement.Block Splice(
        StructuredStatement.Block parent,
        int index,
        StructuredStatement? replacement,
        IEnumerable<StructuredStatement> suffix,
        string? skip)
    {
        var output = new List<StructuredStatement>(parent.Statements.Length + 8);
        output.AddRange(parent.Statements.Take(index));
        if (replacement is not null)
        {
            output.Add(replacement);
        }

        output.AddRange(suffix);
        if (skip is not null)
        {
            output.Add(new StructuredStatement.Label(skip, parent.Evidence));
        }

        output.AddRange(parent.Statements.Skip(index + 1));
        return StructuredStatementFactory.Block(output);
    }

    private static string FreshLabel(HashSet<string> used, string basis)
    {
        for (var suffix = 1; ; suffix++)
        {
            var name = $"{basis}_{suffix}";
            if (used.Add(name))
            {
                return name;
            }
        }
    }

    private static StructuredStatement.Block ReplaceStatement(
        StructuredStatement.Block parent,
        int index,
        StructuredStatement replacement) =>
        parent with { Statements = parent.Statements.SetItem(index, replacement) };

    private static StructuredStatement ReplaceChild(
        StructuredStatement statement,
        StructuredStatement.Block child,
        StructuredStatement.Block rewritten) =>
        statement switch
        {
            StructuredStatement.Block => rewritten,
            StructuredStatement.If conditional when ReferenceEquals(conditional.Then, child) =>
                conditional with { Then = rewritten },
            StructuredStatement.If conditional => conditional with { Else = rewritten },
            _ => statement
        };
}
