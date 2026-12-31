using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 按语句顺序做数据流的 pass 要知道哪里是 goto 的落点。
///
/// 标签是别的路径的汇合点：从那里进来的路径没走过标签之前的语句。按「同一块里前面的语句」
/// 推出来的拷贝、改名，过了标签就不成立；块里留着 goto 的方法（退回显式控制流、抄尾巴额度用完）
/// 都会碰到。判据只看语句结构，跟 Unity / metadata 版本无关。
/// </summary>
internal static class StructuredLabels
{
    /// <summary>
    /// 块里每一句之后、所有「有段外 goto 进来」的落点处可能活着的局部之并；后面没有这样的落点时为空。
    /// 在第 i 句起改名的局部一直改到块尾，若落在这个集合里，从其中某个落点进来的路径会读到旧局部里的值。
    ///
    /// 「段外」指不在第 i 句之后这段语句里：goto 全在这段里的落点，进来的路径都走过第 i 句。
    /// 「活着」按块内直线保守求：从块尾往回，顶层整句给局部赋值（右边不读它）才算杀死，
    /// 其余任何提及都当读。改名只管到块尾，块尾之后各条路径用的都是旧局部，所以块尾处按死算。
    /// 过了落点先被整句覆盖的局部，旧值没人读，改名不影响。
    /// </summary>
    public static IReadOnlySet<int>?[] LiveAtLaterForeignLabels(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> gotos)
    {
        var statements = block.Statements;
        var result = new IReadOnlySet<int>?[statements.Length];
        var bearing = new List<(int Index, List<string> Labels)>();
        for (var index = 0; index < statements.Length; index++)
        {
            var labels = new List<string>();
            CollectLabels(statements[index], labels);
            if (labels.Count > 0)
            {
                bearing.Add((index, labels));
            }
        }

        if (bearing.Count == 0)
        {
            return result;
        }

        // 各含落点语句处的活跃集合。
        var liveAt = new Dictionary<int, HashSet<int>>();
        var live = new HashSet<int>();
        for (var index = statements.Length - 1; index >= bearing[0].Index; index--)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                })
            {
                live.Remove(target.Id);
                foreach (var node in SemanticExpressionWalk.All(value))
                {
                    if (node is SemanticExpression.Local read)
                    {
                        live.Add(read.Id);
                    }
                }
            }
            else
            {
                CollectLocals(statement, live);
            }

            if (bearing.Exists(item => item.Index == index))
            {
                liveAt[index] = new HashSet<int>(live);
            }
        }

        // 后缀 statements[i+1..] 里的 goto 计数，i 从块尾往前推。
        var inside = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var index = statements.Length - 1; index >= 0; index--)
        {
            HashSet<int>? union = null;
            foreach (var (at, labels) in bearing)
            {
                if (at > index
                    && labels.Exists(label => inside.GetValueOrDefault(label) != gotos.GetValueOrDefault(label)))
                {
                    union ??= [];
                    union.UnionWith(liveAt[at]);
                }
            }

            result[index] = union;
            CountGotos(statements[index], inside);
        }

        return result;
    }

    /// <summary>
    /// 块里每一句之后那段语句（statements[i+1..]）里跳到段外标签的 goto 目标；没有时为空。
    /// 从第 i 句起改了名的局部，沿这些 goto 出去之后落点读的还是旧局部。
    /// </summary>
    public static IReadOnlySet<string>?[] OutgoingTargetsAfter(StructuredStatement.Block block)
    {
        var statements = block.Statements;
        var result = new IReadOnlySet<string>?[statements.Length];
        var targets = new Dictionary<string, int>(StringComparer.Ordinal);
        var defined = new List<string>();
        for (var index = statements.Length - 1; index >= 0; index--)
        {
            var outgoing = targets.Keys.Where(target => !defined.Contains(target)).ToHashSet(StringComparer.Ordinal);
            result[index] = outgoing.Count > 0 ? outgoing : null;
            CountGotos(statements[index], targets);
            CollectLabels(statements[index], defined);
        }

        return result;
    }

    /// <summary>语句里（任意深处）每个 goto 目标出现的次数，累加进 <paramref name="counts"/>。</summary>
    public static void CountGotos(StructuredStatement statement, Dictionary<string, int> counts)
    {
        var stack = new Stack<StructuredStatement>();
        stack.Push(statement);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is StructuredStatement.Goto jump)
            {
                counts[jump.TargetLabel] = counts.GetValueOrDefault(jump.TargetLabel) + 1;
                continue;
            }

            if (current is StructuredStatement.Label)
            {
                continue;
            }

            PushChildStatements(current, stack);
        }
    }

    /// <summary>语句里（任意深处）定义的标签名。</summary>
    public static void CollectLabels(StructuredStatement statement, List<string> labels)
    {
        var stack = new Stack<StructuredStatement>();
        stack.Push(statement);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is StructuredStatement.Label label)
            {
                labels.Add(label.Name);
                continue;
            }

            PushChildStatements(current, stack);
        }
    }

    /// <summary>语句里（任意深处）定义了标签：别的路径可能从那里跳进来。</summary>
    public static bool ContainsLabel(StructuredStatement statement)
    {
        var stack = new Stack<StructuredStatement>();
        stack.Push(statement);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is StructuredStatement.Label)
            {
                return true;
            }

            PushChildStatements(current, stack);
        }

        return false;
    }

    /// <summary>
    /// 语句里（任意深处）有 goto 或标签。按块内直线顺序推出来的“被覆盖前没人读”“写必先于读”，
    /// 越过这样的语句就不成立：goto 可以跳过中间的覆盖，标签可以让别的路径绕开前面的写。
    /// </summary>
    public static bool ContainsJumpOrLabel(StructuredStatement statement)
    {
        var stack = new Stack<StructuredStatement>();
        stack.Push(statement);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is StructuredStatement.Label or StructuredStatement.Goto)
            {
                return true;
            }

            PushChildStatements(current, stack);
        }

        return false;
    }

    private static void PushChildStatements(StructuredStatement statement, Stack<StructuredStatement> stack)
    {
        if (statement is StructuredStatement.Block block)
        {
            for (var i = block.Statements.Length - 1; i >= 0; i--)
            {
                stack.Push(block.Statements[i]);
            }

            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            for (var i = child.Statements.Length - 1; i >= 0; i--)
            {
                stack.Push(child.Statements[i]);
            }
        }
    }

    private static void CollectLocals(StructuredStatement statement, HashSet<int> locals)
    {
        foreach (var expression in StructuredExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local)
            {
                locals.Add(local.Id);
            }
        }
    }
}
