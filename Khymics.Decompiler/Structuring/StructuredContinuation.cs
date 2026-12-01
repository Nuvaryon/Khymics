using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 看「下一句」时跳过发射层本来就不会写出来的语句。
/// 归约器留下的合成 noreturn 终结符夹在 switch 和汇合标签之间，
/// 不跳过的话相邻判断会失效，跟 Unity / metadata 版本无关。
/// </summary>
internal static class StructuredContinuation
{
    public static bool IsInvisible(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic semantic
        && (SyntheticNoreturn.IsTerminator(semantic.Statement)
            || SemanticAbi.IsPlaceholderStatement(semantic.Statement));

    /// <summary>这条语句走完之后一定已经转移走了，不会落到同一块里的下一句。</summary>
    public static bool AlwaysTransfers(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Break
                or StructuredStatement.Continue => true,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Block inner => EndsWithTransfer(inner),
            StructuredStatement.Try guarded => TryAlwaysTransfers(guarded),
            StructuredStatement.If { Else: { } otherwise } conditional =>
                EndsWithTransfer(conditional.Then) && EndsWithTransfer(otherwise),
            _ => false
        };

    private static bool TryAlwaysTransfers(StructuredStatement.Try guarded)
    {
        if (guarded.EffectiveFinally is { } fin && EndsWithTransfer(fin))
        {
            return true;
        }

        if (!EndsWithTransfer(guarded.Body))
        {
            return false;
        }

        return guarded.AllCatches().All(clause => EndsWithTransfer(clause.Body));
    }

    public static bool EndsWithTransfer(StructuredStatement.Block block)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (IsInvisible(block.Statements[index]))
            {
                continue;
            }

            return AlwaysTransfers(block.Statements[index]);
        }

        return false;
    }

    public static int NextVisible(IReadOnlyList<StructuredStatement> statements, int index)
    {
        var next = index + 1;
        while (next < statements.Count && IsInvisible(statements[next]))
        {
            next++;
        }

        return next;
    }

    public static int PreviousVisible(IReadOnlyList<StructuredStatement> statements, int index)
    {
        var previous = index - 1;
        while (previous >= 0 && IsInvisible(statements[previous]))
        {
            previous--;
        }

        return previous;
    }

    /// <summary>
    /// 语句能不能正常落到同一块里的下一句（C# 规范的「终点可达」；保守，拿不准就说能——只用来证明「不能」）。
    /// return / throw / goto / break / continue 不能；块看最后一句可见的语句；if 两臂都不能才不能；switch 有 default、
    /// 每一臂都落不出、也没有跳出它的 break 才不能；条件恒真的 while / do / for 体里没有跳出它的 break 才不能
    /// （只经 return / goto 离开的死循环：bdg BattleUtil.ParseExtra 循环后的标签体曾被当成「上一句会落进来」留在原处，成了死代码）；
    /// try / catch 两边都不能才不能，try / finally 有一边不能就不能；using 看体。
    /// </summary>
    public static bool CanCompleteNormally(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Break or StructuredStatement.Continue => false,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => false,
            StructuredStatement.Block block => PreviousVisible(block.Statements, block.Statements.Length) is not (>= 0 and var last)
                || CanCompleteNormally(block.Statements[last]),
            StructuredStatement.If conditional => conditional.Else is null
                || CanCompleteNormally(conditional.Then)
                || CanCompleteNormally(conditional.Else),
            StructuredStatement.Switch selection =>
                (selection.Default.Statements.IsEmpty && !selection.Cases.Any(item => item.IncludesDefault))
                || selection.Cases.Any(item => CanCompleteNormally(item.Body) || BreaksOut(item.Body))
                || (!selection.Default.Statements.IsEmpty
                    && (CanCompleteNormally(selection.Default) || BreaksOut(selection.Default))),
            StructuredStatement.While loop => !IsTrue(loop.Condition) || BreaksOut(loop.Body),
            StructuredStatement.DoWhile loop => !IsTrue(loop.Condition) || BreaksOut(loop.Body),
            StructuredStatement.For loop => !IsTrue(loop.Condition) || BreaksOut(loop.Body),
            StructuredStatement.Try guarded =>
                (guarded.EffectiveFinally is not { } fin || CanCompleteNormally(fin))
                && (CanCompleteNormally(guarded.Body) || guarded.AllCatches().Any(clause => CanCompleteNormally(clause.Body))),
            StructuredStatement.Using scope => CanCompleteNormally(scope.Body),
            _ => true
        };

    private static bool IsTrue(SemanticExpression condition) =>
        condition is SemanticExpression.Constant { Value: true };

    /// <summary>有没有跳出外围这个 switch / 循环的 break（嵌套的循环 / switch 里的 break 归它们自己；using / try 体里的照算）。</summary>
    private static bool BreaksOut(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => true,
            StructuredStatement.Block block => block.Statements.Any(BreaksOut),
            StructuredStatement.If conditional => BreaksOut(conditional.Then)
                || conditional.Else is { } otherwise && BreaksOut(otherwise),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(BreaksOut),
            StructuredStatement.Using scope => BreaksOut(scope.Body),
            _ => false
        };
}
