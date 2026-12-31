using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// switch 的 default 节开头又按选择子与一个常量比了一次：clang 把稀疏 switch 拆成跳转表加比较，表外的值留到 default 里逐个比
/// （sa RagdollBuilder 内联的 Vector3 下标 <c>case 0: … case 2: … default: if (i != 1) throw …; 其余</c>，
/// g3 GameObjectVisibility.Reset 的 <c>default: if (filter != LevelTNT) return; 其余</c>）。
/// <c>if (x != c) { D } 其余</c> 里 D 不会落到下一句（return / throw / break 出 switch / continue / goto）时，「其余」只在 x == c 时执行：
/// 就是 <c>case c: 其余</c>、<c>default: D</c>。一般地，x == c 那一侧（!= 的 else、== 的 then）成为 case 体，另一侧成为 default 体；
/// if 后面还有语句时，它们接到能落下去的那一侧后面；两侧都能落下去时只抄短尾巴（几句简单语句）进两侧，长的不拆。
/// c 必须是常量、不在已有标签里；选择子要能重读（纯的读，比较里那次与 switch 那次是同一个值）；default 里有标签的不动（别处的 goto 还要跳进来）。
/// 反复做到 default 开头不再比选择子（HindiFixer 的三层 <c>!=</c> 链）。只看 AST 与 C# 语义，跟脚本、Unity 版本无关。
/// </summary>
public sealed class StructuredDefaultCaseSplitPass : IStructuredResugaringPass
{
    /// <summary>一个 switch 最多拆出的 case 数：每拆一个重看一次 default 开头。</summary>
    private const int MaxSplits = 64;

    /// <summary>两侧都能落到 if 后面的语句时，最多抄几句简单语句进两侧（再长就留着不拆）。</summary>
    private const int MaxCopiedTail = 4;

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block) =>
        block with { Statements = [.. block.Statements.Select(Statement)] };

    private static StructuredStatement Statement(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then),
                Else = conditional.Else is { } otherwise ? Block(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
            StructuredStatement.Try guarded => guarded.MapBlocks(Block),
            StructuredStatement.Switch selection => Split(selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                Default = Block(selection.Default)
            }),
            _ => statement
        };

    private static StructuredStatement.Switch Split(StructuredStatement.Switch selection)
    {
        // default 与别的标签同节时 default 不单独成节；选择子不纯时 default 里那次比较是另一次求值；
        // switch 内部含 goto case / goto default 时拆出 case 会改变跳转目标。
        if (selection.Cases.Any(item => item.IncludesDefault)
            || !FlowEquivalence.IsPure(selection.Selector)
            || StructuredBlocks.Children(selection).Any(child => child.Statements.Any(ContainsOwnGotoCase)))
        {
            return selection;
        }

        for (var split = 0; split < MaxSplits && Peel(selection) is { } next; split++)
        {
            selection = next;
        }

        return selection;
    }

    private static bool ContainsOwnGotoCase(StructuredStatement statement) =>
        statement is StructuredStatement.GotoCase
        || statement is not StructuredStatement.Switch
            && StructuredBlocks.Children(statement).Any(child => child.Statements.Any(ContainsOwnGotoCase));

    private static StructuredStatement.Switch? Peel(StructuredStatement.Switch selection)
    {
        var statements = selection.Default.Statements;
        if (statements.Length == 0
            || statements[0] is not StructuredStatement.If { Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test } conditional
            || Tested(test, selection.Selector) is not { } match
            || !SemanticConstants.TryInt64(match, out var value)
            || selection.Cases.SelectMany(item => item.Matches).Any(label => SemanticConstants.TryInt64(label, out var taken) && taken == value)
            || StructuredLabels.ContainsLabel(selection.Default))
        {
            return null;
        }

        var empty = StructuredStatementFactory.Block([]);
        var (equal, other) = test.Operator == "=="
            ? (conditional.Then, conditional.Else ?? empty)
            : (conditional.Else ?? empty, conditional.Then);
        var tail = statements[1..];
        StructuredStatement.Block matched;
        StructuredStatement.Block fallback;
        if (tail.Length == 0)
        {
            (matched, fallback) = (equal, other);
        }
        else if (!StructuredContinuation.CanCompleteNormally(other))
        {
            (matched, fallback) = (StructuredStatementFactory.Block([.. equal.Statements, .. tail]), other);
        }
        else if (!StructuredContinuation.CanCompleteNormally(equal))
        {
            (matched, fallback) = (equal, StructuredStatementFactory.Block([.. other.Statements, .. tail]));
        }
        else if (tail.Length <= MaxCopiedTail && tail.All(statement => statement is StructuredStatement.Semantic or StructuredStatement.Break or StructuredStatement.Continue))
        {
            // 两侧都落到同一段短尾巴（HindiFixer 的 `character2 = array[num]; flag3 = true; break;`）：各抄一份，每条路照样只执行一次。
            (matched, fallback) = (StructuredStatementFactory.Block([.. equal.Statements, .. tail]), StructuredStatementFactory.Block([.. other.Statements, .. tail]));
        }
        else
        {
            return null;
        }

        return selection with
        {
            Cases = [.. selection.Cases, new StructuredStatement.SwitchCase(match, Terminated(matched), conditional.Evidence)],
            Default = Terminated(fallback)
        };
    }

    /// <summary>比较的一侧是选择子、另一侧是常量时的那个常量。</summary>
    private static SemanticExpression? Tested(SemanticExpression.Binary test, SemanticExpression selector) =>
        StructuredEquality.Same(test.Left, selector) && SemanticConstants.TryInt64(test.Right, out _) ? test.Right
        : StructuredEquality.Same(test.Right, selector) && SemanticConstants.TryInt64(test.Left, out _) ? test.Left
        : null;

    /// <summary>
    /// switch 节不能落到下一节：体能落下去时末尾补 break（原来那个 if 之后的语句里本就有，挪过来的一侧可能没有）。
    /// 空体也补：空的 case 节在 C# 里和下一节的标签叠成同一节（<c>case c: default:</c>），x == c 就会执行 default。
    /// </summary>
    private static StructuredStatement.Block Terminated(StructuredStatement.Block body) =>
        StructuredContinuation.CanCompleteNormally(body)
            ? StructuredStatementFactory.Block([.. body.Statements, new StructuredStatement.Break(body.Evidence)])
            : body;
}
