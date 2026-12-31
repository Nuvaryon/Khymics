using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环体要用计数器的旧值时，clang 提前把下一值算进另一个寄存器：<c>i = 0; t = 0; while (t &lt; n) { B(i); t = i + 1; C(i); i = t; }</c>。
/// 进循环和每圈回到头上时 t 都等于 i（初值相同，圈尾 <c>i = t</c>），循环条件读 t 就是读 i；t 只是这一圈里下一值的别名，源码只有一个计数器：
/// <c>for (i = 0; i &lt; n; i++) { B(i); C(i); }</c>。
/// t 只在 <c>t = i + d</c> 写，i 只在 <c>i = t</c> 写，两句都在循环体顶层，循环后不读 t，体里没有 continue 跳过步进。判据只看数据流。
/// </summary>
public sealed class StructuredNextValueWhilePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, StructuredExpressionWalk.CountLocals(body));
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlyDictionary<int, int> mentions)
    {
        var statements = block.Statements.Select(statement => Nested(statement, mentions)).ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.While loop && Split(statements, index, loop, mentions) is { } rewritten)
            {
                statements = rewritten;
                index--;
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static List<StructuredStatement>? Split(List<StructuredStatement> statements, int index, StructuredStatement.While loop, IReadOnlyDictionary<int, int> mentions)
    {
        var items = loop.Body.Statements;
        for (var back = items.Length - 1; back > 0; back--)
        {
            if (items[back] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: SemanticExpression.Local next } copyBack } tail
                || counter.Id == next.Id)
            {
                continue;
            }

            // t = i + d，只此一处写 t；i 只在圈尾写。
            var step = -1;
            long delta = 0;
            for (var at = 0; at < back && step < 0; at++)
            {
                if (items[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local written, Value: var value } }
                    && written.Id == next.Id
                    && Offset(value, counter.Id) is { } offset)
                {
                    step = at;
                    delta = offset;
                }
            }

            if (step < 0
                || counter.Type is TypeConstraint.ManagedByRef
                || next.Type is TypeConstraint.ManagedByRef
                || !SameCounterType(counter.Type, next.Type)
                || StructuredLabels.ContainsJumpOrLabel(loop)
                || StructuredExpressionWalk.All(loop).OfType<SemanticExpression.Lambda>().Any(lambda =>
                    (lambda.StructuredBody is { } structured
                        ? StructuredExpressionWalk.All(structured)
                        : lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All))
                    .OfType<SemanticExpression.Local>()
                    .Any(loc => loc.Id == next.Id || loc.Id == counter.Id))
                || items.Where((_, position) => position != step).Any(item => StructuredLocalWrites.Writes(item, next.Id))
                || items.Where((_, position) => position != back).Any(item => StructuredLocalWrites.Writes(item, counter.Id))
                || !SemanticExpressionWalk.All(loop.Condition).Any(node => node is SemanticExpression.Local { Id: var id } && id == next.Id)
                || items.Any(HasContinue)
                || InitialValue(statements, index, next.Id) is not var (nextStart, nextValue)
                || InitialValue(statements, index, counter.Id) is not var (_, counterValue)
                || !StructuredEquality.Same(nextValue, counterValue))
            {
                continue;
            }

            // 除了条件、这两句和初值，t 只在循环体里被读（那句之前就是 i，这两句之间是 i + d）；循环后没人读。圈尾那句之后不再有读。
            var inside = items.Where((_, position) => position != step && position != back).Sum(item => StructuredExpressionWalk.All(item).Count(node => node is SemanticExpression.Local { Id: var id } && id == next.Id));
            var inCondition = SemanticExpressionWalk.All(loop.Condition).Count(node => node is SemanticExpression.Local { Id: var id } && id == next.Id);
            if (mentions.GetValueOrDefault(next.Id) != inside + inCondition + 3
                || items.Skip(back + 1).Any(item => StructuredLiveness.Mentions(item, next.Id)))
            {
                continue;
            }

            var evidence = copyBack.Evidence;
            SemanticExpression Advanced() => new SemanticExpression.Binary("+", counter, new SemanticExpression.Constant(delta, counter.Type, evidence), counter.Type, evidence);
            var body = new List<StructuredStatement>(items.Length);
            for (var position = 0; position < items.Length; position++)
            {
                if (position == step)
                {
                    continue;
                }

                body.Add(position == back
                    ? tail with { Statement = copyBack with { Value = Advanced() } }
                    : StructuredExpressionMap.MapEvaluated(
                        StructuredStatementFactory.Block([items[position]]),
                        node => node is SemanticExpression.Local { Id: var id } && id == next.Id ? (position > step ? Advanced() : counter) : node).Statements[0]);
            }

            var result = new List<StructuredStatement>(statements);
            result[index] = loop with
            {
                Condition = SemanticExpressionMap.MapEvaluated(loop.Condition, node => node is SemanticExpression.Local { Id: var id } && id == next.Id ? counter : node),
                Body = loop.Body with { Statements = [.. body] }
            };
            result.RemoveAt(nextStart);
            return result;
        }

        return null;
    }

    private static bool SameCounterType(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer a, TypeConstraint.Integer b) =>
                a.Width == b.Width && a.Signedness == b.Signedness && a.IsCharacter == b.IsCharacter,
            _ => left == right
        };

    /// <summary>循环前同一块里最近一次写这个局部（之间可以夹别的语句，只要不写它且无标签）：下标和值（常数，或不在循环里写的局部）。</summary>
    private static (int Index, SemanticExpression Value)? InitialValue(List<StructuredStatement> statements, int index, int local)
    {
        for (var at = index - 1; at >= 0; at--)
        {
            if (StructuredLabels.ContainsLabel(statements[at]))
            {
                return null;
            }

            if (statements[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } } && target.Id == local)
            {
                return value is SemanticExpression.Constant ? (at, value) : null;
            }

            if (StructuredLocalWrites.Writes(statements[at], local))
            {
                return null;
            }
        }

        return null;
    }

    private static long? Offset(SemanticExpression value, int counter) =>
        value is SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
        && (left, right) switch
        {
            (SemanticExpression.Local { Id: var id }, _) when id == counter => right,
            (_, SemanticExpression.Local { Id: var id }) when id == counter => left,
            _ => null
        } is { } other
        && SemanticConstants.TryInt64(other, out var delta)
            ? delta
            : null;

    private static bool HasContinue(StructuredStatement statement) =>
        statement is StructuredStatement.Continue
        || statement is not (StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach)
            && StructuredBlocks.Children(statement).SelectMany(child => child.Statements).Any(HasContinue);

    private static StructuredStatement Nested(StructuredStatement statement, IReadOnlyDictionary<int, int> mentions) =>
        StructuredRewrite.MapBlocks(statement, child => Block(child, mentions));
}
