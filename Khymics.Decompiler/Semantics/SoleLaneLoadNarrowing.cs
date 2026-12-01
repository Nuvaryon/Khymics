using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record SoleLaneLoadNarrowingResult(SemanticMethod Method, int Narrowed);

/// <summary>
/// 成对读（<c>ldp</c>，降成 <c>v = load.compound(B, d)</c> 加按 lane 取的 <c>load.compound_part(v, k)</c>）只用到其中一条 lane 时，
/// 就是一次 <c>B + d + k·w</c> 处的 w 字节读（w 是指令给出的 lane 宽）。尾声常把恢复 x30 和一次真正的读并成一条：
/// <c>ldp x30, x0, [sp, #0x10]</c> 的 x0 是 sp+0x18 那颗 out 实参槽；x30 那一路是 ABI 的账，早早删掉之后只剩 lane 1，
/// 帧槽恢复按「两路都是指针槽」认成对读，这一路就留成 <c>load.unknown(num, 24)</c>。换成普通的窄读，帧上的前递和槽恢复照常认它。
/// 另一路的读没有副作用，去掉它不改语义；只认赋值一次、每次使用都是同一条 lane 的那种。
/// </summary>
public static class SoleLaneLoadNarrowing
{
    public static SoleLaneLoadNarrowingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = new Dictionary<int, int>();
        var occurrences = new Dictionary<int, int>();
        var lanes = new Dictionary<int, List<SemanticExpression.RuntimeIntrinsic>>();
        var compounds = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                assignments[target.Id] = assignments.GetValueOrDefault(target.Id) + 1;
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } compound)
                {
                    compounds[target.Id] = compound;
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local
                    && !(statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } && ReferenceEquals(assigned, local)))
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local whole, _]
                    } lane)
                {
                    if (!lanes.TryGetValue(whole.Id, out var list))
                    {
                        lanes[whole.Id] = list = [];
                    }

                    list.Add(lane);
                }
            }
        }

        // 每颗候选：它那唯一的一条 lane（序号、宽度、类型）。
        var narrowed = new Dictionary<int, (SemanticExpression Read, TypeConstraint Type)>();
        foreach (var (local, compound) in compounds)
        {
            // 只剥第 0 路之后的 lane：第 0 路按「首个寄存器代表整颗值」可能装着 9–16 字节的整颗结构体（`ldp x8, x1, [x0, #0x18]; mov x0, x8; ret`
            // 整颗返回 x0:x1），另一路在 IR 里没有读者，却是这颗值的后半。尾声并进来的读（`ldp x30, x0`）用的都是第 1 路。
            if (assignments.GetValueOrDefault(local) != 1
                || !lanes.TryGetValue(local, out var used)
                || used.Count != occurrences.GetValueOrDefault(local)
                || Lane(used[0]) is not { Index: > 0 } first
                || used.Any(lane => Lane(lane) != first)
                || SemanticExpressionWalk.All(compound).Any(item => item is SemanticExpression.Local { Id: var id } && id == local)
                || Narrow(compound, first.Index, first.Width, used[0].Type) is not { } read)
            {
                continue;
            }

            narrowed[local] = (read, used[0].Type);
        }

        var count = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local whole, _]
                } when narrowed.TryGetValue(whole.Id, out var replaced):
                    count++;
                    return whole with { Type = replaced.Type };
                default:
                    return expression;
            }
        });
        if (count == 0)
        {
            return new SoleLaneLoadNarrowingResult(method, 0);
        }

        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        foreach (var block in result.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(statement =>
                    statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && narrowed.TryGetValue(target.Id, out var replaced)
                        ? assign with { Target = target with { Type = replaced.Type }, Value = replaced.Read }
                        : statement)],
                block.ExceptionSuccessors));
        }

        rebuilt.EntryBlockId = result.EntryBlockId;
        foreach (var diagnostic in result.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return new SoleLaneLoadNarrowingResult(rebuilt, count);
    }

    private static (long Index, int Width)? Lane(SemanticExpression.RuntimeIntrinsic lane) =>
        lane.Arguments is [_, var position]
        && SemanticConstants.TryInt64(position, out var index)
        && index >= 0
        && lane.AccessWidth > 0
            ? (index, lane.AccessWidth)
            : null;

    /// <summary><c>load.compound(B[, d])</c> 的第 <paramref name="index"/> 条 lane 换成 <c>load.unknown(B, d + index·width)</c>。</summary>
    private static SemanticExpression? Narrow(SemanticExpression.RuntimeIntrinsic compound, long index, int width, TypeConstraint type)
    {
        if (compound.Arguments.Length is < 1 or > 2
            || compound.AccessWidth > 0 && (index + 1) * width > compound.AccessWidth)
        {
            return null;
        }

        var displacement = 0L;
        if (compound.Arguments.Length == 2 && !SemanticConstants.TryInt64(compound.Arguments[1], out displacement))
        {
            return null;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [compound.Arguments[0], new SemanticExpression.Constant(displacement + index * width, new TypeConstraint.Integer(64, Signedness.Unknown, compound.Evidence), compound.Evidence)],
            type,
            compound.Evidence)
        {
            AccessWidth = width
        };
    }
}
