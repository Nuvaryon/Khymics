using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 跨调用溢出 v 寄存器，clang 一律按 q 写读（<c>str q0, [sp]</c> … <c>ldr q1, [sp]</c>），不管里面活着几条 lane。帧变量恢复按别的写和用法把这一格定成了 float，
/// 剩下的 <c>store.compound(v, t, 0)</c> / <c>load.compound(t, 0)</c> 就是「宽写、宽读一个 float 局部」（BrickModel.AddMonster 里 z 的溢出：一条路写的是 y、z 两条 lane 的向量）。
/// 读回来的值只按首 lane 用（没有 lane 1 以上的读，也没有整颗再写出去）时，这一格里活着的就是首 lane：写是 <c>t = 第 0 条 lane</c>，读就是 <c>t</c>。
/// </summary>
public static class ScalarSlotWideSpillFolding
{
    private const string LaneRead = "load.compound_part";

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var reads = new Dictionary<int, int>();
        var slots = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store && SlotOf(store) is { } written)
            {
                slots.Add(written.Id);
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && WideReadSlot(value) is { } read)
            {
                reads[target.Id] = read.Id;
            }
        }

        if (slots.Count == 0)
        {
            return method;
        }

        // 读回来的值还要别的 lane、或整颗写走：这一格不只活着首 lane。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local lanes, var index] }
                    && reads.TryGetValue(lanes.Id, out var fromLane)
                    && !(SemanticConstants.TryInt64(index, out var lane) && lane == 0))
                {
                    slots.Remove(fromLane);
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [var nested, var nestedIndex] }
                    && WideReadSlot(nested) is { } inline
                    && !(SemanticConstants.TryInt64(nestedIndex, out var inlineLane) && inlineLane == 0))
                {
                    slots.Remove(inline.Id);
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown", AccessWidth: > 4 } wide)
            {
                foreach (var moved in wide.Arguments.OfType<SemanticExpression.Local>())
                {
                    if (reads.TryGetValue(moved.Id, out var from) && SlotOf(wide) is null)
                    {
                        slots.Remove(from);
                    }
                }
            }
        }

        if (slots.Count == 0)
        {
            return method;
        }

        var loads = SemanticExpressionMap.Map(method, expression =>
            WideReadSlot(expression) is { } slot && slots.Contains(slot.Id) ? slot : expression);
        var blocks = loads.Blocks.Select(block =>
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is SemanticStatement.StoreIntrinsic { Arguments: [var value, ..] } store
                    && SlotOf(store) is { } slot
                    && slots.Contains(slot.Id))
                {
                    statements = statements.SetItem(index, new SemanticStatement.Assign(slot, FirstLane(value, slot), store.Evidence));
                }
            }

            return block with { Statements = statements };
        });
        return AccessPathFolding.WithBlocks(loads, blocks);
    }

    private static SemanticExpression FirstLane(SemanticExpression value, SemanticExpression.Local slot) =>
        value.Type is TypeConstraint.Float { Width: 32 }
            ? value
            : new SemanticExpression.RuntimeIntrinsic(
                LaneRead,
                [value, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence), value.Evidence)],
                slot.Type,
                value.Evidence);

    /// <summary><c>store.compound(v, t, 0)</c>，t 是 float 局部，这条写比 float 宽。</summary>
    private static SemanticExpression.Local? SlotOf(SemanticStatement.StoreIntrinsic store) =>
        store is
        {
            Name: "store.compound",
            AccessWidth: > 4,
            Arguments: [_, SemanticExpression.Local { Type: TypeConstraint.Float { Width: 32 } } slot, var offset]
        }
        && SemanticConstants.TryInt64(offset, out var at)
        && at == 0
            ? slot
            : null;

    /// <summary><c>load.compound(t, 0)</c>，t 是 float 局部。</summary>
    private static SemanticExpression.Local? WideReadSlot(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound",
            Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: 32 } } slot, var offset]
        }
        && SemanticConstants.TryInt64(offset, out var at)
        && at == 0
            ? slot
            : null;
}
