using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

internal static partial class FrameSlotPromotion
{
    /// <summary>
    /// 提升后的读换成局部；同宽写换成赋值；能按槽铺满的清零写拆成每槽一次清零。
    /// 别的语句只换其中的读，地址表达式不受影响（里面没有对帧槽的读）。
    /// </summary>
    private static IEnumerable<SemanticStatement> Rewrite(
        SemanticStatement statement,
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator,
        Dictionary<(int Base, long Offset), Slot> slots,
        Dictionary<(int Base, long Offset), SemanticExpression.Local> locals,
        IReadOnlyDictionary<int, PairToken> tokens,
        Dictionary<(int Token, long Lane), SemanticExpression.Local> lanes,
        Func<int, long, long, bool> dead,
        int[] count,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context)
    {
        var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
        {
            if (expression is SemanticExpression.Call call
                && (!call.ParameterTypes.IsDefaultOrEmpty || call.Method is not null))
            {
                var receiver = call.Receiver;
                var arguments = call.Arguments.ToBuilder();
                var changed = false;
                if (ReceiverSlot(call, bases, baseOffsets, evaluator) is { } self
                    && locals.TryGetValue((self.Base, self.Offset), out var promotedSelf))
                {
                    receiver = promotedSelf;
                    changed = true;
                }

                for (var index = 0; !call.ParameterTypes.IsDefaultOrEmpty && index < arguments.Count; index++)
                {
                    if (ByRefSlot(call, index, bases, baseOffsets, evaluator, lookup, context) is { } byRef
                        && locals.TryGetValue((byRef.Base, byRef.Offset), out var promoted))
                    {
                        arguments[index] = promoted;
                        changed = true;
                    }
                }

                if (changed)
                {
                    count[0]++;
                    return call with { Receiver = receiver, Arguments = arguments.ToImmutable() };
                }
            }

            var isPairTokenAssign = statement is SemanticStatement.Assign { Target: SemanticExpression.Local tokenTarget }
                && tokens.ContainsKey(tokenTarget.Id);
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                && !(load.Name == "load.compound" && isPairTokenAssign)
                && TryFrameRelative(AccessPathFolding.LoadAddress(load, evaluator, out _), bases, out var key, baseOffsets)
                && slots.TryGetValue(key, out var slot)
                && LoadWidth(load) == slot.Width)
            {
                count[0]++;
                return locals[key];
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local part, var laneIndex]
                }
                && AccessPathFacts.TryInteger(laneIndex, out var k)
                && lanes.TryGetValue((part.Id, k), out var laneLocal))
            {
                count[0]++;
                return laneLocal;
            }

            return expression;
        });

        // 成对读：已提升的 lane 在读点上从槽局部抄出；还有没提升的 lane 时令牌照读内存（被提升的字节它不再用）。
        if (rewritten is SemanticStatement.Assign { Target: SemanticExpression.Local token }
            && tokens.TryGetValue(token.Id, out var pair))
        {
            var copied = 0;
            foreach (var (lane, _) in pair.Lanes)
            {
                if (lanes.TryGetValue((token.Id, lane), out var laneLocal))
                {
                    copied++;
                    yield return new SemanticStatement.Assign(
                        laneLocal,
                        locals[(pair.Base, pair.Offset + lane * pair.LaneWidth)],
                        rewritten.Evidence);
                }
            }

            if (copied < pair.Lanes.Count)
            {
                yield return rewritten;
            }

            yield break;
        }

        // 宽写按 lane 拆：提升了的 lane 写成赋值，没提升的 lane 仍按自己的宽度写内存。
        if (rewritten is SemanticStatement.StoreIntrinsic { Name: "store.compound" } compound
            && CompoundStore(compound, bases, baseOffsets, evaluator) is { LaneWidth: > 0 } wide
            && Enumerable.Range(0, wide.Values.Length).Any(lane => Promoted(wide, lane, slots, out _)))
        {
            count[0]++;
            for (var lane = 0; lane < wide.Values.Length; lane++)
            {
                var laneValue = wide.Values[lane];
                var laneZero = AccessPathFacts.TryInteger(laneValue, out var laneConstant) && laneConstant == 0;
                if (Promoted(wide, lane, slots, out var laneKey))
                {
                    yield return new SemanticStatement.Assign(
                        locals[laneKey],
                        laneZero ? Zero(slots[laneKey].Type, laneValue.Evidence) : laneValue,
                        compound.Evidence);
                    continue;
                }

                yield return new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [
                        laneValue,
                        compound.Arguments[wide.Values.Length],
                        new SemanticExpression.Constant(
                            LaneDisplacement(compound, wide, lane),
                            new TypeConstraint.Integer(64, Signedness.Signed, compound.Evidence),
                            compound.Evidence)
                    ],
                    compound.Evidence)
                {
                    AccessWidth = wide.LaneWidth
                };
            }

            yield break;
        }

        if (rewritten is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
            || !TryFrameRelative(AccessPathFolding.StoreAddress(store, evaluator, out var value, out _), bases, out var target, baseOffsets))
        {
            yield return rewritten;
            yield break;
        }

        var zero = AccessPathFacts.TryInteger(value, out var constant) && constant == 0;
        if (slots.TryGetValue(target, out var exact) && StoreWidth(store, value) == exact.Width)
        {
            count[0]++;
            yield return new SemanticStatement.Assign(
                locals[target],
                zero ? Zero(exact.Type, value.Evidence) : value,
                store.Evidence);
            yield break;
        }

        if (zero && StoreWidth(store, value) is { } width
            && Tile(slots, target.Base, target.Offset, width, dead) is { Count: > 0 } tiles)
        {
            count[0]++;
            foreach (var tile in tiles)
            {
                yield return new SemanticStatement.Assign(
                    locals[tile],
                    Zero(slots[tile].Type, value.Evidence),
                    store.Evidence);
            }

            yield break;
        }

        yield return rewritten;
    }

    private static bool Promoted(
        WideStore wide,
        int lane,
        Dictionary<(int Base, long Offset), Slot> slots,
        out (int Base, long Offset) key)
    {
        key = (wide.Base, wide.Offset + lane * wide.LaneWidth);
        return slots.TryGetValue(key, out var slot) && slot.Width == wide.LaneWidth;
    }

    /// <summary>lane 的位移相对 compound 写自己的基址实参（不是帧基址）：原位移 + k·w。</summary>
    private static long LaneDisplacement(SemanticStatement.StoreIntrinsic compound, WideStore wide, int lane) =>
        (compound.Arguments.Length > wide.Values.Length + 1
            && AccessPathFacts.TryInteger(compound.Arguments[^1], out var displacement)
                ? displacement
                : 0)
        + lane * wide.LaneWidth;
}
