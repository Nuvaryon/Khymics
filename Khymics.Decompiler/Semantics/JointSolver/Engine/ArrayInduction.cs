using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

// Cursor = Scale * Counter + Constant at each cursor use. This is a
// machine-word relation. Division also requires a proof against wraparound.
internal sealed class ArrayInduction
{
    public SemanticExpression Counter { get; init; } = null!;

    public long Scale { get; init; }

    public long Constant { get; init; }

    public bool Wide { get; init; }

    public static Dictionary<int, ArrayInduction> Collect(SemanticMethod method)
    {
        var raw = new Dictionary<int, Raw>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var value
                    })
                {
                    continue;
                }

                if (!raw.TryGetValue(local.Id, out var cursor))
                {
                    cursor = new Raw { Node = local };
                    raw[local.Id] = cursor;
                }

                cursor.Wide &= local.Type is TypeConstraint.Integer { Width: 64 };
                if (TrySelfStep(value, local.Id, out var step))
                {
                    cursor.Wide &= value is SemanticExpression.Binary
                        { Type: TypeConstraint.Integer { Width: 64 }, Left: var lhs, Right: var rhs }
                        && WideOperand(lhs) && WideOperand(rhs);
                    if (cursor.Step is { } previous && previous != step)
                    {
                        cursor.Bad = true;
                    }

                    cursor.Step = step;
                    cursor.StepBlocks.Add(block.Id);
                }
                else if (!ContainsLocal(value, local.Id) && AccessPathFacts.TryInteger(value, out var init))
                {
                    cursor.Wide &= WideOperand(value);
                    if (cursor.Init is { } previous && previous != init)
                    {
                        cursor.Bad = true;
                    }

                    cursor.Init = init;
                    cursor.InitBlocks.Add(block.Id);
                }
                else
                {
                    cursor.Bad = true;
                }
            }
        }

        var paired = new Dictionary<int, ArrayInduction>();
        var candidates = new List<(Raw Cursor, int InitBlock)>();
        foreach (var cursor in raw.Values)
        {
            if (cursor.Bad
                || cursor.Step is null or 0
                || cursor.Init is null
                || cursor.Node is null
                || cursor.InitBlocks.Count != 1
                || cursor.StepBlocks.Count == 0)
            {
                continue;
            }

            candidates.Add((cursor, cursor.InitBlocks.First()));
        }

        if (candidates.Count < 2)
        {
            return paired;
        }

        var excluded = ArrayCursorTiming.ExcludedLocals(method);
        var dominators = SemanticDominators.Compute(method);
        var valid = new List<(Raw Cursor, int InitBlock)>(candidates.Count);
        foreach (var (cursor, initBlock) in candidates)
        {
            if (cursor.Node is { } n
                && !excluded.Contains(n.Id)
                && cursor.StepBlocks.All(sb => dominators.Dominates(initBlock, sb)))
            {
                valid.Add((cursor, initBlock));
            }
        }

        if (valid.Count < 2 || valid.Count > 48)
        {
            return paired;
        }

        ArrayCursorTiming? timing = null;
        foreach (var (cursor, initBlock) in valid)
        {
            if (cursor.Node is not { } node || cursor.Step is not { } step || cursor.Init is not { } init)
            {
                continue;
            }

            var id = node.Id;
            Raw? partner = null;
            var partnerExactBlocks = false;
            var partnerFactor = 0L;
            var ambiguous = false;
            foreach (var (other, otherInitBlock) in valid)
            {
                if (other.Node is not { } otherNode
                    || otherNode.Id == id
                    || other.Step is not { } otherStep
                    || (Int128)step % otherStep != 0)
                {
                    continue;
                }

                var exactBlocks = otherInitBlock == initBlock && other.StepBlocks.SetEquals(cursor.StepBlocks);
                if (!exactBlocks
                    && (!(dominators.Dominates(otherInitBlock, initBlock) || dominators.Dominates(initBlock, otherInitBlock))
                        || !other.StepBlocks.All(sb => dominators.Dominates(initBlock, sb))
                        || !cursor.StepBlocks.All(sb => dominators.Dominates(otherInitBlock, sb))))
                {
                    continue;
                }

                if (!TryNarrow((Int128)step / otherStep, out var candFactor)
                    || !(timing ??= new(method, excluded: excluded)).IsAligned(id, otherNode.Id, candFactor))
                {
                    continue;
                }

                if (partner is null)
                {
                    partner = other;
                    partnerExactBlocks = exactBlocks;
                    partnerFactor = candFactor;
                }
                else if (otherStep == 1 && partner.Step != 1)
                {
                    partner = other;
                    partnerExactBlocks = exactBlocks;
                    partnerFactor = candFactor;
                    ambiguous = false;
                }
                else if (partner.Step == 1 && otherStep != 1)
                {
                    continue;
                }
                else if (exactBlocks && !partnerExactBlocks)
                {
                    partner = other;
                    partnerExactBlocks = true;
                    partnerFactor = candFactor;
                    ambiguous = false;
                }
                else if (!exactBlocks && partnerExactBlocks)
                {
                    continue;
                }
                else
                {
                    ambiguous = true;
                    break;
                }
            }

            if (ambiguous || partner?.Init is not { } partnerInit || partner.Node is null)
            {
                continue;
            }

            if (!TryNarrow((Int128)init - (Int128)partnerFactor * partnerInit, out var constant))
            {
                continue;
            }

            paired[id] = new ArrayInduction
            {
                Counter = partner.Node,
                Scale = partnerFactor,
                Wide = cursor.Wide && partner.Wide,
                Constant = constant
            };
        }

        return paired;
    }

    private sealed class Raw
    {
        public SemanticExpression.Local? Node;
        public long? Init;
        public long? Step;
        public bool Bad;
        public bool Wide = true;
        public HashSet<int> InitBlocks { get; } = [];
        public HashSet<int> StepBlocks { get; } = [];
    }

    private static bool WideOperand(SemanticExpression operand) =>
        operand is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } }
        || operand.Type is TypeConstraint.Integer { Width: 32 or 64 } width
            && SemanticConstants.TryInt64(operand, out var value)
            && (width.Width == 64 || value is >= 0 and <= int.MaxValue);

    private static bool TrySelfStep(SemanticExpression value, int local, out long step)
    {
        step = 0;
        if (value is SemanticExpression.Binary { Operator: "+" or "add" } add)
        {
            if (add.Left is SemanticExpression.Local left && left.Id == local && AccessPathFacts.TryInteger(add.Right, out step))
            {
                return step != 0;
            }

            if (add.Right is SemanticExpression.Local right && right.Id == local && AccessPathFacts.TryInteger(add.Left, out step))
            {
                return step != 0;
            }
        }

        if (value is SemanticExpression.Binary { Operator: "-" or "sub" } sub
            && sub.Left is SemanticExpression.Local self && self.Id == local
            && AccessPathFacts.TryInteger(sub.Right, out var subtracted))
        {
            return TryNarrow(-(Int128)subtracted, out step) && step != 0;
        }

        return false;
    }

    private static bool ContainsLocal(SemanticExpression expression, int local)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local found && found.Id == local)
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryNarrow(Int128 value, out long result)
    {
        result = unchecked((long)value);
        return result == value;
    }
}
