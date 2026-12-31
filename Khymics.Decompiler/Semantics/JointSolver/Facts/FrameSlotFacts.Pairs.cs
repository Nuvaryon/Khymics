using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal sealed partial class FrameSlotFacts
{
    private HashSet<int>? _blockedPairs;
    private readonly Dictionary<int, SemanticExpression.RuntimeIntrinsic> _highParts = [];

    internal bool IsWordPair(SemanticExpression.RuntimeIntrinsic load, SemanticExpression.Local target)
    {
        if (load.Name != "load.compound" || load.AccessWidth != 2 * _bytes || !IsPlain(load)
            || !IsWord(load) || !IsWord(target) || !DefinedOnce(target.Id)) return false;
        _blockedPairs ??= FindUnsplitPairs();
        return !_blockedPairs.Contains(target.Id);
    }

    internal SemanticExpression.RuntimeIntrinsic? HighPart(int id) => _highParts.GetValueOrDefault(id);

    // Only direct copies can inherit a read's provenance. A pair projection
    // needs a separate proof for its own lane, even when both lanes are pointers.
    private bool TryProjectedRead(SemanticExpression argument, IReadOnlyDictionary<SemanticExpression, TypeKey> reads,
        out TypeKey type)
    {
        var value = SemanticDefinitions.Deref(argument, Definitions);
        return reads.TryGetValue(value, out type);
    }

    // A pair token can stand for the low word only if every other lane use can be
    // rewritten at its original site. Follow all producers of an indirect projection,
    // including multiple definitions and cycles, without penalizing unrelated slots.
    private HashSet<int> FindUnsplitPairs()
    {
        var blocked = new HashSet<int>();
        var indirect = new Stack<int>();
        foreach (var block in _cfg.Blocks.Values.Where(b => Reachable(b.Id)))
        foreach (var statement in block.Statements)
        foreach (var node in SemanticExpressionWalk.Evaluated(statement))
        {
            if (node is SemanticExpression.Local use && !IsWord(use)) blocked.Add(use.Id);
            if (node is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } part) continue;
            if (part.Arguments is [SemanticExpression.Local pair, var operand] && IsPlain(part)
                && Definitions.GetValueOrDefault(pair.Id) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" }
                && (part.AccessWidth == _bytes && FitsWord(part) || part.AccessWidth == 0 && IsWord(part))
                && SemanticConstants.TryInt64(operand, out var lane) && lane is 0 or 1)
            {
                if (lane == 1) _highParts[pair.Id] = part;
                continue;
            }
            if (!part.Arguments.IsDefaultOrEmpty) Follow(part.Arguments[0]);
        }
        var visited = new HashSet<int>();
        while (indirect.TryPop(out var id))
        {
            if (!visited.Add(id)) continue;
            blocked.Add(id);
            if (_alternatives.TryGetValue(id, out var alternatives))
                foreach (var value in alternatives) Follow(value);
        }
        return blocked;

        void Follow(SemanticExpression expression)
        {
            foreach (var local in SemanticExpressionWalk.Evaluated(expression).OfType<SemanticExpression.Local>())
                indirect.Push(local.Id);
        }
    }
}
