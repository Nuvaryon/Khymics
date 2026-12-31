using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

// A copy chain is private only if every occurrence is either a proven copy
// or one of the exact operands consumed by the same rewrite.
internal sealed class ExclusiveCopyFacts
{
    internal readonly record struct Definition(int Local, TypeConstraint WrittenType,
        int Block, int Index, SemanticExpression Value);
    private readonly FrameSlotFacts _frame;
    private readonly Dictionary<int, Definition> _definitions = [];
    private readonly Dictionary<int, List<(int Block, int Index)>> _reads = [];

    internal ExclusiveCopyFacts(SemanticMethod method, FrameSlotFacts frame)
    {
        _frame = frame;
        foreach (var block in method.Blocks)
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            IEnumerable<SemanticExpression> operands;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                if (frame.Reachable(block.Id) && frame.DefinedOnce(target.Id))
                    _definitions[target.Id] = new(target.Id, target.Type, block.Id, index, assign.Value);
                operands = SemanticExpressionWalk.All(assign.Value);
            }
            else operands = SemanticExpressionWalk.All(statement);
            foreach (var read in operands.OfType<SemanticExpression.Local>())
            {
                if (!_reads.TryGetValue(read.Id, out var uses)) _reads[read.Id] = uses = [];
                uses.Add((block.Id, index));
            }
        }
    }

    internal bool OnlyReadIn(int local, IReadOnlySet<int> allowed) =>
        !_reads.TryGetValue(local, out var reads) || reads.All(site => allowed.Contains(site.Block));

    internal bool PrivateStorage(SemanticExpression.Local storage, (int Block, int Index) consumer,
        IReadOnlySet<int> allocations, Func<TypeConstraint, bool> compatible)
    {
        var id = storage.Id;
        if (!TrySource(storage, compatible, out var origin) || !_reads.TryGetValue(id, out var reads)
            || !_frame.Available(origin.Block, origin.Index, consumer.Block, consumer.Index)) return false;
        var found = false;
        foreach (var site in reads)
        {
            if (site == consumer)
            {
                if (found) return false;
                found = true;
                continue;
            }
            // A child alloca uses its parent's lower boundary, never its bytes.
            if (_frame.Cfg.Blocks[site.Block].Statements[site.Index] is not SemanticStatement.Assign
                { Target: SemanticExpression.Local child, Value: SemanticExpression.Binary
                    { Operator: "-" or "sub", Left: SemanticExpression.Local basis } subtract }
                || basis.Id != id || !compatible(basis.Type) || !allocations.Contains(child.Id)
                || !TrySource(child, compatible, out var derived) || (derived.Block, derived.Index) != site
                || !_frame.Available(origin.Block, origin.Index, site.Block, site.Index)
                || SemanticExpressionWalk.All(subtract.Right).OfType<SemanticExpression.Local>().Any(l => l.Id == id))
                return false;
        }
        return found;
    }

    private bool TrySource(SemanticExpression.Local read, Func<TypeConstraint, bool> compatible,
        out Definition definition) =>
        _definitions.TryGetValue(read.Id, out definition)
        && compatible(read.Type) && compatible(definition.WrittenType) && compatible(definition.Value.Type);

    // Follow all copies from a producer. A hidden argument or a second occurrence
    // at the same site is an escape unless the consumer can account for both.
    internal bool TryReads(int root, Func<TypeConstraint, bool> compatible,
        out HashSet<int> aliases, out List<(int Block, int Index)> copies,
        out Dictionary<(int Block, int Index), int> sinks)
    {
        aliases = [root];
        copies = [];
        sinks = [];
        var pending = new Stack<int>();
        pending.Push(root);
        while (pending.TryPop(out var current))
        {
            if (!_definitions.TryGetValue(current, out var source) || !compatible(source.WrittenType)
                || !compatible(source.Value.Type) || !_reads.TryGetValue(current, out var reads)) return false;
            foreach (var site in reads)
            {
                if (!_frame.Available(source.Block, source.Index, site.Block, site.Index)) return false;
                if (_frame.Cfg.Blocks[site.Block].Statements[site.Index] is SemanticStatement.Assign
                    { Target: SemanticExpression.Local target, Value: SemanticExpression.Local input }
                    && input.Id == current)
                {
                    if (!compatible(input.Type) || !aliases.Add(target.Id)
                        || !_definitions.TryGetValue(target.Id, out var copy) || (copy.Block, copy.Index) != site)
                        return false;
                    pending.Push(target.Id);
                    copies.Add(site);
                }
                else if (!sinks.TryAdd(site, current)) return false;
            }
        }
        return sinks.Count != 0;
    }

    internal sealed class Plan(ExclusiveCopyFacts facts, int split, Func<TypeConstraint, bool> compatible)
    {
        private readonly Dictionary<int, HashSet<(int Block, int Index)>> _consumed = [];
        private readonly Dictionary<int, Definition> _roots = [];
        internal IEnumerable<(int Block, int Index)> Copies => _roots
            .Where(pair => pair.Key != pair.Value.Local)
            .Select(pair => facts._definitions[pair.Key]).Select(d => (d.Block, d.Index));

        internal bool Complete => _consumed.All(pair => facts._reads.TryGetValue(pair.Key, out var reads)
            && reads.Count == pair.Value.Count && pair.Value.SetEquals(reads));

        internal bool Consume(SemanticExpression.Local source, (int Block, int Index) site, out Definition origin)
        {
            origin = default;
            var chain = new List<int>();
            var use = site;
            while (true)
            {
                if (!facts.TrySource(source, compatible, out var def)
                    || !facts._frame.Available(def.Block, def.Index, use.Block, use.Index)) return false;
                if (!_consumed.TryGetValue(source.Id, out var sites)) _consumed[source.Id] = sites = [];
                if (!sites.Add(use)) return false;
                if (_roots.TryGetValue(source.Id, out origin)) break;
                chain.Add(source.Id);
                if (def.Value is not SemanticExpression.Local from)
                {
                    origin = def;
                    break;
                }
                use = (def.Block, def.Index);
                source = from;
            }
            // A value defined inside a loop cannot be substituted for a copy from
            // a previous iteration. Each definition must reach the split itself.
            foreach (var id in chain)
            {
                var def = facts._definitions[id];
                if (!facts._frame.Available(def.Block, def.Index, split,
                    facts._frame.Cfg.Blocks[split].Statements.Length - 1)) return false;
                _roots.Add(id, origin);
            }
            return true;
        }
    }
}
