using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

public static partial class Arm64JumpTableResolver
{
    // Each discovered table exposes new predecessors, including back edges into earlier
    // dispatches. Recheck all proofs against the same graph before publishing any table.
    internal static Dictionary<ulong, DecodedJumpTable> ResolveMethod(
        IBinaryImage image, DecodedInstruction[] ordered, IReadOnlyList<DecodedInstruction[]> windows,
        ulong entry, MethodBoundary method, int maxEntries)
    {
        var tables = new Dictionary<ulong, DecodedJumpTable>();
        var rejected = new HashSet<ulong>();
        while (true)
        {
            var graph = new InstructionFlow(ordered, image);
            graph.Connect(tables.Values, entry);
            var next = new Dictionary<ulong, DecodedJumpTable>();
            foreach (var window in windows)
            {
                var address = window[^1].Address;
                if (rejected.Contains(address))
                {
                    continue;
                }
                var table = ResolveWindow(image, window, method, graph, maxEntries);
                if (table is not null && table.Cases.All(c => (c.Target & 3) == 0 && graph.Contains(c.Target)))
                {
                    next.Add(address, table);
                }
            }

            var restart = false;
            foreach (var (address, old) in tables)
            {
                if (!next.TryGetValue(address, out var current)
                    || old.TableAddress != current.TableAddress || old.BoundedIndexLoad != current.BoundedIndexLoad
                    || !old.Cases.AsSpan().SequenceEqual(current.Cases.AsSpan()))
                {
                    rejected.Add(address);
                    restart = true;
                }
            }
            if (restart)
            {
                // Recompute dependent proofs from scratch without the disputed edges.
                tables.Clear();
                continue;
            }
            if (next.Count == tables.Count)
            {
                return next;
            }
            tables = next;
        }
    }

    private sealed partial class InstructionFlow
    {
        private bool[]? _reachable;
        private int _entry;

        // Only the candidate's edges differ. Never publish a trial edge into the
        // graph shared by every query of this round, even when verification fails.
        private InstructionFlow(InstructionFlow graph, int source, HashSet<int> targets)
        {
            _instructions = graph._instructions;
            _image = graph._image;
            _entry = graph._entry;
            _indexByAddress = graph._indexByAddress;
            _jumpsTo = new(graph._jumpsTo);
            foreach (var target in targets)
            {
                if (!_jumpsTo.TryGetValue(target, out var from))
                {
                    _jumpsTo[target] = [source];
                }
                else if (!from.Contains(source))
                {
                    _jumpsTo[target] = [.. from, source];
                }
            }
            if (graph._reachable is not null)
            {
                ComputeReachability();
            }
        }

        public void Connect(IEnumerable<DecodedJumpTable> tables, ulong entry)
        {
            foreach (var table in tables)
            {
                var source = _indexByAddress[table.BranchAddress];
                foreach (var target in table.Cases.Select(c => c.Target).Distinct())
                {
                    AddEdge(source, _indexByAddress[target]);
                }
            }
            if (_indexByAddress.TryGetValue(entry, out _entry))
            {
                ComputeReachability();
            }
        }

        private void ComputeReachability()
        {
            var successors = new Dictionary<int, List<int>>();
            foreach (var (target, sources) in _jumpsTo)
            {
                foreach (var source in sources)
                {
                    if (!successors.TryGetValue(source, out var edges))
                    {
                        successors[source] = edges = [];
                    }
                    edges.Add(target);
                }
            }
            _reachable = new bool[_instructions.Count];
            var pending = new Stack<int>();
            pending.Push(_entry);
            while (pending.TryPop(out var current))
            {
                if (_reachable[current])
                {
                    continue;
                }
                _reachable[current] = true;
                if (current + 1 < _instructions.Count && FallsThroughTo(current + 1))
                {
                    pending.Push(current + 1);
                }
                if (successors.TryGetValue(current, out var edges))
                {
                    foreach (var child in edges)
                    {
                        pending.Push(child);
                    }
                }
            }
        }

        private void AddEdge(int source, int target)
        {
            if (!_jumpsTo.TryGetValue(target, out var sources))
            {
                _jumpsTo[target] = sources = [];
            }
            sources.Add(source);
        }

        // Both register slices refer to the instant immediately before the same instruction.
        // A comparison bounds the index if the compared value contains every selected low bit.
        private readonly record struct Slice(string Register, ulong Bits)
        {
            public bool PreservedByCall => RegisterNumber(Register) is >= 19 and <= 29;

            public Slice? Before(DecodedInstruction instruction)
            {
                if (!WritesRegister(instruction, Register))
                {
                    return this;
                }

                var operands = Texts(instruction);
                if (operands.Length < 2 || !SameRegister(operands[0], Register)
                    || !IsGeneralRegister(operands[1]))
                {
                    return null;
                }

                ulong width = operands[0].StartsWith('w') || operands[1].StartsWith('w')
                    ? uint.MaxValue : ulong.MaxValue;
                ulong? retained = instruction.NormalizedMnemonic switch
                {
                    "mov" when operands.Length == 2 => width,
                    "uxtw" => uint.MaxValue,
                    "uxth" => ushort.MaxValue,
                    "uxtb" => byte.MaxValue,
                    "and" when operands.Length == 3 && TryImmediate(operands[2], out var mask) => mask & width,
                    _ => null
                };
                return retained is { } keep ? new Slice(operands[1], Bits & keep) : null;
            }
        }

        private readonly record struct Query(int At, Slice Index, bool? Inclusive = null,
            Slice? Compared = null, int Comparison = -1, int Count = 0);

        // Solve from the actual load or branch-slot index. Bounds must hold on every
        // incoming path. Only a branch edge can turn a flag definition into a range.
        public FlowBound? GuardReaching(ulong address, string? source, int maxEntries, ulong? mask = null)
        {
            if (source is null || !IsGeneralRegister(source) || !_indexByAddress.TryGetValue(address, out var use))
            {
                return null;
            }

            var pending = new Stack<Query>();
            var visited = new HashSet<Query>();
            pending.Push(new Query(use, new Slice(source, mask ?? Width(source))));
            int? agreed = null;
            int count = 0;
            while (pending.TryPop(out var query))
            {
                if (!visited.Add(query))
                {
                    continue;
                }

                if (visited.Count > MaximumVisited || query.At == _entry)
                {
                    return null;
                }

                var any = false;
                foreach (var pred in Predecessors(query.At))
                {
                    any = true;
                    var ins = _instructions[pred];
                    var state = query with { At = pred };
                    var kind = Arm64InstructionClassifier.Classify(ins);
                    if (kind is Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.IndirectCall)
                    {
                        if (state.Inclusive.HasValue || !state.Index.PreservedByCall
                            || state.Compared is { PreservedByCall: false })
                        {
                            return null;
                        }
                    }
                    else if (kind == Arm64FlowInstructionKind.Conditional && state.Compared is null && state.Inclusive is null)
                    {
                        if (Arm64InstructionClassifier.GetTarget(ins) is not { } target)
                        {
                            return null;
                        }
                        var taken = target == _instructions[query.At].Address;
                        var inclusive = (ins.NormalizedMnemonic, taken) switch
                        {
                            ("b.hi" or "bc.hi", false) or ("b.ls" or "bc.ls", true) => true,
                            ("b.hs" or "bc.hs" or "b.cs" or "bc.cs", false)
                                or ("b.lo" or "bc.lo" or "b.cc" or "bc.cc", true) => false,
                            _ => (bool?)null
                        };
                        if (taken && ins.NextAddress == _instructions[query.At].Address)
                        {
                            return null;
                        }

                        state = state with { Inclusive = inclusive };
                    }

                    // A W write also clears X[63:32], even for a non-copy definition.
                    if (state.Compared is { } checkedSlice && SameRegister(state.Index.Register, checkedSlice.Register)
                        && WritesRegister(ins, state.Index.Register) && Texts(ins) is [var destination, ..]
                        && SameRegister(destination, state.Index.Register) && Width(destination) == uint.MaxValue
                        && (state.Index.Bits & uint.MaxValue & ~checkedSlice.Bits) == 0)
                    {
                        if (agreed.HasValue && agreed != state.Comparison)
                        {
                            return null;
                        }
                        agreed = state.Comparison;
                        count = state.Count;
                        continue;
                    }

                    if (state.Index.Before(ins) is not { } before || before.Bits == 0
                        || mask.HasValue && before.Bits != mask)
                    {
                        return null;
                    }
                    state = state with { Index = before };

                    if (state.Inclusive is { } closed && WritesFlags(ins))
                    {
                        if (!TryCompareBound(_instructions, pred, out var bound, i => _jumpsTo.ContainsKey(i))
                            || bound > (ulong)maxEntries || closed && bound == (ulong)maxEntries
                            || !closed && bound == 0)
                        {
                            return null;
                        }

                        var register = Texts(ins)[ins.NormalizedMnemonic == "subs" ? 1 : 0];
                        if (!IsGeneralRegister(register))
                        {
                            return null;
                        }

                        state = state with { Compared = new Slice(register, Width(register)), Inclusive = null,
                            Comparison = pred, Count = (int)bound + (closed ? 1 : 0) };
                    }
                    else if (state.Compared is { } value)
                    {
                        if (value.Before(ins) is not { } earlier)
                        {
                            return null;
                        }
                        state = state with { Compared = earlier };
                    }

                    if (state.Compared is { } left && SameRegister(before.Register, left.Register)
                        && (before.Bits & left.Bits) == before.Bits)
                    {
                        if (agreed.HasValue && agreed != state.Comparison)
                        {
                            return null;
                        }

                        agreed = state.Comparison;
                        count = state.Count;
                        continue;
                    }

                    pending.Push(state);
                }

                if (!any)
                {
                    return null;
                }
            }

            return agreed is { } compare ? new FlowBound(count, mask.HasValue ? 0 : IndexBiasReaching(compare)) : null;
        }

        private static ulong Width(string register) =>
            register.AsSpan().Trim()[0] is 'w' or 'W' ? uint.MaxValue : ulong.MaxValue;
    }
}
