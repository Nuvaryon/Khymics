using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis.Origins;

public sealed partial class OriginTypes
{
    private Semantics.IInstanceFieldLookup FieldLookup => lookup;

    // Each frame hypothesis owns one solver. A dependent read records an edge and
    // returns the current approximation instead of evaluating another CLR frame.
    private sealed class OriginTypeWorklist
    {
        private static readonly bool TraceUpdates = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGIN_UPDATES") == "1";
        private readonly Dictionary<OriginRoot, RootType> _settled = [];
        private readonly Dictionary<OriginRoot, Node> _pending = [];
        private readonly Queue<Node> _queue = new();
        private Node? _current;
        private bool _readPending;

        private sealed class Node(OriginRoot root)
        {
            public readonly OriginRoot Root = root;
            public RootType Value = RootType.Unknown("cycle");
            public string? DeferredReason;
            public HashSet<Node>? Readers;
            public bool Queued;
            public int WideningSteps;
        }

        public RootType Resolve(OriginRoot root, OriginTypes owner)
        {
            if (_settled.TryGetValue(root, out var known))
            {
                return known;
            }

            if (_current is { } reader)
            {
                var dependency = GetNode(root);
                (dependency.Readers ??= []).Add(reader);
                _readPending |= dependency.Value.Reason == "cycle";
                return dependency.Value;
            }

            try
            {
                var result = GetNode(root);
                long changes = 0;
                while (_queue.TryDequeue(out var item) || CloseUnseededComponent(out item))
                {
                    DecompilerCancellation.Current.ThrowIfCancellationRequested();
                    _current = item;
                    item.Queued = false;
                    _readPending = false;
                    var rawNext = owner.Compute(item.Root);
                    var next = MonotoneAdvance(item, rawNext, _readPending, owner);
                    if (Same(item.Value, next))
                    {
                        continue;
                    }

                    item.WideningSteps++;
                    if (item.WideningSteps > 8 && next.IsKnown)
                    {
                        next = RootType.Unknown("root:widened-limit");
                    }

                    // Finite-height monotone lattice guarantees <= 10 transitions per node;
                    // keep generous safety guard against unanticipated root creation only.
                    if (++changes > 64L * Math.Max(1, _pending.Count))
                    {
                        next = RootType.Unknown("root:widened-limit");
                        if (Same(item.Value, next))
                        {
                            continue;
                        }
                    }

                    if (TraceUpdates && changes > 4L * _pending.Count && changes <= 10L * _pending.Count)
                        Console.Error.WriteLine($"[origin] {item.Root} {item.Value} -> {next}");
                    item.Value = next;
                    NotifyReaders(item);
                }

                foreach (var (key, node) in _pending)
                {
                    _settled.Add(key, node.Value);
                }
                return result.Value;
            }
            finally
            {
                _current = null;
                _pending.Clear();
                _queue.Clear();
            }
        }

        /// <summary>
        /// Enforces a strict finite-height monotone join over:
        /// <c>Unknown("cycle") [⊥] ⊏ Known(Derived) ⊏ Known(Supertype) ⊏ SettledUnknown [⊤]</c>.
        /// A node that has already left <c>⊥</c> can NEVER regress back to <c>Unknown("cycle")</c>.
        /// </summary>
        private static RootType MonotoneAdvance(
            Node item,
            RootType computed,
            bool readPending,
            OriginTypes owner)
        {
            var current = item.Value;

            // 1. Current is ⊥ ("cycle"): defer transient failures while reading pending inputs, else advance.
            if (current.Reason == "cycle")
            {
                if (!computed.IsKnown && readPending)
                {
                    if (computed.Reason is not (null or "cycle"))
                    {
                        item.DeferredReason = computed.Reason;
                    }

                    return RootType.Unknown("cycle");
                }

                return computed;
            }

            // 2. Current is already ⊤ (settled unknown): absorbing top element, never regresses.
            if (!current.IsKnown)
            {
                return current;
            }

            // 3. Current is Known(T): never regress to ⊥ ("cycle"), and join monotonically with computed.
            if (!computed.IsKnown)
            {
                if (computed.Reason == "cycle")
                {
                    return current;
                }

                // Proven failure/conflict (e.g. phi-mixed) moves strictly up to ⊤ (SettledUnknown).
                return RootType.Unknown(computed.Reason ?? "root:conflict");
            }

            if (current.SameAs(computed))
            {
                return current;
            }

            if (current.Object is { } leftRef && computed.Object is { } rightRef)
            {
                if (TypeKey.SameDefinition(leftRef, rightRef) && leftRef.Arguments.Length == rightRef.Arguments.Length)
                {
                    return current;
                }

                if (owner.FieldLookup.CommonSupertype([leftRef, rightRef], owner._context) is { } supertype)
                {
                    var lub = RootType.Of(new Ir.TypeConstraint.ManagedReference(supertype, Evidence.EvidenceSet.Empty));
                    return current.SameAs(lub) ? current : lub;
                }
            }

            return RootType.Unknown("root:conflict");
        }

        // At quiescence a dependency without a seed cannot prove a type. Recheck
        // every consumer, including joins that previously ignored this input.
        private bool CloseUnseededComponent(out Node item)
        {
            foreach (var node in _pending.Values)
            {
                if (node.Value.Reason != "cycle")
                    continue;
                node.Value = RootType.Unknown(node.DeferredReason is { } reason and not "cycle"
                    ? reason : "root:unseeded-cycle");
                NotifyReaders(node);
            }
            return _queue.TryDequeue(out item!);
        }

        private void NotifyReaders(Node item)
        {
            if (item.Readers is { } readers)
            {
                foreach (var user in readers)
                    Enqueue(user);
            }
        }

        private Node GetNode(OriginRoot root)
        {
            if (!_pending.TryGetValue(root, out var node))
            {
                _pending.Add(root, node = new Node(root));
                Enqueue(node);
            }
            return node;
        }

        private void Enqueue(Node node)
        {
            if (!node.Queued)
            {
                node.Queued = true;
                _queue.Enqueue(node);
            }
        }

        // Consumers distinguish pending inputs from proven unknowns. Diagnostic
        // strings are not type facts and can circulate indefinitely around a phi.
        private static bool Same(RootType left, RootType right) =>
            left.IsKnown ? left.SameAs(right)
                : !right.IsKnown && (left.Reason == "cycle") == (right.Reason == "cycle");
    }
}
