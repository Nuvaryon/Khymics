using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal static class Arm64RegisterSave
{
    // A plan belongs to one immutable set of blocks. Match by identity, never by structural equality
    // across distinct use sites. A non-null replacement preserves the data lane of a mixed pair.
    internal static Dictionary<SemanticStatement, SemanticStatement.StoreIntrinsic?> Analyze(
        SemanticMethod method, TargetAbiDescriptor abi, bool directOnly = false)
    {
        var result = new Dictionary<SemanticStatement, SemanticStatement.StoreIntrinsic?>(ReferenceEqualityComparer.Instance);
        if (abi.Architecture != TargetArchitecture.Arm64
            || !method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic store
                && IsCandidate(store, abi, directOnly))))
        {
            return result;
        }

        var byRef = SemanticDefinitions.ByRefArguments(method);
        var bases = FrameBases(method, abi, byRef);
        var programs = new List<FrameByteInterval>();
        var candidates = new List<(SemanticStatement.StoreIntrinsic Store, FrameByteInterval Range,
            SemanticStatement.StoreIntrinsic? Kept)>();
        var shared = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var seen = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            Dictionary<int, long>? locals = null;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assignment)
                {
                    if (!byRef.Contains(target.Id) && !bases.ContainsKey(target.Id))
                    {
                        if (TryOffset(assignment.Value, locals ?? bases, abi, out var offset))
                        {
                            (locals ??= new(bases))[target.Id] = offset;
                        }
                        else
                        {
                            locals?.Remove(target.Id);
                        }
                    }
                    continue;
                }
                if (statement is not SemanticStatement.StoreIntrinsic store || store.Arguments.Length < 2)
                {
                    continue;
                }
                if (!seen.Add(store))
                {
                    shared.Add(store);
                }
                var args = store.Arguments;
                var count = FrameByteIntervals.ValueOperandCount(store);
                if (count < 1 || count >= args.Length || !TryOffset(args[count], locals ?? bases, abi, out var origin))
                {
                    continue;
                }
                var delta = 0L;
                if (args.Length > count + 2 || args.Length == count + 2 && !SemanticConstants.TryInt64(args[^1], out delta))
                {
                    // An indexed frame write may hit any of the candidate saves.
                    return result;
                }
                var start = (Int128)origin + delta;
                var save = TryClassify(store, abi, count, delta, out var kept);
                var width = save ? count * 8 : FrameByteIntervals.ConservativeStoreWidth(store);
                if (start < long.MinValue || start + width > long.MaxValue)
                {
                    return result;
                }
                var range = new FrameByteInterval((long)start, (long)start + width);
                if (save)
                {
                    if (kept is not null)
                    {
                        var lane = range.Start + (ReferenceEquals(kept.Arguments[0], args[0]) ? 0 : 8);
                        programs.Add(new FrameByteInterval(lane, lane + 8));
                        range = lane == range.Start ? range with { Start = lane + 8 } : range with { End = lane };
                    }
                    if (!directOnly || kept is null && IsCandidate(store, abi, true))
                    {
                        candidates.Add((store, range, kept));
                    }
                }
                else
                {
                    programs.Add(range);
                }
            }
        }
        foreach (var (store, range, kept) in candidates)
        {
            if (!shared.Contains(store) && !programs.Any(range.Overlaps))
            {
                result.Add(store, kept);
            }
        }
        return result;
    }

    internal static bool IsCandidate(SemanticStatement.StoreIntrinsic store, TargetAbiDescriptor abi, bool directOnly) =>
        store is { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 and <= 4 }
        && (!directOnly || EntryRegister(store.Arguments[^1]) == abi.StackPointerRegister)
        && (store.Arguments[0] is SemanticExpression.Unknown
            || store is { Name: "store.compound", Arguments.Length: >= 3 } && store.Arguments[1] is SemanticExpression.Unknown);

    private static Dictionary<int, long> FrameBases(SemanticMethod method, TargetAbiDescriptor abi, HashSet<int> byRef)
    {
        var definitions = new Dictionary<int, SemanticExpression?>();
        foreach (var block in method.Blocks)
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                && !byRef.Contains(local.Id) && !definitions.TryAdd(local.Id, assign.Value))
            {
                definitions[local.Id] = null;
            }
        }
        var offsets = new Dictionary<int, long>();
        var users = new Dictionary<int, List<int>>();
        var pending = new Queue<int>();
        foreach (var (id, value) in definitions)
        {
            if (value is null)
            {
                continue;
            }
            pending.Enqueue(id);
            foreach (var read in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
            {
                if (!users.TryGetValue(read.Id, out var dependents))
                {
                    users[read.Id] = dependents = [];
                }
                dependents.Add(id);
            }
        }
        while (pending.TryDequeue(out var id))
        {
            if (!offsets.ContainsKey(id) && TryOffset(definitions[id]!, offsets, abi, out var offset))
            {
                offsets.Add(id, offset);
                if (users.TryGetValue(id, out var dependents))
                {
                    foreach (var dependent in dependents)
                    {
                        pending.Enqueue(dependent);
                    }
                }
            }
        }
        return offsets;
    }

    private static bool TryOffset(SemanticExpression value, Dictionary<int, long> bases, TargetAbiDescriptor abi, out long offset)
    {
        offset = 0;
        switch (value)
        {
            case SemanticExpression.Unknown:
                return EntryRegister(value) == abi.StackPointerRegister;
            case SemanticExpression.Local local:
                return bases.TryGetValue(local.Id, out offset);
            case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                return Shift(binary.Left, binary.Right, binary.Operator == "-", out offset)
                    || binary.Operator == "+" && Shift(binary.Right, binary.Left, false, out offset);
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var origin, var delta],
                Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.add" or "arm64.sub"
                    or "ptr.add" or "ptr.subtract" } intrinsic:
                return Shift(origin, delta, intrinsic.Name is "arm64.sub" or "ptr.subtract", out offset);
            default:
                return false;
        }

        bool Shift(SemanticExpression source, SemanticExpression displacement, bool subtract, out long result)
        {
            result = 0;
            if (!SemanticConstants.TryInt64(displacement, out var bytes) || !TryOffset(source, bases, abi, out var start))
            {
                return false;
            }
            var shifted = subtract ? (Int128)start - bytes : (Int128)start + bytes;
            if (shifted < long.MinValue || shifted > long.MaxValue)
            {
                return false;
            }
            result = (long)shifted;
            return true;
        }
    }

    private static bool TryClassify(
        SemanticStatement.StoreIntrinsic store, TargetAbiDescriptor abi, int count, long offset,
        out SemanticStatement.StoreIntrinsic? remaining)
    {
        remaining = null;
        var args = store.Arguments;
        if (store.Name is not ("store.unknown" or "store.compound")
            || store.ValueCount != 0 && store.KnownAddressStart is null
            || count != (store.Name == "store.compound" ? 2 : 1)
            || store.AccessWidth != 0 && store.AccessWidth != count * 8
            || DeadLocalElimination.HasVolatileOrOrderedEvidence(store.Evidence))
        {
            return false;
        }

        var constant = -1;
        for (var i = 0; i < count; i++)
        {
            if (args[i] is SemanticExpression.Constant && count == 2 && constant < 0)
            {
                constant = i;
                continue;
            }

            var name = EntryRegister(args[i]);
            if (!abi.TryClassifyRegister(name, out var register)
                || !int.TryParse(register.CanonicalName.AsSpan(1), out var index)
                || !(register.CanonicalName[0] == 'x' && index is >= 19 and <= 30 && register.WidthBits == 64
                    || register.CanonicalName[0] == 'v' && index is >= 8 and <= 15
                        && (register.WidthBits == 64 || name![0] == 'v' && (store.AccessWidth != 0 || count == 1))))
            {
                return false;
            }
        }

        if (constant >= 0)
        {
            if (offset > long.MaxValue - 8 * constant)
            {
                return false;
            }
            var evidence = args.Length == count + 2 ? args[^1].Evidence : store.Evidence;
            remaining = new SemanticStatement.StoreIntrinsic("store.unknown",
                [args[constant], args[count], new SemanticExpression.Constant(offset + 8 * constant,
                    new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)], store.Evidence) { AccessWidth = 8, ValueCount = 1 };
        }
        return true;
    }

    private static string? EntryRegister(SemanticExpression value)
    {
        if (value is not SemanticExpression.Unknown unknown)
        {
            return null;
        }
        if (SemanticAbi.TryGetEntryRegister(unknown, out var register))
        {
            return register;
        }

        const string legacy = "live-in ";
        return unknown is { Kind: UnknownKind.Unspecified, Register: null, LiveInVersion: null }
            && unknown.Reason.StartsWith(legacy, StringComparison.Ordinal)
            ? unknown.Reason[legacy.Length..] : null;
    }
}
