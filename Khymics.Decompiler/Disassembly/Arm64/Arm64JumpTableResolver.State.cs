using System.Buffers.Binary;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

public static partial class Arm64JumpTableResolver
{
    private sealed partial class InstructionFlow
    {
        // A loop can dispatch on either a saved state or a constant carried by a back edge.
        // Stores alone only give a lower bound. Require an independent data boundary as well.
        public int? StateCount(ulong load, string register, int maxEntries, bool verify = false)
        {
            if (!_indexByAddress.TryGetValue(load, out var start))
            {
                return null;
            }

            var origins = new HashSet<(int Index, string Register)>();
            var pending = new Stack<(int Index, string Register)>();
            pending.Push((start, register));
            var field = -1;
            var backEdges = new HashSet<int>();
            while (pending.TryPop(out var use))
            {
                if (!origins.Add(use))
                {
                    continue;
                }

                if (origins.Count > MaximumVisited || use.Index == _entry)
                {
                    return null;
                }

                var reached = false;
                // Initial discovery must see the loop latch before its case is reachable.
                foreach (var i in Predecessors(use.Index, includePending: !verify))
                {
                    reached = true;
                    var instruction = _instructions[i];
                    if (Arm64InstructionClassifier.Classify(instruction) is Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.IndirectCall)
                    {
                        return null;
                    }

                    if (!WritesRegister(instruction, use.Register))
                    {
                        pending.Push((i, use.Register));
                        continue;
                    }

                    var text = Texts(instruction);
                    switch (instruction.NormalizedMnemonic)
                    {
                        case "mov" or "uxtw" when text.Length == 2 && IsGeneralRegister(text[1]):
                            pending.Push((i, text[1]));
                            break;
                        case "mov" or "movz" when text.Length == 2 && TryImmediate(text[1], out var value)
                            && value < (ulong)maxEntries:
                            backEdges.Add((int)value);
                            break;
                        case "ldr" when field == -1 || field == i:
                            field = i;
                            break;
                        default:
                            return null;
                    }
                }

                if (!reached)
                {
                    return null;
                }
            }

            if (field < 0 || field >= start || backEdges.Count == 0
                || !TryGetGotMemoryOperand(_instructions[field], out var basis, out var offset)
                || RegisterNumber(basis) is not (>= 19 and <= 29)
                || Texts(_instructions[field]) is not [var loaded, _])
            {
                return null;
            }

            var states = new HashSet<int> { 0 };
            var changedBase = false;
            for (var i = field + 1; i < _instructions.Count; i++)
            {
                var instruction = _instructions[i];
                changedBase |= WritesRegister(instruction, basis);
                if (!instruction.NormalizedMnemonic.StartsWith("st", StringComparison.Ordinal)
                    || !TryGetGotMemoryOperand(instruction, out var target, out var displacement)
                    || !SameRegister(target, basis) || displacement != offset)
                {
                    continue;
                }

                if (changedBase || instruction.NormalizedMnemonic != "str" || Texts(instruction) is not [var source, _]
                    || !source.StartsWith(loaded[..1], StringComparison.OrdinalIgnoreCase)
                    || !TryStateConstant(i, source, start, out var value)
                    || value < 0 || value >= maxEntries || verify && !HasOnlyConstant(i, source, value))
                {
                    return null;
                }

                states.Add((int)value);
            }

            return states.Count > 1 && states.Max() == states.Count - 1 && backEdges.IsSubsetOf(states)
                ? states.Count : null;
        }

        // The provisional extent makes the case edges known. Complete the predecessor
        // graph and verify the reaching index and every store, including hoisted values.
        public bool VerifyBoundedEdges(TableShape shape, IEnumerable<ulong> targets, IReadOnlyList<DecodedInstruction> block)
        {
            if (!_indexByAddress.TryGetValue(shape.BranchAddress, out var dispatch)
                || shape.BoundedIndexLoad is not { } load || shape.TableRegister is null)
            {
                return false;
            }

            var missing = new HashSet<int>();
            foreach (var address in targets)
            {
                if (!_indexByAddress.TryGetValue(address, out var index))
                {
                    return false;
                }

                if (!_jumpsTo.TryGetValue(index, out var sources) || !sources.Contains(dispatch))
                {
                    missing.Add(index);
                }
            }

            var trial = missing.Count == 0 ? this : new InstructionFlow(this, dispatch, missing);
            if (trial.PageAddressReaching(load, shape.TableRegister) != shape.TableAddress
                || !ProvesBranchDependency(block, shape.IndexLoadPosition, shape.AddPosition, shape.IsAbsolutePointer,
                    shape.EntryWidth, shape.JumpBase == 0 ? null : shape.JumpBase, trial)
                || IndexRegister(block[shape.IndexLoadPosition]) is not { } indexRegister)
            {
                return false;
            }

            return shape.RequiresStateProof
                ? trial.StateCount(load, indexRegister, shape.EntryCount, verify: true) == shape.EntryCount
                : MaskedEntryCount(block, shape.IndexLoadPosition, indexRegister, trial, shape.EntryCount) == shape.EntryCount;
        }

        private bool HasOnlyConstant(int store, string register, long expected)
        {
            if (register is "wzr" or "xzr")
            {
                return expected == 0;
            }

            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(store);
            var defined = false;
            while (pending.TryPop(out var index))
            {
                if (!seen.Add(index))
                {
                    continue;
                }

                if (index == _entry || seen.Count > MaximumVisited)
                {
                    return false;
                }

                var reached = false;
                foreach (var predecessor in Predecessors(index))
                {
                    reached = true;
                    var instruction = _instructions[predecessor];
                    if (RegisterNumber(register) is not (>= 19 and <= 29)
                        && Arm64InstructionClassifier.Classify(instruction) is Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.IndirectCall)
                    {
                        return false;
                    }

                    if (!WritesRegister(instruction, register))
                    {
                        pending.Push(predecessor);
                        continue;
                    }

                    if (instruction.NormalizedMnemonic is not ("mov" or "movz" or "movn")
                        || !TryResolveRegisterConstant(_instructions, predecessor + 1, register, out var value)
                        || value != expected)
                    {
                        return false;
                    }

                    defined = true;
                }

                if (!reached)
                {
                    return false;
                }
            }

            return defined;
        }

        private bool TryStateConstant(int store, string register, int load, out long value)
        {
            value = 0;
            if (register is "wzr" or "xzr")
            {
                return true;
            }

            if (TryResolveRegisterConstant(_instructions, store, register, out value, _jumpsTo.ContainsKey))
            {
                return true;
            }

            // Callee-saved initializers can be hoisted above the dispatch loop.
            if (RegisterNumber(register) is not (>= 19 and <= 29))
            {
                return false;
            }

            for (var i = store - 1; i >= 0; i--)
            {
                if (WritesRegister(_instructions[i], register))
                {
                    // Test the definition itself. The following loop header may have incoming edges.
                    return i < load && TryResolveRegisterConstant(_instructions, i + 1, register, out value,
                        index => index <= i && _jumpsTo.ContainsKey(index));
                }
            }

            return false;
        }
    }

    private static bool HasIndependentTableExtent(IBinaryImage image, ulong table, int width, int count)
    {
        if (!SafeNumerics.TryAddUInt64(table, (ulong)width * (ulong)count, out var end)
            || !image.IsReadOnlyVirtualAddress(table) || !image.IsReadOnlyVirtualAddress(end - 1))
        {
            return false;
        }

        if (image.Symbols.Any(symbol => symbol.VirtualAddress == table && symbol.Size == end - table)
            || image.Sections.Any(section => section.VirtualAddress <= table && end - section.VirtualAddress == section.Size))
        {
            return true;
        }

        // With stripped symbols, the next table can be delimited by a separately guarded
        // dispatch. Only decode windows whose ADRP actually addresses the candidate page.
        foreach (var range in image.ExecutableMemoryRanges)
        {
            if (!range.IsReadable || range.FileSize > int.MaxValue
                || !image.TryReadBytes(range.VirtualAddress, (int)range.FileSize, out var code))
            {
                continue;
            }

            var span = code.Span;
            for (var i = 0; i <= span.Length - 4; i += 4)
            {
                var word = BinaryPrimitives.ReadUInt32LittleEndian(span[i..]);
                if ((word & 0x9F000000U) != 0x90000000U)
                {
                    continue;
                }

                var pc = range.VirtualAddress + (ulong)i;
                var pages = ((int)(word << 8) >> 11 & ~3) | (int)((word >> 29) & 3);
                if (unchecked((pc & ~0xfffUL) + (ulong)((long)pages << 12)) != (end & ~0xfffUL))
                {
                    continue;
                }

                if (ReferencesGuardedTable(span[i..], pc, end, (int)(word & 31)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool ReferencesGuardedTable(ReadOnlySpan<byte> code, ulong pc, ulong address, int pageRegister)
    {
        var added = false;
        var guarded = false;
        for (var i = 4; i <= code.Length - 4 && i <= 256; i += 4)
        {
            var word = BinaryPrimitives.ReadUInt32LittleEndian(code[i..]);
            var flow = RawArm64Decoder.ClassifyControlFlow(word, pc + (ulong)i, out _);
            if (flow == RawControlFlow.IndirectBranch)
            {
                if (!added || !guarded)
                {
                    return false;
                }

                using var decoder = new CapstoneArm64Decoder();
                var window = decoder.Decode(code[..(i + 4)], pc).Instructions;
                return Match(window) is { BoundedIndexLoad: null } shape && shape.TableAddress == address;
            }

            if (flow is not (RawControlFlow.None or RawControlFlow.ConditionalBranch))
            {
                break;
            }

            guarded |= (word & 0xFF00001FU) is 0x54000008U or 0x54000002U;
            added |= (word & 0xFFC00000U) == 0x91000000U
                && (word >> 5 & 31) == pageRegister && (word >> 10 & 0xfff) == (address & 0xfff);
        }

        return false;
    }
}
