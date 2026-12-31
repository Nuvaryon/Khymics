using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// ARM32（A32 + Thumb-2）跳转表解析器：
/// 支持 Thumb-2 <c>tbb</c>/<c>tbh</c>、ARM/Thumb <c>add pc, pc, rN, lsl #2</c>（直接分支槽）、
/// <c>ldr pc, [pc, rN, lsl #2]</c> / <c>ldr rT, [rBase, rN, lsl #2]; bx rT</c>（32 位指针表），
/// 以及 PIC 偏移表（<c>ldr* rE, [rBase, rN, ...]; add pc, pc, rE</c> / <c>add rB, rB, rBase; bx rB</c>）。
/// </summary>
public sealed class Arm32JumpTableResolver(IBinaryImage image) : IJumpTableResolver
{
    public const int DefaultMaxJumpTableEntries = 65536;

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null) =>
        TryResolve(_image, blockInstructions, method, methodInstructions, DefaultMaxJumpTableEntries);

    public DecodedJumpTable? TryResolve(
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries) =>
        TryResolve(_image, blockInstructions, method, methodInstructions, maxEntries);

    public static DecodedJumpTable? TryResolve(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> blockInstructions,
        MethodBoundary method,
        IReadOnlyList<DecodedInstruction>? methodInstructions = null,
        int maxEntries = DefaultMaxJumpTableEntries)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(blockInstructions);
        ArgumentNullException.ThrowIfNull(method);
        if (maxEntries <= 0 || blockInstructions.Count == 0)
        {
            return null;
        }

        var shape = Match(image, blockInstructions, methodInstructions, maxEntries);
        if (shape is null || shape.EntryCount <= 0 || shape.EntryCount > maxEntries)
        {
            return null;
        }

        var cases = ImmutableArray.CreateBuilder<(long Case, ulong Target)>(shape.EntryCount);
        if (shape.IsDirectBranchSlots)
        {
            if (shape.JumpBase < method.StartAddress || shape.JumpBase >= method.EndAddress)
            {
                return null;
            }

            var maxMethodEntries = (method.EndAddress - shape.JumpBase) / (ulong)shape.EntryScale;
            if ((ulong)shape.EntryCount > maxMethodEntries)
            {
                return null;
            }

            var decoder = new Arm32InstructionDecoder(
                shape.IsThumb ? Arm32DecodeMode.ForceThumb : Arm32DecodeMode.ForceArm,
                image.IsLittleEndian);
            for (var index = 0; index < shape.EntryCount; index++)
            {
                var slotAddress = shape.JumpBase + (ulong)index * (ulong)shape.EntryScale;
                var target = slotAddress;
                if (image.TryReadBytes(slotAddress, shape.EntryScale, out var slotBytes))
                {
                    var decoded = decoder.Decode(slotBytes.Span, slotAddress, 1);
                    if (decoded.Instructions.Length == 1
                        && decoded.Instructions[0].BranchTarget is { } dest
                        && (dest & ~1UL) >= method.StartAddress
                        && (dest & ~1UL) < method.EndAddress)
                    {
                        target = dest & ~1UL;
                    }
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }
        else if (shape.IsPointerTable)
        {
            if (!TryValidateTableRange(image, shape.TableAddress, shape.EntryCount, 4))
            {
                return null;
            }

            for (var index = 0; index < shape.EntryCount; index++)
            {
                var slotAddress = shape.TableAddress + (ulong)index * 4UL;
                if (!TryReadPointer32(image, slotAddress, out var rawTarget))
                {
                    return null;
                }

                var target = rawTarget & ~1UL;
                if (target < method.StartAddress || target >= method.EndAddress)
                {
                    return null;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }
        else
        {
            if (!TryValidateTableRange(image, shape.TableAddress, shape.EntryCount, shape.EntryWidth))
            {
                return null;
            }

            byte[] entries;
            try
            {
                entries = image.ReadBytes(shape.TableAddress, shape.EntryCount * shape.EntryWidth).ToArray();
            }
            catch (InvalidDataException)
            {
                return null;
            }

            for (var index = 0; index < shape.EntryCount; index++)
            {
                var entry = ReadEntry(entries, index * shape.EntryWidth, shape.EntryWidth, shape.SignedEntries, image.IsLittleEndian);
                var computed = (Int128)shape.JumpBase + (Int128)entry * shape.EntryScale;
                if (computed < 0 || computed > ulong.MaxValue)
                {
                    return null;
                }

                var target = ((ulong)computed) & ~1UL;
                if (target < method.StartAddress || target >= method.EndAddress)
                {
                    return null;
                }

                cases.Add((index + shape.CaseBias, target));
            }
        }

        return cases.Count == 0
            ? null
            : new DecodedJumpTable(shape.BranchAddress, shape.TableAddress, cases.ToImmutable());
    }

    private sealed record Arm32TableShape(
        ulong BranchAddress,
        ulong TableAddress,
        ulong JumpBase,
        int EntryCount,
        long CaseBias,
        int EntryWidth,
        int EntryScale,
        bool SignedEntries,
        bool IsPointerTable,
        bool IsDirectBranchSlots,
        bool IsThumb);

    private static Arm32TableShape? Match(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> block,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        int maxEntries)
    {
        var branchIndex = block.Count - 1;
        var branch = block[branchIndex];
        var (branchOp, branchCond) = Arm32InstructionFlowClassifier.SplitMnemonic(branch.NormalizedMnemonic);
        var isThumb = branch.Size == 2 || (branch.RawWord is { } rw && (rw >> 16) is >= 0xE800);

        // Find bound & bias from preceding cmp + conditional branch or conditional suffix on the dispatch itself
        if (!TryFindBoundAndBias(block, branchIndex, branchCond, methodInstructions, branch.Address, maxEntries, out var entryCount, out var bias, out var idxRegName))
        {
            return null;
        }

        // 1) Thumb-2 TBB / TBH
        if (branchOp is "tbb" or "tbh")
        {
            var mem = branch.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
            if (mem?.Base is null || mem.Index is null)
            {
                return null;
            }

            if (idxRegName is not null && !string.Equals(mem.Index.CanonicalName, idxRegName, StringComparison.OrdinalIgnoreCase))
            {
                return null;
            }

            var pcBase = ResolvePcBase(branch);
            var tableAddr = mem.Base.Index == 15
                ? pcBase
                : ResolveBaseRegisterValue(image, block, branchIndex, mem.Base.CanonicalName, methodInstructions);
            if (tableAddr is not { } resolvedTable)
            {
                return null;
            }

            return new Arm32TableShape(
                branch.Address,
                resolvedTable,
                pcBase,
                entryCount,
                bias,
                EntryWidth: branchOp == "tbh" ? 2 : 1,
                EntryScale: 2,
                SignedEntries: false,
                IsPointerTable: false,
                IsDirectBranchSlots: false,
                IsThumb: true);
        }

        // 2) `addls pc, pc, rIdx, lsl #2` / `add pc, pc, rIdx, lsl #2` (direct branch slots)
        if (branchOp == "add"
            && branch.Operands.Length >= 3
            && branch.Operands[0].Register?.Index == 15
            && branch.Operands[1].Register?.Index == 15
            && branch.Operands[2].Register is { } addIdxReg)
        {
            if (idxRegName is not null && !string.Equals(addIdxReg.CanonicalName, idxRegName, StringComparison.OrdinalIgnoreCase))
            {
                return null;
            }

            var pcBase = branch.Size == 2 ? branch.Address + 4UL : branch.Address + 8UL;
            var mod = branch.Operands.Length >= 4 ? branch.Operands[3].Modifier : OperandModifier.None;
            if (mod.Kind == OperandShiftKind.Lsl && mod.Amount == 2)
            {
                return new Arm32TableShape(
                    branch.Address,
                    pcBase,
                    pcBase,
                    entryCount,
                    bias,
                    EntryWidth: 4,
                    EntryScale: 4,
                    SignedEntries: false,
                    IsPointerTable: false,
                    IsDirectBranchSlots: true,
                    IsThumb: branch.Size == 2);
            }
        }

        // 3) `ldrls pc, [pc, rIdx, lsl #2]` / `ldr pc, [rT, rIdx, lsl #2]`
        if (branchOp == "ldr"
            && branch.Operands.Length >= 2
            && branch.Operands[0].Register?.Index == 15
            && branch.Operands[1].Memory is { Base: { } ldrBase, Index: { } ldrIdx } ldrMem
            && ldrMem.Shift == 2)
        {
            if (idxRegName is not null && !string.Equals(ldrIdx.CanonicalName, idxRegName, StringComparison.OrdinalIgnoreCase))
            {
                return null;
            }

            var tableAddr = ldrBase.Index == 15
                ? (branch.Size == 4 && branch.Facts?.ContainsKey("pc-base") != true ? branch.Address + 8UL : ResolvePcBase(branch))
                : ResolveBaseRegisterValue(image, block, branchIndex, ldrBase.CanonicalName, methodInstructions);
            if (tableAddr is not { } resolvedTable)
            {
                return null;
            }

            return new Arm32TableShape(
                branch.Address,
                resolvedTable,
                resolvedTable,
                entryCount,
                bias,
                EntryWidth: 4,
                EntryScale: 4,
                SignedEntries: false,
                IsPointerTable: true,
                IsDirectBranchSlots: false,
                IsThumb: isThumb);
        }

        // 4) Indirect `bx rTarget` or `mov pc, rTarget`:
        //    (a) `ldr rTarget, [rT, rIdx, lsl #2]; bx rTarget` (32-bit pointer table)
        //    (b) `ldr*/ldrb/ldrh/ldrsh rE, [rT, rIdx, ...]; add rTarget, rE, rT (or pc); bx rTarget` (PIC offset table)
        if (branchOp is "bx" or "mov")
        {
            var targetReg = branchOp == "bx"
                ? branch.Operands.FirstOrDefault()?.Register
                : (branch.Operands.Length >= 2 ? branch.Operands[1].Register : null);
            if (targetReg is null)
            {
                return null;
            }

            // Look back in block for definition of targetReg
            for (var i = branchIndex - 1; i >= 0; i--)
            {
                var ins = block[i];
                var (op, _) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
                if (op is "ldr" && ins.Operands.Length >= 2 && ins.Operands[0].Register?.CanonicalName == targetReg.CanonicalName
                    && ins.Operands[1].Memory is { Base: { } tblBase, Index: { } tblIdx, Shift: 2 })
                {
                    if (idxRegName is not null && !string.Equals(tblIdx.CanonicalName, idxRegName, StringComparison.OrdinalIgnoreCase))
                    {
                        return null;
                    }

                    var tblAddr = tblBase.Index == 15
                        ? ResolvePcBase(ins)
                        : ResolveBaseRegisterValue(image, block, i, tblBase.CanonicalName, methodInstructions);
                    if (tblAddr is not { } resolvedTbl)
                    {
                        return null;
                    }

                    return new Arm32TableShape(
                        branch.Address,
                        resolvedTbl,
                        resolvedTbl,
                        entryCount,
                        bias,
                        EntryWidth: 4,
                        EntryScale: 4,
                        SignedEntries: false,
                        IsPointerTable: true,
                        IsDirectBranchSlots: false,
                        IsThumb: isThumb);
                }

                if (op == "add" && ins.Operands.Length >= 3 && ins.Operands[0].Register?.CanonicalName == targetReg.CanonicalName)
                {
                    // Check `add targetReg, rOffset, rBase` or `add targetReg, rBase, rOffset`
                    var op1 = ins.Operands[1].Register;
                    var op2 = ins.Operands[2].Register;
                    if (op1 is null || op2 is null)
                    {
                        return null;
                    }

                    for (var j = i - 1; j >= 0; j--)
                    {
                        var loadIns = block[j];
                        var (loadOp, _) = Arm32InstructionFlowClassifier.SplitMnemonic(loadIns.NormalizedMnemonic);
                        if (loadOp is not ("ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh"))
                        {
                            continue;
                        }

                        var loadedReg = loadIns.Operands.FirstOrDefault()?.Register;
                        var mem = loadIns.Operands.FirstOrDefault(o => o.Kind == OperandKind.Memory)?.Memory;
                        if (loadedReg is null || mem?.Base is null || mem.Index is null)
                        {
                            continue;
                        }

                        string? baseRegName = null;
                        if (string.Equals(loadedReg.CanonicalName, op1.CanonicalName, StringComparison.OrdinalIgnoreCase))
                        {
                            baseRegName = op2.CanonicalName;
                        }
                        else if (string.Equals(loadedReg.CanonicalName, op2.CanonicalName, StringComparison.OrdinalIgnoreCase))
                        {
                            baseRegName = op1.CanonicalName;
                        }

                        if (baseRegName is null)
                        {
                            continue;
                        }

                        if (idxRegName is not null && !string.Equals(mem.Index.CanonicalName, idxRegName, StringComparison.OrdinalIgnoreCase))
                        {
                            return null;
                        }

                        var entryWidth = loadOp switch
                        {
                            "ldrb" or "ldrsb" => 1,
                            "ldrh" or "ldrsh" => 2,
                            _ => 4
                        };
                        var signed = loadOp is "ldrsb" or "ldrsh";
                        var tblAddr = mem.Base.Index == 15
                            ? ResolvePcBase(loadIns)
                            : ResolveBaseRegisterValue(image, block, j, mem.Base.CanonicalName, methodInstructions);
                        var jumpBase = string.Equals(baseRegName, "pc", StringComparison.OrdinalIgnoreCase)
                            ? ResolvePcBase(ins)
                            : ResolveBaseRegisterValue(image, block, i, baseRegName, methodInstructions);
                        if (tblAddr is not { } resolvedTbl || jumpBase is not { } resolvedJumpBase)
                        {
                            return null;
                        }

                        var addShift = ins.Operands.Length >= 4 ? ins.Operands[3].Modifier : OperandModifier.None;
                        var scale = addShift.Kind == OperandShiftKind.Lsl ? (1 << addShift.Amount) : 1;

                        return new Arm32TableShape(
                            branch.Address,
                            resolvedTbl,
                            resolvedJumpBase,
                            entryCount,
                            bias,
                            entryWidth,
                            scale,
                            signed,
                            IsPointerTable: false,
                            IsDirectBranchSlots: false,
                            IsThumb: isThumb);
                    }

                    return null;
                }

                if (string.Equals(ins.Operands.FirstOrDefault()?.Register?.CanonicalName, targetReg.CanonicalName, StringComparison.OrdinalIgnoreCase))
                {
                    break;
                }
            }
        }

        return null;
    }

    private static bool TryFindBoundAndBias(
        IReadOnlyList<DecodedInstruction> block,
        int branchIndex,
        ConditionCode inlineCond,
        IReadOnlyList<DecodedInstruction>? methodInstructions,
        ulong branchAddress,
        int maxEntries,
        out int entryCount,
        out long bias,
        out string? indexRegister)
    {
        entryCount = 0;
        bias = 0;
        indexRegister = null;

        // 1) Look for `cmp rIdx, #imm` in current block before branchIndex
        ConditionCode? guardCond = inlineCond is not (ConditionCode.None or ConditionCode.Al) ? inlineCond : null;
        for (var i = branchIndex - 1; i >= 0; i--)
        {
            var ins = block[i];
            var (op, cond) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
            if (op == "b" && cond is not (ConditionCode.None or ConditionCode.Al))
            {
                guardCond ??= cond;
                continue;
            }

            if (op == "cmp" && ins.Operands.Length >= 2 && ins.Operands[0].Register is { } cmpReg)
            {
                if (TryExtractBoundValue(block, i, ins.Operands[1], out var bound))
                {
                    var effectiveGuard = guardCond ?? ConditionCode.Ls;
                    if (TryBoundToCount(bound, effectiveGuard, inlineCond is not (ConditionCode.None or ConditionCode.Al), maxEntries, out entryCount))
                    {
                        indexRegister = cmpReg.CanonicalName;
                        bias = ComputeBias(block, i, indexRegister);
                        return true;
                    }
                }

                return false;
            }
        }

        // 2) Fallback: predecessor block in methodInstructions ending with `cmp rIdx, #imm` + conditional branch to branchAddress
        if (methodInstructions is not null)
        {
            for (var i = 1; i < methodInstructions.Count; i++)
            {
                var br = methodInstructions[i];
                var (brOp, brCond) = Arm32InstructionFlowClassifier.SplitMnemonic(br.NormalizedMnemonic);
                if (brOp == "b" && brCond is not (ConditionCode.None or ConditionCode.Al)
                    && (br.BranchTarget is { } dest && (dest & ~1UL) == branchAddress || br.NextAddress == branchAddress))
                {
                    var cmpIdx = i - 1;
                    while (cmpIdx > 0)
                    {
                        var (prevOp, _) = Arm32InstructionFlowClassifier.SplitMnemonic(methodInstructions[cmpIdx].NormalizedMnemonic);
                        if (prevOp == "nop" || prevOp.StartsWith("it", StringComparison.Ordinal))
                        {
                            cmpIdx--;
                            continue;
                        }

                        break;
                    }

                    var cmp = methodInstructions[cmpIdx];
                    var (cmpOp, _) = Arm32InstructionFlowClassifier.SplitMnemonic(cmp.NormalizedMnemonic);
                    if (cmpOp == "cmp" && cmp.Operands.Length >= 2 && cmp.Operands[0].Register is { } cmpReg
                        && TryExtractBoundValue(methodInstructions, cmpIdx, cmp.Operands[1], out var bound))
                    {
                        var takenToSwitch = br.BranchTarget is { } d && (d & ~1UL) == branchAddress;
                        if (TryBoundToCount(bound, brCond, takenToSwitch, maxEntries, out entryCount))
                        {
                            indexRegister = cmpReg.CanonicalName;
                            bias = ComputeBias(methodInstructions, cmpIdx, indexRegister);
                            return true;
                        }
                    }
                }
            }
        }

        return false;
    }

    private static bool TryExtractBoundValue(
        IReadOnlyList<DecodedInstruction> instructions,
        int index,
        Operand op,
        out long bound)
    {
        bound = 0;
        if (op.Kind == OperandKind.Immediate && op.Immediate is { } imm)
        {
            bound = imm;
            return true;
        }

        if (op.Kind == OperandKind.Register && op.Register is { } reg)
        {
            return TryResolveConstantRegister(instructions, index, reg.CanonicalName, out bound);
        }

        return false;
    }

    private static bool TryBoundToCount(
        long bound,
        ConditionCode cond,
        bool takenIsInBounds,
        int maxEntries,
        out int entryCount)
    {
        entryCount = 0;
        if (bound < 0)
        {
            return false;
        }

        // If the branch goes to the switch when `cond` holds (e.g. `bls`/`addls`), inclusive bounds (`ls`/`le`) mean `bound + 1` entries, exclusive (`cc`/`lo`/`lt`) mean `bound`.
        // If the branch goes to default when `cond` holds (e.g. `cmp r0, #N; bhi default`), `hi`/`gt` means `bound + 1` entries, `hs`/`cs`/`ge` means `bound`.
        long count = (cond, takenIsInBounds) switch
        {
            (ConditionCode.Ls or ConditionCode.Le, true) => bound + 1,
            (ConditionCode.Cc or ConditionCode.Lt, true) => bound,
            (ConditionCode.Hi or ConditionCode.Gt, false) => bound + 1,
            (ConditionCode.Cs or ConditionCode.Ge, false) => bound,
            _ => -1
        };
        if (count <= 0 || count > maxEntries)
        {
            return false;
        }

        entryCount = (int)count;
        return true;
    }

    private static long ComputeBias(
        IReadOnlyList<DecodedInstruction> instructions,
        int compareIndex,
        string regName)
    {
        var current = regName;
        for (var i = compareIndex - 1; i >= 0; i--)
        {
            var ins = instructions[i];
            var flow = Arm32InstructionFlowClassifier.Instance.Classify(ins);
            if (flow != MachineFlowKind.Normal)
            {
                return 0;
            }

            if (ins.Operands.Length == 0 || !string.Equals(ins.Operands[0].Register?.CanonicalName, current, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var (op, _) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
            if (op is "sub" or "subs" or "subw" && ins.Operands.Length >= 3 && ins.Operands[2].Immediate is { } subImm)
            {
                return subImm;
            }

            if (op is "add" or "adds" or "addw" && ins.Operands.Length >= 3 && ins.Operands[2].Immediate is { } addImm)
            {
                return -addImm;
            }

            if (op is "mov" or "movs" && ins.Operands.Length >= 2 && ins.Operands[1].Register is { } srcReg)
            {
                current = srcReg.CanonicalName;
                continue;
            }

            return 0;
        }

        return 0;
    }

    private static bool TryResolveConstantRegister(
        IReadOnlyList<DecodedInstruction> instructions,
        int beforeIndex,
        string regName,
        out long value)
    {
        value = 0;
        ulong? high16 = null;
        for (var i = beforeIndex - 1; i >= 0; i--)
        {
            var ins = instructions[i];
            if (ins.Operands.Length == 0 || !string.Equals(ins.Operands[0].Register?.CanonicalName, regName, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var (op, _) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
            if (op == "movt" && ins.Operands.Length >= 2 && ins.Operands[1].Immediate is { } tImm)
            {
                high16 = (ulong)(tImm & 0xFFFF) << 16;
                continue;
            }

            if (op is "movw" or "mov" or "movs" && ins.Operands.Length >= 2 && ins.Operands[1].Immediate is { } imm)
            {
                var combined = (high16 ?? 0UL) | (ulong)(uint)imm;
                value = (long)combined;
                return true;
            }

            return false;
        }

        return false;
    }

    private static ulong? ResolveBaseRegisterValue(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> block,
        int beforeIndex,
        string regName,
        IReadOnlyList<DecodedInstruction>? methodInstructions)
    {
        if (ResolveBaseRegisterInList(image, block, beforeIndex, regName) is { } found)
        {
            return found;
        }

        if (methodInstructions is not null)
        {
            var targetAddr = block[beforeIndex].Address;
            for (var i = 0; i < methodInstructions.Count; i++)
            {
                if (methodInstructions[i].Address == targetAddr)
                {
                    return ResolveBaseRegisterInList(image, methodInstructions, i, regName);
                }
            }
        }

        return null;
    }

    private static ulong? ResolveBaseRegisterInList(
        IBinaryImage image,
        IReadOnlyList<DecodedInstruction> instructions,
        int beforeIndex,
        string regName)
    {
        ulong? movtHigh = null;
        ulong? picPcAddend = null;
        for (var i = beforeIndex - 1; i >= 0; i--)
        {
            var ins = instructions[i];
            if (ins.Operands.Length == 0 || !string.Equals(ins.Operands[0].Register?.CanonicalName, regName, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var (op, _) = Arm32InstructionFlowClassifier.SplitMnemonic(ins.NormalizedMnemonic);
            if (op == "adr" && ins.Operands.Length >= 2 && ins.Operands[1].Immediate is { } adrTarget)
            {
                return unchecked((ulong)adrTarget);
            }

            if (op == "movt" && ins.Operands.Length >= 2 && ins.Operands[1].Immediate is { } tImm)
            {
                movtHigh = (ulong)(tImm & 0xFFFF) << 16;
                continue;
            }

            if (op is "movw" or "mov" && ins.Operands.Length >= 2 && ins.Operands[1].Immediate is { } imm)
            {
                var val = (movtHigh ?? 0UL) | (ulong)(uint)imm;
                return picPcAddend is { } pc ? unchecked(val + pc) : val;
            }

            if (op == "add"
                && ins.Operands.Length >= 3
                && ins.Operands[1].Register?.CanonicalName == regName
                && ins.Operands[2].Register?.Index == 15)
            {
                picPcAddend = ResolvePcBase(ins);
                continue;
            }

            if (op == "ldr"
                && ins.Operands.Length >= 2
                && ins.Operands[1].Memory is { Base.Index: 15 } litMem)
            {
                var litAddr = unchecked((ulong)((long)ResolvePcBase(ins) + litMem.Displacement));
                if (TryReadPointer32(image, litAddr, out var val))
                {
                    return picPcAddend is { } pc ? unchecked(val + pc) : val;
                }

                return null;
            }

            return null;
        }

        return null;
    }

    private static ulong ResolvePcBase(DecodedInstruction ins)
    {
        if (ins.Facts is not null
            && ins.Facts.TryGetValue("pc-base", out var pcText)
            && pcText.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(pcText.AsSpan(2), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var parsed))
        {
            return parsed;
        }

        return ins.Size == 2 ? (ins.Address + 4UL) & ~3UL : ins.Address + 8UL;
    }

    private static bool TryReadPointer32(IBinaryImage image, ulong address, out ulong value)
    {
        if (image.TryGetRelocationTarget(address, out value))
        {
            return true;
        }

        if (image.TryReadUInt32(address, out var raw))
        {
            value = raw;
            return true;
        }

        value = 0;
        return false;
    }

    private static bool TryValidateTableRange(
        IBinaryImage image,
        ulong tableAddress,
        int entryCount,
        int entryWidth)
    {
        if (entryCount <= 0 || entryWidth <= 0)
        {
            return false;
        }

        ulong? remaining = null;
        foreach (var section in image.Sections)
        {
            if (section.VirtualAddress != 0
                && section.Size > 0
                && !section.IsNoBits
                && tableAddress >= section.VirtualAddress
                && tableAddress - section.VirtualAddress < section.Size)
            {
                remaining = section.Size - (tableAddress - section.VirtualAddress);
                break;
            }
        }

        if (remaining is null)
        {
            foreach (var segment in image.ReadableMemoryRanges)
            {
                if (segment.IsReadable && segment.ContainsFileAddress(tableAddress))
                {
                    remaining = segment.FileSize - (tableAddress - segment.VirtualAddress);
                    break;
                }
            }
        }

        return remaining is { } available && (ulong)entryCount <= available / (ulong)entryWidth;
    }

    private static long ReadEntry(byte[] entries, int offset, int width, bool signed, bool littleEndian) =>
        width switch
        {
            1 => signed ? (sbyte)entries[offset] : entries[offset],
            2 => littleEndian
                ? (signed ? BinaryPrimitives.ReadInt16LittleEndian(entries.AsSpan(offset, 2)) : BinaryPrimitives.ReadUInt16LittleEndian(entries.AsSpan(offset, 2)))
                : (signed ? BinaryPrimitives.ReadInt16BigEndian(entries.AsSpan(offset, 2)) : BinaryPrimitives.ReadUInt16BigEndian(entries.AsSpan(offset, 2))),
            _ => littleEndian
                ? (signed ? BinaryPrimitives.ReadInt32LittleEndian(entries.AsSpan(offset, 4)) : BinaryPrimitives.ReadUInt32LittleEndian(entries.AsSpan(offset, 4)))
                : (signed ? BinaryPrimitives.ReadInt32BigEndian(entries.AsSpan(offset, 4)) : BinaryPrimitives.ReadUInt32BigEndian(entries.AsSpan(offset, 4)))
        };
}
