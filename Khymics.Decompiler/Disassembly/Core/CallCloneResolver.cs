using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// il2cpp 给跨编译单元内联准备的 <c>_inline</c> 小方法，clang 没内联时留在调用方单元里的本地副本：不在方法指针表里，
/// 按值的结构体摊成标量和栈实参传（<c>Matrix4x4.TRS</c> 的副本收 s0..s7 加栈上两格）。调用点没有签名可依，实参排不回去。
/// 这种副本是直线代码（开帧、几条搬运、一次转调、收尾），按机器码并进调用方：<c>bl</c> 换成跳到副本，<c>ret</c> 换成跳回下一条。
/// 之后和 clang 自己内联的一样走帧变量恢复，转调的私有包装由 PublicWrapper 认回公开方法。
/// </summary>
public interface ICallCloneResolver
{
    /// <param name="call">调用点的 <c>bl</c>。</param>
    /// <param name="copy">这个方法里第几次并同一个副本：各份占不同的地址。</param>
    /// <param name="branch">换掉 <c>bl</c> 的跳转。</param>
    /// <param name="body">副本的指令，<c>ret</c> 已换成跳回调用点的下一条。</param>
    bool TryResolve(DecodedInstruction call, int copy, out DecodedInstruction branch, out ImmutableArray<DecodedInstruction> body);
}

public sealed class ImageCallCloneResolver(
    IBinaryImage image,
    IInstructionDecoder decoder,
    IMethodBoundaryProvider methods,
    Func<ulong, bool> isBound,
    ImmutableHashSet<ulong> noReturn,
    IUnwindReader? unwindReader = null) : ICallCloneResolver
{
    public ImageCallCloneResolver(
        ElfImage image,
        IInstructionDecoder decoder,
        IMethodBoundaryProvider methods,
        Func<ulong, bool> isBound,
        ImmutableHashSet<ulong> noReturn)
        : this((IBinaryImage)image, decoder, methods, isBound, noReturn, null)
    {
    }

    private const ulong MaximumBytes = 256;
    // 与 InstructionSubstitutions.IslandBase (1<<44) 和 TailUnmerging (1<<48) 完全隔离的独立合成地址带：[1<<45, 1<<48)。
    private const ulong CloneBase = 1UL << 45;
    private const ulong CopyStride = 1UL << 40;
    private const int MaximumCopies = 224;

    private readonly IUnwindReader _unwindReader = unwindReader ?? new BinaryUnwindReader();
    private readonly Dictionary<ulong, ImmutableArray<DecodedInstruction>> _clones = [];
    private readonly Lock _gate = new();
    private IReadOnlyDictionary<ulong, ulong>? _functions;

    public bool TryResolve(DecodedInstruction call, int copy, out DecodedInstruction branch, out ImmutableArray<DecodedInstruction> body)
    {
        branch = call;
        body = [];
        if (Arm64InstructionClassifier.GetTarget(call) is not { } target)
        {
            return false;
        }

        ImmutableArray<DecodedInstruction> clone;
        lock (_gate)
        {
            if (!_clones.TryGetValue(target, out clone))
            {
                clone = Decode(target);
                _clones[target] = clone;
            }
        }

        if (clone.IsEmpty || copy < 0 || copy >= MaximumCopies)
        {
            return false;
        }

        var shift = CloneBase + ((ulong)copy * CopyStride);
        var back = call.NextAddress;
        body = [.. clone.Select(instruction => Arm64InstructionClassifier.Classify(instruction) == Arm64FlowInstructionKind.Return
            ? AsBranch(instruction, back) with { Address = instruction.Address + shift }
            : instruction with { Address = instruction.Address + shift })];
        branch = AsBranch(call, target + shift);
        return true;
    }

    private static DecodedInstruction AsBranch(DecodedInstruction instruction, ulong target) =>
        instruction with
        {
            Mnemonic = "b",
            Operands = [Operand.ImmediateValue(unchecked((long)target))],
            OperandText = $"#0x{target:x}",
            BranchTarget = target,
            RawWord = null
        };

    private ImmutableArray<DecodedInstruction> Decode(ulong target)
    {
        if (image.Architecture != BinaryArchitecture.AArch64
            || noReturn.Contains(target)
            || isBound(target)
            || methods.TryGetMethod(target, out var boundary) && boundary.StartAddress == target)
        {
            return [];
        }

        _functions ??= _unwindReader.ReadFunctionBounds(image);
        if (!_functions.TryGetValue(target, out var end) || end <= target || end - target > MaximumBytes)
        {
            return [];
        }

        byte[] bytes;
        try
        {
            bytes = image.ReadBytes(target, checked((int)(end - target))).ToArray();
        }
        catch (InvalidDataException)
        {
            return [];
        }

        var decoded = decoder.Decode(bytes, target).Instructions;
        var managedCalls = 0;
        for (var index = 0; index < decoded.Length; index++)
        {
            switch (Arm64InstructionClassifier.Classify(decoded[index]))
            {
                case Arm64FlowInstructionKind.Normal:
                    break;
                case Arm64FlowInstructionKind.DirectCall
                    when Arm64InstructionClassifier.GetTarget(decoded[index]) is { } callee
                        && methods.TryGetMethod(callee, out var called)
                        && called.StartAddress == callee:
                    managedCalls++;
                    break;
                case Arm64FlowInstructionKind.Return when index == decoded.Length - 1:
                    break;
                default:
                    return [];
            }
        }

        // 转调到表里的方法才说明这是托管代码的副本；运行时自己的 C++ 小函数不碰。
        return managedCalls > 0 && decoded.Length > 0 && Arm64InstructionClassifier.Classify(decoded[^1]) == Arm64FlowInstructionKind.Return
            ? WithoutOwnFrame(decoded)
            : [];
    }

    /// <summary>
    /// 副本自己开的帧摊到调用方的 sp 下面：sp 在调用方里全程不变，帧变量恢复才认得出同一个帧（方法中间改 sp 之后，后面所有帧读都对不上之前的写）。
    /// <c>sub sp, sp, #N</c> / <c>add sp, sp, #N</c> 成 nop，<c>[sp, #k]</c> 成 <c>[sp, #k - N]</c>（k ≥ N 正好是调用方传的栈实参）。
    /// 跳过开头的 BTI/PAC 序言提示并中和副本内的 PAC 签名/验签（避免破坏调用方 x30）；若副本在调用前向自身帧内写了出参栈槽（非被调方保存寄存器、
    /// 非取址局部缓冲、非跨调用溢出），重定位到 sp 下方会破坏被调方从 [sp, #0] 读栈实参，拒绝并入。形状对不上（不止一次调整 sp、收帧后再访栈、别的读法）也不并。
    /// </summary>
    private static ImmutableArray<DecodedInstruction> WithoutOwnFrame(ImmutableArray<DecodedInstruction> decoded)
    {
        var openingIndex = 0;
        while (openingIndex < decoded.Length && IsPrologueHint(decoded[openingIndex]))
        {
            openingIndex++;
        }

        if (openingIndex >= decoded.Length)
        {
            return [];
        }

        var frame = FrameOpening(decoded[openingIndex]);
        if (frame > 0 && HasOutgoingStackArguments(decoded, openingIndex, frame))
        {
            return [];
        }

        var closed = frame == 0;
        var body = ImmutableArray.CreateBuilder<DecodedInstruction>(decoded.Length);
        for (var index = 0; index < decoded.Length; index++)
        {
            var instruction = decoded[index];
            if (IsPrologueOrEpilogueHint(instruction))
            {
                body.Add(instruction with { Mnemonic = "nop", Operands = [], OperandText = null, RawWord = null });
                continue;
            }

            if (index == openingIndex && frame != 0 && IsStackAdjust(instruction, "sub", frame)
                || frame != 0 && !closed && index > openingIndex && IsStackAdjust(instruction, "add", frame))
            {
                closed |= index > openingIndex;
                body.Add(instruction with { Mnemonic = "nop", Operands = [], OperandText = null, RawWord = null });
                continue;
            }

            if (!instruction.Operands.Any(MentionsStackPointer))
            {
                body.Add(instruction);
                continue;
            }

            if (frame != 0 && closed)
            {
                return [];
            }

            if (Rebased(instruction, frame, ref closed) is not { } rebased)
            {
                return [];
            }

            body.Add(rebased);
        }

        return closed ? body.ToImmutable() : [];
    }

    private static bool IsPrologueHint(DecodedInstruction instruction) =>
        instruction.NormalizedMnemonic is "bti" or "paciasp" or "pacibsp" or "nop";

    private static bool IsPrologueOrEpilogueHint(DecodedInstruction instruction) =>
        instruction.NormalizedMnemonic is "bti" or "paciasp" or "pacibsp" or "autiasp" or "autibsp" or "xpaclri";

    /// <summary>
    /// 检测带自身栈帧的副本是否向被调方传递了栈上实参：
    /// 在直接调用前向 <c>[sp, #m]</c>（<c>0 ≤ m &lt; frame</c>）写入的非被调方保存槽位，既未被副本在调用后读回，
    /// 也没有非帧指针的 <c>add/mov xR, sp, #k</c>（<c>0 ≤ k ≤ m</c>）对其取址，则为传给被调方的出参栈槽，不能将帧重定位到调用方 sp 之下。
    /// </summary>
    private static bool HasOutgoingStackArguments(ImmutableArray<DecodedInstruction> decoded, int openingIndex, long frame)
    {
        var lastCall = -1;
        for (var i = decoded.Length - 1; i >= openingIndex; i--)
        {
            if (Arm64InstructionClassifier.Classify(decoded[i]) == Arm64FlowInstructionKind.DirectCall)
            {
                lastCall = i;
                break;
            }
        }

        if (lastCall < 0)
        {
            return false;
        }

        var addressTaken = new List<(int Index, long Offset)>();
        for (var i = openingIndex; i < lastCall; i++)
        {
            var instruction = decoded[i];
            var mnemonic = instruction.NormalizedMnemonic;
            if (mnemonic == "add"
                && instruction.Operands is [{ Register: { Class: RegisterClass.GeneralPurpose, Index: not 29 } }, { Register.Class: RegisterClass.StackPointer }, { Immediate: { } offset }]
                && offset >= 0 && offset < frame)
            {
                addressTaken.Add((i, offset));
            }
            else if (mnemonic == "mov"
                && instruction.Operands is [{ Register: { Class: RegisterClass.GeneralPurpose, Index: not 29 } }, { Register.Class: RegisterClass.StackPointer }])
            {
                addressTaken.Add((i, 0));
            }
        }

        for (var i = openingIndex; i < lastCall; i++)
        {
            var instruction = decoded[i];
            var mnemonic = instruction.NormalizedMnemonic;
            if (!IsStackStore(mnemonic) || !TryGetFrameSlotRanges(instruction, frame, out var storeRanges))
            {
                continue;
            }

            var nextCall = -1;
            for (var c = i + 1; c <= lastCall; c++)
            {
                if (Arm64InstructionClassifier.Classify(decoded[c]) == Arm64FlowInstructionKind.DirectCall)
                {
                    nextCall = c;
                    break;
                }
            }

            if (nextCall < 0)
            {
                continue;
            }

            foreach (var (slotStart, slotEnd) in storeRanges)
            {
                if (slotStart < 0 || slotStart >= frame)
                {
                    continue;
                }

                if (addressTaken.Any(taken => taken.Index < nextCall && taken.Offset <= slotStart))
                {
                    continue;
                }

                var reloaded = false;
                var overwrittenAfterCall = false;
                var passedNextCall = false;
                for (var k = i + 1; k < decoded.Length; k++)
                {
                    if (k == nextCall)
                    {
                        passedNextCall = true;
                        continue;
                    }

                    var later = decoded[k];
                    var laterMnemonic = later.NormalizedMnemonic;
                    if (IsStackLoad(laterMnemonic)
                        && TryGetFrameSlotRanges(later, frame, out var loadRanges)
                        && loadRanges.Any(r => r.Start < slotEnd && slotStart < r.End))
                    {
                        reloaded = true;
                        break;
                    }

                    if (passedNextCall
                        && IsStackStore(laterMnemonic)
                        && TryGetFrameSlotRanges(later, frame, out var overwriteRanges)
                        && overwriteRanges.Any(r => r.Start < slotEnd && slotStart < r.End))
                    {
                        overwrittenAfterCall = true;
                        break;
                    }
                }

                if (!reloaded || overwrittenAfterCall)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsStackStore(string mnemonic) =>
        mnemonic is "str" or "stp" or "stur" or "strb" or "strh" or "sturb" or "sturh" or "stnp" or "stlr" or "stlrb" or "stlrh" or "stlur" or "sttr" or "sttrb" or "sttrh";

    private static bool IsStackLoad(string mnemonic) =>
        mnemonic is "ldr" or "ldp" or "ldur" or "ldrb" or "ldrh" or "ldurb" or "ldurh" or "ldrsb" or "ldrsh" or "ldrsw" or "ldursb" or "ldursh" or "ldursw" or "ldnp" or "ldpsw" or "ldtr" or "ldtrb" or "ldtrh" or "ldtrsb" or "ldtrsh" or "ldtrsw";

    private static bool TryGetFrameSlotRanges(DecodedInstruction instruction, long frame, out List<(long Start, long End)> ranges)
    {
        ranges = [];
        var memIndex = -1;
        for (var i = 0; i < instruction.Operands.Length; i++)
        {
            if (instruction.Operands[i].Memory is { Base.Class: RegisterClass.StackPointer, Index: null })
            {
                memIndex = i;
                break;
            }
        }

        if (memIndex < 1)
        {
            return false;
        }

        var memory = instruction.Operands[memIndex].Memory!;
        long baseOffset;
        if (memory.WriteBack && !memory.PostIndexed && memory.Displacement == -frame)
        {
            baseOffset = 0;
        }
        else if (memory.PostIndexed)
        {
            baseOffset = 0;
        }
        else if (!memory.WriteBack && !memory.PostIndexed)
        {
            baseOffset = memory.Displacement;
        }
        else
        {
            return false;
        }

        var mnemonic = instruction.NormalizedMnemonic;
        var slotSize = mnemonic switch
        {
            var m when m.EndsWith('b') => 1,
            var m when m.EndsWith('h') => 2,
            "ldpsw" or "ldrsw" or "ldursw" or "ldtrsw" => 4,
            _ => instruction.Operands[0].Register?.Width is > 0 and var w ? Math.Max(1, w / 8) : 8
        };
        for (var lane = 0; lane < memIndex; lane++)
        {
            var start = baseOffset + (lane * slotSize);
            ranges.Add((start, start + slotSize));
        }

        return true;
    }

    /// <summary>开帧的大小：第一条是 <c>sub sp, sp, #N</c> 或 <c>[sp, #-N]!</c>；不开帧为 0。</summary>
    private static long FrameOpening(DecodedInstruction first)
    {
        if (first.NormalizedMnemonic == "sub"
            && first.Operands is [{ Register.Class: RegisterClass.StackPointer }, { Register.Class: RegisterClass.StackPointer }, { Immediate: { } size }])
        {
            return size;
        }

        return first.Operands.FirstOrDefault(operand => operand.Memory is { WriteBack: true, PostIndexed: false, Base.Class: RegisterClass.StackPointer, Displacement: < 0 })
            is { Memory.Displacement: var displacement }
                ? -displacement
                : 0;
    }

    private static bool IsStackAdjust(DecodedInstruction instruction, string mnemonic, long frame) =>
        instruction.NormalizedMnemonic == mnemonic
        && instruction.Operands is [{ Register.Class: RegisterClass.StackPointer }, { Register.Class: RegisterClass.StackPointer }, { Immediate: { } size }]
        && size == frame;

    private static bool MentionsStackPointer(Operand operand) =>
        operand.Register is { Class: RegisterClass.StackPointer }
        || operand.Memory?.Base is { Class: RegisterClass.StackPointer }
        || operand.Memory?.Index is { Class: RegisterClass.StackPointer };

    private static DecodedInstruction? Rebased(DecodedInstruction instruction, long frame, ref bool closed)
    {
        // `add x0, sp, #k` 取帧上一格的地址。
        if (instruction.NormalizedMnemonic == "add"
            && instruction.Operands is [{ Register.Class: not RegisterClass.StackPointer } target, { Register.Class: RegisterClass.StackPointer } stack, { Immediate: { } offset } amount])
        {
            return instruction with
            {
                Mnemonic = offset >= frame ? "add" : "sub",
                Operands = [target, stack, Operand.ImmediateValue(Math.Abs(offset - frame))],
                OperandText = null,
                RawWord = null
            };
        }

        if (instruction.NormalizedMnemonic == "mov"
            && instruction.Operands is [{ Register.Class: not RegisterClass.StackPointer } copy, { Register.Class: RegisterClass.StackPointer } source])
        {
            return instruction with
            {
                Mnemonic = "sub",
                Operands = [copy, source, Operand.ImmediateValue(frame)],
                OperandText = null,
                RawWord = null
            };
        }

        var operands = ImmutableArray.CreateBuilder<Operand>(instruction.Operands.Length);
        for (var i = 0; i < instruction.Operands.Length; i++)
        {
            var operand = instruction.Operands[i];
            if (operand.Register is { Class: RegisterClass.StackPointer })
            {
                return null;
            }

            if (operand.Memory is not { Base.Class: RegisterClass.StackPointer, Index: null } memory)
            {
                operands.Add(operand);
                continue;
            }

            // ARM64 post-index `[sp], #N` 的 `#N` 既可能折在 memory.Displacement，也可能作为紧随其后的独立 Immediate 操作数。
            var postDelta = memory.Displacement;
            var consumeNextImmediate = false;
            if (memory.PostIndexed
                && postDelta == 0
                && i + 1 < instruction.Operands.Length
                && instruction.Operands[i + 1] is { Kind: OperandKind.Immediate, Immediate: { } trailing })
            {
                postDelta = trailing;
                consumeNextImmediate = true;
            }

            // `[sp, #-N]!` 开帧，`[sp], #N` 收帧：这两种写法的位置都是帧底（调用方 sp - N）。
            var displacement = memory switch
            {
                { WriteBack: true, PostIndexed: false } when memory.Displacement == -frame => -frame,
                { PostIndexed: true } when postDelta == frame => -frame,
                { WriteBack: false, PostIndexed: false } => memory.Displacement - frame,
                _ => (long?)null
            };
            if (displacement is not { } moved)
            {
                return null;
            }

            closed |= memory.PostIndexed;
            operands.Add(operand with { Memory = memory with { Displacement = moved, WriteBack = false, PostIndexed = false } });
            if (consumeNextImmediate)
            {
                i++;
            }
        }

        return instruction with { Operands = operands.ToImmutable(), OperandText = null, RawWord = null };
    }
}
