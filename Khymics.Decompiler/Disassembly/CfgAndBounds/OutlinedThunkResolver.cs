using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 解析"外联指令岛"：链接器把方法里放不下的一两条指令挪到远处，用一条 <c>b</c> 跳过去、
/// 再跳回原处的下一条。目标不在方法范围内，但控制流一定会回来，所以它不是尾调用。
/// </summary>
public interface IOutlinedThunkResolver
{
    bool TryResolve(
        ulong branchTarget,
        ulong methodStart,
        ulong methodEnd,
        out ImmutableArray<DecodedInstruction> instructions);
}

public sealed class ImageOutlinedThunkResolver(
    IBinaryImage image,
    IInstructionDecoder decoder,
    int maximumInstructions = 8) : IOutlinedThunkResolver
{
    public ImageOutlinedThunkResolver(
        ElfImage image,
        IInstructionDecoder decoder,
        int maximumInstructions = 8)
        : this((IBinaryImage)image, decoder, maximumInstructions)
    {
    }

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));
    private readonly IInstructionDecoder _decoder =
        decoder ?? throw new ArgumentNullException(nameof(decoder));
    private readonly Dictionary<(ulong Target, ulong Start), ImmutableArray<DecodedInstruction>>
        _cache = [];
    private readonly Lock _gate = new();

    public bool TryResolve(
        ulong branchTarget,
        ulong methodStart,
        ulong methodEnd,
        out ImmutableArray<DecodedInstruction> instructions)
    {
        if (_image.Architecture != BinaryArchitecture.AArch64)
        {
            instructions = [];
            return false;
        }

        lock (_gate)
        {
            if (!_cache.TryGetValue((branchTarget, methodStart), out var cached))
            {
                cached = Resolve(branchTarget, methodStart, methodEnd);
                _cache[(branchTarget, methodStart)] = cached;
            }

            instructions = cached;
            return !cached.IsEmpty;
        }
    }

    private ImmutableArray<DecodedInstruction> Resolve(
        ulong branchTarget,
        ulong methodStart,
        ulong methodEnd)
    {
        byte[] bytes = [];
        for (var count = maximumInstructions; count >= 1; count--)
        {
            if (_image.TryReadBytes(branchTarget, count * 4, out var mem))
            {
                bytes = mem.ToArray();
                break;
            }
        }

        if (bytes.Length == 0)
        {
            return [];
        }

        var decoded = _decoder.Decode(bytes, branchTarget).Instructions;
        var body = ImmutableArray.CreateBuilder<DecodedInstruction>();
        foreach (var instruction in decoded)
        {
            var kind = Arm64InstructionClassifier.Classify(instruction);
            if (kind == Arm64FlowInstructionKind.Normal)
            {
                // 岛里只允许纯直线指令；一旦出现调用或条件分支就不是简单的绕行。
                body.Add(instruction);
                continue;
            }

            if (kind == Arm64FlowInstructionKind.IndirectBranch
                && TryResolveLinkerVeneerTarget(body, instruction, out var veneerTarget)
                && veneerTarget >= methodStart
                && veneerTarget < methodEnd)
            {
                // AArch64 >128MB .text 链接器长跳转 veneer（adrp x16; add x16, x16, #off; br x16）：还原回直接跳转到目标地址。
                body.Add(DecodedInstruction.Create(
                    instruction.Address,
                    instruction.Size,
                    "b",
                    [Operand.ImmediateValue(unchecked((long)veneerTarget), $"0x{veneerTarget:X}")],
                    branchTarget: veneerTarget));
                return body.ToImmutable();
            }

            if (kind != Arm64FlowInstructionKind.DirectBranch
                || Arm64InstructionClassifier.GetTarget(instruction) is not { } back
                || back < methodStart
                || back >= methodEnd)
            {
                return [];
            }

            // 必须跳回本方法内部才算绕行；跳去别处就是普通尾调用，交回原逻辑处理。
            body.Add(instruction);
            return body.ToImmutable();
        }

        return [];
    }

    private static bool TryResolveLinkerVeneerTarget(
        ImmutableArray<DecodedInstruction>.Builder prelude,
        DecodedInstruction branch,
        out ulong target)
    {
        target = 0;
        if (branch.Operands.Length == 0 || branch.Operands[0].Register is not { Index: 16 or 17 } reg)
        {
            return false;
        }

        ulong? page = null;
        long addend = 0;
        foreach (var ins in prelude)
        {
            var m = ins.NormalizedMnemonic;
            if (m == "adrp" && ins.Operands is [{ Register: { } dst }, { Immediate: { } imm }] && dst.Index == reg.Index)
            {
                page = unchecked((ulong)imm);
            }
            else if (m == "add" && ins.Operands is [{ Register: { } dst2 }, { Register: { } src }, { Immediate: { } off }]
                && dst2.Index == reg.Index && src.Index == reg.Index)
            {
                addend += off;
            }
        }

        if (page is not { } p)
        {
            return false;
        }

        target = unchecked((ulong)((long)p + addend));
        return true;
    }
}
