using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class AlgebraicSimplificationPass : ISsaPass
{
    public string Name => "algebraic-simplification";

    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Constants;

    public bool Run(SsaPassContext context)
    {
        var changed = false;
        context.RewriteOperations((_, operation) =>
        {
            var normalized = NormalizeInputs(context, operation);
            var replacement = IdentityInput(context, normalized);
            if (replacement is { } input)
            {
                changed = true;
                return normalized with
                {
                    Opcode = MachineOpcode.Copy,
                    Inputs = [input],
                    PhiInputs = []
                };
            }

            if (!normalized.Inputs.SequenceEqual(operation.Inputs))
            {
                changed = true;
            }

            return normalized;
        });
        return changed;
    }

    private static SsaOperation NormalizeInputs(SsaPassContext context, SsaOperation operation)
    {
        // invert-rhs 是 ARM 的 bic/orn/eon：a & ~b 不能换成 b & ~a。
        // 按 SSA 编号交换之后，IL2CPP 的 `bic w, #1, flag`（也就是 !flag）
        // 会变成 flag & ~1，对 0/1 恒为 0。
        // 第二源带移位 / 扩展修饰时 a + (b << k) 不能换成 b + (a << k)：修饰只写在 operand-text 里，跟着第二个位置走。
        // vector-mask-replicated 是 NEON 向量立即数按位指令（如 `bic v4.2s, #0x80, lsl #24`），Inputs[0] 固定是向量寄存器、Inputs[1] 固定是复制掩码立即数，交换会导致降层误对掩码常量自身做位运算而丢弃原向量！
        if (!IsCommutative(operation.Opcode)
            || operation.Inputs.Length != 2
            || InvertsRightHandSide(context, operation)
            || IsReplicatedVectorMask(context, operation)
            || RegisterOperandModifier.Has(operation, context.Method.Abi))
        {
            return operation;
        }

        return operation.Inputs[0].Id <= operation.Inputs[1].Id
            ? operation
            : operation with
            {
                Inputs = ImmutableArray.Create(operation.Inputs[1], operation.Inputs[0])
            };
    }

    private static SsaValueId? IdentityInput(
        SsaPassContext context,
        SsaOperation operation)
    {
        // 带修饰的第二源不是它的寄存器值：`add x, xzr, xm, lsl #3` 不等于 xm；
        // 向量复制掩码（64/128 位按 lane 复制）也不能按标量全 1 规则消去。
        if (InvertsRightHandSide(context, operation)
            || IsReplicatedVectorMask(context, operation)
            || RegisterOperandModifier.Has(operation, context.Method.Abi))
        {
            return null;
        }

        if (operation.Inputs.Length == 2 && operation.Inputs[0] == operation.Inputs[1])
        {
            return operation.Opcode is MachineOpcode.And or MachineOpcode.Or
                ? operation.Inputs[0]
                : null;
        }

        if (operation.Inputs.Length != 2)
        {
            return null;
        }

        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")
            ?? context.SourceOf(operation)?.Attributes.GetValueOrDefault("mnemonic");
        var isWideningMultiply = mnemonic is "smull" or "umull";
        var left = operation.Inputs[0];
        var right = operation.Inputs[1];
        var leftConstant = context.Constants.GetValueOrDefault(left);
        var rightConstant = context.Constants.GetValueOrDefault(right);
        var hasLeft = context.Constants.ContainsKey(left);
        var hasRight = context.Constants.ContainsKey(right);
        return operation.Opcode switch
        {
            MachineOpcode.Add or MachineOpcode.Or or MachineOpcode.Xor
                when hasLeft && leftConstant == 0 => right,
            MachineOpcode.Add or MachineOpcode.Or or MachineOpcode.Xor
                when hasRight && rightConstant == 0 => left,
            MachineOpcode.Subtract
                when mnemonic is not ("mneg" or "smnegl" or "umnegl" or "msub" or "smsubl" or "umsubl")
                    && hasRight && rightConstant == 0 => left,
            MachineOpcode.Multiply
                when !isWideningMultiply && hasLeft && leftConstant == 1 => right,
            MachineOpcode.Multiply
                when !isWideningMultiply && hasRight && rightConstant == 1 => left,
            MachineOpcode.ShiftLeft
                or MachineOpcode.LogicalShiftRight
                or MachineOpcode.ArithmeticShiftRight
                when hasRight && rightConstant == 0 => left,
            MachineOpcode.And when hasLeft && IsAllOnes(context, operation, right, leftConstant) => right,
            MachineOpcode.And when hasRight && IsAllOnes(context, operation, left, rightConstant) => left,
            _ => null
        };
    }

    private static bool IsAllOnes(
        SsaPassContext context,
        SsaOperation operation,
        SsaValueId other,
        ulong constant)
    {
        var width = context.Method.Values[other].Width;
        if (operation.Outputs.Length == 1)
        {
            width = Math.Max(width, context.Method.Values[operation.Outputs[0]].Width);
        }

        var mask = width is > 0 and < 64 ? (1UL << width) - 1 : ulong.MaxValue;
        return constant == mask;
    }

    private static bool IsCommutative(MachineOpcode opcode) =>
        opcode is MachineOpcode.Add or MachineOpcode.Multiply
            or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor;

    private static bool InvertsRightHandSide(SsaPassContext context, SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("invert-rhs", "false") == "true"
        || context.SourceOf(operation)?.Attributes.GetValueOrDefault("invert-rhs", "false")
            == "true";

    private static bool IsReplicatedVectorMask(SsaPassContext context, SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("vector-mask-replicated", "false") == "true"
        || context.SourceOf(operation)?.Attributes.GetValueOrDefault("vector-mask-replicated", "false")
            == "true";
}
