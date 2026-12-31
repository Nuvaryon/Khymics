using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class PieceSubpieceSimplificationPass : ISsaPass
{
    public string Name => "piece-subpiece";

    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Constants;

    public bool Run(SsaPassContext context)
    {
        var producers = new Dictionary<SsaValueId, SsaOperation>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var output in operation.Outputs)
            {
                producers.TryAdd(output, operation);
            }
        }

        var replacements = new Dictionary<SsaValueId, SsaValueId>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Piece
                && operation.Inputs.Length == 1
                && operation.Outputs.Length == 1)
            {
                replacements[operation.Outputs[0]] = operation.Inputs[0];
                continue;
            }

            // `dup vd.4s, vn.s[i]` 也是 Subpiece，但目的寄存器的每一条 lane 都是
            // 那个元素。lane 0 的偏移是 0、宽度又和源寄存器一样，不能收成整颗拷贝。
            // `smov`（sign-extend="true"）和窄 `umov`（element-width < outputWidth）做符号/零扩展，也不能收成原样拷贝。
            if (operation.Opcode != MachineOpcode.Subpiece
                || operation.Inputs.Length == 0
                || operation.Outputs.Length != 1
                || operation.Attributes?.GetValueOrDefault("vector-splat") == "true")
            {
                continue;
            }

            var outputId = operation.Outputs[0];
            var outputWidth = context.Method.Values[outputId].Width;
            var isSignExtendingSubpiece = operation.Attributes?.GetValueOrDefault("sign-extend") == "true"
                || context.SourceOf(operation)?.Attributes.GetValueOrDefault("sign-extend") == "true";
            var elementWidthText = operation.Attributes?.GetValueOrDefault("element-width")
                ?? context.SourceOf(operation)?.Attributes.GetValueOrDefault("element-width");
            var narrowsElement = int.TryParse(elementWidthText, out var elementWidth)
                && elementWidth > 0
                && elementWidth < outputWidth;
            if (isSignExtendingSubpiece || narrowsElement)
            {
                continue;
            }

            var offset = Offset(context, operation);
            var input = operation.Inputs[0];
            var isHigh64Preserve = operation.Attributes?.GetValueOrDefault("clobbers-high64-preserve") == "true";
            if (offset == 0
                && (context.Method.Values[input].Width == outputWidth
                    || (isHigh64Preserve && FitsPreservedLowBits(context, producers, input, outputWidth))))
            {
                replacements[outputId] = input;
                continue;
            }

            if (offset >= 0
                && producers.TryGetValue(input, out var piece)
                && piece.Opcode == MachineOpcode.Piece
                && piece.Attributes?.GetValueOrDefault("vector-insert") != "true"
                && piece.Attributes?.GetValueOrDefault("preserve-other-bits") != "true"
                && context.SourceOf(piece)?.Attributes.GetValueOrDefault("preserve-other-bits") != "true"
                && SelectPiece(context, piece, offset * 8, outputWidth) is { } selected)
            {
                replacements[outputId] = selected;
            }
        }

        if (replacements.Count == 0)
        {
            return false;
        }

        context.RewriteOperations((_, operation) =>
            operation.Outputs.Length == 1 && replacements.TryGetValue(operation.Outputs[0], out var input)
                ? operation with
                {
                    Opcode = MachineOpcode.Copy,
                    Inputs = [input],
                    PhiInputs = [],
                    Attributes = ImmutableDictionary<string, string>.Empty
                }
                : operation);
        return true;
    }

    /// <summary>
    /// AAPCS64 <c>clobbers-high64-preserve</c> 保留 <c>v8..v15</c> 的低 <paramref name="preservedBits"/> 位（64 位）并抹掉高位。
    /// 若输入本身位宽不超过保留位宽（例如 32 位 <c>s8</c> 或 64 位 <c>d8</c>），或其 <c>Phi/Copy</c> 等值网的所有非自环源头位宽均不超过保留位宽
    /// （拷贝传播消掉 <c>mov v8.16b, v9.16b</c> 后遗留的宽 <c>Phi</c>），则高 64 位原本就不承载有效信息，该 <c>Subpiece</c> 精确等价于恒等拷贝。
    /// 入口 128 位参数、调用 128 位返回或真实 128 位访存/SIMD 运算不满足该判据，仍保留 <c>Subpiece</c> 交由语义层按 ABI 分量处理。
    /// </summary>
    private static bool FitsPreservedLowBits(
        SsaPassContext context,
        IReadOnlyDictionary<SsaValueId, SsaOperation> producers,
        SsaValueId root,
        int preservedBits)
    {
        if (!context.Method.Values.TryGetValue(root, out var rootValue) || rootValue.Width <= 0)
        {
            return false;
        }

        if (rootValue.Width <= preservedBits)
        {
            return true;
        }

        var visited = new HashSet<SsaValueId>();
        var work = new Queue<SsaValueId>();
        work.Enqueue(root);
        var hasLeaf = false;
        while (work.Count > 0)
        {
            var current = work.Dequeue();
            if (!visited.Add(current))
            {
                continue;
            }

            if (!context.Method.Values.TryGetValue(current, out var val) || val.Width <= 0)
            {
                return false;
            }

            if (val.Width <= preservedBits)
            {
                hasLeaf = true;
                continue;
            }

            if (!producers.TryGetValue(current, out var producer))
            {
                return false;
            }

            if (producer.Opcode == MachineOpcode.Phi && producer.PhiInputs.Length > 0)
            {
                foreach (var phiInput in producer.PhiInputs)
                {
                    work.Enqueue(phiInput.Value);
                }

                continue;
            }

            if (producer.Opcode == MachineOpcode.Copy
                && producer.Inputs.Length == 1
                && producer.Attributes?.GetValueOrDefault("vector-splat") != "true")
            {
                work.Enqueue(producer.Inputs[0]);
                continue;
            }

            return false;
        }

        return hasLeaf;
    }

    private static SsaValueId? SelectPiece(
        SsaPassContext context,
        SsaOperation piece,
        int bitOffset,
        int outputWidth)
    {
        var cursor = 0;
        for (var index = piece.Inputs.Length - 1; index >= 0; --index)
        {
            var input = piece.Inputs[index];
            var width = context.Method.Values[input].Width;
            if (cursor == bitOffset && width == outputWidth)
            {
                return input;
            }

            cursor += width;
        }

        return null;
    }

    private static int Offset(SsaPassContext context, SsaOperation operation)
    {
        if (operation.Inputs.Length > 1
            && context.Constants.TryGetValue(operation.Inputs[1], out var constant)
            && constant <= int.MaxValue)
        {
            return (int)constant;
        }

        var directText = operation.Attributes?.FirstOrDefault(pair =>
            pair.Key.Equals("offset", StringComparison.OrdinalIgnoreCase)
            || pair.Key.Equals("subpiece.offset", StringComparison.OrdinalIgnoreCase)).Value;
        if (int.TryParse(directText, out var directOffset))
        {
            return directOffset;
        }

        var source = context.SourceOf(operation);
        var text = source?.Attributes.FirstOrDefault(pair =>
            pair.Key.Equals("offset", StringComparison.OrdinalIgnoreCase)
            || pair.Key.Equals("subpiece.offset", StringComparison.OrdinalIgnoreCase)).Value;
        return int.TryParse(text, out var offset) ? offset : -1;
    }
}
