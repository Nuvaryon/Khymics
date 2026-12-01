using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class PieceSubpieceSimplificationPass : ISsaPass
{
    public string Name => "piece-subpiece";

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
        var replacements = new Dictionary<OperationId, SsaValueId>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Piece
                && operation.Inputs.Length == 1
                && operation.Outputs.Length == 1)
            {
                replacements[operation.SourceOperation] = operation.Inputs[0];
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

            var outputWidth = context.Method.Values[operation.Outputs[0]].Width;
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
            if (offset == 0 && context.Method.Values[input].Width == outputWidth)
            {
                replacements[operation.SourceOperation] = input;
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
                replacements[operation.SourceOperation] = selected;
            }
        }

        if (replacements.Count == 0)
        {
            return false;
        }

        context.RewriteOperations((_, operation) =>
            replacements.TryGetValue(operation.SourceOperation, out var input)
                ? operation with
                {
                    Opcode = MachineOpcode.Copy,
                    Inputs = [input],
                    PhiInputs = []
                }
                : operation);
        return true;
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

        var source = context.SourceOf(operation);
        var text = source?.Attributes.FirstOrDefault(pair =>
            pair.Key.Equals("offset", StringComparison.OrdinalIgnoreCase)
            || pair.Key.Equals("subpiece.offset", StringComparison.OrdinalIgnoreCase)).Value;
        return int.TryParse(text, out var offset) ? offset : -1;
    }
}
