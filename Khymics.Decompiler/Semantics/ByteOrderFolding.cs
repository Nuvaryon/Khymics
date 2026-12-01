using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>rev</c> / <c>rev16</c> / <c>rev32</c> 是纯粹的字节换位。源码里基本是按字节拼的大端读：<c>(b[i] &lt;&lt; 8) | b[i + 1]</c> 被 clang 并成
/// <c>ldrh w8, [p]; lsl w8, w8, #16; rev w8, w8</c>（blockdefenders ChapterCompletionList.Deserialize）。
/// 操作数每个字节的来源都看得出时，按换位后的位置把字节重新拼起来；看不出时写成同义的 <c>BinaryPrimitives.ReverseEndianness</c>（rev）或掩码移位（rev16）。
/// 只沿本块里单赋值的局部往回看，中间隔着调用或写就不再往回（数组元素可能变了）。
/// </summary>
internal static class ByteOrderFolding
{
    private static readonly TypeKey BinaryPrimitives = new("mscorlib.dll", "System.Buffers.Binary", "BinaryPrimitives");

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(IsReversal))
        {
            return method;
        }

        var writes = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                writes[target.Id] = writes.GetValueOrDefault(target.Id) + 1;
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var known = new Dictionary<int, SemanticExpression>();
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionMap.Map(statement, node => IsReversal(node) ? Fold((SemanticExpression.RuntimeIntrinsic)node, known) ?? node : node);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    && writes.GetValueOrDefault(local.Id) == 1
                    && IsPureOverBytes(value))
                {
                    known[local.Id] = value;
                }
                else if (next is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var pure } || !AsyncStateMachineGraph.IsSideEffectFree(pure))
                {
                    known.Clear();
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsReversal(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.rev" or "arm64.rev16" or "arm64.rev32", Arguments: [{ Type: TypeConstraint.Integer { Width: 32 or 64 } }] };

    private static bool IsPureOverBytes(SemanticExpression value) =>
        value is SemanticExpression.ArrayElement
            or SemanticExpression.Binary { Operator: "<<" or "|" or "&" or ">>u" }
            or SemanticExpression.Local
            or SemanticExpression.Constant;

    private static SemanticExpression? Fold(SemanticExpression.RuntimeIntrinsic reversal, Dictionary<int, SemanticExpression> known)
    {
        var operand = reversal.Arguments[0];
        var width = ((TypeConstraint.Integer)operand.Type).Width / 8;
        var result = new TypeConstraint.Integer(width * 8, Signedness.Signed, reversal.Evidence);
        if (Bytes(operand, width, known, 0) is { } bytes)
        {
            var reversed = new SemanticExpression?[width];
            var group = reversal.Name switch { "arm64.rev16" => 2, "arm64.rev32" => 4, _ => width };
            for (var at = 0; at < width; at++)
            {
                reversed[at / group * group + group - 1 - at % group] = bytes[at];
            }

            return Assemble(reversed, result, reversal.Evidence);
        }

        return reversal.Name == "arm64.rev"
            ? new SemanticExpression.Call(
                new MethodKey(BinaryPrimitives, "ReverseEndianness"),
                "ReverseEndianness",
                null,
                [operand],
                CallDispatch.Direct,
                result,
                reversal.Evidence)
            : null;
    }

    /// <summary>值从低到高每个字节的来源：null 是 0。来源不是字节（元素宽于一字节、常量非零）就认不出。</summary>
    private static SemanticExpression?[]? Bytes(SemanticExpression value, int width, Dictionary<int, SemanticExpression> known, int depth)
    {
        if (depth > 16)
        {
            return null;
        }

        switch (value)
        {
            case SemanticExpression.ArrayElement { Type: TypeConstraint.Integer { Width: 8 } } element:
                var single = new SemanticExpression?[width];
                single[0] = element;
                return single;
            case SemanticExpression.Local local when known.TryGetValue(local.Id, out var defined):
                return Bytes(defined, width, known, depth + 1);
            case SemanticExpression.Binary { Operator: "<<", Left: var left, Right: var count }
                when SemanticConstants.TryInt64(count, out var bits) && bits >= 0 && bits % 8 == 0 && Bytes(left, width, known, depth + 1) is { } shifted:
                var moved = new SemanticExpression?[width];
                for (var at = 0; at + bits / 8 < width; at++)
                {
                    moved[at + bits / 8] = shifted[at];
                }

                return moved;
            case SemanticExpression.Binary { Operator: "|", Left: var first, Right: var second }
                when Bytes(first, width, known, depth + 1) is { } low && Bytes(second, width, known, depth + 1) is { } high:
                var merged = new SemanticExpression?[width];
                for (var at = 0; at < width; at++)
                {
                    if (low[at] is not null && high[at] is not null)
                    {
                        return null;
                    }

                    merged[at] = low[at] ?? high[at];
                }

                return merged;
            default:
                return null;
        }
    }

    private static SemanticExpression? Assemble(SemanticExpression?[] bytes, TypeConstraint.Integer type, Evidence.EvidenceSet evidence)
    {
        SemanticExpression? assembled = null;
        for (var at = bytes.Length - 1; at >= 0; at--)
        {
            if (bytes[at] is not { } piece)
            {
                continue;
            }

            var positioned = at == 0
                ? piece
                : new SemanticExpression.Binary("<<", piece, new SemanticExpression.Constant((long)(at * 8), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence), type, evidence);
            assembled = assembled is null
                ? positioned
                : new SemanticExpression.Binary("|", assembled, positioned, type, evidence);
        }

        return assembled;
    }
}
