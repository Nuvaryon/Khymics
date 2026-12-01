using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化收尾时算一次位（<see cref="IntegerBitsFolding"/>）：代入之后才连到一起的掩码与窄值、移位（<c>t = x &amp; m; y = t &lt;&lt; 8</c> 在语义层是两句），
/// 以及到这里还没被别的趟认走的位域指令——按手册写成移位与掩码之后，大部分掩码都是空操作。
/// </summary>
public sealed class StructuredIntegerBitsPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        // 只写过一次的局部（ref / out 实参、值类型接收者上的调用都按两次算）按那次写的值的类型判高位。
        var census = StructuredComponentwiseVectorPass.Count(body);
        var definitions = census.Values
            .Where(pair => census.Writes.GetValueOrDefault(pair.Key) == 1)
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        return StructuredExpressionMap.Map(body, expression =>
            IntegerBitsFolding.Rewrite(
                expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ubfx" or "arm64.sbfx" or "arm64.ubfiz" or "arm64.sbfiz" or "arm64.bfi" or "arm64.bfxil" } bitfield
                && Arm64BitfieldSemantics.Lower(bitfield) is { } lowered
                    ? lowered
                    : expression,
                definitions));
    }
}
