using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 丢掉没有副作用的表达式语句。
///
/// il2cpp 常把一次转换单独落成语句：源码里的
/// <c>if ((int)arr[i] != 0)</c> 旁边多出 <c>op_Implicit(arr[i])</c>。
/// 发射层只能写成 <c>_ = (int)arr[i];</c>，用户不会这么写。
///
/// 只删纯读 / 纯转换。调用、分配、await 都留着——那可能是用户要的副作用。
/// 不绑类型名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredDiscardedValuePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(RewriteNested).Where(statement => !IsDiscarded(statement)));

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };

    private static bool IsDiscarded(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression { Value: { } value }
        } && IsSideEffectFree(value);

    private static bool IsSideEffectFree(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant
                or SemanticExpression.Local
                or SemanticExpression.Parameter => true,
            // 未绑定 live-in / caller-saved 残留是 ABI 的账，可以丢；别的 Unknown
            // 是没认出来的东西，可能带副作用，留着让读者看见。
            SemanticExpression.Unknown unknown => SemanticAbi.IsPlaceholder(unknown),
            SemanticExpression.Unary unary => IsSideEffectFree(unary.Operand),
            SemanticExpression.Binary binary =>
                IsSideEffectFree(binary.Left) && IsSideEffectFree(binary.Right),
            SemanticExpression.Field field =>
                field.Receiver is null || IsSideEffectFree(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsSideEffectFree(element.Array)
                && IsSideEffectFree(element.Index)
                && (element.Second is null || IsSideEffectFree(element.Second)),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Receiver: null,
                Arguments: [var converted]
            } => IsSideEffectFree(converted),
            // 内联访问器折回的读：机器码里是一次字段读，与 Field 同账。
            SemanticExpression.Call { Receiver: { } receiver } call
                when Semantics.InlinedAccessorPurity.IsPureLoad(call) => IsSideEffectFree(receiver),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when IsConversionOrType(intrinsic.Name)
                    && intrinsic.Arguments.All(IsSideEffectFree) => true,
            _ => false
        };

    private static bool IsConversionOrType(string name) =>
        name is "op_Implicit" or "op_Explicit" or "abi.return_cast"
            or "Default" or "Uninitialized"
            or "truncate" or "zero_extend" or "sign_extend"
            or "int_convert" or "uint_convert" or "float_convert" or "cast"
        || name.StartsWith("metadata.type:", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal);
}
