using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化检查复用 CFG 的异常来源和副作用分析。
/// </summary>
internal static class StructuredCompilerCheck
{
    public static bool IsEmpty(StructuredStatement.Block? block)
    {
        if (block is null)
        {
            return true;
        }

        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested && IsEmpty(nested))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    public static bool IsNullLike(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0
        || expression is SemanticExpression.Constant { Value: null };

    public static bool IsCompilerFailPath(StructuredStatement.Block? block)
    {
        var path = new ExceptionPathFacts.Path();
        return block is not null && Append(block, ref path)
            && (path.Result.Synthetic || path.Result.Name == nameof(NullReferenceException));
    }

    // 嵌套的顺序块共享异常对象的别名，不允许存在能从外部跳进来的标签。
    private static bool Append(StructuredStatement.Block block, ref ExceptionPathFacts.Path path)
    {
        foreach (var statement in block.Statements)
        {
            var valid = statement switch
            {
                StructuredStatement.Semantic semantic => path.Append(semantic.Statement),
                StructuredStatement.Block nested => Append(nested, ref path),
                _ => false
            };
            if (!valid)
            {
                return false;
            }
        }

        return true;
    }
}
