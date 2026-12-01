using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 折叠趟的自检：结果里新出现了“在 this 上调用当前方法自己”的直接调用，说明把方法自己的体
/// 认成了内联副本（例如分析 <c>Clear()</c> 本身时把它的体折成 <c>this.Clear()</c>），那是无限递归。
/// </summary>
internal static class SelfCallGuard
{
    public static bool Introduced(SemanticMethod before, SemanticMethod after) =>
        Count(after) > Count(before);

    private static int Count(SemanticMethod method)
    {
        var self = method.Method;
        var count = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Call
                        {
                            Method: { } target,
                            Receiver: SemanticExpression.Parameter { Index: -1 },
                            Dispatch: CallDispatch.Direct
                        }
                        && string.Equals(target.Name, self.Name, StringComparison.Ordinal)
                        && TypeKey.SameDefinition(target.DeclaringType, self.DeclaringType))
                    {
                        count++;
                    }
                }
            }
        }

        return count;
    }
}
