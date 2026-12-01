using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 已经确定不为空的引用再判空：刚 <c>new</c> 出来的，或者这条路上已经调用过它、读过它的字段（是空那一步就抛了）。
/// <c>using (var c = new C()) …</c> 和 <c>foreach</c> 的 finally 模板带一句 <c>if (e != null)</c>，clang 看不穿分配函数和虚调用就留着，还把其中几条路穿线绕过去，
/// 结果 try 的正常出口一条进这句测试、一条直接进 <c>Dispose()</c>，各带一句自己的 return，和处理器里那份对不上，try/finally 收不回来（g4 AndroidTools.GetAdvertisingId、g3 IAPIntegrationCheck.IsGooglePlayTanglePopulated）。
/// 按前向分析（<see cref="NonNullFlow"/>，重新赋值、按引用交出都会丢事实；落地点只继承抛出之前的事实）确定了的测试换成直跳，只留必走的一臂。
/// </summary>
internal static class AllocatedNullTestFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var candidates = method.Blocks.Where(block => block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                && LambdaCacheCellFolding.TryNullTest(branch.Condition, out var tested, out _)
                && tested is SemanticExpression.Local)
            .ToList();
        if (candidates.Count == 0)
        {
            return method;
        }

        var flow = NonNullFlow.Compute(method, new HashSet<int>(), dereferenced: true);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in candidates)
        {
            var branch = (SemanticStatement.ConditionalBranch)block.Statements[^1];
            if (LambdaCacheCellFolding.TryNullTest(branch.Condition, out var tested, out var trueWhenNull)
                && flow.IsNonNullAtEnd(block, tested))
            {
                rewritten[block.Id] = block with
                {
                    Statements = block.Statements.SetItem(
                        block.Statements.Length - 1,
                        new SemanticStatement.Branch(trueWhenNull ? branch.FalseBlock : branch.TrueBlock, branch.Evidence))
                };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }
}
