using System.Globalization;
using System.Text.RegularExpressions;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 一个方法里「从普通入口不可达」的块（<c>STR_CFG_UNREACHABLE</c>）按性质拆开数。
///
/// 只数那条诊断会把每一份带 try 的方法都算成「丢块」：落地点本来就只经异常边可达，
/// 绝大多数已经在 try/catch 或显式控制流里发出了。真正要盯的是经异常边可达、却没进输出的块；
/// 其余是两条边都到不了的孤儿，或者间接分支没解析、后继连不上的块，跟 try 结构无关。
/// </summary>
/// <param name="EmittedLanding">只经异常边可达，已发出（结构化 try 覆盖到，或显式控制流布局全部补上）。</param>
/// <param name="DroppedLanding">只经异常边可达，结构化结果里没有任何已覆盖的边碰到它——真丢。</param>
/// <param name="OrphanInExceptionMethod">带异常边的方法里，正常与异常边都到不了的死块。</param>
/// <param name="BehindUnresolvedIndirect">间接分支没解析出跳转表的方法里，到不了的块。</param>
/// <param name="OtherDead">其余到不了的块（已解析跳转表留下的孤儿等）。</param>
public sealed partial record UnreachableBlockCensus(
    int EmittedLanding,
    int DroppedLanding,
    int OrphanInExceptionMethod,
    int BehindUnresolvedIndirect,
    int OtherDead)
{
    /// <summary><see cref="ControlFlowGraph.Build"/> 给经异常边可达的不可达块写的那半句。</summary>
    private const string ExceptionReachableNote = "经 LSDA 异常边可达";

    public int Total =>
        EmittedLanding + DroppedLanding + OrphanInExceptionMethod + BehindUnresolvedIndirect + OtherDead;

    public static UnreachableBlockCensus Of(StructuredMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var landing = new List<int>();
        var dead = 0;
        foreach (var diagnostic in method.Diagnostics)
        {
            if (diagnostic.Code != "STR_CFG_UNREACHABLE"
                || BlockId().Match(diagnostic.Message) is not { Success: true } match)
            {
                continue;
            }

            if (diagnostic.Message.Contains(ExceptionReachableNote, StringComparison.Ordinal))
            {
                landing.Add(int.Parse(match.Groups[1].Value, CultureInfo.InvariantCulture));
            }
            else
            {
                dead++;
            }
        }

        var dropped = 0;
        if (method.Fallback == StructuringFallback.Structured && landing.Count > 0)
        {
            var touched = new HashSet<int>();
            foreach (var edge in method.EdgeCoverage?.CoveredEdges ?? [])
            {
                touched.Add(edge.Source);
                touched.Add(edge.Target);
            }

            dropped = landing.Count(id => !touched.Contains(id));
        }

        var indirect = method.Diagnostics.Any(item => item.Code == "STR_CFG_INDIRECT_UNRESOLVED");
        var exceptional = landing.Count > 0
            || (method.EdgeCoverage?.SourceEdges ?? []).Any(edge => edge.Kind == StructuredEdgeKind.Exception);
        return new UnreachableBlockCensus(
            landing.Count - dropped,
            dropped,
            !indirect && exceptional ? dead : 0,
            indirect ? dead : 0,
            !indirect && !exceptional ? dead : 0);
    }

    [GeneratedRegex(@"基本块 B(\d+) ")]
    private static partial Regex BlockId();
}
