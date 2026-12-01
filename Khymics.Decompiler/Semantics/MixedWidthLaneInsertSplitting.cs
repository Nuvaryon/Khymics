using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// NEON 按 lane 拼一颗向量时宽度可以混着来：<c>ldr s0</c> / <c>ld1 {v0.s}[1]</c> 各插一个 4 字节 lane，<c>mov v0.d[1], v1.d[0]</c>
/// 一次插 8 字节。降层的 <c>insert.compound_part(v, k, x)</c> 里 k 的单位是插入值 x 的宽度（d 插入的 1 号是字节 8..16），
/// 后面的趟（逐 lane 标量化、HFA 打包）一律按 4 字节 lane 数下标：两种单位混在一条链里就错位。colordots
/// <c>Rotate.PingPong</c> 的 <c>fneg v0.4s</c> 把 s-lane 1 解成了 d 插入那一格（<c>EndValue.x = -EndValue.y</c>，错码），lane 2、3 解不出。
///
/// 同一条插入链（嵌套的 insert，或经单次赋值的局部往下接）里既有 4 字节插入 / 4 字节底座、又有 8 字节插入时，把 8 字节那条
/// 拆成相邻两条 4 字节插入：下标 2k、2k+1，值取它的低半、高半（<c>load.compound_part(x, 0 / 1)</c>，4 字节一段）。整条链统一成 4 字节
/// lane。链头局部若被按 8 字节一段读（<c>load.compound_part(v, k)</c> 是 64 位），说明这颗值本来就按 d lane 用，不动。只看插入值的宽度。
///
/// 链上没有 4 字节的插入，但拼出来的局部被按 4 字节一条读（<c>mov v3.d[1], v0.d[0]</c> 之后 <c>fsub v6.4s, v4.4s, v3.4s</c>）时同样要拆：
/// 读的那头数的是 4 字节 lane，1 号读到的就成了 d 插入的那一格——g2 TerrainGLBExporter.BuildExportArea 的 SLP 向量化把
/// <c>(min.x, min.z, max.x, max.z)</c> 拼在一颗 q 里，第 1 路（z 方向）读成了第 0 路（x 方向）。
/// </summary>
public static class MixedWidthLaneInsertSplitting
{
    private const string LaneWrite = "insert.compound_part";
    private const string LaneRead = "load.compound_part";

    public static AccessPathFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var wideRead = new HashSet<int>();
        var narrowRead = new HashSet<int>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local read, _] } part)
            {
                (Width(part) switch { 8 => wideRead, 4 => narrowRead, _ => null })?.Add(read.Id);
            }
        }

        var folded = 0;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: LaneWrite } insert } assign
                    || wideRead.Contains(target.Id)
                    || Split(insert, definitions, narrowRead.Contains(target.Id), ref folded) is not { } split
                    || ReferenceEquals(split, insert))
                {
                    continue;
                }

                statements = statements.SetItem(index, assign with { Value = split });
            }

            blocks.Add(ReferenceEquals(statements, block.Statements) ? block : block with { Statements = statements });
        }

        return folded == 0
            ? new AccessPathFoldingResult(method, 0)
            : new AccessPathFoldingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    /// <summary>链上（从这一条往底座走）有没有 4 字节的插入或 4 字节的底座。</summary>
    private static bool HasNarrowLane(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        return current switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var host, _, _] } inner =>
                LaneWidth(inner) == 4 || HasNarrowLane(host, definitions, depth + 1),
            _ => Width(current) == 4
        };
    }

    /// <param name="narrowlyRead">拼出来的值被按 4 字节一条 lane 读：链上有没有 4 字节的插入都要拆。</param>
    private static SemanticExpression? Split(
        SemanticExpression.RuntimeIntrinsic insert,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool narrowlyRead,
        ref int folded)
    {
        if (insert.Arguments is not [var host, var lane, var value] || !SemanticConstants.TryInt64(lane, out var index) || index < 0)
        {
            return null;
        }

        // 底座里更早的 8 字节插入一并拆（嵌套 insert 的情形；经局部接下来的那些由它们自己的赋值处理）。
        var splitHost = host is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite } inner && Split(inner, definitions, narrowlyRead, ref folded) is { } innerSplit
            ? innerSplit
            : host;
        if (LaneWidth(insert) != 8 || !(narrowlyRead || HasNarrowLane(host, definitions)))
        {
            return ReferenceEquals(splitHost, host) ? insert : insert with { Arguments = [splitHost, lane, value] };
        }

        var evidence = insert.Evidence;
        var half = new TypeConstraint.Float(32, evidence);
        var low = Part(value, 0, half, evidence);
        var high = Part(value, 1, half, evidence);
        // 拆出来的两次插入以 4 字节为单位（下标已换算）：宽度跟着改，不能沿用原来那次 8 字节插入的 AccessWidth——
        // 按宽度换字节区间的读（HfaValuePacking.TryPeelInsertedPart、LaneInserts）会把第 2、3 格当成字节 16..31，对不上插入就落到链底：
        // g2 TerrainGLBExporter.BuildExportArea 的 `mov v2.d[1], v2.d[0]` 之后 4 lane fdiv 读第 2、3 格成了 0（`/ 0f`，静默错码）。
        var first = insert with { Arguments = [splitHost, Index(2 * index, lane), low], AccessWidth = 4 };
        folded++;
        return insert with { Arguments = [first, Index(2 * index + 1, lane), high], AccessWidth = 4 };

        // 低半 / 高半的写法见 LaneInserts.Part：插进来的值本身是从别的寄存器按 8 字节一格取的第 k 格时，直接写成那颗寄存器的第 2k、2k+1 条 4 字节 lane。
        static SemanticExpression Part(SemanticExpression whole, long part, TypeConstraint type, EvidenceSet evidence) =>
            LaneInserts.Part(whole, 8, part, 4, evidence);

        static SemanticExpression Index(long value, SemanticExpression original) =>
            new SemanticExpression.Constant(value, original.Type, original.Evidence);
    }

    private static int LaneWidth(SemanticExpression.RuntimeIntrinsic insert) => LaneInserts.UnitBytes(insert);

    private static int Width(SemanticExpression value) => LaneInserts.ValueBytes(value);
}
