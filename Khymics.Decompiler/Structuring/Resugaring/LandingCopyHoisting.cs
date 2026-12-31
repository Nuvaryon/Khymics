using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 落地点入口上的 φ 拷贝提回 try 之前。<c>T r = null; try { … r = F(); … } catch { … } return r;</c> 里 r 的初值在调用抛出那条边上才物化：
/// clang 给每条抛出边各开一个跳板块（<c>r = 0; goto 处理器</c>），同一个 try 的几次调用落到不同的跳板，折不成一个处理器，try 收不回来（sa AudioManager.CreateAudioClipFromSfx）。
/// 跳板里只有「局部 = 常数」、只从异常边进来时，把这些赋值提到抛出块的开头：抛出时局部已经是这个值，跳板变空；
/// 正常路上要求这个值读不到（从抛出块往下，读之前一定被改写，沿途抛出后也一样），那句赋值只是源码里的初值。
/// </summary>
internal static class LandingCopyHoisting
{
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var hoistedAtSource = new Dictionary<int, HashSet<int>>();
        void UpdateBlock(int id, SemanticBlock updated)
        {
            rewritten[id] = updated;
            blocks[id] = updated;
        }

        foreach (var block in method.Blocks)
        {
            if (block.Statements is not [.., SemanticStatement.Branch hop]
                || block.Statements.Length < 2
                || !block.ExceptionSuccessors.IsDefaultOrEmpty
                || !graph.Nodes.TryGetValue(block.Id, out var node)
                || node.Predecessors.IsDefaultOrEmpty
                || node.Predecessors.Any(edge => edge.Kind != StructuredEdgeKind.Exception))
            {
                continue;
            }

            // 跳到的得是几份跳板共用的处理器。只有一条路进去：这几句就是 catch 体的开头（`catch { x = 1; … }`）；还有别的路直落进去（正常路的汇合点、别的 catch 体的中段）：
            // 这几句是这条路自己的活，提走之后 catch 什么也不剩。
            if (graph.Reachable.Contains(ForwardedTarget(blocks, hop.TargetBlock))
                || !graph.Nodes.TryGetValue(hop.TargetBlock, out var handler)
                || handler.Predecessors.Length < 2
                || !handler.Predecessors.All(edge => edge.Kind == StructuredEdgeKind.Exception || IsTrampoline(edge.Source, blocks, graph)))
            {
                continue;
            }

            var copies = block.Statements[..^1];
            if (!copies.All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant }))
            {
                continue;
            }

            var sources = node.Predecessors.Select(edge => edge.Source).Distinct().ToArray();
            var locals = copies.Select(statement => ((SemanticExpression.Local)((SemanticStatement.Assign)statement).Target).Id).ToArray();
            if (sources.Any(source => blocks.TryGetValue(source, out var sb)
                && sb.ExceptionSuccessors.Length > 1
                && hoistedAtSource.TryGetValue(source, out var seenLocals)
                && locals.Any(seenLocals.Contains)))
            {
                continue;
            }

            if (!sources.All(source => locals.All(local => !ReadBeforeWrite(blocks, source, local, block.Id))))
            {
                continue;
            }

            foreach (var source in sources)
            {
                if (!hoistedAtSource.TryGetValue(source, out var seenLocals))
                {
                    hoistedAtSource[source] = seenLocals = [];
                }

                foreach (var local in locals)
                {
                    seenLocals.Add(local);
                }

                // 抛出块只从一块直落进来：放在那一块末尾，这样它落在 try 之前（抛出块多半就是 try 的第一块）。
                if (graph.Nodes.TryGetValue(source, out var thrower)
                    && thrower.Predecessors is [{ Kind: StructuredEdgeKind.Direct, Source: var only }]
                    && blocks.ContainsKey(only))
                {
                    var above = blocks[only];
                    if (above.Statements is [.., SemanticStatement.Branch])
                    {
                        UpdateBlock(only, above with { Statements = above.Statements.InsertRange(above.Statements.Length - 1, copies) });
                        continue;
                    }
                }

                var start = blocks[source];
                UpdateBlock(source, start with { Statements = start.Statements.InsertRange(0, copies) });
            }

            UpdateBlock(block.Id, block with { Statements = [hop] });
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>只从异常边进来、只给局部赋常量就走的块。</summary>
    private static bool IsTrampoline(int id, Dictionary<int, SemanticBlock> blocks, ControlFlowGraph graph) =>
        blocks.TryGetValue(id, out var block)
        && block.ExceptionSuccessors.IsDefaultOrEmpty
        && block.Statements is [.. var copies, SemanticStatement.Branch]
        && copies.All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant })
        && graph.Nodes.TryGetValue(id, out var node)
        && node.Predecessors.All(edge => edge.Kind == StructuredEdgeKind.Exception);

    /// <summary>沿只有一句跳转的块走到底。</summary>
    private static int ForwardedTarget(Dictionary<int, SemanticBlock> blocks, int start)
    {
        var current = start;
        var seen = new HashSet<int>();
        while (seen.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.Statements is [SemanticStatement.Branch forward])
        {
            current = forward.TargetBlock;
        }

        return current;
    }

    /// <summary>从 <paramref name="start"/> 块开头往下（跟正常边，也跟别的异常边），有没有一条路在改写之前读 <paramref name="local"/>。</summary>
    private static bool ReadBeforeWrite(Dictionary<int, SemanticBlock> blocks, int start, int local, int trampoline)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (current == trampoline)
            {
                continue;
            }

            // 块里任何一句都可能抛：异常边算在块开头的状态上。
            foreach (var handler in block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
            {
                pending.Push(handler);
            }

            var written = false;
            foreach (var statement in block.Statements)
            {
                var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? SemanticExpressionWalk.All(assign.Value)
                    : SemanticExpressionWalk.All(statement);
                if (reads.OfType<SemanticExpression.Local>().Any(item => item.Id == local))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == local)
                {
                    written = true;
                    break;
                }
            }

            if (written)
            {
                continue;
            }

            foreach (var next in Semantics.SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(next);
            }
        }

        return false;
    }
}
