using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LLVM 的 LoopSimplify 把一个多回边的循环拆成两层：φ 值没变的回边留在内层，变了的回边去一个新造的外层头，LICM 再把只依赖那些 φ 的不变量提到外层头上。
/// 源码 <c>foreach (e in c) { if ((a == null || b == null) &amp;&amp; …) { … } }</c> 就成了
/// <c>L: f = a == null || b == null; do { if (!MoveNext) goto 出; … if (!f) continue; … } while (…); … goto L;</c>，内层多了一条穿透两层的出口，归约不了（sa EntranceExitMapObject.FindMatchingEnex）。
/// 外层头只做这种提取时，把提出去的式子放回读它的地方，外层头成了空跳板，两层自然合回一层。
/// 判据：外层头里只有给局部赋值 + 直跳内层头；局部全方法只赋这一次、只在内层循环里读；式子只读局部和常数（不碰内存、不调用），它读的局部在内层循环里没人写。
/// </summary>
internal static class NestedLoopHeaderMerging
{
    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        var analysis = ControlFlowAnalysis.Analyze(graph);
        if (analysis.Loops.Count < 2)
        {
            return method;
        }

        var assignments = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                assignments[target.Id] = assignments.GetValueOrDefault(target.Id) + 1;
            }
        }

        var (pinnedLocals, pinnedParams) = CollectPinnedVariables(method);
        var current = method;
        var changed = false;
        foreach (var outer in analysis.Loops.Values)
        {
            var block = current.Blocks.FirstOrDefault(item => item.Id == outer.Header);
            if (block is null
                || !block.ExceptionSuccessors.IsDefaultOrEmpty
                || block.Statements is not [.., SemanticStatement.Branch hop]
                || block.Statements.Length < 2
                || hop.TargetBlock == outer.Header
                || !analysis.Loops.TryGetValue(hop.TargetBlock, out var inner)
                || !outer.Nodes.IsSupersetOf(inner.Nodes)
                || !block.Statements[..^1].All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local }))
            {
                continue;
            }

            var sunk = new Dictionary<int, SemanticExpression>();
            var eligible = true;
            foreach (var assign in block.Statements[..^1].Cast<SemanticStatement.Assign>())
            {
                var target = (SemanticExpression.Local)assign.Target;
                if (assignments.GetValueOrDefault(target.Id) != 1
                    || pinnedLocals.Contains(target.Id)
                    || !IsRegisterExpression(assign.Value)
                    || WrittenIn(current, inner.Nodes, assign.Value, pinnedLocals, pinnedParams)
                    || ReadOutside(current, inner.Nodes, block.Id, target.Id))
                {
                    eligible = false;
                    break;
                }

                sunk[target.Id] = assign.Value;
            }

            if (!eligible)
            {
                continue;
            }

            current = Substitute(current, block.Id, hop, sunk);
            changed = true;
        }

        return changed ? current : method;
    }

    private static (HashSet<int> Locals, HashSet<int> Parameters) CollectPinnedVariables(SemanticMethod method)
    {
        var pinnedLocals = new HashSet<int>();
        var pinnedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(
            method.Blocks.SelectMany(block => block.Statements),
            AliasPinOptions.ForNestedLoopPinning,
            pinnedLocals,
            pinnedParams);
        return (pinnedLocals, pinnedParams);
    }

    /// <summary>只读非按引用局部、形参和常数的无异常算术、比较与逻辑。</summary>
    private static bool IsRegisterExpression(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item => item switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Constant => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && binary.Left.Type is not TypeConstraint.Integer
                && binary.Right.Type is not TypeConstraint.Integer,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary { Operator: "!" or "-" or "~" } => true,
            _ => false
        });

    private static bool WrittenIn(
        SemanticMethod method,
        ImmutableHashSet<int> nodes,
        SemanticExpression value,
        HashSet<int> pinnedLocals,
        HashSet<int> pinnedParams)
    {
        var readLocals = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        var readParameters = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Parameter>().Select(param => param.Index).ToHashSet();
        var readsPinned = readLocals.Any(pinnedLocals.Contains) || readParameters.Any(pinnedParams.Contains);
        foreach (var block in method.Blocks.Where(b => nodes.Contains(b.Id)))
        {
            foreach (var statement in block.Statements)
            {
                var writes = StructuredLocalWrites.AnalyzeWrites(SemanticExpressionWalk.Roots(statement), statement);
                if (writes.Anything
                    || writes.Locals.Overlaps(readLocals)
                    || writes.Parameters.Overlaps(readParameters))
                {
                    return true;
                }

                if (readsPinned
                    && (writes.TouchesMemory
                        || writes.Locals.Overlaps(pinnedLocals)
                        || writes.Parameters.Overlaps(pinnedParams)))
                {
                    return true;
                }

                if (SemanticExpressionWalk.Roots(statement).SelectMany(Semantics.SemanticFlow.OutLocals).Any(readLocals.Contains))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool ReadOutside(SemanticMethod method, ImmutableHashSet<int> nodes, int definedIn, int id) =>
        method.Blocks
            .Where(block => !nodes.Contains(block.Id))
            .SelectMany(block => block.Statements.Where(statement => !(block.Id == definedIn && statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == id)))
            .Any(statement => SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id));

    private static SemanticMethod Substitute(SemanticMethod method, int header, SemanticStatement.Branch hop, Dictionary<int, SemanticExpression> sunk)
    {
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            if (block.Id == header)
            {
                result.AddBlock(block with { Statements = [hop] });
                continue;
            }

            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var rewritten = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => expression is SemanticExpression.Local local && sunk.TryGetValue(local.Id, out var value) ? value : expression);
                if (!ReferenceEquals(rewritten, statements[index]))
                {
                    statements = statements.SetItem(index, rewritten);
                }
            }

            result.AddBlock(statements == block.Statements ? block : block with { Statements = statements });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }
}
