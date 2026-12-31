using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之前剪掉正常边与 LSDA 异常边都到不了的块。
///
/// 类初始化守卫（libil2cpp <c>Class::Init</c> 的内联快路径）与方法元数据 once 标志被折向「已就绪」侧之后，
/// 慢路径块仍留在方法里，带着 <c>goto 汇合</c>。它们永远不会执行，却以前驱身份出现在图上：
/// 环体里的块凭空多一个环外入口，可归约的循环被判成多入口；尾巴复制还会给这些幽灵前驱各复制一份区域，
/// 复制出来的块又是死块、又往环里连边。两条路都到不了的字节不是代码，剪掉不改语义。
///
/// 只在没有未解出的间接分支时剪：<c>br</c> 的目标不知道时，表里的 case 体看起来同样不可达。
/// 剪掉的块照样报诊断：类初始化 / once 标志慢路径报 <c>STR_CFG_DEAD_FOLDED</c>，其余（例如丢了异常边的
/// catch）仍报 <c>STR_CFG_UNREACHABLE</c>，「逻辑不完整」统计照旧数得到它们。
/// </summary>
internal static class DeadBlockPruning
{
    public static SemanticMethod Apply(
        SemanticMethod method,
        ControlFlowGraph graph,
        out ImmutableArray<DecompilerDiagnostic> diagnostics)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        diagnostics = [];
        if (!CanPrune(method, graph))
        {
            return method;
        }

        var dead = method.Blocks
            .Select(block => block.Id)
            .Where(id => !graph.ReachableWithExceptions.Contains(id))
            .ToHashSet();
        if (dead.Count == 0)
        {
            return method;
        }

        var folded = FoldedSlowPaths(graph, dead);
        var pruned = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        pruned.CopyMetadataFrom(method);
        foreach (var block in method.Blocks.Where(block => !dead.Contains(block.Id)))
        {
            pruned.AddBlock(block);
        }

        foreach (var item in method.Diagnostics.Items)
        {
            pruned.Diagnostics.Add(item);
        }

        var notes = ImmutableArray.CreateBuilder<DecompilerDiagnostic>(dead.Count);
        foreach (var id in dead.Order())
        {
            notes.Add(folded.Contains(id)
                ? new DecompilerDiagnostic(
                    "STR_CFG_DEAD_FOLDED",
                    DiagnosticSeverity.Info,
                    $"基本块 B{id} 是已折叠的类初始化 / once 标志慢路径，正常与异常边都不可达，结构化前已剪掉。")
                : new DecompilerDiagnostic(
                    "STR_CFG_UNREACHABLE",
                    DiagnosticSeverity.Warning,
                    $"基本块 B{id} 从普通入口不可达，不参与可达区域归约；经异常边也不可达。"));
        }

        diagnostics = notes.MoveToImmutable();
        return pruned;
    }

    /// <summary>
    /// 入口必须存在、块号不能重复（否则可达集不可信），且所有间接分支都解出了表。
    /// </summary>
    private static bool CanPrune(SemanticMethod method, ControlFlowGraph graph) =>
        graph.Nodes.ContainsKey(method.EntryBlockId)
        && graph.Nodes.Count == method.Blocks.Count
        && !graph.Nodes.Values.Any(node =>
            node.Switch is null
            && StructuredStatementFactory.Terminator(node.Block)
                is SemanticStatement.IndirectBranch);

    /// <summary>
    /// 死块里哪些是慢路径：从「没有任何前驱的死块」（被折掉的守卫原来指向的那一侧）出发，沿死块走；
    /// 只被首句是慢路径标记的根走到的块算慢路径。死环、或者被别的根走到的块，一律按普通死块报。
    /// </summary>
    private static HashSet<int> FoldedSlowPaths(ControlFlowGraph graph, IReadOnlySet<int> dead)
    {
        var slow = new HashSet<int>();
        var other = new HashSet<int>();
        foreach (var root in dead.Order())
        {
            if (!graph.Nodes[root].Predecessors.IsEmpty)
            {
                continue;
            }

            var into = StartsWithSlowPathMarker(graph.Nodes[root].Block) ? slow : other;
            var pending = new Stack<int>();
            pending.Push(root);
            var seen = new HashSet<int>();
            while (pending.TryPop(out var current))
            {
                if (!seen.Add(current))
                {
                    continue;
                }

                into.Add(current);
                foreach (var edge in graph.Nodes[current].Successors)
                {
                    if (dead.Contains(edge.Target))
                    {
                        pending.Push(edge.Target);
                    }
                }
            }
        }

        slow.ExceptWith(other);
        return slow;
    }

    /// <summary>
    /// 慢路径的第一句是运行期簿记，源码里没有：
    /// <list type="bullet">
    /// <item>方法元数据 once 标志置位（<c>s_Il2CppMethodInitialized = true</c>，一次值为 1 的存储）；</item>
    /// <item>类 / 元数据初始化 helper 调用（已定名的 ClassInit / TypeInit / MetadataInit / Rgctx，
    /// 或目标没解出来的 <c>call.unknown</c>）；</item>
    /// <item>被收成无参 <c>new T()</c> 语句的 <c>Class::Init</c>。</item>
    /// </list>
    /// 丢了异常边的落地点以取异常对象开头，不会落进这几类。
    /// </summary>
    private static bool StartsWithSlowPathMarker(SemanticBlock block) =>
        block.Statements.FirstOrDefault() switch
        {
            SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Constant { Value: var value }, ..] } =>
                IsOne(value),
            SemanticStatement.Expression { Value: var value } => IsInitializer(value),
            SemanticStatement.Assign { Value: var value } => IsInitializer(value),
            _ => false
        };

    private static bool IsInitializer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.ClassInit
                    or RuntimeOperation.TypeInit
                    or RuntimeOperation.MetadataInit
                    or RuntimeOperation.Rgctx
            } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: null } => true,
            SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true } => true,
            _ => false
        };

    private static bool IsOne(object? value) =>
        value switch
        {
            int number => number == 1,
            long number => number == 1,
            uint number => number == 1,
            ulong number => number == 1,
            short number => number == 1,
            ushort number => number == 1,
            byte number => number == 1,
            sbyte number => number == 1,
            bool flag => flag,
            _ => false
        };
}
