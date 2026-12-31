using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 同一选择子上的比较树，在块图上收成一处多路分发。
///
/// clang 把稀疏的 <c>switch</c> 编成二分查找：关系枢轴（<c>x &gt; 13</c>）劈值域，叶子上是相等比较。几条路常常走到同一块——
/// 多个标签共用的 case 体，或者 default（枢轴两边各有一条没中的路到它）。照条件一层层按 if 归约时，这些共用的块不是任何一条 if 的
/// 汇合点：区域归约收不成，整个方法退到支配树形态，体被抄成几份或留下 goto（<c>while (true) { switch (c) { … } }</c> 的解析循环几乎都是）。
/// 这里在归约之前把整棵树换成一条间接分支加一张登记表——和机器层读出来的紧凑跳转表同一种表示（<see cref="ResolvedJumpTable.SparseLabel"/>），
/// 后面的图变换、尾巴复制、区域归约都照 switch 对待它：每个去处只是一条 case 臂，几个值到同一块就是几个标签。
///
/// 树：根是一条「选择子与整数常量比较」的条件分支（选择子是局部 / 形参 / 字段；根的载荷里 <c>s = e</c> 时，节点直接拿 <c>e</c> 比也算），
/// 内部节点是只有这样一条分支、别无语句、唯一前驱在树里的块。沿树把值域一路劈下去，走出树的每个块得到一个值集合。
/// 收的条件：至少两个节点；恰好一个去处的值集合列不完（default），其余去处都是有限个值、每个值都被树里的相等比较点过名
/// （只由区间圈出来的值不算——那可能是源码写的范围判断）；有限的去处至少两个（只有一个时是 <c>a == 1 || a == 2</c>，留给条件合并），
/// 树里没有关系枢轴时至少三个（两句连着的相等判断多半是源码里的提前返回）。
/// 循环头上带着出环边的比较是循环条件，不当根；紧凑跳转表的上界守卫留给它自己的表。
/// 判据只看块图与比较，跟脚本、Unity 版本无关。
/// <para>
/// 收了不一定更好：几条 case 臂共用一段有调用的体（尾部合并）时，照 switch 归约会留下 goto，而照 if 归约失败后支配树那一路会把它抄进各臂，
/// 再由语法树上的几趟收成 switch。所以结构化那边两份都做（<see cref="ControlFlowStructurer.Structure"/>），取跳转更少、其次语句更少的。
/// </para>
/// </summary>
internal static class CompareTreeSwitching
{
    private const int MaximumLabels = 256;

    private const int MaximumLabelsPerCase = 64;

    private const int MaximumNodes = 512;

    /// <summary>方法里有没有够格的比较树（不改图、不登记表）：有的话结构化那边照 switch 再归约一遍，和不收的那份比着取。</summary>
    public static bool HasTrees(SemanticMethod method, ControlFlowGraph graph, JumpTableRegistry? registry)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        return registry is not null && Find(method, graph).Count > 0;
    }

    public static SemanticMethod Apply(SemanticMethod method, ControlFlowGraph graph, JumpTableRegistry? registry)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        if (registry is null || Find(method, graph) is not { Count: > 0 } trees)
        {
            return method;
        }

        var removed = new HashSet<int>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var (block, selector, inner, table) in trees)
        {
            var key = JumpTableRegistry.AllocateSyntheticAddress();
            registry.Add(table with { BranchAddress = key });
            var terminator = block.Statements[^1];
            rewritten[block.Id] = block with
            {
                Statements = block.Statements.SetItem(
                    block.Statements.Length - 1,
                    new SemanticStatement.IndirectBranch(
                        selector,
                        terminator.Evidence.Add(new EvidenceRef(
                            EvidenceSourceKind.Derived,
                            EvidenceConfidence.Fact,
                            "switch.compare-tree",
                            $"B{block.Id} 起的比较树收成一处分发（{inner.Count + 1} 个节点、{table.Cases.Length} 个标签）",
                            key,
                            key + 4))))
            };
            removed.UnionWith(inner);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            if (!removed.Contains(block.Id))
            {
                result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
            }
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>够格的树：根块、选择子、内部节点、收出来的表（键待填）。已经算进某棵树的块不再当根。</summary>
    private static List<(SemanticBlock Root, SemanticExpression Selector, HashSet<int> Inner, ResolvedJumpTable Table)> Find(
        SemanticMethod method,
        ControlFlowGraph graph)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        ControlFlowAnalysis? analysis = null;
        var taken = new HashSet<int>();
        var roots = new HashSet<int>();
        var trees = new List<(SemanticBlock, SemanticExpression, HashSet<int>, ResolvedJumpTable)>();
        foreach (var block in ReversePostOrderBlocks(method, graph, blocks))
        {
            // 挂在别的比较下面的块也可以自己当根：外面那棵不够格、或者外面那句是循环条件时，里面这一段照样是一条 switch
            // （`while (x < 4) { switch (x) { … } }` 的循环体）。外面那棵也收了的话这块只是它的内部节点，随它一起换掉。
            if (taken.Contains(block.Id)
                || Test(block, graph) is not { } test
                || IsLoopCondition(block.Id, graph, analysis ??= ControlFlowAnalysis.Analyze(graph)))
            {
                continue;
            }

            var tree = new Tree(test.Selector, Alias(block, test.Selector));
            if (tree.Walk(block, SelectorValues.All, blocks, graph, block.Id, taken)
                && !tree.Inner.Overlaps(roots)
                && tree.Table(block.Id) is { } table)
            {
                trees.Add((block, test.Selector, tree.Inner, table));
                roots.Add(block.Id);
                taken.Add(block.Id);
                taken.UnionWith(tree.Inner);
            }
        }

        return trees;
    }

    private static List<SemanticBlock> ReversePostOrderBlocks(
        SemanticMethod method,
        ControlFlowGraph graph,
        Dictionary<int, SemanticBlock> blocks)
    {
        var visited = new HashSet<int>();
        var postOrder = new List<SemanticBlock>(method.Blocks.Count);
        var stack = new Stack<(int Id, int Next)>();
        if (blocks.ContainsKey(graph.EntryBlock) && graph.Nodes.ContainsKey(graph.EntryBlock))
        {
            visited.Add(graph.EntryBlock);
            stack.Push((graph.EntryBlock, 0));
        }

        while (stack.Count > 0)
        {
            var (id, next) = stack.Pop();
            var successors = graph.Nodes[id].NormalSuccessors;
            if (next < successors.Length)
            {
                stack.Push((id, next + 1));
                var target = successors[next].Target;
                if (blocks.ContainsKey(target) && graph.Nodes.ContainsKey(target) && visited.Add(target))
                {
                    stack.Push((target, 0));
                }

                continue;
            }

            postOrder.Add(blocks[id]);
        }

        postOrder.Reverse();
        foreach (var block in method.Blocks)
        {
            if (visited.Add(block.Id))
            {
                postOrder.Add(block);
            }
        }

        return postOrder;
    }

    /// <summary>块尾是「选择子与整数常量比较」的条件分支时，给出选择子。</summary>
    private static (SemanticExpression Selector, SemanticStatement.ConditionalBranch Branch)? Test(
        SemanticBlock block,
        ControlFlowGraph graph)
    {
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || branch.TrueBlock == branch.FalseBlock
            || SelectorOf(branch.Condition) is not { } selector
            || graph.Nodes.GetValueOrDefault(block.Id) is not { Switch: null })
        {
            return null;
        }

        return (SelectorTests.Peel(selector), branch);
    }

    private static bool Dispatches(int id, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        blocks.TryGetValue(id, out var block) && block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch;

    private static SemanticExpression? SelectorOf(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Unary { Operator: "!" } negation => SelectorOf(negation.Operand),
            SemanticExpression.Binary { Operator: "&&" or "||" } logical => SelectorOf(logical.Left),
            SemanticExpression.Binary binary when SelectorTests.TryConstant(binary.Right, out _) && SelectorTests.IsSelector(binary.Left) => binary.Left,
            SemanticExpression.Binary binary when SelectorTests.TryConstant(binary.Left, out _) && SelectorTests.IsSelector(binary.Right) => binary.Right,
            _ => null
        };

    /// <summary>根的载荷最后一句是 <c>s = e</c>（e 不调用）：树里的节点拿 e 比就是拿 s 比——节点没有别的语句，中间没人改它读的东西。</summary>
    private static SemanticExpression? Alias(SemanticBlock root, SemanticExpression selector) =>
        selector is SemanticExpression.Local local
        && root.Statements.Length >= 2
        && root.Statements[^2] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
        && target.Id == local.Id
        && !SemanticExpressionWalk.All(value).Any(node => node
            is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.RuntimeIntrinsic)
            ? SelectorTests.Peel(value)
            : null;

    /// <summary>
    /// 树的内部节点的样子：只有一条条件分支、别无语句、不抛也不是落地点、唯一的前驱经真 / 假边到它。给出那个前驱；不是这个样子为空。
    /// </summary>
    private static int? SoleTestPredecessor(SemanticBlock block, ControlFlowGraph graph) =>
        block.Id == graph.EntryBlock
        || block.Statements.Length != 1
        || !block.ExceptionSuccessors.IsDefaultOrEmpty
        || graph.Nodes.GetValueOrDefault(block.Id) is not { } node
        || node.Predecessors.Select(edge => edge.Source).Distinct().ToArray() is not [var only]
        || node.Predecessors.Any(edge => edge.Kind is not (StructuredEdgeKind.True or StructuredEdgeKind.False))
        || only == block.Id
            ? null
            : only;

    /// <summary>循环头上的比较有一条边出环：那是循环条件（<c>for (…; i &lt; 10; …)</c>），不是 switch 的枢轴。</summary>
    private static bool IsLoopCondition(int id, ControlFlowGraph graph, ControlFlowAnalysis analysis) =>
        analysis.Loops.TryGetValue(id, out var loop)
        && graph.Nodes[id].NormalSuccessors.Any(edge => !loop.Nodes.Contains(edge.Target));

    private sealed class Tree(SemanticExpression selector, SemanticExpression? alias)
    {
        private bool? _unsigned;
        private bool _sawRelation;
        private SemanticExpression? _label;
        private readonly HashSet<long> _named = [];
        private readonly Dictionary<int, SelectorValues> _leaves = [];
        private readonly List<int> _order = [];

        public HashSet<int> Inner { get; } = [];

        public bool Walk(
            SemanticBlock block,
            SelectorValues domain,
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            ControlFlowGraph graph,
            int rootId,
            HashSet<int> taken)
        {
            if (Inner.Count > MaximumNodes
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || Holds(branch.Condition) is not { } holds)
            {
                return false;
            }

            foreach (var (target, values) in new[] { (branch.TrueBlock, domain.Intersect(holds)), (branch.FalseBlock, domain.Except(holds)) })
            {
                // 这条边上选择子取不到任何值：走不到，不算去处。
                if (values.IsEmpty)
                {
                    continue;
                }

                // 紧凑跳转表的上界守卫（它的一个去处以间接分支收尾）留给那张表自己认，不进树。
                if (target != rootId
                    && !taken.Contains(target)
                    && blocks.TryGetValue(target, out var next)
                    && !Inner.Contains(target)
                    && SoleTestPredecessor(next, graph) == block.Id
                    && next.Statements[^1] is SemanticStatement.ConditionalBranch nested
                    && nested.TrueBlock != nested.FalseBlock
                    && !Dispatches(nested.TrueBlock, blocks)
                    && !Dispatches(nested.FalseBlock, blocks)
                    && Tests(nested.Condition))
                {
                    Inner.Add(target);
                    if (!Walk(next, values, blocks, graph, rootId, taken))
                    {
                        return false;
                    }

                    continue;
                }

                if (!_leaves.TryGetValue(target, out var known))
                {
                    _order.Add(target);
                    known = SelectorValues.None;
                }

                _leaves[target] = known.Union(values);
            }

            return true;
        }

        /// <summary>条件只比较这棵树的选择子（或它的别名）与整数常量。</summary>
        private bool Tests(SemanticExpression condition) =>
            condition switch
            {
                SemanticExpression.Unary { Operator: "!" } negation => Tests(negation.Operand),
                SemanticExpression.Binary { Operator: "&&" or "||" } logical => Tests(logical.Left) && Tests(logical.Right),
                SemanticExpression.Binary binary =>
                    SelectorTests.TryConstant(binary.Right, out _) && IsSelector(binary.Left)
                    || SelectorTests.TryConstant(binary.Left, out _) && IsSelector(binary.Right),
                _ => false
            };

        private bool IsSelector(SemanticExpression operand) =>
            SelectorTests.SameSelector(operand, selector)
            || alias is not null && StructuralEquality.Equal(SelectorTests.Peel(operand), alias);

        private SelectorValues? Holds(SemanticExpression condition)
        {
            switch (condition)
            {
                case SemanticExpression.Unary { Operator: "!" } negation:
                    return Holds(negation.Operand) is { } inner ? SelectorValues.All.Except(inner) : null;
                case SemanticExpression.Binary { Operator: "&&" or "||" } logical:
                    return Holds(logical.Left) is { } left && Holds(logical.Right) is { } right
                        ? logical.Operator == "&&" ? left.Intersect(right) : left.Union(right)
                        : null;
                case SemanticExpression.Binary binary:
                {
                    var (operand, constant, flipped) = SelectorTests.TryConstant(binary.Right, out var onRight)
                        ? (binary.Left, onRight, false)
                        : SelectorTests.TryConstant(binary.Left, out var onLeft) ? (binary.Right, onLeft, true) : (null!, 0L, false);
                    if (operand is null || !IsSelector(operand))
                    {
                        return null;
                    }

                    var holds = SelectorTests.Comparison(
                        binary.Operator,
                        constant,
                        flipped,
                        flipped ? binary.Left : binary.Right,
                        ref _unsigned,
                        ref _sawRelation,
                        ref _label);
                    if (holds is not null && binary.Operator is "==" or "!=")
                    {
                        _named.Add(constant);
                    }

                    return holds;
                }

                default:
                    return null;
            }
        }

        /// <summary>收出来的表（键待填）；不够格时为 null。</summary>
        public ResolvedJumpTable? Table(int root)
        {
            if (Inner.Count == 0 || _label is null)
            {
                return null;
            }

            int? fallback = null;
            var cases = new List<(long Case, BlockId Target)>();
            var finite = 0;
            foreach (var target in _order)
            {
                if (target == root || Inner.Contains(target))
                {
                    return null;
                }

                if (_leaves[target].Enumerate(MaximumLabelsPerCase) is not { } labels)
                {
                    if (fallback is not null)
                    {
                        return null;
                    }

                    fallback = target;
                    continue;
                }

                if (labels.Exists(label => !_named.Contains(label)))
                {
                    return null;
                }

                finite++;
                cases.AddRange(labels.Select(label => (label, new BlockId(target))));
            }

            // 没有关系枢轴的两路相等判断多半是源码里连着写的两句提前返回（`if (n == 0) return A; if (n == 1) return B; …`），
            // 收成 switch 就把后面整个方法体塞进了 default；见过枢轴（二分查找，源码就是 switch）或有三个以上去处才收。
            if (fallback is not { } other || finite < (_sawRelation ? 2 : 3) || cases.Count > MaximumLabels)
            {
                return null;
            }

            return new ResolvedJumpTable(0, 0, [.. cases.OrderBy(item => item.Case)], new BlockId(other))
            {
                SparseLabel = _label
            };
        }
    }
}
