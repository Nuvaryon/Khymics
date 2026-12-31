using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 收尾：前面各趟按形状收不掉的 goto，在这里一律换成结构化控制流（Erosa–Hendren 式消除）。不认形状，只用两条
/// 对任何 goto 都成立的变换，外加一个布尔控制标志：
///
/// 1. 外移：<c>goto L</c> 在某个复合语句 S 里、L 在外层时，原地换成 <c>f = true</c> 并离开 S——S 是循环 / switch 就
///    <c>break</c>；否则（if 臂、try 体、catch、using、块）把同一语句表里后面的语句包进 <c>if (!f)</c>（无条件跳转之后的语句
///    本来就到不了，直接删）；然后在 S 后面放 <c>if (f) goto L</c>，一层层往外，直到与 L 同在一张语句表。
///    原本就是 <c>if (c) goto L</c> 的，离开 if 臂时写成 <c>if (c) { f = true; } else { 后面的语句 }</c>。
/// 2. 同层消除：<c>if (c) goto L; R; L:</c> 就是 <c>if (!c) { R }</c>；<c>L: R; if (c) goto L;</c> 就是 <c>do { R } while (c);</c>
///    （无条件的是 <c>while (true)</c>）。
///
/// 标志只在“正在跳往 L”时为真：置真之后一路被 break / 守卫跳过，直到 L。所以 <c>if (c) { …; f = true; } if (!f) { R }</c>
/// 就是 <c>if (c) { … } else { R }</c>，收完之后没人读的标志整个删掉——大多数 goto 最后连标志都不需要。
///
/// 跨 finally 的跳转（C# 里 finally 执行时机由跳转决定）、跳进块里的 goto、区间里夹着别处要跳进来的标签、
/// 包成循环后会改绑的 break / continue，这几种不动。每消掉一个标签就把整棵树与改写前的树做一次控制流核对
/// （<see cref="FlowEquivalence"/>，标志按具体取值跟踪，try / foreach / using 一并建模），对不上就撤回这个标签。
/// 判据只看结构化树本身，与类型名、Unity / metadata 版本无关。
/// </summary>
public sealed class StructuredGotoEliminationPass(bool relayOuterLoopJumps = false) : IStructuredResugaringPass
{
    private const int MaximumRounds = 6;

    /// <summary>IL2CPP_TRACE_GOTOELIM=1：每个撤回的标签打一行原因。</summary>
    private static readonly bool Trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_GOTOELIM") == "1";

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (!Any(body, statement => statement is StructuredStatement.Goto))
        {
            return body;
        }

        var nextLocal = NextLocalId(body, context.Semantic);
        var flags = new HashSet<int>();
        var current = body;
        FlowModel? baseline = null;
        // 先只收不需要标志的（同层 / else 吸收 / 抄 return），全部收完再动用标志：用标志的消除会把区间包进守卫，
        // 把别的标签藏进块里，先做反而挡住后面本来不用标志的那些。
        for (var round = 0; round < 2 * MaximumRounds; round++)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            var flagFree = round < MaximumRounds;
            var progressed = false;
            foreach (var label in Tree.From(current).TargetedLabels())
            {
                DecompilerCancellation.ThrowIfCancellationRequested();
                var returnsVoid = StructuredStatementFactory.IsVoid(context.Semantic.ReturnType);
                var tree = Tree.From(current);
                var eliminator = new Eliminator(tree, label, nextLocal, returnsVoid, copyExitTail: false, allowRelayJumps: relayOuterLoopJumps, allowRelayFlags: relayOuterLoopJumps && !flagFree);
                var eliminated = eliminator.Run(out var failure);
                var activeNewFlags = eliminated ? eliminator.AllocatedFlags.Where(tree.Mentions).ToList() : [];
                if (eliminated)
                {
                    var previewFlags = new HashSet<int>(flags);
                    previewFlags.UnionWith(activeNewFlags);
                    tree.Cleanup(previewFlags);
                    activeNewFlags = eliminator.AllocatedFlags.Where(tree.Mentions).ToList();
                }

                if (!eliminated || activeNewFlags.Count > 0)
                {
                    // 要靠标志才消得掉（或消不掉）时，L 之后若只是几句收尾，抄进每处 goto 更像源码（提前 return）。
                    var copyTree = Tree.From(current);
                    var copier = new Eliminator(copyTree, label, nextLocal, returnsVoid, copyExitTail: true, allowRelayJumps: false, allowRelayFlags: false);
                    if (copier.Run(out _))
                    {
                        tree = copyTree;
                        eliminator = copier;
                        eliminated = true;
                        activeNewFlags = [];
                    }
                }

                if (!eliminated)
                {
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[gotoelim] {label}: {failure}");
                    }

                    continue;
                }

                if (activeNewFlags.Count > 0 && flagFree)
                {
                    continue;
                }

                var candidateFlags = new HashSet<int>(flags);
                candidateFlags.UnionWith(activeNewFlags);
                tree.Cleanup(candidateFlags);
                candidateFlags.RemoveWhere(id => !tree.Mentions(id));
                var candidate = tree.ToBlock();
                // Each candidate includes all prior edits and is checked against the original body.
                baseline ??= FlowModel.OfBody(body, out _, out _, modelRegions: true);
                if (baseline is null) return body;
                var verdict = FlowEquivalence.CheckRewrite(baseline, candidate, candidateFlags, modelRegions: true);
                if (verdict.Verdict != FlowVerdict.Equivalent)
                {
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[gotoelim] {label}: 核对未通过（{verdict.Verdict}：{verdict.Reason}）");
                    }

                    continue;
                }

                current = candidate;
                flags = candidateFlags;
                if (activeNewFlags.Count > 0 && eliminator.NextAvailableLocalId > nextLocal)
                {
                    nextLocal = eliminator.NextAvailableLocalId;
                }

                progressed = true;
            }

            if (!Any(current, statement => statement is StructuredStatement.Goto))
            {
                break;
            }

            if (!progressed)
            {
                if (!flagFree)
                {
                    break;
                }

                // 不用标志的已经收不动了：跳到用标志的阶段。
                round = MaximumRounds - 1;
            }
        }

        return current;
    }

    private static bool Any(StructuredStatement statement, Func<StructuredStatement, bool> predicate)
    {
        if (predicate(statement))
        {
            return true;
        }

        return statement is StructuredStatement.Block block
            ? block.Statements.Any(item => Any(item, predicate))
            : StructuredBlocks.Children(statement).Any(child => Any(child, predicate));
    }

    private static int NextLocalId(StructuredStatement.Block body, SemanticMethod method) =>
        StructuredLocalNumbering.NextOuterId(
            StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>().Select(local => local.Id)
                .Concat(SemanticLocalCollector.Collect(method)));

    private static readonly TypeConstraint Bool =
        new TypeConstraint.Integer(1, Signedness.Unsigned, EvidenceSet.Empty);

    private enum Role
    {
        Root,
        Then,
        Else,
        LoopBody,
        Case,
        Default,
        TryBody,
        CatchHandler,
        FinallyBody,
        FinallyHandler,
        UsingBody,
        BlockBody
    }

    private abstract class Node
    {
        public NodeList Owner { get; set; } = null!;
    }

    private sealed class Leaf(StructuredStatement statement) : Node
    {
        public StructuredStatement Statement { get; } = statement;
    }

    private sealed class Compound(StructuredStatement template) : Node
    {
        public StructuredStatement Template { get; set; } = template;

        /// <summary>if：[then, else?]；循环 / using / 块：[体]；switch：各 case 体……、default；try：[体, 处理器]。</summary>
        public List<NodeList?> Children { get; } = [];
    }

    private sealed class NodeList(Compound? parent, Role role)
    {
        public List<Node> Items { get; } = [];

        public Compound? Parent { get; } = parent;

        public Role Role { get; } = role;

        public void Add(Node node)
        {
            node.Owner = this;
            Items.Add(node);
        }

        public void Insert(int index, Node node)
        {
            node.Owner = this;
            Items.Insert(index, node);
        }

        public void Set(int index, Node node)
        {
            node.Owner = this;
            Items[index] = node;
        }

        public void InsertRange(int index, IEnumerable<Node> nodes)
        {
            foreach (var node in nodes)
            {
                Insert(index++, node);
            }
        }
    }

    private sealed class Tree
    {
        private NodeList _root = null!;

        public static Tree From(StructuredStatement.Block body)
        {
            var tree = new Tree();
            tree._root = Build(body, null, Role.Root);
            return tree;
        }

        private static NodeList Build(StructuredStatement.Block block, Compound? parent, Role role)
        {
            var list = new NodeList(parent, role);
            foreach (var statement in block.Statements)
            {
                list.Add(BuildNode(statement));
            }

            return list;
        }

        public static Node BuildNode(StructuredStatement statement)
        {
            var compound = new Compound(statement);
            switch (statement)
            {
                case StructuredStatement.Block block:
                    compound.Children.Add(Build(block, compound, Role.BlockBody));
                    return compound;
                case StructuredStatement.If conditional:
                    compound.Children.Add(Build(conditional.Then, compound, Role.Then));
                    compound.Children.Add(conditional.Else is { } otherwise ? Build(otherwise, compound, Role.Else) : null);
                    return compound;
                case StructuredStatement.While loop:
                    compound.Children.Add(Build(loop.Body, compound, Role.LoopBody));
                    return compound;
                case StructuredStatement.DoWhile loop:
                    compound.Children.Add(Build(loop.Body, compound, Role.LoopBody));
                    return compound;
                case StructuredStatement.For loop:
                    compound.Children.Add(Build(loop.Body, compound, Role.LoopBody));
                    return compound;
                case StructuredStatement.ForEach loop:
                    compound.Children.Add(Build(loop.Body, compound, Role.LoopBody));
                    return compound;
                case StructuredStatement.Using scope:
                    compound.Children.Add(Build(scope.Body, compound, Role.UsingBody));
                    return compound;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        compound.Children.Add(Build(item.Body, compound, Role.Case));
                    }

                    compound.Children.Add(Build(selection.Default, compound, Role.Default));
                    return compound;
                case StructuredStatement.Try region:
                    compound.Children.Add(Build(region.Body, compound, region.EffectiveFinally is not null ? Role.FinallyBody : Role.TryBody));
                    if (!region.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in region.Catches)
                        {
                            compound.Children.Add(Build(clause.Body, compound, Role.CatchHandler));
                        }

                        if (region.Finally is { } multiFinally)
                        {
                            compound.Children.Add(Build(multiFinally, compound, Role.FinallyHandler));
                        }
                    }
                    else
                    {
                        compound.Children.Add(Build(region.Handler, compound, region.IsFinally ? Role.FinallyHandler : Role.CatchHandler));
                        if (region.Finally is { } combinedFinally && !ReferenceEquals(combinedFinally, region.Handler))
                        {
                            compound.Children.Add(Build(combinedFinally, compound, Role.FinallyHandler));
                        }
                    }

                    return compound;
                default:
                    return new Leaf(statement);
            }
        }

        public NodeList Root => _root;

        public bool Mentions(int local) =>
            StructuredExpressionWalk.All(ToBlock()).Any(expression => expression is SemanticExpression.Local found && found.Id == local);

        public StructuredStatement.Block ToBlock() => ToBlock(_root);

        private static StructuredStatement.Block ToBlock(NodeList list) =>
            StructuredStatementFactory.Block(list.Items.Select(ToStatement));

        public static StructuredStatement ToStatement(Node node)
        {
            if (node is Leaf leaf)
            {
                return leaf.Statement;
            }

            var compound = (Compound)node;
            switch (compound.Template)
            {
                case StructuredStatement.Block:
                    return ToBlock(compound.Children[0]!);
                case StructuredStatement.If conditional:
                {
                    var then = ToBlock(compound.Children[0]!);
                    var otherwise = compound.Children[1] is { Items.Count: > 0 } list ? ToBlock(list) : null;
                    if (then.Statements.IsEmpty && otherwise is not null)
                    {
                        return conditional with
                        {
                            Condition = StructuredStatementFactory.Negate(conditional.Condition),
                            Then = otherwise,
                            Else = null
                        };
                    }

                    return conditional with { Then = then, Else = otherwise };
                }
                case StructuredStatement.While loop:
                    return loop with { Body = ToBlock(compound.Children[0]!) };
                case StructuredStatement.DoWhile loop:
                    return loop with { Body = ToBlock(compound.Children[0]!) };
                case StructuredStatement.For loop:
                    return loop with { Body = ToBlock(compound.Children[0]!) };
                case StructuredStatement.ForEach loop:
                    return loop with { Body = ToBlock(compound.Children[0]!) };
                case StructuredStatement.Using scope:
                    return scope with { Body = ToBlock(compound.Children[0]!) };
                case StructuredStatement.Switch selection:
                    return selection with
                    {
                        Cases = [.. selection.Cases.Select((item, index) => item with { Body = ToBlock(compound.Children[index]!) })],
                        Default = ToBlock(compound.Children[^1]!)
                    };
                case StructuredStatement.Try region:
                    if (!region.Catches.IsDefaultOrEmpty)
                    {
                        var catches = System.Collections.Immutable.ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(region.Catches.Length);
                        for (var i = 0; i < region.Catches.Length; i++)
                        {
                            catches.Add(region.Catches[i] with { Body = ToBlock(compound.Children[1 + i]!) });
                        }

                        var multiFinally = region.Finally is not null
                            ? ToBlock(compound.Children[1 + region.Catches.Length]!)
                            : null;
                        return region with
                        {
                            Body = ToBlock(compound.Children[0]!),
                            Catches = catches.MoveToImmutable(),
                            Finally = multiFinally
                        };
                    }

                    return region with
                    {
                        Body = ToBlock(compound.Children[0]!),
                        Handler = ToBlock(compound.Children[1]!),
                        Finally = region.Finally is { } cf && !ReferenceEquals(cf, region.Handler)
                            ? ToBlock(compound.Children[2]!)
                            : region.Finally
                    };
                default:
                    throw new InvalidOperationException(compound.Template.GetType().Name);
            }
        }

        public static IEnumerable<Node> Descendants(NodeList list)
        {
            foreach (var node in list.Items)
            {
                yield return node;
                if (node is Compound compound)
                {
                    foreach (var child in compound.Children)
                    {
                        if (child is null)
                        {
                            continue;
                        }

                        foreach (var inner in Descendants(child))
                        {
                            yield return inner;
                        }
                    }
                }
            }
        }

        public static int Depth(NodeList list)
        {
            var depth = 0;
            for (var current = list; current.Parent is { } parent; current = parent.Owner)
            {
                depth++;
            }

            return depth;
        }

        /// <summary>有 goto 指向的标签：深的先，同深度靠后的先。</summary>
        public List<string> TargetedLabels()
        {
            var targeted = new HashSet<string>(StringComparer.Ordinal);
            var labels = new List<(string Name, int Depth, int Order)>();
            var order = 0;
            foreach (var node in Descendants(_root))
            {
                order++;
                if (node is Leaf { Statement: StructuredStatement.Goto jump })
                {
                    targeted.Add(jump.TargetLabel);
                }
                else if (node is Leaf { Statement: StructuredStatement.Label label })
                {
                    labels.Add((label.Name, Depth(node.Owner), order));
                }
            }

            return [.. labels
                .Where(item => targeted.Contains(item.Name))
                .OrderByDescending(item => item.Depth)
                .ThenByDescending(item => item.Order)
                .Select(item => item.Name)];
        }

        /// <summary>
        /// 收尾整理：没人跳的标签删掉；<c>if (c) { …; f = true; } if (!f) { R }</c> 并成 else；没人读的标志连同赋值删掉；
        /// 空守卫删掉。
        /// </summary>
        public void Cleanup(IReadOnlySet<int> flags)
        {
            var targeted = new HashSet<string>(StringComparer.Ordinal);
            foreach (var node in Descendants(_root))
            {
                if (node is Leaf { Statement: StructuredStatement.Goto jump })
                {
                    targeted.Add(jump.TargetLabel);
                }
            }

            foreach (var node in Descendants(_root).ToList())
            {
                if (node is Leaf { Statement: StructuredStatement.Label label } && !targeted.Contains(label.Name))
                {
                    node.Owner.Items.Remove(node);
                }
            }

            MergeGuards(_root, flags);
            var read = new HashSet<int>();
            foreach (var node in Descendants(_root))
            {
                foreach (var id in ReadLocals(node))
                {
                    read.Add(id);
                }
            }

            foreach (var node in Descendants(_root).ToList())
            {
                if (node is Leaf leaf
                    && FlagAssignment(leaf, flags) is { } assigned
                    && !read.Contains(assigned))
                {
                    node.Owner.Items.Remove(node);
                }
            }

            DropEmptyGuards(_root, flags);
            FlattenGuards(_root, flags);
            DropEchoedJumps(_root, flags);
            DropRepeatedFlagTests(_root, flags);
        }

        /// <summary>
        /// 紧挨着的两条 <c>if (f) { …; break; }</c>（同一标志、前一条的 then 必然跳走）：f 为真时前一条已经跳走，
        /// 为假时后一条也不进——后一条多余（几处 goto 同一标签外移后各留一份测试）。
        /// </summary>
        private static void DropRepeatedFlagTests(NodeList list, IReadOnlySet<int> flags)
        {
            foreach (var node in list.Items.ToList())
            {
                if (node is Compound compound)
                {
                    foreach (var child in compound.Children)
                    {
                        if (child is not null)
                        {
                            DropRepeatedFlagTests(child, flags);
                        }
                    }
                }
            }

            for (var index = list.Items.Count - 1; index >= 1; index--)
            {
                if (list.Items[index] is Compound { Template: StructuredStatement.If second } secondIf
                    && secondIf.Children[1] is null or { Items.Count: 0 }
                    && second.Condition is SemanticExpression.Local tested
                    && flags.Contains(tested.Id)
                    && list.Items[index - 1] is Compound { Template: StructuredStatement.If first } firstIf
                    && firstIf.Children[1] is null or { Items.Count: 0 }
                    && first.Condition is SemanticExpression.Local previous
                    && previous.Id == tested.Id
                    && firstIf.Children[0]!.Items is [.., Leaf { Statement: var exit }]
                    && exit is StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto
                        or StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw })
                {
                    list.Items.RemoveAt(index);
                }
            }
        }

        /// <summary>
        /// <c>if (!f) { …; if (!f) { R } … }</c>：外层守卫进来时 f 为假，内层之前没人给 f 赋值的话内层必然成立，摊平。
        /// </summary>
        private static void FlattenGuards(NodeList list, IReadOnlySet<int> flags)
        {
            foreach (var node in list.Items.ToList())
            {
                if (node is not Compound compound)
                {
                    continue;
                }

                foreach (var child in compound.Children)
                {
                    if (child is not null)
                    {
                        FlattenGuards(child, flags);
                    }
                }

                if (compound.Template is not StructuredStatement.If guardIf
                    || compound.Children[1] is { Items.Count: > 0 }
                    || GuardedFlag(guardIf.Condition, flags) is not { } flag)
                {
                    continue;
                }

                var body = compound.Children[0]!;
                for (var index = 0; index < body.Items.Count; index++)
                {
                    var item = body.Items[index];
                    if (item is Compound { Template: StructuredStatement.If innerIf } inner
                        && inner.Children[1] is null or { Items.Count: 0 }
                        && GuardedFlag(innerIf.Condition, flags) == flag
                        && !Tree.HasForeignLabels(inner.Children[0]!.Items))
                    {
                        var moved = inner.Children[0]!.Items.ToList();
                        body.Items.RemoveAt(index);
                        body.InsertRange(index, moved);
                        index--;
                        continue;
                    }

                    if (item is Leaf ? FlagAssignment((Leaf)item, flags) == flag : item is Compound nested && nested.Children.Any(child => child is not null && Assigns(child, flag)))
                    {
                        break;
                    }
                }
            }
        }

        /// <summary><c>if (f) { break; } break;</c>（continue 同理）：两条路去同一处，按标志的分叉没用。</summary>
        private static void DropEchoedJumps(NodeList list, IReadOnlySet<int> flags)
        {
            foreach (var node in list.Items.ToList())
            {
                if (node is Compound compound)
                {
                    foreach (var child in compound.Children)
                    {
                        if (child is not null)
                        {
                            DropEchoedJumps(child, flags);
                        }
                    }
                }
            }

            for (var index = list.Items.Count - 2; index >= 0; index--)
            {
                if (list.Items[index] is Compound { Template: StructuredStatement.If conditional } branch
                    && FlagTest(conditional.Condition, flags)
                    && branch.Children[1] is null or { Items.Count: 0 }
                    && branch.Children[0] is { Items: [Leaf { Statement: var jump }] }
                    && jump is StructuredStatement.Break or StructuredStatement.Continue
                    && list.Items[index + 1] is Leaf { Statement: var following }
                    && following.GetType() == jump.GetType())
                {
                    list.Items.RemoveAt(index);
                }
            }
        }

        private static void MergeGuards(NodeList list, IReadOnlySet<int> flags)
        {
            for (var index = 0; index < list.Items.Count; index++)
            {
                if (list.Items[index] is Compound compound)
                {
                    foreach (var child in compound.Children)
                    {
                        if (child is not null)
                        {
                            MergeGuards(child, flags);
                        }
                    }
                }
            }

            for (var index = 0; index + 1 < list.Items.Count; index++)
            {
                if (list.Items[index] is not Compound { Template: StructuredStatement.If } branch
                    || list.Items[index + 1] is not Compound { Template: StructuredStatement.If guardIf } guard
                    || guard.Children[1] is { Items.Count: > 0 }
                    || GuardedFlag(guardIf.Condition, flags) is not { } flag)
                {
                    continue;
                }

                var then = branch.Children[0]!;
                var otherwise = branch.Children[1];
                var rest = guard.Children[0]!;
                if (HasForeignLabels(rest.Items))
                {
                    continue;
                }

                NodeList destination;
                if (EndsWithSet(then, flag) && (otherwise is null || !Assigns(otherwise, flag)))
                {
                    destination = otherwise ?? new NodeList(branch, Role.Else);
                    branch.Children[1] = destination;
                }
                else if (otherwise is not null && EndsWithSet(otherwise, flag) && !Assigns(then, flag))
                {
                    destination = then;
                }
                else
                {
                    continue;
                }

                var moved = rest.Items.ToList();
                list.Items.RemoveAt(index + 1);
                foreach (var node in moved)
                {
                    destination.Add(node);
                }

                index--;
            }
        }

        private static void DropEmptyGuards(NodeList list, IReadOnlySet<int> flags)
        {
            for (var index = list.Items.Count - 1; index >= 0; index--)
            {
                if (list.Items[index] is not Compound compound)
                {
                    continue;
                }

                foreach (var child in compound.Children)
                {
                    if (child is not null)
                    {
                        DropEmptyGuards(child, flags);
                    }
                }

                if (compound.Template is StructuredStatement.If conditional
                    && compound.Children[0]!.Items.Count == 0
                    && compound.Children[1] is null or { Items.Count: 0 }
                    && FlagTest(conditional.Condition, flags))
                {
                    list.Items.RemoveAt(index);
                }
            }
        }

        private static bool EndsWithSet(NodeList list, int flag) =>
            list.Items.Count > 0
            && list.Items[^1] is Leaf
            {
                Statement: StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Constant { Value: true }
                    }
                }
            }
            && target.Id == flag;

        private static bool Assigns(NodeList list, int flag) =>
            Descendants(list).Any(node => node is Leaf
            {
                Statement: StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target }
                }
            } && target.Id == flag);

        private static int? GuardedFlag(SemanticExpression condition, IReadOnlySet<int> flags) =>
            condition is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local local }
            && flags.Contains(local.Id)
                ? local.Id
                : null;

        private static bool FlagTest(SemanticExpression condition, IReadOnlySet<int> flags) =>
            condition is SemanticExpression.Local local && flags.Contains(local.Id)
            || GuardedFlag(condition, flags) is not null;

        private static int? FlagAssignment(Leaf leaf, IReadOnlySet<int> flags) =>
            leaf.Statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Constant
                }
            }
            && flags.Contains(target.Id)
                ? target.Id
                : null;

        /// <summary>节点自身（不含子语句表）读到的局部：条件、选择子、语句里除赋值目标以外的局部。</summary>
        private static IEnumerable<int> ReadLocals(Node node)
        {
            IEnumerable<SemanticExpression> expressions = node switch
            {
                Leaf { Statement: StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } assign } } =>
                    SemanticExpressionWalk.All(assign.Value),
                Leaf leaf => StructuredExpressionWalk.All(leaf.Statement),
                Compound compound => TemplateExpressions(compound.Template).SelectMany(SemanticExpressionWalk.All),
                _ => []
            };
            foreach (var expression in expressions)
            {
                if (expression is SemanticExpression.Local local)
                {
                    yield return local.Id;
                }
            }
        }

        /// <summary>
        /// <paramref name="items"/>（同一张语句表里连续的一段）顶层的标签里，有没有从这段之外跳进来的。
        /// 嵌在更深的块里的标签只能从同一块里跳（C# 作用域），不用管。
        /// </summary>
        public static bool HasForeignLabels(IReadOnlyCollection<Node> items)
        {
            var names = new HashSet<string>(StringComparer.Ordinal);
            foreach (var node in items)
            {
                if (node is Leaf { Statement: StructuredStatement.Label label })
                {
                    names.Add(label.Name);
                }
            }

            if (names.Count == 0)
            {
                return false;
            }

            var owner = items.First().Owner;
            var root = owner;
            while (root.Parent is { } parent)
            {
                root = parent.Owner;
            }

            var set = new HashSet<Node>(items);
            foreach (var node in Descendants(root))
            {
                if (node is Leaf { Statement: StructuredStatement.Goto jump }
                    && names.Contains(jump.TargetLabel)
                    && !IsInside(node, owner, set))
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary><paramref name="node"/> 是否在 <paramref name="list"/> 的 <paramref name="items"/> 这几项（含其子树）里。</summary>
        public static bool IsInside(Node node, NodeList list, HashSet<Node> items)
        {
            var current = node;
            while (current.Owner != list)
            {
                if (current.Owner.Parent is not { } parent)
                {
                    return false;
                }

                current = parent;
            }

            return items.Contains(current);
        }

        public static bool IsAttached(Node node, NodeList root)
        {
            var current = node;
            while (true)
            {
                if (!current.Owner.Items.Contains(current))
                {
                    return false;
                }

                if (current.Owner == root)
                {
                    return true;
                }

                if (current.Owner.Parent is not { } parent)
                {
                    return false;
                }

                current = parent;
            }
        }
    }

    /// <summary>消掉指向一个标签的全部 goto。失败时树可能已改了一半，调用方丢弃这棵树。</summary>
    private sealed class Eliminator(Tree tree, string label, int flagId, bool returnsVoid, bool copyExitTail, bool allowRelayJumps, bool allowRelayFlags)
    {
        private SemanticExpression.Local? _flag;
        private readonly List<int> _allocatedFlags = [];
        private int _nextExtraFlagId = flagId + 1;

        /// <summary>跳过的区间里有外来标签、改成按标签分段各自加守卫（标签留在外层）。</summary>
        private bool _segmented;

        private EvidenceSet _evidence = EvidenceSet.Empty;

        public bool UsedFlag => _flag is not null;

        public IReadOnlyList<int> AllocatedFlags => _allocatedFlags;

        public int NextAvailableLocalId => _allocatedFlags.Count == 0 ? flagId : Math.Max(flagId + 1, _nextExtraFlagId);

        public bool Run(out string failure)
        {
            failure = "";
            Leaf? labelLeaf = null;
            var jumps = new List<Leaf>();
            foreach (var node in Tree.Descendants(tree.Root))
            {
                switch (node)
                {
                    case Leaf { Statement: StructuredStatement.Label found } leaf when found.Name == label:
                        labelLeaf = leaf;
                        break;
                    case Leaf { Statement: StructuredStatement.Goto jump } leaf when jump.TargetLabel == label:
                        jumps.Add(leaf);
                        break;
                }
            }

            if (labelLeaf is null || jumps.Count == 0)
            {
                failure = "没有标签或没有跳转";
                return false;
            }

            _evidence = labelLeaf.Statement.Evidence;
            var target = labelLeaf.Owner;
            foreach (var jump in jumps)
            {
                if (!Reaches(jump, target, out failure))
                {
                    return false;
                }
            }

            // L 之后一路走到方法末尾只有几句（return x; / 写个字段再 return）：每处 goto 换成这段尾巴的拷贝。
            if (copyExitTail)
            {
                failure = "续流不是短的收尾";
                return InlineExitTail(labelLeaf, jumps);
            }

            foreach (var jump in jumps)
            {
                if (!Tree.IsAttached(jump, tree.Root) || DirectJump(jump, target) is not null)
                {
                    continue;
                }

                if (!MoveOut(jump, target, out failure))
                {
                    return false;
                }
            }

            if (!EliminateSiblings(target, labelLeaf, out failure))
            {
                return false;
            }

            var initAt = -1;
            if (UsedFlag)
            {
                var labelIndex = target.Items.IndexOf(labelLeaf);
                for (var index = 0; index < labelIndex; index++)
                {
                    if (_segmented || Mentions(target.Items[index], flagId))
                    {
                        // 分段守卫时标签留在外层，别处可以从任何位置跳进来：初值放在表头。
                        initAt = index;
                        target.Insert(index, Assign(false));
                        break;
                    }
                }
            }

            foreach (var node in Tree.Descendants(tree.Root))
            {
                if (node is Leaf { Statement: StructuredStatement.Goto jump } && jump.TargetLabel == label)
                {
                    failure = "还有没消掉的跳转";
                    return false;
                }
            }

            var at = target.Items.IndexOf(labelLeaf);
            target.Items.RemoveAt(at);
            if (initAt >= 0
                && target.Items.Take(at).Skip(initAt + 1).Any(node =>
                    node is Leaf { Statement: StructuredStatement.Label }
                    || node is Compound compound && compound.Children.Any(child => child is not null
                        && Tree.Descendants(child).Any(inner => inner is Leaf { Statement: StructuredStatement.Label }))))
            {
                // L 之前、初值之后还夹着别的标签：从那里回跳进来时标志得已经清掉。
                target.Insert(at, Assign(false));
            }

            return true;
        }

        /// <summary>
        /// 只抄一句 return：带真正语句的尾巴在源码里多半是标志 / break 之后的公共收尾（clang 把标志线程化掉了），
        /// 抄进每处跳转反而离源码更远；光秃的 return（含 void 方法末尾）就是源码里的提前 return。
        /// </summary>
        private const int MaximumExitTailStatements = 1;

        private const int MaximumExitTailCopies = 24;

        /// <summary>
        /// L 之后的续流（同表后面的语句；表尽了沿 if 臂 / 块往外接）在到达 return / throw 或方法末尾之前只有几句、
        /// 不含标签和跳转：每处 goto L 换成这段续流的拷贝（落到方法末尾的补一句 <c>return;</c>）。
        /// </summary>
        private bool InlineExitTail(Leaf labelLeaf, List<Leaf> jumps)
        {
            var tail = new List<StructuredStatement>();
            var closed = false;
            var list = labelLeaf.Owner;
            var index = list.Items.IndexOf(labelLeaf) + 1;
            while (!closed)
            {
                for (; index < list.Items.Count; index++)
                {
                    var statement = Tree.ToStatement(list.Items[index]);
                    if (!Copyable(statement))
                    {
                        return false;
                    }

                    tail.Add(statement);
                    if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw })
                    {
                        closed = true;
                        break;
                    }
                }

                if (closed)
                {
                    break;
                }

                if (list.Role == Role.Root)
                {
                    if (!returnsVoid)
                    {
                        // 有返回值的方法从末尾直落本身就不成立，不往这里抄。
                        return false;
                    }

                    tail.Add(new StructuredStatement.Semantic(new SemanticStatement.Return(null, _evidence), _evidence));
                    closed = true;
                    break;
                }

                if (list.Role is not (Role.Then or Role.Else or Role.BlockBody) || list.Parent is not { } parent)
                {
                    return false;
                }

                list = parent.Owner;
                index = list.Items.IndexOf(parent) + 1;
            }

            var size = tail.Sum(Count);
            if (size > MaximumExitTailStatements || size * jumps.Count > MaximumExitTailCopies)
            {
                return false;
            }

            // 若某个 goto 位于更深的 try/finally/using/foreach 保护域内，抄入标签之后的 return/throw
            // 会改变异常归属或在 finally/Dispose 之前提前求值（甚至把 return x 提到 finally 写 x 之前）。
            // 仅允许无副作用且不读局部的裸 return; 或 return 常量 跨保护域。
            var labelDepth = ProtectedScopeDepth(labelLeaf);
            if (jumps.Any(jump => ProtectedScopeDepth(jump) > labelDepth)
                && !tail.All(IsProtectedBoundarySafeExit))
            {
                return false;
            }

            foreach (var jump in jumps)
            {
                var owner = jump.Owner;
                var at = owner.Items.IndexOf(jump);
                owner.Items.RemoveAt(at);
                owner.InsertRange(at, tail.Select(Tree.BuildNode));
            }

            return true;
        }

        private static int ProtectedScopeDepth(Node node)
        {
            var depth = 0;
            for (var list = node.Owner; list is not null; list = list.Parent?.Owner)
            {
                if (list.Role is Role.TryBody or Role.FinallyBody or Role.UsingBody
                    || list.Parent is Compound { Template: StructuredStatement.ForEach })
                {
                    depth++;
                }
            }

            return depth;
        }

        private static bool IsProtectedBoundarySafeExit(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return { Value: null or SemanticExpression.Constant }
            };

        /// <summary>能整段抄走的续流语句：普通语句与只含普通语句的 if，不带标签、跳转、循环、try。</summary>
        private static bool Copyable(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic => true,
                StructuredStatement.If conditional =>
                    conditional.Then.Statements.All(Copyable)
                    && (conditional.Else is null || conditional.Else.Statements.All(Copyable)),
                StructuredStatement.Block block => block.Statements.All(Copyable),
                _ => false
            };

        private static int Count(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.If conditional =>
                    1 + conditional.Then.Statements.Sum(Count) + (conditional.Else?.Statements.Sum(Count) ?? 0),
                StructuredStatement.Block block => block.Statements.Sum(Count),
                _ => 1
            };

        private SemanticExpression.Local Flag()
        {
            if (_flag is null)
            {
                _flag = new SemanticExpression.Local(flagId, null, Bool, EvidenceSet.Empty);
                _allocatedFlags.Add(flagId);
            }

            return _flag;
        }

        private SemanticExpression.Local AllocateExtraFlag()
        {
            var id = _nextExtraFlagId++;
            _allocatedFlags.Add(id);
            return new SemanticExpression.Local(id, null, Bool, EvidenceSet.Empty);
        }

        private Leaf Assign(bool value) => AssignLocal(Flag(), value);

        private Leaf AssignLocal(SemanticExpression.Local target, bool value) =>
            new(new StructuredStatement.Semantic(
                new SemanticStatement.Assign(
                    target,
                    new SemanticExpression.Constant(value, Bool, _evidence),
                    _evidence),
                _evidence));

        private Leaf Break() => new(new StructuredStatement.Break(_evidence));

        private Leaf Continue() => new(new StructuredStatement.Continue(_evidence));

        /// <summary>
        /// 正在跳往 L 时要跳过的一段：顶层标签留在原处（别处还会跳进来），标签之间的各段分别包进 <c>if (!f)</c>。
        /// <paramref name="dropLeadingDead"/> 为真时第一个标签之前的语句到不了（无条件跳转之后），直接删。
        /// </summary>
        private List<Node> Segments(List<Node> region, bool dropLeadingDead)
        {
            _segmented = true;
            var result = new List<Node>();
            var segment = new List<Node>();
            var leading = dropLeadingDead;
            void Flush()
            {
                if (segment.Count > 0)
                {
                    result.Add(NewIf(StructuredStatementFactory.Negate(Flag()), segment));
                    segment = [];
                }
            }

            foreach (var node in region)
            {
                if (node is Leaf { Statement: StructuredStatement.Label })
                {
                    leading = false;
                    Flush();
                    result.Add(node);
                    continue;
                }

                if (!leading)
                {
                    segment.Add(node);
                }
            }

            Flush();
            return result;
        }

        private Compound NewIf(SemanticExpression condition, IEnumerable<Node> then)
        {
            var compound = new Compound(new StructuredStatement.If(
                condition,
                StructuredStatementFactory.Block([]),
                null,
                _evidence));
            var list = new NodeList(compound, Role.Then);
            foreach (var node in then)
            {
                list.Add(node);
            }

            compound.Children.Add(list);
            compound.Children.Add(null);
            return compound;
        }

        private Compound NewLoop(StructuredStatement template, IEnumerable<Node> body)
        {
            var compound = new Compound(template);
            var list = new NodeList(compound, Role.LoopBody);
            foreach (var node in body)
            {
                list.Add(node);
            }

            compound.Children.Add(list);
            return compound;
        }

        private static bool Mentions(Node node, int id) =>
            node is Leaf leaf
                ? StructuredExpressionWalk.All(leaf.Statement).Any(item => item is SemanticExpression.Local local && local.Id == id)
                : node is Compound compound
                    && (TemplateMentions(compound.Template, id)
                        || compound.Children.Any(child => child is not null && child.Items.Any(item => Mentions(item, id))));

        private static bool TemplateMentions(StructuredStatement template, int id) =>
            TemplateExpressions(template)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(item => item is SemanticExpression.Local local && local.Id == id);

        /// <summary>从 goto 往外走得到 L 所在的语句表，且路上不穿过 finally（体或处理器）。</summary>
        private static bool Reaches(Leaf jump, NodeList target, out string failure)
        {
            failure = "";
            for (var list = jump.Owner; ; list = list.Parent!.Owner)
            {
                if (list == target)
                {
                    return true;
                }

                if (list.Role is Role.FinallyBody or Role.FinallyHandler or Role.UsingBody
                    || list.Parent is Compound { Template: StructuredStatement.ForEach })
                {
                    failure = "跨 finally/using/foreach";
                    return false;
                }

                if (list.Parent is null)
                {
                    failure = "标签不在 goto 的外层（跳进块里）";
                    return false;
                }
            }
        }

        /// <summary>goto 已经直接在 L 的语句表里（无条件），或是那张表里一条只含它的 <c>if (c) goto L</c>。</summary>
        private static Node? DirectJump(Leaf jump, NodeList target)
        {
            if (jump.Owner == target)
            {
                return jump;
            }

            return ConditionalJump(jump) is { } conditional && conditional.Owner == target ? conditional : null;
        }

        /// <summary><c>if (c) { goto L; }</c>（没有 else）里的那条 if。</summary>
        private static Compound? ConditionalJump(Leaf jump) =>
            jump.Owner is { Role: Role.Then, Items.Count: 1, Parent: { Template: StructuredStatement.If } branch }
            && branch.Children[1] is null or { Items.Count: 0 }
                ? branch
                : null;

        private static bool IsJumpTo(Node node, string label) =>
            node is Leaf { Statement: StructuredStatement.Goto jump } && jump.TargetLabel == label
            || node is Compound { Template: StructuredStatement.If } branch
            && branch.Children[0] is { Items: [Leaf { Statement: StructuredStatement.Goto inner }] }
            && inner.TargetLabel == label
            && branch.Children[1] is null or { Items.Count: 0 };

        private bool MoveOut(Leaf jumpLeaf, NodeList target, out string failure)
        {
            failure = "";
            Node jump = jumpLeaf;
            SemanticExpression? condition = null;
            if (ConditionalJump(jumpLeaf) is { } conditional)
            {
                jump = conditional;
                condition = ((StructuredStatement.If)conditional.Template).Condition;
            }

            // 到 L 的路上若先经过一个循环 / switch，而中间只隔着 if、块、try 体 / catch、using：在原处直接
            // f = true; break; 跳出它，不用一层层加守卫。
            if (NearestBreakable(jump, target) is { } breakable)
            {
                var flag = Flag();
                if (condition is null)
                {
                    var inner = jump.Owner;
                    var position = inner.Items.IndexOf(jump);
                    var rest = inner.Items.GetRange(position + 1, inner.Items.Count - position - 1);
                    if (Tree.HasForeignLabels(rest))
                    {
                        failure = "无条件跳转之后夹着别处要跳进来的标签";
                        return false;
                    }

                    inner.Items.RemoveRange(position + 1, rest.Count);
                    inner.Set(position, Assign(true));
                    inner.Insert(position + 1, Break());
                }
                else
                {
                    var then = ((Compound)jump).Children[0]!;
                    then.Items.Clear();
                    if (!(condition is SemanticExpression.Local { Id: var tested } && tested == flagId))
                    {
                        then.Add(Assign(true));
                    }

                    then.Add(Break());
                }

                var after = breakable.Owner;
                var next = NewIf(flag, [jumpLeaf]);
                after.Insert(after.Items.IndexOf(breakable) + 1, next);
                jump = next;
                condition = flag;
            }

            while (jump.Owner != target)
            {
                var inner = jump.Owner;
                var statement = inner.Parent!;
                var outer = statement.Owner;
                var at = outer.Items.IndexOf(statement);
                var position = inner.Items.IndexOf(jump);
                var flag = Flag();
                var byBreak = inner.Role is Role.LoopBody or Role.Case or Role.Default;
                if (condition is null)
                {
                    if (byBreak)
                    {
                        inner.Set(position, Assign(true));
                        inner.Insert(position + 1, Break());
                    }
                    else
                    {
                        var rest = inner.Items.GetRange(position + 1, inner.Items.Count - position - 1);
                        inner.Items.RemoveRange(position + 1, rest.Count);
                        inner.Set(position, Assign(true));
                        if (Tree.HasForeignLabels(rest))
                        {
                            inner.InsertRange(position + 1, Segments(rest, dropLeadingDead: true));
                        }
                    }
                }
                else
                {
                    var branch = (Compound)jump;
                    var testsFlag = condition is SemanticExpression.Local { Id: var tested } && tested == flagId;
                    if (byBreak)
                    {
                        var then = branch.Children[0]!;
                        then.Items.Clear();
                        if (!testsFlag)
                        {
                            then.Add(Assign(true));
                        }

                        then.Add(Break());
                    }
                    else
                    {
                        var rest = inner.Items.GetRange(position + 1, inner.Items.Count - position - 1);
                        inner.Items.RemoveRange(position + 1, rest.Count);
                        if (Tree.HasForeignLabels(rest))
                        {
                            if (testsFlag)
                            {
                                inner.Items.RemoveAt(position);
                                inner.InsertRange(position, Segments(rest, dropLeadingDead: false));
                            }
                            else
                            {
                                var setter = branch.Children[0]!;
                                setter.Items.Clear();
                                setter.Add(Assign(true));
                                inner.InsertRange(position + 1, Segments(rest, dropLeadingDead: false));
                            }
                        }
                        else if (testsFlag)
                        {
                            inner.Items.RemoveAt(position);
                            if (rest.Count > 0)
                            {
                                inner.Insert(position, NewIf(StructuredStatementFactory.Negate(flag), rest));
                            }
                        }
                        else
                        {
                            var then = branch.Children[0]!;
                            then.Items.Clear();
                            then.Add(Assign(true));
                            if (rest.Count > 0)
                            {
                                var otherwise = new NodeList(branch, Role.Else);
                                foreach (var node in rest)
                                {
                                    otherwise.Add(node);
                                }

                                branch.Children[1] = otherwise;
                            }
                        }
                    }
                }

                var next = NewIf(flag, [jumpLeaf]);
                outer.Insert(at + 1, next);
                jump = next;
                condition = flag;
            }

            return true;
        }

        /// <summary>
        /// 从 <paramref name="jump"/> 往外、到 <paramref name="target"/> 之前遇到的第一个循环 / switch——中间只能隔着
        /// if 臂、块、try 体、catch、using（break 从这些里面照样跳出那个循环 / switch）。紧挨着的那层本身就是循环体 / case 时
        /// 交给逐层外移处理（结果相同）。
        /// </summary>
        private static Compound? NearestBreakable(Node jump, NodeList target)
        {
            var list = jump.Owner;
            if (list.Role is Role.LoopBody or Role.Case or Role.Default)
            {
                return null;
            }

            while (list != target && list.Parent is { } parent)
            {
                switch (list.Role)
                {
                    case Role.LoopBody or Role.Case or Role.Default:
                        return parent;
                    case Role.Then or Role.Else or Role.BlockBody or Role.TryBody or Role.CatchHandler or Role.UsingBody:
                        list = parent.Owner;
                        continue;
                    default:
                        return null;
                }
            }

            return null;
        }

        private bool EliminateSiblings(NodeList target, Leaf labelLeaf, out string failure)
        {
            failure = "";
            while (true)
            {
                var labelIndex = target.Items.IndexOf(labelLeaf);
                var forward = -1;
                var backwards = new List<int>();
                for (var index = 0; index < target.Items.Count; index++)
                {
                    if (!IsJumpTo(target.Items[index], label))
                    {
                        continue;
                    }

                    if (index < labelIndex)
                    {
                        forward = index;
                    }
                    else
                    {
                        backwards.Add(index);
                    }
                }

                if (forward >= 0)
                {
                    if (!EliminateForward(target, forward, labelIndex, out failure))
                    {
                        return false;
                    }

                    continue;
                }

                if (backwards.Count > 0)
                {
                    if (!EliminateBackwards(target, backwards, labelIndex, out failure))
                    {
                        return false;
                    }

                    continue;
                }

                return true;
            }
        }

        private bool EliminateForward(NodeList target, int jumpIndex, int labelIndex, out string failure)
        {
            failure = "";
            var jump = target.Items[jumpIndex];
            var region = target.Items.GetRange(jumpIndex + 1, labelIndex - jumpIndex - 1);
            if (Tree.HasForeignLabels(region))
            {
                // 区间里有别处要跳进来的标签：跳转处置标志，标签之间的各段分别守卫。
                target.Items.RemoveRange(jumpIndex, labelIndex - jumpIndex);
                var replacement = new List<Node>();
                if (jump is Compound conditional)
                {
                    var condition = ((StructuredStatement.If)conditional.Template).Condition;
                    if (!(condition is SemanticExpression.Local { Id: var tested } && tested == flagId))
                    {
                        replacement.Add(NewIf(condition, [Assign(true)]));
                    }

                    replacement.AddRange(Segments(region, dropLeadingDead: false));
                }
                else
                {
                    replacement.Add(Assign(true));
                    replacement.AddRange(Segments(region, dropLeadingDead: true));
                }

                target.InsertRange(jumpIndex, replacement);
                return true;
            }

            target.Items.RemoveRange(jumpIndex, labelIndex - jumpIndex);
            if (jump is Compound branch && region.Count > 0)
            {
                var condition = ((StructuredStatement.If)branch.Template).Condition;
                var guard = new Compound(new StructuredStatement.If(
                    StructuredStatementFactory.Negate(condition),
                    StructuredStatementFactory.Block([]),
                    null,
                    branch.Template.Evidence));
                var then = new NodeList(guard, Role.Then);
                foreach (var node in region)
                {
                    then.Add(node);
                }

                guard.Children.Add(then);
                guard.Children.Add(null);
                target.Insert(jumpIndex, guard);
            }

            return true;
        }

        /// <summary>
        /// 统一消解指向同一标签的一组同级回跳边：
        /// 当存在多条回跳边 <c>b_1 &lt; b_2 &lt; … &lt; b_m</c> 时，在无外来标签、无逃逸 break/continue 的最大前缀区间上
        /// 一次性归约为单层循环（中间回跳直接化为该循环的 <c>continue</c>，末尾条件回跳化为 <c>if (!cond) break;</c>），
        /// 彻底杜绝按回跳逐条套壳产生的 <c>K</c> 层同心 <c>do { flag = false; … } while (flag);</c> 退化。
        /// </summary>
        private bool EliminateBackwards(NodeList target, IReadOnlyList<int> backwards, int labelIndex, out string failure)
        {
            failure = "";
            if (backwards.Count == 1)
            {
                return EliminateSingleBackward(target, backwards[0], labelIndex, out failure);
            }

            var chosen = -1;
            for (var i = backwards.Count - 1; i >= 0; i--)
            {
                var candidateEnd = backwards[i];
                var span = target.Items.GetRange(labelIndex + 1, candidateEnd - labelIndex - 1);
                if (Tree.HasForeignLabels(span))
                {
                    continue;
                }

                if (!span.Any(node => FreeJump(node, breakBound: false, continueBound: false)))
                {
                    chosen = i;
                    break;
                }

                var endNode = target.Items[candidateEnd];
                var spanNeverExits = endNode is not Compound;
                if (CanRelaySpan(target, span, spanNeverExits))
                {
                    chosen = i;
                    break;
                }
            }

            if (chosen <= 0)
            {
                return EliminateSingleBackward(target, backwards[0], labelIndex, out failure);
            }

            var lastJumpIndex = backwards[chosen];
            var intermediateSet = new HashSet<int>(backwards.Take(chosen));
            var lastJump = target.Items[lastJumpIndex];
            var originalItems = new List<Node>(lastJumpIndex - labelIndex);
            for (var index = labelIndex + 1; index < lastJumpIndex; index++)
            {
                if (!intermediateSet.Contains(index))
                {
                    originalItems.Add(target.Items[index]);
                }
            }

            var provisionalNeverExits = true;
            if (lastJump is Compound provisionalEndBranch)
            {
                var endCond = ((StructuredStatement.If)provisionalEndBranch.Template).Condition;
                var endTestsFlag = endCond is SemanticExpression.Local { Id: var endId } && endId == flagId;
                var tempBody = target.Items.GetRange(labelIndex + 1, lastJumpIndex - labelIndex - 1);
                if (!(endTestsFlag && AlwaysSets(tempBody, flagId)))
                {
                    provisionalNeverExits = false;
                }
            }

            if (!PrepareRelayPlan(target, originalItems, provisionalNeverExits, out var breakFlag, out var continueFlag, out var postLoopNodes, out failure))
            {
                return false;
            }

            var anyTestsFlag = IsFlagJump(lastJump);
            var body = new List<Node>(lastJumpIndex - labelIndex);
            for (var index = labelIndex + 1; index < lastJumpIndex; index++)
            {
                var item = target.Items[index];
                if (!intermediateSet.Contains(index))
                {
                    anyTestsFlag |= Mentions(item, flagId);
                    RelayNodeIntoList(item, body, breakBound: false, breakFlag, continueFlag);
                    continue;
                }

                if (item is Compound midBranch)
                {
                    var midCond = ((StructuredStatement.If)midBranch.Template).Condition;
                    anyTestsFlag |= midCond is SemanticExpression.Local { Id: var midId } && midId == flagId;
                    body.Add(NewIf(midCond, [new Leaf(new StructuredStatement.Continue(midBranch.Template.Evidence))]));
                }
                else
                {
                    var ev = item is Leaf midLeaf ? midLeaf.Statement.Evidence : _evidence;
                    body.Add(new Leaf(new StructuredStatement.Continue(ev)));
                }
            }

            target.Items.RemoveRange(labelIndex + 1, lastJumpIndex - labelIndex);

            var neverExits = provisionalNeverExits;
            EvidenceSet loopEvidence = _evidence;
            if (lastJump is Compound endBranch)
            {
                loopEvidence = endBranch.Template.Evidence;
                var endCond = ((StructuredStatement.If)endBranch.Template).Condition;
                if (!neverExits)
                {
                    body.Add(NewIf(
                        StructuredStatementFactory.Negate(endCond),
                        [new Leaf(new StructuredStatement.Break(loopEvidence))]));
                }
            }
            else if (lastJump is Leaf endLeaf)
            {
                loopEvidence = endLeaf.Statement.Evidence;
            }

            if (continueFlag is not null)
            {
                body.Insert(0, AssignLocal(continueFlag, false));
            }

            if (breakFlag is not null)
            {
                body.Insert(0, AssignLocal(breakFlag, false));
            }

            if (anyTestsFlag)
            {
                body.Insert(0, Assign(false));
            }

            var loop = NewLoop(
                new StructuredStatement.While(
                    new SemanticExpression.Constant(true, Bool, loopEvidence),
                    StructuredStatementFactory.Block([]),
                    loopEvidence),
                body);

            if (neverExits)
            {
                TrimUnreachableAfterInfiniteLoop(target, labelIndex + 1);
            }

            target.Insert(labelIndex + 1, loop);
            if (postLoopNodes.Count > 0)
            {
                target.InsertRange(labelIndex + 2, postLoopNodes);
            }

            return true;
        }

        private bool IsFlagJump(Node jump) =>
            jump is Compound { Template: StructuredStatement.If conditional }
            && conditional.Condition is SemanticExpression.Local { Id: var tested }
            && tested == flagId;

        private bool EliminateSingleBackward(NodeList target, int jumpIndex, int labelIndex, out string failure)
        {
            failure = "";
            var jump = target.Items[jumpIndex];
            var region = target.Items.GetRange(labelIndex + 1, jumpIndex - labelIndex - 1);
            if (Tree.HasForeignLabels(region))
            {
                failure = "回跳的区间里有别处要跳进来的标签";
                return false;
            }

            var neverExits = jump is not Compound;
            if (jump is Compound checkBranch)
            {
                var checkCond = ((StructuredStatement.If)checkBranch.Template).Condition;
                var checkTestsFlag = checkCond is SemanticExpression.Local { Id: var testedId } && testedId == flagId;
                if (checkTestsFlag && AlwaysSets(region, flagId))
                {
                    neverExits = true;
                }
            }

            if (!PrepareRelayPlan(target, region, neverExits, out var breakFlag, out var continueFlag, out var postLoopNodes, out failure))
            {
                return false;
            }

            var relayedRegion = new List<Node>(region.Count + 2);
            foreach (var item in region)
            {
                RelayNodeIntoList(item, relayedRegion, breakBound: false, breakFlag, continueFlag);
            }

            if (continueFlag is not null)
            {
                relayedRegion.Insert(0, AssignLocal(continueFlag, false));
            }

            if (breakFlag is not null)
            {
                relayedRegion.Insert(0, AssignLocal(breakFlag, false));
            }

            target.Items.RemoveRange(labelIndex + 1, jumpIndex - labelIndex);
            Compound loop;
            if (jump is Compound branch)
            {
                var condition = ((StructuredStatement.If)branch.Template).Condition;
                var body = relayedRegion;
                var testsFlag = condition is SemanticExpression.Local { Id: var tested } && tested == flagId;
                if (neverExits)
                {
                    // 体的每条正常走完的路都以 f = true 收尾：条件恒真，就是 while (true)（否则编译器以为循环之后还走得到）。
                    loop = NewLoop(
                        new StructuredStatement.While(
                            new SemanticExpression.Constant(true, Bool, branch.Template.Evidence),
                            StructuredStatementFactory.Block([]),
                            branch.Template.Evidence),
                        body);
                }
                else
                {
                    if (testsFlag)
                    {
                        body.Insert(0, Assign(false));
                    }

                    loop = NewLoop(
                        new StructuredStatement.DoWhile(StructuredStatementFactory.Block([]), condition, branch.Template.Evidence),
                        body);
                }
            }
            else
            {
                loop = NewLoop(
                    new StructuredStatement.While(
                        new SemanticExpression.Constant(true, Bool, jump is Leaf leaf ? leaf.Statement.Evidence : EvidenceSet.Empty),
                        StructuredStatementFactory.Block([]),
                        _evidence),
                    relayedRegion);
            }

            if (loop.Template is StructuredStatement.While)
            {
                TrimUnreachableAfterInfiniteLoop(target, labelIndex + 1);
            }

            target.Insert(labelIndex + 1, loop);
            if (postLoopNodes.Count > 0)
            {
                target.InsertRange(labelIndex + 2, postLoopNodes);
            }

            return true;
        }

        private bool CanRelaySpan(NodeList target, IReadOnlyList<Node> nodes, bool neverExits)
        {
            AnalyzeFreeJumps(nodes, out var hasFreeBreak, out var hasFreeContinue, out var freeContinueInSwitch, out var inFinally);
            if (!hasFreeBreak && !hasFreeContinue)
            {
                return true;
            }

            if (!allowRelayJumps || inFinally || !CanRelayFrom(target, hasFreeBreak, hasFreeContinue))
            {
                return false;
            }

            var needBreakFlag = hasFreeBreak && (!neverExits || hasFreeContinue);
            var needContinueFlag = hasFreeContinue && (!neverExits || hasFreeBreak || freeContinueInSwitch);
            return allowRelayFlags || (!needBreakFlag && !needContinueFlag);
        }

        private bool PrepareRelayPlan(
            NodeList target,
            IReadOnlyList<Node> nodes,
            bool neverExits,
            out SemanticExpression.Local? breakFlag,
            out SemanticExpression.Local? continueFlag,
            out List<Node> postLoopNodes,
            out string failure)
        {
            breakFlag = null;
            continueFlag = null;
            postLoopNodes = [];
            failure = "";
            AnalyzeFreeJumps(nodes, out var hasFreeBreak, out var hasFreeContinue, out var freeContinueInSwitch, out var inFinally);
            if (!hasFreeBreak && !hasFreeContinue)
            {
                return true;
            }

            if (!allowRelayJumps || inFinally || !CanRelayFrom(target, hasFreeBreak, hasFreeContinue))
            {
                failure = "回跳区间里的 break / continue 会改绑到新循环";
                return false;
            }

            var needBreakFlag = hasFreeBreak && (!neverExits || hasFreeContinue);
            var needContinueFlag = hasFreeContinue && (!neverExits || hasFreeBreak || freeContinueInSwitch);
            if ((needBreakFlag || needContinueFlag) && !allowRelayFlags)
            {
                failure = "回跳区间里的 break / continue 需要标志中继";
                return false;
            }

            if (needBreakFlag)
            {
                breakFlag = AllocateExtraFlag();
            }

            if (needContinueFlag)
            {
                continueFlag = AllocateExtraFlag();
            }

            if (neverExits)
            {
                if (hasFreeBreak && !hasFreeContinue)
                {
                    postLoopNodes.Add(Break());
                }
                else if (!hasFreeBreak && hasFreeContinue)
                {
                    postLoopNodes.Add(Continue());
                }
                else
                {
                    postLoopNodes.Add(NewIf(breakFlag!, [Break()]));
                    postLoopNodes.Add(Continue());
                }
            }
            else
            {
                if (hasFreeBreak)
                {
                    postLoopNodes.Add(NewIf(breakFlag!, [Break()]));
                }

                if (hasFreeContinue)
                {
                    postLoopNodes.Add(NewIf(continueFlag!, [Continue()]));
                }
            }

            return true;
        }

        private bool RelayNodeIntoList(
            Node node,
            List<Node> output,
            bool breakBound,
            SemanticExpression.Local? breakFlag,
            SemanticExpression.Local? continueFlag)
        {
            switch (node)
            {
                case Leaf { Statement: StructuredStatement.Break brk } when !breakBound:
                    if (breakFlag is not null)
                    {
                        output.Add(AssignLocal(breakFlag, true));
                    }

                    output.Add(new Leaf(new StructuredStatement.Break(brk.Evidence)));
                    return false;

                case Leaf { Statement: StructuredStatement.Continue cont }:
                    if (continueFlag is not null)
                    {
                        output.Add(AssignLocal(continueFlag, true));
                    }

                    output.Add(new Leaf(new StructuredStatement.Break(cont.Evidence)));
                    return true;

                case Leaf:
                    output.Add(node);
                    return false;
            }

            var compound = (Compound)node;
            switch (compound.Template)
            {
                case StructuredStatement.While or StructuredStatement.DoWhile
                    or StructuredStatement.For or StructuredStatement.ForEach:
                    output.Add(compound);
                    return false;

                case StructuredStatement.Switch:
                {
                    var anyChildContinue = false;
                    foreach (var child in compound.Children)
                    {
                        if (child is not null)
                        {
                            anyChildContinue |= RelayInNodeList(child, breakBound: true, breakFlag, continueFlag);
                        }
                    }

                    output.Add(compound);
                    if (anyChildContinue && continueFlag is not null)
                    {
                        output.Add(NewIf(continueFlag, [Break()]));
                    }

                    return anyChildContinue;
                }

                default:
                {
                    var anyChildContinue = false;
                    foreach (var child in compound.Children)
                    {
                        if (child is not null && child.Role is not Role.FinallyHandler)
                        {
                            anyChildContinue |= RelayInNodeList(child, breakBound, breakFlag, continueFlag);
                        }
                    }

                    output.Add(compound);
                    return anyChildContinue;
                }
            }
        }

        private bool RelayInNodeList(
            NodeList list,
            bool breakBound,
            SemanticExpression.Local? breakFlag,
            SemanticExpression.Local? continueFlag)
        {
            var snapshot = list.Items.ToList();
            list.Items.Clear();
            var rewritten = new List<Node>(snapshot.Count);
            var anyContinue = false;
            foreach (var item in snapshot)
            {
                anyContinue |= RelayNodeIntoList(item, rewritten, breakBound, breakFlag, continueFlag);
            }

            foreach (var item in rewritten)
            {
                list.Add(item);
            }

            return anyContinue;
        }

        private static bool CanRelayFrom(NodeList target, bool needBreak, bool needContinue)
        {
            var foundBreak = !needBreak;
            var foundContinue = !needContinue;
            for (var list = target; list is not null; list = list.Parent?.Owner)
            {
                if (list.Role is Role.FinallyBody or Role.FinallyHandler)
                {
                    return false;
                }

                if (list.Role is Role.LoopBody)
                {
                    foundBreak = true;
                    foundContinue = true;
                }
                else if (list.Role is Role.Case or Role.Default)
                {
                    foundBreak = true;
                }

                if (foundBreak && foundContinue)
                {
                    return true;
                }
            }

            return false;
        }

        private static void AnalyzeFreeJumps(
            IEnumerable<Node> nodes,
            out bool freeBreak,
            out bool freeContinue,
            out bool freeContinueInSwitch,
            out bool inFinally)
        {
            freeBreak = false;
            freeContinue = false;
            freeContinueInSwitch = false;
            inFinally = false;
            foreach (var node in nodes)
            {
                Visit(node, breakBound: false, insideSwitch: false, insideFinally: false, ref freeBreak, ref freeContinue, ref freeContinueInSwitch, ref inFinally);
            }

            static void Visit(
                Node node,
                bool breakBound,
                bool insideSwitch,
                bool insideFinally,
                ref bool fb,
                ref bool fc,
                ref bool fcSwitch,
                ref bool fin)
            {
                switch (node)
                {
                    case Leaf { Statement: StructuredStatement.Break }:
                        if (!breakBound)
                        {
                            fb = true;
                            fin |= insideFinally;
                        }

                        return;
                    case Leaf { Statement: StructuredStatement.Continue }:
                        fc = true;
                        fcSwitch |= insideSwitch;
                        fin |= insideFinally;
                        return;
                    case Leaf:
                        return;
                }

                var compound = (Compound)node;
                switch (compound.Template)
                {
                    case StructuredStatement.While or StructuredStatement.DoWhile
                        or StructuredStatement.For or StructuredStatement.ForEach:
                        return;
                    case StructuredStatement.Switch:
                        breakBound = true;
                        insideSwitch = true;
                        break;
                }

                foreach (var child in compound.Children)
                {
                    if (child is null)
                    {
                        continue;
                    }

                    var childFinally = insideFinally || child.Role is Role.FinallyBody or Role.FinallyHandler;
                    foreach (var item in child.Items)
                    {
                        Visit(item, breakBound, insideSwitch, childFinally, ref fb, ref fc, ref fcSwitch, ref fin);
                    }
                }
            }
        }

        private static void TrimUnreachableAfterInfiniteLoop(NodeList target, int after)
        {
            // 体里没有绑到它的 break：while (true) 之后、下一个标签之前的语句到不了；
            // 但若语句内部嵌套了标签，绝不能删除（否则指向该嵌套标签的 goto 会报 CS0159）。
            while (after < target.Items.Count
                && target.Items[after] is not Leaf { Statement: StructuredStatement.Label }
                && !ContainsAnyLabel(target.Items[after]))
            {
                target.Items.RemoveAt(after);
            }
        }

        private static bool ContainsAnyLabel(Node node) =>
            node is Leaf { Statement: StructuredStatement.Label }
            || (node is Compound compound && compound.Children.Any(child => child is not null && child.Items.Any(ContainsAnyLabel)));

        /// <summary>
        /// 语句表每条正常走完的路，最后执行的都是 <c>f = true</c>（或者根本走不完：return / throw）。
        /// </summary>
        private static bool AlwaysSets(IReadOnlyList<Node> items, int flag)
        {
            if (items.Count == 0)
            {
                return false;
            }

            switch (items[^1])
            {
                case Leaf
                {
                    Statement: StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.Constant { Value: true }
                        }
                    }
                } when target.Id == flag:
                    return true;
                case Leaf { Statement: StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } }:
                    return true;
                case Compound { Template: StructuredStatement.If } branch:
                    return AlwaysSets(branch.Children[0]!.Items, flag)
                        && branch.Children[1] is { } otherwise
                        && AlwaysSets(otherwise.Items, flag);
                case Compound { Template: StructuredStatement.Block } block:
                    return AlwaysSets(block.Children[0]!.Items, flag);
                case Compound { Template: StructuredStatement.Try { EffectiveFinally: null } } region:
                    return region.Children.All(child => child is not null && AlwaysSets(child.Items, flag));
                default:
                    return false;
            }
        }

        /// <summary>这条语句里有没有绑到它外面的 break / continue。</summary>
        private static bool FreeJump(Node node, bool breakBound, bool continueBound)
        {
            switch (node)
            {
                case Leaf { Statement: StructuredStatement.Break }:
                    return !breakBound;
                case Leaf { Statement: StructuredStatement.Continue }:
                    return !continueBound;
                case Leaf:
                    return false;
            }

            var compound = (Compound)node;
            switch (compound.Template)
            {
                case StructuredStatement.While or StructuredStatement.DoWhile
                    or StructuredStatement.For or StructuredStatement.ForEach:
                    return false;
                case StructuredStatement.Switch:
                    breakBound = true;
                    break;
            }

            return compound.Children.Any(child => child is not null
                && child.Items.Any(item => FreeJump(item, breakBound, continueBound)));
        }
    }

    private static IEnumerable<SemanticExpression> TemplateExpressions(StructuredStatement template) =>
        template switch
        {
            StructuredStatement.If conditional => [conditional.Condition],
            StructuredStatement.While loop => [loop.Condition],
            StructuredStatement.DoWhile loop => [loop.Condition],
            StructuredStatement.For loop =>
            [
                .. SemanticExpressionWalk.Roots(loop.Initializer),
                .. loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.Roots),
                loop.Condition,
                .. SemanticExpressionWalk.Roots(loop.Iterator),
                .. loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.Roots)
            ],
            StructuredStatement.ForEach loop => loop.Item is { } item ? [item, loop.Collection] : [loop.Collection],
            StructuredStatement.Using scope => scope.Resource is not null ? [scope.Resource, scope.Initializer] : [scope.Initializer],
            StructuredStatement.Switch selection =>
            [
                selection.Selector,
                .. selection.Cases.SelectMany(item => item.Matches)
            ],
            StructuredStatement.Try guarded =>
            [
                .. guarded.Exception is not null ? [guarded.Exception] : Array.Empty<SemanticExpression>(),
                .. guarded.Catches.IsDefaultOrEmpty ? [] : guarded.Catches.Where(clause => clause.Filter is not null).Select(clause => clause.Filter!),
                .. guarded.Catches.IsDefaultOrEmpty ? [] : guarded.Catches.Where(clause => clause.Exception is not null).Select(clause => clause.Exception!)
            ],
            _ => []
        };
}
