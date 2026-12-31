using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把只在互斥 switch / if-else 臂里活着的局部拆成每臂一个。
///
/// il2cpp / clang 让各 case 或 if 两臂共用同一个寄存器槽。结构化之后仍是
/// 同一个编号，<see cref="LocalScopeNormalizer"/> 只能提到分支前面写成
/// <c>T x = default</c>。源码里各臂自己声明。
///
/// 只拆「至少两臂用到、方法里别处不再出现、且该臂先赋后读」的局部。
/// 汇合尾下标、选择子、条件不动。不绑脚本或 Unity 版本。
///
/// 臂里有跳出臂的 goto、或臂里的标签有臂外跳进来的 goto 时，那条路径两头用的是不同编号：
/// 落点处该局部还活着就整个不拆（抄尾巴额度留下的共享尾巴就是这种形状——
/// JSONNode.Parse 的 '[' 臂 goto 到 '{' 臂里读 phi 局部的 B131）。
/// </summary>
public sealed class StructuredExclusiveArmLocalSplitPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var current = body;
        var nextId = MaxId(current) + 1;
        for (var round = 0; round < 32; round++)
        {
            if (!TrySplitOne(current, ref nextId, out current))
            {
                return current;
            }
        }

        return current;
    }

    private static bool TrySplitOne(
        StructuredStatement.Block root,
        ref int nextId,
        out StructuredStatement.Block rewritten)
    {
        rewritten = root;
        if (FindExclusive(root, new Tree(root), ref nextId) is not { } pending)
        {
            return false;
        }

        rewritten = (StructuredStatement.Block)Apply(root, pending.Site, pending.Maps);
        return true;
    }

    private readonly record struct Pending(
        StructuredStatement Site,
        IReadOnlyList<IReadOnlyDictionary<int, int>> Maps);

    /// <summary>整棵树上要用到时才算的事实：goto 次数、跨臂边界处的活跃性。</summary>
    private sealed class Tree(StructuredStatement.Block root)
    {
        private Dictionary<string, int>? gotos;
        private StructuredLiveness? liveness;

        public StructuredStatement.Block Root { get; } = root;

        public IReadOnlyDictionary<string, int> Gotos
        {
            get
            {
                if (gotos is null)
                {
                    gotos = new Dictionary<string, int>(StringComparer.Ordinal);
                    StructuredLabels.CountGotos(Root, gotos);
                }

                return gotos;
            }
        }

        public StructuredLiveness Liveness => liveness ??= new StructuredLiveness(Root);
    }

    private static Pending? FindExclusive(
        StructuredStatement statement,
        Tree root,
        ref int nextId)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    if (FindExclusive(child, root, ref nextId) is { } inner)
                    {
                        return inner;
                    }
                }

                return null;
            case StructuredStatement.If conditional:
                return FindExclusive(conditional.Then, root, ref nextId)
                    ?? (conditional.Else is { } otherwise
                        ? FindExclusive(otherwise, root, ref nextId)
                        : null)
                    ?? TryPendingIf(conditional, root, ref nextId);
            case StructuredStatement.While loop:
                return FindExclusive(loop.Body, root, ref nextId);
            case StructuredStatement.DoWhile loop:
                return FindExclusive(loop.Body, root, ref nextId);
            case StructuredStatement.For loop:
                return FindExclusive(loop.Body, root, ref nextId);
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    if (FindExclusive(item.Body, root, ref nextId) is { } nested)
                    {
                        return nested;
                    }
                }

                if (FindExclusive(selection.Default, root, ref nextId) is { } inDefault)
                {
                    return inDefault;
                }

                return TryPending(selection.Cases.Select(item => item.Body).Append(selection.Default).ToList(), selection, root, ref nextId);
            case StructuredStatement.ForEach loop:
                return FindExclusive(loop.Body, root, ref nextId);
            case StructuredStatement.Using scope:
                return FindExclusive(scope.Body, root, ref nextId);
            case StructuredStatement.Try guarded:
                foreach (var child in StructuredBlocks.Children(guarded))
                {
                    if (FindExclusive(child, root, ref nextId) is { } found)
                    {
                        return found;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static Pending? TryPendingIf(
        StructuredStatement.If conditional,
        Tree root,
        ref int nextId) =>
        conditional.Else is { } otherwise
            ? TryPending([conditional.Then, otherwise], conditional, root, ref nextId)
            : null;

    private static Pending? TryPending(
        IReadOnlyList<StructuredStatement.Block> arms,
        StructuredStatement site,
        Tree root,
        ref int nextId)
    {
        var perArm = arms.Select(LocalSet).ToList();
        var elsewhere = Outside(root.Root, site);
        // lambda 体里的出现改不了名（表达式重写不进 lambda 体），而且 lambda 捕获的是变量本身：不拆。
        var captured = arms
            .SelectMany(StructuredExpressionWalk.All)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.All(lambda))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var maps = new List<IReadOnlyDictionary<int, int>>(perArm.Count);
        var any = false;
        var crossing = new Dictionary<int, bool>();
        foreach (var (arm, set) in arms.Zip(perArm))
        {
            var remap = new Dictionary<int, int>();
            foreach (var local in set)
            {
                if (elsewhere.Contains(local)
                    || captured.Contains(local)
                    || perArm.Count(item => item.Contains(local)) < 2
                    || !AssignedBeforeRead(arm, local)
                    || root.Liveness.LiveOnArmExit(arm, site, local))
                {
                    continue;
                }

                if (!crossing.TryGetValue(local, out var live))
                {
                    live = LiveAcrossArmBoundary(arms, local, root);
                    crossing[local] = live;
                }

                if (live)
                {
                    continue;
                }

                remap[local] = nextId++;
                any = true;
            }

            maps.Add(remap);
        }

        return any ? new Pending(site, maps) : null;
    }

    /// <summary>
    /// 有 goto 跨过某一臂的边界（跳出臂、或从臂外跳进臂里的标签），且落点处该局部可能还活着。
    /// 那条路径一头写的是改名后的编号、另一头读旧编号（或别的臂的新编号）。
    /// </summary>
    private static bool LiveAcrossArmBoundary(
        IReadOnlyList<StructuredStatement.Block> arms,
        int local,
        Tree root)
    {
        if (root.Gotos.Count == 0)
        {
            return false;
        }

        foreach (var arm in arms)
        {
            var defined = new List<string>();
            StructuredLabels.CollectLabels(arm, defined);
            var inside = new Dictionary<string, int>(StringComparer.Ordinal);
            StructuredLabels.CountGotos(arm, inside);
            foreach (var label in defined)
            {
                if (inside.GetValueOrDefault(label) != root.Gotos.GetValueOrDefault(label)
                    && root.Liveness.LiveAtLabel(label, local))
                {
                    return true;
                }
            }

            foreach (var target in inside.Keys)
            {
                if (!defined.Contains(target) && root.Liveness.LiveAtLabel(target, local))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static IReadOnlyList<StructuredStatement.Block> Arms(
        StructuredStatement.Switch selection) =>
        [.. selection.Cases.Select(item => item.Body), selection.Default];

    /// <summary>
    /// 这棵树里、当前 switch 各臂之外出现过的局部。
    /// 臂里也用、臂外还用的（选择子、汇合尾、外层语句）不能拆。
    /// 不能先收集整棵树再减掉臂内集合——臂外出现会被减掉。
    /// </summary>
    private static HashSet<int> Outside(
        StructuredStatement root,
        StructuredStatement target)
    {
        var ids = new HashSet<int>();
        CollectOutside(root, target, ids);
        return ids;
    }

    private static void CollectOutside(
        StructuredStatement statement,
        StructuredStatement target,
        HashSet<int> ids)
    {
        if (ReferenceEquals(statement, target))
        {
            switch (target)
            {
                case StructuredStatement.Switch selection:
                    Collect(selection.Selector, ids);
                    foreach (var item in selection.Cases)
                    {
                        foreach (var match in item.Matches)
                        {
                            Collect(match, ids);
                        }
                    }

                    break;
                case StructuredStatement.If conditional:
                    Collect(conditional.Condition, ids);
                    break;
            }

            return;
        }

        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: { } semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    Collect(expression, ids);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectOutside(child, target, ids);
                }

                break;
            case StructuredStatement.If conditional:
                Collect(conditional.Condition, ids);
                CollectOutside(conditional.Then, target, ids);
                if (conditional.Else is { } otherwise)
                {
                    CollectOutside(otherwise, target, ids);
                }

                break;
            case StructuredStatement.While loop:
                Collect(loop.Condition, ids);
                CollectOutside(loop.Body, target, ids);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Condition, ids);
                CollectOutside(loop.Body, target, ids);
                break;
            case StructuredStatement.For loop:
                Collect(loop.Initializer, ids);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        Collect(extra, ids);
                    }
                }

                Collect(loop.Condition, ids);
                Collect(loop.Iterator, ids);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        Collect(extra, ids);
                    }
                }

                CollectOutside(loop.Body, target, ids);
                break;
            case StructuredStatement.Switch selection:
                Collect(selection.Selector, ids);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        Collect(match, ids);
                    }

                    CollectOutside(item.Body, target, ids);
                }

                CollectOutside(selection.Default, target, ids);
                break;
            case StructuredStatement.GotoCase { CaseValue: { } caseValue }:
                Collect(caseValue, ids);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } caught)
                {
                    ids.Add(caught.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } catchEx)
                        {
                            ids.Add(catchEx.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            Collect(filter, ids);
                        }
                    }
                }

                foreach (var child in StructuredBlocks.Children(guarded))
                {
                    CollectOutside(child, target, ids);
                }

                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } iterated)
                {
                    ids.Add(iterated.Id);
                }

                Collect(loop.Collection, ids);
                CollectOutside(loop.Body, target, ids);
                break;
            case StructuredStatement.Using scope:
                ids.Add(scope.Resource.Id);
                Collect(scope.Initializer, ids);
                CollectOutside(scope.Body, target, ids);
                break;
        }
    }

    private static StructuredStatement Apply(
        StructuredStatement statement,
        StructuredStatement target,
        IReadOnlyList<IReadOnlyDictionary<int, int>> maps)
    {
        if (ReferenceEquals(statement, target))
        {
            return target switch
            {
                StructuredStatement.Switch selection => selection with
                {
                    Cases = selection.Cases
                        .Select((item, index) => item with
                        {
                            Body = Remap(item.Body, maps[index])
                        })
                        .ToImmutableArray(),
                    Default = Remap(selection.Default, maps[^1])
                },
                StructuredStatement.If conditional => new StructuredStatement.If(
                    conditional.Condition,
                    Remap(conditional.Then, maps[0]),
                    Remap(conditional.Else!, maps[1]),
                    conditional.Evidence),
                _ => target
            };
        }

        if (statement is StructuredStatement.Block block)
        {
            return StructuredStatementFactory.Block(
                block.Statements.Select(item => Apply(item, target, maps)));
        }

        return StructuredRewrite.MapBlocks(
            statement,
            child => (StructuredStatement.Block)Apply(child, target, maps));
    }

    private static StructuredStatement.Block Remap(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, int> map) =>
        map.Count == 0
            ? block
            : (StructuredStatement.Block)Rewrite(block, map);

    private static StructuredStatement Rewrite(
        StructuredStatement statement,
        IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Rewrite(semantic.Statement, map)
            },
            StructuredStatement.Block block =>
                StructuredStatementFactory.Block(
                    block.Statements.Select(item => Rewrite(item, map))),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Rewrite(conditional.Condition, map),
                (StructuredStatement.Block)Rewrite(conditional.Then, map),
                conditional.Else is { } otherwise
                    ? (StructuredStatement.Block)Rewrite(otherwise, map)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Rewrite(loop.Condition, map),
                Body = (StructuredStatement.Block)Rewrite(loop.Body, map)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = Rewrite(loop.Condition, map),
                Body = (StructuredStatement.Block)Rewrite(loop.Body, map)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)Rewrite(loop.Initializer, map),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(extra => (SemanticStatement.Assign)Rewrite(extra, map))],
                Condition = Rewrite(loop.Condition, map),
                Iterator = (SemanticStatement.Assign)Rewrite(loop.Iterator, map),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(extra => (SemanticStatement.Assign)Rewrite(extra, map))],
                Body = (StructuredStatement.Block)Rewrite(loop.Body, map)
            },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with
            {
                CaseValue = Rewrite(caseValue, map)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, map),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches
                            .Select(match => Rewrite(match, map))
                            .ToImmutableArray(),
                        Body = (StructuredStatement.Block)Rewrite(item.Body, map)
                    })
                    .ToImmutableArray(),
                Default = (StructuredStatement.Block)Rewrite(selection.Default, map)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Item = loop.Item is null ? null : (SemanticExpression.Local)Rewrite(loop.Item, map),
                Collection = Rewrite(loop.Collection, map),
                Body = (StructuredStatement.Block)Rewrite(loop.Body, map)
            },
            StructuredStatement.Using scope => scope with
            {
                Resource = (SemanticExpression.Local)Rewrite(scope.Resource, map),
                Initializer = Rewrite(scope.Initializer, map),
                Body = (StructuredStatement.Block)Rewrite(scope.Body, map)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = (StructuredStatement.Block)Rewrite(guarded.Body, map),
                Exception = guarded.Exception is null ? null : (SemanticExpression.Local)Rewrite(guarded.Exception, map),
                Handler = (StructuredStatement.Block)Rewrite(guarded.Handler, map),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Exception = clause.Exception is null ? null : (SemanticExpression.Local)Rewrite(clause.Exception, map),
                        Filter = clause.Filter is null ? null : Rewrite(clause.Filter, map),
                        Body = (StructuredStatement.Block)Rewrite(clause.Body, map)
                    })],
                Finally = guarded.Finally is null ? null : (StructuredStatement.Block)Rewrite(guarded.Finally, map)
            },
            _ => statement
        };

    /// <summary>
    /// 改名走通用的表达式重写：手写的分支漏过 <c>await x</c>、sret 槽、数组初值这些子表达式时，定义改了名、
    /// 使用还读旧编号（<c>T x2 = new T(); await x;</c>，x 是提到外面的 <c>default</c>）。
    /// </summary>
    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, int> map) =>
        SemanticExpressionRewrite.Statement(statement, node => Renamed(node, map));

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, int> map) =>
        SemanticExpressionRewrite.Expression(expression, node => Renamed(node, map));

    private static SemanticExpression Renamed(SemanticExpression node, IReadOnlyDictionary<int, int> map) =>
        node is SemanticExpression.Local local && map.TryGetValue(local.Id, out var id)
            ? local with { Id = id }
            : node;

    private static HashSet<int> LocalSet(StructuredStatement statement)
    {
        var ids = new HashSet<int>();
        Collect(statement, ids);
        return ids;
    }

    private static void Collect(StructuredStatement statement, HashSet<int> ids)
    {
        foreach (var expression in StructuredExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local)
            {
                ids.Add(local.Id);
            }
        }
    }

    private static void Collect(SemanticStatement statement, HashSet<int> ids)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local)
            {
                ids.Add(local.Id);
            }
        }
    }

    private static void Collect(SemanticExpression expression, HashSet<int> ids)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                ids.Add(local.Id);
            }
        }
    }

    private static bool AssignedBeforeRead(StructuredStatement.Block block, int localId) =>
        Scan(block, localId, assigned: false).Ok;

    private static (bool Ok, bool Assigned) Scan(
        StructuredStatement statement,
        int localId,
        bool assigned)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: { } value
                }
            } when id == localId:
                return Reads(value, localId) && !assigned
                    ? (false, assigned)
                    : (true, true);
            case StructuredStatement.Semantic { Statement: { } semantic }:
                return Reads(semantic, localId) && !assigned
                    ? (false, assigned)
                    : (true, assigned);
            case StructuredStatement.Block block:
                var ok = true;
                foreach (var child in block.Statements)
                {
                    var step = Scan(child, localId, assigned);
                    if (!step.Ok)
                    {
                        return (false, assigned);
                    }

                    assigned = step.Assigned;
                    ok = true;
                }

                return (ok, assigned);
            case StructuredStatement.If conditional:
                if (Reads(conditional.Condition, localId) && !assigned)
                {
                    return (false, assigned);
                }

                var then = Scan(conditional.Then, localId, assigned);
                if (!then.Ok)
                {
                    return then;
                }

                if (conditional.Else is not { } otherwise)
                {
                    return (true, assigned);
                }

                var other = Scan(otherwise, localId, assigned);
                return other.Ok
                    ? (true, assigned || then.Assigned && other.Assigned)
                    : other;
            case StructuredStatement.While loop:
                return Reads(loop.Condition, localId) && !assigned
                    || !Scan(loop.Body, localId, assigned).Ok
                        ? (false, assigned)
                        : (true, assigned);
            case StructuredStatement.DoWhile loop:
                var body = Scan(loop.Body, localId, assigned);
                return !body.Ok
                    || Reads(loop.Condition, localId) && !body.Assigned
                        ? (false, assigned)
                        : (true, assigned);
            case StructuredStatement.Label:
                return (true, false);
            case StructuredStatement.For loop:
            {
                var step = Scan(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence), localId, assigned);
                if (!step.Ok)
                {
                    return (false, assigned);
                }

                assigned = step.Assigned;
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        step = Scan(new StructuredStatement.Semantic(extra, loop.Evidence), localId, assigned);
                        if (!step.Ok)
                        {
                            return (false, assigned);
                        }

                        assigned = step.Assigned;
                    }
                }

                if (Reads(loop.Condition, localId) && !assigned)
                {
                    return (false, assigned);
                }

                var bodyStep = Scan(loop.Body, localId, assigned);
                if (!bodyStep.Ok)
                {
                    return (false, assigned);
                }

                var iterAssigned = bodyStep.Assigned;
                var iterStep = Scan(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence), localId, iterAssigned);
                if (!iterStep.Ok)
                {
                    return (false, assigned);
                }

                iterAssigned = iterStep.Assigned;
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        iterStep = Scan(new StructuredStatement.Semantic(extra, loop.Evidence), localId, iterAssigned);
                        if (!iterStep.Ok)
                        {
                            return (false, assigned);
                        }

                        iterAssigned = iterStep.Assigned;
                    }
                }

                return (true, assigned);
            }
            case StructuredStatement.GotoCase { CaseValue: { } caseValue }:
                return Reads(caseValue, localId) && !assigned
                    ? (false, assigned)
                    : (true, assigned);
            case StructuredStatement.Switch selection:
                if (Reads(selection.Selector, localId) && !assigned)
                {
                    return (false, assigned);
                }

                foreach (var item in selection.Cases)
                {
                    if (!assigned && item.Matches.Any(match => Reads(match, localId)))
                    {
                        return (false, assigned);
                    }
                }

                var allAssigned = true;
                foreach (var arm in Arms(selection))
                {
                    var inner = Scan(arm, localId, assigned);
                    if (!inner.Ok)
                    {
                        return inner;
                    }

                    allAssigned &= inner.Assigned;
                }

                return (true, assigned || allAssigned);
            case StructuredStatement.ForEach or StructuredStatement.Using:
                // 头部或体里读到它而此前没赋过：值从臂外来。体里的赋值不算定值（foreach 可能一次都不跑）。
                return !assigned && StructuredExpressionWalk.All(statement).Any(item => item is SemanticExpression.Local { Id: var used } && used == localId)
                    ? (false, assigned)
                    : (true, assigned);
            case StructuredStatement.Try guarded:
                var tried = Scan(guarded.Body, localId, assigned);
                if (!tried.Ok)
                {
                    return tried;
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (!assigned && clause.Filter is { } filter && Reads(filter, localId))
                        {
                            return (false, assigned);
                        }

                        var catchAssigned = clause.Exception is { Id: var exId } && exId == localId ? true : assigned;
                        var catchStep = Scan(clause.Body, localId, catchAssigned);
                        if (!catchStep.Ok)
                        {
                            return catchStep;
                        }
                    }

                    if (guarded.EffectiveFinally is { } fin)
                    {
                        var finStep = Scan(fin, localId, assigned);
                        if (!finStep.Ok)
                        {
                            return finStep;
                        }
                    }

                    return (true, assigned);
                }

                var handler = Scan(guarded.Handler, localId, guarded.Exception is { Id: var gExId } && gExId == localId ? true : assigned);
                if (!handler.Ok)
                {
                    return handler;
                }

                if (guarded.Finally is { } extraFin && !ReferenceEquals(extraFin, guarded.Handler))
                {
                    var finStep = Scan(extraFin, localId, assigned);
                    if (!finStep.Ok)
                    {
                        return finStep;
                    }
                }

                return (true, assigned);
            default:
                return (true, assigned);
        }
    }

    private static bool Reads(SemanticStatement statement, int localId)
    {
        if (statement is SemanticStatement.Assign assign)
        {
            if (Reads(assign.Value, localId))
            {
                return true;
            }

            return assign.Target is not SemanticExpression.Local { Id: var id } || id != localId
                ? Reads(assign.Target, localId)
                : false;
        }

        return SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Local { Id: var id } && id == localId);
    }

    private static bool Reads(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local { Id: var id } && id == localId);

    private static int MaxId(StructuredStatement statement)
    {
        var max = 0;
        foreach (var id in LocalSet(statement))
        {
            max = Math.Max(max, id);
        }

        return max;
    }
}
