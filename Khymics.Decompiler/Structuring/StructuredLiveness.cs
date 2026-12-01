using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 带 goto 的结构化树上的保守前向活跃性：从某个标签往下走，局部的当前值有没有可能先被读到。
///
/// 改名类 pass（互斥臂拆局部、按类型拆局部）只改写树里的一段。一条 goto 从改名段里跳出去、
/// 或从外面跳进改名段，两边用的就不是同一个编号了；落点处这个局部若还活着，那条路径读到的是
/// 另一个编号里的旧值。这里回答「落点处是否可能活着」：
///
/// - 沿语句顺序往下走；整句给它赋值（右边不读它）算杀死，任何别的提及都算读。
/// - 嵌套的块 / if / while / do-while / for 逐条路径走进去：每条路径都先整句写它才算杀死，没写它就走完、break、continue
///   的路径接着往外找（外层循环下一圈先重读上界再测条件的内层循环，不再因为「提到了」就算读）。switch / try / foreach / using /
///   dispatcher 里只要提到它就算读。没提到时顺着里面的 goto、break、continue 继续找。
/// - 块走完接着走外层：if / case / try 接到外层下一句，循环体走完回到循环头——循环里任何地方提到它
///   就算读，否则从循环出口接着走。dispatcher 和找不到的标签一律算读。
/// - 同一次查询里已经走过的标签不再走（环上不会多出新的读）。
///
/// 只看语句结构，跟 Unity / metadata 版本无关。
/// </summary>
internal sealed class StructuredLiveness
{
    // 块在树里的位置：所属语句、外层位置、所属语句在外层块里的下标。树里的子树可能被多处共享引用，
    // 所以位置按从根下来的路径记（每个位置一个 Frame 对象，按引用比较），不按块对象。
    private sealed class Frame(
        StructuredStatement.Block block,
        StructuredStatement? owner,
        Frame? parent,
        int indexInParent)
    {
        public StructuredStatement.Block Block { get; } = block;

        public StructuredStatement? Owner { get; } = owner;

        public Frame? Parent { get; } = parent;

        public int IndexInParent { get; } = indexInParent;
    }

    private readonly HashSet<int> captured;
    private readonly Dictionary<string, (Frame Frame, int Index)> labels = new(StringComparer.Ordinal);
    private readonly Dictionary<StructuredStatement, List<(Frame Frame, int Index)>> statements =
        new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<StructuredStatement, HashSet<int>> mentioned =
        new(ReferenceEqualityComparer.Instance);

    public StructuredLiveness(StructuredStatement.Block root)
    {
        captured = CollectCaptured(root);
        Index(new Frame(root, null, null, -1));
        CollectMentioned(root);
    }

    /// <summary>
    /// 任何被闭包 lambda 或局部函数（<c>local.function</c>）捕获的局部在宿主方法里的生命周期不受词法先后顺序约束
    /// （例如局部函数声明排在赋值之前或末尾 return 之后，但可在方法体任意调用点读到该局部），一律按活跃保守处理。
    /// </summary>
    internal static HashSet<int> CollectCaptured(StructuredStatement root)
    {
        var result = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(root).OfType<SemanticExpression.Lambda>())
        {
            CollectLambdaLocals(lambda, result);
        }

        return result;
    }

    private static void CollectLambdaLocals(SemanticExpression.Lambda lambda, HashSet<int> result)
    {
        foreach (var node in SemanticExpressionWalk.All(lambda))
        {
            if (node is SemanticExpression.Local local)
            {
                result.Add(local.Id);
            }
        }

        if (lambda.StructuredBody is { } structured)
        {
            foreach (var node in StructuredExpressionWalk.All(structured))
            {
                if (node is SemanticExpression.Local local)
                {
                    result.Add(local.Id);
                }
                else if (node is SemanticExpression.Lambda nested)
                {
                    CollectLambdaLocals(nested, result);
                }
            }
        }
    }

    private HashSet<int> CollectMentioned(StructuredStatement statement)
    {
        if (mentioned.TryGetValue(statement, out var existing))
        {
            return existing;
        }

        var locals = new HashSet<int>();
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                foreach (var node in SemanticExpressionWalk.All(semantic.Statement))
                {
                    if (node is SemanticExpression.Local found)
                    {
                        locals.Add(found.Id);
                    }
                }

                break;
            case StructuredStatement.If conditional:
                AddLocals(conditional.Condition, locals);
                break;
            case StructuredStatement.While loop:
                AddLocals(loop.Condition, locals);
                break;
            case StructuredStatement.DoWhile doLoop:
                AddLocals(doLoop.Condition, locals);
                break;
            case StructuredStatement.For counted:
                AddLocals(counted.Condition, locals);
                foreach (var node in SemanticExpressionWalk.All(counted.Initializer)
                    .Concat(counted.ExtraInitializers.IsDefaultOrEmpty ? [] : counted.ExtraInitializers.SelectMany(SemanticExpressionWalk.All))
                    .Concat(SemanticExpressionWalk.All(counted.Iterator))
                    .Concat(counted.ExtraIterators.IsDefaultOrEmpty ? [] : counted.ExtraIterators.SelectMany(SemanticExpressionWalk.All)))
                {
                    if (node is SemanticExpression.Local found)
                    {
                        locals.Add(found.Id);
                    }
                }

                break;
            case StructuredStatement.ForEach each:
                AddLocals(each.Collection, locals);
                if (each.Item is { } item)
                {
                    locals.Add(item.Id);
                }

                break;
            case StructuredStatement.Using resource:
                AddLocals(resource.Initializer, locals);
                locals.Add(resource.Resource.Id);
                break;
            case StructuredStatement.GotoCase { CaseValue: { } label }:
                AddLocals(label, locals);
                break;
            case StructuredStatement.Switch selection:
                AddLocals(selection.Selector, locals);
                foreach (var branch in selection.Cases)
                {
                    foreach (var match in branch.Matches)
                    {
                        AddLocals(match, locals);
                    }
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Exception is { } ex)
                    {
                        locals.Add(ex.Id);
                    }

                    if (clause.Filter is { } filter)
                    {
                        AddLocals(filter, locals);
                    }
                }

                break;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements)
            {
                locals.UnionWith(CollectMentioned(child));
            }
        }
        else
        {
            foreach (var childBlock in StructuredBlocks.Children(statement))
            {
                locals.UnionWith(CollectMentioned(childBlock));
            }
        }

        mentioned[statement] = locals;
        return locals;
    }

    private static void AddLocals(SemanticExpression expression, HashSet<int> locals)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local found)
            {
                locals.Add(found.Id);
            }
        }
    }

    private bool MentionsFast(StructuredStatement statement, int local) =>
        mentioned.TryGetValue(statement, out var locals)
            ? locals.Contains(local)
            : Mentions(statement, local);

    /// <summary>从标签 <paramref name="label"/> 落进来的路径上，<paramref name="local"/> 的值可能在被整句覆盖之前读到。</summary>
    public bool LiveAtLabel(string label, int local) =>
        captured.Contains(local) || new Query(this, local).FromLabel(label);

    /// <summary>语句 <paramref name="site"/> 正常走完之后（接着它往下走），<paramref name="local"/> 可能先被读到（按全部共享出现位置取并集）。</summary>
    public bool LiveAfter(StructuredStatement site, int local)
    {
        if (captured.Contains(local) || !statements.TryGetValue(site, out var positions) || positions.Count == 0)
        {
            return true;
        }

        foreach (var position in positions)
        {
            if (new Query(this, local).From(position.Frame, position.Index + 1))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 互斥分支臂 <paramref name="arm"/>（属于 <paramref name="site"/>）沿正常落出、<c>switch</c> 内 <c>break</c>、
    /// 或自由 <c>break</c>/<c>continue</c> 离开后，<paramref name="local"/> 是否可能先被读到（含循环回边进入下一轮读到另一臂，按全部共享出现位置取并集）。
    /// </summary>
    public bool LiveOnArmExit(StructuredStatement.Block arm, StructuredStatement site, int local)
    {
        if (captured.Contains(local) || !statements.TryGetValue(site, out var positions) || positions.Count == 0)
        {
            return true;
        }

        var isSwitch = site is StructuredStatement.Switch;
        var free = FreeJumps.Of(arm);
        var exitsToAfterSite = !StructuredContinuation.AlwaysTransfers(arm) || (isSwitch && free.Break);
        foreach (var position in positions)
        {
            if (exitsToAfterSite && new Query(this, local).From(position.Frame, position.Index + 1))
            {
                return true;
            }

            if (free.Continue && new Query(this, local).FromContinue(position.Frame))
            {
                return true;
            }

            if (!isSwitch && free.Break && new Query(this, local).FromBreak(position.Frame))
            {
                return true;
            }
        }

        return false;
    }

    private void Index(Frame frame)
    {
        var items = frame.Block.Statements;
        for (var index = 0; index < items.Length; index++)
        {
            if (items[index] is StructuredStatement.Label label)
            {
                labels.TryAdd(label.Name, (frame, index));
            }

            if (!statements.TryGetValue(items[index], out var sites))
            {
                statements[items[index]] = sites = [];
            }

            sites.Add((frame, index));
            foreach (var child in StructuredBlocks.Children(items[index]))
            {
                Index(new Frame(child, items[index], frame, index));
            }
        }
    }

    private sealed class Query(StructuredLiveness tree, int local)
    {
        private readonly HashSet<string> visitedLabels = new(StringComparer.Ordinal);
        private readonly HashSet<Frame> visitedLoops = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<(Frame Frame, int Start)> visitedPositions = [];
        private readonly HashSet<StructuredStatement.Try> checkedHandlers = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<StructuredStatement, Paths> accessCache = new(ReferenceEqualityComparer.Instance);

        public bool FromLabel(string label)
        {
            if (!visitedLabels.Add(label))
            {
                return false;
            }

            return !tree.labels.TryGetValue(label, out var site) || From(site.Frame, site.Index + 1);
        }

        public bool From(Frame frame, int start)
        {
            // 纯可达性查询：一旦找到读整次查询立刻返回 true；因此若 (frame, start) 已经进过（无论正在环上还是已经证无读），
            // 再次进入不可能发现新读，直接剪枝即可将最坏复杂度压回线性 O(N)。
            if (!visitedPositions.Add((frame, start)))
            {
                return false;
            }

            // 在 try 体（或带 finally 的 catch 体）里：抛出或离开时都会进入处理器 / finally，处理器在杀死它之前可能读到就算读。
            for (var current = frame; current.Parent is not null; current = current.Parent)
            {
                if (current.Owner is not StructuredStatement.Try guarded)
                {
                    continue;
                }

                if (ReferenceEquals(current.Block, guarded.Body) && checkedHandlers.Add(guarded))
                {
                    foreach (var clause in guarded.AllCatches())
                    {
                        if (clause.Exception?.Id == local)
                        {
                            continue;
                        }

                        if ((clause.Filter is { } filter && Reads(filter, local))
                            || (tree.MentionsFast(clause.Body, local) && Sequence(clause.Body).Read))
                        {
                            return true;
                        }
                    }

                    if (guarded.EffectiveFinally is { } finallyBlock
                        && tree.MentionsFast(finallyBlock, local)
                        && Sequence(finallyBlock).Read)
                    {
                        return true;
                    }
                }
                else if (guarded.EffectiveFinally is { } outerFinally
                    && !ReferenceEquals(current.Block, outerFinally)
                    && tree.MentionsFast(outerFinally, local)
                    && Sequence(outerFinally).Read)
                {
                    return true;
                }
            }

            var items = frame.Block.Statements;
            for (var index = start; index < items.Length; index++)
            {
                if (index > start && !visitedPositions.Add((frame, index)))
                {
                    return false;
                }

                switch (Step(items[index], frame))
                {
                    case Outcome.Read:
                        return true;
                    case Outcome.Dead:
                        return false;
                }
            }

            return FallOff(frame);
        }

        private Outcome Step(StructuredStatement statement, Frame frame)
        {
            switch (statement)
            {
                case StructuredStatement.Label:
                    return Outcome.Next;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                } when target.Id == local:
                    return Reads(value, local) ? Outcome.Read : Outcome.Dead;
            }

            if (tree.MentionsFast(statement, local))
            {
                if (statement is not (StructuredStatement.Block or StructuredStatement.If or StructuredStatement.While
                    or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.Try
                    or StructuredStatement.Switch))
                {
                    return Outcome.Read;
                }

                // 拆得开的复合语句逐条路径走：没写它就 break / continue 出去的路径照外面的规则接着找。
                var paths = Access(statement);
                return paths.Read || paths.Break && AfterBreak(frame) || paths.Continue && AfterContinue(frame)
                    ? Outcome.Read
                    : paths.Through ? Outcome.Next : Outcome.Dead;
            }

            // 没提到它：顺着里面的跳转找别处的读。
            foreach (var target in GotoTargets(statement))
            {
                if (FromLabel(target))
                {
                    return Outcome.Read;
                }
            }

            var free = FreeJumps.Of(statement);
            if (free.Break && AfterBreak(frame) || free.Continue && AfterContinue(frame))
            {
                return Outcome.Read;
            }

            return StructuredContinuation.AlwaysTransfers(statement)
                ? Outcome.Dead
                : Outcome.Next;
        }

        /// <summary>
        /// 从语句开头走进去（局部还是查询处的那个值）的各条路径：有一条先读到它；有一条没写它就正常走完；有一条没写它就
        /// break / continue 出这条语句。整句写它（右边不读）的路径到此为止。goto 出去的路径当场从落点接着找，读到就算读。
        /// 只拆块、if、while、do-while、for；别的语句提到它就算读，没提到时照里面的自由跳转算。
        /// </summary>
        private Paths Access(StructuredStatement statement)
        {
            if (accessCache.TryGetValue(statement, out var cached))
            {
                return cached;
            }

            var computed = ComputeAccess(statement);
            accessCache[statement] = computed;
            return computed;
        }

        private Paths ComputeAccess(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                } when target.Id == local:
                    return Reads(value, local) ? Paths.ReadFirst : default;
                case StructuredStatement.Block block:
                    return Sequence(block);
                case StructuredStatement.If conditional:
                    return Reads(conditional.Condition, local)
                        ? Paths.ReadFirst
                        : Sequence(conditional.Then) | (conditional.Else is { } otherwise ? Sequence(otherwise) : Paths.Falls);
                case StructuredStatement.While loop:
                    // 条件头一次就可以不成立：总有一条没写它就走出去的路径。体里的 break 也落到那里，continue 回到条件。
                    return Reads(loop.Condition, local) || Sequence(loop.Body).Read ? Paths.ReadFirst : Paths.Falls;
                case StructuredStatement.DoWhile loop:
                {
                    // 体至少走一遍；走完或 continue 的路径去测条件，测完要么再走一遍体（同一组路径），要么出循环。
                    var body = Sequence(loop.Body);
                    var tested = body.Through || body.Continue;
                    return body.Read || tested && Reads(loop.Condition, local)
                        ? Paths.ReadFirst
                        : new Paths(false, tested || body.Break, false, false);
                }
                case StructuredStatement.For loop:
                {
                    // 初值（含附加初值）依次执行：整句写它即杀死；任何先于它的提及都算读。
                    var inits = loop.ExtraInitializers.IsDefaultOrEmpty
                        ? [loop.Initializer]
                        : new[] { loop.Initializer }.Concat(loop.ExtraInitializers).ToArray();
                    foreach (var init in inits)
                    {
                        if (init is { Target: SemanticExpression.Local initialized } && initialized.Id == local)
                        {
                            return Reads(init.Value, local) ? Paths.ReadFirst : default;
                        }

                        if (MentionedIn(init))
                        {
                            return Paths.ReadFirst;
                        }
                    }

                    if (Reads(loop.Condition, local))
                    {
                        return Paths.ReadFirst;
                    }

                    var body = Sequence(loop.Body);
                    var iteratorReads = MentionedIn(loop.Iterator)
                        || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(MentionedIn));
                    return body.Read || (body.Through || body.Continue) && iteratorReads
                        ? Paths.ReadFirst
                        : Paths.Falls;
                }
                case StructuredStatement.Try guarded:
                {
                    var catches = guarded.AllCatches().ToList();
                    var fin = guarded.EffectiveFinally;
                    var combined = default(Paths);
                    foreach (var clause in catches)
                    {
                        if (clause.Exception?.Id != local && clause.Filter is { } filter && Reads(filter, local))
                        {
                            return Paths.ReadFirst;
                        }

                        var handler = clause.Exception?.Id == local ? default : Sequence(clause.Body);
                        if (handler.Read)
                        {
                            return Paths.ReadFirst;
                        }

                        combined |= handler;
                    }

                    var body = Sequence(guarded.Body);
                    if (body.Read)
                    {
                        return Paths.ReadFirst;
                    }

                    var beforeFinally = body | combined;
                    if (fin is not null)
                    {
                        var finPaths = Sequence(fin);
                        if (finPaths.Read)
                        {
                            return Paths.ReadFirst;
                        }

                        // finally 在每条离开 try/catch 的路径上都会执行；若 finally 必覆盖它（!finPaths.Through），则出 try 时必已杀死。
                        return finPaths.Through
                            ? beforeFinally | finPaths
                            : new Paths(false, false, finPaths.Break, finPaths.Continue);
                    }

                    return beforeFinally;
                }
                case StructuredStatement.Switch selection:
                {
                    if (Reads(selection.Selector, local)
                        || selection.Cases.Any(item => item.Matches.Any(match => Reads(match, local))))
                    {
                        return Paths.ReadFirst;
                    }

                    var hasDefault = !selection.Default.Statements.IsDefaultOrEmpty;
                    var through = !hasDefault;
                    var cont = false;
                    foreach (var item in selection.Cases)
                    {
                        var arm = Sequence(item.Body);
                        if (arm.Read)
                        {
                            return Paths.ReadFirst;
                        }

                        // switch 里的 break 跳出 switch 本身（落到 switch 之后），不是跳出外层循环。
                        through |= arm.Through || arm.Break;
                        cont |= arm.Continue;
                    }

                    if (hasDefault)
                    {
                        var fallback = Sequence(selection.Default);
                        if (fallback.Read)
                        {
                            return Paths.ReadFirst;
                        }

                        through |= fallback.Through || fallback.Break;
                        cont |= fallback.Continue;
                    }

                    return new Paths(false, through, false, cont);
                }
            }

            if (tree.MentionsFast(statement, local))
            {
                return Paths.ReadFirst;
            }

            foreach (var target in GotoTargets(statement))
            {
                if (FromLabel(target))
                {
                    return Paths.ReadFirst;
                }
            }

            var free = FreeJumps.Of(statement);
            return new Paths(false, !StructuredContinuation.AlwaysTransfers(statement), free.Break, free.Continue);
        }

        private Paths Sequence(StructuredStatement.Block block)
        {
            var paths = Paths.Falls;
            foreach (var item in block.Statements)
            {
                var step = Access(item);
                if (step.Read)
                {
                    return Paths.ReadFirst;
                }

                paths = new Paths(false, step.Through, paths.Break || step.Break, paths.Continue || step.Continue);
                if (!paths.Through)
                {
                    break;
                }
            }

            return paths;
        }

        private bool MentionedIn(SemanticStatement.Assign assign) =>
            SemanticExpressionWalk.All(assign).Any(node => node is SemanticExpression.Local found && found.Id == local);

        /// <summary>块正常走完之后的去向。</summary>
        private bool FallOff(Frame frame)
        {
            if (frame.Parent is not { } parent)
            {
                return false;
            }

            switch (frame.Owner)
            {
                case StructuredStatement.While
                    or StructuredStatement.DoWhile
                    or StructuredStatement.For
                    or StructuredStatement.ForEach:
                    return AroundLoop(frame);
                case StructuredStatement.Try guarded
                    when guarded.EffectiveFinally is { } fin
                        && !ReferenceEquals(frame.Block, fin):
                {
                    var finPaths = tree.MentionsFast(fin, local) ? Sequence(fin) : Paths.Falls;
                    if (finPaths.Read)
                    {
                        return true;
                    }

                    if (!finPaths.Through)
                    {
                        return false;
                    }

                    return From(parent, frame.IndexInParent + 1);
                }
                default:
                    return From(parent, frame.IndexInParent + 1);
            }
        }

        /// <summary>
        /// 循环体走完（或 continue）：先过步进、条件，再要么回到体首、要么出循环。
        /// 同一个循环在一次查询里只绕一圈（再绕不会多出新的读）。
        /// </summary>
        private bool AroundLoop(Frame body)
        {
            if (!visitedLoops.Add(body))
            {
                return false;
            }

            var reread = body.Owner switch
            {
                StructuredStatement.While loop => Reads(loop.Condition, local),
                StructuredStatement.DoWhile loop => Reads(loop.Condition, local),
                StructuredStatement.For loop => Reads(loop.Condition, local)
                    || MentionedIn(loop.Iterator)
                    || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(MentionedIn)),
                StructuredStatement.ForEach loop => loop.Item?.Id == local,
                _ => true
            };
            return reread || From(body, 0) || From(body.Parent!, body.IndexInParent + 1);
        }

        public bool FromContinue(Frame frame) => AfterContinue(frame);

        public bool FromBreak(Frame frame) => AfterBreak(frame);

        private bool AfterBreak(Frame frame)
        {
            for (var current = frame; current.Parent is { } parent; current = parent)
            {
                switch (current.Owner)
                {
                    case StructuredStatement.While
                        or StructuredStatement.DoWhile
                        or StructuredStatement.For
                        or StructuredStatement.ForEach
                        or StructuredStatement.Switch:
                        return From(parent, current.IndexInParent + 1);
                    case StructuredStatement.Try guarded when guarded.EffectiveFinally is { } fin:
                        if (ReferenceEquals(current.Block, fin))
                        {
                            return true;
                        }

                        if (tree.MentionsFast(fin, local))
                        {
                            var finPaths = Sequence(fin);
                            if (finPaths.Read)
                            {
                                return true;
                            }

                            if (!finPaths.Through)
                            {
                                return false;
                            }
                        }

                        break;
                }
            }

            return true;
        }

        private bool AfterContinue(Frame frame)
        {
            for (var current = frame; current.Parent is not null; current = current.Parent)
            {
                switch (current.Owner)
                {
                    case StructuredStatement.While
                        or StructuredStatement.DoWhile
                        or StructuredStatement.For
                        or StructuredStatement.ForEach:
                        return AroundLoop(current);
                    case StructuredStatement.Try guarded when guarded.EffectiveFinally is { } fin:
                        if (ReferenceEquals(current.Block, fin))
                        {
                            return true;
                        }

                        if (tree.MentionsFast(fin, local))
                        {
                            var finPaths = Sequence(fin);
                            if (finPaths.Read)
                            {
                                return true;
                            }

                            if (!finPaths.Through)
                            {
                                return false;
                            }
                        }

                        break;
                }
            }

            return true;
        }
    }

    private enum Outcome
    {
        Next,
        Read,
        Dead
    }

    /// <summary>走进一条语句的那组路径的去向（见 <c>Query.Access</c>）；全 false 是每条路径都先写了它（或走到 return / throw）。</summary>
    private readonly record struct Paths(bool Read, bool Through, bool Break, bool Continue)
    {
        public static Paths ReadFirst => new(true, false, false, false);

        public static Paths Falls => new(false, true, false, false);

        public static Paths operator |(Paths left, Paths right) =>
            new(left.Read || right.Read, left.Through || right.Through, left.Break || right.Break, left.Continue || right.Continue);
    }

    private static bool Reads(SemanticExpression expression, int local) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local found && found.Id == local);

    /// <summary>语句里（任意深处、含条件和循环变量）出现过这个局部。</summary>
    public static bool Mentions(StructuredStatement statement, int local)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                return SemanticExpressionWalk.All(semantic.Statement)
                    .Any(node => node is SemanticExpression.Local found && found.Id == local);
            case StructuredStatement.If conditional when Reads(conditional.Condition, local):
            case StructuredStatement.While loop when Reads(loop.Condition, local):
            case StructuredStatement.DoWhile doLoop when Reads(doLoop.Condition, local):
            case StructuredStatement.For counted when Reads(counted.Condition, local)
                || SemanticExpressionWalk.All(counted.Initializer).Concat(SemanticExpressionWalk.All(counted.Iterator))
                    .Any(node => node is SemanticExpression.Local found && found.Id == local):
            case StructuredStatement.ForEach each when Reads(each.Collection, local) || each.Item?.Id == local:
            case StructuredStatement.Using resource when Reads(resource.Initializer, local) || resource.Resource.Id == local:
            case StructuredStatement.Switch selection when Reads(selection.Selector, local)
                || selection.Cases.Any(item => item.Matches.Any(match => Reads(match, local))):
            case StructuredStatement.Try { Exception: { } exception } when exception.Id == local:
                return true;
        }

        return StructuredBlocks.Children(statement).Any(block => block.Statements.Any(item => Mentions(item, local)));
    }

    private static IEnumerable<string> GotoTargets(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            yield return jump.TargetLabel;
            yield break;
        }

        foreach (var block in StructuredBlocks.Children(statement))
        {
            foreach (var item in block.Statements)
            {
                foreach (var target in GotoTargets(item))
                {
                    yield return target;
                }
            }
        }
    }
}
