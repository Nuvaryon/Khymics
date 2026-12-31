using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record DisplayClassLambdaFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把编译器生成的显示类闭包折回 lambda。
///
/// 源码写 <c>OnComplete(() => t.DOKill())</c>，il2cpp 展开成
/// <c>display = new &lt;&gt;c__DisplayClass(); display.t = t; new TweenCallback(display, b__0)</c>。
/// 不折回去，每个脚本都会露出 <c>__c__DisplayClass</c>，既编不出和源码一样的闭包，
/// 也读不成源码。
///
/// 折叠只在能拿到 <c>b__0</c> 的方法体时进行：把体里的 <c>this.field</c> 换成捕获表达式，
/// 再删掉显示类的 new 与字段写入。对不上就原样保留。
/// </summary>
public static partial class DisplayClassLambdaFolding
{
    /// <summary>
    /// 当前方法自己就是显示类的方法（局部函数体 <c>&lt;M&gt;g__Name|k_0</c> 单独分析时）：体里的显示类 this 就是外层 this，
    /// 折出来的 lambda 里留着 <c>this.field</c> 是对的，不能当"没代换"否决。嵌套分析（ResolveClosure 里再进一层）会覆盖，
    /// 所以进出时保存 / 恢复。
    /// </summary>
    private static readonly AsyncLocal<bool> s_enclosingIsDisplayClass = new();

    public static DisplayClassLambdaFoldingResult Apply(
        SemanticMethod method,
        IClosureMethodResolver? closures)
    {
        ArgumentNullException.ThrowIfNull(method);
        (closures as IClosureSwitchLookup)?.CaptureCurrentSwitchProvider(method, ClosureSwitchHelper.FromCurrentRegistry());
        if (closures is null)
        {
            var hasDisplayAlloc = method.Blocks
                .SelectMany(b => b.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(IsDisplayClassAllocation);
            if (!hasDisplayAlloc)
            {
                return new DisplayClassLambdaFoldingResult(method, 0);
            }

            closures = EmptyClosureMethodResolver.Instance;
        }

        var outerFlag = s_enclosingIsDisplayClass.Value;
        // 显示类自己的方法，或嵌在显示类里的状态机（局部函数是 iterator / async 时 MoveNext 的 this.<>4__this 就是显示类）。
        var declaringName = method.Method.DeclaringType.Name ?? "";
        s_enclosingIsDisplayClass.Value = IsDisplayClassName(declaringName)
            || CompilerGeneratedNames.Normalize(declaringName).Contains("c__DisplayClass", StringComparison.Ordinal);
        try
        {
            var result = ApplyStructClosuresOfStateMachine(method, closures) ?? ApplyCore(method, closures);
            return s_enclosingIsDisplayClass.Value ? result with { Method = ForwardThisCopies(result.Method) } : result;
        }
        finally
        {
            s_enclosingIsDisplayClass.Value = outerFlag;
        }
    }

    /// <summary>
    /// 内层闭包的捕获链（<c>x = this.CS$&lt;&gt;8__locals2.CS$&lt;&gt;8__locals1</c>）是编译器生成的指向外层显示类的引用，建好就不再变：x 就是那个显示类，
    /// 读 <c>x.f</c> 和读整条链上的 <c>.f</c> 是一回事。链逐层代换之后只剩 <c>x = this</c> 或 <c>x = 外层显示类局部</c>；留着这个别名，外层就认为实例被当成值用了，整条链都折不回去。
    /// </summary>
    private readonly record struct ThisChainValue(int? GuardVarKey, SemanticExpression Chain);

    private static SemanticMethod ForwardThisCopies(SemanticMethod method)
    {
        static bool IsChain(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Parameter { Index: -1, Type: var type } => IsDisplayClassInstanceType(type),
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name } => CompilerGeneratedNames.IsHoistedEnclosingLocals(name) && IsChain(receiver),
                _ => false
            };

        static bool TryVarKey(SemanticExpression expr, out int key)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc:
                    key = loc.Id;
                    return true;
                case SemanticExpression.Parameter param:
                    key = -(param.Index + 2);
                    return true;
                default:
                    key = 0;
                    return false;
            }
        }

        static bool TryNullTest(SemanticExpression cond, out int varKey, out bool trueIsNull)
        {
            varKey = 0;
            trueIsNull = false;
            var negated = false;
            while (cond is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
            {
                negated = !negated;
                cond = inner;
            }

            if (cond is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var l, Right: var r })
            {
                return false;
            }

            SemanticExpression? target = null;
            SemanticExpression? other = null;
            if (TryVarKey(l, out varKey))
            {
                target = l;
                other = r;
            }
            else if (TryVarKey(r, out varKey))
            {
                target = r;
                other = l;
            }

            if (target is null
                || other is null
                || !(other is SemanticExpression.Constant { Value: null }
                    || (SemanticConstants.TryInt64(other, out var zero) && zero == 0)))
            {
                return false;
            }

            trueIsNull = (op == "==") ^ negated;
            return true;
        }

        static bool IsZeroOrNull(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: null }
            || (SemanticConstants.TryInt64(expr, out var z) && z == 0);

        static bool SameChain(SemanticExpression a, SemanticExpression b) =>
            (a, b) switch
            {
                (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
                (SemanticExpression.Field fa, SemanticExpression.Field fb) =>
                    fa.Key == fb.Key
                    && fa.Receiver is not null
                    && fb.Receiver is not null
                    && SameChain(fa.Receiver, fb.Receiver),
                _ => false
            };

        static bool TryResolveChainRhs(
            SemanticExpression rhs,
            IReadOnlyDictionary<int, ThisChainValue> state,
            IReadOnlySet<int> nonNullVars,
            out ThisChainValue value)
        {
            value = default;
            if (IsChain(rhs))
            {
                value = new ThisChainValue(null, rhs);
                return true;
            }

            if (rhs is SemanticExpression.Local loc && state.TryGetValue(loc.Id, out var existing))
            {
                value = existing.GuardVarKey is { } gk && nonNullVars.Contains(gk)
                    ? new ThisChainValue(null, existing.Chain)
                    : existing;
                return true;
            }

            if (rhs is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var selCond, var whenTrue, var whenFalse]
                }
                && TryNullTest(selCond, out var condKey, out var trueIsNull))
            {
                var nullArm = trueIsNull ? whenTrue : whenFalse;
                var valArm = trueIsNull ? whenFalse : whenTrue;
                if (IsZeroOrNull(nullArm)
                    && TryResolveChainRhs(valArm, state, nonNullVars, out var innerVal)
                    && innerVal.GuardVarKey is null)
                {
                    value = nonNullVars.Contains(condKey)
                        ? new ThisChainValue(null, innerVal.Chain)
                        : new ThisChainValue(condKey, innerVal.Chain);
                    return true;
                }
            }

            return false;
        }

        if (method.Blocks.Count == 0)
        {
            return method;
        }

        var blockMap = method.Blocks.ToDictionary(b => b.Id);
        var preds = SemanticFlow.Predecessors(method);
        var succs = SemanticFlow.SuccessorsMap(method);
        var order = SemanticFlow.ReversePostOrder(method);

        // 对流不敏感单定义先做快速种子收集，再叠加分支路径非空守卫数据流（处理 `v = (x == null) ? null : this; if (x != null) ...`）。
        var singleCopies = SemanticDefinitions.Collect(method)
            .Where(pair => IsChain(pair.Value))
            .ToDictionary(pair => pair.Key, pair => pair.Value);

        var outChains = new Dictionary<int, Dictionary<int, ThisChainValue>>();
        var edgeNonNull = new Dictionary<(int From, int To), HashSet<int>>();
        var inChains = new Dictionary<int, Dictionary<int, ThisChainValue>>();
        var inNonNull = new Dictionary<int, HashSet<int>>();

        var work = new Queue<int>(order);
        var inQueue = new HashSet<int>(order);
        while (work.TryDequeue(out var bid))
        {
            inQueue.Remove(bid);
            if (!blockMap.TryGetValue(bid, out var blk))
            {
                continue;
            }

            HashSet<int> curNonNull;
            Dictionary<int, ThisChainValue> curChains;
            if (bid == method.EntryBlockId)
            {
                curNonNull = [];
                curChains = [];
            }
            else
            {
                HashSet<int>? mergedNonNull = null;
                Dictionary<int, ThisChainValue>? mergedChains = null;
                foreach (var p in preds[bid])
                {
                    if (!outChains.TryGetValue(p, out var pChains))
                    {
                        continue;
                    }

                    var pNonNull = edgeNonNull.TryGetValue((p, bid), out var eSet)
                        ? eSet
                        : (inNonNull.TryGetValue(p, out var pIn) ? pIn : []);
                    if (mergedNonNull is null)
                    {
                        mergedNonNull = [.. pNonNull];
                    }
                    else
                    {
                        mergedNonNull.IntersectWith(pNonNull);
                    }

                    var promotedPChains = new Dictionary<int, ThisChainValue>(pChains.Count);
                    foreach (var (lid, cval) in pChains)
                    {
                        promotedPChains[lid] = cval.GuardVarKey is { } gk && pNonNull.Contains(gk)
                            ? new ThisChainValue(null, cval.Chain)
                            : cval;
                    }

                    if (mergedChains is null)
                    {
                        mergedChains = promotedPChains;
                    }
                    else
                    {
                        foreach (var lid in mergedChains.Keys.ToList())
                        {
                            var curVal = mergedChains[lid];
                            if (!promotedPChains.TryGetValue(lid, out var otherVal)
                                || !SameChain(curVal.Chain, otherVal.Chain))
                            {
                                mergedChains.Remove(lid);
                                continue;
                            }

                            if (curVal.GuardVarKey == otherVal.GuardVarKey)
                            {
                                continue;
                            }

                            // 单调格并运算：Exact(c) ⊔ Guarded(g, c) = Guarded(g, c)（在 g != null 的后继路径上两者均等于 c）。
                            if (curVal.GuardVarKey is null)
                            {
                                mergedChains[lid] = otherVal;
                            }
                            else if (otherVal.GuardVarKey is not null)
                            {
                                mergedChains.Remove(lid);
                            }
                        }
                    }
                }

                if (mergedChains is null)
                {
                    continue;
                }

                curNonNull = mergedNonNull ?? [];
                curChains = mergedChains;
            }

            foreach (var (scId, scExpr) in singleCopies)
            {
                curChains.TryAdd(scId, new ThisChainValue(null, scExpr));
            }

            inNonNull[bid] = [.. curNonNull];
            inChains[bid] = new Dictionary<int, ThisChainValue>(curChains);

            var runNonNull = new HashSet<int>(curNonNull);
            var runChains = new Dictionary<int, ThisChainValue>(curChains);
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
                {
                    var key = target.Id;
                    runNonNull.Remove(key);
                    foreach (var lid in runChains.Keys.ToList())
                    {
                        if (runChains[lid].GuardVarKey == key && lid != key)
                        {
                            runChains.Remove(lid);
                        }
                    }

                    if (TryResolveChainRhs(rhs, runChains, runNonNull, out var resolved))
                    {
                        runChains[target.Id] = resolved;
                    }
                    else
                    {
                        runChains.Remove(target.Id);
                    }
                }
            }

            var prevOut = outChains.GetValueOrDefault(bid);
            var changed = prevOut is null || prevOut.Count != runChains.Count;
            if (!changed && prevOut is not null)
            {
                foreach (var (lid, val) in runChains)
                {
                    if (!prevOut.TryGetValue(lid, out var oldVal)
                        || oldVal.GuardVarKey != val.GuardVarKey
                        || !SameChain(oldVal.Chain, val.Chain))
                    {
                        changed = true;
                        break;
                    }
                }
            }

            outChains[bid] = runChains;
            var normalSuccs = SemanticReachability.StatementSuccessors(blk).ToHashSet();
            SemanticStatement.ConditionalBranch? termCond = blk.Statements.LastOrDefault() as SemanticStatement.ConditionalBranch;
            var hasNullCond = termCond is not null && TryNullTest(termCond.Condition, out _, out _);
            var condVarKey = 0;
            var condTrueIsNull = false;
            if (hasNullCond && termCond is not null)
            {
                TryNullTest(termCond.Condition, out condVarKey, out condTrueIsNull);
            }

            foreach (var s in succs[bid])
            {
                var viaNormal = normalSuccs.Contains(s);
                var nextSet = viaNormal ? new HashSet<int>(runNonNull) : new HashSet<int>(inNonNull[bid]);
                if (viaNormal && hasNullCond && termCond is not null && termCond.TrueBlock != termCond.FalseBlock)
                {
                    var nonNullSucc = condTrueIsNull ? termCond.FalseBlock : termCond.TrueBlock;
                    if (s == nonNullSucc)
                    {
                        nextSet.Add(condVarKey);
                    }
                }

                if (!edgeNonNull.TryGetValue((bid, s), out var prevEdge) || !prevEdge.SetEquals(nextSet))
                {
                    edgeNonNull[(bid, s)] = nextSet;
                    changed = true;
                }
            }

            if (changed)
            {
                foreach (var s in succs[bid])
                {
                    if (inQueue.Add(s))
                    {
                        work.Enqueue(s);
                    }
                }
            }
        }

        var candidateDropIds = new HashSet<int>(singleCopies.Keys);
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var runNonNull = inNonNull.TryGetValue(block.Id, out var bNonNull) ? new HashSet<int>(bNonNull) : [];
            var runChains = inChains.TryGetValue(block.Id, out var bChains)
                ? new Dictionary<int, ThisChainValue>(bChains)
                : new Dictionary<int, ThisChainValue>();
            foreach (var (scId, scExpr) in singleCopies)
            {
                runChains.TryAdd(scId, new ThisChainValue(null, scExpr));
            }

            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                SemanticExpression RewriteUse(SemanticExpression expr) => expr switch
                {
                    SemanticExpression.Local local
                        when runChains.TryGetValue(local.Id, out var cv)
                            && (cv.GuardVarKey is null || runNonNull.Contains(cv.GuardVarKey.Value)) => cv.Chain,
                    SemanticExpression.Lambda { Graph: { } graph } lambda => lambda with { Graph = ForwardThisCopies(graph) },
                    _ => expr
                };

                SemanticStatement next;
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget, Value: var rhs } assignStmt)
                {
                    var mappedRhs = SemanticExpressionMap.Map(rhs, RewriteUse);
                    next = ReferenceEquals(mappedRhs, rhs) ? assignStmt : assignStmt with { Value = mappedRhs };

                    var key = assignTarget.Id;
                    runNonNull.Remove(key);
                    foreach (var lid in runChains.Keys.ToList())
                    {
                        if (runChains[lid].GuardVarKey == key && lid != key)
                        {
                            runChains.Remove(lid);
                        }
                    }

                    if (TryResolveChainRhs(mappedRhs, runChains, runNonNull, out var resolved))
                    {
                        runChains[key] = resolved;
                        candidateDropIds.Add(key);
                    }
                    else
                    {
                        runChains.Remove(key);
                    }
                }
                else
                {
                    next = SemanticExpressionMap.Map(statement, RewriteUse);
                }

                if (i == block.Statements.Length - 1
                    && next is SemanticStatement.ConditionalBranch condBranch
                    && TryMatchNonNullChainBranch(condBranch, IsChain, blockMap, out var nonNullTarget))
                {
                    next = new SemanticStatement.Branch(nonNullTarget, condBranch.Evidence);
                }

                blockChanged |= !ReferenceEquals(next, statement);
                stmts.Add(next);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        var current = rewrittenBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewrittenBlocks);

        if (candidateDropIds.Count == 0)
        {
            return current;
        }

        var readIds = new HashSet<int>();
        foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
        {
            var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } a && candidateDropIds.Contains(t.Id)
                ? [a.Value]
                : SemanticExpressionWalk.Roots(stmt);
            foreach (var r in roots)
            {
                foreach (var node in SemanticExpressionWalk.All(r))
                {
                    if (node is SemanticExpression.Local l)
                    {
                        readIds.Add(l.Id);
                    }
                }
            }
        }

        var deadIds = candidateDropIds
            .Where(id => !readIds.Contains(id) && !(current.Locals.TryGet(id, out var sym) && sym.IsCaptured))
            .ToHashSet();
        if (deadIds.Count == 0)
        {
            return current;
        }

        var prunedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var blk in current.Blocks)
        {
            var kept = blk.Statements
                .Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v }
                    && deadIds.Contains(t.Id)
                    && !SemanticSubstitution.Writes(v)
                    && SemanticSubstitution.CannotThrow(v)))
                .ToImmutableArray();
            if (kept.Length != blk.Statements.Length)
            {
                prunedBlocks[blk.Id] = blk with { Statements = kept };
            }
        }

        var afterPrune = prunedBlocks.Count == 0
            ? current
            : SemanticReachability.KeepReachable(current, prunedBlocks);
        return EmptyBranchCollapse.Apply(afterPrune, null);
    }

    private static bool TryMatchNonNullChainBranch(
        SemanticStatement.ConditionalBranch branch,
        Func<SemanticExpression, bool> isNonNullChain,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int nonNullTarget)
    {
        nonNullTarget = -1;
        var cond = branch.Condition;
        var negated = false;
        while (cond is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            negated = !negated;
            cond = inner;
        }

        if (cond is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var lhs, Right: var rhs })
        {
            return false;
        }

        SemanticExpression? other = null;
        if (isNonNullChain(lhs))
        {
            other = rhs;
        }
        else if (isNonNullChain(rhs))
        {
            other = lhs;
        }

        if (other is null
            || !(other is SemanticExpression.Constant { Value: null }
                || (SemanticConstants.TryInt64(other, out var zero) && zero == 0)))
        {
            return false;
        }

        var trueIsNull = (op == "==") ^ negated;
        var nullTarget = trueIsNull ? branch.TrueBlock : branch.FalseBlock;
        var candidateNonNull = trueIsNull ? branch.FalseBlock : branch.TrueBlock;
        if (!ImplicitCheckFolding.ThrowsNullReference(nullTarget, blocks))
        {
            return false;
        }

        nonNullTarget = candidateNonNull;
        return true;
    }

    private static DisplayClassLambdaFoldingResult ApplyCore(
        SemanticMethod method,
        IClosureMethodResolver closures)
    {
        // 标量替换是事务：折完若某个被替换的显示类局部仍被引用（某个委托构造没折成 lambda），
        // 说明这个显示类不能整体消掉，把它排除后从头再做，直到不再有残留。
        // 缓存单元先整体替换：读缓存变成委托创建 `new D(target, b__N)`（实例单元的 target 就是显示类局部），
        // 下面的折叠按读点各自把它折成 lambda，显示类的缓存字段不再成为「逃逸」。
        // 先按分配点 def-use web 拆分复用同一寄存器的多个不交显示类生命周期（如 ViewTotalKK 的 x22#13450
        // 先后分配 DisplayClass14_1 与 DisplayClass14_2），避免 ScanDisplayUses / FieldWrites 把它们混作一谈。
        method = DistributeSelectDelegateCreations(
            SpliceClosureMethodTails(
                SplitDisplayClassWebs(LambdaCacheCellFolding.Apply(method, includeInstanceCells: true).Method)));
        var excluded = new HashSet<int>();
        // 支持任意多层嵌套显示类（N 层闭包/循环捕获）的事务回滚收敛。
        for (var attempt = 0; attempt < 16; attempt++)
        {
            var result = ApplyOnce(method, closures, excluded, scalarize: true, out var leaked);
            if (leaked.Count == 0)
            {
                return result;
            }

            TraceClosure($"显示类 {string.Join(",", leaked)} 标量替换后仍有引用，排除后重做");
            excluded.UnionWith(leaked);
        }

        return ApplyOnce(method, closures, excluded, scalarize: false, out _);
    }

    /// <summary>
    /// 三元条件选择同一显示类的不同闭包方法（如 <c>cond ? (Action)display.b__2 : display.b__3</c>）经 SSA 归一成
    /// <c>new Action(display, ssa.select(cond, b__2, b__3))</c>：按分配律展开成
    /// <c>ssa.select(cond, new Action(display, b__2), new Action(display, b__3))</c>，使标量替换与闭包折叠对称覆盖两臂。
    /// </summary>
    private static SemanticMethod DistributeSelectDelegateCreations(SemanticMethod method)
    {
        var assignments = SingleAssignments(method);

        static bool IsReorderableSelectCondition(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
                SemanticExpression.Field field => field.Receiver is null || IsReorderableSelectCondition(field.Receiver),
                SemanticExpression.Unary { Operator: "!" or "-" or "~" or "zero_extend" or "sign_extend" or "truncate" } unary =>
                    IsReorderableSelectCondition(unary.Operand),
                SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer or TypeConstraint.Float } castUnary =>
                    IsReorderableSelectCondition(castUnary.Operand),
                SemanticExpression.Binary
                {
                    Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un",
                    Type: not TypeConstraint.Float
                } => false,
                SemanticExpression.Binary binary =>
                    IsReorderableSelectCondition(binary.Left) && IsReorderableSelectCondition(binary.Right),
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true } call =>
                    call.Receiver is null || IsReorderableSelectCondition(call.Receiver),
                SemanticExpression.RuntimeIntrinsic select when select.Name is "ssa.select" or "cselect" =>
                    select.Arguments.All(IsReorderableSelectCondition),
                SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name is "compare" or "compare.f"
                        || intrinsic.Name.StartsWith("arm64.condition.", StringComparison.Ordinal) =>
                    intrinsic.Arguments.All(IsReorderableSelectCondition),
                _ => false
            };

        bool TrySelectArgument(
            SemanticExpression expr,
            bool targetCannotThrow,
            out SemanticExpression.RuntimeIntrinsic selectExpr,
            out SemanticExpression cond,
            out SemanticExpression whenTrue,
            out SemanticExpression whenFalse)
        {
            var unwrapped = expr is SemanticExpression.Local loc && assignments.TryGetValue(loc.Id, out var def)
                ? def
                : expr;
            if (unwrapped is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var c, var t, var f]
                } sel
                && !SemanticSubstitution.Writes(c)
                && (SemanticSubstitution.CannotThrow(c) || (targetCannotThrow && IsReorderableSelectCondition(c))))
            {
                selectExpr = sel;
                cond = c;
                whenTrue = t;
                whenFalse = f;
                return true;
            }

            selectExpr = null!;
            cond = null!;
            whenTrue = null!;
            whenFalse = null!;
            return false;
        }

        var hasSelectInNew = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(e => e is SemanticExpression.NewObject { Arguments: [var tgt, var methodArg, ..] }
                && TrySelectArgument(methodArg, SemanticSubstitution.CannotThrow(tgt), out _, out _, out _, out _));
        if (!hasSelectInNew)
        {
            return method;
        }

        bool HasClosureUsage(SemanticExpression expr, bool targetCannotThrow, int depth)
        {
            if (depth > 4)
            {
                return false;
            }

            return expr switch
            {
                SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false, Name: var name } when IsClosureMethodUsage(name) => true,
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var c, var t, var f] } =>
                    !SemanticSubstitution.Writes(c)
                    && (SemanticSubstitution.CannotThrow(c) || (targetCannotThrow && IsReorderableSelectCondition(c)))
                    && HasClosureUsage(t, targetCannotThrow, depth + 1)
                    && HasClosureUsage(f, targetCannotThrow, depth + 1),
                SemanticExpression.Local loc when assignments.TryGetValue(loc.Id, out var def) =>
                    HasClosureUsage(def, targetCannotThrow, depth + 1),
                _ => false
            };
        }

        static bool IsPureRepeatableTarget(SemanticExpression target) =>
            target is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Constant
                or SemanticExpression.Field { Receiver: null or SemanticExpression.Local or SemanticExpression.Parameter };

        var expandedLocalIds = new HashSet<int>();
        SemanticExpression RewriteNode(SemanticExpression node)
        {
            if (node is SemanticExpression.NewObject
                {
                    Arguments: [var target, var methodArg, .. var rest]
                } created
                && IsPureRepeatableTarget(target)
                && SemanticSubstitution.CannotThrow(target) is var targetSafe
                && TrySelectArgument(methodArg, targetSafe, out var selectExpr, out var cond, out var whenTrue, out var whenFalse)
                && HasClosureUsage(whenTrue, targetSafe, 0)
                && HasClosureUsage(whenFalse, targetSafe, 0))
            {
                if (methodArg is SemanticExpression.Local expandedLoc)
                {
                    expandedLocalIds.Add(expandedLoc.Id);
                }

                var trueDel = RewriteNode(created with { Arguments = [target, whenTrue, .. rest] });
                var falseDel = RewriteNode(created with { Arguments = [target, whenFalse, .. rest] });
                return selectExpr with
                {
                    Arguments = [cond, trueDel, falseDel],
                    Type = created.Type
                };
            }

            return node;
        }

        var mapped = SemanticExpressionMap.Map(method, RewriteNode, descendIntoLambdas: false);
        if (expandedLocalIds.Count == 0)
        {
            return mapped;
        }

        var remainingUses = new Dictionary<int, int>();
        foreach (var stmt in mapped.Blocks.SelectMany(b => b.Statements))
        {
            SemanticSubstitution.CountUses(stmt, remainingUses);
        }

        var deadLocals = expandedLocalIds.Where(id => remainingUses.GetValueOrDefault(id) == 0).ToHashSet();
        if (deadLocals.Count == 0)
        {
            return mapped;
        }

        var cleanedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in mapped.Blocks)
        {
            var kept = block.Statements
                .Where(s => s is not SemanticStatement.Assign { Target: SemanticExpression.Local t } || !deadLocals.Contains(t.Id))
                .ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                cleanedBlocks[block.Id] = block with { Statements = kept };
            }
        }

        return cleanedBlocks.Count == 0 ? mapped : SemanticReachability.KeepReachable(mapped, cleanedBlocks);
    }

    private sealed class EmptyClosureMethodResolver : IClosureMethodResolver
    {
        public static readonly EmptyClosureMethodResolver Instance = new();

        public SemanticMethod? ResolveClosure(string metadataMethodUsage, TypeKey enclosingType) => null;

        public SemanticMethod? ResolveNativeFunction(ulong address) => null;

        public SemanticMethod? ResolveNativeFunction(ulong address, TypeConstraint? returnType) => null;

        public SemanticMethod? ResolveNativeFloatLanes(ulong address, int laneCount) => null;
    }

    private static DisplayClassLambdaFoldingResult ApplyOnce(
        SemanticMethod method,
        IClosureMethodResolver closures,
        IReadOnlySet<int> excluded,
        bool scalarize,
        out HashSet<int> leaked)
    {
        leaked = [];
        method = CoalesceDisplayAliases(DropBaseConstructorCalls(method));
        var untouched = method;
        var scalar = scalarize ? Scalarize(method, closures, excluded) : new ScalarizationResult(method, [], []);
        var outerScalarized = s_scalarized.Value;
        var outerRewritten = s_rewrittenCaptures.Value;
        s_scalarized.Value = scalar.Locals;
        s_rewrittenCaptures.Value = [];
        try
        {
            return FoldScalarized(scalar, untouched, closures, out leaked);
        }
        finally
        {
            s_scalarized.Value = outerScalarized;
            s_rewrittenCaptures.Value = outerRewritten;
        }
    }

    /// <summary>这一趟标量替换过的显示类局部：它们的捕获表是「字段 → 共享的局部」，闭包体写字段才说得通。</summary>
    private static readonly AsyncLocal<IReadOnlySet<int>?> s_scalarized = new();

    /// <summary>外层先后写过不同值的字段（显示类局部，规整后的字段名）。</summary>
    private static readonly AsyncLocal<HashSet<(int Display, string Field)>?> s_rewrittenCaptures = new();

    /// <summary>
    /// 闭包体给捕获变量赋值：lambda 和外层共享这个变量。字段写表里是「上一次写进去的值」，代进去 lambda 的写就落到了别处，外层读不到
    /// （<c>waiting = false</c> 丢了，<c>while (waiting)</c> 等不到头）。闭包体读外层写过不同值的字段同理，表里那个值不一定是它读到的。
    /// 这种显示类留到能整个标量替换的那一趟，还是不行就保持方法组，至少是对的。
    /// </summary>
    private static bool WritesCaptureOfUnscalarized(int displayId, SemanticMethod closure)
    {
        if (s_scalarized.Value?.Contains(displayId) == true)
        {
            return false;
        }

        if (s_unscalarizedMutatedDisplays.Value?.Contains(displayId) == true)
        {
            TraceClosure($"同显示类 #{displayId} 有闭包写捕获变量且尚未标量替换，同组闭包一并延后：{closure.Method}");
            return true;
        }

        var statements = closure.Blocks.SelectMany(block => block.Statements).ToList();
        if (statements.Any(WritesCapture)
            || s_rewrittenCaptures.Value is { Count: > 0 } rewritten
            && statements.SelectMany(SemanticExpressionWalk.All).Any(expression => expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 }, Key.Name: var name }
                && rewritten.Contains((displayId, CompilerGeneratedNames.Normalize(name)))))
        {
            TraceClosure($"闭包体写捕获变量或读写过不同值的字段，显示类 #{displayId} 还没标量替换，先不折：{closure.Method}");
            return true;
        }

        return false;
    }

    private static bool WritesCapture(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field written } && IsCaptureWrite(written)
            || ByRefArguments(statement).OfType<SemanticExpression.Field>().Any(IsCaptureWrite))
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => lambda.BodyStatements.Any(WritesCapture));
    }

    /// <summary>写到 this 上的字段或它的值类型成员；经引用类型字段写的是那个对象（经 <c>CS$&lt;&gt;8__locals</c> 的除外：那是外层的捕获）。</summary>
    private static bool IsCaptureWrite(SemanticExpression.Field written) =>
        written.Receiver switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue } inner => IsCaptureWrite(inner),
            SemanticExpression.Field { IsStatic: false, Key.Name: var name } inner when CompilerGeneratedNames.IsHoistedEnclosingLocals(name) => IsCaptureWrite(inner),
            _ => false
        };

    private static DisplayClassLambdaFoldingResult FoldScalarized(
        ScalarizationResult scalar,
        SemanticMethod untouched,
        IClosureMethodResolver closures,
        out HashSet<int> leaked)
    {
        leaked = [];
        var method = scalar.Method;
        method = MaterializeCapturedValues(method);
        // 两条路径各赋一个不同的 b__，再在汇合块里 new 委托。单赋值表没有这个局部，
        // 委托实参就停在 load.unknown。汇合尾很小、而且每条路都会执行一次时，按前驱拆开，
        // 每条路用自己的方法指针。
        method = SpliceClosureMethodTails(method);
        var assignments = WithIdenticalClosureMethods(method, SingleAssignments(method));
        var enclosingLocals = HoistedEnclosingLocals(method);
        var enclosingValues = EnclosingNamedValues(method, scalar.Captures);
        var outerLocals = LocalsOutsideLambdas(method);
        var captures = FieldWrites(method);
        // 标量替换过的显示类：捕获表就是「字段 → 局部 / 转发值」，外层已经没有这些显示类的字段读写。
        foreach (var (id, fields) in scalar.Captures)
        {
            captures[id] = fields;
        }

        // IL2CPP commonly lowers a display-class constructor's field stores into
        // the allocation itself: `new <>c__DisplayClass(a, b)` followed by a
        // delegate.  In that shape there are no outer `display.field = value`
        // assignments for FieldWrites to observe, so the closure used to remain
        // as `new DisplayClass(..., b__N)`.  Resolve the generated .ctor and map
        // direct parameter stores back to the corresponding allocation arguments.
        // This is a metadata-only proof (the constructor must assign `this.field`
        // from its own parameter), and therefore does not guess field order or
        // reinterpret arbitrary values.
        AugmentConstructorCaptures(method, closures, captures);
        // 若某未标量替换的显示类上有任意一个闭包会写捕获字段（如 DotDef.MoveBack 中 b__2 写 `this.reached = true`，
        // 而同显示类的 b__3 仅读 `this.reached`），则该显示类在标量替换完成前，其所有闭包都不得提前按值代换折叠
        // （否则 b__3 会捕获旧快照 `reached2` 与 b__2 写的 `reached` 裂成两个变量，造成死循环）！
        var unscalarizedMutatedDisplays = CollectUnscalarizedMutatedDisplays(method, closures, assignments);
        var outerMutatedDisplays = s_unscalarizedMutatedDisplays.Value;
        s_unscalarizedMutatedDisplays.Value = unscalarizedMutatedDisplays;
        try
        {
            return FoldScalarizedCore(scalar, method, untouched, closures, assignments, enclosingLocals, enclosingValues, outerLocals, captures, out leaked);
        }
        finally
        {
            s_unscalarizedMutatedDisplays.Value = outerMutatedDisplays;
        }
    }

    private static readonly AsyncLocal<HashSet<int>?> s_unscalarizedMutatedDisplays = new();

    private static HashSet<int> CollectUnscalarizedMutatedDisplays(
        SemanticMethod method,
        IClosureMethodResolver closures,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var result = new HashSet<int>();
        var enclosing = method.Method.DeclaringType;
        var seenPairs = new HashSet<(int DisplayId, string Usage)>();
        var outerDisplayByInner = new Dictionary<int, HashSet<int>>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local innerOwner, Key.Name: var linkName },
                    Value: SemanticExpression.Local outerLocal
                }
                && CompilerGeneratedNames.IsHoistedEnclosingLocals(linkName))
            {
                (outerDisplayByInner.TryGetValue(innerOwner.Id, out var set)
                    ? set
                    : outerDisplayByInner[innerOwner.Id] = []).Add(outerLocal.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.NewObject { Arguments.Length: >= 2 } created
                    && created.Arguments[0] is SemanticExpression.Local target
                    && s_scalarized.Value?.Contains(target.Id) != true
                    && !result.Contains(target.Id)
                    && TryUsageName(created.Arguments[1], assignments, out var usage)
                    && seenPairs.Add((target.Id, usage))
                    && closures.ResolveClosure(usage, enclosing) is { } closure
                    && closure.Blocks.SelectMany(b => b.Statements).Any(WritesCapture))
                {
                    result.Add(target.Id);
                }
            }
        }

        if (result.Count > 0 && outerDisplayByInner.Count > 0)
        {
            var queue = new Queue<int>(result);
            while (queue.TryDequeue(out var innerId))
            {
                if (!outerDisplayByInner.TryGetValue(innerId, out var outers))
                {
                    continue;
                }

                foreach (var outerId in outers)
                {
                    if (s_scalarized.Value?.Contains(outerId) != true && result.Add(outerId))
                    {
                        queue.Enqueue(outerId);
                    }
                }
            }
        }

        return result;
    }

    private static DisplayClassLambdaFoldingResult FoldScalarizedCore(
        ScalarizationResult scalar,
        SemanticMethod method,
        SemanticMethod untouched,
        IClosureMethodResolver closures,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlySet<int> outerLocals,
        Dictionary<int, Dictionary<string, SemanticExpression>> captures,
        out HashSet<int> leaked)
    {
        leaked = [];
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var displayLocals = new HashSet<int>();
        var reaching = new Dictionary<int, SemanticExpression>();
        foreach (var block in method.Blocks)
        {
            // 同一 SSA 局部在不同块里各赋一次 metadata.method。全局单赋值表
            // 会丢掉它，委托构造就只看见 load.unknown。本块里先写后读的那次
            // 定义才是这次 b__。
            reaching.Clear();
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var scoped = ReachingAssignments(assignments, reaching);
                if (!TryRewriteStatement(
                    statements[index],
                    method.Method.DeclaringType,
                    scoped,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var next,
                    out var displayId))
                {
                    NoteReachingAssign(statements[index], reaching);
                    continue;
                }

                statements[index] = next;
                NoteReachingAssign(statements[index], reaching);
                if (displayId >= 0)
                {
                    displayLocals.Add(displayId);
                    AddNestedDisplayLocals(displayId, captures, displayLocals);
                }

                changed = true;
                folded++;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var withLambdas = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        var localFunctions = FoldLocalFunctions(withLambdas, assignments, enclosingLocals, enclosingValues, captures, closures, displayLocals);
        folded += localFunctions.Folded;
        if (folded == 0)
        {
            // 委托早一趟就折成了 lambda（那时显示类还不满足替换条件，比如还有没折回字段的宽读）：现在没有新 lambda，但实例已经没有别的用处，分配和字段写照样去掉。
            if (scalar.Locals.Count > 0
                && StripDisplayClass(method, scalar.Locals, captures) is var strippedOnly
                && ResidualDisplayLocals(strippedOnly, scalar.Locals).Count == 0)
            {
                return new DisplayClassLambdaFoldingResult(strippedOnly, scalar.Locals.Count);
            }

            // 没折出东西：标量替换的改写也不留（外层字段读写已换成局部，但没有 lambda 消费它们）。
            leaked = [.. scalar.Locals];
            return new DisplayClassLambdaFoldingResult(scalar.Locals.Count > 0 ? untouched : method, 0);
        }

        method = HoistNestedLocalFunctions(localFunctions.Method);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var allocated
                }
                && IsDisplayClassAllocation(allocated))
            {
                displayLocals.Add(local.Id);
            }
        }

        var stripped = StripDisplayClass(method, displayLocals, captures);
        leaked = ResidualDisplayLocals(stripped, scalar.Locals);
        return new DisplayClassLambdaFoldingResult(stripped, folded);
    }

    /// <summary>标量替换过的显示类局部在方法里是否还有引用（分配语句本身不算）。</summary>
    private static HashSet<int> ResidualDisplayLocals(SemanticMethod method, IReadOnlySet<int> scalarized)
    {
        var found = new HashSet<int>();
        if (scalarized.Count == 0)
        {
            return found;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && scalarized.Contains(target.Id)
                && IsDisplayClassAllocation(value)
                    ? [value]
                    : SemanticExpressionWalk.Roots(statement);
            foreach (var root in roots)
            {
                foreach (var expression in SemanticExpressionWalk.All(root))
                {
                    if (expression is SemanticExpression.Local local && scalarized.Contains(local.Id))
                    {
                        found.Add(local.Id);
                        TraceClosure($"显示类 {local.Id} 仍被读：{(s_traceClosure ? SemanticDump.Statement(statement) : "")}");
                    }
                }
            }
        }

        return found;
    }

    /// <summary>
    /// 局部函数属于声明它的方法，不属于恰好先调用它的那个 lambda。`() => OnDigCompleted()`（把局部函数当委托传时编译器
    /// 生成的包装 lambda）在自己的分析里把 <c>g__</c> 调用折成了局部函数声明；折进外层方法之后，把这些声明从 lambda 体
    /// 里抽出来放到外层入口块开头。捕获已经代换成外层的名字，直接搬即可。
    /// </summary>
    private static SemanticMethod HoistNestedLocalFunctions(SemanticMethod method)
    {
        var methodLocals = LocalsOutsideLambdas(method);
        var hoisted = new List<SemanticStatement>();
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var emptyParams = new HashSet<int>();
        var emptyLocals = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = MapTopDownLambdas(
                    statements[index],
                    lambda => ExtractLocalFunctions(lambda, emptyParams, emptyLocals, methodLocals, hoisted, seen));
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (hoisted.Count == 0)
        {
            return method;
        }

        var entry = rewritten.GetValueOrDefault(method.EntryBlockId)
            ?? method.Blocks.First(block => block.Id == method.EntryBlockId);
        rewritten[method.EntryBlockId] = new SemanticBlock(entry.Id, [.. hoisted, .. entry.Statements], entry.ExceptionSuccessors);
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement MapTopDownLambdas(
        SemanticStatement statement,
        Func<SemanticExpression.Lambda, SemanticExpression.Lambda> transform)
    {
        SemanticExpression Visit(SemanticExpression expr) =>
            expr switch
            {
                SemanticExpression.Lambda lambda => transform(lambda),
                SemanticExpression.Call call => call with
                {
                    Receiver = call.Receiver is { } r ? Visit(r) : null,
                    Arguments = VisitAll(call.Arguments),
                    StructureReturn = call.StructureReturn is { } s ? Visit(s) : null,
                    HiddenMethodInfo = call.HiddenMethodInfo is { } h ? Visit(h) : null
                },
                SemanticExpression.Field field => field with
                {
                    Receiver = field.Receiver is { } r ? Visit(r) : null
                },
                SemanticExpression.Binary binary => binary with
                {
                    Left = Visit(binary.Left),
                    Right = Visit(binary.Right)
                },
                SemanticExpression.Unary unary => unary with { Operand = Visit(unary.Operand) },
                SemanticExpression.NewObject created => created with { Arguments = VisitAll(created.Arguments) },
                SemanticExpression.NewArray array => array with
                {
                    Length = Visit(array.Length),
                    ExtraLengths = VisitAll(array.ExtraLengths),
                    Elements = VisitAll(array.Elements)
                },
                SemanticExpression.ArrayElement element => element with
                {
                    Array = Visit(element.Array),
                    Index = Visit(element.Index),
                    Second = element.Second is { } s ? Visit(s) : null,
                    ExtraIndices = VisitAll(element.ExtraIndices)
                },
                SemanticExpression.StackAlloc stackAlloc => stackAlloc with { Count = Visit(stackAlloc.Count) },
                SemanticExpression.Dereference deref => deref with { Pointer = Visit(deref.Pointer) },
                SemanticExpression.AddressOf addrOf => addrOf with { Target = Visit(addrOf.Target) },
                SemanticExpression.Await awaited => awaited with { Expression = Visit(awaited.Expression) },
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
                {
                    Arguments = VisitAll(intrinsic.Arguments),
                    StructureReturn = intrinsic.StructureReturn is { } s ? Visit(s) : null,
                    FloatRegisters = VisitAll(intrinsic.FloatRegisters)
                },
                _ => expr
            };

        ImmutableArray<SemanticExpression> VisitAll(ImmutableArray<SemanticExpression> items)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            var builder = items.ToBuilder();
            var any = false;
            for (var i = 0; i < builder.Count; i++)
            {
                var next = Visit(builder[i]);
                if (!ReferenceEquals(next, builder[i]))
                {
                    builder[i] = next;
                    any = true;
                }
            }

            return any ? builder.ToImmutable() : items;
        }

        return statement switch
        {
            SemanticStatement.Assign assign => MapAssign(assign),
            SemanticStatement.Expression expr => MapExprStmt(expr),
            SemanticStatement.Return { Value: { } val } ret => MapRet(ret, val),
            SemanticStatement.Throw thrown => MapThrow(thrown),
            SemanticStatement.ConditionalBranch branch => MapBranch(branch),
            SemanticStatement.IndirectBranch indirect => MapIndirect(indirect),
            SemanticStatement.StoreIntrinsic store => MapStore(store),
            _ => statement
        };

        SemanticStatement MapAssign(SemanticStatement.Assign a)
        {
            var t = Visit(a.Target);
            var v = Visit(a.Value);
            return ReferenceEquals(t, a.Target) && ReferenceEquals(v, a.Value) ? a : a with { Target = t, Value = v };
        }

        SemanticStatement MapExprStmt(SemanticStatement.Expression e)
        {
            var v = Visit(e.Value);
            return ReferenceEquals(v, e.Value) ? e : e with { Value = v };
        }

        SemanticStatement MapRet(SemanticStatement.Return r, SemanticExpression val)
        {
            var v = Visit(val);
            return ReferenceEquals(v, val) ? r : r with { Value = v };
        }

        SemanticStatement MapThrow(SemanticStatement.Throw th)
        {
            var v = Visit(th.Value);
            return ReferenceEquals(v, th.Value) ? th : th with { Value = v };
        }

        SemanticStatement MapBranch(SemanticStatement.ConditionalBranch b)
        {
            var c = Visit(b.Condition);
            return ReferenceEquals(c, b.Condition) ? b : b with { Condition = c };
        }

        SemanticStatement MapIndirect(SemanticStatement.IndirectBranch ib)
        {
            var t = Visit(ib.Target);
            return ReferenceEquals(t, ib.Target) ? ib : ib with { Target = t };
        }

        SemanticStatement MapStore(SemanticStatement.StoreIntrinsic st)
        {
            var a = VisitAll(st.Arguments);
            return a == st.Arguments ? st : st with { Arguments = a };
        }
    }

    private static bool IsLocalFunctionDeclaration(SemanticStatement statement, out string name)
    {
        name = "";
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: var intrinsicName, Arguments: [SemanticExpression.Lambda] }
            }
            && intrinsicName.StartsWith("local.function:", StringComparison.Ordinal))
        {
            name = intrinsicName["local.function:".Length..];
            return true;
        }

        return false;
    }

    private static SemanticExpression.Lambda ExtractLocalFunctions(
        SemanticExpression.Lambda lambda,
        IReadOnlySet<int> outerParameters,
        IReadOnlySet<int> outerLocals,
        IReadOnlySet<int> methodLocals,
        List<SemanticStatement> hoisted,
        HashSet<string> seen)
    {
        // 内层局部函数若引用了外层 lambda / 局部函数自己的形参或局部（或调用留在外层 lambda 内的兄弟局部函数），
        // 就不能提到最外层宿主。
        var scopeParameters = new HashSet<int>(outerParameters);
        foreach (var parameter in lambda.Parameters)
        {
            scopeParameters.Add(parameter.Index);
        }

        var scopeLocals = new HashSet<int>(outerLocals);
        var siblings = new Dictionary<string, (SemanticStatement Stmt, SemanticExpression.Lambda Body)>(StringComparer.Ordinal);
        var siblingOrder = new List<string>();
        foreach (var statement in lambda.BodyStatements)
        {
            if (IsLocalFunctionDeclaration(statement, out var declName)
                && statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Lambda declBody] }
                })
            {
                if (siblings.TryAdd(declName, (statement, declBody)))
                {
                    siblingOrder.Add(declName);
                }

                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                && !methodLocals.Contains(target.Id))
            {
                scopeLocals.Add(target.Id);
            }
        }

        // 先递归下潜子 lambda（携带包含当前 lambda 作用域在内的 outerParameters / outerLocals），
        // 确保更深层可提取的无依赖局部函数在合适作用域下先被判定，且不可提取的留在对应作用域内。
        SemanticExpression.Lambda DescendIntoLambda(SemanticExpression.Lambda target)
        {
            if (target.Graph is { } g)
            {
                var rebuiltGraph = new SemanticMethod(g.Method, g.IsStatic, g.ReturnType, g.Parameters)
                {
                    EntryBlockId = g.EntryBlockId
                };
                var graphChanged = false;
                foreach (var block in g.Blocks)
                {
                    var b = block.Statements.Select(stmt =>
                        MapTopDownLambdas(stmt, child => ExtractLocalFunctions(child, scopeParameters, scopeLocals, methodLocals, hoisted, seen)))
                        .ToImmutableArray();
                    graphChanged |= !b.SequenceEqual(block.Statements);
                    rebuiltGraph.AddBlock(new SemanticBlock(block.Id, b, block.ExceptionSuccessors));
                }

                return graphChanged ? target with { Graph = rebuiltGraph } : target;
            }

            if (target.Body.IsDefaultOrEmpty)
            {
                return target;
            }

            var nextBody = target.Body.Select(stmt =>
                MapTopDownLambdas(stmt, child => ExtractLocalFunctions(child, scopeParameters, scopeLocals, methodLocals, hoisted, seen)))
                .ToImmutableArray();
            return nextBody.SequenceEqual(target.Body) ? target : target with { Body = nextBody };
        }

        lambda = DescendIntoLambda(lambda);

        // 迭代计算不可提升的兄弟局部函数集合：直接捕获了 scopeParameters/scopeLocals，或调用了不可提升的兄弟局部函数。
        var blocked = new HashSet<string>(StringComparer.Ordinal);
        foreach (var (sibName, (_, sibBody)) in siblings)
        {
            var ownParams = sibBody.Parameters.Select(p => p.Index).ToHashSet();
            foreach (var node in sibBody.BodyStatements.SelectMany(SemanticExpressionWalk.All))
            {
                if ((node is SemanticExpression.Parameter p && !ownParams.Contains(p.Index) && scopeParameters.Contains(p.Index))
                    || (node is SemanticExpression.Local l && scopeLocals.Contains(l.Id)))
                {
                    blocked.Add(sibName);
                    break;
                }
            }
        }

        var siblingCalls = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (var (sibName, (_, sibBody)) in siblings)
        {
            var calls = new HashSet<string>(StringComparer.Ordinal);
            foreach (var call in sibBody.BodyStatements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Call>())
            {
                var calleeName = call.DisplayName ?? call.Method?.Name;
                if (!string.IsNullOrEmpty(calleeName)
                    && siblings.ContainsKey(calleeName)
                    && !string.Equals(calleeName, sibName, StringComparison.Ordinal))
                {
                    calls.Add(calleeName);
                }
            }

            siblingCalls[sibName] = calls;
        }

        var propagating = true;
        while (propagating)
        {
            propagating = false;
            foreach (var sibName in siblingOrder)
            {
                if (blocked.Contains(sibName))
                {
                    continue;
                }

                if (siblingCalls[sibName].Any(callee => blocked.Contains(callee)))
                {
                    blocked.Add(sibName);
                    propagating = true;
                }
            }
        }

        var hoistable = new HashSet<string>(siblingOrder.Where(n => !blocked.Contains(n)), StringComparer.Ordinal);
        if (hoistable.Count == 0)
        {
            return lambda;
        }

        // 按依赖拓扑顺序（被调用的兄弟先）提升，保持互不依赖项的原有顺序。
        var hoistStatements = new Dictionary<string, SemanticStatement>(StringComparer.Ordinal);
        void CollectHoistable(SemanticStatement statement, string name)
        {
            if (hoistable.Contains(name))
            {
                hoistStatements.TryAdd(name, statement);
            }
        }

        SemanticExpression.Lambda resultLambda;
        if (lambda.Graph is { } graph)
        {
            var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
            {
                EntryBlockId = graph.EntryBlockId
            };
            var changed = false;
            foreach (var block in graph.Blocks)
            {
                var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    if (IsLocalFunctionDeclaration(statement, out var name) && hoistable.Contains(name))
                    {
                        CollectHoistable(statement, name);
                        changed = true;
                        continue;
                    }

                    kept.Add(statement);
                }

                rebuilt.AddBlock(new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors));
            }

            resultLambda = changed ? lambda with { Graph = rebuilt } : lambda;
        }
        else if (!lambda.Body.IsDefaultOrEmpty)
        {
            var remaining = ImmutableArray.CreateBuilder<SemanticStatement>(lambda.Body.Length);
            var bodyChanged = false;
            foreach (var statement in lambda.Body)
            {
                if (IsLocalFunctionDeclaration(statement, out var name) && hoistable.Contains(name))
                {
                    CollectHoistable(statement, name);
                    bodyChanged = true;
                    continue;
                }

                remaining.Add(statement);
            }

            resultLambda = bodyChanged ? lambda with { Body = remaining.ToImmutable() } : lambda;
        }
        else
        {
            resultLambda = lambda;
        }

        var visiting = new HashSet<string>(StringComparer.Ordinal);
        var visited = new HashSet<string>(StringComparer.Ordinal);
        void EmitInDependencyOrder(string name)
        {
            if (!visited.Add(name))
            {
                return;
            }

            visiting.Add(name);
            if (siblingCalls.TryGetValue(name, out var deps))
            {
                foreach (var dep in siblingOrder)
                {
                    if (deps.Contains(dep) && hoistable.Contains(dep) && !visiting.Contains(dep))
                    {
                        EmitInDependencyOrder(dep);
                    }
                }
            }

            visiting.Remove(name);
            if (hoistStatements.TryGetValue(name, out var stmt) && seen.Add(name))
            {
                hoisted.Add(stmt);
            }
        }

        foreach (var name in siblingOrder)
        {
            if (hoistable.Contains(name))
            {
                EmitInDependencyOrder(name);
            }
        }

        return resultLambda;
    }

    /// <summary>
    /// 局部函数：源码 <c>void Name(args) {…}</c> 编成显示类（或外层类型）上的 <c>&lt;M&gt;g__Name|k_0</c>，调用点是一次直接调用
    /// <c>display.&lt;M&gt;g__Name|k_0(args)</c>。体按 lambda 同一条路取回（捕获代换、块图），调用点改成
    /// <see cref="CallDispatch.LocalFunction"/> 的 <c>Name(args)</c>，声明以 <c>local.function:Name</c> 语句放在入口块开头，
    /// 发射成 C# 局部函数。体里的递归调用同样改写。结构体显示类按 ref 传的形（g__ 带 <c>ref display</c> 实参）见
    /// <see cref="PrepareStructClosures"/>：捕获展开、形参与实参去掉。
    /// </summary>
    private static (SemanticMethod Method, int Folded) FoldLocalFunctions(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        HashSet<int> displayLocals)
    {
        var enclosing = method.Method.DeclaringType;
        var declarations = new Dictionary<MethodKey, (string Name, SemanticExpression.Lambda Body, TypeConstraint ReturnType)>();
        method = ForwardStructClosureCopies(method);
        var preNormalized = NormalizeSingleFieldStructClosureReads(method);
        var structClosures = PrepareStructClosures(preNormalized, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, displayLocals, declarations);
        if (structClosures.Count > 0)
        {
            method = preNormalized;
        }
        var failed = new HashSet<MethodKey>();
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                var next = SemanticExpressionMap.Map(statement, expression =>
                {
                    if (expression is not SemanticExpression.Call { Method: { } key } call
                        || LocalFunctionName(key.Name) is not { } name
                        || failed.Contains(key))
                    {
                        return expression;
                    }

                    if (!declarations.TryGetValue(key, out var declaration))
                    {
                        if (!TryBuildLocalFunction(call, name, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, displayLocals, out var body, out var returnType))
                        {
                            failed.Add(key);
                            return expression;
                        }

                        declaration = (name, body, returnType);
                        declarations[key] = declaration;
                    }

                    folded++;
                    return structClosures.TryGetValue(key, out var structClosure)
                        ? LocalFunctionCall(call with
                        {
                            Arguments = call.Arguments.RemoveAt(structClosure.Parameter),
                            ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty || structClosure.Parameter >= call.ParameterTypes.Length
                                ? call.ParameterTypes
                                : call.ParameterTypes.RemoveAt(structClosure.Parameter)
                        }, name)
                        : LocalFunctionCall(call, name);
                });
                if (!ReferenceEquals(next, statement))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (declarations.Count == 0)
        {
            return (method, 0);
        }

        var entry = rewritten.GetValueOrDefault(method.EntryBlockId)
            ?? method.Blocks.First(block => block.Id == method.EntryBlockId);
        rewritten[method.EntryBlockId] = new SemanticBlock(
            entry.Id,
            [
                .. declarations.Values.Select(declaration => new SemanticStatement.Expression(
                    new SemanticExpression.RuntimeIntrinsic(
                        "local.function:" + declaration.Name,
                        [declaration.Body],
                        declaration.ReturnType,
                        declaration.Body.Evidence),
                    declaration.Body.Evidence)),
                .. entry.Statements
            ],
            entry.ExceptionSuccessors);
        var result = SemanticReachability.KeepReachable(method, rewritten);
        return (structClosures.Count == 0 ? result : RewriteStructClosureHosts(result, structClosures), folded);
    }

    /// <summary><c>&lt;Outer&gt;g__Name|k_0</c> → <c>Name</c>；保留用户局部函数名内部的下划线（如 <c>on_click</c>），仅剥离 Roslyn 前后缀并排除普通带 <c>g__</c> 的用户方法（如 <c>Log__Msg</c>）。</summary>
    internal static string? LocalFunctionName(string? methodName)
    {
        if (string.IsNullOrEmpty(methodName))
        {
            return null;
        }

        var colon = methodName.LastIndexOf(':');
        var simple = colon >= 0 ? methodName[(colon + 1)..] : methodName;

        if (Pipeline.ScriptMethodNames.TrySplitTypeAndMethod(simple, out _, out var splitSimple))
        {
            simple = splitSimple;
        }

        var openAngle = simple.IndexOf('<');
        var dot = openAngle >= 0 ? simple.LastIndexOf('.', openAngle) : simple.LastIndexOf('.');
        if (dot >= 0)
        {
            simple = simple[(dot + 1)..];
        }

        var marker = simple.IndexOf("g__", StringComparison.Ordinal);
        if (marker < 0)
        {
            return null;
        }

        var hasRawPrefix = marker > 1 && simple[0] == '<' && simple[marker - 1] == '>';
        var hasWashedPrefix = marker > 1
            && simple[0] == '_'
            && simple[marker - 1] == '_'
            && (simple.StartsWith("__", StringComparison.Ordinal)
                || simple.AsSpan(1, marker - 2).IndexOf('_') < 0);
        if (!hasRawPrefix && !hasWashedPrefix)
        {
            return null;
        }

        var rest = simple[(marker + 3)..];
        var pipe = rest.IndexOf('|');
        string name;
        if (pipe >= 0)
        {
            // 原始元数据名 `<Outer>g__on_click|0_0`：`'|'` 之前就是完整的用户局部函数名。
            name = rest[..pipe];
        }
        else if (hasRawPrefix)
        {
            name = StripRoslynLocalFunctionSuffix(rest, out _, requireBoth: false);
        }
        else
        {
            // 规范化后的符号名（如 `_StartSpinning_g__HandleSpin_11_0` / `_Bind_g__on_click_0_0` / `__Run_g__Helper_0_0`）中 `|` 已替换成 `_`：
            // 要求前缀合法且末尾确实带双段 `_\d+_\d+` Roslyn 后缀，避免误认普通用户方法。
            name = StripRoslynLocalFunctionSuffix(rest, out var strippedSuffix, requireBoth: true);
            if (!strippedSuffix)
            {
                return null;
            }
        }

        return name.Length > 0 && (char.IsLetter(name[0]) || name[0] == '_') ? name : null;

        static string StripRoslynLocalFunctionSuffix(string value, out bool stripped, bool requireBoth)
        {
            stripped = false;
            var end = value.Length;
            if (TryStripTrailingUnderscoreDigits(value, ref end))
            {
                var strippedSecond = TryStripTrailingUnderscoreDigits(value, ref end);
                if (!requireBoth || strippedSecond)
                {
                    stripped = true;
                    return value[..end];
                }

                return value;
            }

            return value[..end];

            static bool TryStripTrailingUnderscoreDigits(string s, ref int end)
            {
                var i = end - 1;
                while (i >= 0 && char.IsDigit(s[i]))
                {
                    i--;
                }

                if (i < end - 1 && i > 0 && s[i] == '_')
                {
                    end = i;
                    return true;
                }

                return false;
            }
        }
    }

    private static SemanticExpression.Call LocalFunctionCall(SemanticExpression.Call call, string name) =>
        new(
            null,
            name,
            null,
            call.Arguments,
            CallDispatch.LocalFunction,
            call.Type,
            call.Evidence,
            call.ParameterTypes)
        {
            UsageInstance = call.UsageInstance ?? (call.Method is { IsConstructed: true } constructed ? constructed : null)
        };

    private static bool TryBuildLocalFunction(
        SemanticExpression.Call call,
        string name,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        HashSet<int> displayLocals,
        out SemanticExpression.Lambda body,
        out TypeConstraint returnType,
        StructClosure? structClosure = null)
    {
        body = default!;
        returnType = new TypeConstraint.Unknown(call.Evidence);
        var key = call.Method!.Value;
        var usage = MethodUsage(key);
        if (closures.ResolveClosure(usage, enclosing) is not { } closure)
        {
            TraceClosure($"局部函数体解析失败 {usage}");
            return false;
        }

        Dictionary<string, SemanticExpression> fields;
        var displayId = -1;
        var thisIsEnclosing = false;
        if (call.Receiver is null
            || IsEnclosingThis(call.Receiver, assignments, enclosingLocals)
            || IsHoistedEnclosingThis(call.Receiver, assignments))
        {
            fields = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            thisIsEnclosing = call.Receiver is not null;
        }
        else if (TryDisplayLocal(call.Receiver, assignments, out displayId))
        {
            if (WritesCaptureOfUnscalarized(displayId, closure))
            {
                return false;
            }

            fields = new Dictionary<string, SemanticExpression>(
                captures.GetValueOrDefault(displayId) ?? new Dictionary<string, SemanticExpression>(StringComparer.Ordinal),
                StringComparer.Ordinal);
        }
        else
        {
            TraceClosure($"局部函数接收者不是显示类实例也不是外层 this：{call.Receiver}");
            return false;
        }

        // 体里的递归调用 `this.<M>g__Name|k_0(…)` 与自引用委托 `new Action(this, <M>g__Name|k_0)`
        // （例如局部函数体里 `event -= OnFontChanged` 退订自己）先改成局部函数引用，
        // 否则显示类 this 留在体里会否决折叠。
        var closureAssignments = SingleAssignments(closure);
        closure = SemanticExpressionMap.Map(closure, expression =>
        {
            if (expression is SemanticExpression.Call { Method: { } inner } recursive
                && inner.Name == key.Name
                && (recursive.Receiver is null || IsThis(recursive.Receiver)))
            {
                return LocalFunctionCall(recursive, name);
            }

            if (expression is SemanticExpression.NewObject { Arguments.Length: >= 2 } delegateCtor
                && DelegateTypes.IsDelegate(delegateCtor.ObjectType)
                && (delegateCtor.Arguments[0] is SemanticExpression.Parameter { Index: -1 }
                    || IsThis(delegateCtor.Arguments[0]))
                && TryUsageName(delegateCtor.Arguments[1], closureAssignments, out var selfUsage)
                && selfUsage.Contains(key.Name, StringComparison.Ordinal))
            {
                var forwardOffset = NextLambdaParameterBase();
                var forwarded = closure.Parameters
                    .Where(parameter => parameter.Index >= 0)
                    .Select(parameter => parameter with { Index = parameter.Index + forwardOffset, Evidence = delegateCtor.Evidence })
                    .ToImmutableArray();
                var selfCall = LocalFunctionCall(
                    new SemanticExpression.Call(
                        closure.Method,
                        closure.Method.Name,
                        null,
                        [.. forwarded],
                        CallDispatch.Direct,
                        closure.ReturnType,
                        delegateCtor.Evidence),
                    name);
                SemanticStatement forwardStmt = IsVoidReturn(closure.ReturnType)
                    ? new SemanticStatement.Expression(selfCall, delegateCtor.Evidence)
                    : new SemanticStatement.Return(selfCall, delegateCtor.Evidence);
                return new SemanticExpression.Lambda(
                    delegateCtor.ObjectType,
                    forwarded,
                    [forwardStmt],
                    delegateCtor.Type,
                    delegateCtor.Evidence);
            }

            return expression;
        });
        // 委托目标就是外层 this 时，体里的 this.X 就是外层对象的字段，不是按名字配回来的捕获（字段 _sp 不是外层的栈指针局部 sp）。
        if (!thisIsEnclosing)
        {
            FillMissingCaptures(fields, enclosingValues, closure);
        }

        if (!TryBuildLambda(default, closure, fields, captures, new TypeConstraint.Unknown(call.Evidence), call.Evidence, out body, thisIsEnclosing))
        {
            TraceClosure($"局部函数体折叠失败：{closure.Method}");
            return false;
        }

        // 局部函数没有委托类型；返回类型来自闭包方法签名（iterator 是 IEnumerator，不是 MoveNext 的 bool）。
        var arity = Math.Max(key.GenericArity, closure.Method.GenericArity);
        var typeParameters = arity > 0 ? CollectLocalFunctionTypeParameters(body, closure.ReturnType, arity) : default;
        body = body with { DelegateType = null, TypeParameters = typeParameters };
        returnType = closure.ReturnType;
        if (structClosure is not null && !TryScalarizeStructParameter(body, structClosure, out body))
        {
            return false;
        }

        if (displayId >= 0)
        {
            displayLocals.Add(displayId);
            AddNestedDisplayLocals(displayId, captures, displayLocals);
        }

        return true;
    }

    /// <summary>收集泛型局部函数签名/体里用到的开放类型形参名（如 <c>T</c>），不足 <paramref name="arity"/> 时补齐默认名。</summary>
    private static ImmutableArray<string> CollectLocalFunctionTypeParameters(
        SemanticExpression.Lambda body,
        TypeConstraint returnType,
        int arity)
    {
        var names = new List<string>(arity);
        void ScanKey(TypeKey key)
        {
            if (string.IsNullOrEmpty(key.Assembly)
                && string.IsNullOrEmpty(key.Namespace)
                && key.Arguments.IsDefaultOrEmpty
                && key.Name.Length > 0
                && !key.Name.Contains('.', StringComparison.Ordinal)
                && !string.Equals(key.Name, "__Il2CppFullySharedGenericType", StringComparison.Ordinal)
                && !names.Contains(key.Name, StringComparer.Ordinal))
            {
                names.Add(key.Name);
            }

            foreach (var arg in key.Arguments)
            {
                ScanKey(arg);
            }
        }

        void ScanConstraint(TypeConstraint type)
        {
            switch (type)
            {
                case TypeConstraint.ManagedReference { Type: { } r }:
                    ScanKey(r);
                    break;
                case TypeConstraint.ManagedValue { Type: var v }:
                    ScanKey(v);
                    break;
                case TypeConstraint.ManagedByRef { Type: { } b }:
                    ScanKey(b);
                    break;
            }
        }

        foreach (var param in body.Parameters)
        {
            ScanConstraint(param.Type);
        }

        ScanConstraint(returnType);
        foreach (var stmt in body.BodyStatements)
        {
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                ScanConstraint(expr.Type);
                if (expr is SemanticExpression.Call { Method: { } m })
                {
                    foreach (var arg in m.Arguments)
                    {
                        ScanKey(arg);
                    }
                }
            }
        }

        while (names.Count < arity)
        {
            var candidate = names.Count == 0 && arity == 1 ? "T" : $"T{names.Count + 1}";
            if (!names.Contains(candidate, StringComparer.Ordinal))
            {
                names.Add(candidate);
            }
            else
            {
                names.Add($"TArg{names.Count + 1}");
            }
        }

        return [.. names.Take(arity)];
    }

    private static SemanticMethod SpliceClosureMethodTails(SemanticMethod method)
    {
        // 跳转表的目标不在语句后继里。拆尾后再丢掉原块，会把表里仍指向它的路径拆没。
        if (method.Blocks.Any(block =>
                block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        var handlers = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var handler in block.ExceptionSuccessors)
                {
                    handlers.Add(handler);
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                if (!list.Contains(block.Id))
                {
                    list.Add(block.Id);
                }
            }
        }

        var closureLocals = ClosureMethodLocals(method);
        if (closureLocals.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var consumed = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            // 委托构造和 OnComplete 经常被拆成「构造; goto; 调用; return」，
            // 中间还夹着只做直落的块。整条链只有这一个入口、最后 return，才按前驱复制。
            // 整条尾巴（至多 16 句）按前驱复制，前驱多了膨胀得快，只给 8 个以内；开头那几句（至多 4 句）各路本来就各建
            // 一个委托（LeanTween.followDamp 的 switch 十个 case 各一个 lambda），复制回去就是源码的形状，只防失控。
            if (consumed.Contains(block.Id)
                || !predecessors.TryGetValue(block.Id, out var incoming)
                || incoming.Count is < 2 or > 64)
            {
                continue;
            }

            if (incoming.Count > 8 || !TryCollectClosureTail(
                    block,
                    blocks,
                    predecessors,
                    handlers,
                    closureLocals,
                    out var chain,
                    out var used))
            {
                if (TrySpliceClosureMethodHead(block, incoming, blocks, predecessors, handlers, closureLocals, rewritten))
                {
                    TraceClosure($"汇合块 B{block.Id} 开头的委托构造挪回各前驱");
                }

                continue;
            }

            var resolved = new Dictionary<int, Dictionary<int, SemanticExpression>>();
            var failed = false;
            foreach (var predecessorId in incoming)
            {
                if (!blocks.TryGetValue(predecessorId, out var predecessor)
                    || !EndsWithOnlyBranch(predecessor, block.Id))
                {
                    failed = true;
                    break;
                }

                var defs = new Dictionary<int, SemanticExpression>();
                foreach (var localId in used)
                {
                    if (!TryReachingClosureMethod(
                            predecessor,
                            localId,
                            blocks,
                            predecessors,
                            handlers,
                            [],
                            out var methodPointer))
                    {
                        failed = true;
                        break;
                    }

                    defs[localId] = methodPointer;
                }

                if (failed)
                {
                    break;
                }

                resolved[predecessorId] = defs;
            }

            if (failed || resolved.Count != incoming.Count || !ClosureMethodsDiffer(resolved, used))
            {
                continue;
            }

            foreach (var (predecessorId, defs) in resolved)
            {
                var predecessor = rewritten.GetValueOrDefault(predecessorId, blocks[predecessorId]);
                var statements = predecessor.Statements.ToBuilder();
                statements.RemoveAt(statements.Count - 1);
                foreach (var localId in used)
                {
                    if (LastAssignIsUnused(statements, localId))
                    {
                        RemoveLastAssign(statements, localId);
                    }
                }

                var chainIds = chain.Select(part => part.Id).ToHashSet();
                foreach (var part in chain)
                {
                    foreach (var statement in part.Statements)
                    {
                        if (statement is SemanticStatement.Branch branch && chainIds.Contains(branch.TargetBlock))
                        {
                            continue;
                        }

                        statements.Add(SubstituteLocals(statement, defs));
                    }
                }

                rewritten[predecessorId] = new SemanticBlock(
                    predecessor.Id,
                    statements.ToImmutable(),
                    predecessor.ExceptionSuccessors);
            }

            foreach (var part in chain)
            {
                consumed.Add(part.Id);
            }

            TraceClosure($"拆开闭包方法汇合尾 B{block.Id}");
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 局部的每一次赋值都是同一个 <c>b__</c>。单赋值表会丢掉它，但用法上就是这一个方法。
    /// </summary>
    private static Dictionary<int, SemanticExpression> WithIdenticalClosureMethods(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> assignments)
    {
        var values = new Dictionary<int, SemanticExpression>();
        var rejected = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                })
            {
                continue;
            }

            if (!IsClosureMethodValue(value)
                || (values.TryGetValue(local.Id, out var existing) && !SameClosureMethod(existing, value)))
            {
                rejected.Add(local.Id);
                continue;
            }

            values[local.Id] = value;
        }

        foreach (var (id, value) in values)
        {
            if (!rejected.Contains(id))
            {
                assignments[id] = value;
            }
        }

        return assignments;
    }

    private static HashSet<int> ClosureMethodLocals(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var rejected = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                })
            {
                continue;
            }

            if (!IsClosureMethodValue(value))
            {
                rejected.Add(local.Id);
                continue;
            }

            counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
        }

        return counts
            .Where(entry => entry.Value >= 2 && !rejected.Contains(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
    }

    private static bool IsClosureMethodValue(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic intrinsic
        && intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
        && IsClosureMethodUsage(intrinsic.Name);

    private static bool SameClosureMethod(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.RuntimeIntrinsic leftIntrinsic
        && right is SemanticExpression.RuntimeIntrinsic rightIntrinsic
        && string.Equals(leftIntrinsic.Name, rightIntrinsic.Name, StringComparison.Ordinal);

    private static HashSet<int> ClosureLocalsUsed(SemanticBlock block, HashSet<int> closureLocals)
    {
        var used = new HashSet<int>();
        foreach (var statement in block.Statements)
        {
            SemanticExpressionMap.Map(statement, expression =>
            {
                if (expression is SemanticExpression.Local local && closureLocals.Contains(local.Id))
                {
                    used.Add(local.Id);
                }

                return expression;
            });
        }

        return used;
    }

    private static bool AssignsAny(SemanticBlock block, HashSet<int> locals) =>
        block.Statements.Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
            && locals.Contains(local.Id));

    private static bool TryCollectClosureTail(
        SemanticBlock start,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> handlers,
        HashSet<int> closureLocals,
        out List<SemanticBlock> chain,
        out HashSet<int> used)
    {
        chain = [];
        used = [];
        var current = start;
        var seen = new HashSet<int>();
        var count = 0;
        while (true)
        {
            if (!seen.Add(current.Id)
                || handlers.Contains(current.Id)
                || !current.ExceptionSuccessors.IsDefaultOrEmpty
                || current.Statements.Length == 0)
            {
                return false;
            }

            for (var index = 0; index < current.Statements.Length - 1; index++)
            {
                if (current.Statements[index]
                    is SemanticStatement.Branch
                    or SemanticStatement.ConditionalBranch
                    or SemanticStatement.IndirectBranch)
                {
                    return false;
                }
            }

            if (current.Statements[^1]
                is SemanticStatement.ConditionalBranch
                or SemanticStatement.IndirectBranch)
            {
                return false;
            }

            count += current.Statements.Length;
            if (count > 16)
            {
                return false;
            }

            chain.Add(current);
            used.UnionWith(ClosureLocalsUsed(current, closureLocals));
            if (current.Statements[^1] is SemanticStatement.Return)
            {
                var captured = used;
                return captured.Count > 0 && !chain.Any(part => AssignsAny(part, captured));
            }

            if (current.Statements[^1] is not SemanticStatement.Branch branch
                || SemanticReachability.StatementSuccessors(current).Distinct().Count() != 1
                || !blocks.TryGetValue(branch.TargetBlock, out var next)
                || !predecessors.TryGetValue(next.Id, out var nextPredecessors)
                || nextPredecessors.Count != 1
                || nextPredecessors[0] != current.Id)
            {
                return false;
            }

            current = next;
        }
    }

    /// <summary>
    /// 尾巴不止到 return、整条复制不了时（AppHarbrSdkCallbacks.ForwardEvent：switch 的四个分支各 new 一个显示类、各取一个 b__，
    /// 经 φ 拷贝块汇进同一块做一次 <c>new Action(φ 显示类, *φ 方法)</c>，再交给各分支共用的出口），只把汇合块开头
    /// 到第一句用 φ 方法指针为止的几句挪到每个前驱末尾（跳转之前），方法指针换成那条路上的 b__。
    /// 前驱都只通向汇合块：这几句在每条路上照样执行一次、次序不变，之后各路各 new 各的委托。
    /// </summary>
    private static bool TrySpliceClosureMethodHead(
        SemanticBlock block,
        List<int> incoming,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> handlers,
        HashSet<int> closureLocals,
        Dictionary<int, SemanticBlock> rewritten)
    {
        if (handlers.Contains(block.Id) || rewritten.ContainsKey(block.Id))
        {
            return false;
        }

        // 汇合块常被拆成几段直落（`name = Concat(…); goto K` / `K: d = new Func(φ 目标, φ 方法)`，AdsDebugScreen.ShowAudioAdInfo）：只有这一个入口的后继接着看，当成一段。
        var chain = new List<SemanticBlock> { block };
        while (chain[^1].Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var next }
            && chain.Count < 4
            && !handlers.Contains(next)
            && predecessors.GetValueOrDefault(next) is [_]
            && blocks.TryGetValue(next, out var following)
            && !rewritten.ContainsKey(next)
            && chain.All(part => part.Id != next))
        {
            chain.Add(following);
        }

        var flat = chain
            .SelectMany(part => part.Statements.Where(statement => statement is not SemanticStatement.Branch))
            .ToImmutableArray();

        // 开头这几句：只有赋值 / 表达式，不含 lambda，不改写 φ 方法指针，最多 4 句，最后一句用到它。
        var head = -1;
        HashSet<int> used = [];
        for (var index = 0; index < Math.Min(4, flat.Length); index++)
        {
            var statement = flat[index];
            if (statement is not (SemanticStatement.Assign or SemanticStatement.Expression)
                || SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Lambda)
                || statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && closureLocals.Contains(target.Id))
            {
                return false;
            }

            used = ClosureLocalsUsed(new SemanticBlock(block.Id, [statement]), closureLocals);
            if (used.Count > 0)
            {
                head = index;
                break;
            }
        }

        if (head < 0)
        {
            return false;
        }

        var resolved = new Dictionary<int, Dictionary<int, SemanticExpression>>();
        foreach (var predecessorId in incoming)
        {
            if (!blocks.TryGetValue(predecessorId, out var predecessor)
                || rewritten.ContainsKey(predecessorId)
                || !EndsWithOnlyBranch(predecessor, block.Id))
            {
                return false;
            }

            var defs = new Dictionary<int, SemanticExpression>();
            foreach (var localId in used)
            {
                if (!TryReachingClosureMethod(predecessor, localId, blocks, predecessors, handlers, [], out var methodPointer))
                {
                    return false;
                }

                defs[localId] = methodPointer;
            }

            resolved[predecessorId] = defs;
        }

        if (!ClosureMethodsDiffer(resolved, used))
        {
            return false;
        }

        var moved = flat.Take(head + 1).ToImmutableArray();
        // 委托的 target 往往也是 φ：前驱是 φ 拷贝块 `x20 = 显示类_k; goto 汇合`。前驱里最后一次给它的是另一个局部的拷贝、
        // 之后那个局部没再变时，挪过去的句子直接用那个局部（显示类的分配局部），捕获才查得到它的字段写。
        var read = moved
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(id => !used.Contains(id))
            .ToHashSet();
        foreach (var (predecessorId, defs) in resolved)
        {
            var statements = blocks[predecessorId].Statements;
            foreach (var id in read)
            {
                for (var index = statements.Length - 2; index >= 0; index--)
                {
                    if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value }
                        || assigned != id)
                    {
                        continue;
                    }

                    if (value is SemanticExpression.Local source
                        && !statements.Skip(index + 1).Any(later =>
                            later is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == source.Id))
                    {
                        defs[id] = source;
                    }

                    break;
                }
            }
        }
        foreach (var (predecessorId, defs) in resolved)
        {
            var predecessor = blocks[predecessorId];
            rewritten[predecessorId] = predecessor with
            {
                Statements = predecessor.Statements.InsertRange(
                    predecessor.Statements.Length - 1,
                    moved.Select(statement => SubstituteLocals(statement, defs)))
            };
        }

        var remaining = head + 1;
        foreach (var part in chain)
        {
            var taken = Math.Min(remaining, part.Statements.Count(statement => statement is not SemanticStatement.Branch));
            rewritten[part.Id] = part with { Statements = part.Statements.RemoveRange(0, taken) };
            remaining -= taken;
        }

        // 代换之后没人再读的 φ 拷贝（`x20 = 显示类_k`）删掉：留着它，标量替换会把显示类当成「被当成值使用」而放弃。
        foreach (var id in read)
        {
            var stillRead = blocks.Keys.Any(blockId => rewritten.GetValueOrDefault(blockId, blocks[blockId]).Statements.Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    ? ReferencesLocal(value, id)
                    : ReferencesLocal(statement, id)));
            if (stillRead)
            {
                continue;
            }

            foreach (var predecessorId in resolved.Keys)
            {
                var predecessor = rewritten[predecessorId];
                rewritten[predecessorId] = predecessor with
                {
                    Statements = [.. predecessor.Statements.Where(statement =>
                        statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } || assigned != id)]
                };
            }
        }

        return true;
    }

    private static bool EndsWithOnlyBranch(SemanticBlock block, int target)
    {
        if (block.Statements.Length == 0
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || branch.TargetBlock != target)
        {
            return false;
        }

        return SemanticReachability.StatementSuccessors(block).Distinct().Count() == 1;
    }

    private static bool TryReachingClosureMethod(
        SemanticBlock block,
        int localId,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> handlers,
        HashSet<int> visited,
        out SemanticExpression method)
    {
        method = null!;
        if (!visited.Add(block.Id) || handlers.Contains(block.Id))
        {
            return false;
        }

        var wanted = localId;
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
                || local.Id != wanted)
            {
                continue;
            }

            if (IsClosureMethodValue(value))
            {
                method = value;
                return true;
            }

            if (value is SemanticExpression.Local source)
            {
                wanted = source.Id;
                continue;
            }

            return false;
        }

        if (predecessors.TryGetValue(block.Id, out var incoming)
            && incoming.Count == 1
            && blocks.TryGetValue(incoming[0], out var previous))
        {
            return TryReachingClosureMethod(
                previous,
                wanted,
                blocks,
                predecessors,
                handlers,
                visited,
                out method);
        }

        return false;
    }

    private static bool ClosureMethodsDiffer(
        Dictionary<int, Dictionary<int, SemanticExpression>> resolved,
        HashSet<int> used)
    {
        foreach (var localId in used)
        {
            string? name = null;
            foreach (var defs in resolved.Values)
            {
                if (defs[localId] is not SemanticExpression.RuntimeIntrinsic intrinsic)
                {
                    return false;
                }

                if (name is null)
                {
                    name = intrinsic.Name;
                    continue;
                }

                if (!string.Equals(name, intrinsic.Name, StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool LastAssignIsUnused(
        ImmutableArray<SemanticStatement>.Builder statements,
        int localId)
    {
        var seenAssign = false;
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            var statement = statements[index];
            if (!seenAssign
                && statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
                && local.Id == localId)
            {
                seenAssign = true;
                if (ReferencesLocal(value, localId))
                {
                    return false;
                }

                continue;
            }

            if (ReferencesLocal(statement, localId))
            {
                return false;
            }
        }

        return seenAssign;
    }

    private static void RemoveLastAssign(
        ImmutableArray<SemanticStatement>.Builder statements,
        int localId)
    {
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                && local.Id == localId)
            {
                statements.RemoveAt(index);
                return;
            }
        }
    }

    private static SemanticStatement SubstituteLocals(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> defs) =>
        SemanticExpressionMap.Map(statement, expression =>
            expression is SemanticExpression.Local local && defs.TryGetValue(local.Id, out var method)
                ? method
                : expression);

    private static bool ReferencesLocal(SemanticExpression expression, int localId)
    {
        var hit = false;
        SemanticExpressionMap.Map(expression, current =>
        {
            if (current is SemanticExpression.Local local && local.Id == localId)
            {
                hit = true;
            }

            return current;
        });
        return hit;
    }

    private static bool ReferencesLocal(SemanticStatement statement, int localId)
    {
        var hit = false;
        SemanticExpressionMap.Map(statement, current =>
        {
            if (current is SemanticExpression.Local local && local.Id == localId)
            {
                hit = true;
            }

            return current;
        });
        return hit;
    }

    private static void NoteReachingAssign(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign)
        {
            reaching[local.Id] = assign.Value;
        }
    }

    private static IReadOnlyDictionary<int, SemanticExpression> ReachingAssignments(
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (reaching.Count == 0)
        {
            return assignments;
        }

        var scoped = new Dictionary<int, SemanticExpression>(assignments);
        foreach (var (id, value) in reaching)
        {
            scoped[id] = value;
        }

        return scoped;
    }

    private static bool TryRewriteStatement(
        SemanticStatement statement,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        IReadOnlySet<int> outerLocals,
        out SemanticStatement rewritten,
        out int displayId)
    {
        rewritten = statement;
        displayId = -1;
        switch (statement)
        {
            case SemanticStatement.Assign assign:
            {
                var changed = false;
                var nextTarget = assign.Target;
                if (TryRewriteExpression(
                    assign.Target,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var rewrittenTarget,
                    out var targetDisplayId))
                {
                    nextTarget = rewrittenTarget;
                    if (targetDisplayId >= 0)
                    {
                        displayId = targetDisplayId;
                    }

                    changed = true;
                }

                var nextValue = assign.Value;
                if (TryRewriteExpression(
                    assign.Value,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var rewrittenValue,
                    out var valueDisplayId))
                {
                    nextValue = rewrittenValue;
                    if (valueDisplayId >= 0)
                    {
                        displayId = valueDisplayId;
                    }

                    changed = true;
                }

                if (!changed)
                {
                    return false;
                }

                rewritten = assign with { Target = nextTarget, Value = nextValue };
                return true;
            }
            case SemanticStatement.Expression exprStmt:
            {
                if (!TryRewriteExpression(
                    exprStmt.Value,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var nextValue,
                    out displayId))
                {
                    return false;
                }

                rewritten = exprStmt with { Value = nextValue };
                return true;
            }
            case SemanticStatement.Return { Value: { } returnedValue } returned:
            {
                if (!TryRewriteExpression(
                    returnedValue,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var nextValue,
                    out displayId))
                {
                    return false;
                }

                rewritten = returned with { Value = nextValue };
                return true;
            }
            case SemanticStatement.Throw thrown:
            {
                if (!TryRewriteExpression(
                    thrown.Value,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var nextValue,
                    out displayId))
                {
                    return false;
                }

                rewritten = thrown with { Value = nextValue };
                return true;
            }
            case SemanticStatement.ConditionalBranch branch:
            {
                if (!TryRewriteExpression(
                    branch.Condition,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var nextCondition,
                    out displayId))
                {
                    return false;
                }

                rewritten = branch with { Condition = nextCondition };
                return true;
            }
            case SemanticStatement.IndirectBranch indirect:
            {
                if (!TryRewriteExpression(
                    indirect.Target,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var nextTarget,
                    out displayId))
                {
                    return false;
                }

                rewritten = indirect with { Target = nextTarget };
                return true;
            }
            case SemanticStatement.StoreIntrinsic store:
            {
                var args = store.Arguments.ToBuilder();
                var changed = false;
                for (var index = 0; index < args.Count; index++)
                {
                    if (TryRewriteExpression(
                        args[index],
                        enclosing,
                        assignments,
                        enclosingLocals,
                        enclosingValues,
                        captures,
                        closures,
                        outerLocals,
                        out var nextArg,
                        out var nestedId))
                    {
                        args[index] = nextArg;
                        if (nestedId >= 0)
                        {
                            displayId = nestedId;
                        }

                        changed = true;
                    }
                }

                if (!changed)
                {
                    return false;
                }

                rewritten = store with { Arguments = args.ToImmutable() };
                return true;
            }
            default:
                return false;
        }
    }

    private static bool TryRewriteExpression(
        SemanticExpression expression,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        IReadOnlySet<int> outerLocals,
        out SemanticExpression rewritten,
        out int displayId)
    {
        rewritten = expression;
        displayId = -1;

        bool RewriteAllItems(ImmutableArray<SemanticExpression> source, out ImmutableArray<SemanticExpression> updated, ref int outDisplayId)
        {
            updated = source;
            if (source.IsDefaultOrEmpty)
            {
                return false;
            }

            var builder = source.ToBuilder();
            var any = false;
            for (var index = 0; index < builder.Count; index++)
            {
                if (TryRewriteExpression(
                    builder[index],
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    outerLocals,
                    out var mapped,
                    out var nestedId))
                {
                    builder[index] = mapped;
                    if (nestedId >= 0)
                    {
                        outDisplayId = nestedId;
                    }

                    any = true;
                }
            }

            if (any)
            {
                updated = builder.ToImmutable();
            }

            return any;
        }

        switch (expression)
        {
            case SemanticExpression.Lambda existing:
            {
                // 早一趟建好的 lambda：递归改写其 Body 与 Graph 中的嵌套闭包，并在 Body 与 Graph 上执行无适配器规范化清理。
                var body = existing.Body;
                var bodyChanged = false;
                if (!body.IsDefaultOrEmpty)
                {
                    var builder = body.ToBuilder();
                    for (var index = 0; index < builder.Count; index++)
                    {
                        if (TryRewriteStatement(
                            builder[index],
                            enclosing,
                            assignments,
                            enclosingLocals,
                            enclosingValues,
                            captures,
                            closures,
                            outerLocals,
                            out var nextStmt,
                            out var nestedId))
                        {
                            builder[index] = nextStmt;
                            if (nestedId >= 0)
                            {
                                displayId = nestedId;
                            }

                            bodyChanged = true;
                        }
                    }

                    if (bodyChanged)
                    {
                        body = builder.ToImmutable();
                    }
                }

                var cleanedBody = CleanupLambdaBody(body, captures, shared: outerLocals);
                bodyChanged |= !cleanedBody.IsDefault && (existing.Body.IsDefault || cleanedBody.Length != existing.Body.Length || !cleanedBody.SequenceEqual(existing.Body));

                var graph = existing.Graph;
                var graphChanged = false;
                if (existing.Graph is { } existingGraph)
                {
                    var rebuilt = new SemanticMethod(existingGraph.Method, existingGraph.IsStatic, existingGraph.ReturnType, existingGraph.Parameters)
                    {
                        EntryBlockId = existingGraph.EntryBlockId
                    };
                    rebuilt.CopyMetadataFrom(existingGraph);
                    var localChanged = false;
                    foreach (var block in existingGraph.Blocks)
                    {
                        var stmts = block.Statements.ToBuilder();
                        var blockChanged = false;
                        for (var index = 0; index < stmts.Count; index++)
                        {
                            if (TryRewriteStatement(
                                stmts[index],
                                enclosing,
                                assignments,
                                enclosingLocals,
                                enclosingValues,
                                captures,
                                closures,
                                outerLocals,
                                out var nextStmt,
                                out var nestedId))
                            {
                                stmts[index] = nextStmt;
                                if (nestedId >= 0)
                                {
                                    displayId = nestedId;
                                }

                                blockChanged = true;
                                localChanged = true;
                            }
                        }

                        rebuilt.AddBlock(blockChanged
                            ? new SemanticBlock(block.Id, stmts.ToImmutable(), block.ExceptionSuccessors)
                            : block);
                    }

                    foreach (var diag in existingGraph.Diagnostics.Items)
                    {
                        rebuilt.Diagnostics.Add(diag);
                    }

                    var candidateGraph = localChanged ? rebuilt : existingGraph;
                    var cleanedGraph = CleanupLambdaGraph(candidateGraph, captures, fields: null, shared: outerLocals);
                    if (TryCollapseCleanedGraphToBody(cleanedGraph, captures, fields: null, outerLocals, out var collapsedFromGraph))
                    {
                        rewritten = existing with
                        {
                            Body = collapsedFromGraph,
                            Graph = null
                        };
                        return true;
                    }

                    if (localChanged || !ReferenceEquals(cleanedGraph, existingGraph))
                    {
                        graph = cleanedGraph;
                        graphChanged = true;
                    }
                }

                if (bodyChanged || graphChanged)
                {
                    rewritten = existing with
                    {
                        Body = bodyChanged ? cleanedBody : existing.Body,
                        Graph = graph
                    };
                    return true;
                }

                return false;
            }
            case SemanticExpression.NewObject creation:
            {
                var recovered = RecoverLostSingletonTarget(creation.Arguments, assignments);
                if (TryLambda(
                    creation.ObjectType,
                    recovered,
                    creation.Type,
                    creation.Evidence,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    out var lambda,
                    out displayId))
                {
                    rewritten = lambda;
                    return true;
                }

                var argsChanged = RewriteAllItems(recovered, out var nextArgs, ref displayId);
                if (recovered != creation.Arguments || argsChanged)
                {
                    rewritten = creation with { Arguments = nextArgs };
                    return true;
                }

                return false;
            }
            case SemanticExpression.Call call
                when TryDelegateCallLambda(
                    call,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    out var fromCall,
                    out displayId):
                rewritten = fromCall;
                return true;
            case SemanticExpression.Call call:
            {
                var changed = false;
                if (call.Receiver is { } receiver
                    && TryRewriteExpression(
                        receiver,
                        enclosing,
                        assignments,
                        enclosingLocals,
                        enclosingValues,
                        captures,
                        closures,
                        outerLocals,
                        out var nextReceiver,
                        out displayId))
                {
                    call = call with { Receiver = nextReceiver };
                    changed = true;
                }

                if (RewriteAllItems(call.Arguments, out var nextArgs, ref displayId))
                {
                    call = call with { Arguments = nextArgs };
                    changed = true;
                }

                if (call.StructureReturn is { } sret
                    && TryRewriteExpression(sret, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextSret, out var sretId))
                {
                    if (sretId >= 0) displayId = sretId;
                    call = call with { StructureReturn = nextSret };
                    changed = true;
                }

                if (call.HiddenMethodInfo is { } hidden
                    && TryRewriteExpression(hidden, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextHidden, out var hiddenId))
                {
                    if (hiddenId >= 0) displayId = hiddenId;
                    call = call with { HiddenMethodInfo = nextHidden };
                    changed = true;
                }

                if (!changed)
                {
                    return false;
                }

                rewritten = call;
                return true;
            }
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect"
                } intrinsic
                when TryDelegateIntrinsicLambda(
                    intrinsic,
                    enclosing,
                    assignments,
                    enclosingLocals,
                    enclosingValues,
                    captures,
                    closures,
                    out var fromIntrinsic,
                    out displayId):
                rewritten = fromIntrinsic;
                return true;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var replaced = RewriteAllItems(intrinsic.Arguments, out var nextArgs, ref displayId);
                var nextSret = intrinsic.StructureReturn;
                if (intrinsic.StructureReturn is { } sret
                    && TryRewriteExpression(sret, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var mappedSret, out var sretId))
                {
                    if (sretId >= 0) displayId = sretId;
                    nextSret = mappedSret;
                    replaced = true;
                }

                var floatsChanged = RewriteAllItems(intrinsic.FloatRegisters, out var nextFloats, ref displayId);
                replaced |= floatsChanged;
                if (!replaced)
                {
                    return false;
                }

                rewritten = intrinsic with { Arguments = nextArgs, StructureReturn = nextSret, FloatRegisters = nextFloats };
                return true;
            }
            case SemanticExpression.Binary binary:
            {
                var changed = false;
                var left = binary.Left;
                if (TryRewriteExpression(left, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextLeft, out var leftId))
                {
                    left = nextLeft;
                    if (leftId >= 0) displayId = leftId;
                    changed = true;
                }

                var right = binary.Right;
                if (TryRewriteExpression(right, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextRight, out var rightId))
                {
                    right = nextRight;
                    if (rightId >= 0) displayId = rightId;
                    changed = true;
                }

                if (!changed) return false;
                rewritten = binary with { Left = left, Right = right };
                return true;
            }
            case SemanticExpression.Unary unary:
            {
                if (!TryRewriteExpression(unary.Operand, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextOp, out displayId))
                {
                    return false;
                }

                rewritten = unary with { Operand = nextOp };
                return true;
            }
            case SemanticExpression.Field field:
            {
                if (field.Receiver is not { } rec
                    || !TryRewriteExpression(rec, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextRec, out displayId))
                {
                    return false;
                }

                rewritten = field with { Receiver = nextRec };
                return true;
            }
            case SemanticExpression.ArrayElement element:
            {
                var changed = false;
                var arr = element.Array;
                if (TryRewriteExpression(arr, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextArr, out var arrId))
                {
                    arr = nextArr;
                    if (arrId >= 0) displayId = arrId;
                    changed = true;
                }

                var idx = element.Index;
                if (TryRewriteExpression(idx, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextIdx, out var idxId))
                {
                    idx = nextIdx;
                    if (idxId >= 0) displayId = idxId;
                    changed = true;
                }

                var sec = element.Second;
                if (sec is not null && TryRewriteExpression(sec, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextSec, out var secId))
                {
                    sec = nextSec;
                    if (secId >= 0) displayId = secId;
                    changed = true;
                }

                changed |= RewriteAllItems(element.ExtraIndices, out var nextExtra, ref displayId);
                if (!changed) return false;
                rewritten = element with { Array = arr, Index = idx, Second = sec, ExtraIndices = nextExtra };
                return true;
            }
            case SemanticExpression.NewArray array:
            {
                var changed = false;
                var len = array.Length;
                if (TryRewriteExpression(len, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextLen, out var lenId))
                {
                    len = nextLen;
                    if (lenId >= 0) displayId = lenId;
                    changed = true;
                }

                changed |= RewriteAllItems(array.ExtraLengths, out var nextExtra, ref displayId);
                changed |= RewriteAllItems(array.Elements, out var nextElems, ref displayId);
                if (!changed) return false;
                rewritten = array with { Length = len, ExtraLengths = nextExtra, Elements = nextElems };
                return true;
            }
            case SemanticExpression.Await awaited:
            {
                if (!TryRewriteExpression(awaited.Expression, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextInner, out displayId))
                {
                    return false;
                }

                rewritten = awaited with { Expression = nextInner };
                return true;
            }
            case SemanticExpression.StackAlloc stackAlloc:
            {
                if (!TryRewriteExpression(stackAlloc.Count, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextCount, out displayId))
                {
                    return false;
                }

                rewritten = stackAlloc with { Count = nextCount };
                return true;
            }
            case SemanticExpression.Dereference deref:
            {
                if (!TryRewriteExpression(deref.Pointer, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextPtr, out displayId))
                {
                    return false;
                }

                rewritten = deref with { Pointer = nextPtr };
                return true;
            }
            case SemanticExpression.AddressOf addressOf:
            {
                if (!TryRewriteExpression(addressOf.Target, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, outerLocals, out var nextTgt, out displayId))
                {
                    return false;
                }

                rewritten = addressOf with { Target = nextTgt };
                return true;
            }
            default:
                return false;
        }
    }

    private static bool TryLambda(
        TypeKey objectType,
        ImmutableArray<SemanticExpression> arguments,
        TypeConstraint type,
        EvidenceSet evidence,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        out SemanticExpression.Lambda lambda,
        out int displayId)
    {
        lambda = default!;
        displayId = -1;
        // 局部函数当委托传（`Show(HandleBusted)`）时委托指向 g__ 方法：体照样是捕获代换后的闭包方法，写成等价的 lambda。
        if (arguments.Length < 2
            || !TryUsageName(arguments[1], assignments, out var usage)
            || (!IsClosureMethodUsage(usage) && LocalFunctionName(usage) is null))
        {
            TraceClosure($"委托实参不是闭包方法：{string.Join(" | ", arguments)}");
            return false;
        }

        if (closures.ResolveClosure(usage, enclosing) is not { } closure)
        {
            TraceClosure($"闭包体解析失败 {usage} enclosing={enclosing.Name}");
            return false;
        }

        // 局部函数当委托传：源码是方法组 `HandleSit`。写成转调它的 lambda（`() => HandleSit()`），体只在局部函数声明里出现一次；
        // 转调的那次调用随后由局部函数折叠改成 Name(args) 并补出声明。
        if (LocalFunctionName(closure.Method.Name) is not null
            && (TryDisplayLocal(arguments[0], assignments, out displayId)
                || IsEnclosingThis(arguments[0], assignments, enclosingLocals)
                || IsHoistedEnclosingThis(arguments[0], assignments)))
        {
            var forwardOffset = NextLambdaParameterBase();
            var forwarded = closure.Parameters
                .Where(parameter => parameter.Index >= 0)
                .Select(parameter => parameter with { Index = parameter.Index + forwardOffset, Evidence = evidence })
                .ToImmutableArray();
            var call = new SemanticExpression.Call(
                closure.Method,
                closure.Method.Name,
                arguments[0],
                [.. forwarded],
                CallDispatch.Direct,
                closure.ReturnType,
                evidence);
            SemanticStatement forward = IsVoidReturn(closure.ReturnType)
                ? new SemanticStatement.Expression(call, evidence)
                : new SemanticStatement.Return(call, evidence);
            lambda = new SemanticExpression.Lambda(objectType, forwarded, [forward], type, evidence);
            return true;
        }

        Dictionary<string, SemanticExpression> fields;
        var thisIsEnclosing = false;
        if (TryDisplayLocal(arguments[0], assignments, out displayId))
        {
            if (WritesCaptureOfUnscalarized(displayId, closure))
            {
                displayId = -1;
                return false;
            }

            fields = new Dictionary<string, SemanticExpression>(
                captures.GetValueOrDefault(displayId)
                    ?? new Dictionary<string, SemanticExpression>(StringComparer.Ordinal),
                StringComparer.Ordinal);
        }
        else if (IsCachedClosureTarget(arguments[0], assignments)
            || IsLostCachedSingletonTarget(arguments[0], usage, assignments)
            || IsInlinePackedDisplayClassTarget(arguments[0], closure)
            || IsEnclosingThis(arguments[0], assignments, enclosingLocals)
            || IsHoistedEnclosingThis(arguments[0], assignments))
        {
            displayId = -1;
            fields = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            thisIsEnclosing = !IsCachedClosureTarget(arguments[0], assignments)
                && !IsLostCachedSingletonTarget(arguments[0], usage, assignments)
                && !IsInlinePackedDisplayClassTarget(arguments[0], closure);
        }
        else
        {
            TraceClosure($"委托目标不是显示类实例也不是外层 this：{arguments[0]}");
            return false;
        }

        if (!thisIsEnclosing)
        {
            FillMissingCaptures(fields, enclosingValues, closure);
        }

        return TryBuildLambda(
            objectType,
            closure,
            fields,
            captures,
            type,
            evidence,
            out lambda,
            thisIsEnclosing);
    }

    private static bool IsVoidReturn(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } or TypeConstraint.Unknown;

    private static bool TryDelegateCallLambda(
        SemanticExpression.Call call,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        out SemanticExpression.Lambda lambda,
        out int displayId)
    {
        lambda = default!;
        displayId = -1;
        if ((call.Method?.Name == ".ctor" || call.DisplayName is ".ctor")
            && call.Receiver is { } receiver
            && DelegateTypeOf(receiver, assignments) is { } type
            && DelegateTypes.IsDelegate(type))
        {
            return TryLambda(
                type,
                RecoverLostSingletonTarget(call.Arguments, assignments),
                call.Type,
                call.Evidence,
                enclosing,
                assignments,
                enclosingLocals,
                enclosingValues,
                captures,
                closures,
                out lambda,
                out displayId);
        }

        if (call.Arguments.Length >= 2
            && TryUsageName(call.Arguments[^1], assignments, out var usage)
            && IsClosureMethodUsage(usage)
            && DelegateTypeOf(call.Receiver ?? call.Arguments[0], assignments) is { } allocated
            && DelegateTypes.IsDelegate(allocated))
        {
            var recovered = RecoverLostSingletonTarget(
                [call.Arguments[^2], call.Arguments[^1]],
                assignments);
            var target = recovered[0];
            return TryLambda(
                allocated,
                [target, recovered[1]],
                call.Type,
                call.Evidence,
                enclosing,
                assignments,
                enclosingLocals,
                enclosingValues,
                captures,
                closures,
                out lambda,
                out displayId);
        }

        return false;
    }

    private static bool TryDelegateIntrinsicLambda(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        out SemanticExpression.Lambda lambda,
        out int displayId)
    {
        lambda = default!;
        displayId = -1;
        var methodIndex = -1;
        string? usage = null;
        for (var index = intrinsic.Arguments.Length - 1; index >= 0; index--)
        {
            if (!TryUsageName(intrinsic.Arguments[index], assignments, out var name)
                || !IsClosureMethodUsage(name))
            {
                continue;
            }

            methodIndex = index;
            usage = name;
            break;
        }

        if (usage is null || methodIndex < 1)
        {
            return false;
        }

        var prefix = intrinsic.Arguments[..methodIndex];
        if (prefix.Length == 0
            || DelegateTypeOf(prefix[0], assignments) is not { } type)
        {
            return false;
        }

        var target = prefix.Length >= 2 ? prefix[1] : prefix[0];
        return TryLambda(
            type,
            RecoverLostSingletonTarget(
                [target, intrinsic.Arguments[methodIndex]],
                assignments),
            intrinsic.Type,
            intrinsic.Evidence,
            enclosing,
            assignments,
            enclosingLocals,
            enclosingValues,
            captures,
            closures,
            out lambda,
            out displayId);
    }

    /// <summary>
    /// 共享泛型闭包体还在走隐藏 <c>MethodInfo*</c> 时，折成 lambda 会丢掉形参、
    /// 露出 runtime.methodinfo。保持 <c>new UnityAction(&lt;&gt;c.&lt;&gt;9, b__)</c>。
    /// </summary>
    private static bool TryBuildLambda(
        TypeKey objectType,
        SemanticMethod closure,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        TypeConstraint type,
        EvidenceSet evidence,
        out SemanticExpression.Lambda lambda,
        bool thisIsEnclosing = false)
    {
        lambda = default!;
        var parameterOffset = NextLambdaParameterBase();
        var parameters = ClosureParameters(closure)
            .Select(parameter => parameter with { Index = parameter.Index + parameterOffset })
            .ToImmutableArray();
        // 先挪 lambda 自己的形参再代捕获：代进来的外层形参保持原号。
        closure = SemanticExpressionMap.Map(closure, expression => ReindexParameter(expression, parameterOffset));
        // 直线体清理之后仍留着自己的局部（局部函数几乎都有）就走块图：直线体由表达式发射器逐句发，
        // 不会给局部写声明，局部编号也没平移，会被外层当成自己的局部提到方法顶上。
        // 体里有异常边（try/catch/finally）时直线化会把落地点整个丢掉，也走块图，交给结构化按异常边恢复。
        if (closure.Blocks.Any(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            || !TrySubstituteCaptures(closure, fields, captures, out var body)
            || body.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local }
                || IsLocalFunctionDeclaration(statement, out _)))
        {
            return TryBuildGraphLambda(objectType, closure, parameters, fields, captures, type, evidence, thisIsEnclosing, out lambda);
        }

        // 委托目标就是外层 this 时，体里留下的 `this.X` 指的就是外层对象，不是没代换的显示类字段。
        if (UsesRuntimeMethodInfo(body) || UsesInvalidLValueTarget(body) || !thisIsEnclosing && UsesUnsubstitutedDisplayThis(body))
        {
            TraceClosure($"直线体仍有 MethodInfo({UsesRuntimeMethodInfo(body)}) / 未代换的显示类 this：{closure.Method}，捕获 [{string.Join(", ", fields.Keys)}]");
            if (s_traceClosure)
            {
                foreach (var statement in body)
                {
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.Parameter { Index: -1, Type: var parameterType } && IsDisplayClassInstanceType(parameterType)
                            || expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 }, Key.DeclaringType.Name: { } owner } && IsDisplayClassInstanceName(owner))
                        {
                            Console.Error.WriteLine("[closure]   残留：" + SemanticDump.Expression(expression) + "  于  " + SemanticDump.Statement(statement));
                            foreach (var nested in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
                            {
                                foreach (var inner in nested.BodyStatements)
                                {
                                    Console.Error.WriteLine("[closure]      lambda 体：" + SemanticDump.Statement(inner));
                                }
                            }
                        }
                    }
                }
            }

            return false;
        }

        lambda = new SemanticExpression.Lambda(
            objectType,
            parameters,
            body,
            type,
            evidence);
        return true;
    }

    private static readonly bool s_traceClosure =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLOSURE") == "1";

    /// <summary>IL2CPP_TRACE_CLOSURE=1：把折叠失败的原因打到 stderr。</summary>
    private static void TraceClosure(string message)
    {
        if (s_traceClosure)
        {
            Console.Error.WriteLine("[closure] " + message);
        }
    }

    /// <summary>
    /// 体里有真正的控制流（<c>if</c> / 循环 / 多个返回）时摊不成一段语句。这时保留闭包方法的整个 CFG：
    /// 局部先平移到与外层不重叠的编号区间，再把每条语句里的 <c>this.field</c> 换成捕获，块与分支原样保留，
    /// 交给结构化阶段递归结构化（<see cref="SemanticExpression.Lambda.Graph"/>）。捕获值不是形参 / this / 局部
    /// 的已在 <see cref="MaterializeCapturedValues"/> 落成外层局部，这里代进去的都是可重复读的名字。
    /// </summary>
    private static bool TryBuildGraphLambda(
        TypeKey objectType,
        SemanticMethod closure,
        ImmutableArray<SemanticExpression.Parameter> parameters,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        TypeConstraint type,
        EvidenceSet evidence,
        bool thisIsEnclosing,
        out SemanticExpression.Lambda lambda)
    {
        lambda = default!;
        if (closure.Blocks.Count == 0)
        {
            TraceClosure($"块图体为空，不折：{closure.Method}");
            return false;
        }

        var shifted = SemanticLocalRenumbering.Shift(closure, SemanticLocalRenumbering.NextDisjointBase());
        var graph = new SemanticMethod(shifted.Method, shifted.IsStatic, shifted.ReturnType, shifted.Parameters)
        {
            EntryBlockId = shifted.EntryBlockId
        };
        graph.CopyMetadataFrom(shifted);
        foreach (var diagnostic in shifted.Diagnostics.Items)
        {
            graph.Diagnostics.Add(diagnostic);
        }
        var all = ImmutableArray.CreateBuilder<SemanticStatement>();
        foreach (var block in shifted.Blocks)
        {
            var assigns = new Dictionary<int, SemanticExpression>();
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = FoldDelegateInvoke(
                    FlattenAssignedDisplayFields(ReplaceFields(statement, fields, captures), assigns, captures),
                    assigns);
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    assigns[local.Id] = assign.Value;
                }

                statements.Add(next);
                all.Add(next);
            }

            graph.AddBlock(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
        }

        var body = all.ToImmutable();
        if (UsesRuntimeMethodInfo(body) || UsesInvalidLValueTarget(body) || !thisIsEnclosing && UsesUnsubstitutedDisplayThis(body))
        {
            TraceClosure($"块图体仍有 MethodInfo / 非左值捕获写 / 未代换的显示类 this：{closure.Method}，捕获 [{string.Join(", ", fields.Keys)}]");
            return false;
        }

        var cleaned = CleanupLambdaGraph(graph, captures, fields);
        if (TryCollapseCleanedGraphToBody(cleaned, captures, fields, shared: null, out var collapsedBody))
        {
            lambda = new SemanticExpression.Lambda(
                objectType,
                parameters,
                collapsedBody,
                type,
                evidence);
            return true;
        }

        lambda = new SemanticExpression.Lambda(
            objectType,
            parameters,
            [],
            type,
            evidence)
        {
            Graph = cleaned
        };
        return true;
    }

    /// <summary>
    /// 显示类实例方法的 <c>this.field</c> 没换成外层形参/局部时，折成 lambda
    /// 会留下没有意义的显示类 this。外层类型上的实例 <c>b__</c> 本来就要用
    /// 那个 this，不能当成失败。
    /// </summary>
    private static bool UsesUnsubstitutedDisplayThis(ImmutableArray<SemanticStatement> body)
    {
        if (s_enclosingIsDisplayClass.Value)
        {
            return false;
        }

        foreach (var statement in body)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Parameter { Index: -1, Type: var type }
                    && IsDisplayClassInstanceType(type))
                {
                    return true;
                }

                if (expression is SemanticExpression.Field
                    {
                        IsStatic: false,
                        Receiver: SemanticExpression.Parameter { Index: -1 },
                        Key.DeclaringType.Name: { } name
                    }
                    && IsDisplayClassInstanceName(name))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsDisplayClassInstanceName(string? name) =>
        IsDisplayClassName(name)
        && (name?.Contains("DisplayClass", StringComparison.Ordinal) == true
            || CompilerGeneratedNames.Normalize(name ?? "")
                .Contains("c__DisplayClass", StringComparison.Ordinal));

    private static bool IsDisplayClassInstanceType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && IsDisplayClassInstanceName(key.Name);

    private static bool UsesRuntimeMethodInfo(ImmutableArray<SemanticStatement> body)
    {
        foreach (var statement in body)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "runtime.methodinfo"
                    })
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static string MethodUsage(MethodKey method) =>
        MethodUsage(method.DeclaringType, method.Name);

    private static string MethodUsage(TypeKey type, string methodName)
    {
        var assembly = string.IsNullOrEmpty(type.Assembly) ? "" : type.Assembly;
        var fullName = string.IsNullOrEmpty(type.Namespace)
            ? type.Name
            : type.Namespace + "." + type.Name;
        return string.IsNullOrEmpty(assembly)
            ? $"metadata.method::{fullName}::{methodName}"
            : $"metadata.method:{assembly}:{fullName}::{methodName}";
    }

    private static TypeKey? DelegateTypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.NewObject created:
                    return created.ObjectType;
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case { Type: TypeConstraint.ManagedReference { Type: { } type } }
                    when DelegateTypes.IsDelegate(type):
                    return type;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                        intrinsic.Name,
                        out var assembly,
                        out var fullName):
                    return FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName);
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "object_new",
                    Arguments.Length: >= 1
                } allocated:
                    current = allocated.Arguments[0];
                    continue;
                default:
                    return current.Type is TypeConstraint.ManagedReference { Type: { } named }
                        ? named
                        : null;
            }
        }

        return null;
    }

    private static bool TryDisplayLocal(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int id)
    {
        id = -1;
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    if (assignments.TryGetValue(local.Id, out var definition)
                        && IsDisplayClassAllocation(definition))
                    {
                        id = local.Id;
                        return true;
                    }

                    current = definition!;
                    if (current is null)
                    {
                        return false;
                    }

                    continue;
                case SemanticExpression.NewObject created
                    when IsDisplayClassName(created.ObjectType.Name):
                    return false;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsDisplayClassAllocation(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject created
        && IsDisplayClassName(created.ObjectType.Name);

    private static bool IsInlinePackedDisplayClassTarget(
        SemanticExpression expression,
        SemanticMethod closure)
    {
        if (closure.Blocks.SelectMany(b => b.Statements).Any(WritesCapture))
        {
            return false;
        }

        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "object_new",
                Arguments: [SemanticExpression.RuntimeIntrinsic typeIntrinsic, ..]
            }
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(typeIntrinsic.Name, out _, out var fullName)
            && IsDisplayClassName(CompilerGeneratedNames.NestedSimpleName(fullName));
    }

    /// <summary>
    /// 无捕获的静态缓存委托：<c>new Action(&lt;&gt;c.__9, b__0)</c>。
    /// 源码是 <c>() => …</c> 或 <c>x => …</c>，编译器生成 <c>&lt;&gt;c</c> 单例。
    /// </summary>
    private static bool UsesInvalidLValueTarget(IEnumerable<SemanticStatement> statements)
    {
        static bool IsValidLValue(SemanticExpression target) =>
            target is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Field
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference;

        foreach (var stmt in statements)
        {
            if (stmt is SemanticStatement.Assign { Target: var target } && !IsValidLValue(target))
            {
                return true;
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.AddressOf { Target: var addrTarget } && !IsValidLValue(addrTarget))
                {
                    return true;
                }

                if (expr is SemanticExpression.Lambda nested && UsesInvalidLValueTarget(nested.BodyStatements))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsCachedClosureTarget(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Field { Key.DeclaringType.Name: { } name }
                    when IsCachedSingletonTypeName(name):
                    return true;
                case SemanticExpression.Local local
                    when IsCachedSingletonType(local.Type):
                    return true;
                case SemanticExpression.Constant constant
                    when IsCachedSingletonType(constant.Type):
                    return true;
                case SemanticExpression.NewObject created
                    when IsCachedSingletonTypeName(created.ObjectType.Name):
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "object_new",
                    Arguments.Length: >= 1
                } allocated:
                    current = allocated.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var basis]
                }:
                    // 1 实参是对象本身。2 实参带位移是字段，不能剥。
                    current = basis;
                    continue;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                        intrinsic.Name,
                        out _,
                        out var fullName)
                    && IsCachedSingletonTypeName(fullName):
                    return true;
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsCachedSingletonType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
            && IsCachedSingletonTypeName(key.Name);

    private static bool IsDisplayClassType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
            && IsDisplayClassName(key.Name);

    /// <summary>
    /// 无捕获 lambda 的目标是 <c>&lt;&gt;c.&lt;&gt;9</c>。ARM64 把单例从
    /// 寄存器里挤掉之后，只剩 <c>load.unknown(default)</c> / <c>0</c>，方法
    /// usage 仍在 <c>&lt;&gt;c</c> 上。这不是 DisplayClass——那边有捕获，
    /// 目标丢了不能当无捕获收。Roslyn + il2cpp 2020–6000 都是这套命名。
    /// </summary>
    private static bool IsLostCachedSingletonTarget(
        SemanticExpression expression,
        string usage,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!IsCachedSingletonMethodUsage(usage))
        {
            return false;
        }

        var current = expression;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.Local:
                    // 没有到达定义：寄存器被挤掉，发射成 default(object)。
                    return true;
                case SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                    return true;
                case SemanticExpression.Unknown:
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: []
                }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var basis]
                }:
                    current = basis;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsCachedSingletonMethodUsage(string usage) =>
        !string.IsNullOrEmpty(usage)
        && !usage.Contains("DisplayClass", StringComparison.Ordinal)
        && TryParseMethodUsageType(usage) is { } owner
        && LambdaContainerNames.IsContainerType(owner.Name);

    /// <summary>
    /// 闭包体解析失败时至少把目标收成 <c>&lt;&gt;c.&lt;&gt;9</c>，
    /// 不能留下 <c>load.unknown(default)</c>。
    /// </summary>
    private static ImmutableArray<SemanticExpression> RecoverLostSingletonTarget(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (arguments.Length < 2
            || !TryUsageName(arguments[1], assignments, out var usage)
            || !IsClosureMethodUsage(usage)
            || !IsLostCachedSingletonTarget(arguments[0], usage, assignments)
            || CachedSingletonType(arguments[1], usage) is not { } type)
        {
            return arguments;
        }

        var singleton = new SemanticExpression.Field(
            new FieldKey(type, "<>9"),
            null,
            true,
            new TypeConstraint.ManagedReference(type, arguments[0].Evidence),
            arguments[0].Evidence);
        return arguments.SetItem(0, singleton);
    }

    private static TypeKey? CachedSingletonType(SemanticExpression method, string usage)
    {
        if (method is SemanticExpression.Field { Key.DeclaringType: { } fieldType }
            && IsCachedSingletonTypeName(fieldType.Name))
        {
            return fieldType;
        }

        if (method is SemanticExpression.Call { Method.DeclaringType: { } callType }
            && IsCachedSingletonTypeName(callType.Name))
        {
            return callType;
        }

        return TryParseMethodUsageType(usage) is { } parsed
            && IsCachedSingletonTypeName(parsed.Name)
            ? parsed
            : null;
    }

    private static bool IsCachedSingletonTypeName(string? name) =>
        !string.IsNullOrEmpty(name)
        && !name.Contains("DisplayClass", StringComparison.Ordinal)
        && LambdaContainerNames.IsContainerType(name);

    private static TypeKey? TryParseMethodUsageType(string usage)
    {
        const string prefix = "metadata.method:";
        if (!usage.StartsWith(prefix, StringComparison.Ordinal))
        {
            return null;
        }

        var rest = usage[prefix.Length..];
        var split = rest.IndexOf("::", StringComparison.Ordinal);
        if (split < 0)
        {
            return null;
        }

        var owner = rest[..split];
        var colon = owner.IndexOf(':');
        var assembly = colon >= 0 ? owner[..colon] : "";
        var fullName = colon >= 0 ? owner[(colon + 1)..] : owner;
        if (string.IsNullOrEmpty(fullName))
        {
            return null;
        }

        // 泛型实参表里的点号（`<>c__2<System.Object>`）不是命名空间分隔。
        var dot = -1;
        var depth = 0;
        for (var index = 0; index < fullName.Length; index++)
        {
            switch (fullName[index])
            {
                case '<' when index + 1 < fullName.Length && fullName[index + 1] == '>':
                    index++;
                    break;
                case '<':
                    depth++;
                    break;
                case '>':
                    depth = Math.Max(0, depth - 1);
                    break;
                case '.' when depth == 0:
                    dot = index;
                    break;
            }
        }

        return new TypeKey(
            assembly,
            dot >= 0 ? fullName[..dot] : "",
            dot >= 0 ? fullName[(dot + 1)..] : fullName);
    }

    /// <summary>
    /// 编译器把闭包做成外层类型上的实例方法：<c>new TweenCallback(this, &lt;M&gt;b__0)</c>。
    /// </summary>
    private static bool IsEnclosingThis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals)
    {
        var current = expression;
        for (var depth = 0; depth < 4 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Parameter { Index: -1 }:
                    return true;
                case SemanticExpression.Local local
                    when enclosingLocals.Contains(local.Id):
                    return true;
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 迭代器 MoveNext 每个 resume 状态都会再写一次 <c>this.__4__this</c>。
    /// 单赋值表认不出这条拷贝，但每次写的都是外层实例时，那个局部就是 <c>this</c>。
    /// </summary>
    private static HashSet<int> HoistedEnclosingLocals(SemanticMethod method)
    {
        var writes = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!writes.TryGetValue(local.Id, out var values))
            {
                values = [];
                writes[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var enclosing = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in writes)
            {
                if (enclosing.Contains(id) || values.Count == 0)
                {
                    continue;
                }

                if (!values.All(value => IsEnclosingSource(value, enclosing)))
                {
                    continue;
                }

                enclosing.Add(id);
                changed = true;
            }
        }

        foreach (var local in FieldReceiverLocals(method))
        {
            if (!writes.TryGetValue(local, out var values) || values.Count == 0)
            {
                enclosing.Add(local);
            }
        }

        return enclosing;
    }

    /// <summary>
    /// 迭代器抄进宿主之后，外层 <c>this</c> 常停在一个从未赋值的 callee-saved 局部上，
    /// 但已经拿它去读宿主类型的实例字段。那种局部就是 <c>this</c>。
    /// </summary>
    private static IEnumerable<int> FieldReceiverLocals(SemanticMethod method)
    {
        var enclosing = method.Method.DeclaringType;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var field in Fields(statement))
            {
                if (field.IsStatic
                    || field.Receiver is not SemanticExpression.Local local
                    || !CompilerGeneratedNames.SameTypeName(
                        field.Key.DeclaringType.Name,
                        enclosing.Name))
                {
                    continue;
                }

                yield return local.Id;
            }
        }
    }

    private static IEnumerable<SemanticExpression.Field> Fields(SemanticStatement statement)
    {
        foreach (var root in Roots(statement))
        {
            foreach (var field in Fields(root))
            {
                yield return field;
            }
        }
    }

    private static IEnumerable<SemanticExpression.Field> Fields(SemanticExpression? expression)
    {
        if (expression is SemanticExpression.Field field)
        {
            yield return field;
        }

        var children = expression switch
        {
            SemanticExpression.Field nested => Wrap(nested.Receiver),
            SemanticExpression.Call call => Wrap(call.Receiver, call.StructureReturn)
                .Concat(call.Arguments),
            SemanticExpression.NewObject created => created.Arguments,
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            SemanticExpression.Binary binary => Wrap(binary.Left, binary.Right),
            _ => []
        };
        foreach (var child in children)
        {
            foreach (var nested in Fields(child))
            {
                yield return nested;
            }
        }
    }

    private static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => Wrap(assign.Target, assign.Value),
            SemanticStatement.Expression expression => Wrap(expression.Value),
            SemanticStatement.Return { Value: { } value } => Wrap(value),
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            SemanticStatement.ConditionalBranch branch => Wrap(branch.Condition),
            _ => []
        };

    private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
        items.Where(item => item is not null)!;

    private static bool IsEnclosingSource(
        SemanticExpression value,
        IReadOnlySet<int> enclosing) =>
        value is SemanticExpression.Parameter { Index: -1 }
        || value is SemanticExpression.Field { Key.Name: { } name }
            && name.Contains("4__this", StringComparison.Ordinal)
        || value is SemanticExpression.Local local && enclosing.Contains(local.Id);

    /// <summary>
    /// 状态机里的 <c>this.&lt;&gt;4__this</c> 就是外层实例。从 MoveNext 里构造
    /// <c>new Func(this.__4__this, b__0)</c> 时，目标不是 Parameter -1。
    /// </summary>
    private static bool IsHoistedEnclosingThis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Field { Key.Name: { } name }
                    when name.Contains("4__this", StringComparison.Ordinal):
                    return true;
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    internal static bool IsDisplayClassName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = CompilerGeneratedNames.NestedSimpleName(SimpleName(name));
        return simple.Contains("<>c__DisplayClass", StringComparison.Ordinal)
            || simple.Contains("__c__DisplayClass", StringComparison.Ordinal)
            || LambdaContainerNames.IsContainerType(name);
    }

    /// <summary>
    /// 编译器给 <c>async</c> / <c>yield</c> 生成的状态机：
    /// <c>&lt;Initialize&gt;d__22</c>，il2cpp 洗过尖括号之后是 <c>_Initialize_d__22</c>。
    /// 局部函数迭代器是 <c>&lt;&lt;Foo&gt;g__Bar|9_0&gt;d</c>，洗完是
    /// <c>__Foo_g__Bar_9_0_d</c>——只有末尾的 <c>d</c>，没有 <c>d__N</c>。
    /// 折回 await/yield 时用来认启动方法；折不成时外壳仍要导入这个嵌套类型。
    /// </summary>
    public static bool IsStateMachineName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = CompilerGeneratedNames.NestedSimpleName(SimpleName(name));
        return IsNumberedStateMachineName(simple) || IsLocalFunctionStateMachineName(simple);
    }

    private static bool IsNumberedStateMachineName(string simple) =>
        MatchesNumberedMachineMarker(simple, "d__")
        || MatchesNumberedMachineMarker(simple, "c__Iterator");

    private static bool MatchesNumberedMachineMarker(string simple, string marker)
    {
        var mark = simple.IndexOf(marker, StringComparison.Ordinal);
        if (mark <= 0 || mark + marker.Length >= simple.Length)
        {
            return false;
        }

        var index = mark + marker.Length;
        if (!char.IsDigit(simple[index]))
        {
            return false;
        }

        while (index < simple.Length && char.IsDigit(simple[index]))
        {
            index++;
        }

        // 完整泛型共享的状态机是 <c>&lt;Foo&gt;d__1&lt;T&gt;</c> / <c>d__1`1</c>，
        // 编号后面还有实参表，不能要求尾巴全是数字。
        if (index < simple.Length && !IsTrailingGenericList(simple.AsSpan(index)))
        {
            return false;
        }

        return simple[0] is '<' or '_' || simple.Contains(">" + marker, StringComparison.Ordinal);
    }

    private static bool IsTrailingGenericList(ReadOnlySpan<char> rest)
    {
        if (rest.Length >= 2 && rest[0] == '`')
        {
            for (var index = 1; index < rest.Length; index++)
            {
                if (!char.IsDigit(rest[index]))
                {
                    return false;
                }
            }

            return true;
        }

        if (rest.Length >= 3 && rest[0] == '<' && rest[^1] == '>')
        {
            return true;
        }

        return rest.Length >= 2 && rest[0] == '_' && rest[^1] == '_';
    }

    /// <summary>
    /// 局部函数（<c>&lt;&lt;M&gt;g__Name|k_0&gt;d</c>）与 async lambda（<c>&lt;&lt;M&gt;b__N&gt;d</c>）的状态机：
    /// 名字是「方法名 + g__/b__ 序号」再套一层 <c>&lt;…&gt;d</c>，没有 <c>d__N</c> 编号。
    /// </summary>
    private static bool IsLocalFunctionStateMachineName(string simple)
    {
        if (simple.Length < 4 || simple[0] is not ('<' or '_'))
        {
            return false;
        }

        if (!simple.Contains("g__", StringComparison.Ordinal) && !simple.Contains("b__", StringComparison.Ordinal))
        {
            return false;
        }

        var stem = simple;
        if (PrintedGenericTypeKeys.TrySplitTrailingArguments(stem, out var genericHead, out _))
        {
            stem = genericHead;
        }
        else
        {
            stem = CompilerGeneratedNames.GenericDefinitionName(stem);
        }

        var tick = stem.LastIndexOf('`');
        if (tick > 0 && IsTrailingGenericList(stem.AsSpan(tick)))
        {
            stem = stem[..tick];
        }

        return stem.EndsWith(">d", StringComparison.Ordinal)
            || stem.EndsWith("_d", StringComparison.Ordinal);
    }

    /// <summary>
    /// async 方法里调 <c>base.Foo()</c> 时，编译器会再生成一个 <c>__n__0</c> 包装。
    /// 源码里没有这个名字。
    /// </summary>
    public static bool IsAsyncWrapperMethod(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = SimpleName(name);
        var mark = simple.LastIndexOf("n__", StringComparison.Ordinal);
        if (mark < 0 || mark + 3 >= simple.Length)
        {
            return false;
        }

        for (var index = mark + 3; index < simple.Length; index++)
        {
            if (!char.IsDigit(simple[index]))
            {
                return false;
            }
        }

        return simple[0] is '_' or '<' || simple.Contains('>');
    }

    private static string SimpleName(string name)
    {
        var mark = name.LastIndexOf('.');
        return mark >= 0 ? name[(mark + 1)..] : name;
    }

    /// <summary>
    /// 只有编译器生成的 Roslyn <c>&lt;Outer&gt;b__N</c> / 规范化 <c>_Outer_b__N</c> 才能嵌进 lambda。
    /// 具名用户方法（如 <c>Debug__Helper</c>、<c>OnNextDayArrived</c>）必须保持方法组，否则会把普通方法误内联。
    /// </summary>
    private static bool IsClosureMethodUsage(string usage)
    {
        if (string.IsNullOrEmpty(usage))
        {
            return false;
        }

        var colon = usage.LastIndexOf(':');
        var segment = colon >= 0 ? usage[(colon + 1)..] : usage;

        var hasDollar = Pipeline.ScriptMethodNames.TrySplitTypeAndMethod(segment, out _, out var splitSegment);
        if (hasDollar)
        {
            segment = splitSegment;
        }

        var openAngle = segment.IndexOf('<');
        var dot = openAngle >= 0 ? segment.LastIndexOf('.', openAngle) : segment.LastIndexOf('.');
        if (dot >= 0)
        {
            segment = segment[(dot + 1)..];
        }

        var marker = segment.IndexOf("b__", StringComparison.Ordinal);
        if (marker < 0 || marker + 3 >= segment.Length || !char.IsAsciiDigit(segment[marker + 3]))
        {
            return false;
        }

        if (marker == 0)
        {
            return hasDollar || colon >= 0;
        }

        return (segment[marker - 1] == '>' && segment.LastIndexOf('<', marker - 1) >= 0)
            || (segment[marker - 1] == '_' && segment[0] == '_');
    }

    private static bool TryUsageName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string usage) =>
        TryUsageName(expression, assignments, [], out usage);

    private static bool TryUsageName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> visiting,
        out string usage)
    {
        usage = "";
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    if (!visiting.Add(local.Id))
                    {
                        return false;
                    }

                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal):
                    usage = intrinsic.Name;
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: >= 1
                } load:
                    current = load.Arguments[0];
                    continue;
                case SemanticExpression.Constant { Value: string text }
                    when text.Contains("metadata.method:", StringComparison.Ordinal):
                    usage = text;
                    return true;
                case SemanticExpression.Field field
                    when CompilerGeneratedNames.IsClosureMethodName(field.Key.Name):
                    usage = MethodUsage(field.Key.DeclaringType, field.Key.Name);
                    return true;
                case SemanticExpression.Call { Method: { } method }
                    when CompilerGeneratedNames.IsClosureMethodName(method.Name):
                    usage = MethodUsage(method);
                    return true;
                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver
                        && TryUsageName(receiver, assignments, visiting, out usage))
                    {
                        return true;
                    }

                    foreach (var argument in call.Arguments)
                    {
                        if (TryUsageName(argument, assignments, visiting, out usage))
                        {
                            return true;
                        }
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments.Length: > 0
                } invoke:
                    foreach (var argument in invoke.Arguments)
                    {
                        if (TryUsageName(argument, assignments, visiting, out usage))
                        {
                            return true;
                        }
                    }

                    return false;
                default:
                    return false;
            }
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression.Parameter> ClosureParameters(
        SemanticMethod closure)
    {
        if (closure.Parameters.IsDefaultOrEmpty)
        {
            return [];
        }

        return
        [
            .. closure.Parameters
                .Where(parameter => parameter.Index >= 0)
                .Select(parameter => new SemanticExpression.Parameter(
                    parameter.Index,
                    parameter.Name,
                    parameter.Type,
                    parameter.Evidence))
        ];
    }

    private static int s_lambdaParameterSerial;

    private const int MaxLambdaParameterBuckets = 20_000_000;

    /// <summary>
    /// lambda 自己的形参与外层方法的形参都从 0 起编；体里代进来的外层形参（捕获的 <c>path</c>）与 lambda 的
    /// 第一个形参（<c>handle</c>）同号，发射按号取名就串成一个。把 lambda 形参整体挪到一段不与任何方法签名
    /// 重叠、也彼此不重叠的区间，体里的引用一起挪；<c>this</c>（-1）不动。取模回绕防止 int 负溢出。
    /// </summary>
    private static int NextLambdaParameterBase()
    {
        var raw = (uint)Interlocked.Increment(ref s_lambdaParameterSerial);
        return 1_000 + ((int)(raw % MaxLambdaParameterBuckets) + 1) * 100;
    }

    /// <summary>
    /// 只挪闭包自己的形参（0 起编）。体里嵌套的、已经折好的 lambda 的形参在 1000 以上，是它们自己的，不能再挪——
    /// <see cref="SemanticExpressionMap.Map"/> 会进 lambda 体，但不会改 <c>Lambda.Parameters</c>，再挪就对不上号。
    /// 嵌套体里引用外层 lambda 形参的地方（<c>x =&gt; list.Find(y =&gt; y == x)</c> 里的 x）仍是小号，照挪。
    /// </summary>
    private static SemanticExpression ReindexParameter(SemanticExpression expression, int offset) =>
        expression is SemanticExpression.Parameter { Index: >= 0 and < 1_000 } parameter
            ? parameter with { Index = parameter.Index + offset }
            : expression;

    private static bool TrySubstituteCaptures(
        SemanticMethod closure,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        out ImmutableArray<SemanticStatement> body)
    {
        body = [];
        if (closure.Blocks.Count == 0)
        {
            return true;
        }

        var blocks = closure.Blocks.ToDictionary(block => block.Id);
        var current = closure.EntryBlockId;
        var builder = ImmutableArray.CreateBuilder<SemanticStatement>();
        var visited = new HashSet<int>();
        while (visited.Add(current) && blocks.TryGetValue(current, out var block))
        {
            var next = -1;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Return { Value: null }:
                    case SemanticStatement.Branch:
                        break;
                    case SemanticStatement.Return { Value: { } } returned:
                        builder.Add(ReplaceFields(returned, fields, allWrites));
                        body = CleanupLambdaBody(builder.ToImmutable(), allWrites, fields);
                        return true;
                    case SemanticStatement.ConditionalBranch branch
                        when TryBooleanReturn(blocks, branch, fields, allWrites, out var condition):
                        builder.Add(new SemanticStatement.Return(condition, branch.Evidence));
                        body = CleanupLambdaBody(builder.ToImmutable(), allWrites, fields);
                        return true;
                    case SemanticStatement.ConditionalBranch:
                        // 含真实条件分支（提前 return / throw / 守护副作用语句的 if）的闭包绝不能由直线化捷径硬剥条件，
                        // 一律退回 TryBuildGraphLambda 走完整控制流结构化以保留 100% 用户逻辑。
                        return false;
                    default:
                        builder.Add(ReplaceFields(statement, fields, allWrites));
                        break;
                }
            }

            if (next < 0
                && block.Statements.LastOrDefault() is SemanticStatement.Branch jump)
            {
                next = jump.TargetBlock;
            }

            if (next < 0)
            {
                break;
            }

            current = next;
        }

        body = CleanupLambdaBody(builder.ToImmutable(), allWrites, fields);
        return true;
    }

    /// <summary>
    /// <c>if (cond) return true; else return false;</c> 收成一次返回。
    /// 编译器生成的谓词闭包经常是这个钻石，入口块本身没有 return。
    /// </summary>
    private static bool TryBooleanReturn(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        out SemanticExpression condition)
    {
        condition = ReplaceFields(branch.Condition, fields, allWrites);
        if (!TryConstantReturn(blocks, branch.TrueBlock, out var whenTrue)
            || !TryConstantReturn(blocks, branch.FalseBlock, out var whenFalse)
            || whenTrue == whenFalse)
        {
            return false;
        }

        if (!whenTrue)
        {
            condition = new SemanticExpression.Unary(
                "!",
                condition,
                condition.Type,
                branch.Evidence.Union(condition.Evidence));
        }

        return true;
    }

    private static bool TryConstantReturn(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        out bool value)
    {
        value = false;
        var current = entry;
        var visited = new HashSet<int>();
        while (visited.Add(current) && blocks.TryGetValue(current, out var block))
        {
            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Return { Value: SemanticExpression.Constant { Value: { } raw } }:
                    value = raw switch
                    {
                        bool flag => flag,
                        byte number => number != 0,
                        sbyte number => number != 0,
                        short number => number != 0,
                        ushort number => number != 0,
                        int number => number != 0,
                        uint number => number != 0,
                        long number => number != 0,
                        ulong number => number != 0,
                        _ => false
                    };
                    return raw is bool or byte or sbyte or short or ushort
                        or int or uint or long or ulong;
                case SemanticStatement.Branch jump
                    when block.Statements[..^1].All(statement => statement is SemanticStatement.Assign):
                    current = jump.TargetBlock;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static SemanticStatement ReplaceFields(
        SemanticStatement statement,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = ReplaceFields(assign.Target, fields, allWrites),
                Value = ReplaceFields(assign.Value, fields, allWrites)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = ReplaceFields(expression.Value, fields, allWrites) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = ReplaceFields(value, fields, allWrites) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = ReplaceFields(thrown.Value, fields, allWrites) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = ReplaceFields(branch.Condition, fields, allWrites) },
            SemanticStatement.IndirectBranch indirect =>
                indirect with { Target = ReplaceFields(indirect.Target, fields, allWrites) },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = ReplaceAll(store.Arguments, fields, allWrites) },
            _ => statement
        };

    private static bool TryCapture(
        IReadOnlyDictionary<string, SemanticExpression> fields,
        string name,
        out SemanticExpression captured)
    {
        if (fields.TryGetValue(name, out captured)
            || fields.TryGetValue(CompilerGeneratedNames.Normalize(name), out captured))
        {
            return true;
        }

        foreach (var pair in fields)
        {
            if (CompilerGeneratedNames.Same(pair.Key, name))
            {
                captured = pair.Value;
                return true;
            }
        }

        captured = default!;
        return false;
    }

    private static SemanticExpression ReplaceFields(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites)
    {
        if (expression is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } receiver,
                Key.Name: { } name
            }
            && IsThis(receiver)
            && TryCapture(fields, name, out var captured))
        {
            return captured;
        }

        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? ReplaceFields(nested, fields, allWrites)
                    : null,
                Arguments = ReplaceAll(call.Arguments, fields, allWrites)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? ReplaceFields(nested, fields, allWrites)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceFields(binary.Left, fields, allWrites),
                Right = ReplaceFields(binary.Right, fields, allWrites)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = ReplaceFields(unary.Operand, fields, allWrites) },
            SemanticExpression.NewObject created =>
                created with { Arguments = ReplaceAll(created.Arguments, fields, allWrites) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = ReplaceAll(intrinsic.Arguments, fields, allWrites) },
            SemanticExpression.Await awaitExpression =>
                awaitExpression with
                {
                    Expression = ReplaceFields(awaitExpression.Expression, fields, allWrites)
                },
            SemanticExpression.NewArray array => array with
            {
                Length = ReplaceFields(array.Length, fields, allWrites),
                ExtraLengths = ReplaceAll(array.ExtraLengths, fields, allWrites),
                Elements = ReplaceAll(array.Elements, fields, allWrites)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = ReplaceFields(element.Array, fields, allWrites),
                Index = ReplaceFields(element.Index, fields, allWrites),
                Second = element.Second is { } trailing ? ReplaceFields(trailing, fields, allWrites) : null,
                ExtraIndices = ReplaceAll(element.ExtraIndices, fields, allWrites)
            },
            SemanticExpression.StackAlloc stackAlloc =>
                stackAlloc with { Count = ReplaceFields(stackAlloc.Count, fields, allWrites) },
            SemanticExpression.Dereference deref =>
                deref with { Pointer = ReplaceFields(deref.Pointer, fields, allWrites) },
            SemanticExpression.AddressOf addressOf =>
                addressOf with { Target = ReplaceFields(addressOf.Target, fields, allWrites) },
            // 局部函数体里还嵌着 lambda（在显示类方法里分析时它们的 this 就是显示类自己）：一并代换。
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty
                    ? lambda.Body
                    : [.. lambda.Body.Select(statement => ReplaceFields(statement, fields, allWrites))],
                Graph = lambda.Graph is { } graph ? ReplaceFields(graph, fields, allWrites) : null,
                StructuredBody = lambda.StructuredBody is { } structured
                    ? Structuring.StructuredExpressionMap.Map(
                        structured,
                        expr => ReplaceFields(expr, fields, allWrites),
                        stmt => ReplaceFields(stmt, fields, allWrites))
                    : null
            },
            _ => expression
        };

        return rewritten is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } nextReceiver,
                Key: var fieldKey
            }
            && TryFlattenDisplayField(nextReceiver, fieldKey.Name, allWrites, out var fromDisplay)
            ? fromDisplay
            : rewritten;
    }

    private static SemanticMethod ReplaceFields(
        SemanticMethod graph,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites)
    {
        var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
        {
            EntryBlockId = graph.EntryBlockId
        };
        foreach (var block in graph.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(statement => ReplaceFields(statement, fields, allWrites))],
                block.ExceptionSuccessors));
        }

        return rebuilt;
    }

    private static ImmutableArray<SemanticExpression> ReplaceAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = ReplaceFields(builder[index], fields, allWrites);
        }

        return builder.ToImmutable();
    }

    private static bool IsThis(SemanticExpression expression) =>
        expression is SemanticExpression.Parameter { Index: -1 };

    /// <summary>
    /// 内层显示类指向外层的 <c>CS$&lt;&gt;8__locals</c> 字段落到的局部：外层显示类也在这一轮展开（有它自己的捕获表）时，
    /// 那个局部就是外层的显示类局部，随外层一起删。外层没展开时它装着一个活着的外层实例，lambda 体经它读写外层的字段
    /// （colordots GameUI.OnNextClickRoutine 的 <c>CS$&lt;&gt;8__locals1.reached = true</c>），不能当簿记删掉那次赋值。
    /// </summary>
    private static void AddNestedDisplayLocals(
        int displayId,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        HashSet<int> displayLocals)
    {
        if (!captures.TryGetValue(displayId, out var fields))
        {
            return;
        }

        foreach (var (name, value) in fields)
        {
            if (!CompilerGeneratedNames.IsHoistedEnclosingLocals(name)
                || value is not SemanticExpression.Local local
                || !captures.ContainsKey(local.Id)
                || !displayLocals.Add(local.Id))
            {
                continue;
            }

            AddNestedDisplayLocals(local.Id, captures, displayLocals);
        }
    }

    private static bool TryFlattenDisplayField(
        SemanticExpression receiver,
        string name,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        out SemanticExpression captured)
    {
        captured = default!;
        return receiver is SemanticExpression.Local local
            && allWrites.TryGetValue(local.Id, out var writes)
            && TryCapture(writes, name, out captured);
    }

    private static bool IsDelegateValued(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference { Type: { } key }
        && DelegateTypes.IsDelegate(key);

    /// <summary>
    /// 把 <c>x = outer; y = x.callbackMethodInfo; y.Invoke(arg)</c> 收成
    /// <c>captured(arg)</c>，并丢掉显示类拷贝。
    /// </summary>
    private static ImmutableArray<SemanticStatement> CleanupLambdaBody(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        IReadOnlyDictionary<string, SemanticExpression>? fields = null,
        IReadOnlySet<int>? shared = null)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var captured = CapturedLocals(allWrites, fields);
        if (shared is not null)
        {
            captured.UnionWith(shared);
        }

        var assigns = new Dictionary<int, SemanticExpression>();
        var rewritten = ImmutableArray.CreateBuilder<SemanticStatement>(body.Length);
        foreach (var statement in body)
        {
            var next = FoldDelegateInvoke(
                FlattenAssignedDisplayFields(statement, assigns, allWrites),
                assigns);
            if (next is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                assigns[local.Id] = assign.Value;
            }

            rewritten.Add(next);
        }

        return DropDeadLambdaAssigns(rewritten.ToImmutable(), captured);
    }

    private static SemanticMethod CleanupLambdaGraph(
        SemanticMethod graph,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        IReadOnlyDictionary<string, SemanticExpression>? fields = null,
        IReadOnlySet<int>? shared = null)
    {
        if (graph.Blocks.Count == 0)
        {
            return graph;
        }

        var captured = CapturedLocals(allWrites, fields);
        if (shared is not null)
        {
            captured.UnionWith(shared);
        }

        var current = ForwardThisCopies(graph);
        var changedAny = !ReferenceEquals(current, graph);
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in current.Blocks)
        {
            var assigns = new Dictionary<int, SemanticExpression>();
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var statement in block.Statements)
            {
                var next = FoldDelegateInvoke(
                    FlattenAssignedDisplayFields(statement, assigns, allWrites),
                    assigns);
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    assigns[local.Id] = assign.Value;
                }

                blockChanged |= !ReferenceEquals(next, statement);
                stmts.Add(next);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, stmts.ToImmutable(), block.ExceptionSuccessors);
                changedAny = true;
            }
        }

        if (rewrittenBlocks.Count > 0)
        {
            current = SemanticReachability.KeepReachable(current, rewrittenBlocks);
        }

        for (var round = 0; round < 8; round++)
        {
            var read = new HashSet<int>();
            foreach (var statement in current.Blocks.SelectMany(b => b.Statements))
            {
                foreach (var expression in ReadsOf(statement))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        read.Add(local.Id);
                    }
                }
            }

            var dropBlocks = new Dictionary<int, SemanticBlock>();
            var dropped = false;
            foreach (var block in current.Blocks)
            {
                var kept = block.Statements
                    .Where(statement => !IsDroppableLambdaAssign(statement, read, captured))
                    .ToImmutableArray();
                if (kept.Length != block.Statements.Length)
                {
                    dropBlocks[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
                    dropped = true;
                    changedAny = true;
                }
            }

            if (!dropped)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, dropBlocks);
        }

        // 消除对已识别外层非空 DisplayClass 实例（`allWrites.Keys`）的冗余判空抛出 `NullReferenceException` 分支，
        // 随后运行 `ImplicitCheckFolding` 收起被夹在中间的字段/委托调用隐式判空链。
        var nonNullDisplayIds = allWrites.Keys.ToHashSet();
        {
            var blockMap = current.Blocks.ToDictionary(b => b.Id);
            var nreFolded = new Dictionary<int, SemanticBlock>();
            foreach (var blk in current.Blocks)
            {
                if (blk.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cond
                    && TryMatchNonNullDisplayCheck(cond, nonNullDisplayIds, blockMap, out var nonNullTarget))
                {
                    nreFolded[blk.Id] = new SemanticBlock(
                        blk.Id,
                        [.. blk.Statements[..^1], new SemanticStatement.Branch(nonNullTarget, cond.Evidence)],
                        blk.ExceptionSuccessors);
                }
            }

            if (nreFolded.Count > 0)
            {
                current = SemanticReachability.KeepReachable(current, nreFolded);
                changedAny = true;
            }
        }

        var afterChecks = ImplicitCheckFolding.Apply(current).Method;
        if (!ReferenceEquals(afterChecks, current))
        {
            current = EmptyBranchCollapse.Apply(afterChecks, null);
            changedAny = true;
        }

        var finalGraph = changedAny ? current : graph;
        DeclareOuterCapturedLocals(finalGraph, captured);
        return finalGraph;
    }

    private static void DeclareOuterCapturedLocals(SemanticMethod graph, IReadOnlySet<int> captured)
    {
        foreach (var stmt in graph.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local loc
                    && (captured.Contains(loc.Id) || loc.Id < SemanticLocalRenumbering.NestedBase))
                {
                    var declType = loc.Type is TypeConstraint.Conflict
                        ? new TypeConstraint.Unknown(loc.Evidence)
                        : loc.Type;
                    if (graph.Locals.TryGet(loc.Id, out var existing))
                    {
                        if (!existing.IsCaptured)
                        {
                            graph.Locals.Declare(existing with { IsCaptured = true });
                        }
                    }
                    else
                    {
                        graph.Locals.Declare(new SemanticLocalSymbol(
                            loc.Id,
                            loc.PreferredName,
                            declType,
                            SemanticLocalRenumbering.Bucket(loc.Id),
                            IsRefLocal: false,
                            IsCaptured: true));
                    }
                }
            }
        }
    }

    private static bool TryMatchNonNullDisplayCheck(
        SemanticStatement.ConditionalBranch branch,
        HashSet<int> nonNullDisplayIds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int nonNullTarget)
    {
        nonNullTarget = -1;
        var cond = branch.Condition;
        var negated = false;
        while (cond is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            negated = !negated;
            cond = inner;
        }

        if (cond is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var lhs, Right: var rhs })
        {
            return false;
        }

        static bool IsNonNullDisplayExpr(SemanticExpression expr, HashSet<int> ids) =>
            (expr is SemanticExpression.Local loc && ids.Contains(loc.Id))
            || (expr is SemanticExpression.Parameter { Index: -1, Type: var selfType } && IsDisplayClassInstanceType(selfType));

        SemanticExpression? other = null;
        if (IsNonNullDisplayExpr(lhs, nonNullDisplayIds))
        {
            other = rhs;
        }
        else if (IsNonNullDisplayExpr(rhs, nonNullDisplayIds))
        {
            other = lhs;
        }

        if (other is null
            || !(other is SemanticExpression.Constant { Value: null }
                || (SemanticConstants.TryInt64(other, out var zero) && zero == 0)))
        {
            return false;
        }

        var trueIsNull = (op == "==") ^ negated;
        var nullTarget = trueIsNull ? branch.TrueBlock : branch.FalseBlock;
        var candidateNonNull = trueIsNull ? branch.FalseBlock : branch.TrueBlock;
        if (!ImplicitCheckFolding.ThrowsNullReference(nullTarget, blocks))
        {
            return false;
        }

        nonNullTarget = candidateNonNull;
        return true;
    }

    private static bool TryCollapseCleanedGraphToBody(
        SemanticMethod cleaned,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IReadOnlyDictionary<string, SemanticExpression>? fields,
        IReadOnlySet<int>? shared,
        out ImmutableArray<SemanticStatement> body)
    {
        body = [];
        if (cleaned.Blocks.Count == 0
            || cleaned.Blocks.Any(b => !b.ExceptionSuccessors.IsDefaultOrEmpty))
        {
            return false;
        }

        var emptyFields = fields ?? new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        if (!TrySubstituteCaptures(cleaned, emptyFields, captures, out var candidate))
        {
            return false;
        }

        var captured = CapturedLocals(captures, fields);
        if (shared is not null)
        {
            captured.UnionWith(shared);
        }

        if (candidate.Any(stmt =>
                (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc } && !captured.Contains(loc.Id))
                || IsLocalFunctionDeclaration(stmt, out _)))
        {
            return false;
        }

        body = candidate;
        return true;
    }

    /// <summary>
    /// 显示类字段标量化成的外层局部（以及别的捕获映射里的局部）：lambda 与外层方法共享这份存储，
    /// 体里对它的写不是 lambda 自己的临时，不能按体内活跃性删。
    /// </summary>
    private static HashSet<int> CapturedLocals(
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites,
        IReadOnlyDictionary<string, SemanticExpression>? fields)
    {
        var captured = new HashSet<int>();
        foreach (var value in allWrites.Values.SelectMany(map => map.Values).Concat(fields?.Values ?? []))
        {
            foreach (var local in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
            {
                captured.Add(local.Id);
            }
        }

        return captured;
    }

    private static SemanticStatement FlattenAssignedDisplayFields(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = FlattenAssignedDisplayFields(assign.Target, assigns, allWrites),
                Value = FlattenAssignedDisplayFields(assign.Value, assigns, allWrites)
            },
            SemanticStatement.Expression expression =>
                expression with
                {
                    Value = FlattenAssignedDisplayFields(expression.Value, assigns, allWrites)
                },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = FlattenAssignedDisplayFields(value, assigns, allWrites)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = FlattenAssignedDisplayFields(thrown.Value, assigns, allWrites)
                },
            SemanticStatement.ConditionalBranch branch =>
                branch with
                {
                    Condition = FlattenAssignedDisplayFields(branch.Condition, assigns, allWrites)
                },
            _ => statement
        };

    private static SemanticExpression FlattenAssignedDisplayFields(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? FlattenAssignedDisplayFields(nested, assigns, allWrites)
                    : null,
                Arguments = FlattenAssignedDisplayFields(call.Arguments, assigns, allWrites)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? FlattenAssignedDisplayFields(nested, assigns, allWrites)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = FlattenAssignedDisplayFields(binary.Left, assigns, allWrites),
                Right = FlattenAssignedDisplayFields(binary.Right, assigns, allWrites)
            },
            SemanticExpression.Unary unary =>
                unary with
                {
                    Operand = FlattenAssignedDisplayFields(unary.Operand, assigns, allWrites)
                },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with
                {
                    Arguments = FlattenAssignedDisplayFields(
                        intrinsic.Arguments,
                        assigns,
                        allWrites)
                },
            _ => expression
        };

        if (rewritten is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } receiver,
                Key: var fieldKey
            }
            && TryFlattenDisplayField(ResolveAssign(receiver, assigns), fieldKey.Name, allWrites, out var captured))
        {
            return captured;
        }

        return rewritten;
    }

    private static ImmutableArray<SemanticExpression> FlattenAssignedDisplayFields(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> allWrites)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = FlattenAssignedDisplayFields(builder[index], assigns, allWrites);
        }

        return builder.ToImmutable();
    }

    private static SemanticStatement FoldDelegateInvoke(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assigns)
    {
        if (statement is SemanticStatement.Expression { Value: var value } expression
            && TryDelegateInvoke(value, assigns, out var invoked))
        {
            return expression with { Value = invoked };
        }

        return statement;
    }

    private static bool TryDelegateInvoke(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        out SemanticExpression invoked)
    {
        invoked = default!;
        if (expression is not SemanticExpression.Call invoke
            || (invoke.DisplayName != "Invoke" && invoke.Method?.Name != "Invoke"))
        {
            return false;
        }

        var receiver = invoke.Receiver is { } current
            ? ResolveAssign(current, assigns)
            : null;
        if (receiver is null || !IsDelegateValued(receiver))
        {
            return false;
        }

        invoked = invoke with
        {
            Receiver = receiver,
            Dispatch = CallDispatch.Delegate
        };
        return true;
    }

    private static SemanticExpression ResolveAssign(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assigns)
    {
        var current = expression;
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && assigns.TryGetValue(local.Id, out var definition))
        {
            current = definition;
        }

        return current;
    }

    /// <summary>外层方法自己（不进 lambda 体）出现过的局部。</summary>
    private static HashSet<int> LocalsOutsideLambdas(SemanticMethod method)
    {
        var result = new HashSet<int>();
        var pending = new Stack<SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                pending.Push(root);
            }

            while (pending.TryPop(out var expression))
            {
                if (expression is SemanticExpression.Local local)
                {
                    result.Add(local.Id);
                }
                else if (expression is SemanticExpression.Lambda)
                {
                    continue;
                }

                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    pending.Push(child);
                }
            }
        }

        return result;
    }

    private static ImmutableArray<SemanticStatement> DropDeadLambdaAssigns(
        ImmutableArray<SemanticStatement> body,
        IReadOnlySet<int> captured)
    {
        var current = body;
        for (var round = 0; round < 8; round++)
        {
            var read = new HashSet<int>();
            foreach (var statement in current)
            {
                foreach (var expression in ReadsOf(statement))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        read.Add(local.Id);
                    }
                }
            }

            var kept = current
                .Where(statement => !IsDroppableLambdaAssign(statement, read, captured))
                .ToImmutableArray();
            if (kept.Length == current.Length)
            {
                return kept;
            }

            current = kept;
        }

        return current;
    }

    private static bool IsDroppableLambdaAssign(
        SemanticStatement statement,
        IReadOnlySet<int> read,
        IReadOnlySet<int> captured)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: var value
            }
            || captured.Contains(local.Id)
            || local.Type is TypeConstraint.ManagedByRef)
        {
            return false;
        }

        return !read.Contains(local.Id)
            && !HasLambdaSideEffect(value);
    }

    private static bool HasLambdaSideEffect(SemanticExpression expression)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.NewObject created
                && IsDisplayClassName(created.ObjectType.Name)
                && created.Arguments.IsDefaultOrEmpty)
            {
                continue;
            }

            if (EvaluationEffects.IsObservable(item))
            {
                return true;
            }
        }

        return false;
    }

    private static IEnumerable<SemanticExpression> ReadsOf(SemanticStatement statement)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                foreach (var expression in SemanticExpressionWalk.All(assign.Value))
                {
                    yield return expression;
                }

                if (assign.Target is not SemanticExpression.Local)
                {
                    foreach (var expression in SemanticExpressionWalk.All(assign.Target))
                    {
                        yield return expression;
                    }
                }

                yield break;
            case SemanticStatement.Expression expression:
                foreach (var item in SemanticExpressionWalk.All(expression.Value))
                {
                    yield return item;
                }

                yield break;
            case SemanticStatement.Return { Value: { } value }:
                foreach (var item in SemanticExpressionWalk.All(value))
                {
                    yield return item;
                }

                yield break;
            case SemanticStatement.Throw thrown:
                foreach (var item in SemanticExpressionWalk.All(thrown.Value))
                {
                    yield return item;
                }

                yield break;
            case SemanticStatement.ConditionalBranch branch:
                foreach (var item in SemanticExpressionWalk.All(branch.Condition))
                {
                    yield return item;
                }

                yield break;
            case SemanticStatement.IndirectBranch indirect:
                foreach (var item in SemanticExpressionWalk.All(indirect.Target))
                {
                    yield return item;
                }

                yield break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var arg in store.Arguments)
                {
                    foreach (var item in SemanticExpressionWalk.All(arg))
                    {
                        yield return item;
                    }
                }

                yield break;
        }
    }

    /// <summary>
    /// helper 对不上时，显示类的 <c>object_new</c> 会把后面的 caller-saved
    /// 一起卷进 <c>call.unknown(metadata.type:DisplayClass, …)</c>，字段写也丢了。
    /// C# 编译器给捕获字段起的就是被捕获的形参/局部名，按名字从外层补，不按类型猜
    /// （方法里经常有两个 <c>Action</c>）。
    /// <para>
    /// 只认说得清是哪一个的名字：标量替换出来的局部（<paramref name="scalarized"/>）是它那个显示类的字段，不拿来补别的显示类——
    /// 一个 C# 变量只住在一个显示类里，别的显示类同名的字段是另一个变量（LevelDef.InitRoutine 两个循环各捕获一个 <c>i</c>，
    /// 第一个 lambda 被补成了第二个循环的 i）；两个不同的局部同名时也不补。形参照旧优先于同名局部（先记形参）。
    /// </para>
    /// </summary>
    private static Dictionary<string, SemanticExpression> EnclosingNamedValues(
        SemanticMethod method,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> scalarized)
    {
        var owned = scalarized.Values
            .SelectMany(fields => fields.Values)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var values = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Index < 0 || string.IsNullOrEmpty(parameter.Name))
            {
                continue;
            }

            RememberNamed(values, parameter.Name, parameter);
        }

        var locals = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var ambiguous = new HashSet<string>(StringComparer.Ordinal);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                }
                || string.IsNullOrEmpty(local.PreferredName)
                || IsSyntheticLocalName(local.PreferredName)
                || owned.Contains(local.Id))
            {
                continue;
            }

            var named = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            RememberNamed(named, local.PreferredName, local);
            foreach (var (name, value) in named)
            {
                if (locals.TryGetValue(name, out var earlier)
                    && earlier is SemanticExpression.Local { Id: var id }
                    && id != local.Id)
                {
                    ambiguous.Add(name);
                }

                locals.TryAdd(name, value);
            }
        }

        foreach (var (name, value) in locals)
        {
            if (!ambiguous.Contains(name))
            {
                values.TryAdd(name, value);
            }
        }

        return values;
    }

    private static void RememberNamed(
        Dictionary<string, SemanticExpression> values,
        string name,
        SemanticExpression value)
    {
        values.TryAdd(name, value);
        var normalized = CompilerGeneratedNames.Normalize(name);
        if (!string.Equals(normalized, name, StringComparison.Ordinal))
        {
            values.TryAdd(normalized, value);
        }

        if (CompilerGeneratedNames.UserCaptureName(name) is { } user
            && !string.Equals(user, name, StringComparison.Ordinal))
        {
            values.TryAdd(user, value);
        }
    }

    private static bool IsSyntheticLocalName(string name)
    {
        if (IdentityCopyFolding.IsPlaceholderName(name))
        {
            return true;
        }

        var generated = name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
        return generated is "num" or "flag" or "text" or "array";
    }

    private static void FillMissingCaptures(
        Dictionary<string, SemanticExpression> fields,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        SemanticMethod closure)
    {
        if (enclosingValues.Count == 0)
        {
            return;
        }

        foreach (var name in ThisFieldNames(closure))
        {
            if (TryCapture(fields, name, out _))
            {
                continue;
            }

            if (!TryEnclosingValue(enclosingValues, name, out var captured))
            {
                continue;
            }

            fields[name] = captured;
            var normalized = CompilerGeneratedNames.Normalize(name);
            if (!string.Equals(normalized, name, StringComparison.Ordinal))
            {
                fields[normalized] = captured;
            }
        }
    }

    private static bool TryEnclosingValue(
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        string fieldName,
        out SemanticExpression value)
    {
        if (enclosingValues.TryGetValue(fieldName, out value!))
        {
            return true;
        }

        var normalized = CompilerGeneratedNames.Normalize(fieldName);
        if (enclosingValues.TryGetValue(normalized, out value!))
        {
            return true;
        }

        return CompilerGeneratedNames.UserCaptureName(fieldName) is { } user
            && enclosingValues.TryGetValue(user, out value!);
    }

    private static IEnumerable<string> ThisFieldNames(SemanticMethod closure)
    {
        foreach (var expression in closure.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Parameter { Index: -1 },
                    Key.Name: { } name
                })
            {
                yield return name;
            }
        }
    }

    /// <summary>
    /// 显示类实例的别名并回分配局部。async / iterator 方法里显示类跨了 await，被提升成状态机字段
    /// <c>&lt;&gt;8__1</c>，折回外层方法后成了 <c>d2 = d1; d2.x = …; new Action(d2, b__0)</c>，末尾还有编译器清引用的
    /// <c>d2 = null</c>。字段写挂在 d2 上、分配在 d1 上，按分配局部查捕获就是空的。把 d2 全部换成 d1，
    /// 别名赋值与置空一起删掉（置空只是状态机释放引用）。
    /// </summary>
    private static SemanticMethod CoalesceDisplayAliases(SemanticMethod method)
    {
        // 经字段转手的别名并回之后，下一跳（外层显示类字段里再存着的显示类）才露出来；跳数不超过显示类嵌套层数。
        for (var round = 0; round < 8; round++)
        {
            var next = CoalesceDisplayAliasesOnce(method);
            if (ReferenceEquals(next, method))
            {
                break;
            }

            method = next;
        }

        return method;
    }

    private static SemanticMethod CoalesceDisplayAliasesOnce(SemanticMethod method)
    {
        var allocations = new HashSet<int>();
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (IsDisplayClassAllocation(value))
            {
                allocations.Add(target.Id);
            }

            if (!assignments.TryGetValue(target.Id, out var values))
            {
                values = [];
                assignments[target.Id] = values;
            }

            values.Add(value);
        }

        if (allocations.Count == 0)
        {
            return method;
        }

        var aliases = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (id, values) in assignments)
        {
            if (allocations.Contains(id))
            {
                continue;
            }

            // 同一个分配局部抄进来几次都是同一个别名（寄存器分配在两条路上各抄一次：GameUI.OnNextClickRoutine 的 x21 = d0）。
            var sources = values.OfType<SemanticExpression.Local>().Where(local => allocations.Contains(local.Id)).ToArray();
            if (sources.Select(local => local.Id).Distinct().Count() != 1
                || values.Count != sources.Length + values.Count(value => SemanticConstants.TryInt64(value, out var zero) && zero == 0))
            {
                continue;
            }

            aliases[id] = sources[0];
        }

        foreach (var (id, source) in FieldHopAliases(method, allocations, assignments))
        {
            aliases.TryAdd(id, source);
        }

        if (aliases.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && aliases.ContainsKey(target.Id))
                {
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionMap.Map(
                    statement,
                    expression => expression is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var source)
                        ? source with { Evidence = local.Evidence }
                        : expression);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 经显示类字段转手的别名：<c>x = d1.F</c>，外层对 <c>d1.F</c> 只有一次写 <c>d1.F = d0</c>（d0 也是显示类分配局部），
    /// 且到这次读为止的每条路上，最后一次给 d1 / d0 赋值之后都经过了那次写——读到的必是 d0。
    /// 内层显示类把外层显示类的引用存在 <c>CS$&lt;&gt;8__locals</c> 字段里，外层捕获都经它读
    /// （<c>d1.CS$&lt;&gt;8__locals1.i</c>）；寄存器分配常把中间这次读落成单独的局部，不并回去，外层显示类就像被当成值用了。
    /// </summary>
    private static Dictionary<int, SemanticExpression.Local> FieldHopAliases(
        SemanticMethod method,
        HashSet<int> allocations,
        Dictionary<int, List<SemanticExpression>> assignments)
    {
        var aliases = new Dictionary<int, SemanticExpression.Local>();
        var writes = new Dictionary<(int Owner, string Field), List<(int Block, int Index, SemanticExpression Value)>>();
        var reads = new List<(int Local, int Block, int Index, int Owner, string Field)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                switch (block.Statements[index])
                {
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local owner,
                            Key.Name: { } written
                        },
                        Value: var value
                    } when allocations.Contains(owner.Id):
                        if (!writes.TryGetValue((owner.Id, written), out var stored))
                        {
                            stored = [];
                            writes[(owner.Id, written)] = stored;
                        }

                        stored.Add((block.Id, index, value));
                        break;
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local source,
                            Key.Name: { } read
                        }
                    } when allocations.Contains(source.Id) && !allocations.Contains(target.Id):
                        reads.Add((target.Id, block.Id, index, source.Id, read));
                        break;
                }
            }
        }

        Dictionary<int, List<int>>? normal = null;
        Dictionary<int, List<int>>? exceptional = null;
        foreach (var (local, block, index, owner, field) in reads)
        {
            if (assignments[local].Count(value => !(SemanticConstants.TryInt64(value, out var zero) && zero == 0)) != 1
                || !writes.TryGetValue((owner, field), out var stored)
                || stored.Count != 1
                || stored[0].Value is not SemanticExpression.Local alias
                || !allocations.Contains(alias.Id)
                || alias.Id == owner)
            {
                continue;
            }

            if (normal is null || exceptional is null)
            {
                (normal, exceptional) = Predecessors(method);
            }

            if (WrittenOnEveryPath(method, normal, exceptional, (stored[0].Block, stored[0].Index), (block, index), owner, alias.Id))
            {
                aliases[local] = alias;
            }
        }

        return aliases;
    }

    private static (Dictionary<int, List<int>> Normal, Dictionary<int, List<int>> Exceptional) Predecessors(
        SemanticMethod method)
    {
        var normal = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        var exceptional = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                normal.GetValueOrDefault(successor)?.Add(block.Id);
            }

            foreach (var successor in block.ExceptionSuccessors.IsDefault ? [] : block.ExceptionSuccessors)
            {
                exceptional.GetValueOrDefault(successor)?.Add(block.Id);
            }
        }

        return (normal, exceptional);
    }

    /// <summary>
    /// 必经性前向数据流：到 <paramref name="read"/> 之前，<paramref name="write"/> 那条写一定执行过，且之后没有再给
    /// <paramref name="owner"/> / <paramref name="alias"/> 赋值。交汇取与；入口与没有前驱的块不成立。
    /// 异常边按「来源块里任一点都可能抛」算：来源块入口成立且块内没有作废才成立。
    /// </summary>
    private static bool WrittenOnEveryPath(
        SemanticMethod method,
        Dictionary<int, List<int>> normal,
        Dictionary<int, List<int>> exceptional,
        (int Block, int Index) write,
        (int Block, int Index) read,
        int owner,
        int alias)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        bool Kills(SemanticStatement statement) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
            && (target.Id == owner || target.Id == alias);
        bool Run(int id, bool holds, int end)
        {
            var statements = blocks[id].Statements;
            for (var index = 0; index < end && index < statements.Length; index++)
            {
                if (id == write.Block && index == write.Index)
                {
                    holds = true;
                }
                else if (Kills(statements[index]))
                {
                    holds = false;
                }
            }

            return holds;
        }

        var entry = new Dictionary<int, bool>();
        foreach (var block in method.Blocks)
        {
            entry[block.Id] = block.Id != method.EntryBlockId
                && normal[block.Id].Count + exceptional[block.Id].Count > 0;
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (!entry[block.Id])
                {
                    continue;
                }

                var holds = normal[block.Id].All(predecessor =>
                        entry[predecessor] || predecessor == write.Block
                            ? Run(predecessor, entry[predecessor], int.MaxValue)
                            : false)
                    && exceptional[block.Id].All(predecessor =>
                        entry[predecessor] && !blocks[predecessor].Statements.Any(Kills));
                if (!holds)
                {
                    entry[block.Id] = false;
                    changed = true;
                }
            }
        }

        return Run(read.Block, entry[read.Block], read.Index);
    }

    /// <summary>
    /// 捕获值先落成外层局部。<c>display.asset = Resources.LoadAsync(path)</c> 这类写，源码里是先有局部
    /// <c>var asset = …</c> 再被 lambda 捕获；折叠时若把右侧表达式原样代进 lambda 体，调用就被重复求值了。
    /// 值已经是形参 / this / 常量 / 单赋值局部、字段又只写这一次的不动（代进去就是那个名字）。同一 (显示类, 字段) 的多次写共用
    /// 同一个局部，lambda 里读到的始终是最新值，与源码语义一致——哪怕每次写的值各自都稳定：ConsentMessenger.Broadcast 里
    /// 内联的 <c>as</c> 两臂各写一次 <c>display.consents = spConsents</c> / <c>= null</c>，不共用局部，捕获表只剩最后那次的 null，
    /// lambda 写成 <c>i.OnConsentReady(null)</c>。
    /// 各处写已经共用同一个专用局部（上一趟落好的：它的每次定义都紧跟着一句 <c>display.field = 它</c>）就沿用它，不再包一层：
    /// 闭包折叠每趟都跑，以前显示类留着时每趟多一句 <c>i2 = i1; display.i = i2</c>，一个循环变量攒出一串拷贝。
    /// 别处还赋过的局部不算专用（<c>x = 1; d.f = x; x = 2;</c> 之后 lambda 该读到 1），照旧另起一个。
    /// </summary>
    private static SemanticMethod MaterializeCapturedValues(SemanticMethod method)
    {
        var displayLocals = new HashSet<int>();
        var definitions = new Dictionary<int, int>();
        var fieldWrites = new Dictionary<(int Display, string Field), int>();
        var sharedLocals = new Dictionary<(int Display, string Field), int?>();
        var pairedDefinitions = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 1; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local },
                        Value: SemanticExpression.Local stored
                    }
                    && block.Statements[index - 1] is SemanticStatement.Assign { Target: SemanticExpression.Local defined }
                    && defined.Id == stored.Id)
                {
                    pairedDefinitions[stored.Id] = pairedDefinitions.GetValueOrDefault(stored.Id) + 1;
                }
            }
        }

        var nextId = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
                if (IsDisplayClassAllocation(value))
                {
                    displayLocals.Add(target.Id);
                }
            }
            else if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key.Name: { } written },
                    Value: var stored
                })
            {
                fieldWrites[(owner.Id, written)] = fieldWrites.GetValueOrDefault((owner.Id, written)) + 1;
                var shared = stored is SemanticExpression.Local slotLocal ? slotLocal.Id : (int?)null;
                sharedLocals[(owner.Id, written)] = sharedLocals.TryGetValue((owner.Id, written), out var seen) && seen != shared
                    ? null
                    : shared;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local && local.Id < 1_000_000)
                {
                    nextId = Math.Max(nextId, local.Id + 1);
                }
            }
        }

        if (displayLocals.Count == 0)
        {
            return method;
        }

        var slots = new Dictionary<(int Display, string Field), SemanticExpression.Local>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                // `CanDig(out display.hit)` / `Step(ref display.a, ref display.b)`：被捕获的局部经 out / ref 实参传入。
                // 换成局部 `slot`，ref 方向在调用前先抄入 `slot = field`，调用后补回写 `field = slot`。
                if (TryMaterializeByRefCapture(statement, displayLocals, slots, ref nextId, out var copyIns, out var replaced, out var writeBacks))
                {
                    foreach (var copyIn in copyIns)
                    {
                        statements.Add(copyIn);
                    }

                    statements.Add(replaced);
                    foreach (var writeBack in writeBacks)
                    {
                        statements.Add(writeBack);
                    }

                    changed = true;
                    continue;
                }

                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local display,
                            Key.Name: { } name
                        } field,
                        Value: var written
                    } write
                    || !displayLocals.Contains(display.Id)
                    || IsStableCapture(written, definitions) && fieldWrites.GetValueOrDefault((display.Id, name)) <= 1
                    || sharedLocals.GetValueOrDefault((display.Id, name)) is { } dedicated
                        && pairedDefinitions.GetValueOrDefault(dedicated) == definitions.GetValueOrDefault(dedicated))
                {
                    statements.Add(statement);
                    continue;
                }

                if (!slots.TryGetValue((display.Id, name), out var slot))
                {
                    slot = new SemanticExpression.Local(
                        nextId++,
                        CompilerGeneratedNames.UserCaptureName(name) ?? name,
                        field.Type is TypeConstraint.Unknown ? written.Type : field.Type,
                        written.Evidence);
                    slots[(display.Id, name)] = slot;
                }

                statements.Add(new SemanticStatement.Assign(slot, written, write.Evidence));
                statements.Add(write with { Value = slot });
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TryMaterializeByRefCapture(
        SemanticStatement statement,
        IReadOnlySet<int> displayLocals,
        Dictionary<(int Display, string Field), SemanticExpression.Local> slots,
        ref int nextId,
        out List<SemanticStatement> copyIns,
        out SemanticStatement replaced,
        out List<SemanticStatement> writeBacks)
    {
        var localCopyIns = new List<SemanticStatement>();
        var localWriteBacks = new List<SemanticStatement>();
        replaced = statement;
        var localNextId = nextId;
        var anyChanged = false;
        var emittedCopyIn = new HashSet<(int Display, string Field)>();
        var emittedWriteBack = new HashSet<(int Display, string Field)>();

        replaced = SemanticExpressionMap.Map(
            statement,
            expr =>
            {
                if (expr is not SemanticExpression.Call call
                    || call.ParameterTypes.IsDefaultOrEmpty
                    || call.Arguments.IsDefaultOrEmpty)
                {
                    return expr;
                }

                var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                var arguments = call.Arguments.ToBuilder();
                var callChanged = false;
                for (var index = 0; index < count; index++)
                {
                    if (call.ParameterTypes[index] is not TypeConstraint.ManagedByRef byRef)
                    {
                        continue;
                    }

                    var rawArg = arguments[index];
                    SemanticExpression.Field? field = rawArg switch
                    {
                        SemanticExpression.Field f => f,
                        SemanticExpression.AddressOf { Target: SemanticExpression.Field f } => f,
                        SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out", Operand: SemanticExpression.Field f } => f,
                        _ => null
                    };
                    if (field is not
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local display,
                            Key.Name: { } name
                        }
                        || !displayLocals.Contains(display.Id))
                    {
                        continue;
                    }

                    if (!slots.TryGetValue((display.Id, name), out var slot))
                    {
                        slot = new SemanticExpression.Local(
                            localNextId++,
                            CompilerGeneratedNames.UserCaptureName(name) ?? name,
                            field.Type,
                            field.Evidence);
                        slots[(display.Id, name)] = slot;
                    }

                    arguments[index] = rawArg switch
                    {
                        SemanticExpression.AddressOf a => a with { Target = slot },
                        SemanticExpression.Unary u => u with { Operand = slot },
                        _ => slot
                    };
                    callChanged = true;
                    anyChanged = true;

                    if (byRef.Direction != ByRefDirection.Out && emittedCopyIn.Add((display.Id, name)))
                    {
                        localCopyIns.Add(new SemanticStatement.Assign(slot, field, statement.Evidence));
                    }

                    if (byRef.Direction != ByRefDirection.In && emittedWriteBack.Add((display.Id, name)))
                    {
                        localWriteBacks.Add(new SemanticStatement.Assign(field, slot, statement.Evidence));
                    }
                }

                return callChanged ? call with { Arguments = arguments.ToImmutable() } : expr;
            },
            descendIntoLambdas: false);

        copyIns = localCopyIns;
        writeBacks = localWriteBacks;
        nextId = localNextId;
        return anyChanged;
    }

    private static bool IsStableCapture(SemanticExpression value, IReadOnlyDictionary<int, int> definitions) =>
        value switch
        {
            SemanticExpression.Parameter => true,
            SemanticExpression.Constant => true,
            SemanticExpression.Local local => definitions.GetValueOrDefault(local.Id) <= 1,
            SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "default" } => true,
            _ => false
        };

    /// <summary>
    /// 外层对显示类字段的写：字段 → 写进去的值，lambda 体里的 <c>this.f</c> 换成它。已经折好的 lambda 体里也写这个字段的
    /// （<c>() =&gt; d0.reached = true</c>）不记：值会变，换成外层那次写的值就把 <c>WaitUntil(() =&gt; reached)</c> 写成了 <c>() =&gt; false</c>。
    /// </summary>
    private static Dictionary<int, Dictionary<string, SemanticExpression>> FieldWrites(
        SemanticMethod method)
    {
        var lambdaWritten = new HashSet<(int Display, string Field)>();
        foreach (var lambda in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.Roots)
                     .SelectMany(SemanticExpressionWalk.All)
                     .OfType<SemanticExpression.Lambda>())
        {
            foreach (var statement in lambda.BodyStatements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local display, Key.Name: { } field }
                    })
                {
                    lambdaWritten.Add((display.Id, field));
                }
            }
        }

        var writes = new Dictionary<int, Dictionary<string, SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 只记显示类上的字段写：别的对象上的 `obj.field = v` 不是捕获，记下来会让后面的读被换成这个值。
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        IsStatic: false,
                        Receiver: SemanticExpression.Local local,
                        Key: { Name: { } name, DeclaringType.Name: var owner }
                    },
                    Value: { } value
                }
                || !IsDisplayClassName(owner)
                || lambdaWritten.Contains((local.Id, name)))
            {
                continue;
            }

            if (!writes.TryGetValue(local.Id, out var fields))
            {
                fields = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
                writes[local.Id] = fields;
            }

            // 写过不同的值：表里只留得下最后一次，代进 lambda 的就不一定是它当时读到的（见 WritesCaptureOfUnscalarized）。
            if (fields.TryGetValue(name, out var earlier) && !SemanticDefinitions.StructurallyEqual(earlier, value))
            {
                s_rewrittenCaptures.Value?.Add((local.Id, CompilerGeneratedNames.Normalize(name)));
            }

            fields[name] = value;
            fields[CompilerGeneratedNames.Normalize(name)] = value;
        }

        return writes;
    }

    private static void AugmentConstructorCaptures(
        SemanticMethod method,
        IClosureMethodResolver closures,
        Dictionary<int, Dictionary<string, SemanticExpression>> captures)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewObject allocation
                }
                || !IsDisplayClassAllocation(allocation)
                || allocation.Arguments.IsDefaultOrEmpty)
            {
                continue;
            }

            var constructor = closures.ResolveExactMethod(allocation.ObjectType, ".ctor");
            if (constructor is null)
            {
                continue;
            }

            if (!captures.TryGetValue(local.Id, out var fields))
            {
                fields = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
                captures[local.Id] = fields;
            }

            foreach (var ctorStatement in constructor.Blocks.SelectMany(block => block.Statements))
            {
                if (ctorStatement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Parameter { Index: -1 },
                            Key.Name: { } fieldName
                        },
                        Value: SemanticExpression.Parameter { Index: >= 0 } parameter
                    })
                {
                    continue;
                }

                // Parameter indexes in the semantic IR exclude `this`, so an
                // allocation argument at index N is exactly ctor parameter N.
                if (parameter.Index >= allocation.Arguments.Length)
                {
                    continue;
                }

                var value = allocation.Arguments[parameter.Index];
                // An explicit outer assignment wins over constructor metadata.
                // Keep both raw and normalized names in sync with FieldWrites.
                if (fields.ContainsKey(fieldName)
                    || fields.ContainsKey(CompilerGeneratedNames.Normalize(fieldName)))
                {
                    continue;
                }

                fields[fieldName] = value;
                fields[CompilerGeneratedNames.Normalize(fieldName)] = value;
            }
        }
    }

    private static SemanticMethod StripDisplayClass(
        SemanticMethod method,
        IReadOnlySet<int> displayLocals,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures)
    {
        // 事务：显示类实例除了自己的分配与字段读写之外还有别的使用（传给别的调用、存进别处、比较……）时，
        // 它还活着，不能删分配与字段写，也不能把字段读换成捕获值——否则剩下的引用指向一个没分配的局部。
        var strippable = displayLocals.Where(id => !HasEscapingUse(method, id)).ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsDisplayClassBookkeeping(statement, strippable))
                .Select(statement => ReplaceDisplayReads(statement, strippable, captures))
                .ToImmutableArray();
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                kept,
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>显示类局部除分配目标与「字段接收者」之外还出现在别的位置。</summary>
    private static bool HasEscapingUse(SemanticMethod method, int displayId)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && ReferenceEquals(root, assign.Target)
                    && target.Id == displayId)
                {
                    continue;
                }

                if (ContainsEscapingUse(root, displayId))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool ContainsEscapingUse(SemanticExpression expression, int displayId)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                return local.Id == displayId;
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } when owner.Id == displayId:
                return false;
            default:
                return SemanticExpressionWalk.Children(expression).Any(child => ContainsEscapingUse(child, displayId));
        }
    }

    private static bool IsDisplayClassBookkeeping(
        SemanticStatement statement,
        IReadOnlySet<int> displayLocals) =>
        statement switch
        {
            SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } when displayLocals.Contains(local.Id) => true,
            SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Receiver: SemanticExpression.Local local
                }
            } when displayLocals.Contains(local.Id) => true,
            _ => false
        };

    private static int? RootLocal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { Receiver: { } receiver } => RootLocal(receiver),
            _ => null
        };

    private static SemanticStatement ReplaceDisplayReads(
        SemanticStatement statement,
        IReadOnlySet<int> displayLocals,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures)
    {
        SemanticExpression RewriteNode(SemanticExpression node) =>
            node is SemanticExpression.Field
                {
                    Receiver: { } receiver,
                    Key: var fieldKey
                }
                && RootLocal(receiver) is { } root
                && displayLocals.Contains(root)
                && TryFlattenDisplayField(receiver, fieldKey.Name, captures, out var captured)
                    ? captured
                    : node;

        // 赋值目标如果是显示类实例的直接字段写，此处只替换右值及其他表达式，保持原语句写语义；
        // 其余语句与嵌套表达式（含 Binary/Unary/ArrayElement/NewArray/Await/Dereference/AddressOf/Lambda.Graph）全量递归改写。
        if (statement is SemanticStatement.Assign assign)
        {
            var nextValue = SemanticExpressionRewrite.Expression(assign.Value, RewriteNode, descendIntoLambdas: true);
            var nextTarget = assign.Target is SemanticExpression.Field { Receiver: { } tgtRecv }
                && RootLocal(tgtRecv) is { } tgtRoot
                && displayLocals.Contains(tgtRoot)
                    ? assign.Target
                    : SemanticExpressionRewrite.Expression(assign.Target, RewriteNode, descendIntoLambdas: true);
            return ReferenceEquals(nextTarget, assign.Target) && ReferenceEquals(nextValue, assign.Value)
                ? statement
                : assign with { Target = nextTarget, Value = nextValue };
        }

        return SemanticExpressionRewrite.Statement(statement, RewriteNode, descendIntoLambdas: true);
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    /// <summary>
    /// 闭包折回 lambda 后留下的未读显示类对象（<c>d = new &lt;&gt;c__DisplayClass(); d.x = x;</c>）：
    /// 空构造且对象未逃逸，整组删除。
    /// </summary>
    public static SemanticMethod DropUnreadDisplayObjects(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var candidates = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.NewObject { ObjectType: var type, Arguments.IsDefaultOrEmpty: true }
                }
                && type.Name.Contains("DisplayClass", StringComparison.Ordinal))
            {
                candidates.Add(target.Id);
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        static bool IsEmptyDisplayCtor(SemanticStatement statement, HashSet<int> ids) =>
            statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method.Name: ".ctor",
                    Receiver: SemanticExpression.Local receiver,
                    Arguments.IsDefaultOrEmpty: true
                }
            }
            && ids.Contains(receiver.Id);

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            IEnumerable<SemanticExpression> reads = statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.NewObject } when candidates.Contains(target.Id) => [],
                SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local holder }, Value: var written } when candidates.Contains(holder.Id) =>
                    SemanticSubstitution.CannotThrow(written) ? [written] : [written, holder],
                _ when IsEmptyDisplayCtor(statement, candidates) => [],
                _ => SemanticExpressionWalk.Roots(statement)
            };
            foreach (var read in reads.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                candidates.Remove(read.Id);
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Where(statement => statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.NewObject } => !candidates.Contains(target.Id),
                SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local holder } } => !candidates.Contains(holder.Id),
                _ => !IsEmptyDisplayCtor(statement, candidates)
            })]
        });
        return SemanticReachability.WithBlocks(method, blocks);
    }
}
