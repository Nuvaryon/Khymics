using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 落地点读异常对象（<c>__cxa_begin_catch</c> 折成的 <c>caught.exception()</c>）没有绑到 catch 变量的，按它实际在哪绑：
/// <list type="bullet">
/// <item>在 handler 里，隔着一层内层 try（<c>catch { try { ex = caught; LogError(ex.Message); } finally-like … }</c>：LSDA 的调用点区间把这句读也圈进了内层 try）：是最内层那个 handler 的异常。</item>
/// <item>在 handler 外（handler 从循环里跳出去，落地点的代码接在循环后面：<c>try { Sleep(); again = true; } catch { } while (again); ex = caught;</c>）：是前面最近一个能走出来的 handler 接到的异常，
/// 在 handler 里存进局部，外面读这个局部。</item>
/// </list>
/// 以前这些读一律写成名字 <c>e</c>，指不到任何声明（CS0103），或者指到了后面另一个 catch 的变量。
/// </summary>
public sealed class StructuredCaughtBindingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var nextId = StructuredLocalNumbering.NextOuterId(StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>().Select(local => local.Id));
        SemanticExpression.Local Fresh(string name, Evidence.EvidenceSet evidence) =>
            new(nextId++, name, new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Exception"), evidence), evidence);

        // 只看这个体自己执行到的读：lambda 体里的落地点读的是它自己接到的异常，它的块图另行结构化、由它自己的这一趟来绑。
        // 以前连 lambda 体一起看：宿主前面有个能走出来的 catch 时，lambda 里的读被接到宿主的 `caught` 上——
        // `catch (Exception ex) { tcs.SetException(ex); }` 成了 `catch { tcs.SetException(caught); }`，交出去的是宿主的另一个异常（没有残留标记）。
        var bound = body;
        if (StructuredExpressionWalk.Evaluated(body).Any(IsCaught))
        {
            bound = (StructuredStatement.Block)BindInHandlers(body, Fresh);
            if (StructuredExpressionWalk.Evaluated(bound).Any(IsCaught))
            {
                var analyzer = new Outside(Fresh);
                analyzer.Analyze(bound);
                if (analyzer.UsedHandlers.Count > 0)
                {
                    var groupLocals = analyzer.AllocateGroupLocals();
                    bound = (StructuredStatement.Block)analyzer.Rewrite(bound, groupLocals);
                }
            }
        }

        return (StructuredStatement.Block)SplitShared(bound, StructuredExpressionWalk.CountLocals(bound), Fresh);
    }

    /// <summary>
    /// catch 变量和外面共用一个局部（同一个寄存器接异常，分析把它们并成了一张网）：catch 子句的变量只在子句里有名字（外面的写 CS0103）。
    /// 子句自己换一个变量，进 handler 先存给那个局部。
    /// </summary>
    private static StructuredStatement SplitShared(
        StructuredStatement statement,
        IReadOnlyDictionary<int, int> mentions,
        Func<string, Evidence.EvidenceSet, SemanticExpression.Local> fresh)
    {
        if (statement is StructuredStatement.Block block)
        {
            return block with { Statements = [.. block.Statements.Select(item => SplitShared(item, mentions, fresh))] };
        }

        var mapped = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)SplitShared(child, mentions, fresh));
        if (mapped is not StructuredStatement.Try guarded)
        {
            return mapped;
        }

        if (!guarded.Catches.IsDefaultOrEmpty)
        {
            var changed = false;
            var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
            foreach (var clause in guarded.Catches)
            {
                if (clause.Exception is { } clauseShared)
                {
                    var withinClause = StructuredExpressionWalk.CountLocals(clause.Body).GetValueOrDefault(clauseShared.Id)
                        + (clause.Filter is { } flt ? SemanticExpressionWalk.All(flt).OfType<SemanticExpression.Local>().Count(l => l.Id == clauseShared.Id) : 0)
                        + 1;
                    if (mentions.GetValueOrDefault(clauseShared.Id) > withinClause)
                    {
                        var ownClause = fresh("e", clause.Evidence) with { Type = clauseShared.Type };
                        var rewrittenFilter = clause.Filter is { } f
                            ? SemanticExpressionMap.Map(f, n => n is SemanticExpression.Local l && l.Id == clauseShared.Id ? ownClause : n)
                            : null;
                        catches.Add(clause with
                        {
                            Exception = ownClause,
                            Filter = rewrittenFilter,
                            Body = clause.Body with
                            {
                                Statements = clause.Body.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(clauseShared, ownClause, clause.Evidence), clause.Evidence))
                            }
                        });
                        changed = true;
                        continue;
                    }
                }

                catches.Add(clause);
            }

            return changed ? guarded with { Catches = catches.MoveToImmutable() } : mapped;
        }

        if (guarded.IsFinally || guarded.Exception is not { } shared)
        {
            return mapped;
        }

        // 子句声明本身也算一次提及。
        var within = StructuredExpressionWalk.CountLocals(guarded.Handler).GetValueOrDefault(shared.Id) + 1;
        if (mentions.GetValueOrDefault(shared.Id) <= within)
        {
            return mapped;
        }

        var own = fresh("e", guarded.Evidence) with { Type = shared.Type };
        return guarded with
        {
            Exception = own,
            Handler = guarded.Handler with
            {
                Statements = guarded.Handler.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(shared, own, guarded.Evidence), guarded.Evidence))
            }
        };
    }

    private static bool IsCaught(SemanticExpression node) =>
        StructuredCxxPersonality.IsCaughtException(node) || StructuredCxxPersonality.IsBeginCatch(node) || StructuredCxxPersonality.IsCaughtWrapper(node);

    private static bool IsUnwrappableOffsetZeroSource(SemanticExpression source) =>
        StructuredCxxPersonality.IsCaughtWrapper(source) || StructuredCxxPersonality.IsBeginCatch(source);

    private static SemanticExpression UnwrapWrapperOffsetZeroLoad(SemanticExpression node) =>
        StructuredCxxPersonality.TryOffsetZeroLoad(node, out var src) && IsUnwrappableOffsetZeroSource(src)
            ? StructuredCxxPersonality.CaughtException(node.Evidence)
            : node;

    private static SemanticExpression BindEvaluatedExpression(SemanticExpression expression, SemanticExpression.Local target)
    {
        var unwrapped = SemanticExpressionMap.MapEvaluated(expression, UnwrapWrapperOffsetZeroLoad);
        return SemanticExpressionMap.MapEvaluated(unwrapped, node => IsCaught(node) ? target : node);
    }

    private static SemanticStatement BindEvaluatedStatement(SemanticStatement statement, SemanticExpression.Local target)
    {
        var unwrapped = SemanticExpressionMap.MapEvaluated(statement, UnwrapWrapperOffsetZeroLoad);
        return SemanticExpressionMap.MapEvaluated(unwrapped, node => IsCaught(node) ? target : node);
    }

    private static StructuredStatement.Block BindEvaluatedBlock(StructuredStatement.Block block, SemanticExpression.Local target)
    {
        var unwrapped = StructuredExpressionMap.MapEvaluated(block, UnwrapWrapperOffsetZeroLoad);
        return StructuredExpressionMap.MapEvaluated(unwrapped, node => IsCaught(node) ? target : node);
    }

    /// <summary>内层先绑，handler 里还剩下的（包括夹在内层 try 体里的）就是这一层的异常。</summary>
    private static StructuredStatement BindInHandlers(StructuredStatement statement, Func<string, Evidence.EvidenceSet, SemanticExpression.Local> fresh)
    {
        if (statement is StructuredStatement.Block block)
        {
            return block with { Statements = [.. block.Statements.Select(item => BindInHandlers(item, fresh))] };
        }

        var mapped = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)BindInHandlers(child, fresh));
        if (mapped is not StructuredStatement.Try guarded)
        {
            return mapped;
        }

        if (!guarded.Catches.IsDefaultOrEmpty)
        {
            var changed = false;
            var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
            foreach (var clause in guarded.Catches)
            {
                var filterHasCaught = clause.Filter is { } f && SemanticExpressionWalk.Evaluated(f).Any(IsCaught);
                if (!filterHasCaught && !StructuredExpressionWalk.Evaluated(clause.Body).Any(IsCaught))
                {
                    catches.Add(clause);
                    continue;
                }

                var clauseLocal = clause.Exception ?? fresh("e", clause.Evidence);
                catches.Add(clause with
                {
                    Exception = clauseLocal,
                    Filter = clause.Filter is { } flt ? BindEvaluatedExpression(flt, clauseLocal) : null,
                    Body = BindEvaluatedBlock(clause.Body, clauseLocal)
                });
                changed = true;
            }

            return changed ? guarded with { Catches = catches.MoveToImmutable() } : mapped;
        }

        if (guarded.IsFinally || !StructuredExpressionWalk.Evaluated(guarded.Handler).Any(IsCaught))
        {
            return mapped;
        }

        var local = guarded.Exception ?? fresh("e", guarded.Evidence);
        return guarded with
        {
            Exception = local,
            Handler = BindEvaluatedBlock(guarded.Handler, local)
        };
    }

    /// <summary>
    /// 按结构化控制流可达性传播「哪个（或哪几个）退出 catch 块的异常到达当前程序点」：
    /// 不跨 <c>if/else</c> 兄弟臂、<c>switch</c> 兄弟臂、<c>try/catch</c> 兄弟子句或不可完成正常路径的语句（<c>return</c>/<c>throw</c>/<c>goto</c>/<c>break</c>/<c>continue</c>）泄漏，
    /// 沿循环/开关的 <c>break</c>/<c>continue</c> 与 <c>goto -&gt; label</c> 正确汇合，并将同时到达同一读点的多个 handler 归并到同一个 <c>caught</c> 局部。
    /// </summary>
    private sealed class Outside(
        Func<string, Evidence.EvidenceSet, SemanticExpression.Local> fresh)
    {
        private readonly Dictionary<string, HashSet<int>> _gotoTargets = new(StringComparer.Ordinal);
        private readonly Dictionary<StructuredStatement, HashSet<int>> _continueTargets =
            new(ReferenceEqualityComparer.Instance);
        private readonly Stack<HashSet<int>> _breakStack = [];
        private readonly Stack<HashSet<int>> _continueStack = [];
        private readonly HashSet<int> _enclosingCatchIds = [];
        private readonly Dictionary<int, int> _unionParent = [];
        private readonly Dictionary<int, Evidence.EvidenceSet> _handlerEvidence = [];
        private IReadOnlyDictionary<int, SemanticExpression.Local>? _groupLocals;
        private int _next;
        private bool _changed;

        public HashSet<int> UsedHandlers { get; } = [];

        public void Analyze(StructuredStatement.Block root)
        {
            for (var round = 0; round < 8; round++)
            {
                _next = 0;
                _changed = false;
                _ = Visit(root, ImmutableHashSet<int>.Empty);
                if (!_changed)
                {
                    break;
                }
            }
        }

        public Dictionary<int, SemanticExpression.Local> AllocateGroupLocals()
        {
            var allocated = new Dictionary<int, SemanticExpression.Local>();
            foreach (var id in UsedHandlers)
            {
                var root = Find(id);
                if (!allocated.ContainsKey(root))
                {
                    var ev = _handlerEvidence.TryGetValue(root, out var e)
                        ? e
                        : _handlerEvidence.GetValueOrDefault(id, Evidence.EvidenceSet.Empty);
                    allocated[root] = fresh("caught", ev);
                }
            }

            var result = new Dictionary<int, SemanticExpression.Local>();
            foreach (var id in UsedHandlers)
            {
                result[id] = allocated[Find(id)];
            }

            return result;
        }

        public StructuredStatement Rewrite(
            StructuredStatement statement,
            IReadOnlyDictionary<int, SemanticExpression.Local> groupLocals)
        {
            _groupLocals = groupLocals;
            _next = 0;
            _changed = false;
            return Visit(statement, ImmutableHashSet<int>.Empty).Statement;
        }

        private int Find(int id)
        {
            if (!_unionParent.TryGetValue(id, out var parent))
            {
                _unionParent[id] = id;
                return id;
            }

            if (parent != id)
            {
                parent = Find(parent);
                _unionParent[id] = parent;
            }

            return parent;
        }

        private void UnionGroup(ImmutableHashSet<int> handlers)
        {
            if (handlers.IsEmpty)
            {
                return;
            }

            var first = -1;
            foreach (var id in handlers)
            {
                UsedHandlers.Add(id);
                if (first < 0)
                {
                    first = id;
                    continue;
                }

                var ra = Find(first);
                var rb = Find(id);
                if (ra != rb)
                {
                    _unionParent[rb] = ra;
                }
            }
        }

        private SemanticExpression.Local? ResolveLocal(ImmutableHashSet<int> active)
        {
            if (active.IsEmpty)
            {
                return null;
            }

            if (_groupLocals is null)
            {
                UnionGroup(active);
                return null;
            }

            foreach (var id in active)
            {
                if (_groupLocals.TryGetValue(id, out var local))
                {
                    return local;
                }
            }

            return null;
        }

        private SemanticExpression RewriteExpr(SemanticExpression expr, ImmutableHashSet<int> active)
        {
            if (active.IsEmpty || !SemanticExpressionWalk.Evaluated(expr).Any(IsCaught))
            {
                return expr;
            }

            var local = ResolveLocal(active);
            return local is null ? expr : BindEvaluatedExpression(expr, local);
        }

        private SemanticStatement RewriteStmt(SemanticStatement stmt, ImmutableHashSet<int> active)
        {
            if (active.IsEmpty || !SemanticExpressionWalk.Evaluated(stmt).Any(IsCaught))
            {
                return stmt;
            }

            var local = ResolveLocal(active);
            return local is null ? stmt : BindEvaluatedStatement(stmt, local);
        }

        private static bool AddAll(HashSet<int> destination, ImmutableHashSet<int> items, IReadOnlySet<int> extra)
        {
            var added = false;
            foreach (var id in items)
            {
                added |= destination.Add(id);
            }

            foreach (var id in extra)
            {
                added |= destination.Add(id);
            }

            return added;
        }

        private HashSet<int> GetGotoSet(string label)
        {
            if (!_gotoTargets.TryGetValue(label, out var set))
            {
                _gotoTargets[label] = set = [];
            }

            return set;
        }

        private HashSet<int> GetContinueSet(StructuredStatement loop)
        {
            if (!_continueTargets.TryGetValue(loop, out var set))
            {
                _continueTargets[loop] = set = [];
            }

            return set;
        }

        private (StructuredStatement Statement, ImmutableHashSet<int> Out) Visit(
            StructuredStatement statement,
            ImmutableHashSet<int> active)
        {
            switch (statement)
            {
                case StructuredStatement.Block block:
                {
                    var current = active;
                    var items = new List<StructuredStatement>(block.Statements.Length);
                    var changed = false;
                    foreach (var item in block.Statements)
                    {
                        var (rewrittenItem, nextOut) = Visit(item, current);
                        changed |= !ReferenceEquals(rewrittenItem, item);
                        items.Add(rewrittenItem);
                        current = nextOut;
                    }

                    return (changed ? block with { Statements = [.. items] } : block, current);
                }
                case StructuredStatement.Label label:
                {
                    if (_gotoTargets.TryGetValue(label.Name, out var arriving) && arriving.Count > 0)
                    {
                        active = active.Union(arriving);
                    }

                    return (label, active);
                }
                case StructuredStatement.Goto jump:
                {
                    if (!active.IsEmpty || _enclosingCatchIds.Count > 0)
                    {
                        _changed |= AddAll(GetGotoSet(jump.TargetLabel), active, _enclosingCatchIds);
                    }

                    return (jump, ImmutableHashSet<int>.Empty);
                }
                case StructuredStatement.GotoCase gotoCase:
                {
                    var mappedVal = gotoCase.CaseValue is { } cv ? RewriteExpr(cv, active) : null;
                    var next = ReferenceEquals(mappedVal, gotoCase.CaseValue)
                        ? gotoCase
                        : gotoCase with { CaseValue = mappedVal };
                    return (next, ImmutableHashSet<int>.Empty);
                }
                case StructuredStatement.Break:
                {
                    if (_breakStack.Count > 0 && (!active.IsEmpty || _enclosingCatchIds.Count > 0))
                    {
                        _changed |= AddAll(_breakStack.Peek(), active, _enclosingCatchIds);
                    }

                    return (statement, ImmutableHashSet<int>.Empty);
                }
                case StructuredStatement.Continue:
                {
                    if (_continueStack.Count > 0 && (!active.IsEmpty || _enclosingCatchIds.Count > 0))
                    {
                        _changed |= AddAll(_continueStack.Peek(), active, _enclosingCatchIds);
                    }

                    return (statement, ImmutableHashSet<int>.Empty);
                }
                case StructuredStatement.Semantic plain:
                {
                    var mappedSem = RewriteStmt(plain.Statement, active);
                    var next = ReferenceEquals(mappedSem, plain.Statement)
                        ? plain
                        : plain with { Statement = mappedSem };
                    var outActive = StructuredContinuation.CanCompleteNormally(next)
                        ? active
                        : ImmutableHashSet<int>.Empty;
                    return (next, outActive);
                }
                case StructuredStatement.If branch:
                {
                    var cond = RewriteExpr(branch.Condition, active);
                    var (thenStmt, thenOut) = Visit(branch.Then, active);
                    var elseBlock = branch.Else;
                    ImmutableHashSet<int> elseOut;
                    if (branch.Else is { } otherwise)
                    {
                        var (elseStmt, eOut) = Visit(otherwise, active);
                        elseBlock = (StructuredStatement.Block)elseStmt;
                        elseOut = eOut;
                    }
                    else
                    {
                        elseOut = active;
                    }

                    var next = ReferenceEquals(cond, branch.Condition)
                        && ReferenceEquals(thenStmt, branch.Then)
                        && ReferenceEquals(elseBlock, branch.Else)
                            ? branch
                            : branch with
                            {
                                Condition = cond,
                                Then = (StructuredStatement.Block)thenStmt,
                                Else = elseBlock
                            };
                    return (next, thenOut.Union(elseOut));
                }
                case StructuredStatement.While loop:
                {
                    var loopCont = GetContinueSet(loop);
                    var loopEntry = active.Union(loopCont);
                    var cond = RewriteExpr(loop.Condition, loopEntry);
                    var loopBreak = new HashSet<int>();
                    var bodyCont = new HashSet<int>();
                    _breakStack.Push(loopBreak);
                    _continueStack.Push(bodyCont);
                    var (bodyStmt, bodyOut) = Visit(loop.Body, loopEntry);
                    _continueStack.Pop();
                    _breakStack.Pop();
                    _changed |= AddAll(loopCont, bodyOut, bodyCont);
                    var next = ReferenceEquals(cond, loop.Condition) && ReferenceEquals(bodyStmt, loop.Body)
                        ? loop
                        : loop with { Condition = cond, Body = (StructuredStatement.Block)bodyStmt };
                    var outActive = IsTrueConstant(cond)
                        ? loopBreak.ToImmutableHashSet()
                        : loopEntry.Union(loopBreak);
                    return (next, outActive);
                }
                case StructuredStatement.DoWhile loop:
                {
                    var loopCont = GetContinueSet(loop);
                    var loopEntry = active.Union(loopCont);
                    var loopBreak = new HashSet<int>();
                    var bodyCont = new HashSet<int>();
                    _breakStack.Push(loopBreak);
                    _continueStack.Push(bodyCont);
                    var (bodyStmt, bodyOut) = Visit(loop.Body, loopEntry);
                    _continueStack.Pop();
                    _breakStack.Pop();
                    var condIn = bodyOut.Union(bodyCont);
                    var cond = RewriteExpr(loop.Condition, condIn);
                    _changed |= AddAll(loopCont, condIn, ImmutableHashSet<int>.Empty);
                    var next = ReferenceEquals(cond, loop.Condition) && ReferenceEquals(bodyStmt, loop.Body)
                        ? loop
                        : loop with { Body = (StructuredStatement.Block)bodyStmt, Condition = cond };
                    var outActive = IsTrueConstant(cond)
                        ? loopBreak.ToImmutableHashSet()
                        : condIn.Union(loopBreak);
                    return (next, outActive);
                }
                case StructuredStatement.For loop:
                {
                    var init = RewriteStmt(loop.Initializer, active) as SemanticStatement.Assign ?? loop.Initializer;
                    var extraInits = loop.ExtraInitializers.IsDefaultOrEmpty
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(e => RewriteStmt(e, active) as SemanticStatement.Assign ?? e)];
                    var loopCont = GetContinueSet(loop);
                    var loopEntry = active.Union(loopCont);
                    var cond = RewriteExpr(loop.Condition, loopEntry);
                    var loopBreak = new HashSet<int>();
                    var bodyCont = new HashSet<int>();
                    _breakStack.Push(loopBreak);
                    _continueStack.Push(bodyCont);
                    var (bodyStmt, bodyOut) = Visit(loop.Body, loopEntry);
                    _continueStack.Pop();
                    _breakStack.Pop();
                    var iterIn = bodyOut.Union(bodyCont);
                    var iter = RewriteStmt(loop.Iterator, iterIn) as SemanticStatement.Assign ?? loop.Iterator;
                    var extraIters = loop.ExtraIterators.IsDefaultOrEmpty
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(e => RewriteStmt(e, iterIn) as SemanticStatement.Assign ?? e)];
                    _changed |= AddAll(loopCont, iterIn, ImmutableHashSet<int>.Empty);
                    var next = loop with
                    {
                        Initializer = init,
                        ExtraInitializers = extraInits,
                        Condition = cond,
                        Iterator = iter,
                        ExtraIterators = extraIters,
                        Body = (StructuredStatement.Block)bodyStmt
                    };
                    var outActive = IsTrueConstant(cond)
                        ? loopBreak.ToImmutableHashSet()
                        : loopEntry.Union(loopBreak);
                    return (next, outActive);
                }
                case StructuredStatement.ForEach loop:
                {
                    var coll = RewriteExpr(loop.Collection, active);
                    var loopCont = GetContinueSet(loop);
                    var loopEntry = active.Union(loopCont);
                    var loopBreak = new HashSet<int>();
                    var bodyCont = new HashSet<int>();
                    _breakStack.Push(loopBreak);
                    _continueStack.Push(bodyCont);
                    var (bodyStmt, bodyOut) = Visit(loop.Body, loopEntry);
                    _continueStack.Pop();
                    _breakStack.Pop();
                    _changed |= AddAll(loopCont, bodyOut, bodyCont);
                    var next = ReferenceEquals(coll, loop.Collection) && ReferenceEquals(bodyStmt, loop.Body)
                        ? loop
                        : loop with { Collection = coll, Body = (StructuredStatement.Block)bodyStmt };
                    return (next, loopEntry.Union(loopBreak));
                }
                case StructuredStatement.Using scope:
                {
                    var init = RewriteExpr(scope.Initializer, active);
                    var (bodyStmt, bodyOut) = Visit(scope.Body, active);
                    var next = ReferenceEquals(init, scope.Initializer) && ReferenceEquals(bodyStmt, scope.Body)
                        ? scope
                        : scope with { Initializer = init, Body = (StructuredStatement.Block)bodyStmt };
                    return (next, bodyOut);
                }
                case StructuredStatement.Switch selection:
                {
                    var sel = RewriteExpr(selection.Selector, active);
                    var switchBreak = new HashSet<int>();
                    _breakStack.Push(switchBreak);
                    var outActive = (!selection.Default.Statements.IsEmpty || selection.Cases.Any(c => c.IncludesDefault))
                        ? ImmutableHashSet<int>.Empty
                        : active;
                    var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                    foreach (var arm in selection.Cases)
                    {
                        var matches = arm.Matches.IsDefaultOrEmpty
                            ? arm.Matches
                            : [.. arm.Matches.Select(m => RewriteExpr(m, active))];
                        var (armStmt, armOut) = Visit(arm.Body, active);
                        outActive = outActive.Union(armOut);
                        cases.Add(arm with { Matches = matches, Body = (StructuredStatement.Block)armStmt });
                    }

                    var (defStmt, defOut) = Visit(selection.Default, active);
                    _breakStack.Pop();
                    outActive = outActive.Union(defOut).Union(switchBreak);
                    var next = selection with
                    {
                        Selector = sel,
                        Cases = cases.MoveToImmutable(),
                        Default = (StructuredStatement.Block)defStmt
                    };
                    return (next, outActive);
                }
                case StructuredStatement.Try guarded:
                {
                    var (bodyStmt, bodyOut) = Visit(guarded.Body, active);
                    var body = (StructuredStatement.Block)bodyStmt;
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        var catchesOut = ImmutableHashSet<int>.Empty;
                        var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                        foreach (var clause in guarded.Catches)
                        {
                            var filter = clause.Filter is { } f ? RewriteExpr(f, active) : null;
                            var handlerId = _next++;
                            _handlerEvidence[handlerId] = clause.Evidence;
                            _enclosingCatchIds.Add(handlerId);
                            var (clauseStmt, rawClauseOut) = Visit(clause.Body, active);
                            _enclosingCatchIds.Remove(handlerId);
                            var clauseBody = (StructuredStatement.Block)clauseStmt;
                            var canFallOut = StructuredContinuation.CanCompleteNormally(clauseBody);
                            if (canFallOut)
                            {
                                catchesOut = catchesOut.Union(rawClauseOut).Add(handlerId);
                            }

                            var updatedClause = clause with { Filter = filter, Body = clauseBody };
                            if (_groupLocals is not null && _groupLocals.TryGetValue(handlerId, out var sharedLocal))
                            {
                                var inner = clause.Exception ?? fresh("e", clause.Evidence);
                                updatedClause = updatedClause with
                                {
                                    Exception = inner,
                                    Body = clauseBody with
                                    {
                                        Statements = clauseBody.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(sharedLocal, inner, clause.Evidence), clause.Evidence))
                                    }
                                };
                            }

                            catches.Add(updatedClause);
                        }

                        var finIn = bodyOut.Union(catchesOut);
                        var fin = guarded.Finally;
                        var tryOut = finIn;
                        if (guarded.Finally is { } fBlock)
                        {
                            var (finStmt, finOut) = Visit(fBlock, finIn);
                            fin = (StructuredStatement.Block)finStmt;
                            tryOut = finOut;
                        }

                        return (guarded with { Body = body, Catches = catches.MoveToImmutable(), Finally = fin }, tryOut);
                    }

                    StructuredStatement.Block handler;
                    var handlerOut = ImmutableHashSet<int>.Empty;
                    var updatedGuarded = guarded with { Body = body };
                    if (guarded.IsFinally || guarded.IsFault)
                    {
                        var (hStmt, hOut) = Visit(guarded.Handler, bodyOut);
                        handler = (StructuredStatement.Block)hStmt;
                        handlerOut = hOut;
                        updatedGuarded = updatedGuarded with { Handler = handler };
                    }
                    else
                    {
                        var handlerId = _next++;
                        _handlerEvidence[handlerId] = guarded.Evidence;
                        _enclosingCatchIds.Add(handlerId);
                        var (hStmt, rawHandlerOut) = Visit(guarded.Handler, active);
                        _enclosingCatchIds.Remove(handlerId);
                        handler = (StructuredStatement.Block)hStmt;
                        var canFallOut = StructuredContinuation.CanCompleteNormally(handler);
                        if (canFallOut)
                        {
                            handlerOut = rawHandlerOut.Add(handlerId);
                        }

                        updatedGuarded = updatedGuarded with { Handler = handler };
                        if (_groupLocals is not null && _groupLocals.TryGetValue(handlerId, out var sharedLocal))
                        {
                            var inner = guarded.Exception ?? fresh("e", guarded.Evidence);
                            updatedGuarded = updatedGuarded with
                            {
                                Exception = inner,
                                Handler = handler with
                                {
                                    Statements = handler.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(sharedLocal, inner, guarded.Evidence), guarded.Evidence))
                                }
                            };
                        }
                    }

                    var extraIn = guarded.IsFinally ? handlerOut : bodyOut.Union(handlerOut);
                    var extraOut = extraIn;
                    if (guarded.Finally is { } ef && !ReferenceEquals(ef, guarded.Handler))
                    {
                        var (efStmt, efOut) = Visit(ef, extraIn);
                        updatedGuarded = updatedGuarded with { Finally = (StructuredStatement.Block)efStmt };
                        extraOut = efOut;
                    }

                    return (updatedGuarded, extraOut);
                }
                default:
                    return (statement, active);
            }
        }

        private static bool IsTrueConstant(SemanticExpression condition) =>
            condition is SemanticExpression.Constant { Value: true }
            || (condition is SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong } constant
                && Semantics.SemanticConstants.TryInt64(constant, out var value)
                && value != 0);
    }
}
