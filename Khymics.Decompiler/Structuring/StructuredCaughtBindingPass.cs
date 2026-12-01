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
                var targets = new HashSet<int>();
                new Outside(targets, null).Visit(bound);
                if (targets.Count > 0)
                {
                    bound = (StructuredStatement.Block)new Outside(targets, Fresh).Visit(bound);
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
                    Filter = clause.Filter is { } flt ? SemanticExpressionMap.MapEvaluated(flt, node => IsCaught(node) ? clauseLocal : node) : null,
                    Body = StructuredExpressionMap.MapEvaluated(clause.Body, node => IsCaught(node) ? clauseLocal : node)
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
            Handler = StructuredExpressionMap.MapEvaluated(guarded.Handler, node => IsCaught(node) ? local : node)
        };
    }

    /// <summary>按文档顺序走，把 handler 外的读接到前面最近一个能走出来的 handler 上。<paramref name="fresh"/> 为空时只记下哪些 try（按完成顺序编号）被读到。</summary>
    private sealed class Outside(HashSet<int> targets, Func<string, Evidence.EvidenceSet, SemanticExpression.Local>? fresh)
    {
        private int _next;
        private int _last = -1;
        private SemanticExpression.Local? _lastLocal;

        public StructuredStatement Visit(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Block block)
            {
                var items = new List<StructuredStatement>(block.Statements.Length);
                foreach (var item in block.Statements)
                {
                    items.Add(Visit(item));
                }

                return block with { Statements = [.. items] };
            }

            if (statement is StructuredStatement.Try guarded)
            {
                var body = (StructuredStatement.Block)Visit(guarded.Body);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        var clauseBody = (StructuredStatement.Block)Visit(clause.Body);
                        var updatedClause = clause with { Body = clauseBody };
                        if (!Exits(clauseBody))
                        {
                            _last = _next++;
                            _lastLocal = null;
                            if (fresh is not null && targets.Contains(_last))
                            {
                                var inner = clause.Exception ?? fresh("e", clause.Evidence);
                                _lastLocal = fresh("caught", clause.Evidence);
                                updatedClause = updatedClause with
                                {
                                    Exception = inner,
                                    Body = clauseBody with
                                    {
                                        Statements = clauseBody.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(_lastLocal, inner, clause.Evidence), clause.Evidence))
                                    }
                                };
                            }
                        }

                        catches.Add(updatedClause);
                    }

                    var fin = guarded.Finally is { } f ? (StructuredStatement.Block)Visit(f) : null;
                    return guarded with { Body = body, Catches = catches.MoveToImmutable(), Finally = fin };
                }

                var handler = (StructuredStatement.Block)Visit(guarded.Handler);
                var extraFin = guarded.Finally is { } ef ? (StructuredStatement.Block)Visit(ef) : null;
                var rewritten = guarded with { Body = body, Handler = handler, Finally = extraFin };
                if (guarded.IsFinally || Exits(handler))
                {
                    return rewritten;
                }

                _last = _next++;
                _lastLocal = null;
                if (fresh is not null && targets.Contains(_last))
                {
                    var inner = guarded.Exception ?? fresh("e", guarded.Evidence);
                    _lastLocal = fresh("caught", guarded.Evidence);
                    rewritten = rewritten with
                    {
                        Exception = inner,
                        Handler = handler with
                        {
                            Statements = handler.Statements.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Assign(_lastLocal, inner, guarded.Evidence), guarded.Evidence))
                        }
                    };
                }

                return rewritten;
            }

            var mapped = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)Visit(child));
            switch (mapped)
            {
                case StructuredStatement.Semantic plain:
                    return Bound(plain, plain.Statement is var semantic && SemanticExpressionWalk.Evaluated(semantic).Any(IsCaught));
                case StructuredStatement.If branch when SemanticExpressionWalk.Evaluated(branch.Condition).Any(IsCaught):
                    Note();
                    return _lastLocal is { } test ? branch with { Condition = SemanticExpressionMap.MapEvaluated(branch.Condition, node => IsCaught(node) ? test : node) } : branch;
                default:
                    return mapped;
            }
        }

        private StructuredStatement Bound(StructuredStatement.Semantic plain, bool uses)
        {
            if (!uses)
            {
                return plain;
            }

            Note();
            return _lastLocal is { } local ? plain with { Statement = SemanticExpressionMap.MapEvaluated(plain.Statement, node => IsCaught(node) ? local : node) } : plain;
        }

        private void Note()
        {
            if (_last >= 0 && fresh is null)
            {
                targets.Add(_last);
            }
        }

        private static bool Exits(StructuredStatement.Block handler) =>
            handler.Statements.LastOrDefault() is StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw };
    }
}
