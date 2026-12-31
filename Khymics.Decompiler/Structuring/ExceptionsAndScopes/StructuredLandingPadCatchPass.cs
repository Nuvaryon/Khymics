using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 fallback / 半归约留下的「每臂一个 try + goto 落地点」收成源码里的
/// 一个 <c>try/catch</c>，并剥掉 Itanium personality。
///
/// il2cpp（2020–6000）把托管 catch 编成 <c>catch (Il2CppExceptionWrapper&amp;)</c>。
/// clang 给 try 里每次 invoke 各发一个落地点蹦床，goto 形态就变成
/// <c>switch { case: try { … } catch { goto L; } } L: if (sel!=1) rethrow; else begin_catch; …</c>。
/// 源码是包住整个 switch 的一个 try。选择子只认 leftover 整数局部，
/// 不把用户的 <c>arr[i] == 1</c> / <c>field == 1</c> 当成 personality。
/// 不绑脚本、类型名或 Unity 版本。
/// </summary>
public sealed class StructuredLandingPadCatchPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var run = new StructuredLandingPadCatchPass
        {
            t_method = body,
            t_numbering = new StructuredLocalNumbering(body)
        };
        return run.RewriteBlock(body);
    }

    /// <summary>进来时的整个方法体：判 catch 变量在处理器外面还有没有读（见 <see cref="ReadOutside"/>）。</summary>
    private StructuredStatement.Block? t_method;

    private StructuredLocalNumbering? t_numbering;

    /// <param name="handler">这一块在 catch 处理器里面（见 <see cref="FoldPersonality"/>）。</param>
    private StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, bool handler = false)
    {
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(block.Statements.Select(statement => RewriteNested(statement, handler))))
            .Statements
            .ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (TryLiftFrom(block, statements, index, out var rewritten, out var consumed)
                || TryLiftFromLinear(block, statements, index, out rewritten, out consumed)
                || TryAbsorbTrailingHandler(block, statements, index, out rewritten, out consumed)
                || TryCollapseEndCatchPad(statements, index, out rewritten, out consumed)
                || TryUnwrapThrowPad(statements, index, out rewritten, out consumed)
                || TryCollapsePersonalityTry(statements, index, out rewritten, out consumed))
            {
                // 内层已经先把 try{end_catch;goto} 收成 goto 时，前一句
                // begin_catch 会落单。它仍是脚手架，不是用户绑定。
                if (rewritten.Count > 0
                    && rewritten[0] is StructuredStatement.Goto
                    && output.Count > 0
                    && IsBeginCatchStatement(output[^1]))
                {
                    output.RemoveAt(output.Count - 1);
                }

                output.AddRange(rewritten);
                index = consumed;
                continue;
            }

            output.Add(FoldPersonality(statements[index], handler));
        }

        DropOrphanBeginCatchBeforeGoto(output);
        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 内层先把 end_catch 蹦床收成 goto 之后，前一句
    /// <c>x = begin_catch</c> 会落单。局部后面没人读就是脚手架。
    /// </summary>
    private static void DropOrphanBeginCatchBeforeGoto(List<StructuredStatement> statements)
    {
        for (var index = 0; index < statements.Count - 1; index++)
        {
            if (!IsBeginCatchStatement(statements[index])
                || statements[index + 1] is not StructuredStatement.Goto
                || statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                }
                && statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                })
            {
                continue;
            }

            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assigned
                    }
                }
                && RestReadsLocal(statements, index + 1, assigned.Id))
            {
                continue;
            }

            statements.RemoveAt(index);
            index--;
        }
    }

    private static bool RestReadsLocal(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var written },
                        Value: var assigned
                    }
                }
                && written == localId
                && !UsesLocal(assigned, localId))
            {
                return false;
            }

            if (IsLocalRead(statements[index], localId, skipBinding: false))
            {
                return true;
            }
        }

        return false;
    }

    private StructuredStatement RewriteNested(StructuredStatement statement, bool handler) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, handler),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, handler),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, handler) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, handler) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, handler) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, handler) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, handler) },
            StructuredStatement.Using resource => resource with { Body = RewriteBlock(resource.Body, handler) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, handler) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, handler)
            },
            // 已经收成 finally 或已拆成多 catch / finally 组合的 try：分别递归各子块，不覆盖已建好的多 catch 结构。
            StructuredStatement.Try guarded when guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null => guarded with
            {
                Body = RewriteBlock(guarded.Body, handler),
                Handler = RewriteBlock(guarded.Handler, guarded.IsFinally || guarded.IsFault ? handler : true),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(StripPersonality(c.Body, handler: true), handler: true) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, handler) : null
            },
            StructuredStatement.Try guarded when TryUnwrapThrowTry(guarded, out var unwrapped) =>
                unwrapped,
            StructuredStatement.Try guarded => BindTry(
                RewriteBlock(guarded.Body, handler),
                RewriteBlock(StripPersonality(guarded.Handler, handler: true), handler: true),
                guarded.Evidence,
                guarded.Exception,
                guarded.CatchType),
            _ => statement
        };

    /// <summary>
    /// 没有 jump table 时，clang 仍按调用点各发一个
    /// <c>try { … } catch { [局部拷贝;] goto L }</c>。源码是包住这几句的一个 try。
    /// 中间仅允许不会抛的局部声明 / 非调用赋值或包含同目标的子块；若最后一段 try 与标签之间是已终结的正常收尾，
    /// 保留在提出来的 try 后面。
    /// </summary>
    private bool TryLiftFromLinear(
        StructuredStatement.Block enclosingBlock,
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Try first
            || !IsCatchGotoWithSetup(first, out var label, out var firstPrefix))
        {
            return false;
        }

        var tryBody = new List<StructuredStatement>();
        var pendingBetween = new List<StructuredStatement>();
        var prefixes = new List<SemanticStatement.Assign>();
        if (!AddPrefixes(prefixes, firstPrefix))
        {
            return false;
        }

        tryBody.AddRange(first.Body.Statements);
        var cursor = start + 1;
        var sawTry = true;
        while (cursor < statements.Count)
        {
            var curStmt = statements[cursor];
            if (curStmt is StructuredStatement.Label { Name: var lbl })
            {
                if (lbl == label)
                {
                    break;
                }

                return false;
            }

            if (curStmt is StructuredStatement.Try guarded
                && IsCatchGotoWithSetup(guarded, out var next, out var nextPrefix)
                && next == label)
            {
                if (!pendingBetween.All(IsNonThrowingBetweenLinear) || !AddPrefixes(prefixes, nextPrefix))
                {
                    return false;
                }

                tryBody.AddRange(pendingBetween);
                pendingBetween.Clear();
                tryBody.AddRange(guarded.Body.Statements);
                sawTry = true;
                cursor++;
                continue;
            }

            if (TryUnwrapNestedCatchGoto(curStmt, label, prefixes, out var unwrapped, out var foundTarget))
            {
                if (foundTarget)
                {
                    if (!pendingBetween.All(IsNonThrowingBetweenLinear))
                    {
                        return false;
                    }

                    tryBody.AddRange(pendingBetween);
                    pendingBetween.Clear();
                    tryBody.Add(unwrapped);
                    sawTry = true;
                    cursor++;
                    continue;
                }
            }

            pendingBetween.Add(curStmt);
            cursor++;
        }

        if (!sawTry
            || cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.Label { Name: var found }
            || found != label)
        {
            return false;
        }

        // 若最后一个同目标 try 之后、label 之前还有未并入 tryBody 的语句：
        // 仅允许全部是不抛噪声（并入 tryBody），或是一个绝不落入 label 的已终结正常收尾（留在 try 后面）。
        var postTryTail = new List<StructuredStatement>();
        if (pendingBetween.Count > 0)
        {
            if (pendingBetween.All(IsBetweenNoise))
            {
                // 纯不可见噪声，跳过即可。
            }
            else if (pendingBetween.All(s => CollectLabels(s).Count == 0)
                && !StructuredContinuation.CanCompleteNormally(StructuredStatementFactory.Block(pendingBetween)))
            {
                postTryTail.AddRange(pendingBetween);
            }
            else
            {
                return false;
            }
        }

        var handler = new List<StructuredStatement>();
        var last = cursor;
        var absorbed = new HashSet<string>(StringComparer.Ordinal) { label };
        for (var index = cursor + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label)
            {
                break;
            }

            handler.Add(statements[index]);
            last = index;
        }

        // 普通合并点也会被标成 B*。只有落地点（选择子 / begin_catch /
        // personality）才能收——否则会把后面整段用户代码吞进 catch。
        if (!LooksLikeLandingPad(handler))
        {
            return false;
        }

        // 先计算紧随其后的尾部 personality 吸收范围，再检查该整体范围之外（以及保留在 try 后的 postTryTail 内）是否还有 goto 指向被吞并标签。
        last = AbsorbTrailingPersonality(statements, last, absorbed);
        if (postTryTail.Any(s => CountGotosTo(s, absorbed, excluded: null) > 0)
            || HasExternalGoto(enclosingBlock, statements, start, last, absorbed))
        {
            return false;
        }

        var tryBlock = StructuredStatementFactory.Block(tryBody);
        var hoistedPrefix = new List<StructuredStatement>();
        if (prefixes.Count > 0)
        {
            if (CanHoistPrefixesBeforeTry(prefixes, tryBlock, start, enclosingBlock))
            {
                foreach (var p in prefixes)
                {
                    hoistedPrefix.Add(new StructuredStatement.Semantic(p, p.Evidence));
                }
            }
            else if (!PrefixesSafeInHandler(prefixes, tryBlock))
            {
                return false;
            }
            else
            {
                handler.InsertRange(0, prefixes.Select(p => (StructuredStatement)new StructuredStatement.Semantic(p, p.Evidence)));
            }
        }

        DropGotosTo(handler, absorbed);
        var catchBody = StripPersonality(
            FoldPersonalityBlock(StructuredStatementFactory.Block(handler)),
            handler: true);
        rewritten.AddRange(hoistedPrefix);
        rewritten.Add(BindTry(
            tryBlock,
            catchBody,
            first.Evidence));
        rewritten.AddRange(postTryTail);
        consumed = last;
        return true;
    }

    private bool TryAbsorbTrailingHandler(
        StructuredStatement.Block enclosingBlock,
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Try guarded
            || guarded.IsFinally
            || guarded.IsFault
            || !guarded.Catches.IsDefaultOrEmpty
            || guarded.Finally is not null
            || !StructuredCompilerCheck.IsEmpty(guarded.Handler)
            || StructuredContinuation.CanCompleteNormally(guarded.Body))
        {
            return false;
        }

        var cursor = start + 1;
        while (cursor < statements.Count && StructuredContinuation.IsInvisible(statements[cursor]))
        {
            cursor++;
        }

        if (cursor >= statements.Count || statements[cursor] is StructuredStatement.Label)
        {
            return false;
        }

        var handler = new List<StructuredStatement>();
        var last = cursor - 1;
        for (var index = cursor; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label)
            {
                break;
            }

            handler.Add(statements[index]);
            last = index;
        }

        if (handler.Count == 0)
        {
            return false;
        }

        var handlerBlock = StructuredStatementFactory.Block(handler);
        if (!ContainsBeginCatch(handlerBlock) && !ContainsCaughtBinding(handlerBlock))
        {
            return false;
        }

        var absorbed = new HashSet<string>(StringComparer.Ordinal);
        last = AbsorbTrailingPersonality(statements, last, absorbed);
        if (HasExternalGoto(enclosingBlock, statements, start, last, absorbed))
        {
            return false;
        }

        DropGotosTo(handler, absorbed);
        var catchBody = StripPersonality(
            FoldPersonalityBlock(StructuredStatementFactory.Block(handler)),
            handler: true);
        rewritten.Add(BindTry(guarded.Body, catchBody, guarded.Evidence));
        consumed = last;
        return true;
    }

    private static bool IsCatchGotoWithSetup(
        StructuredStatement.Try guarded,
        out string label,
        out List<SemanticStatement.Assign> prefixes)
    {
        label = "";
        prefixes = [];
        if (guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null)
        {
            return false;
        }

        string? found = null;
        foreach (var statement in guarded.Handler.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement) || statement is StructuredStatement.Label)
            {
                continue;
            }

            if (found is null
                && statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef },
                        Value: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                            or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
                            or SemanticExpression.Constant
                    } assign
                })
            {
                prefixes.Add(assign);
                continue;
            }

            if (statement is StructuredStatement.Goto jump)
            {
                if (found is not null && found != jump.TargetLabel)
                {
                    return false;
                }

                found = jump.TargetLabel;
                continue;
            }

            return false;
        }

        if (found is null)
        {
            return false;
        }

        label = found;
        return true;
    }

    private static bool AddPrefixes(List<SemanticStatement.Assign> target, List<SemanticStatement.Assign> incoming)
    {
        foreach (var assign in incoming)
        {
            var id = ((SemanticExpression.Local)assign.Target).Id;
            var existing = target.FirstOrDefault(a => ((SemanticExpression.Local)a.Target).Id == id);
            if (existing is not null)
            {
                if (StructuredDump.Key(new StructuredStatement.Semantic(existing, existing.Evidence))
                    != StructuredDump.Key(new StructuredStatement.Semantic(assign, assign.Evidence)))
                {
                    return false;
                }

                continue;
            }

            target.Add(assign);
        }

        return true;
    }

    private static bool TryUnwrapNestedCatchGoto(
        StructuredStatement statement,
        string label,
        List<SemanticStatement.Assign> prefixes,
        out StructuredStatement unwrapped,
        out bool foundTarget)
    {
        unwrapped = statement;
        foundTarget = false;
        switch (statement)
        {
            case StructuredStatement.Try guarded
                when IsCatchGotoWithSetup(guarded, out var target, out var nestedPrefix) && target == label:
                if (!AddPrefixes(prefixes, nestedPrefix))
                {
                    return false;
                }

                unwrapped = guarded.Body;
                foundTarget = true;
                return true;

            case StructuredStatement.Block block:
            {
                var items = new List<StructuredStatement>(block.Statements.Length);
                var any = false;
                foreach (var item in block.Statements)
                {
                    if (!TryUnwrapNestedCatchGoto(item, label, prefixes, out var mappedItem, out var itemFound))
                    {
                        return false;
                    }

                    any |= itemFound;
                    if (mappedItem is StructuredStatement.Block innerBlock)
                    {
                        items.AddRange(innerBlock.Statements);
                    }
                    else
                    {
                        items.Add(mappedItem);
                    }
                }

                unwrapped = StructuredStatementFactory.Block(items);
                foundTarget = any;
                return true;
            }

            case StructuredStatement.If conditional:
            {
                if (!TryUnwrapNestedCatchGoto(conditional.Then, label, prefixes, out var thenMapped, out var thenFound))
                {
                    return false;
                }

                StructuredStatement.Block? elseMapped = null;
                var elseFound = false;
                if (conditional.Else is { } otherwise)
                {
                    if (!TryUnwrapNestedCatchGoto(otherwise, label, prefixes, out var eMapped, out elseFound))
                    {
                        return false;
                    }

                    elseMapped = eMapped as StructuredStatement.Block ?? StructuredStatementFactory.Block([eMapped]);
                }

                unwrapped = conditional with
                {
                    Then = thenMapped as StructuredStatement.Block ?? StructuredStatementFactory.Block([thenMapped]),
                    Else = elseMapped
                };
                foundTarget = thenFound || elseFound;
                return true;
            }

            case StructuredStatement.Try guarded when !IsCatchGotoWithSetup(guarded, out _, out _):
            case StructuredStatement.Semantic:
            case StructuredStatement.Goto:
            case StructuredStatement.Break:
            case StructuredStatement.Continue:
            case StructuredStatement.Label:
                unwrapped = statement;
                foundTarget = false;
                return true;

            default:
                return false;
        }
    }

    private bool CanHoistPrefixesBeforeTry(
        List<SemanticStatement.Assign> prefixes,
        StructuredStatement.Block tryBody,
        int start,
        StructuredStatement.Block enclosingBlock)
    {
        if (t_method is not { } method)
        {
            return false;
        }

        foreach (var assign in prefixes)
        {
            var targetId = ((SemanticExpression.Local)assign.Target).Id;
            if (ReadsBeforeTopLevelOverwrite(tryBody, targetId))
            {
                return false;
            }

            foreach (var rhsLocal in SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>())
            {
                if (StructuredLocalWrites.Writes(tryBody, rhsLocal.Id))
                {
                    return false;
                }
            }

            if (HasNonDefaultWriteOutsideKnownCatchPrefixes(method, targetId, assign.Value, enclosingBlock, start))
            {
                return false;
            }
        }

        return true;
    }

    private static bool ReadsBeforeTopLevelOverwrite(StructuredStatement.Block tryBody, int targetId)
    {
        foreach (var stmt in tryBody.Statements)
        {
            if (StructuredContinuation.IsInvisible(stmt))
            {
                continue;
            }

            if (stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == targetId)
            {
                return UsesLocal(value, targetId);
            }

            if (StructuredLiveness.Mentions(stmt, targetId))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasNonDefaultWriteOutsideKnownCatchPrefixes(
        StructuredStatement.Block method,
        int targetId,
        SemanticExpression expectedValue,
        StructuredStatement.Block enclosingBlock,
        int start)
    {
        // 只要目标局部在 try 之前或外围控制流中存在任何与前缀不等价的非 Default/Uninitialized 写，或曾在此前被读过，就绝不外提。
        var expectedKey = StructuredDump.Key(new StructuredStatement.Semantic(new SemanticStatement.Expression(expectedValue, expectedValue.Evidence), expectedValue.Evidence));
        var rhsLocalIds = SemanticExpressionWalk.All(expectedValue).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var ancestors = new HashSet<StructuredStatement>(ReferenceEqualityComparer.Instance);
        bool CollectAncestors(StructuredStatement node)
        {
            if (ReferenceEquals(node, enclosingBlock))
            {
                ancestors.Add(node);
                return true;
            }

            if (node is StructuredStatement.Block b)
            {
                foreach (var stmt in b.Statements)
                {
                    if (CollectAncestors(stmt))
                    {
                        ancestors.Add(node);
                        return true;
                    }
                }

                return false;
            }

            foreach (var child in StructuredBlocks.Children(node))
            {
                if (CollectAncestors(child))
                {
                    ancestors.Add(node);
                    return true;
                }
            }

            return false;
        }

        CollectAncestors(method);
        var sawStart = false;
        var sawIdenticalWrite = false;
        var failed = false;

        void ScanBlock(StructuredStatement.Block block)
        {
            for (var i = 0; i < block.Statements.Length && !failed && !sawStart; i++)
            {
                if (ReferenceEquals(block, enclosingBlock) && i == start)
                {
                    sawStart = true;
                    return;
                }

                ScanStmt(block.Statements[i]);
            }
        }

        void ScanStmt(StructuredStatement stmt)
        {
            if (failed || sawStart)
            {
                return;
            }

            if (sawIdenticalWrite && rhsLocalIds.Any(id => StructuredLocalWrites.Writes(stmt, id)))
            {
                failed = true;
                return;
            }

            switch (stmt)
            {
                case StructuredStatement.Block b:
                    ScanBlock(b);
                    return;
                case StructuredStatement.Try guarded:
                    // 先前已结构化的或兄弟 catch 处理器里的拷贝不算「try 前的非默认写」。
                    ScanBlock(guarded.Body);
                    if (guarded.EffectiveFinally is { } fin)
                    {
                        ScanBlock(fin);
                    }

                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val } }
                    when loc.Id == targetId:
                    if (val is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
                    {
                        return;
                    }

                    var valKey = StructuredDump.Key(new StructuredStatement.Semantic(new SemanticStatement.Expression(val, val.Evidence), val.Evidence));
                    if (valKey == expectedKey && !UsesLocal(val, targetId))
                    {
                        sawIdenticalWrite = true;
                        return;
                    }

                    failed = true;
                    return;
                case StructuredStatement.If conditional when ancestors.Contains(conditional):
                    if (UsesLocal(conditional.Condition, targetId))
                    {
                        failed = true;
                        return;
                    }

                    if (ancestors.Contains(conditional.Then))
                    {
                        ScanBlock(conditional.Then);
                    }
                    else if (conditional.Else is { } otherwise && ancestors.Contains(otherwise))
                    {
                        ScanBlock(otherwise);
                    }

                    return;
                case StructuredStatement.Switch selection when ancestors.Contains(selection):
                    if (UsesLocal(selection.Selector, targetId))
                    {
                        failed = true;
                        return;
                    }

                    foreach (var c in selection.Cases)
                    {
                        if (ancestors.Contains(c.Body))
                        {
                            ScanBlock(c.Body);
                            return;
                        }
                    }

                    if (ancestors.Contains(selection.Default))
                    {
                        ScanBlock(selection.Default);
                    }

                    return;
                default:
                    if (StructuredLiveness.Mentions(stmt, targetId))
                    {
                        if (stmt is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach)
                        {
                            failed = true;
                            return;
                        }

                        foreach (var child in StructuredBlocks.Children(stmt))
                        {
                            ScanStmt(child);
                        }

                        if (!failed && stmt is not (StructuredStatement.If or StructuredStatement.Switch or StructuredStatement.Using))
                        {
                            failed = true;
                        }
                    }

                    return;
            }
        }

        ScanBlock(method);
        return failed;
    }

    private static bool PrefixesSafeInHandler(List<SemanticStatement.Assign> prefixes, StructuredStatement.Block tryBody)
    {
        foreach (var assign in prefixes)
        {
            var targetId = ((SemanticExpression.Local)assign.Target).Id;
            if (StructuredLocalWrites.Writes(tryBody, targetId))
            {
                return false;
            }

            foreach (var rhsLocal in SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>())
            {
                if (StructuredLocalWrites.Writes(tryBody, rhsLocal.Id))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool IsNonThrowingBetweenLinear(StructuredStatement statement)
    {
        if (StructuredContinuation.IsInvisible(statement))
        {
            return true;
        }

        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }:
                return IsPureLocalOrSlotTarget(target) && IsPureLocalOrSlotExpr(value);
            case StructuredStatement.If conditional:
                return IsPureLocalOrSlotExpr(conditional.Condition)
                    && conditional.Then.Statements.All(IsNonThrowingBetweenLinear)
                    && (conditional.Else is null || conditional.Else.Statements.All(IsNonThrowingBetweenLinear));
            default:
                return false;
        }
    }

    private static bool IsPureLocalOrSlotTarget(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsPureLocalOrSlotExpr(receiver),
            SemanticExpression.ArrayElement { Array: var arr, Index: var idx } =>
                IsPureLocalOrSlotExpr(arr) && IsPureLocalOrSlotExpr(idx),
            _ => false
        };

    private static bool IsPureLocalOrSlotExpr(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true } => true,
            SemanticExpression.Unary unary =>
                unary.Operator is "!" or "~" or "-" or "+" or "copy" or "sign_extend" or "zero_extend" or "truncate"
                    or "int_convert" or "uint_convert" or "float_convert" or "as" or "is"
                && IsPureLocalOrSlotExpr(unary.Operand),
            SemanticExpression.Binary binary =>
                binary.Operator is not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un")
                && IsPureLocalOrSlotExpr(binary.Left)
                && IsPureLocalOrSlotExpr(binary.Right),
            _ => false
        };

    private static HashSet<string> CollectLabels(StructuredStatement statement)
    {
        var labels = new List<string>();
        StructuredLabels.CollectLabels(statement, labels);
        return new HashSet<string>(labels, StringComparer.Ordinal);
    }

    /// <summary>
    /// goto 回退里，clang 给 <c>__cxa_end_catch</c> 自己再套一层落地点：
    /// <c>begin_catch; try { end_catch; goto Next } catch { 只有 goto }</c>。
    /// 源码 catch 已经结束，这对 Itanium 脚手架不是嵌套 try。
    /// 2020–6000 的 personality 都是这个形状。
    /// </summary>
    private static bool TryCollapseEndCatchPad(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        var index = start;
        if (IsBeginCatchStatement(statements[index]))
        {
            index++;
            if (index >= statements.Count)
            {
                return false;
            }
        }

        if (statements[index] is not StructuredStatement.Try guarded
            || !TryEndCatchContinue(guarded, out var next))
        {
            return false;
        }

        if (next is { } label)
        {
            rewritten.Add(new StructuredStatement.Goto(label, guarded.Evidence));
        }

        consumed = index;
        return true;
    }

    /// <summary>
    /// 落地点把 <c>throw x</c> 包进 <c>try { throw } catch { goto L }</c>。
    /// handler 只有蹦床，源码就是那一次抛。
    /// </summary>
    private static bool TryUnwrapThrowPad(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        return statements[start] is StructuredStatement.Try guarded
            && TryUnwrapThrowTry(guarded, out var unwrapped)
            && !StructuredCxxPersonality.IsPersonalityTry(guarded)
            && AddUnwrapped(unwrapped, rewritten);
    }

    /// <summary>
    /// 顶层 leftover 的 personality 蹦床：类型过滤再抛、空 resume。
    /// 已经能认成 <see cref="StructuredCxxPersonality.IsPersonalityTry"/>，
    /// 只是还停在 fallback 外面，StripPersonality 碰不到。
    /// </summary>
    private static bool TryCollapsePersonalityTry(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Try guarded
            || guarded.IsFinally
            || !StructuredCxxPersonality.IsPersonalityTry(guarded))
        {
            return false;
        }

        if (TrySingleUserThrow(guarded.Body, out var thrown)
            || TrySingleUserThrow(guarded.Handler, out thrown))
        {
            return AddUnwrapped(thrown, rewritten);
        }

        // 体里还有 goto 的蹦床留给 end_catch 折叠。handler 的 catch-goto
        // 是 personality 本身，可以连同纯 resume / end_catch 一起删。
        if (ContainsGoto(guarded.Body))
        {
            return false;
        }

        return true;
    }

    private static bool ContainsGoto(StructuredStatement.Block block)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(block, counts);
        return counts.Count > 0;
    }

    private static bool TryUnwrapThrowTry(
        StructuredStatement.Try guarded,
        out StructuredStatement unwrapped)
    {
        unwrapped = default!;
        if (guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null)
        {
            return false;
        }

        // personality 蹦床里常见 `end_catch; goto L`，必须先交给
        // TryCollapseEndCatchPad 抽出 goto，这里拆掉会把跳转丢掉。
        if (StructuredCxxPersonality.IsPersonalityTry(guarded))
        {
            return false;
        }

        return IsTrampolineHandler(guarded.Handler)
            && TrySingleUserThrow(guarded.Body, out unwrapped);
    }

    private static bool AddUnwrapped(
        StructuredStatement unwrapped,
        List<StructuredStatement> rewritten)
    {
        if (unwrapped is StructuredStatement.Block block)
        {
            rewritten.AddRange(block.Statements);
        }
        else
        {
            rewritten.Add(unwrapped);
        }

        return true;
    }

    private static bool IsTrampolineHandler(StructuredStatement.Block handler) =>
        StructuredCompilerCheck.IsEmpty(handler)
        || StructuredCxxPersonality.IsPersonalityOnly(handler, requireResidue: true);

    private static bool TrySingleUserThrow(
        StructuredStatement.Block body,
        out StructuredStatement thrown)
    {
        thrown = default!;
        StructuredStatement? found = null;
        foreach (var statement in StructuredBlocks.Flatten(body).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            if (!IsThrowStatement(statement))
            {
                return false;
            }

            if (found is not null)
            {
                return false;
            }

            found = statement;
        }

        if (found is null)
        {
            return false;
        }

        thrown = found;
        return true;
    }

    private static bool IsThrowStatement(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Throw
        }
        || statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression { Value: var value }
        } && StructuredCxxPersonality.IsCxaThrow(value);

    private static bool IsBeginCatchStatement(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: var semantic }
        && StructuredCxxPersonality.ContainsBeginCatch(semantic);

    private static bool TryEndCatchContinue(
        StructuredStatement.Try guarded,
        out string? next)
    {
        next = null;
        return !guarded.IsFinally
            && BodyIsEndCatchThenGoto(guarded.Body, out next)
            && IsGotoOnly(guarded.Handler);
    }

    private static bool BodyIsEndCatchThenGoto(
        StructuredStatement.Block body,
        out string? next)
    {
        next = null;
        var sawEnd = false;
        foreach (var statement in StructuredBlocks.Flatten(body).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            if (statement is StructuredStatement.Semantic { Statement: var semantic }
                && (HasEndCatch(semantic)
                    || StructuredCxxPersonality.IsPersonalityResidue(semantic, allowUnboundUnwind: true)))
            {
                if (StructuredCxxPersonality.ContainsBeginCatch(semantic))
                {
                    return false;
                }

                sawEnd = sawEnd || HasEndCatch(semantic);
                continue;
            }

            if (statement is StructuredStatement.Goto jump)
            {
                if (next is not null && next != jump.TargetLabel)
                {
                    return false;
                }

                next = jump.TargetLabel;
                continue;
            }

            return false;
        }

        return sawEnd;
    }

    private static bool HasEndCatch(SemanticStatement statement)
    {
        foreach (var expression in SemanticExpressionWalk.Evaluated(statement))
        {
            if (StructuredCxxPersonality.IsEndCatch(expression))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsGotoOnly(StructuredStatement.Block block)
    {
        foreach (var statement in StructuredBlocks.Flatten(block).Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Label:
                case StructuredStatement.Goto:
                    continue;
                case StructuredStatement.If conditional
                    when IsGotoOnly(conditional.Then)
                    && (conditional.Else is null || IsGotoOnly(conditional.Else)):
                    continue;
                default:
                    if (StructuredContinuation.IsInvisible(statement)
                        || StructuredCompilerCheck.IsEmpty(
                            statement is StructuredStatement.Block nested
                                ? nested
                                : StructuredStatementFactory.Block([statement])))
                    {
                        continue;
                    }

                    return false;
            }
        }

        return true;
    }

    private static bool LooksLikeLandingPad(IReadOnlyList<StructuredStatement> handler)
    {
        var block = StructuredStatementFactory.Block(handler);
        if (ContainsBeginCatch(block) || ContainsCaughtBinding(block))
        {
            return true;
        }

        if (StructuredCxxPersonality.IsPersonalityOnly(block, allowUnboundUnwind: true)
            && StructuredCxxPersonality.ContainsUnwind(block))
        {
            return true;
        }

        foreach (var statement in handler)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            return statement is StructuredStatement.If conditional
                && TrySelectorMatch(conditional.Condition, out _);
        }

        return false;
    }

    private bool TryLiftFrom(
        StructuredStatement.Block enclosingBlock,
        IReadOnlyList<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Switch selection
            || !TrySharedCatchGoto(selection, out var label, out var lifted))
        {
            return false;
        }

        var cursor = start + 1;
        var between = new List<StructuredStatement>();
        while (cursor < statements.Count
            && statements[cursor] is not StructuredStatement.Label)
        {
            if (!IsBetweenNoise(statements[cursor]))
            {
                between.Add(statements[cursor]);
            }

            cursor++;
        }

        if (cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.Label { Name: var found }
            || found != label)
        {
            return false;
        }

        // 绝不把 switch 之后可能抛出异常或修改外部状态的未受保护 between 语句并入 tryBody；
        // 仅允许绝不会抛出的纯退出/局部常量赋值（例如紧跟在 switch 后的 `return;`）。
        if (between.Count > 0 && !between.All(IsNonThrowingBetween))
        {
            return false;
        }

        var handler = new List<StructuredStatement>();
        var last = cursor;
        var absorbed = new HashSet<string>(StringComparer.Ordinal) { label };
        for (var index = cursor + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label)
            {
                break;
            }

            handler.Add(statements[index]);
            last = index;
        }

        last = AbsorbTrailingPersonality(statements, last, absorbed);
        if (HasExternalGoto(enclosingBlock, statements, start, last, absorbed))
        {
            return false;
        }

        DropGotosTo(handler, absorbed);
        var tryBody = new List<StructuredStatement> { lifted };
        tryBody.AddRange(between);
        var catchBody = StripPersonality(
            FoldPersonalityBlock(StructuredStatementFactory.Block(handler)));
        rewritten.Add(BindTry(
            StructuredStatementFactory.Block(tryBody),
            catchBody,
            selection.Evidence));
        consumed = last;
        return true;
    }

    private static bool IsNonThrowingBetween(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null or SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter } } => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter } } => true,
            _ => false
        };

    private bool HasExternalGoto(
        StructuredStatement.Block enclosingBlock,
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int last,
        IReadOnlySet<string> absorbed)
    {
        if (absorbed.Count == 0)
        {
            return false;
        }

        for (var i = 0; i < statements.Count; i++)
        {
            if (i >= start && i <= last)
            {
                continue;
            }

            if (CountGotosTo(statements[i], absorbed, excluded: null) > 0)
            {
                return true;
            }
        }

        if (t_method is { } method && !ReferenceEquals(method, enclosingBlock))
        {
            return CountGotosTo(method, absorbed, excluded: enclosingBlock) > 0;
        }

        return false;
    }

    private static int CountGotosTo(
        StructuredStatement statement,
        IReadOnlySet<string> targets,
        StructuredStatement? excluded)
    {
        var count = 0;
        void Visit(StructuredStatement node)
        {
            if (excluded is not null && ReferenceEquals(node, excluded))
            {
                return;
            }
            switch (node)
            {
                case StructuredStatement.Goto jump when targets.Contains(jump.TargetLabel):
                    count++;
                    return;
                case StructuredStatement.Block block:
                    foreach (var item in block.Statements)
                    {
                        Visit(item);
                    }

                    return;
            }

            foreach (var child in StructuredBlocks.Children(node))
            {
                Visit(child);
            }
        }

        Visit(statement);
        return count;
    }

    private static int AbsorbTrailingPersonality(
        IReadOnlyList<StructuredStatement> statements,
        int last,
        HashSet<string> absorbed)
    {
        var cursor = last + 1;
        while (cursor < statements.Count)
        {
            if (statements[cursor] is StructuredStatement.Goto jump
                && absorbed.Contains(jump.TargetLabel))
            {
                last = cursor;
                cursor++;
                continue;
            }

            if (statements[cursor] is not StructuredStatement.Label { Name: var name })
            {
                break;
            }

            var region = new List<StructuredStatement>();
            var end = cursor;
            for (var index = cursor + 1; index < statements.Count; index++)
            {
                if (statements[index] is StructuredStatement.Label)
                {
                    break;
                }

                region.Add(statements[index]);
                end = index;
            }

            var block = StructuredStatementFactory.Block(region);
            if (region.Count > 0
                && !StructuredCxxPersonality.IsPersonalityOnly(block, allowUnboundUnwind: true)
                && !TrailingGotosOnly(block, absorbed))
            {
                break;
            }

            absorbed.Add(name);
            last = end;
            cursor = end + 1;
        }

        return last;
    }

    private static bool TrailingGotosOnly(
        StructuredStatement.Block block,
        HashSet<string> absorbed)
    {
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            if (statement is StructuredStatement.Goto jump
                && absorbed.Contains(jump.TargetLabel))
            {
                continue;
            }

            if (statement is StructuredStatement.Try guarded
                && StructuredCxxPersonality.IsPersonalityTry(guarded, allowUnboundUnwind: true))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    private static void DropGotosTo(
        List<StructuredStatement> statements,
        HashSet<string> absorbed)
    {
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is StructuredStatement.Goto jump
                && absorbed.Contains(jump.TargetLabel))
            {
                statements.RemoveAt(index);
            }
        }
    }

    private static bool TrySharedCatchGoto(
        StructuredStatement.Switch selection,
        out string label,
        out StructuredStatement.Switch lifted)
    {
        label = "";
        lifted = selection;
        string? shared = null;
        var sawTry = false;
        var cases = new List<StructuredStatement.SwitchCase>(selection.Cases.Length);
        foreach (var item in selection.Cases)
        {
            if (!TryUnwrapArm(item.Body, ref shared, ref sawTry, out var body))
            {
                return false;
            }

            cases.Add(item with { Body = body });
        }

        if (!TryUnwrapArm(selection.Default, ref shared, ref sawTry, out var otherwise)
            || !sawTry
            || shared is null)
        {
            return false;
        }

        label = shared;
        lifted = selection with
        {
            Cases = cases.ToImmutableArray(),
            Default = otherwise
        };
        return true;
    }

    private static bool TryUnwrapArm(
        StructuredStatement.Block arm,
        ref string? shared,
        ref bool sawTry,
        out StructuredStatement.Block body)
    {
        var statements = new List<StructuredStatement>();
        foreach (var statement in arm.Statements)
        {
            if (statement is StructuredStatement.Try guarded
                && StructuredCxxPersonality.IsCatchGoto(guarded.Handler, out var label))
            {
                if (shared is not null && shared != label)
                {
                    body = arm;
                    return false;
                }

                shared = label;
                sawTry = true;
                statements.AddRange(guarded.Body.Statements);
                continue;
            }

            if (statement is StructuredStatement.Try)
            {
                body = arm;
                return false;
            }

            statements.Add(statement);
        }

        body = StructuredStatementFactory.Block(statements);
        return true;
    }

    private static bool IsBetweenNoise(StructuredStatement statement) =>
        StructuredContinuation.IsInvisible(statement);

    /// <param name="handler">
    /// 这一句在 catch 处理器里面。处理器里的「再抛臂」可以凭残渣的样子认（目标没认出来的调用、裸读）；处理器之外是普通代码，
    /// 一条 if 的某一臂只有在里面有认得准的展开（<c>__cxa_*</c>、认出来的 <c>_Unwind_Resume</c>）时才当 personality 拆掉——
    /// 否则只是一段没解析完的用户代码，拆掉就是把它连同条件一起悄悄删了。
    /// </param>
    private StructuredStatement FoldPersonality(StructuredStatement statement, bool handler = true) =>
        statement switch
        {
            StructuredStatement.If conditional
                when TryFoldPersonalityIf(conditional, out var folded, handler) => folded,
            StructuredStatement.If conditional
                when TryDropRethrowArm(conditional, out var kept, handler) => kept,
            StructuredStatement.Try guarded
                when guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null => statement,
            StructuredStatement.Try guarded => BindTry(
                guarded.Body,
                StripPersonality(FoldPersonalityBlock(guarded.Handler, handler: true), handler: true),
                guarded.Evidence,
                guarded.Exception,
                guarded.CatchType),
            _ => statement
        };

    private StructuredStatement.Block FoldPersonalityBlock(
        StructuredStatement.Block block,
        bool handler = true)
    {
        var statements = block.Statements.Select(statement => FoldPersonality(statement, handler)).ToList();
        if (statements.Count > 0
            && statements[0] is StructuredStatement.If first
            && TryFoldPersonalityIf(first, out var folded, handler))
        {
            var rest = statements.Skip(1).Where(item => !StructuredContinuation.IsInvisible(item));
            if (folded is StructuredStatement.Block inner)
            {
                return StructuredStatementFactory.Block(inner.Statements.Concat(rest));
            }

            return StructuredStatementFactory.Block(rest.Prepend(folded));
        }

        return StructuredStatementFactory.Block(statements);
    }

    private bool TryFoldPersonalityIf(
        StructuredStatement.If conditional,
        out StructuredStatement folded,
        bool handler = true)
    {
        folded = conditional;
        if (!TrySelectorMatch(conditional.Condition, out var matchThen))
        {
            return false;
        }

        var then = conditional.Then;
        var otherwise = conditional.Else;
        StructuredStatement.Block match;
        StructuredStatement.Block? miss;
        if (matchThen)
        {
            match = then;
            miss = otherwise;
        }
        else
        {
            if (otherwise is null)
            {
                return false;
            }

            match = otherwise;
            miss = then;
        }

        if (miss is not null
            && !StructuredCompilerCheck.IsEmpty(miss)
            && !StructuredCxxPersonality.IsRethrowArm(miss, allowUnboundUnwind: handler))
        {
            return false;
        }

        // 真 catch：match 里还有 begin_catch / 已折的 wrapper。
        // begin_catch 已被剥掉时，必须另一臂仍是 personality 再抛，
        // 不能单靠「then 非空」——用户的 if (arr[i] == 1) { 写回 } 也非空。
        if (ContainsBeginCatch(match) || ContainsCaughtBinding(match)
            || miss is not null
                && StructuredCxxPersonality.IsRethrowArm(miss, allowUnboundUnwind: handler)
                && (handler || StructuredCxxPersonality.ContainsUnwind(miss))
                && LooksLikeCaughtBody(match, handler))
        {
            folded = StripPersonality(match, handler);
            return true;
        }

        return false;
    }

    /// <summary>
    /// Itanium 落地点选择子是 leftover 整数，跟常量 1 比。
    /// <c>arr[i] == 1</c>、<c>field == 1</c>、<c>param == 1</c> 是用户条件。
    /// </summary>
    private static bool TrySelectorMatch(SemanticExpression condition, out bool matchThen)
    {
        matchThen = false;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: var left,
                Right: var right
            } binary)
        {
            return false;
        }

        var leftOne = IsSelectorOne(left);
        var rightOne = IsSelectorOne(right);
        if (leftOne == rightOne)
        {
            return false;
        }

        var selector = leftOne ? right : left;
        if (!IsPersonalitySelector(selector))
        {
            return false;
        }

        matchThen = binary.Operator is "==";
        return true;
    }

    private static bool IsSelectorOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(PeelSelector(expression), out var value) && value == 1;

    private static bool IsPersonalitySelector(SemanticExpression expression)
    {
        var current = PeelSelector(expression);
        return current is SemanticExpression.Local or SemanticExpression.Unknown;
    }

    private static SemanticExpression PeelSelector(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend"
                    or "int_convert" or "uint_convert" or "cast",
                Operand: var operand
            } => PeelSelector(operand),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit"
                    or "int_convert" or "uint_convert" or "abi.return_cast",
                Arguments: [var converted]
            } => PeelSelector(converted),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "op_Explicit"
                    or "int_convert" or "uint_convert" or "abi.return_cast",
                Arguments: [var intrinsic]
            } => PeelSelector(intrinsic),
            _ => expression
        };

    private static bool ContainsBeginCatch(StructuredStatement.Block block) =>
        StructuredExpressionWalk.Evaluated(block).Any(StructuredCxxPersonality.IsBeginCatch);

    private static bool LooksLikeCaughtBody(StructuredStatement.Block block, bool handler = true) =>
        !StructuredCompilerCheck.IsEmpty(block)
        && !StructuredCxxPersonality.IsRethrowArm(block, allowUnboundUnwind: handler);

    private static bool ContainsCaughtBinding(StructuredStatement.Block block) =>
        StructuredExpressionWalk.Evaluated(block).Any(static expr =>
            StructuredCxxPersonality.IsBeginCatch(expr)
            || StructuredCxxPersonality.IsCaughtWrapper(expr)
            || StructuredCxxPersonality.IsCaughtException(expr));

    private StructuredStatement.Block StripPersonality(StructuredStatement.Block block, bool handler = true)
    {
        var output = new List<StructuredStatement>();
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }
                    when IsStrippableResidue(semantic):
                    continue;
                case StructuredStatement.Semantic { Statement: var semantic }
                    when StructuredCxxPersonality.TryRewriteCatchBinding(semantic, out var rewritten):
                    if (rewritten is not null)
                    {
                        output.Add(new StructuredStatement.Semantic(rewritten, statement.Evidence));
                    }

                    continue;
                case StructuredStatement.Try guarded
                    when !guarded.IsFinally && !guarded.IsFault
                        && guarded.Catches.IsDefaultOrEmpty && guarded.Finally is null
                        && StructuredCxxPersonality.IsPersonalityTry(guarded, allowUnboundUnwind: handler):
                    continue;
                case StructuredStatement.Try guarded
                    when !guarded.IsFinally && !guarded.IsFault
                        && guarded.Catches.IsDefaultOrEmpty && guarded.Finally is null
                        && ((StructuredCxxPersonality.IsCatchGoto(guarded.Handler, out var catchGotoLabel)
                                && IsTrampolineGotoTarget(catchGotoLabel))
                            || StructuredCxxPersonality.IsRethrowArm(guarded.Handler, allowUnboundUnwind: handler)):
                    output.AddRange(StripPersonality(guarded.Body, handler).Statements);
                    continue;
                case StructuredStatement.Try guarded:
                    output.Add(guarded with
                    {
                        Body = StripPersonality(guarded.Body, handler),
                        Handler = StripPersonality(guarded.Handler, guarded.IsFinally || guarded.IsFault ? handler : true),
                        Catches = guarded.Catches.IsDefaultOrEmpty
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with { Body = StripPersonality(c.Body, handler: true) })],
                        Finally = guarded.Finally is { } fin ? StripPersonality(fin, handler) : null
                    });
                    continue;
                case StructuredStatement.If conditional
                    when TryFoldPersonalityIf(conditional, out var folded, handler):
                    if (folded is StructuredStatement.Block inner)
                    {
                        output.AddRange(StripPersonality(inner, handler).Statements);
                    }
                    else
                    {
                        output.Add(StripPersonality(StructuredStatementFactory.Block([folded]), handler) is { Statements: [var single] }
                            ? single
                            : folded);
                    }

                    continue;
                case StructuredStatement.If conditional
                    when TryDropRethrowArm(conditional, out var kept, handler):
                    output.AddRange(kept.Statements);
                    continue;
                case StructuredStatement.Block nested:
                    output.AddRange(StripPersonality(nested, handler).Statements);
                    continue;
                default:
                    output.Add(StructuredRewrite.MapBlocks(statement, child => StripPersonality(child, handler)));
                    continue;
            }
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 落地点里的 <c>end_catch</c> / resume / 合成 noreturn 可以删。
    /// <c>load.unknown</c> / <c>load.compound</c> 不能当残渣：wrapper 的
    /// <c>ex</c>、异常对象的 <c>klass</c>、vtable 槽都是这种 load。
    /// <see cref="StructuredCxxPersonality.IsPersonalityResidue"/> 仍把
    /// load 算进 personality-only，用来认蹦床，不在这里整句删。
    /// </summary>
    private bool IsTrampolineGotoTarget(string label)
    {
        if (t_method is not { } method)
        {
            return true;
        }

        var foundRegion = FindLabelRegion(method, label);
        if (foundRegion is null)
        {
            return true;
        }

        var regionBlock = StructuredStatementFactory.Block(foundRegion);
        return StructuredCxxPersonality.IsPersonalityOnly(regionBlock, allowUnboundUnwind: true)
            || StructuredCxxPersonality.IsRethrowArm(regionBlock, allowUnboundUnwind: true);
    }

    private static List<StructuredStatement>? FindLabelRegion(StructuredStatement.Block root, string label)
    {
        var statements = root.Statements;
        for (var i = 0; i < statements.Length; i++)
        {
            if (statements[i] is StructuredStatement.Label { Name: var name } && name == label)
            {
                var region = new List<StructuredStatement>();
                for (var j = i + 1; j < statements.Length; j++)
                {
                    if (statements[j] is StructuredStatement.Label)
                    {
                        break;
                    }

                    region.Add(statements[j]);
                }

                return region;
            }

            foreach (var child in StructuredBlocks.Children(statements[i]))
            {
                if (FindLabelRegion(child, label) is { } nested)
                {
                    return nested;
                }
            }
        }

        return null;
    }

    private static bool IsStrippableResidue(SemanticStatement statement) =>
        StructuredCxxPersonality.IsPersonalityResidue(statement, allowUnboundUnwind: false)
        && !ContainsMemoryLoad(statement);

    private static bool ContainsMemoryLoad(SemanticStatement statement)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part"
                })
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 落地点 catch 里常见 <c>if (bit) { allocate/throw } 用户代码</c>：
    /// 再抛臂是 personality，另一侧是源码 catch。不要按类型名特判。
    /// 严格校验类型过滤极性与复合条件：绝不丢弃 <c>catch (T e) when (cond)</c> 的 when 谓词，
    /// 绝不把 <c>if (e is T) throw;</c> 极性反转成 <c>catch (T e)</c>，也绝不删掉用户赋值的 <c>if (rethrow) throw;</c>。
    /// </summary>
    private bool TryDropRethrowArm(
        StructuredStatement.If conditional,
        out StructuredStatement.Block kept,
        bool handler = true)
    {
        // 确定哪一臂是可剥离的展开/重抛臂。
        StructuredStatement.Block dropped;
        bool rethrowOnTrue;
        if (IsDroppableUnwindArm(conditional.Then, handler))
        {
            dropped = conditional.Then;
            rethrowOnTrue = true;
            kept = conditional.Else is { } miss
                ? StripPersonality(miss, handler)
                : StructuredStatementFactory.Block([]);
        }
        else if (conditional.Else is { } otherwise && IsDroppableUnwindArm(otherwise, handler))
        {
            dropped = otherwise;
            rethrowOnTrue = false;
            kept = StripPersonality(conditional.Then, handler);
        }
        else
        {
            kept = StructuredStatementFactory.Block([]);
            return false;
        }

        // 若条件含 CatchTypeFilter（`e as T` / `isinst`），必须校验它是纯单子句且极性为「类型不匹配时重抛」：
        // 1. 复合 `&&`/`||`（如 `(e as IOException) == null || e.HResult != 42`）携带 catch-when 谓词，绝不能丢掉 when 条件；
        // 2. 极性相反（如 `if ((e as OperationCanceledException) != null) throw;`）是用户过滤重抛，绝不能反转为 catch (OperationCanceledException)！
        var containsAnyFilter = SemanticExpressionWalk.All(conditional.Condition)
            .Any(node => CatchTypeFilter(node, conditional.Evidence) is not null);
        SemanticExpression? filter = null;
        if (containsAnyFilter)
        {
            if (!TryExactMissCatchFilter(conditional.Condition, conditional.Evidence, rethrowOnTrue, out filter))
            {
                kept = StructuredStatementFactory.Block([]);
                return false;
            }
        }

        // 若被剥离的是 __cxa_throw 重抛臂（而非纯 _Unwind_Resume/__cxa_end_catch 展开脚手架），
        // 要求条件本身是 personality selector、经极性校验的纯 catch 类型过滤，或未由用户代码赋值的 personality 标志，
        // 绝不剥离用户的 `if (this.rethrow) throw;` / `if (userFlag) throw;` / `if (Check(ex)) throw;`！
        if (ContainsCxaThrow(dropped)
            && !TrySelectorMatch(conditional.Condition, out _)
            && filter is null
            && !IsPersonalityFlagCondition(conditional.Condition))
        {
            kept = StructuredStatementFactory.Block([]);
            return false;
        }

        // 再抛的判断就是 catch 的类型过滤。过滤的值只有这一处读、已经并进条件里时（`if ((begin_catch as T) == null) 再抛`），
        // 条件随这一臂删掉，类型就丢了：`catch (NullReferenceException e)` 成了什么都接的 `catch (Exception e)`（错码）。
        // 把那次过滤留成一句，取 catch 类型的那一步（ExtractCatchTypeFilter）照认。
        if (filter is not null)
        {
            kept = StructuredStatementFactory.Block(
            [
                new StructuredStatement.Semantic(new SemanticStatement.Expression(filter, conditional.Evidence), conditional.Evidence),
                .. kept.Statements
            ]);
        }

        return true;
    }

    /// <summary>
    /// 检验条件是否为纯粹的「类型过滤未命中时走重抛臂」：
    /// <paramref name="rethrowOnTrue"/> 为 true 时要求条件等价于 <c>(e as T) == null</c> / <c>!(e is T)</c>；
    /// 为 false 时要求条件等价于 <c>(e as T) != null</c> / <c>(e is T)</c>。
    /// 复合 <c>&amp;&amp;</c> / <c>||</c>（含 <c>when</c> 过滤器）以及极性相反的 <c>if (e is T) throw;</c> 一律返回 false。
    /// </summary>
    private static bool TryExactMissCatchFilter(
        SemanticExpression condition,
        EvidenceSet evidence,
        bool rethrowOnTrue,
        out SemanticExpression? filter)
    {
        filter = null;
        var current = condition;
        var inverted = false;
        while (current is SemanticExpression.Unary { Operator: "!" or "truncate" or "zero_extend" or "sign_extend" or "cast" } unary)
        {
            if (unary.Operator == "!")
            {
                inverted = !inverted;
            }

            current = unary.Operand;
        }

        // `filter == null/0` → matchedWhenFalse = true；`filter != null/0` → matchedWhenFalse = false；裸 `filter` → matchedWhenFalse = false。
        bool throwsWhenFilterNull;
        SemanticExpression candidate;
        if (current is SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            if (IsNullOrZero(binary.Right))
            {
                candidate = binary.Left;
                throwsWhenFilterNull = binary.Operator == "==";
            }
            else if (IsNullOrZero(binary.Left))
            {
                candidate = binary.Right;
                throwsWhenFilterNull = binary.Operator == "==";
            }
            else
            {
                return false;
            }
        }
        else if (current is SemanticExpression.Binary)
        {
            // 复合 && / || / 其它二元表达式不是纯单子句类型过滤（可能含 catch-when 谓词）。
            return false;
        }
        else
        {
            candidate = current;
            throwsWhenFilterNull = false;
        }

        while (candidate is SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast" } cast)
        {
            candidate = cast.Operand;
        }

        if (CatchTypeFilter(candidate, evidence) is null)
        {
            return false;
        }

        var trueBranchMeansFilterNull = inverted ? !throwsWhenFilterNull : throwsWhenFilterNull;
        // 重抛臂在 then（rethrowOnTrue=true）时必须由 filter==null 触发；在 else（rethrowOnTrue=false）时必须由 filter!=null 进入 then、filter==null 走 else 重抛。
        if (rethrowOnTrue != trueBranchMeansFilterNull)
        {
            return false;
        }

        filter = candidate;
        return true;
    }

    private static bool IsNullOrZero(SemanticExpression expr) =>
        expr is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or false }
        || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true };

    private static bool ContainsCxaThrow(StructuredStatement.Block arm) =>
        StructuredExpressionWalk.Evaluated(arm).Any(static expr => StructuredCxxPersonality.IsCxa(expr, "throw"));

    private bool IsPersonalityFlagCondition(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Unary { Operator: "!" or "truncate" or "zero_extend" or "sign_extend" or "cast" } unary =>
                IsPersonalityFlagCondition(unary.Operand),
            SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: SemanticExpression.Constant } =>
                IsPersonalityFlagCondition(left),
            SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant, Right: var right } =>
                IsPersonalityFlagCondition(right),
            SemanticExpression.Binary { Operator: "&", Left: var left, Right: SemanticExpression.Constant } =>
                IsPersonalityFlagCondition(left),
            SemanticExpression.Local local => IsUnassignedOrPersonalityLocal(local),
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("cxx.", StringComparison.Ordinal) || name.StartsWith("arm64.condition.", StringComparison.Ordinal),
            _ => false
        };

    /// <summary>
    /// 局部是真正的 personality 标志而非用户变量：要么在方法内没有被用户赋值（展开器传入的寄存器/标志），
    /// 要么其赋值右端来自 personality / 类型过滤（而非用户字段、调用、形参或常量布尔开关）。
    /// </summary>
    private bool IsUnassignedOrPersonalityLocal(SemanticExpression.Local local)
    {
        if (t_method is not { } method)
        {
            return local.PreferredName is "x1" or "w1" or "selector" or "exc_sel";
        }

        var caughtSources = CollectCatchSourceLocals(method);
        var sawAssign = false;
        var allPersonality = true;

        bool CheckStatement(StructuredStatement stmt)
        {
            if (!allPersonality)
            {
                return false;
            }

            switch (stmt)
            {
                case StructuredStatement.Semantic { Statement: var sem }:
                    if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && target.Id == local.Id)
                    {
                        if (StructuredLocalWrites.Writes(value, local.Id))
                        {
                            allPersonality = false;
                            return false;
                        }

                        if (value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
                        {
                            return true;
                        }

                        sawAssign = true;
                        if (!IsPersonalityFlagValue(value, target.Evidence, caughtSources))
                        {
                            allPersonality = false;
                            return false;
                        }

                        return true;
                    }

                    if (StructuredLocalWrites.Writes(sem, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return true;
                case StructuredStatement.Block block:
                    foreach (var item in block.Statements)
                    {
                        if (!CheckStatement(item))
                        {
                            return false;
                        }
                    }

                    return true;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { Id: var itemId } && itemId == local.Id
                        || StructuredLocalWrites.Writes(loop.Collection, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(loop.Body);
                case StructuredStatement.Using scoped:
                    if (scoped.Resource.Id == local.Id
                        || StructuredLocalWrites.Writes(scoped.Initializer, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(scoped.Body);
                case StructuredStatement.For loop:
                    if (StructuredLocalWrites.Writes(loop.Initializer, local.Id)
                        || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => StructuredLocalWrites.Writes(e, local.Id)))
                        || StructuredLocalWrites.Writes(loop.Condition, local.Id)
                        || StructuredLocalWrites.Writes(loop.Iterator, local.Id)
                        || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => StructuredLocalWrites.Writes(e, local.Id))))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(loop.Body);
                case StructuredStatement.If conditional:
                    if (StructuredLocalWrites.Writes(conditional.Condition, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(conditional.Then)
                        && (conditional.Else is null || CheckStatement(conditional.Else));
                case StructuredStatement.While loop:
                    if (StructuredLocalWrites.Writes(loop.Condition, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(loop.Body);
                case StructuredStatement.DoWhile loop:
                    if (StructuredLocalWrites.Writes(loop.Condition, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return CheckStatement(loop.Body);
                case StructuredStatement.Switch selection:
                    if (StructuredLocalWrites.Writes(selection.Selector, local.Id)
                        || selection.Cases.Any(c => c.Matches.Any(m => StructuredLocalWrites.Writes(m, local.Id))))
                    {
                        allPersonality = false;
                        return false;
                    }

                    foreach (var c in selection.Cases)
                    {
                        if (!CheckStatement(c.Body))
                        {
                            return false;
                        }
                    }

                    return CheckStatement(selection.Default);
                case StructuredStatement.GotoCase gotoCase:
                    if (gotoCase.CaseValue is { } cv && StructuredLocalWrites.Writes(cv, local.Id))
                    {
                        allPersonality = false;
                        return false;
                    }

                    return true;
                case StructuredStatement.Try guarded:
                    if ((guarded.Exception is { Id: var exId } && exId == local.Id)
                        || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                            (c.Exception is { Id: var cid } && cid == local.Id)
                            || (c.Filter is { } f && StructuredLocalWrites.Writes(f, local.Id)))))
                    {
                        allPersonality = false;
                        return false;
                    }

                    if (!CheckStatement(guarded.Body) || !CheckStatement(guarded.Handler))
                    {
                        return false;
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in guarded.Catches)
                        {
                            if (!CheckStatement(c.Body))
                            {
                                return false;
                            }
                        }
                    }

                    return guarded.Finally is null || CheckStatement(guarded.Finally);
                default:
                    return true;
            }
        }

        CheckStatement(method);
        return !sawAssign || allPersonality;
    }

    private static HashSet<int> CollectCatchSourceLocals(StructuredStatement root)
    {
        var ids = new HashSet<int>();
        foreach (var sem in StructuredExpressionWalk.Semantics(root))
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && (StructuredCxxPersonality.IsBeginCatch(value)
                    || StructuredCxxPersonality.IsCaughtWrapper(value)
                    || StructuredCxxPersonality.IsCaughtException(value)))
            {
                ids.Add(target.Id);
            }
        }

        void WalkHeaders(StructuredStatement stmt)
        {
            if (stmt is StructuredStatement.Try guarded)
            {
                if (guarded.Exception is { } ex)
                {
                    ids.Add(ex.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var c in guarded.Catches)
                    {
                        if (c.Exception is { } ce)
                        {
                            ids.Add(ce.Id);
                        }
                    }
                }
            }

            if (stmt is StructuredStatement.Block block)
            {
                foreach (var child in block.Statements)
                {
                    WalkHeaders(child);
                }

                return;
            }

            foreach (var child in StructuredBlocks.Children(stmt))
            {
                WalkHeaders(child);
            }
        }

        WalkHeaders(root);
        return ids;
    }

    private static bool IsPersonalityFlagValue(
        SemanticExpression value,
        EvidenceSet evidence,
        IReadOnlySet<int>? caughtSources = null) =>
        CatchTypeFilter(value, evidence, caughtSources) is not null
        || value is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("cxx.", StringComparison.Ordinal) || name.StartsWith("arm64.condition.", StringComparison.Ordinal));

    /// <summary>
    /// 只有真正的 resume / <c>__cxa_throw</c> 臂才能剥。
    /// 用户 <c>switch</c> 的 default 常是 <c>x = x</c>，不能当 personality。
    /// </summary>
    private static bool IsDroppableUnwindArm(StructuredStatement.Block arm, bool handler) =>
        (StructuredCxxPersonality.IsPersonalityOnly(arm, allowUnboundUnwind: handler)
            || StructuredCxxPersonality.IsRethrowArm(arm, allowUnboundUnwind: handler))
        && StructuredCxxPersonality.ContainsUnwind(arm);

    private StructuredStatement.Try BindTry(
        StructuredStatement.Block body,
        StructuredStatement.Block handler,
        EvidenceSet evidence,
        SemanticExpression.Local? exception = null,
        TypeConstraint? catchType = null)
    {
        var unwrappedHandler = ContainsCaughtBinding(handler)
            ? UnwrapHandlerEmptyThrows(handler, CollectCatchSourceLocals(handler))
            : handler;
        var bound = PromoteCaughtException(FoldWrapperLoads(unwrappedHandler), exception);
        var effectiveException = bound.Exception ?? exception;
        var effectiveCatchType = bound.CatchType ?? catchType;
        if (TrySplitMultiCatch(body, bound.Handler, effectiveException, effectiveCatchType, evidence) is { } multiCatch)
        {
            return multiCatch;
        }

        return new StructuredStatement.Try(
            body,
            bound.Handler,
            evidence,
            effectiveException,
            effectiveCatchType);
    }

    private static StructuredStatement.Block UnwrapHandlerEmptyThrows(
        StructuredStatement.Block handler,
        IReadOnlySet<int> caughtSources)
    {
        var output = new List<StructuredStatement>(handler.Statements.Length);
        var changed = false;
        foreach (var statement in handler.Statements)
        {
            if (statement is StructuredStatement.Try guarded
                && !guarded.IsFinally
                && !guarded.IsFault
                && guarded.Catches.IsDefaultOrEmpty
                && guarded.Finally is null
                && StructuredCompilerCheck.IsEmpty(guarded.Handler)
                && !StructuredContinuation.CanCompleteNormally(guarded.Body)
                && EndsWithCaughtThrow(guarded.Body, caughtSources))
            {
                output.AddRange(UnwrapHandlerEmptyThrows(guarded.Body, caughtSources).Statements);
                changed = true;
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                var mapped = UnwrapHandlerEmptyThrows(nested, caughtSources);
                output.Add(mapped);
                changed |= !ReferenceEquals(mapped, nested);
                continue;
            }

            var mappedStmt = StructuredRewrite.MapBlocks(statement, child => UnwrapHandlerEmptyThrows(child, caughtSources));
            output.Add(mappedStmt);
            changed |= !ReferenceEquals(mappedStmt, statement);
        }

        return changed ? StructuredStatementFactory.Block(output) : handler;
    }

    private static bool EndsWithCaughtThrow(StructuredStatement.Block body, IReadOnlySet<int> caughtSources)
    {
        var visible = body.Statements.Where(s => !StructuredContinuation.IsInvisible(s)).ToList();
        return visible.Count > 0
            && visible[^1] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Throw { Value: var value }
            }
            && (value is SemanticExpression.Local local && caughtSources.Contains(local.Id)
                || StructuredCxxPersonality.IsCaughtException(value));
    }

    /// <summary>
    /// 将单 catch-all 处理器内部的类型分派链（<c>if ((ex as T1) != null) ... else if ((ex as T2) != null) ... else throw;</c>、
    /// <c>e1 = ex as T1; if (e1 != null &amp;&amp; filter) ... else ...</c> 或 <c>if (ex is T1) ...</c>）
    /// 还原为一等 C# 多 catch / <c>catch (T e) when (filter)</c> 子句（<see cref="StructuredStatement.Try.Catches"/>）。
    /// </summary>
    private StructuredStatement.Try? TrySplitMultiCatch(
        StructuredStatement.Block tryBody,
        StructuredStatement.Block handler,
        SemanticExpression.Local? caught,
        TypeConstraint? catchType,
        EvidenceSet evidence)
    {
        if (caught is null || !IsCatchAllCatchType(catchType))
        {
            return null;
        }

        var clauses = new List<StructuredStatement.CatchClause>();
        var terminatedByRethrow = false;
        var current = handler;
        var steps = 0;

        while (steps++ < 16)
        {
            if (!TryExtractDispatchStep(current, caught, out var step))
            {
                break;
            }

            if (step.BoundLocal is { } boundLocal
                && boundLocal.Id != caught.Id
                && (ReadOutside(current, boundLocal.Id)
                    || (step.ElseTail is not null && CountReads(step.ElseTail, boundLocal.Id) > 0)))
            {
                return null;
            }

            var clauseLocal = step.BoundLocal is { } specific
                ? specific with { Type = step.CatchType }
                : caught with { Type = step.CatchType };

            var rewrittenBody = RewriteClauseExpressions(step.MatchedBody, caught.Id, clauseLocal, step.CatchType);
            var rewrittenFilter = step.Filter is { } filter
                ? SemanticExpressionMap.Map(filter, expr => RewriteClauseLeaf(expr, caught.Id, clauseLocal, step.CatchType))
                : null;
            var usesLocal = IsLocalRead(rewrittenBody, clauseLocal.Id, skipBinding: false)
                || (rewrittenFilter is not null && UsesLocal(rewrittenFilter, clauseLocal.Id));

            clauses.Add(new StructuredStatement.CatchClause(
                rewrittenBody,
                step.Evidence,
                usesLocal ? clauseLocal : null,
                step.CatchType,
                rewrittenFilter));

            if (step.ElseTail is null)
            {
                // 正常 fallthrough 到 catch 之外（非 rethrow）：不能丢弃未匹配路径，放弃拆分。
                return null;
            }

            if (IsBareRethrowBlock(step.ElseTail, caught.Id))
            {
                terminatedByRethrow = true;
                break;
            }

            if (!TryExtractDispatchStep(step.ElseTail, caught, out _))
            {
                // 尾部 else 是兜底 catch (Exception e) 分支。
                var usesTailEx = IsLocalRead(step.ElseTail, caught.Id, skipBinding: false);
                clauses.Add(new StructuredStatement.CatchClause(
                    step.ElseTail,
                    evidence,
                    usesTailEx ? caught : null,
                    catchType ?? StructuredCxxPersonality.ExceptionReference(evidence)));
                break;
            }

            current = step.ElseTail;
        }

        if (clauses.Count == 0)
        {
            return null;
        }

        if (clauses.Count == 1
            && !(terminatedByRethrow && (clauses[0].Filter is not null || !IsCatchAllCatchType(clauses[0].CatchType))))
        {
            return null;
        }

        if (clauses.Count == 1 && clauses[0].Filter is null)
        {
            // 单 typed catch 且无 when 过滤器时保留标准单处理器 Try 形态，与现有所有下游 pass 兼容。
            var single = clauses[0];
            return new StructuredStatement.Try(
                tryBody,
                single.Body,
                evidence,
                single.Exception,
                single.CatchType);
        }

        return new StructuredStatement.Try(
            tryBody,
            StructuredStatementFactory.Block([]),
            evidence,
            null,
            null,
            IsFinally: false)
        {
            Catches = [.. clauses]
        };
    }

    private readonly record struct CatchDispatchStep(
        TypeConstraint CatchType,
        SemanticExpression.Local? BoundLocal,
        SemanticExpression? Filter,
        StructuredStatement.Block MatchedBody,
        StructuredStatement.Block? ElseTail,
        EvidenceSet Evidence);

    private static bool TryExtractDispatchStep(
        StructuredStatement.Block block,
        SemanticExpression.Local caught,
        out CatchDispatchStep step)
    {
        step = default;
        var visible = UnwrapSingleBlock(block)
            .Statements
            .Where(s => !StructuredContinuation.IsInvisible(s))
            .ToList();
        if (visible.Count == 0)
        {
            return false;
        }

        SemanticExpression.Local? boundLocal = null;
        TypeConstraint? boundType = null;
        var ifIndex = 0;

        // 形态 1：`e1 = ex as T1; if (e1 != null [&& filter]) { H1 } else { ... }`
        if (visible[0] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Unary
                    {
                        Operator: "as",
                        Operand: var asOperand,
                        Type: TypeConstraint.ManagedReference { Type.Name.Length: > 0 } asType
                    }
                }
            }
            && IsCaughtRef(asOperand, caught.Id)
            && visible.Count >= 2)
        {
            boundLocal = target;
            boundType = asType;
            ifIndex = 1;
        }

        if (visible[ifIndex] is not StructuredStatement.If conditional)
        {
            return false;
        }

        var trailing = visible.Skip(ifIndex + 1).ToList();
        StructuredStatement.Block? elseBlock;
        if (conditional.Else is { } explicitElse)
        {
            if (trailing.Count > 0)
            {
                // if/else 之后还有共享语句：除非两臂都不落出，否则不能直接拆成多个独立 catch。
                return false;
            }

            elseBlock = explicitElse;
        }
        else if (trailing.Count > 0 && !StructuredContinuation.CanCompleteNormally(conditional.Then))
        {
            // 提前退出守卫：`if (e1 == null) throw; H1;` 或 `if (e1 != null) { H1; return; } ...`
            elseBlock = StructuredStatementFactory.Block(trailing);
        }
        else
        {
            return false;
        }

        if (TryMatchPositiveTypeCondition(conditional.Condition, caught.Id, boundLocal, boundType, out var posType, out var posLocal, out var posFilter))
        {
            step = new CatchDispatchStep(posType, posLocal, posFilter, conditional.Then, elseBlock, conditional.Evidence);
            return true;
        }

        if (TryMatchNegatedTypeCondition(conditional.Condition, caught.Id, boundLocal, boundType, out var negType, out var negLocal, out var negFilter))
        {
            step = new CatchDispatchStep(negType, negLocal, negFilter, elseBlock, conditional.Then, conditional.Evidence);
            return true;
        }

        return false;
    }

    private static bool TryMatchPositiveTypeCondition(
        SemanticExpression condition,
        int caughtId,
        SemanticExpression.Local? boundLocal,
        TypeConstraint? boundType,
        out TypeConstraint catchType,
        out SemanticExpression.Local? matchedLocal,
        out SemanticExpression? filter)
    {
        catchType = default!;
        matchedLocal = null;
        filter = null;

        if (condition is SemanticExpression.Binary { Operator: "&&", Left: var left, Right: var right })
        {
            if (TryMatchPositiveTypeAtom(left, caughtId, boundLocal, boundType, out catchType, out matchedLocal))
            {
                filter = right;
                return true;
            }

            return false;
        }

        return TryMatchPositiveTypeAtom(condition, caughtId, boundLocal, boundType, out catchType, out matchedLocal);
    }

    private static bool TryMatchNegatedTypeCondition(
        SemanticExpression condition,
        int caughtId,
        SemanticExpression.Local? boundLocal,
        TypeConstraint? boundType,
        out TypeConstraint catchType,
        out SemanticExpression.Local? matchedLocal,
        out SemanticExpression? filter)
    {
        catchType = default!;
        matchedLocal = null;
        filter = null;

        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            return TryMatchPositiveTypeCondition(inner, caughtId, boundLocal, boundType, out catchType, out matchedLocal, out filter);
        }

        if (condition is SemanticExpression.Binary { Operator: "||", Left: var left, Right: var right })
        {
            if (TryMatchNegatedTypeAtom(left, caughtId, boundLocal, boundType, out catchType, out matchedLocal))
            {
                filter = StructuredStatementFactory.Negate(right);
                return true;
            }

            return false;
        }

        return TryMatchNegatedTypeAtom(condition, caughtId, boundLocal, boundType, out catchType, out matchedLocal);
    }

    private static bool TryMatchPositiveTypeAtom(
        SemanticExpression expr,
        int caughtId,
        SemanticExpression.Local? boundLocal,
        TypeConstraint? boundType,
        out TypeConstraint catchType,
        out SemanticExpression.Local? matchedLocal)
    {
        catchType = default!;
        matchedLocal = null;

        if (expr is SemanticExpression.Unary { Operator: "is", Operand: var operand, Type: TypeConstraint.ManagedReference { Type.Name.Length: > 0 } isType }
            && IsCaughtRef(operand, caughtId))
        {
            catchType = isType;
            return true;
        }

        if (expr is SemanticExpression.Binary { Operator: "!=", Left: var left, Right: var right }
            && (IsNullLiteral(right) ? left : IsNullLiteral(left) ? right : null) is { } tested)
        {
            return TryExtractAsTarget(tested, caughtId, boundLocal, boundType, out catchType, out matchedLocal);
        }

        return false;
    }

    private static bool TryMatchNegatedTypeAtom(
        SemanticExpression expr,
        int caughtId,
        SemanticExpression.Local? boundLocal,
        TypeConstraint? boundType,
        out TypeConstraint catchType,
        out SemanticExpression.Local? matchedLocal)
    {
        catchType = default!;
        matchedLocal = null;

        if (expr is SemanticExpression.Binary { Operator: "==", Left: var left, Right: var right }
            && (IsNullLiteral(right) ? left : IsNullLiteral(left) ? right : null) is { } tested)
        {
            return TryExtractAsTarget(tested, caughtId, boundLocal, boundType, out catchType, out matchedLocal);
        }

        return false;
    }

    private static bool TryExtractAsTarget(
        SemanticExpression tested,
        int caughtId,
        SemanticExpression.Local? boundLocal,
        TypeConstraint? boundType,
        out TypeConstraint catchType,
        out SemanticExpression.Local? matchedLocal)
    {
        catchType = default!;
        matchedLocal = null;

        if (boundLocal is not null
            && boundType is not null
            && tested is SemanticExpression.Local local
            && local.Id == boundLocal.Id)
        {
            catchType = boundType;
            matchedLocal = boundLocal;
            return true;
        }

        if (tested is SemanticExpression.Unary
            {
                Operator: "as",
                Operand: var operand,
                Type: TypeConstraint.ManagedReference { Type.Name.Length: > 0 } asType
            }
            && IsCaughtRef(operand, caughtId))
        {
            catchType = asType;
            return true;
        }

        return false;
    }

    private static bool IsCaughtRef(SemanticExpression expr, int caughtId) =>
        expr is SemanticExpression.Local local && local.Id == caughtId
        || StructuredCxxPersonality.IsCaughtException(expr);

    private static bool IsNullLiteral(SemanticExpression expr) =>
        expr is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expr, out var zero) && zero == 0;

    private static bool IsCatchAllCatchType(TypeConstraint? catchType) =>
        catchType is null
            or TypeConstraint.Unknown
            or TypeConstraint.ManagedReference { Type: null or { Namespace: "System", Name: "Exception" or "Object" } };

    private static StructuredStatement.Block UnwrapSingleBlock(StructuredStatement.Block block)
    {
        while (block.Statements is [StructuredStatement.Block inner])
        {
            block = inner;
        }

        return block;
    }

    private static bool IsBareRethrowBlock(StructuredStatement.Block block, int caughtId)
    {
        var visible = UnwrapSingleBlock(block)
            .Statements
            .Where(s => !StructuredContinuation.IsInvisible(s))
            .ToList();
        if (visible.Count != 1)
        {
            return false;
        }

        return visible[0] switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Throw { Value: var value } } =>
                value is null
                || value is SemanticExpression.RuntimeIntrinsic { Name: "rethrow" }
                || IsCaughtRef(value, caughtId),
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var expr } } =>
                StructuredCxxPersonality.IsCxaThrow(expr)
                || StructuredCxxPersonality.IsPersonalityOnly(block, requireResidue: true) && StructuredCxxPersonality.ContainsUnwind(block),
            _ => false
        };
    }

    private static StructuredStatement.Block RewriteClauseExpressions(
        StructuredStatement.Block body,
        int caughtId,
        SemanticExpression.Local clauseLocal,
        TypeConstraint catchType) =>
        StructuredExpressionMap.Map(body, expr => RewriteClauseLeaf(expr, caughtId, clauseLocal, catchType));

    private static SemanticExpression RewriteClauseLeaf(
        SemanticExpression expr,
        int caughtId,
        SemanticExpression.Local clauseLocal,
        TypeConstraint catchType)
    {
        if (expr is SemanticExpression.Unary { Operator: "as" or "cast", Operand: var operand, Type: var castType }
            && IsCaughtRef(operand, caughtId)
            && TypeConstraintShape.Same(castType, catchType))
        {
            return clauseLocal;
        }

        if (expr is SemanticExpression.Local local && (local.Id == clauseLocal.Id || local.Id == caughtId))
        {
            return clauseLocal;
        }

        return expr;
    }

    private StructuredStatement.Block FoldWrapperLoads(StructuredStatement.Block handler)
    {
        var wrappers = new HashSet<int>();
        return FoldWrapperBlock(handler, wrappers);
    }

    private StructuredStatement.Block FoldWrapperBlock(
        StructuredStatement.Block block,
        HashSet<int> wrappers) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => FoldWrapperStatement(item, wrappers)));

    private StructuredStatement FoldWrapperStatement(
        StructuredStatement statement,
        HashSet<int> wrappers) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = FoldWrapperSemantic(semantic.Statement, wrappers)
            },
            StructuredStatement.Block nested => FoldWrapperBlock(nested, wrappers),
            StructuredStatement.If conditional => new StructuredStatement.If(
                FoldWrapperExpr(conditional.Condition, wrappers),
                FoldWrapperBlock(conditional.Then, new HashSet<int>(wrappers)),
                conditional.Else is { } otherwise
                    ? FoldWrapperBlock(otherwise, new HashSet<int>(wrappers))
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = FoldWrapperExpr(loop.Condition, wrappers),
                Body = FoldWrapperBlock(loop.Body, new HashSet<int>(wrappers))
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = FoldWrapperBlock(loop.Body, new HashSet<int>(wrappers)),
                Condition = FoldWrapperExpr(loop.Condition, wrappers)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = FoldWrapperSemantic(loop.Initializer, wrappers) as SemanticStatement.Assign ?? loop.Initializer,
                ExtraInitializers = loop.ExtraInitializers.IsDefault
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(e => FoldWrapperSemantic(e, wrappers) as SemanticStatement.Assign ?? e)],
                Condition = FoldWrapperExpr(loop.Condition, wrappers),
                Iterator = FoldWrapperSemantic(loop.Iterator, wrappers) as SemanticStatement.Assign ?? loop.Iterator,
                ExtraIterators = loop.ExtraIterators.IsDefault
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(e => FoldWrapperSemantic(e, wrappers) as SemanticStatement.Assign ?? e)],
                Body = FoldWrapperBlock(loop.Body, new HashSet<int>(wrappers))
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = FoldWrapperExpr(loop.Collection, wrappers),
                Body = FoldWrapperBlock(loop.Body, new HashSet<int>(wrappers))
            },
            StructuredStatement.Using resource => resource with
            {
                Initializer = FoldWrapperExpr(resource.Initializer, wrappers),
                Body = FoldWrapperBlock(resource.Body, new HashSet<int>(wrappers))
            },
            StructuredStatement.GotoCase gotoCase when gotoCase.CaseValue is { } cv => gotoCase with
            {
                CaseValue = FoldWrapperExpr(cv, wrappers)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = FoldWrapperExpr(selection.Selector, wrappers),
                Cases = selection.Cases.Select(c => c with
                {
                    Matches = [.. c.Matches.Select(m => FoldWrapperExpr(m, wrappers))],
                    Body = FoldWrapperBlock(c.Body, new HashSet<int>(wrappers))
                }).ToImmutableArray(),
                Default = FoldWrapperBlock(selection.Default, new HashSet<int>(wrappers))
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = FoldWrapperBlock(guarded.Body, new HashSet<int>(wrappers)),
                Handler = FoldWrapperBlock(guarded.Handler, new HashSet<int>(wrappers)),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : guarded.Catches.Select(c => c with
                    {
                        Filter = c.Filter is { } filter ? FoldWrapperExpr(filter, wrappers) : null,
                        Body = FoldWrapperBlock(c.Body, new HashSet<int>(wrappers))
                    }).ToImmutableArray(),
                Finally = guarded.Finally is { } fin ? FoldWrapperBlock(fin, new HashSet<int>(wrappers)) : null
            },
            _ => statement
        };

    private SemanticStatement FoldWrapperSemantic(
        SemanticStatement statement,
        HashSet<int> wrappers)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var value = FoldWrapperExpr(assign.Value, wrappers);
                if (assign.Target is SemanticExpression.Local local)
                {
                    if (StructuredCxxPersonality.IsCaughtWrapper(value)
                        || StructuredCxxPersonality.IsBeginCatch(value))
                    {
                        wrappers.Add(local.Id);
                    }
                    else
                    {
                        wrappers.Remove(local.Id);
                    }
                }

                return assign with { Value = value };
            case SemanticStatement.Expression expression:
                return expression with { Value = FoldWrapperExpr(expression.Value, wrappers) };
            case SemanticStatement.Return returned:
                return returned with
                {
                    Value = returned.Value is null ? null : FoldWrapperExpr(returned.Value, wrappers)
                };
            case SemanticStatement.Throw thrown:
                return thrown with { Value = thrown.Value is null ? null! : FoldWrapperExpr(thrown.Value, wrappers) };
            default:
                return statement;
        }
    }

    private SemanticExpression FoldWrapperExpr(
        SemanticExpression expression,
        IReadOnlySet<int> wrappers) =>
        SemanticExpressionMap.MapEvaluated(
            expression,
            node => StructuredCxxPersonality.TryOffsetZeroLoad(node, out var source)
                && IsWrapperSource(source, wrappers)
                ? StructuredCxxPersonality.CaughtException(node.Evidence)
                : node);

    private bool IsWrapperSource(
        SemanticExpression expression,
        IReadOnlySet<int> wrappers) =>
        StructuredCxxPersonality.IsWrapperBinding(expression)
        || expression is SemanticExpression.Local local && wrappers.Contains(local.Id);

    /// <param name="existing">这个 try 已经定下的 catch 变量（本趟再跑一遍时）：它的绑定当时已经删掉。</param>
    private (StructuredStatement.Block Handler, SemanticExpression.Local? Exception, TypeConstraint? CatchType)
        PromoteCaughtException(StructuredStatement.Block handler, SemanticExpression.Local? existing = null)
    {
        // `catch (T e)` 的类型过滤：il2cpp 在落地点先算 class_is_assignable_from(T 的 klass, ex->klass)，
        // 不匹配就再抛。再抛臂已经剥掉，这里把那次调用取走：它给出 catch 的类型，本身不是用户语句。
        handler = ExtractCatchTypeFilter(handler, out var filteredType);

        SemanticExpression.Local? exception = null;
        CollectCaughtAssigns(handler, ref exception);

        // 接异常的局部在处理器外面还有读：async 方法里 C# 编译器把 finally 摊开，catch 把异常存进局部，finally 体之后 `if (ex != null) throw ex`。
        // 它不是 catch 变量（catch 变量出不了处理器），绑定也不是残渣：另开一个 catch 变量，这句写成 `ex = e`。按「处理器里没读」删掉就是吞异常。
        if (exception is { } stored
            && ReadOutside(handler, stored.Id)
            && t_numbering?.Allocate(stored.Id) is { } own)
        {
            var caughtType = filteredType ?? StructuredCxxPersonality.ExceptionReference(stored.Evidence);
            var variable = new SemanticExpression.Local(own, "e", caughtType, stored.Evidence);
            return (RewriteCurrentScope(handler, expression => StructuredCxxPersonality.IsCaughtException(expression) ? variable : expression), variable, caughtType);
        }

        if (exception is { } caught)
        {
            handler = UnifyCaughtAliases(handler, caught);
        }
        else if (existing is { } kept && IsLocalRead(handler, kept.Id, skipBinding: true))
        {
            // 上一趟已经把 catch 变量定下、删了它的绑定，处理器还在读它：就是它。不能退到包装对象——类型过滤
            // 收进了臂里受 finally 落地点保护的嵌套 try 时，begin_catch 的包装局部还被过滤读着，会顶替掉 catch 变量，
            // 原 catch 变量的读就没了定义（ConsentWrapperAndroid.InvokeLoadMessage 的 ex.Message）。
            exception = kept;
            filteredType ??= kept.Type;
        }
        else
        {
            CollectWrapperAssigns(handler, ref exception);
        }

        if (exception is null || !IsLocalRead(handler, exception.Id, skipBinding: true))
        {
            return (DropUnreadBindings(handler, exception: null), null, filteredType);
        }

        var type = filteredType ?? StructuredCxxPersonality.ExceptionReference(exception.Evidence);
        var typed = exception with
        {
            Type = type,
            PreferredName = string.IsNullOrEmpty(exception.PreferredName) ? "e" : exception.PreferredName
        };
        var rewritten = RewriteHandler(
            BindOuterCaughtExpressions(DropUnreadBindings(handler, typed), typed),
            expression => expression is SemanticExpression.Local local && local.Id == typed.Id ? typed : expression);
        return (rewritten, typed, type);
    }

    /// <summary>
    /// 落地点开头的 <c>flag = class_is_assignable_from(klass(T), ex-&gt;klass)</c>（helper 地址对不上时是
    /// <c>call.unknown(call.unknown(typeof(T)) | typeof(T), load(load(ex)))</c>）。flag 只被那条已经剥掉的
    /// 再抛判断读过，取走整句、把 T 当 catch 类型。形状 2020–6000 一致：过滤永远在 begin_catch 之后、
    /// 用户语句之前。
    /// </summary>
    private static StructuredStatement.Block ExtractCatchTypeFilter(
        StructuredStatement.Block handler,
        out TypeConstraint? catchType)
    {
        catchType = null;
        var caughtSources = CollectCatchSourceLocals(handler);
        var statements = handler.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            var value = statements[index] switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local flag, Value: var assigned } }
                    when !IsLocalRead(handler, flag.Id, skipBinding: false) => assigned,
                // 过滤就写在再抛的条件里、没有先落进标志局部：剥再抛臂时留下的那一句（见 TryDropRethrowArm）。
                StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var bare } } => bare,
                _ => null
            };
            if (value is not null && CatchTypeFilter(value, statements[index].Evidence, caughtSources) is { } filtered)
            {
                catchType = filtered;
                return StructuredStatementFactory.Block(statements.RemoveAt(index));
            }
        }

        return handler;
    }

    /// <summary>
    /// 这个值是对捕获对象的一次类型过滤时，给出过滤的类型：
    /// 已经收成 <c>begin_catch as T</c> / <c>(T)begin_catch</c> 的（FoldWrapperLoads 可能先把 begin_catch 收成 caught.exception，类型仍在 SSA 上），
    /// 或者还是 <c>class_is_assignable_from(klass(T), ex-&gt;klass)</c> 那次调用。
    /// </summary>
    private static TypeConstraint? CatchTypeFilter(
        SemanticExpression value,
        EvidenceSet evidence,
        IReadOnlySet<int>? caughtSources = null)
    {
        if (TryBeginCatchAsType(value, caughtSources, out var asType) || TryTypedCaughtBinding(value, out asType))
        {
            return asType;
        }

        return UnknownCallArguments(value) is [var klassArgument, var exceptionKlass]
            && TypeOfKlassArgument(klassArgument) is { } type
            && IsExceptionKlassLoad(exceptionKlass)
                ? CatchableType(type, evidence)
                : null;
    }

    private static bool TryBeginCatchAsType(
        SemanticExpression value,
        IReadOnlySet<int>? caughtSources,
        out TypeConstraint type)
    {
        type = default!;
        var current = value;
        for (var depth = 0; depth < 3; depth++)
        {
            if (current is not SemanticExpression.Unary
                {
                    Operator: "as" or "cast",
                    Operand: var operand,
                    Type: { } asType
                })
            {
                return false;
            }

            if (StructuredCxxPersonality.IsBeginCatch(operand)
                || StructuredCxxPersonality.IsCaughtWrapper(operand)
                || StructuredCxxPersonality.IsCaughtException(operand)
                || (operand is SemanticExpression.Local local && caughtSources is not null && caughtSources.Contains(local.Id)))
            {
                if (asType is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key })
                {
                    type = CatchableType(key, value.Evidence);
                    return true;
                }

                return false;
            }

            current = operand;
        }

        return false;
    }

    private static bool TryTypedCaughtBinding(
        SemanticExpression value,
        out TypeConstraint type)
    {
        type = default!;
        if (!StructuredCxxPersonality.IsCaughtException(value)
            && !StructuredCxxPersonality.IsCaughtWrapper(value))
        {
            return false;
        }

        if (value.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key }
            && !string.Equals(key.Name, "Exception", StringComparison.Ordinal))
        {
            type = value.Type;
            return true;
        }

        return false;
    }

    /// <summary><c>call.unknown</c> 的实参表，intrinsic 与 Call 两种载体、外面可能套着宽度转换。</summary>
    private static SemanticExpression[]? UnknownCallArguments(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary unary; depth++)
        {
            current = unary.Operand;
        }

        return current switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } intrinsic => [.. intrinsic.Arguments],
            SemanticExpression.Call { DisplayName: "call.unknown" } call =>
                call.Receiver is { } receiver ? [receiver, .. call.Arguments] : [.. call.Arguments],
            _ => null
        };
    }

    /// <summary>
    /// C# 的 catch 类型必须派生自 <c>Exception</c>。<c>il2cpp_defaults.object_class</c>
    /// 的过滤对每个托管异常都成立，源码就是 <c>catch (Exception)</c>。
    /// </summary>
    private static TypeConstraint CatchableType(TypeKey type, EvidenceSet evidence)
    {
        if (type.Namespace == "System" && type.Name == "Object")
        {
            type = new TypeKey(
                string.IsNullOrEmpty(type.Assembly) ? "mscorlib.dll" : type.Assembly,
                "System",
                "Exception");
        }

        return new TypeConstraint.ManagedReference(type, evidence);
    }

    private static TypeKey? TypeOfKlassArgument(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 3; depth++)
        {
            switch (current)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: var name } usage
                    when name.StartsWith("metadata.type", StringComparison.Ordinal)
                        || name.StartsWith("typeof:", StringComparison.Ordinal):
                    // 名字里是被引用的类型；intrinsic 自己的 Type 在别的趟里可能已被定成 System.Type。
                    if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(name, out var assembly, out var fullName)
                        && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsed)
                    {
                        return parsed;
                    }

                    return usage.Type is TypeConstraint.ManagedReference { Type: { } typed }
                        && !string.Equals(typed.Name, "Type", StringComparison.Ordinal)
                        ? typed
                        : null;
                case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var inner] }:
                    current = inner;
                    continue;
                case SemanticExpression.Unary unary:
                    current = unary.Operand;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary><c>ex-&gt;klass</c>：对已绑定的异常对象（或经 wrapper 再读一层）读偏移 0。</summary>
    private static bool IsExceptionKlassLoad(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var target, ..] arguments
            }
            || (arguments.Length == 2 && !(SemanticConstants.TryInt64(arguments[1], out var offset) && offset == 0))
            || arguments.Length > 2)
        {
            return false;
        }

        return target is SemanticExpression.Local
            || StructuredCxxPersonality.IsCaughtException(target)
            || target is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var wrapper]
            } && (wrapper is SemanticExpression.Local || StructuredCxxPersonality.IsCaughtException(wrapper) || wrapper is SemanticExpression.RuntimeIntrinsic { Name: StructuredCxxPersonality.CaughtWrapperName });
    }

    private static void CollectCaughtAssigns(
        StructuredStatement statement,
        ref SemanticExpression.Local? exception)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            } when StructuredCxxPersonality.IsCaughtException(value):
                exception = local;
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectCaughtAssigns(child, ref exception);
                }

                break;
            case StructuredStatement.If conditional:
                CollectCaughtAssigns(conditional.Then, ref exception);
                if (conditional.Else is { } otherwise)
                {
                    CollectCaughtAssigns(otherwise, ref exception);
                }

                break;
            case StructuredStatement.While loop:
                CollectCaughtAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.DoWhile loop:
                CollectCaughtAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.For loop:
                CollectCaughtAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.ForEach loop:
                CollectCaughtAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.Using resource:
                CollectCaughtAssigns(resource.Body, ref exception);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectCaughtAssigns(item.Body, ref exception);
                }

                CollectCaughtAssigns(selection.Default, ref exception);
                break;
            case StructuredStatement.Try guarded:
                // 仅深入外层 catch 作用域内的 try 体与 finally；嵌套 catch 处理器属于它自己的异常作用域，
                // 绝不能把内层 catch 的异常局部错认成外层 catch 变量。
                CollectCaughtAssigns(guarded.Body, ref exception);
                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    CollectCaughtAssigns(finallyBlock, ref exception);
                }

                break;
        }
    }

    /// <summary>
    /// 同一个异常对象常同时落在两个寄存器里：catch 类型过滤后的 ex（<c>as(begin_catch)</c>）和 il2cpp 的 <c>__exception_local</c>。
    /// 只被赋过 <c>caught.exception()</c> 的局部都是这个 catch 变量：读一起换成选中的那颗（绑定随之重复，随后一起删），
    /// 否则落选那颗的读就没了定义（HeseriKit 的 <c>catch (Exception e)</c> 里 <c>e.Message</c> 写成「未定义局部值」）。
    /// </summary>
    private static StructuredStatement.Block UnifyCaughtAliases(StructuredStatement.Block handler, SemanticExpression.Local caught)
    {
        var aliases = new HashSet<int>();
        CollectCaughtIds(handler, aliases);
        aliases.Remove(caught.Id);
        aliases.RemoveWhere(id => WrittenBesidesBinding(handler, id));
        return aliases.Count == 0
            ? handler
            : StructuredExpressionMap.Map(
                handler,
                expression => expression is SemanticExpression.Local local && aliases.Contains(local.Id) ? caught : expression);
    }

    private static void CollectCaughtIds(StructuredStatement statement, HashSet<int> ids)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
            } when StructuredCxxPersonality.IsCaughtException(value) || StructuredCxxPersonality.IsCaughtWrapper(value):
                // 包装局部上的零位移读已经收了（FoldWrapperLoads），还在读它的是落地点上逐类型的过滤（`x = 包装 as T`）：过滤的就是异常对象。
                ids.Add(local.Id);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectCaughtIds(child, ids);
                }

                break;
            case StructuredStatement.If conditional:
                CollectCaughtIds(conditional.Then, ids);
                if (conditional.Else is { } otherwise)
                {
                    CollectCaughtIds(otherwise, ids);
                }

                break;
            case StructuredStatement.Try guarded:
                CollectCaughtIds(guarded.Body, ids);
                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    CollectCaughtIds(finallyBlock, ids);
                }

                break;
            case StructuredStatement.While loop:
                CollectCaughtIds(loop.Body, ids);
                break;
            case StructuredStatement.DoWhile loop:
                CollectCaughtIds(loop.Body, ids);
                break;
            case StructuredStatement.For loop:
                CollectCaughtIds(loop.Body, ids);
                break;
            case StructuredStatement.ForEach loop:
                CollectCaughtIds(loop.Body, ids);
                break;
            case StructuredStatement.Using resource:
                CollectCaughtIds(resource.Body, ids);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectCaughtIds(item.Body, ids);
                }

                CollectCaughtIds(selection.Default, ids);
                break;
        }
    }

    private static bool WrittenBesidesBinding(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
            } when target == id && (StructuredCxxPersonality.IsCaughtException(value) || StructuredCxxPersonality.IsCaughtWrapper(value)) => false,
            StructuredStatement.Block block => block.Statements.Any(item => WrittenBesidesBinding(item, id)),
            StructuredStatement.If conditional =>
                StructuredLocalWrites.Writes(conditional.Condition, id)
                || WrittenBesidesBinding(conditional.Then, id)
                || conditional.Else is { } otherwise && WrittenBesidesBinding(otherwise, id),
            StructuredStatement.Try guarded =>
                (guarded.Exception?.Id == id && !guarded.IsFinally)
                || WrittenBesidesBinding(guarded.Body, id)
                || (guarded.EffectiveFinally is { } fin && WrittenBesidesBinding(fin, id))
                || (!ReferenceEquals(guarded.Handler, guarded.EffectiveFinally) && StructuredLocalWrites.Writes(guarded.Handler, id))
                || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                    c.Exception?.Id == id
                    || (c.Filter is { } filter && StructuredLocalWrites.Writes(filter, id))
                    || StructuredLocalWrites.Writes(c.Body, id))),
            StructuredStatement.While loop =>
                StructuredLocalWrites.Writes(loop.Condition, id)
                || WrittenBesidesBinding(loop.Body, id),
            StructuredStatement.DoWhile loop =>
                StructuredLocalWrites.Writes(loop.Condition, id)
                || WrittenBesidesBinding(loop.Body, id),
            StructuredStatement.For loop =>
                StructuredLocalWrites.Writes(loop.Initializer, id)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => StructuredLocalWrites.Writes(e, id)))
                || StructuredLocalWrites.Writes(loop.Condition, id)
                || StructuredLocalWrites.Writes(loop.Iterator, id)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => StructuredLocalWrites.Writes(e, id)))
                || WrittenBesidesBinding(loop.Body, id),
            StructuredStatement.ForEach loop =>
                (loop.Item?.Id == id)
                || StructuredLocalWrites.Writes(loop.Collection, id)
                || WrittenBesidesBinding(loop.Body, id),
            StructuredStatement.Using resource =>
                (resource.Resource.Id == id)
                || StructuredLocalWrites.Writes(resource.Initializer, id)
                || WrittenBesidesBinding(resource.Body, id),
            StructuredStatement.Switch selection =>
                StructuredLocalWrites.Writes(selection.Selector, id)
                || selection.Cases.Any(c =>
                    c.Matches.Any(m => StructuredLocalWrites.Writes(m, id))
                    || WrittenBesidesBinding(c.Body, id))
                || WrittenBesidesBinding(selection.Default, id),
            _ => StructuredLocalWrites.Writes(statement, id)
        };

    /// <summary>
    /// 仅在当前 catch 处理器自身作用域（含其内的 <c>try</c> 体与 <c>finally</c>，但不跨越嵌套 <c>catch</c>）中，
    /// 将残留的 <c>caught.exception()</c> / <c>caught.wrapper()</c> 替换为已定下的 catch 变量 <paramref name="typed"/>
    /// （例如 <c>e = caught.exception()</c> 因 <c>e</c> 后续有别处赋值而未并入 <c>typed</c> 时，写成 <c>e = e2</c> 而非遗留未绑定内建）。
    /// </summary>
    private static StructuredStatement.Block BindOuterCaughtExpressions(
        StructuredStatement.Block block,
        SemanticExpression.Local typed) =>
        RewriteCurrentScope(
            block,
            expr => StructuredCxxPersonality.IsCaughtException(expr) || StructuredCxxPersonality.IsCaughtWrapper(expr)
                ? typed
                : expr);

    /// <summary>
    /// 仅在当前 catch 处理器自身作用域（含其内的 <c>try</c> 体与 <c>finally</c>，但不跨越嵌套 <c>catch</c> 处理器或 <c>Lambda</c> 体）中改写求值表达式。
    /// </summary>
    private static StructuredStatement.Block RewriteCurrentScope(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> replace)
    {
        SemanticStatement.Assign MapAssign(SemanticStatement.Assign assign) =>
            SemanticExpressionMap.MapEvaluated(assign, replace) is SemanticStatement.Assign mapped
                ? mapped
                : assign;

        StructuredStatement Visit(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => semantic with
                {
                    Statement = SemanticExpressionMap.MapEvaluated(semantic.Statement, replace)
                },
                StructuredStatement.Block nested => RewriteCurrentScope(nested, replace),
                StructuredStatement.If conditional => new StructuredStatement.If(
                    SemanticExpressionMap.MapEvaluated(conditional.Condition, replace),
                    RewriteCurrentScope(conditional.Then, replace),
                    conditional.Else is { } otherwise ? RewriteCurrentScope(otherwise, replace) : null,
                    conditional.Evidence),
                StructuredStatement.While loop => loop with
                {
                    Condition = SemanticExpressionMap.MapEvaluated(loop.Condition, replace),
                    Body = RewriteCurrentScope(loop.Body, replace)
                },
                StructuredStatement.DoWhile loop => loop with
                {
                    Body = RewriteCurrentScope(loop.Body, replace),
                    Condition = SemanticExpressionMap.MapEvaluated(loop.Condition, replace)
                },
                StructuredStatement.For loop => loop with
                {
                    Initializer = MapAssign(loop.Initializer),
                    ExtraInitializers = loop.ExtraInitializers.IsDefault
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(MapAssign)],
                    Condition = SemanticExpressionMap.MapEvaluated(loop.Condition, replace),
                    Iterator = MapAssign(loop.Iterator),
                    ExtraIterators = loop.ExtraIterators.IsDefault
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(MapAssign)],
                    Body = RewriteCurrentScope(loop.Body, replace)
                },
                StructuredStatement.ForEach loop => loop with
                {
                    Collection = SemanticExpressionMap.MapEvaluated(loop.Collection, replace),
                    Body = RewriteCurrentScope(loop.Body, replace)
                },
                StructuredStatement.Using resource => resource with
                {
                    Initializer = SemanticExpressionMap.MapEvaluated(resource.Initializer, replace),
                    Body = RewriteCurrentScope(resource.Body, replace)
                },
                StructuredStatement.GotoCase gotoCase when gotoCase.CaseValue is { } cv => gotoCase with
                {
                    CaseValue = SemanticExpressionMap.MapEvaluated(cv, replace)
                },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = SemanticExpressionMap.MapEvaluated(selection.Selector, replace),
                    Cases = [.. selection.Cases.Select(c => c with
                    {
                        Matches = [.. c.Matches.Select(m => SemanticExpressionMap.MapEvaluated(m, replace))],
                        Body = RewriteCurrentScope(c.Body, replace)
                    })],
                    Default = RewriteCurrentScope(selection.Default, replace)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = RewriteCurrentScope(guarded.Body, replace),
                    Handler = guarded.IsFinally && guarded.Finally is null
                        ? RewriteCurrentScope(guarded.Handler, replace)
                        : guarded.Handler,
                    Finally = guarded.Finally is { } fin ? RewriteCurrentScope(fin, replace) : null
                },
                _ => statement
            };

        return block with { Statements = [.. block.Statements.Select(Visit)] };
    }

    private static void CollectWrapperAssigns(
        StructuredStatement statement,
        ref SemanticExpression.Local? exception)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            } when StructuredCxxPersonality.IsCaughtWrapper(value):
                exception = local;
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectWrapperAssigns(child, ref exception);
                }

                break;
            case StructuredStatement.If conditional:
                CollectWrapperAssigns(conditional.Then, ref exception);
                if (conditional.Else is { } otherwise)
                {
                    CollectWrapperAssigns(otherwise, ref exception);
                }

                break;
            case StructuredStatement.While loop:
                CollectWrapperAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.DoWhile loop:
                CollectWrapperAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.For loop:
                CollectWrapperAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.ForEach loop:
                CollectWrapperAssigns(loop.Body, ref exception);
                break;
            case StructuredStatement.Using resource:
                CollectWrapperAssigns(resource.Body, ref exception);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectWrapperAssigns(item.Body, ref exception);
                }

                CollectWrapperAssigns(selection.Default, ref exception);
                break;
            case StructuredStatement.Try guarded:
                // 内层 try 的 body 与 finally 仍属于当前外层 catch 作用域；内层 Handler / Catches 是内层自己的捕获变量，绝不可绑到外层 catch。
                CollectWrapperAssigns(guarded.Body, ref exception);
                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    CollectWrapperAssigns(finallyBlock, ref exception);
                }

                break;
        }
    }

    /// <summary>方法里这个局部被读的次数比这个处理器里多。</summary>
    private bool ReadOutside(StructuredStatement.Block handler, int localId) =>
        t_method is { } method && CountReads(method, localId) > CountReads(handler, localId);

    private static int CountReads(StructuredStatement statement, int localId)
    {
        var mentions = StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Count(local => local.Id == localId);
        var targets = 0;
        void Visit(StructuredStatement item)
        {
            if (item is StructuredStatement.Block blk)
            {
                foreach (var inner in blk.Statements)
                {
                    Visit(inner);
                }

                return;
            }

            if (item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } && target.Id == localId)
            {
                targets++;
            }

            StructuredRewrite.MapChildren(item, JumpScope.Root(null), (child, _) =>
            {
                foreach (var inner in child.Statements)
                {
                    Visit(inner);
                }

                return child;
            });
        }

        Visit(statement);
        return mentions - targets;
    }

    private static bool IsLocalRead(
        StructuredStatement statement,
        int localId,
        bool skipBinding)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                if (skipBinding
                    && assign.Target is SemanticExpression.Local { Id: var target }
                    && target == localId
                    && (StructuredCxxPersonality.IsCaughtException(assign.Value)
                        || StructuredCxxPersonality.IsCaughtWrapper(assign.Value)))
                {
                    return false;
                }

                if (assign.Target is SemanticExpression.Local { Id: var written }
                    && written == localId)
                {
                    return UsesLocal(assign.Value, localId);
                }

                return UsesLocal(assign.Value, localId) || UsesLocal(assign.Target, localId);
            case StructuredStatement.Semantic { Statement: var semantic }:
                return UsesLocal(semantic, localId);
            case StructuredStatement.Block block:
                return block.Statements.Any(item => IsLocalRead(item, localId, skipBinding));
            case StructuredStatement.If conditional:
                return UsesLocal(conditional.Condition, localId)
                    || IsLocalRead(conditional.Then, localId, skipBinding)
                    || conditional.Else is { } otherwise
                    && IsLocalRead(otherwise, localId, skipBinding);
            case StructuredStatement.While loop:
                return UsesLocal(loop.Condition, localId)
                    || IsLocalRead(loop.Body, localId, skipBinding);
            case StructuredStatement.DoWhile loop:
                return IsLocalRead(loop.Body, localId, skipBinding)
                    || UsesLocal(loop.Condition, localId);
            case StructuredStatement.For loop:
                return UsesLocal(loop.Initializer, localId)
                    || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => UsesLocal(e, localId)))
                    || UsesLocal(loop.Condition, localId)
                    || UsesLocal(loop.Iterator, localId)
                    || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => UsesLocal(e, localId)))
                    || IsLocalRead(loop.Body, localId, skipBinding);
            case StructuredStatement.ForEach loop:
                return UsesLocal(loop.Collection, localId)
                    || IsLocalRead(loop.Body, localId, skipBinding);
            case StructuredStatement.Using resource:
                return UsesLocal(resource.Initializer, localId)
                    || IsLocalRead(resource.Body, localId, skipBinding);
            case StructuredStatement.Switch selection:
                return UsesLocal(selection.Selector, localId)
                    || selection.Cases.Any(c => IsLocalRead(c.Body, localId, skipBinding))
                    || IsLocalRead(selection.Default, localId, skipBinding);
            case StructuredStatement.Try guarded:
                return IsLocalRead(guarded.Body, localId, skipBinding)
                    || IsLocalRead(guarded.Handler, localId, skipBinding)
                    || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                        (c.Filter is { } f && UsesLocal(f, localId)) || IsLocalRead(c.Body, localId, skipBinding)))
                    || (guarded.Finally is { } fin && IsLocalRead(fin, localId, skipBinding));
            default:
                return false;
        }
    }

    private static bool UsesLocal(SemanticStatement statement, int localId)
    {
        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local { Id: var id } && id == localId)
            {
                return true;
            }
        }

        return false;
    }

    private static bool UsesLocal(SemanticExpression expression, int localId)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local { Id: var id } && id == localId)
            {
                return true;
            }
        }

        return false;
    }

    private static StructuredStatement.Block DropUnreadBindings(
        StructuredStatement.Block handler,
        SemanticExpression.Local? exception)
    {
        var reads = new HashSet<int>();
        CollectReads(handler, reads, exception);
        return StripBindings(handler, reads, exception);
    }

    private static void CollectReads(
        StructuredStatement statement,
        ISet<int> reads,
        SemanticExpression.Local? exception)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            } when IsCatchBinding(assign, exception):
                return;
            case StructuredStatement.Semantic { Statement: var semantic }:
                foreach (var node in SemanticExpressionWalk.All(semantic))
                {
                    if (node is SemanticExpression.Local local
                        && (exception is null || local.Id != exception.Id
                            || semantic is not SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local { Id: var target }
                            }
                            || target != local.Id))
                    {
                        reads.Add(local.Id);
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectReads(child, reads, exception);
                }

                break;
            case StructuredStatement.If conditional:
                AddLocalReads(conditional.Condition, reads);
                CollectReads(conditional.Then, reads, exception);
                if (conditional.Else is { } otherwise)
                {
                    CollectReads(otherwise, reads, exception);
                }

                break;
            case StructuredStatement.While loop:
                AddLocalReads(loop.Condition, reads);
                CollectReads(loop.Body, reads, exception);
                break;
            case StructuredStatement.DoWhile loop:
                CollectReads(loop.Body, reads, exception);
                AddLocalReads(loop.Condition, reads);
                break;
            case StructuredStatement.For loop:
                CollectReads(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence), reads, exception);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var init in loop.ExtraInitializers)
                    {
                        CollectReads(new StructuredStatement.Semantic(init, loop.Evidence), reads, exception);
                    }
                }

                AddLocalReads(loop.Condition, reads);
                CollectReads(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence), reads, exception);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var iter in loop.ExtraIterators)
                    {
                        CollectReads(new StructuredStatement.Semantic(iter, loop.Evidence), reads, exception);
                    }
                }

                CollectReads(loop.Body, reads, exception);
                break;
            case StructuredStatement.ForEach loop:
                AddLocalReads(loop.Collection, reads);
                CollectReads(loop.Body, reads, exception);
                break;
            case StructuredStatement.Using scope:
                AddLocalReads(scope.Initializer, reads);
                CollectReads(scope.Body, reads, exception);
                break;
            case StructuredStatement.Switch selection:
                AddLocalReads(selection.Selector, reads);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        AddLocalReads(match, reads);
                    }

                    CollectReads(item.Body, reads, exception);
                }

                CollectReads(selection.Default, reads, exception);
                break;
            case StructuredStatement.Try guarded:
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        AddLocalReads(filter, reads);
                    }
                }

                foreach (var child in StructuredBlocks.Children(guarded))
                {
                    CollectReads(child, reads, exception);
                }

                break;
        }
    }

    private static void AddLocalReads(SemanticExpression expression, ISet<int> reads)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                reads.Add(local.Id);
            }
        }
    }

    private static StructuredStatement.Block StripBindings(
        StructuredStatement.Block block,
        IReadOnlySet<int> reads,
        SemanticExpression.Local? exception)
    {
        var output = new List<StructuredStatement>();
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign assign
                } when IsCatchBinding(assign, exception)
                    && assign.Target is SemanticExpression.Local local
                    && (exception is { Id: var id } && local.Id == id
                        || !reads.Contains(local.Id)):
                    continue;
                case StructuredStatement.Block nested:
                    output.AddRange(StripBindings(nested, reads, exception).Statements);
                    continue;
                case StructuredStatement.Try guarded:
                    output.Add(guarded with
                    {
                        Body = StripBindings(guarded.Body, reads, exception),
                        Handler = guarded.IsFinally && guarded.Finally is null
                            ? StripBindings(guarded.Handler, reads, exception)
                            : guarded.Handler,
                        Finally = guarded.Finally is { } fin ? StripBindings(fin, reads, exception) : null
                    });
                    continue;
                default:
                    output.Add(StructuredRewrite.MapBlocks(statement, child => StripBindings(child, reads, exception)));
                    continue;
            }
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool IsCatchBinding(
        SemanticStatement.Assign assign,
        SemanticExpression.Local? exception) =>
        StructuredCxxPersonality.IsCaughtException(assign.Value)
        || StructuredCxxPersonality.IsCaughtWrapper(assign.Value)
        || exception is { } caught
            && assign.Target is SemanticExpression.Local local
            && local.Id == caught.Id
            && StructuredCxxPersonality.IsCaughtException(assign.Value);

    private static StructuredStatement.Block RewriteHandler(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> rewrite) =>
        StructuredExpressionMap.Map(block, rewrite);
}
