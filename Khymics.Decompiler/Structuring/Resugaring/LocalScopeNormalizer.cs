using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 决定哪些局部必须提前声明。
///
/// C# 的局部只在声明所在的那层花括号里活着，而反编译出来的赋值经常落在 <c>if</c> 里、读却在
/// 外面；这种局部只能提前声明。但"用一次就完"的局部占了大多数，把它们一律提到方法开头，
/// 开头就是几十行 <c>default</c>，源码里那句 <c>float t = ...;</c> 反而看不见了。
///
/// 判据是作用域包含关系：首次赋值所在的块能不能盖住这个局部的其余出现。盖得住就留在原地，
/// 由发射器在首次赋值处写成带类型的声明；盖不住才提。提到的位置是所有出现的最近公共块，
/// 不是一律方法顶——<c>if (ok) { if (c) x = a; else x = b; use(x); }</c> 的 <c>x</c>
/// 声明应落在 <c>ok</c> 那一层。两臂开头都是给它赋值时写成 <c>T x;</c>，不必 <c>default</c>。
/// <c>out</c> 实参是一次写入，算赋值——C# 允许 <c>M(out float enter)</c> 当声明点。
/// </summary>
internal static class LocalScopeNormalizer
{
    public static StructuredStatement.Block Normalize(
        StructuredStatement.Block body,
        StructuringFallback fallback,
        int localBucket = 0)
    {
        var scan = new Scan(localBucket);
        scan.VisitBlock(body, parent: -1, indexInParent: -1);
        // goto 能跳过声明，但那只要求「跨标签使用」的局部提前声明。
        // 整份 SSA 活集都抬到方法顶，开头就是几十行 default，源码里的
        // `float t = ...` 反而看不见。Dispatcher 同样按标签区域判，不整表提升。
        _ = fallback;
        var written = WrittenLocals(body);
        var defined = CSharpSymbolNames.DefinedLocals(body);
        var uninitializedFieldOnlyLocals = CollectUninitializedFieldReadOnlyLocals(body, defined);
        var capturedLocals = StructuredLiveness.CollectCaptured(body);
        var insertions = new Dictionary<int, List<(int Index, SemanticExpression.Local Local)>>();
        foreach (var tracked in scan.Locals.Values)
        {
            if (scan.IsCatchLocal(tracked.Local.Id)
                || !scan.NeedsHoist(tracked) && !scan.SpansLabeledRegions(tracked))
            {
                continue;
            }

            // 整个体里没有任何一处写它的局部（没有整值赋值 / out 实参，也没有经它的字段写、按地址写、按引用交出去）：
            // 它的读由发射器写成「未定义局部值」，那是缺陷标记。在这里补一句 default 它就算「有定义」，发射成 `float x = 0f;`，
            // 读到的 0 和真算出来的值再也分不出——前面哪一趟把定义弄丢了（帧上一格的写被删、读被提成局部）都悄悄变成 0。
            if (!written.Contains(tracked.Local.Id) || uninitializedFieldOnlyLocals.Contains(tracked.Local.Id))
            {
                continue;
            }

            var point = scan.InsertionPoint(tracked);
            // 插入点在循环里、那里有对它的写、从插入点起又证不出每次读之前都写过：值是绕回边带进来的，
            // 循环体里的 default 每圈都会把它冲掉——同 NormalizeFinal，声明挪到最外层那个循环之前。
            // 但被 lambda / 局部函数捕获的循环内变量绝不可提到循环外（C# 5+ 每轮独立闭包实例语义）！
            if (scan.InLoop(point.Block)
                && !capturedLocals.Contains(tracked.Local.Id)
                && tracked.Occurrences.Any(occurrence => occurrence.IsAssignment)
                && !scan.WrittenBeforeEveryRead(point, tracked.Local.Id))
            {
                point = scan.OutsideLoops(point);
            }

            Add(insertions, point.Block, point.Index, tracked.Local);
        }

        return Apply(body, insertions);
    }

    /// <summary>
    /// 结构化的最后一步：<see cref="Normalize"/> 之后还有几十趟 resugaring，共享尾巴的复制、
    /// skip-goto 反转、foreach / using 收拢都会把局部的首次赋值挪进更深的块，或把读挪到它前面。
    /// 发射器在首次赋值处写声明，这时就成了 CS0103。这里按最终的树再核对一遍，只补仍然不成立的声明：
    /// 首次出现不是赋值、首次赋值的块盖不住其余出现，或者（方法里有 goto 时）它能被 goto 跳过。
    /// <list type="bullet">
    /// <item>方法里还有标签：声明在方法顶并写 <c>default</c>。方法顶每次调用只走一次、
    /// 局部此时还没有值，赋 <c>default</c> 不改语义；goto 跳过的路径上也明确赋值（不出 CS0165）。</item>
    /// <item>没有标签：声明在所有出现的最近公共块、首次出现之前，同 <see cref="Normalize"/> 写 <c>default</c>。
    /// 那个块在循环体里时改到最外层那个循环之前：循环体顶上的 <c>default</c> 会把上一轮带过来的值冲掉
    /// （首次出现是读的局部多半就是这种回边值）；循环之前那一处每次调用只走一次，局部还没有值。</item>
    /// </list>
    /// 声明本来就成立的局部（包括 <see cref="Normalize"/> 已经放到方法顶的）原样不动。
    /// </summary>
    public static StructuredStatement.Block NormalizeFinal(
        StructuredStatement.Block body,
        int localBucket = 0,
        bool sink = true)
    {
        var capturedByLambda = LocalFunctionPlacement.Captures(body);
        var capturedLocals = StructuredLiveness.CollectCaptured(body);
        var scan = new Scan(localBucket, skipAbiPlaceholders: true, capturedByLambda);
        scan.VisitBlock(body, parent: -1, indexInParent: -1);
        scan.AdoptOrphans();
        var labeled = scan.HasLabels && scan.HasJumps;
        var defined = CSharpSymbolNames.DefinedLocals(body);
        var insertions = new Dictionary<int, List<(int Index, SemanticExpression.Local Local)>>();
        foreach (var tracked in scan.Locals.Values)
        {
            // 从没赋过值的局部，发射器写成「未定义局部值」占位：那是缺陷标记，不补成 default 掩盖掉。
            if (scan.IsCatchLocal(tracked.Local.Id)
                || scan.IsHeadDeclared(tracked.Local.Id)
                || !defined.Contains(tracked.Local.Id))
            {
                continue;
            }

            if (!scan.NeedsHoist(tracked) && !scan.CanSkipFirstAssignment(tracked))
            {
                continue;
            }

            if (labeled && !capturedLocals.Contains(tracked.Local.Id))
            {
                Add(insertions, 0, 0, tracked.Local);
                continue;
            }

            var insertion = scan.InsertionPoint(tracked);
            // 被 lambda / 局部函数捕获的循环内变量绝不可提到循环外（C# 5+ 每轮独立闭包实例语义）！
            var (block, index) = capturedLocals.Contains(tracked.Local.Id)
                ? insertion
                : scan.OutsideLoops(insertion);
            Add(insertions, block, index, tracked.Local);
        }

        var declared = Apply(body, insertions);
        if (labeled)
        {
            return declared;
        }

        var released = InitializeUnprovenDeclarations(ReleaseDefaultDeclarations(declared));
        // goto 都消掉了：早先为它们提到方法顶、又证明了读不到的声明不再需要待在那里，按最终的树再放一次，`for (i = 0; …)` 也才写得成 `for (int i = 0; …)`。
        // 但外层分配、循环内被闭包捕获的共享变量作用域锚点（`x = Uninitialized()`）绝不可剥离下沉到循环体内！
        return sink && WithoutPlaceholders(released, capturedLocals) is var sunk && !ReferenceEquals(sunk, released)
            ? NormalizeFinal(sunk, localBucket, sink: false)
            : released;
    }

    /// <summary>去掉各层块里的 <c>x = Uninitialized()</c>（保留外层分配、内层循环闭包捕获的共享作用域锚点）；没有时返回原对象。</summary>
    private static StructuredStatement.Block WithoutPlaceholders(
        StructuredStatement.Block body,
        IReadOnlySet<int> capturedLocals)
    {
        var kept = new List<StructuredStatement>(body.Statements.Length);
        var changed = false;
        for (var i = 0; i < body.Statements.Length; i++)
        {
            var statement = body.Statements[i];
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" } }
                }
                && !(capturedLocals.Contains(targetLocal.Id)
                    && IsCapturedInLaterLoop(body.Statements, i + 1, targetLocal.Id)))
            {
                changed = true;
                continue;
            }

            var inner = statement switch
            {
                StructuredStatement.Block block => WithoutPlaceholders(block, capturedLocals),
                StructuredStatement.If conditional => Same(conditional, conditional with
                {
                    Then = WithoutPlaceholders(conditional.Then, capturedLocals),
                    Else = conditional.Else is { } otherwise ? WithoutPlaceholders(otherwise, capturedLocals) : null
                }),
                StructuredStatement.While loop => Same(loop, loop with { Body = WithoutPlaceholders(loop.Body, capturedLocals) }),
                StructuredStatement.DoWhile loop => Same(loop, loop with { Body = WithoutPlaceholders(loop.Body, capturedLocals) }),
                StructuredStatement.For loop => Same(loop, loop with { Body = WithoutPlaceholders(loop.Body, capturedLocals) }),
                StructuredStatement.ForEach loop => Same(loop, loop with { Body = WithoutPlaceholders(loop.Body, capturedLocals) }),
                StructuredStatement.Using scope => Same(scope, scope with { Body = WithoutPlaceholders(scope.Body, capturedLocals) }),
                StructuredStatement.Switch selection => Same(selection, selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = WithoutPlaceholders(item.Body, capturedLocals) })],
                    Default = WithoutPlaceholders(selection.Default, capturedLocals)
                }),
                StructuredStatement.Try guarded => Same(guarded, guarded with
                {
                    Body = WithoutPlaceholders(guarded.Body, capturedLocals),
                    Handler = WithoutPlaceholders(guarded.Handler, capturedLocals),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with { Body = WithoutPlaceholders(c.Body, capturedLocals) })],
                    Finally = guarded.Finally is { } fin ? WithoutPlaceholders(fin, capturedLocals) : null
                }),
                _ => statement
            };
            changed |= !ReferenceEquals(inner, statement);
            kept.Add(inner);
        }

        return changed ? StructuredStatementFactory.Block(kept) : body;
    }

    private static bool IsCapturedInLaterLoop(
        ImmutableArray<StructuredStatement> statements,
        int startIndex,
        int localId)
    {
        for (var i = startIndex; i < statements.Length; i++)
        {
            if (ContainsLoopCapturing(statements[i], localId, inLoop: false))
            {
                return true;
            }
        }

        return false;

        static bool ContainsLoopCapturing(StructuredStatement stmt, int localId, bool inLoop)
        {
            if (inLoop
                && StructuredExpressionWalk.All(stmt)
                    .OfType<SemanticExpression.Lambda>()
                    .Any(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Any(l => l.Id == localId)))
            {
                return true;
            }

            return stmt switch
            {
                StructuredStatement.Block b => b.Statements.Any(s => ContainsLoopCapturing(s, localId, inLoop)),
                StructuredStatement.If c => ContainsLoopCapturing(c.Then, localId, inLoop)
                    || (c.Else is { } el && ContainsLoopCapturing(el, localId, inLoop)),
                StructuredStatement.While w => ContainsLoopCapturing(w.Body, localId, inLoop: true),
                StructuredStatement.DoWhile dw => ContainsLoopCapturing(dw.Body, localId, inLoop: true),
                StructuredStatement.For f => ContainsLoopCapturing(f.Body, localId, inLoop: true),
                StructuredStatement.ForEach fe => ContainsLoopCapturing(fe.Body, localId, inLoop: true),
                StructuredStatement.Using u => ContainsLoopCapturing(u.Body, localId, inLoop),
                StructuredStatement.Switch sw => sw.Cases.Any(c => ContainsLoopCapturing(c.Body, localId, inLoop))
                    || (sw.Default is { } def && ContainsLoopCapturing(def, localId, inLoop)),
                StructuredStatement.Try t => ContainsLoopCapturing(t.Body, localId, inLoop)
                    || ContainsLoopCapturing(t.Handler, localId, inLoop)
                    || (!t.Catches.IsDefaultOrEmpty && t.Catches.Any(c => ContainsLoopCapturing(c.Body, localId, inLoop)))
                    || (t.Finally is { } fin && ContainsLoopCapturing(fin, localId, inLoop)),
                _ => false
            };
        }
    }

    /// <summary>记录的 with 总给新对象：内容没变（用 Dump 比太贵，比各子块引用）时还回原对象。</summary>
    private static StructuredStatement Same(StructuredStatement original, StructuredStatement rewritten) =>
        StructuredEntryTestedDoWhilePass.Children(original).SequenceEqual(StructuredEntryTestedDoWhilePass.Children(rewritten))
            ? original
            : rewritten;

    /// <summary>
    /// 首次出现就是 <c>x = default</c> 的局部（作用域提升补的声明——两臂都赋值、汇合后才读的局部大多是这种——或 lowering 的清零）
    /// 先当成不带初值的声明，交给 <see cref="InitializeUnprovenDeclarations"/> 按 C# 明确赋值判：每次读之前每条路径都写过时
    /// 这个 default 读不到，写成 <c>T x;</c>；证不出的照旧 <c>= default</c>。只改块里的语句：for 的初始化句不动（<c>for (T i; …)</c> 不合法）。
    /// </summary>
    private static StructuredStatement.Block ReleaseDefaultDeclarations(StructuredStatement.Block body)
    {
        var first = new Dictionary<int, SemanticStatement.Assign?>();
        CollectFirstOccurrences(body, first, defaults: true);
        var declarations = first
            .Where(pair => pair.Value is { Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" } })
            .ToDictionary(pair => pair.Key, pair => (SemanticStatement)pair.Value!);
        if (declarations.Count == 0)
        {
            return body;
        }

        // 证不出的那些随后由 InitializeUnprovenDeclarations 改回 default；判不了的结构（返回空不等于都证得）整份不动。
        var released = InitializePlaceholders(
            body,
            new HashSet<SemanticStatement>(declarations.Values, ReferenceEqualityComparer.Instance),
            "Uninitialized");
        _ = StructuredDefiniteAssignment.Unproven(released, declarations.Keys.ToHashSet(), out var supported);
        return supported ? released : body;
    }

    /// <summary>
    /// <c>x = Uninitialized()</c>（φ 占位）在首次出现处发射成不带初值的 <c>T x;</c>，C# 要求每次读之前每条路径都赋过值。
    /// 支配树版用旗标汇合时，读在 <c>if (!flag)</c> 下、写只在旗标为假的那几条路上，C# 证不出（CS0165）：
    /// 这种局部的首个占位改成 <c>default</c>（<see cref="StructuredDefiniteAssignment"/>）。占位处的值本来就无意义、
    /// 首次出现之前它也还没有值，写 default 不动语义。方法里有标签时声明已按上面的规则提到方法顶并写 default。
    /// </summary>
    private static StructuredStatement.Block InitializeUnprovenDeclarations(StructuredStatement.Block body)
    {
        var first = new Dictionary<int, SemanticStatement.Assign?>();
        CollectFirstOccurrences(body, first);
        var candidates = first.Where(pair => pair.Value is not null).Select(pair => pair.Key).ToHashSet();
        if (candidates.Count == 0)
        {
            return body;
        }

        var unproven = StructuredDefiniteAssignment.Unproven(body, candidates);
        if (unproven.Count == 0)
        {
            return body;
        }

        var placeholders = new HashSet<SemanticStatement>(
            unproven.Select(id => (SemanticStatement)first[id]!),
            ReferenceEqualityComparer.Instance);
        return InitializePlaceholders(body, placeholders);
    }

    /// <summary>
    /// 按发射顺序记每个局部的首次出现：首次出现是 <c>x = Uninitialized()</c> 时记下那一句，否则记 null。
    /// <paramref name="defaults"/> 为真时 <c>x = default</c> 首次出现也记下。
    /// </summary>
    private static void CollectFirstOccurrences(
        StructuredStatement statement,
        Dictionary<int, SemanticStatement.Assign?> first,
        bool defaults = false)
    {
        void Seen(SemanticExpression? expression)
        {
            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                if (item is SemanticExpression.Local local)
                {
                    first.TryAdd(local.Id, null);
                }
            }
        }

        void SeenStatement(SemanticStatement semantic)
        {
            if (semantic is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" } value
                } placeholder
                && (value.Name == "Uninitialized" || defaults))
            {
                first.TryAdd(target.Id, placeholder);
            }

            foreach (var root in SemanticExpressionWalk.Roots(semantic))
            {
                Seen(root);
            }
        }

        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: var semantic }:
                SeenStatement(semantic);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectFirstOccurrences(child, first, defaults);
                }

                break;
            case StructuredStatement.If conditional:
                Seen(conditional.Condition);
                CollectFirstOccurrences(conditional.Then, first, defaults);
                if (conditional.Else is { } otherwise)
                {
                    CollectFirstOccurrences(otherwise, first, defaults);
                }

                break;
            case StructuredStatement.While loop:
                Seen(loop.Condition);
                CollectFirstOccurrences(loop.Body, first, defaults);
                break;
            case StructuredStatement.DoWhile loop:
                CollectFirstOccurrences(loop.Body, first, defaults);
                Seen(loop.Condition);
                break;
            case StructuredStatement.For loop:
                SeenStatement(loop.Initializer);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        SeenStatement(extra);
                    }
                }

                Seen(loop.Condition);
                SeenStatement(loop.Iterator);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        SeenStatement(extra);
                    }
                }

                CollectFirstOccurrences(loop.Body, first, defaults);
                break;
            case StructuredStatement.ForEach loop:
                Seen(loop.Item);
                Seen(loop.Collection);
                CollectFirstOccurrences(loop.Body, first, defaults);
                break;
            case StructuredStatement.Using scope:
                Seen(scope.Resource);
                Seen(scope.Initializer);
                CollectFirstOccurrences(scope.Body, first, defaults);
                break;
            case StructuredStatement.Switch selection:
                Seen(selection.Selector);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        Seen(match);
                    }

                    CollectFirstOccurrences(item.Body, first, defaults);
                }

                CollectFirstOccurrences(selection.Default, first, defaults);
                break;
            case StructuredStatement.Try guarded:
                CollectFirstOccurrences(guarded.Body, first, defaults);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        Seen(clause.Exception);
                        Seen(clause.Filter);
                        CollectFirstOccurrences(clause.Body, first, defaults);
                    }
                }
                else
                {
                    Seen(guarded.Exception);
                    CollectFirstOccurrences(guarded.Handler, first, defaults);
                }

                if (guarded.Finally is { } fin)
                {
                    CollectFirstOccurrences(fin, first, defaults);
                }

                break;
        }
    }

    private static StructuredStatement.Block InitializePlaceholders(
        StructuredStatement.Block block,
        IReadOnlySet<SemanticStatement> placeholders,
        string value = "Default") =>
        StructuredStatementFactory.Block(block.Statements.Select(statement => InitializePlaceholders(statement, placeholders, value)));

    private static StructuredStatement InitializePlaceholders(
        StructuredStatement statement,
        IReadOnlySet<SemanticStatement> placeholders,
        string value) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic when placeholders.Contains(assign) =>
                semantic with
                {
                    Statement = assign with
                    {
                        Value = new SemanticExpression.RuntimeIntrinsic(value, [], assign.Target.Type, assign.Value.Evidence)
                    }
                },
            StructuredStatement.Block nested => InitializePlaceholders(nested, placeholders, value),
            StructuredStatement.If conditional => conditional with
            {
                Then = InitializePlaceholders(conditional.Then, placeholders, value),
                Else = conditional.Else is { } otherwise ? InitializePlaceholders(otherwise, placeholders, value) : null
            },
            StructuredStatement.While loop => loop with { Body = InitializePlaceholders(loop.Body, placeholders, value) },
            StructuredStatement.DoWhile loop => loop with { Body = InitializePlaceholders(loop.Body, placeholders, value) },
            StructuredStatement.For loop => loop with { Body = InitializePlaceholders(loop.Body, placeholders, value) },
            StructuredStatement.ForEach loop => loop with { Body = InitializePlaceholders(loop.Body, placeholders, value) },
            StructuredStatement.Using scope => scope with { Body = InitializePlaceholders(scope.Body, placeholders, value) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = InitializePlaceholders(item.Body, placeholders, value) })],
                Default = InitializePlaceholders(selection.Default, placeholders, value)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = InitializePlaceholders(guarded.Body, placeholders, value),
                Handler = InitializePlaceholders(guarded.Handler, placeholders, value),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = InitializePlaceholders(c.Body, placeholders, value) })],
                Finally = guarded.Finally is { } fin ? InitializePlaceholders(fin, placeholders, value) : null
            },
            _ => statement
        };

    /// <summary>
    /// 体里被写过的局部：发射器认的定义（整值赋值、out 实参、foreach / using / catch 头），加上只算「可能定义」的那些
    /// （值类型局部的字段写、按地址写、按引用交出去——<c>T t = default; t.x = …;</c> 的 default 是该补的）。
    /// </summary>
    private static HashSet<int> CollectUninitializedFieldReadOnlyLocals(
        StructuredStatement.Block body,
        IReadOnlySet<int> defined)
    {
        var writtenFields = new Dictionary<int, HashSet<string>>();
        var readFields = new Dictionary<int, HashSet<string>>();
        var excluded = new HashSet<int>(defined);

        foreach (var sem in StructuredExpressionWalk.Semantics(body))
        {
            if (sem is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local wLoc, Key.Name: var wf }
                } assign)
            {
                if (!writtenFields.TryGetValue(wLoc.Id, out var set))
                {
                    set = new HashSet<string>(StringComparer.Ordinal);
                    writtenFields[wLoc.Id] = set;
                }

                set.Add(wf);
                ScanReadRoot(assign.Value);
                continue;
            }

            if (sem is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var loc in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    excluded.Add(loc.Id);
                }

                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(sem))
            {
                ScanReadRoot(root);
            }
        }

        var result = new HashSet<int>();
        foreach (var (id, reads) in readFields)
        {
            if (excluded.Contains(id) || !writtenFields.TryGetValue(id, out var writes))
            {
                continue;
            }

            if (reads.Any(f => !writes.Contains(f)))
            {
                result.Add(id);
            }
        }

        return result;

        void ScanReadRoot(SemanticExpression expr)
        {
            switch (expr)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local rLoc, Key.Name: var rf }:
                    if (!readFields.TryGetValue(rLoc.Id, out var rSet))
                    {
                        rSet = new HashSet<string>(StringComparer.Ordinal);
                        readFields[rLoc.Id] = rSet;
                    }

                    rSet.Add(rf);
                    break;
                case SemanticExpression.Local bareLoc:
                    excluded.Add(bareLoc.Id);
                    break;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        ScanReadRoot(child);
                    }

                    break;
            }
        }
    }

    internal static HashSet<int> WrittenLocals(StructuredStatement.Block body)
    {
        var written = CSharpSymbolNames.DefinedLocals(body);
        written.UnionWith(SemanticDefUse.PossiblyDefined(StructuredExpressionWalk.Semantics(body), Headers(body)));
        return written;

        static IEnumerable<SemanticExpression> Headers(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => block.Statements.SelectMany(Headers),
                StructuredStatement.If branch => new[] { branch.Condition }
                    .Concat(Headers(branch.Then))
                    .Concat(branch.Else is { } otherwise ? Headers(otherwise) : []),
                StructuredStatement.While loop => new[] { loop.Condition }.Concat(Headers(loop.Body)),
                StructuredStatement.DoWhile loop => new[] { loop.Condition }.Concat(Headers(loop.Body)),
                StructuredStatement.For loop => new[] { loop.Condition }.Concat(Headers(loop.Body)),
                StructuredStatement.ForEach loop => new[] { loop.Collection }.Concat(Headers(loop.Body)),
                StructuredStatement.Using scope => new[] { scope.Initializer }.Concat(Headers(scope.Body)),
                StructuredStatement.Switch selection => new[] { selection.Selector }
                    .Concat(selection.Cases.SelectMany(item => Headers(item.Body)))
                    .Concat(Headers(selection.Default)),
                StructuredStatement.Try guarded => Headers(guarded.Body)
                    .Concat(Headers(guarded.Handler))
                    .Concat(guarded.Catches.IsDefaultOrEmpty
                        ? []
                        : guarded.Catches.SelectMany(c => (c.Filter is { } f ? new[] { f } : []).Concat(Headers(c.Body))))
                    .Concat(guarded.Finally is { } fin ? Headers(fin) : []),
                _ => []
            };
    }

    private static void Add(
        Dictionary<int, List<(int Index, SemanticExpression.Local Local)>> insertions,
        int block,
        int index,
        SemanticExpression.Local local)
    {
        if (!insertions.TryGetValue(block, out var items))
        {
            items = [];
            insertions[block] = items;
        }

        items.Add((index, local));
    }

    private static StructuredStatement.Block Apply(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, List<(int Index, SemanticExpression.Local Local)>> insertions)
    {
        if (insertions.Count == 0)
        {
            return body;
        }

        var nextId = 0;
        return RewriteBlock(body, insertions, ref nextId);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, List<(int Index, SemanticExpression.Local Local)>> insertions,
        ref int nextId)
    {
        var id = nextId++;
        var statements = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            statements.Add(RewriteStatement(statement, insertions, ref nextId));
        }

        if (insertions.TryGetValue(id, out var items))
        {
            foreach (var group in items
                .GroupBy(item => item.Index)
                .OrderByDescending(group => group.Key))
            {
                var host = group.Key >= 0 && group.Key < statements.Count
                    ? statements[group.Key]
                    : null;
                var declarations = group
                    .OrderBy(item => item.Local.Id)
                    .Select(item => Declare(
                        item.Local,
                        host is StructuredStatement.If conditional
                        && BothArmsAssignWithoutPriorRead(conditional, item.Local.Id)));
                statements.InsertRange(Math.Clamp(group.Key, 0, statements.Count), declarations);
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        IReadOnlyDictionary<int, List<(int Index, SemanticExpression.Local Local)>> insertions,
        ref int nextId)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return RewriteBlock(nested, insertions, ref nextId);
            case StructuredStatement.If conditional:
                return conditional with
                {
                    Then = RewriteBlock(conditional.Then, insertions, ref nextId),
                    Else = conditional.Else is null
                        ? null
                        : RewriteBlock(conditional.Else, insertions, ref nextId)
                };
            case StructuredStatement.While loop:
                return loop with { Body = RewriteBlock(loop.Body, insertions, ref nextId) };
            case StructuredStatement.DoWhile loop:
                return loop with { Body = RewriteBlock(loop.Body, insertions, ref nextId) };
            case StructuredStatement.For loop:
                return loop with { Body = RewriteBlock(loop.Body, insertions, ref nextId) };
            case StructuredStatement.Switch selection:
                var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(
                    selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    cases.Add(item with
                    {
                        Body = RewriteBlock(item.Body, insertions, ref nextId)
                    });
                }

                return selection with
                {
                    Cases = cases.ToImmutable(),
                    Default = RewriteBlock(selection.Default, insertions, ref nextId)
                };
            case StructuredStatement.Try guarded:
            {
                var tryBody = RewriteBlock(guarded.Body, insertions, ref nextId);
                var tryHandler = RewriteBlock(guarded.Handler, insertions, ref nextId);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefault)
                {
                    var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        builder.Add(clause with { Body = RewriteBlock(clause.Body, insertions, ref nextId) });
                    }

                    catches = builder.ToImmutable();
                }

                var fin = guarded.Finally is { } f ? RewriteBlock(f, insertions, ref nextId) : null;
                return guarded with
                {
                    Body = tryBody,
                    Handler = tryHandler,
                    Catches = catches,
                    Finally = fin
                };
            }
            case StructuredStatement.ForEach loop:
                return loop with { Body = RewriteBlock(loop.Body, insertions, ref nextId) };
            case StructuredStatement.Using scoped:
                return scoped with { Body = RewriteBlock(scoped.Body, insertions, ref nextId) };
            default:
                return statement;
        }
    }

    /// <summary>
    /// C# 明确赋值：两臂都在读之前写过，声明就可以是 <c>T x;</c>。
    /// 编译器常在真支开头插别的赋值（<c>x += dt</c> 拆开的临时量），
    /// 只看第一条会误写成 <c>default(T)</c>。嵌套 if 也按路径走。
    /// </summary>
    private static bool BothArmsAssignWithoutPriorRead(
        StructuredStatement.If conditional,
        int localId) =>
        conditional.Else is { } otherwise
        && !ReadsLocal(conditional.Condition, localId)
        && WalkAssign(conditional.Then, localId) == AssignScan.Assigned
        && WalkAssign(otherwise, localId) == AssignScan.Assigned;

    private enum AssignScan
    {
        Neutral,
        Assigned,
        ReadFirst
    }

    private static AssignScan WalkAssign(StructuredStatement.Block block, int localId)
    {
        foreach (var statement in Unwrap(block.Statements))
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            var step = StepAssign(statement, localId);
            if (step is AssignScan.Assigned or AssignScan.ReadFirst)
            {
                return step;
            }
        }

        return AssignScan.Neutral;
    }

    private static AssignScan StepAssign(StructuredStatement statement, int localId)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return WalkAssign(nested, localId);
            case StructuredStatement.If conditional:
                if (ReadsLocal(conditional.Condition, localId))
                {
                    return AssignScan.ReadFirst;
                }

                var then = WalkAssign(conditional.Then, localId);
                if (then == AssignScan.ReadFirst)
                {
                    return AssignScan.ReadFirst;
                }

                if (conditional.Else is not { } otherwise)
                {
                    return AssignScan.Neutral;
                }

                var missed = WalkAssign(otherwise, localId);
                return missed == AssignScan.ReadFirst
                    ? AssignScan.ReadFirst
                    : then == AssignScan.Assigned && missed == AssignScan.Assigned
                        ? AssignScan.Assigned
                        : AssignScan.Neutral;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
            } when id == localId:
                return ReadsLocal(value, localId)
                    ? AssignScan.ReadFirst
                    : AssignScan.Assigned;
            case StructuredStatement.Semantic { Statement: var semantic }:
                return ReadsLocal(semantic, localId)
                    ? AssignScan.ReadFirst
                    : AssignScan.Neutral;
            case StructuredStatement.While loop:
                return ReadsLocal(loop.Condition, localId)
                    || WalkAssign(loop.Body, localId) != AssignScan.Neutral
                    ? AssignScan.ReadFirst
                    : AssignScan.Neutral;
            case StructuredStatement.DoWhile loop:
                return ReadsLocal(loop.Condition, localId)
                    || WalkAssign(loop.Body, localId) != AssignScan.Neutral
                    ? AssignScan.ReadFirst
                    : AssignScan.Neutral;
            case StructuredStatement.For loop:
                return (loop.Initializer is { } init && ReadsLocal(init, localId))
                    || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => ReadsLocal(e, localId)))
                    || (loop.Condition is { } cond && ReadsLocal(cond, localId))
                    || (loop.Iterator is { } step && ReadsLocal(step, localId))
                    || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => ReadsLocal(e, localId)))
                    || WalkAssign(loop.Body, localId) != AssignScan.Neutral
                    ? AssignScan.ReadFirst
                    : AssignScan.Neutral;
            default:
                return MentionsLocal(statement, localId)
                    ? AssignScan.ReadFirst
                    : AssignScan.Neutral;
        }
    }

    private static bool ReadsLocal(SemanticStatement statement, int localId) =>
        SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Local local && local.Id == localId);

    private static bool ReadsLocal(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local local && local.Id == localId);

    private static bool MentionsLocal(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Local local && local.Id == localId);

    private static ImmutableArray<StructuredStatement> Unwrap(
        ImmutableArray<StructuredStatement> statements) =>
        statements.Length == 1 && statements[0] is StructuredStatement.Block nested
            ? Unwrap(nested.Statements)
            : statements;

    private static StructuredStatement Declare(SemanticExpression.Local local, bool uninitialized)
    {
        var value = new SemanticExpression.RuntimeIntrinsic(
            uninitialized ? "Uninitialized" : "Default",
            [],
            local.Type,
            local.Evidence);
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(local, value, local.Evidence),
            local.Evidence);
    }

    /// <summary>一次出现：在哪个块的第几条语句，是赋值还是读，落在第几个标签区域，是全文第几条语句。</summary>
    private readonly record struct Occurrence(int Block, int Index, bool IsAssignment, int Region, int Order);

    private sealed class Tracked(SemanticExpression.Local local)
    {
        public SemanticExpression.Local Local { get; } = local;

        public List<Occurrence> Occurrences { get; } = [];
    }

    /// <summary>
    /// <paramref name="localFunctions"/>：局部函数已放到最终位置（<see cref="LocalFunctionPlacement"/>）时它们用到的局部。
    /// 有它时，局部函数体里出现的外层局部记在声明处、读到的记在每个调用点（都按读）；没有时（早一轮的归一化，
    /// 声明还在入口）局部函数体整个不登记。
    /// </summary>
    private sealed class Scan(
        int localBucket,
        bool skipAbiPlaceholders = false,
        IReadOnlyDictionary<string, LocalFunctionCaptures>? localFunctions = null)
    {
        /// <summary>每个块的父块，以及它挂在父块第几条语句下。</summary>
        private readonly List<(int Parent, int IndexInParent)> _blocks = [];

        /// <summary>
        /// 只登记本方法体自己编号段里的局部。lambda 块图里的局部在图自己结构化时声明；
        /// 图里读到的外层局部（捕获）在外层声明，图这边不能再给它安排一次 <c>default</c>。
        /// </summary>
        private bool Owns(SemanticExpression.Local local) =>
            SemanticLocalRenumbering.Bucket(local.Id) == localBucket;

        private int _region;

        /// <summary>按文本顺序给语句编号；goto 和标签各记下自己的号。</summary>
        private int _order;

        private readonly List<(int Order, string Target)> _gotos = [];

        private readonly Dictionary<string, int> _labels = new(StringComparer.Ordinal);

        public Dictionary<int, Tracked> Locals { get; } = [];

        /// <summary>别的编号段里的局部；只有外层方法体把语句级直接赋过值的那些收养过来。</summary>
        private readonly Dictionary<int, Tracked> _foreign = [];

        private readonly HashSet<int> _directlyAssigned = [];

        /// <summary>
        /// 外层方法体（第 0 段）里语句级直接赋值的别段局部：lambda 块图的语句被并进了外层，局部还带着块图的编号。
        /// 外层没有更外的作用域，它不可能是捕获；发射器本来就在外层按首次赋值声明它，这里一并核对。
        /// </summary>
        public void AdoptOrphans()
        {
            if (localBucket != 0)
            {
                return;
            }

            foreach (var (id, tracked) in _foreign)
            {
                if (_directlyAssigned.Contains(id))
                {
                    Locals[id] = tracked;
                }
            }
        }

        private readonly HashSet<int> _catchLocals = [];

        /// <summary>foreach 的循环变量、using 的资源：由语句头自己声明，不能再提。</summary>
        private readonly HashSet<int> _headDeclared = [];

        /// <summary>循环体（含 dispatcher 各段）的块编号。</summary>
        private readonly HashSet<int> _loopBodies = [];

        /// <summary>按块号存的块本身（<see cref="WrittenBeforeEveryRead"/> 要看块里的语句）。</summary>
        private readonly List<StructuredStatement.Block> _nodes = [];

        public bool IsCatchLocal(int id) => _catchLocals.Contains(id);

        public bool IsHeadDeclared(int id) => _headDeclared.Contains(id);

        public bool HasLabels => _region > 0;

        /// <summary>有 goto（光有标签、没人跳过去不算：goto 消掉之后标签可能还留着，发射时才丢）。</summary>
        public bool HasJumps => _gotos.Count > 0;

        /// <summary>
        /// 首次赋值能被 goto 跳过，而跳到的标签之后还读它：文本上在首次赋值之前的某条 goto
        /// 跳到它之后的标签，标签之后又有一次读。首次赋值盖得住其余出现时，只有这种读可能拿不到值
        /// （C# 判 CS0165）。在首次赋值之后的 goto 要么重走一遍它，要么本来就在它之后执行。
        /// </summary>
        public bool CanSkipFirstAssignment(Tracked tracked)
        {
            if (tracked.Occurrences is not [var first, ..])
            {
                return false;
            }

            var lastRead = tracked.Occurrences
                .Where(occurrence => !occurrence.IsAssignment)
                .Select(occurrence => occurrence.Order)
                .DefaultIfEmpty(-1)
                .Max();
            return _gotos.Any(jump =>
                jump.Order < first.Order
                && _labels.TryGetValue(jump.Target, out var label)
                && label > first.Order
                && lastRead > label);
        }

        /// <summary>块在某个循环体（或其内层）里。</summary>
        public bool InLoop(int block)
        {
            for (; block >= 0; block = _blocks[block].Parent)
            {
                if (_loopBodies.Contains(block))
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 从插入点往后，块里每次读这个局部之前每条路径都写过（C# 明确赋值的保守近似）：那它不带上一圈的值，
        /// 声明留在循环里也一样。块里跳到外层循环 / switch 的 break、continue 按离开这一圈算（包一层 while (true) 再判）；
        /// 判不了的结构（goto、标签）当作证不出。
        /// </summary>
        public bool WrittenBeforeEveryRead((int Block, int Index) point, int localId)
        {
            var block = _nodes[point.Block];
            var once = new StructuredStatement.While(
                new SemanticExpression.Constant(true, new TypeConstraint.Integer(1, Signedness.Unsigned, block.Evidence), block.Evidence),
                StructuredStatementFactory.Block(block.Statements.Skip(point.Index)),
                block.Evidence);
            var unproven = StructuredDefiniteAssignment.Unproven(
                StructuredStatementFactory.Block([once]),
                new HashSet<int> { localId },
                out var supported,
                localFunctions);
            return supported && unproven.Count == 0;
        }

        /// <summary>
        /// 插入点在循环体（或其内层）里时，换成最外层那个循环语句在它所在块里的位置。
        /// </summary>
        public (int Block, int Index) OutsideLoops((int Block, int Index) point)
        {
            var result = point;
            for (var block = point.Block; block >= 0; block = _blocks[block].Parent)
            {
                if (_loopBodies.Contains(block))
                {
                    result = _blocks[block];
                }
            }

            return result;
        }

        /// <summary>
        /// 出现在两个以上标签区域里：<c>goto</c> 可能跳过其中一次赋值，C# 要求提前声明。
        /// </summary>
        public bool SpansLabeledRegions(Tracked tracked)
        {
            var seen = new HashSet<int>();
            foreach (var occurrence in tracked.Occurrences)
            {
                seen.Add(occurrence.Region);
                if (seen.Count > 1)
                {
                    return true;
                }
            }

            return false;
        }

        public (int Block, int Index) InsertionPoint(Tracked tracked)
        {
            if (SpansLabeledRegions(tracked) || tracked.Occurrences.Count == 0)
            {
                return (0, 0);
            }

            var lca = tracked.Occurrences[0].Block;
            foreach (var occurrence in tracked.Occurrences.Skip(1))
            {
                lca = Lca(lca, occurrence.Block);
            }

            var index = tracked.Occurrences.Min(occurrence => IndexIn(occurrence, lca));
            // 落在 for 头上（体块的 -1 位）：声明放在那条 for 之前。
            return index < 0 ? _blocks[lca] : (lca, index);
        }

        public void VisitBlock(
            StructuredStatement.Block block,
            int parent,
            int indexInParent)
        {
            var id = _blocks.Count;
            _blocks.Add((parent, indexInParent));
            _nodes.Add(block);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                Visit(block.Statements[index], id, index);
            }
        }

        /// <summary>
        /// 首次赋值的作用域盖不住其余出现时才提。同块的出现要在它之后，嵌套块的出现要从
        /// 它之后的那条语句进去——否则那次读发生在声明之前，C# 直接判成使用未赋值的变量。
        /// </summary>
        public bool NeedsHoist(Tracked tracked)
        {
            var occurrences = tracked.Occurrences;
            if (occurrences.Count == 0)
            {
                return false;
            }

            var declaration = occurrences[0];
            if (!declaration.IsAssignment)
            {
                return true;
            }

            return occurrences
                .Skip(1)
                .Any(occurrence => !Covers(declaration, occurrence));
        }

        private int Lca(int left, int right)
        {
            var depthLeft = Depth(left);
            var depthRight = Depth(right);
            while (depthLeft > depthRight)
            {
                left = _blocks[left].Parent;
                depthLeft--;
            }

            while (depthRight > depthLeft)
            {
                right = _blocks[right].Parent;
                depthRight--;
            }

            while (left != right)
            {
                left = _blocks[left].Parent;
                right = _blocks[right].Parent;
            }

            return left;
        }

        private int Depth(int block)
        {
            var depth = 0;
            while (block >= 0)
            {
                block = _blocks[block].Parent;
                depth++;
            }

            return depth;
        }

        private int IndexIn(Occurrence occurrence, int ancestor)
        {
            var block = occurrence.Block;
            var index = occurrence.Index;
            while (block != ancestor)
            {
                (block, index) = _blocks[block];
            }

            return index;
        }

        private bool Covers(Occurrence declaration, Occurrence use)
        {
            var block = use.Block;
            var index = use.Index;
            while (block != declaration.Block)
            {
                if (block < 0)
                {
                    return false;
                }

                (block, index) = _blocks[block];
            }

            return index >= declaration.Index;
        }

        private void Visit(StructuredStatement statement, int block, int index)
        {
            _order++;
            switch (statement)
            {
                case StructuredStatement.Label label:
                    _region++;
                    _labels[label.Name] = _order;
                    break;
                case StructuredStatement.Goto jump:
                    _gotos.Add((_order, jump.TargetLabel));
                    break;
                case StructuredStatement.Semantic semantic:
                    VisitStatement(semantic.Statement, block, index);
                    break;
                case StructuredStatement.Block nested:
                    VisitBlock(nested, block, index);
                    break;
                case StructuredStatement.If conditional:
                    Read(conditional.Condition, block, index);
                    VisitBlock(conditional.Then, block, index);
                    if (conditional.Else is { } otherwise)
                    {
                        VisitBlock(otherwise, block, index);
                    }

                    break;
                case StructuredStatement.While loop:
                    Read(loop.Condition, block, index);
                    _loopBodies.Add(_blocks.Count);
                    VisitBlock(loop.Body, block, index);
                    break;
                case StructuredStatement.DoWhile loop:
                    _loopBodies.Add(_blocks.Count);
                    VisitBlock(loop.Body, block, index);
                    Read(loop.Condition, block, index);
                    break;
                case StructuredStatement.For loop:
                {
                    // 头部声明（`for (int i = 0; …)`）只活在这条 for 里：初值、条件、步进记在循环体第一句之前（体块的 -1 位），
                    // 循环之外的出现就盖不住，声明提到 for 之前（查找循环之后还读计数器）。体块的编号就是下一个块号。
                    var scope = _blocks.Count;
                    VisitStatement(loop.Initializer, scope, -1);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            VisitStatement(extra, scope, -1);
                        }
                    }

                    Read(loop.Condition, scope, -1);
                    VisitStatement(loop.Iterator, scope, -1);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            VisitStatement(extra, scope, -1);
                        }
                    }

                    _loopBodies.Add(scope);
                    VisitBlock(loop.Body, block, index);
                    break;
                }
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } head)
                    {
                        _headDeclared.Add(head.Id);
                    }

                    Read(loop.Collection, block, index);
                    _loopBodies.Add(_blocks.Count);
                    VisitBlock(loop.Body, block, index);
                    break;
                case StructuredStatement.Using scoped:
                    _headDeclared.Add(scoped.Resource.Id);
                    Read(scoped.Initializer, block, index);
                    VisitBlock(scoped.Body, block, index);
                    break;
                case StructuredStatement.Switch selection:
                    Read(selection.Selector, block, index);
                    foreach (var item in selection.Cases)
                    {
                        VisitBlock(item.Body, block, index);
                    }

                    VisitBlock(selection.Default, block, index);
                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } caught)
                    {
                        _catchLocals.Add(caught.Id);
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Exception is { } clauseEx)
                            {
                                _catchLocals.Add(clauseEx.Id);
                            }
                        }
                    }

                    VisitBlock(guarded.Body, block, index);
                    VisitBlock(guarded.Handler, block, index);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Filter is { } filter)
                            {
                                Read(filter, block, index);
                            }

                            VisitBlock(clause.Body, block, index);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        VisitBlock(fin, block, index);
                    }

                    break;
            }
        }

        private void VisitStatement(SemanticStatement statement, int block, int index)
        {
            // 局部函数声明：还在入口时（早一轮）不登记——按开头的位置登记会把它用到的外层局部全提到方法顶上写成 default。
            // 放到最终位置之后，体里出现的外层局部必须在这里的作用域里（C# 按文本位置查：在后面 CS0841，在兄弟块里 CS0103）。
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var intrinsicName }
                }
                && intrinsicName.StartsWith("local.function:", StringComparison.Ordinal))
            {
                if (localFunctions?.GetValueOrDefault(intrinsicName["local.function:".Length..]) is { } captures)
                {
                    foreach (var local in captures.All.Values)
                    {
                        Record(local, block, index, isAssignment: false);
                    }
                }

                return;
            }

            // 发射器把「局部 = ABI 占位」整句丢掉，它不能当声明点。
            if (skipAbiPlaceholders
                && statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var placeholder }
                && SemanticAbi.IsPlaceholder(placeholder))
            {
                return;
            }

            // 写字段、写数组元素时目标里的局部是被读的；只有直接写局部才算赋值。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign)
            {
                Read(assign.Value, block, index);
                Record(target, block, index, isAssignment: true);
                _directlyAssigned.Add(target.Id);
                return;
            }

            ReadStatement(statement, block, index);
        }

        private void Read(SemanticExpression expression, int block, int index) =>
            Walk(expression, block, index);

        /// <summary>调用点：被调局部函数读到的外层局部此时要已明确赋值，按在这里读登记。</summary>
        private void RecordLocalFunctionReads(SemanticExpression expression, int block, int index)
        {
            if (localFunctions is null
                || expression is not SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction } call
                || !localFunctions.TryGetValue(call.DisplayName, out var captures))
            {
                return;
            }

            foreach (var local in captures.Reads.Values)
            {
                if (!IsRecordedAt(local.Id, block, index, isAssignment: false))
                {
                    Record(local, block, index, isAssignment: false);
                }
            }
        }

        private void ReadStatement(SemanticStatement statement, int block, int index)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                RecordLocalFunctionReads(expression, block, index);
                if (expression is SemanticExpression.Call call)
                {
                    RecordOutArguments(call.Arguments, call.ParameterTypes, block, index);
                }
                else if (expression is SemanticExpression.NewObject created)
                {
                    RecordOutArguments(created.Arguments, created.ParameterTypes, block, index);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local
                    && !IsRecordedAt(local.Id, block, index, isAssignment: true))
                {
                    Record(local, block, index, isAssignment: false);
                }
            }
        }

        private void Walk(SemanticExpression expression, int block, int index)
        {
            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                RecordLocalFunctionReads(item, block, index);
                if (item is SemanticExpression.Call call)
                {
                    RecordOutArguments(call.Arguments, call.ParameterTypes, block, index);
                }
                else if (item is SemanticExpression.NewObject created)
                {
                    RecordOutArguments(created.Arguments, created.ParameterTypes, block, index);
                }
            }

            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                if (item is SemanticExpression.Local local
                    && !IsRecordedAt(local.Id, block, index, isAssignment: true))
                {
                    Record(local, block, index, isAssignment: false);
                }
            }
        }

        private void RecordOutArguments(
            ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> parameterTypes,
            int block,
            int index)
        {
            if (parameterTypes.IsDefaultOrEmpty || arguments.IsDefaultOrEmpty)
            {
                return;
            }

            var count = Math.Min(arguments.Length, parameterTypes.Length);
            for (var argument = 0; argument < count; argument++)
            {
                if (parameterTypes[argument] is TypeConstraint.ManagedByRef
                    {
                        Direction: ByRefDirection.Out
                    }
                    && arguments[argument] is SemanticExpression.Local local)
                {
                    Record(local, block, index, isAssignment: true);
                }
            }
        }

        private bool IsRecordedAt(int localId, int block, int index, bool isAssignment)
        {
            return (Locals.TryGetValue(localId, out var tracked) || _foreign.TryGetValue(localId, out tracked))
                && tracked.Occurrences.Any(occurrence =>
                    occurrence.Block == block
                    && occurrence.Index == index
                    && occurrence.IsAssignment == isAssignment);
        }

        private void Record(
            SemanticExpression.Local local,
            int block,
            int index,
            bool isAssignment)
        {
            var owner = Owns(local) ? Locals : _foreign;
            if (!owner.TryGetValue(local.Id, out var tracked))
            {
                tracked = new Tracked(local);
                owner[local.Id] = tracked;
            }

            tracked.Occurrences.Add(new Occurrence(block, index, isAssignment, _region, _order));
        }
    }
}
