using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>局部函数体里出现的局部与读到的局部（按编号）。</summary>
internal sealed record LocalFunctionCaptures(
    Dictionary<int, SemanticExpression.Local> All,
    Dictionary<int, SemanticExpression.Local> Reads);

/// <summary>
/// 局部函数声明的位置：所有调用点的最近公共块的末尾。
/// <para>
/// 折叠时声明插在入口块开头，可 C# 按文本位置查局部：局部函数体里用到的外层局部，声明必须在它之前、在它所在块或外层块里
/// （在后面 CS0841，在兄弟块里 CS0103）。外层局部的首次赋值多在方法中段，局部函数留在开头就一定写不成源码。
/// 调用点的公共块盖得住每一处调用（局部函数的名字在整个所在块里都可见），放在块末尾时外层局部的声明都已经过去；
/// 声明到不了的由 <see cref="LocalScopeNormalizer.NormalizeFinal"/> 按这个位置补（它把局部函数体里的出现记在声明处）。
/// 局部函数调局部函数时，被调者的使用点还包括调用者的位置。switch / dispatcher 的分支不放（往外到那条语句所在的块）。
/// 只搬声明语句本身，别的语句不动。
/// </para>
/// </summary>
internal static class LocalFunctionPlacement
{
    public static StructuredStatement.Block Apply(StructuredStatement.Block body)
    {
        ArgumentNullException.ThrowIfNull(body);
        var scan = new Scan();
        scan.VisitBlock(body, parent: -1, allowed: true);
        var placed = body;
        if (scan.Declarations.Count > 0)
        {
            var targets = scan.Targets();
            var appended = new Dictionary<int, List<StructuredStatement>>();
            foreach (var (name, declaration) in scan.Declarations)
            {
                var target = targets[name];
                if (!appended.TryGetValue(target, out var list))
                {
                    list = [];
                    appended[target] = list;
                }

                list.Add(declaration);
            }

            var next = 0;
            placed = Rebuild(body, ref next, appended);
        }

        // 递归处理未能提升到外层方法、留在嵌套 lambda 作用域内部的局部函数声明。
        return StructuredExpressionMap.Map(
            placed,
            expression => expression is SemanticExpression.Lambda { StructuredBody: { } nestedBody } lambda
                ? lambda with { StructuredBody = Apply(nestedBody) }
                : expression);
    }

    /// <summary>局部函数声明语句：<c>local.function:Name(lambda)</c>。</summary>
    public static bool IsDeclaration(StructuredStatement statement, out string name, out SemanticExpression.Lambda lambda)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var intrinsic, Arguments: [SemanticExpression.Lambda body] }
                }
            }
            && intrinsic.StartsWith(CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal))
        {
            name = intrinsic[CSharpStatementEmitter.LocalFunctionPrefix.Length..];
            lambda = body;
            return true;
        }

        name = string.Empty;
        lambda = null!;
        return false;
    }

    /// <summary>表达式里调到的局部函数名（含里层 lambda 体里的调用）。</summary>
    public static IEnumerable<string> Calls(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Call>()
            .Where(call => call.Dispatch == CallDispatch.LocalFunction)
            .Select(call => call.DisplayName);

    /// <summary>
    /// 体里每个局部函数用到的局部：<see cref="LocalFunctionCaptures.All"/> 是体里出现的全部（声明处要在它们的作用域里），
    /// <see cref="LocalFunctionCaptures.Reads"/> 是读到的（除了直接赋值的目标都算读），并上它调到的局部函数读到的——
    /// C# 要求每个调用点上这些局部都已明确赋值（只被写的不要求，调用可以在它的声明之前）。
    /// </summary>
    public static Dictionary<string, LocalFunctionCaptures> Captures(StructuredStatement body)
    {
        ArgumentNullException.ThrowIfNull(body);
        var lambdas = new Dictionary<string, SemanticExpression.Lambda>(StringComparer.Ordinal);
        foreach (var expression in StructuredExpressionWalk.All(body))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: var intrinsic, Arguments: [SemanticExpression.Lambda lambda] }
                && intrinsic.StartsWith(CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal))
            {
                lambdas.TryAdd(intrinsic[CSharpStatementEmitter.LocalFunctionPrefix.Length..], lambda);
            }
        }

        var result = new Dictionary<string, LocalFunctionCaptures>(StringComparer.Ordinal);
        if (lambdas.Count == 0)
        {
            return result;
        }

        var callees = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (var (name, lambda) in lambdas)
        {
            var all = new Dictionary<int, SemanticExpression.Local>();
            var reads = new Dictionary<int, SemanticExpression.Local>();
            var calls = new HashSet<string>(StringComparer.Ordinal);
            var bodyStatements = lambda.StructuredBody is { } structuredBody
                ? StructuredStatementStream(structuredBody)
                : lambda.BodyStatements;
            foreach (var statement in bodyStatements)
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        all.TryAdd(local.Id, local);
                    }
                    else if (expression is SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction } call
                        && !string.Equals(call.DisplayName, name, StringComparison.Ordinal))
                    {
                        calls.Add(call.DisplayName);
                    }
                }

                IEnumerable<SemanticExpression> read = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? [assign.Value]
                    : SemanticExpressionWalk.Roots(statement);
                foreach (var local in read.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    reads.TryAdd(local.Id, local);
                }
            }

            if (lambda.StructuredBody is { } structuredHeaders)
            {
                foreach (var headerExpr in HeaderExpressions(structuredHeaders))
                {
                    foreach (var expression in SemanticExpressionWalk.All(headerExpr))
                    {
                        if (expression is SemanticExpression.Local local)
                        {
                            all.TryAdd(local.Id, local);
                            reads.TryAdd(local.Id, local);
                        }
                        else if (expression is SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction } call
                            && !string.Equals(call.DisplayName, name, StringComparison.Ordinal))
                        {
                            calls.Add(call.DisplayName);
                        }
                    }
                }
            }

            result[name] = new LocalFunctionCaptures(all, reads);
            callees[name] = calls;
        }

        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (name, calls) in callees)
            {
                foreach (var callee in calls)
                {
                    if (!result.TryGetValue(callee, out var inner))
                    {
                        continue;
                    }

                    foreach (var (id, local) in inner.Reads)
                    {
                        changed |= result[name].Reads.TryAdd(id, local);
                    }
                }
            }
        }

        return result;
    }

    private static IEnumerable<SemanticStatement> StructuredStatementStream(StructuredStatement root)
    {
        switch (root)
        {
            case StructuredStatement.Block block:
                foreach (var stmt in block.Statements)
                {
                    foreach (var nested in StructuredStatementStream(stmt))
                    {
                        yield return nested;
                    }
                }

                yield break;
            case StructuredStatement.Semantic semantic:
                yield return semantic.Statement;
                yield break;
            case StructuredStatement.For loop:
                yield return loop.Initializer;
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        yield return extra;
                    }
                }

                yield return loop.Iterator;
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        yield return extra;
                    }
                }

                foreach (var nested in StructuredStatementStream(loop.Body))
                {
                    yield return nested;
                }

                yield break;
            default:
                foreach (var child in StructuredBlocks.Children(root))
                {
                    foreach (var nested in StructuredStatementStream(child))
                    {
                        yield return nested;
                    }
                }

                yield break;
        }
    }

    private static IEnumerable<SemanticExpression> HeaderExpressions(StructuredStatement root)
    {
        if (root is StructuredStatement.Block block)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in HeaderExpressions(stmt))
                {
                    yield return expr;
                }
            }

            yield break;
        }

        switch (root)
        {
            case StructuredStatement.If conditional:
                yield return conditional.Condition;
                break;
            case StructuredStatement.While loop:
                yield return loop.Condition;
                break;
            case StructuredStatement.DoWhile loop:
                yield return loop.Condition;
                break;
            case StructuredStatement.For loop:
                yield return loop.Condition;
                break;
            case StructuredStatement.ForEach loop:
                yield return loop.Collection;
                break;
            case StructuredStatement.Using scoped:
                yield return scoped.Initializer;
                break;
            case StructuredStatement.Switch selection:
                yield return selection.Selector;
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        yield return match;
                    }
                }

                break;
            case StructuredStatement.Try guarded when !guarded.Catches.IsDefaultOrEmpty:
                foreach (var clause in guarded.Catches)
                {
                    if (clause.Filter is { } filter)
                    {
                        yield return filter;
                    }
                }

                break;
        }

        foreach (var child in StructuredBlocks.Children(root))
        {
            foreach (var expr in HeaderExpressions(child))
            {
                yield return expr;
            }
        }
    }

    private static StructuredStatement.Block Rebuild(
        StructuredStatement.Block block,
        ref int next,
        IReadOnlyDictionary<int, List<StructuredStatement>> appended)
    {
        var id = next++;
        var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (IsDeclaration(statement, out _, out _))
            {
                continue;
            }

            statements.Add(RebuildStatement(statement, ref next, appended));
        }

        if (appended.TryGetValue(id, out var declarations))
        {
            statements.AddRange(declarations);
        }

        return block with { Statements = statements.ToImmutable() };
    }

    private static StructuredStatement RebuildStatement(
        StructuredStatement statement,
        ref int next,
        IReadOnlyDictionary<int, List<StructuredStatement>> appended)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Rebuild(nested, ref next, appended);
            case StructuredStatement.If conditional:
            {
                var then = Rebuild(conditional.Then, ref next, appended);
                var otherwise = conditional.Else is { } other ? Rebuild(other, ref next, appended) : null;
                return conditional with { Then = then, Else = otherwise };
            }
            case StructuredStatement.While loop:
                return loop with { Body = Rebuild(loop.Body, ref next, appended) };
            case StructuredStatement.DoWhile loop:
                return loop with { Body = Rebuild(loop.Body, ref next, appended) };
            case StructuredStatement.For loop:
                return loop with { Body = Rebuild(loop.Body, ref next, appended) };
            case StructuredStatement.ForEach loop:
                return loop with { Body = Rebuild(loop.Body, ref next, appended) };
            case StructuredStatement.Using scoped:
                return scoped with { Body = Rebuild(scoped.Body, ref next, appended) };
            case StructuredStatement.Switch selection:
            {
                var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    cases.Add(item with { Body = Rebuild(item.Body, ref next, appended) });
                }

                var fallback = Rebuild(selection.Default, ref next, appended);
                return selection with { Cases = cases.ToImmutable(), Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var protectedBody = Rebuild(guarded.Body, ref next, appended);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        catches.Add(clause with { Body = Rebuild(clause.Body, ref next, appended) });
                    }

                    var fin = guarded.Finally is { } f ? Rebuild(f, ref next, appended) : null;
                    return guarded with { Body = protectedBody, Catches = catches.ToImmutable(), Finally = fin };
                }

                var handler = Rebuild(guarded.Handler, ref next, appended);
                var extraFin = guarded.Finally is { } ef ? Rebuild(ef, ref next, appended) : null;
                return guarded with { Body = protectedBody, Handler = handler, Finally = extraFin };
            }
            default:
                return statement;
        }
    }

    /// <summary>与 <see cref="Rebuild"/> 同一顺序给块编号，记下声明、直接调用点与局部函数之间的调用。</summary>
    private sealed class Scan
    {
        private readonly List<(int Parent, bool Allowed)> _blocks = [];

        private readonly Dictionary<string, HashSet<int>> _uses = new(StringComparer.Ordinal);

        private readonly Dictionary<string, HashSet<string>> _callers = new(StringComparer.Ordinal);

        /// <summary>按出现顺序；同名的只留第一份（复制出来的重复声明一并去掉）。</summary>
        public List<(string Name, StructuredStatement Declaration)> Declarations { get; } = [];

        private readonly HashSet<string> _declared = new(StringComparer.Ordinal);

        public void VisitBlock(StructuredStatement.Block block, int parent, bool allowed)
        {
            var id = _blocks.Count;
            _blocks.Add((parent, allowed));
            foreach (var statement in block.Statements)
            {
                Visit(statement, id);
            }
        }

        private void Visit(StructuredStatement statement, int block)
        {
            if (IsDeclaration(statement, out var name, out var lambda))
            {
                if (_declared.Add(name))
                {
                    Declarations.Add((name, statement));
                }

                var bodyExprs = lambda.StructuredBody is { } structuredLambdaBody
                    ? StructuredStatementStream(structuredLambdaBody)
                        .SelectMany(SemanticExpressionWalk.All)
                        .Concat(HeaderExpressions(structuredLambdaBody).SelectMany(SemanticExpressionWalk.All))
                    : lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All);
                foreach (var callee in bodyExprs.OfType<SemanticExpression.Call>()
                             .Where(call => call.Dispatch == CallDispatch.LocalFunction)
                             .Select(call => call.DisplayName))
                {
                    if (!string.Equals(callee, name, StringComparison.Ordinal))
                    {
                        Add(_callers, callee, name);
                    }
                }

                return;
            }

            foreach (var expression in Heads(statement))
            {
                foreach (var callee in Calls(expression))
                {
                    Add(_uses, callee, block);
                }
            }

            switch (statement)
            {
                case StructuredStatement.Block nested:
                    VisitBlock(nested, block, allowed: true);
                    break;
                case StructuredStatement.If conditional:
                    VisitBlock(conditional.Then, block, allowed: true);
                    if (conditional.Else is { } otherwise)
                    {
                        VisitBlock(otherwise, block, allowed: true);
                    }

                    break;
                case StructuredStatement.While loop:
                    VisitBlock(loop.Body, block, allowed: true);
                    break;
                case StructuredStatement.DoWhile loop:
                    VisitBlock(loop.Body, block, allowed: true);
                    break;
                case StructuredStatement.For loop:
                    VisitBlock(loop.Body, block, allowed: true);
                    break;
                case StructuredStatement.ForEach loop:
                    VisitBlock(loop.Body, block, allowed: true);
                    break;
                case StructuredStatement.Using scoped:
                    VisitBlock(scoped.Body, block, allowed: true);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        VisitBlock(item.Body, block, allowed: false);
                    }

                    VisitBlock(selection.Default, block, allowed: false);
                    break;
                case StructuredStatement.Try guarded:
                    VisitBlock(guarded.Body, block, allowed: true);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            VisitBlock(clause.Body, block, allowed: true);
                        }

                        if (guarded.Finally is { } fin)
                        {
                            VisitBlock(fin, block, allowed: true);
                        }
                    }
                    else
                    {
                        VisitBlock(guarded.Handler, block, allowed: true);
                        if (guarded.Finally is { } extraFin)
                        {
                            VisitBlock(extraFin, block, allowed: true);
                        }
                    }

                    break;
            }
        }

        /// <summary>这条语句自己（不含子块）求值的表达式。</summary>
        private static IEnumerable<SemanticExpression> Heads(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => SemanticExpressionWalk.Roots(semantic.Statement),
                StructuredStatement.If conditional => [conditional.Condition],
                StructuredStatement.While loop => [loop.Condition],
                StructuredStatement.DoWhile loop => [loop.Condition],
                StructuredStatement.For loop => SemanticExpressionWalk.Roots(loop.Initializer)
                    .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.Roots))
                    .Append(loop.Condition)
                    .Concat(SemanticExpressionWalk.Roots(loop.Iterator))
                    .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.Roots)),
                StructuredStatement.ForEach loop => [loop.Collection],
                StructuredStatement.Using scoped => [scoped.Initializer],
                StructuredStatement.Switch selection => selection.Cases.SelectMany(item => item.Matches).Prepend(selection.Selector),
                StructuredStatement.Try guarded when !guarded.Catches.IsDefaultOrEmpty =>
                    guarded.Catches.Where(c => c.Filter is not null).Select(c => c.Filter!),
                _ => []
            };

        /// <summary>
        /// 每个局部函数的落点块：直接调用点与调用它的局部函数的落点的最近公共块，往外跳过 switch / dispatcher 的分支。
        /// 落点只会往外走，迭代到不动点；没有任何使用的放在方法体顶层。
        /// </summary>
        public Dictionary<string, int> Targets()
        {
            var targets = new Dictionary<string, int>(StringComparer.Ordinal);
            for (var round = 0; round <= Declarations.Count; round++)
            {
                var changed = false;
                foreach (var (name, _) in Declarations)
                {
                    int? lca = null;
                    foreach (var use in _uses.GetValueOrDefault(name) ?? [])
                    {
                        lca = lca is { } current ? Lca(current, use) : use;
                    }

                    foreach (var caller in _callers.GetValueOrDefault(name) ?? [])
                    {
                        if (targets.TryGetValue(caller, out var placed))
                        {
                            lca = lca is { } current ? Lca(current, placed) : placed;
                        }
                    }

                    var target = Allowed(lca ?? 0);
                    if (!targets.TryGetValue(name, out var previous) || previous != target)
                    {
                        targets[name] = target;
                        changed = true;
                    }
                }

                if (!changed)
                {
                    return targets;
                }
            }

            // 局部函数互相调用成环、落点还在变：都放到方法体顶层。
            foreach (var (name, _) in Declarations)
            {
                targets[name] = 0;
            }

            return targets;
        }

        private int Allowed(int block)
        {
            while (block > 0 && !_blocks[block].Allowed)
            {
                block = _blocks[block].Parent;
            }

            return Math.Max(block, 0);
        }

        private int Lca(int left, int right)
        {
            var ancestors = new HashSet<int>();
            for (var block = left; block >= 0; block = _blocks[block].Parent)
            {
                ancestors.Add(block);
            }

            for (var block = right; block >= 0; block = _blocks[block].Parent)
            {
                if (ancestors.Contains(block))
                {
                    return block;
                }
            }

            return 0;
        }

        private static void Add<T>(Dictionary<string, HashSet<T>> map, string key, T value)
        {
            if (!map.TryGetValue(key, out var set))
            {
                set = [];
                map[key] = set;
            }

            set.Add(value);
        }
    }
}
