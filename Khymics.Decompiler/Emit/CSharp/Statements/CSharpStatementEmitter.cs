using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpStatementEmitter(
    CSharpSymbolNames names,
    TypeConstraint? returnType = null,
    IReadOnlyDictionary<int, TypeConstraint>? localTypes = null,
    TypeKey? declaringType = null,
    string? ownerMethod = null,
    IEnumMemberNamer? enums = null,
    IParameterDefaultLookup? parameterDefaults = null,
    IGenericConstraintLookup? genericConstraints = null)
{
    private readonly CSharpSymbolNames _names = names;
    private TypeConstraint? _returnType = returnType;
    private readonly IReadOnlyDictionary<int, TypeConstraint> _localTypes =
        localTypes ?? ImmutableDictionary<int, TypeConstraint>.Empty;
    private readonly IEnumMemberNamer? _enums = enums;
    private readonly IParameterDefaultLookup? _parameterDefaults = parameterDefaults;
    private int _catchDepth;

    private readonly CSharpExpressionEmitter _expressions =
        new(names, localTypes, declaringType, ownerMethod, enums, parameterDefaults, genericConstraints);

    private TypeConstraint TypeOf(SemanticExpression expression) => _expressions.TypeOf(expression);

    /// <summary>整个方法体里每个局部出现的次数；第一次发射块（方法体本身）时数一遍。</summary>
    private Dictionary<int, int>? _mentions;

    public BlockSyntax EmitBlock(StructuredStatement.Block block)
    {
        DecompilerCancellation.ThrowIfCancellationRequested();
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        _expressions.LambdaBlockEmitter ??= EmitLambdaBlock;
        _mentions ??= StructuredExpressionWalk.CountLocals(block);
        var savedLocals = _expressions.DeclaredLocals.ToHashSet();
        try
        {
            return SyntaxFactory.Block(EmitReachable(block.Statements));
        }
        finally
        {
            _expressions.DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    /// <summary>
    /// C# 的 <c>lock (e) body</c> 由编译器展开成 <c>temp = e; taken = false; try { Monitor.Enter(temp, ref taken); body }
    /// finally { if (taken) Monitor.Exit(temp); }</c>（ECMA-334 §13.13，2020–6000 的 Roslyn 都是这一套）。
    /// temp 与 taken 在方法里别处都不出现时写回 <c>lock</c>；对象局部若不是 temp（被拷贝传播并掉了），
    /// 体里不能再给它赋值——否则 Exit 用的不是 Enter 那一颗。
    /// </summary>
    private bool TryEmitLock(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        out StatementSyntax syntax,
        out int last)
    {
        syntax = null!;
        last = index;
        var cursor = index;
        SemanticExpression.Local? temp = null;
        SemanticExpression? target = null;
        if (statements[cursor] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value }
            })
        {
            temp = assigned;
            target = value;
            cursor++;
        }

        SemanticExpression.Local? initialized = null;
        if (cursor < statements.Count
            && statements[cursor] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local flagInit,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" } or SemanticExpression.Constant { Value: 0L or 0 or false }
                }
            })
        {
            initialized = flagInit;
            cursor++;
        }

        if (cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.Try
            {
                IsFinally: true,
                Body.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call enter } }, .. var body],
                Handler.Statements: [StructuredStatement.If
                {
                    Condition: SemanticExpression.Local taken,
                    Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call exit } }],
                    Else: null
                }]
            } guarded
            || !IsMonitor(enter, "Enter")
            || !IsMonitor(exit, "Exit")
            || enter.Arguments is not [SemanticExpression.Local locked, SemanticExpression.Local flag]
            || exit.Arguments is not [SemanticExpression.Local released]
            || released.Id != locked.Id
            || taken.Id != flag.Id
            || initialized is { } init && init.Id != flag.Id
            || _mentions is null
            || _mentions.GetValueOrDefault(flag.Id) != (initialized is null ? 2 : 3))
        {
            return false;
        }

        var rest = StructuredStatementFactory.Block(body);
        SemanticExpression lockTarget;
        if (temp is { } own && own.Id == locked.Id && _mentions.GetValueOrDefault(own.Id) == 3)
        {
            lockTarget = target!;
        }
        else if (initialized is not null
            && cursor == index + 1
            && !Assigns(rest, locked.Id))
        {
            // 对象局部是别处的变量：前面那句是 taken 的初值，不是 temp。
            lockTarget = locked;
        }
        else
        {
            return false;
        }

        syntax = SyntaxFactory.LockStatement(_expressions.Emit(lockTarget), EmitBlock(rest));
        last = cursor;
        return true;
    }

    /// <summary>
    /// <c>lock</c> 展开里 taken 的初值不一定紧挨着 try：taken 被取了地址住在栈上，clang 把它的清零（<c>strb wzr, [sp, #n]</c>）
    /// 调度到更早的位置，帧变量恢复按机器顺序写出 <c>taken = false</c>。中间的语句（包括 temp 的赋值）都不提到 taken 时，
    /// 把初值挪到紧挨 try 之前：与 ECMA-334 §13.13 的展开次序（temp、taken、try）一致，taken 的值处处不变。
    /// </summary>
    private static IReadOnlyList<StructuredStatement> GatherLockFlags(IReadOnlyList<StructuredStatement> statements)
    {
        List<StructuredStatement>? reordered = null;
        for (var index = 0; index < statements.Count; index++)
        {
            var current = reordered ?? (IReadOnlyList<StructuredStatement>)statements;
            if (current[index] is not StructuredStatement.Try
                {
                    IsFinally: true,
                    Body.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call enter } }, ..]
                }
                || !IsMonitor(enter, "Enter")
                || enter.Arguments is not [SemanticExpression.Local, SemanticExpression.Local flag])
            {
                continue;
            }

            for (var earlier = index - 1; earlier >= 0; earlier--)
            {
                if (IsZeroInit(current[earlier], flag.Id))
                {
                    if (earlier != index - 1)
                    {
                        reordered ??= [.. statements];
                        var init = reordered[earlier];
                        reordered.RemoveAt(earlier);
                        reordered.Insert(index - 1, init);
                    }

                    break;
                }

                if (StructuredExpressionWalk.CountLocals(current[earlier]).ContainsKey(flag.Id))
                {
                    break;
                }
            }
        }

        return reordered ?? statements;
    }

    private static bool IsZeroInit(StructuredStatement statement, int localId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" } or SemanticExpression.Constant { Value: 0L or 0 or false }
            }
        }
        && target.Id == localId;

    private static bool IsMonitor(SemanticExpression.Call call, string name) =>
        call.Method is { DeclaringType: { Namespace: "System.Threading", Name: "Monitor" } } method
        && method.Name == name;

    private static bool Assigns(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } =>
                target.Id == localId,
            StructuredStatement.Block block => block.Statements.Any(item => Assigns(item, localId)),
            StructuredStatement.If conditional => Assigns(conditional.Then, localId) || conditional.Else is { } otherwise && Assigns(otherwise, localId),
            StructuredStatement.While loop => Assigns(loop.Body, localId),
            StructuredStatement.DoWhile loop => Assigns(loop.Body, localId),
            StructuredStatement.For loop => Assigns(loop.Body, localId)
                || loop.Initializer is SemanticStatement.Assign { Target: SemanticExpression.Local init } && init.Id == localId,
            StructuredStatement.ForEach loop => loop.Item?.Id == localId || Assigns(loop.Body, localId),
            StructuredStatement.Using scope => scope.Resource.Id == localId || Assigns(scope.Body, localId),
            StructuredStatement.Switch selection => selection.Cases.Any(item => Assigns(item.Body, localId)) || Assigns(selection.Default, localId),
            StructuredStatement.Try guarded => Assigns(guarded.Body, localId)
                || Assigns(guarded.Handler, localId)
                || guarded.Exception?.Id == localId
                || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Exception?.Id == localId || Assigns(c.Body, localId)))
                || (guarded.Finally is { } fin && Assigns(fin, localId)),
            _ => false
        };

    /// <summary>
    /// 没有块图的直线体：与带块图的体一样去掉末尾落出的 <c>return;</c> / 迭代器的 <c>yield break;</c>
    /// （AudioManager.PlaySoundDelayed 的局部函数 <c>HandlePlay</c> 曾以 <c>yield break;</c> 收尾）。
    /// </summary>
    private BlockSyntax StraightBody(SemanticExpression.Lambda body)
    {
        var emitted = SyntaxFactory.Block(body.Body.SelectMany(EmitSemanticItems));
        return CSharpEmitter.TrimTrailingReturn(emitted, iterator: CSharpEmitter.HasYieldReturn(emitted));
    }

    /// <summary>
    /// 带块图的 lambda 的体：与外层同一个发射器（局部在首次赋值处声明，落在 lambda 块内），
    /// 只把 <c>return</c> 的收敛类型换成 lambda 自己的返回类型；末尾多余的 <c>return;</c> 去掉。
    /// 体里首次声明的局部只活在这个 lambda 块里：同一个 lambda 再发一份（复制出来的两条臂各建一次委托）时要重新声明，
    /// 否则第二份引用的是兄弟块里的变量（CS0103）。
    /// </summary>
    private BlockSyntax EmitLambdaBlock(StructuredStatement.Block block, TypeConstraint? returnType, SemanticMethod? graph)
    {
        var outer = _returnType;
        var outerCatchDepth = _catchDepth;
        var declared = _expressions.DeclaredLocals.ToHashSet();
        _returnType = returnType;
        _catchDepth = 0;
        var outerLocals = _expressions.LambdaOwnLocals;
        try
        {
            _expressions.LambdaOwnLocals = NewLambdaLocals(block, graph);
            // 局部函数 / lambda 本身是迭代器（体里有 yield return）时，末尾的 yield break 也是落出、同样去掉。
            var emitted = SyntaxFactory.Block(EmitReachable(block.Statements));
            return CSharpEmitter.TrimTrailingReturn(emitted, iterator: CSharpEmitter.HasYieldReturn(emitted));
        }
        finally
        {
            _returnType = outer;
            _catchDepth = outerCatchDepth;
            _expressions.LambdaOwnLocals = outerLocals;
            _expressions.DeclaredLocals.IntersectWith(declared);
        }
    }

    private HashSet<int> NewLambdaLocals(StructuredStatement.Block block, SemanticMethod? graph)
    {
        if (graph is null || _mentions is null)
        {
            return [];
        }

        // 结构化会给循环变量等新局部分配第 0 段编号。仅当全部读写都在当前体内且原图
        // 没有这个编号时才允许新声明，原图中的第 0 段变量仍按捕获处理。
        var candidates = StructuredExpressionWalk.CountLocals(block)
            .Where(pair => pair.Key < SemanticLocalRenumbering.NestedBase && _mentions.GetValueOrDefault(pair.Key) == pair.Value)
            .Select(pair => pair.Key)
            .ToHashSet();
        if (candidates.Count > 0)
        {
            foreach (var statement in graph.Blocks.SelectMany(b => b.Statements))
            {
                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    candidates.Remove(local.Id);
                }
            }
        }

        return candidates;
    }

    /// <summary>
    /// 同一块里无条件转移之后的语句写不出来也走不到。结构化若漏删死码，
    /// 发射层按 C# 块语义丢掉，不依赖 Unity / metadata。
    /// </summary>
    private IEnumerable<StatementSyntax> EmitReachable(
        IReadOnlyList<StructuredStatement> statements)
    {
        statements = GatherLockFlags(statements);
        statements = CoalesceSplitObjectAndValueConstructors(statements);
        var reachable = true;
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.Label)
            {
                reachable = true;
            }
            // 局部函数声明不执行：放在块末尾的 return 之后照样要写出来（LocalFunctionPlacement）。
            else if (!reachable && !LocalFunctionPlacement.IsDeclaration(statement, out _, out _))
            {
                continue;
            }

            if (TryEmitLock(statements, index, out var locked, out var last))
            {
                yield return locked;
                reachable = !StructuredContinuation.AlwaysTransfers(statements[last]);
                index = last;
                continue;
            }

            if (TryEmitThroughTemp(statements, index) is { } through)
            {
                yield return through;
                reachable = !StructuredContinuation.AlwaysTransfers(statements[index + 1]);
                index++;
                continue;
            }

            foreach (var syntax in statement is StructuredStatement.For loop
                         ? EmitFor(loop, StructuredForInitializers.Restates(statements, index))
                         : Emit(statement))
            {
                if (syntax.IsKind(SyntaxKind.EmptyStatement))
                {
                    continue;
                }

                yield return syntax;
            }

            reachable = !StructuredContinuation.AlwaysTransfers(statement);
        }
    }

    /// <summary>
    /// <c>T t = E; t.n += 1;</c>、<c>T t = E; t.Ev += h;</c>、<c>T t = E; if (t != null) { t.M(); }</c>：t 只在下一句里出现、一共两次，它就是 E 的名字。
    /// C# 的复合赋值和 <c>?.</c> 都只求值一次接收者，所以这就是源码的 <c>E.n += 1</c>、<c>E?.M()</c>；IR 没有「只求值一次」的写法，读改写只能把局部用两次，
    /// 判「用了一次」的代入够不着。只认引用类型：值类型的临时拷贝是另一份存储（<c>E.n += 1</c> 是 CS1612）。
    /// </summary>
    private StatementSyntax? TryEmitThroughTemp(IReadOnlyList<StructuredStatement> statements, int index)
    {
        if (index + 1 >= statements.Count
            || statements[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temp, Value: var value } }
            || value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" }
            || _mentions?.GetValueOrDefault(temp.Id) != 3
            || StructuredExpressionWalk.CountLocals(statements[index + 1]).GetValueOrDefault(temp.Id) != 2
            || TypeOf(temp) is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        var next = statements[index + 1];
        if (!(next switch
            {
                StructuredStatement.If conditional => CSharpNullConditional.NullTest(conditional.Condition, TypeOf) is ({ } tested, true) && IsLocal(tested, temp),
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } => IsLocal(StorageRoot(assign.Target), temp),
                StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call } } => IsLocal(StorageRoot(call), temp),
                _ => false
            })
            // 这一句可能不合要求、值还要照常再发一遍：体只能发一次（发体时登记局部的声明）。
            || SemanticExpressionWalk.All(value).Any(expression => expression is SemanticExpression.Lambda))
        {
            return null;
        }

        var localsSnapshot = _expressions.SnapshotDeclaredLocals();
        var receiver = Coerce(value, TypeOf(temp));
        _expressions.LocalAliases[temp.Id] = receiver is IdentifierNameSyntax
            or MemberAccessExpressionSyntax
            or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax
            or ObjectCreationExpressionSyntax
            or ParenthesizedExpressionSyntax
                ? receiver
                : SyntaxFactory.ParenthesizedExpression(receiver);
        StatementSyntax? result = null;
        try
        {
            result = next switch
            {
                StructuredStatement.If conditional => TryEmitNullConditionalCall(conditional),
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } => TryEmitDelegateCombine(assign) ?? TryEmitSelfUpdate(assign),
                StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call } } => TryEmitAccessorUpdate(call),
                _ => null
            };
            return result;
        }
        finally
        {
            _expressions.LocalAliases.Remove(temp.Id);
            if (result is null)
            {
                _expressions.RestoreDeclaredLocals(localsSnapshot);
            }
        }
    }

    private static bool IsLocal(SemanticExpression? expression, SemanticExpression.Local local) =>
        expression is SemanticExpression.Local found && found.Id == local.Id;

    /// <summary>一处存储最里面的那个值：字段、属性、下标一路往接收者走。</summary>
    private static SemanticExpression? StorageRoot(SemanticExpression? storage) =>
        storage switch
        {
            SemanticExpression.Field { Receiver: { } receiver } => StorageRoot(receiver),
            SemanticExpression.Call { Receiver: { } receiver } => StorageRoot(receiver),
            SemanticExpression.ArrayElement element => StorageRoot(element.Array),
            _ => storage
        };

    private IEnumerable<StatementSyntax> Emit(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Semantic semantic => EmitSemanticItems(semantic.Statement),
        StructuredStatement.Block block => [EmitBlock(block)],
        StructuredStatement.If conditional => EmitIfStatements(conditional),
        StructuredStatement.While loop => [SyntaxFactory.WhileStatement(
            EmitCondition(loop.Condition),
            EmitBlock(loop.Body))],
        StructuredStatement.DoWhile loop => [SyntaxFactory.DoStatement(
            EmitBlock(loop.Body),
            EmitCondition(loop.Condition))],
        StructuredStatement.For loop => EmitFor(loop),
        StructuredStatement.ForEach loop => [EmitForEach(loop)],
        StructuredStatement.Using scoped => [EmitUsing(scoped)],
        StructuredStatement.Break => [SyntaxFactory.BreakStatement()],
        StructuredStatement.Continue => [SyntaxFactory.ContinueStatement()],
        StructuredStatement.Label label => [
            SyntaxFactory.LabeledStatement(
                SyntaxFactory.Identifier(CSharpNames.Identifier(label.Name, "label")),
                SyntaxFactory.EmptyStatement())
        ],
        StructuredStatement.Goto target => [
            SyntaxFactory.GotoStatement(
                SyntaxKind.GotoStatement,
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(target.TargetLabel, "label")))
        ],
        StructuredStatement.GotoCase gotoCase => [
            gotoCase.CaseValue is { } caseLabel
                ? SyntaxFactory.GotoStatement(
                    SyntaxKind.GotoCaseStatement,
                    SyntaxFactory.Token(SyntaxKind.CaseKeyword),
                    _expressions.Emit(caseLabel))
                : SyntaxFactory.GotoStatement(
                    SyntaxKind.GotoDefaultStatement,
                    SyntaxFactory.Token(SyntaxKind.DefaultKeyword),
                    null)
        ],
        StructuredStatement.Try guarded => [EmitTry(guarded)],
        StructuredStatement.Switch selection => [EmitSwitch(selection)],
        _ => throw new NotSupportedException($"不支持的结构化语句：{statement.GetType().Name}")
    };

    private StatementSyntax EmitTry(StructuredStatement.Try guarded)
    {
        // 支持一等多 catch / when 过滤器 / finally 组合（含旧单处理器形式与嵌套 try-catch-finally 合并）。
        if (!guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null)
        {
            var catches = SyntaxFactory.List(guarded.AllCatches().Select(EmitCatchClause));
            var finallyClause = guarded.EffectiveFinally is { } fin
                ? SyntaxFactory.FinallyClause(EmitBlockOutsideCatch(fin))
                : null;
            return SyntaxFactory.TryStatement(EmitBlock(guarded.Body), catches, finallyClause);
        }

        if (guarded.IsFinally)
        {
            // ECMA-334 §13.11：`try { try { A } catch (...) { C } } finally { F }` 等价于单个 `try { A } catch (...) { C } finally { F }`。
            if (SingleTryCatch(guarded.Body) is { } innerTry)
            {
                return SyntaxFactory.TryStatement(
                    EmitBlock(innerTry.Body),
                    SyntaxFactory.List(innerTry.AllCatches().Select(EmitCatchClause)),
                    SyntaxFactory.FinallyClause(EmitBlockOutsideCatch(guarded.Handler)));
            }

            return SyntaxFactory.TryStatement(
                EmitBlock(guarded.Body),
                [],
                SyntaxFactory.FinallyClause(EmitBlockOutsideCatch(guarded.Handler)));
        }

        return SyntaxFactory.TryStatement(
            EmitBlock(guarded.Body),
            [EmitCatchClause(new StructuredStatement.CatchClause(guarded.Handler, guarded.Evidence, guarded.Exception, guarded.CatchType))],
            null);
    }

    private BlockSyntax EmitBlockOutsideCatch(StructuredStatement.Block block)
    {
        var saved = _catchDepth;
        _catchDepth = 0;
        try
        {
            return EmitBlock(block);
        }
        finally
        {
            _catchDepth = saved;
        }
    }

    private CatchClauseSyntax EmitCatchClause(StructuredStatement.CatchClause clauseModel)
    {
        var addedCatchLocal = clauseModel.Exception is { } caughtLocal
            && _expressions.DeclaredLocals.Add(caughtLocal.Id);
        BlockSyntax body;
        CatchFilterClauseSyntax? filter = null;
        _catchDepth++;
        try
        {
            if (clauseModel.Filter is { } filterExpr)
            {
                filter = SyntaxFactory.CatchFilterClause(_expressions.Emit(filterExpr));
            }

            body = EmitBlock(clauseModel.Body);
        }
        finally
        {
            _catchDepth--;
            if (addedCatchLocal)
            {
                _expressions.DeclaredLocals.Remove(clauseModel.Exception!.Id);
            }
        }

        var clause = SyntaxFactory.CatchClause().WithBlock(body);
        if (clauseModel.Exception is { } caught)
        {
            var type = clauseModel.CatchType ?? caught.Type;
            var catchTypeName = ResolveCatchTypeName(type);
            clause = clause.WithDeclaration(
                SyntaxFactory.CatchDeclaration(
                    SyntaxFactory.ParseTypeName(catchTypeName),
                    SyntaxFactory.Identifier(_names.Local(caught))));
        }
        else if (clauseModel.CatchType is { } filtered)
        {
            var catchTypeName = ResolveCatchTypeName(filtered);
            if (catchTypeName is not ("Exception" or "System.Exception"))
            {
                // 类型过滤还在，只是没有变量：catch (T)。写成裸 catch 就什么都接住了。
                clause = clause.WithDeclaration(SyntaxFactory.CatchDeclaration(SyntaxFactory.ParseTypeName(catchTypeName)));
            }
        }

        if (filter is not null)
        {
            clause = clause.WithFilter(filter);
        }

        return clause;
    }

    private static readonly TypeKey SystemExceptionKey = new("mscorlib.dll", "System", "Exception");

    private static string ResolveCatchTypeName(TypeConstraint catchType)
    {
        if (catchType is not TypeConstraint.ManagedReference { Type: { } key }
            || ManagedArrayType.IsArray(key)
            || (key.Namespace == "System" && key.Name is "Object" or "String" or "ValueType" or "Enum"))
        {
            return "Exception";
        }

        if (key.Namespace == "System" && key.Name == "Exception")
        {
            return "Exception";
        }

        if (CSharpCoercion.TypeHierarchy is { } hierarchy)
        {
            return TypeKey.SameDefinition(key, SystemExceptionKey) || hierarchy(key, SystemExceptionKey) == true
                ? CSharpTypeRenderer.RenderName(catchType)
                : "Exception";
        }

        return key.Name == "Exception" || key.Name.EndsWith("Exception", StringComparison.Ordinal)
            ? CSharpTypeRenderer.RenderName(catchType)
            : "Exception";
    }

    private static StructuredStatement.Try? SingleTryCatch(StructuredStatement.Block body)
    {
        StructuredStatement.Try? found = null;
        foreach (var statement in body.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (found is not null || statement is not StructuredStatement.Try { IsFinally: false } candidate)
            {
                return null;
            }

            found = candidate;
        }

        return found;
    }

    /// <summary>
    /// ABI 占位（caller-saved 被破坏、从未写入的 live-in）不是程序值。单独成句或写回局部
    /// 时直接丢掉，也不再预声明 <c>T x = default</c>。源码里没有这些寄存器账。
    /// </summary>
    private IEnumerable<StatementSyntax> EmitSemanticItems(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Expression { Value: var value }
            && CSharpExpressionEmitter.IsAbiPlaceholder(value))
        {
            yield break;
        }

        if (IsSyntheticNoreturnTail(statement))
        {
            yield break;
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: var assigned
            }
            && CSharpExpressionEmitter.IsAbiPlaceholder(assigned))
        {
            _expressions.TraceDroppedPlaceholderAssign(local, assigned);
            yield break;
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: var intrinsicName,
                    Arguments: [SemanticExpression.Lambda body]
                }
            }
            && intrinsicName.StartsWith(LocalFunctionPrefix, StringComparison.Ordinal))
        {
            yield return EmitLocalFunction(intrinsicName[LocalFunctionPrefix.Length..], body, ((SemanticStatement.Expression)statement).Value.Type);
            yield break;
        }

        if (statement is SemanticStatement.Expression expression
            && (StructuredCxxPersonality.IsEndCatch(expression.Value)
                || StructuredCxxPersonality.IsBeginCatch(expression.Value)))
        {
            yield break;
        }

        // Clang 将两路互不兼容兄弟子类上的同偏移 vtable 虚调用经 csel 尾合并为单条表达式语句时，还原为 if / else 分支调用。
        if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call selectReceiverCall }
            && _expressions.TrySplitIncompatibleSelectReceiverCall(
                selectReceiverCall,
                out var splitCond,
                out var whenTrueCall,
                out var whenFalseCall))
        {
            yield return SyntaxFactory.IfStatement(
                EmitCondition(splitCond),
                SyntaxFactory.Block(SyntaxFactory.ExpressionStatement(_expressions.Emit(whenTrueCall))),
                SyntaxFactory.ElseClause(
                    SyntaxFactory.Block(SyntaxFactory.ExpressionStatement(_expressions.Emit(whenFalseCall)))));
            yield break;
        }

        // Nullable<T> 私有字段直接写（`n.hasValue = false` / `n.has_value = false` / `n.value = v`）：
        // 源码绝无私有字段写，还原为公开赋值 `n = null;` / `n = v;`（避免 CS0122 / CS1061）。
        if (TryRewriteNullableFieldWrite(statement) is { } nullableRewritten)
        {
            foreach (var s in nullableRewritten)
            {
                yield return s;
            }

            yield break;
        }

        if (TryRewriteValueTypeConstructorCall(statement) is { } valueTypeCtorStmt)
        {
            yield return EmitSemantic(valueTypeCtorStmt);
            yield break;
        }

        // ECMA-334 §12.7.6 / CS1612：修改非变量值类型右值的属性/字段（例如 `part.main.startColor = c;`、
        // `winParticle.emission.rateOverTime = v;`、`n.value.flags = f;`）：
        // - 对具有对应 setter 的属性 getter（`obj.Prop`）以及 `Nullable<T>.value`，提升临时变量修改后必须写回原宿主！
        // - 对无 setter 的句柄结构属性（如 `ParticleSystem.main`）调用 setter/事件访问器时，仅提升临时变量调用（方法体内部通过引用句柄生效）。
        // - 对无任何写回路径的非变量结构体直接字段写，绝不静默吞成死局部拷贝。
        if (TryLiftValueTypeReceiver(statement) is var (receiverDecl, rewrittenStatement, writeback))
        {
            yield return receiverDecl;
            yield return EmitSemantic(rewrittenStatement);
            if (writeback is not null)
            {
                yield return writeback;
            }

            yield break;
        }

        yield return EmitSemantic(statement);
    }

    /// <summary>局部函数声明语句的 intrinsic 名前缀：<c>local.function:Name</c>，唯一实参是体（带块图的 lambda）。</summary>
    public const string LocalFunctionPrefix = "local.function:";

    /// <summary>
    /// <c>display.&lt;M&gt;g__Name|k_0</c> 折回来的局部函数：签名来自闭包方法（返回类型、形参名与类型），
    /// 体与带块图的 lambda 同一条路。
    /// </summary>
    private StatementSyntax EmitLocalFunction(string name, SemanticExpression.Lambda body, TypeConstraint declaredReturnType)
    {
        var returnType = declaredReturnType is TypeConstraint.Unknown ? body.Graph?.ReturnType : declaredReturnType;
        // 返回类型没定（Unknown / 没名字的引用）且体里没有带值的 return：就是 void。
        var returnsValue = body.BodyStatements.Any(statement => statement is SemanticStatement.Return { Value: not null });
        TypeSyntax returnSyntax;
        if (returnType is TypeConstraint.ManagedByRef returnByRef)
        {
            TypeConstraint referent = returnByRef.Type is { } refKey
                ? new TypeConstraint.ManagedValue(refKey, returnByRef.Evidence)
                : new TypeConstraint.Unknown(returnByRef.Evidence);
            var refType = SyntaxFactory.RefType(CSharpTypeRenderer.RenderStorage(referent));
            returnSyntax = returnByRef.Direction == ByRefDirection.In
                ? refType.WithReadOnlyKeyword(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword))
                : refType;
        }
        else if (returnType is null
            || returnType is TypeConstraint.Unknown or TypeConstraint.Conflict
            || returnType is TypeConstraint.ManagedReference { Type: null or { Name: "Object" } } && !returnsValue)
        {
            returnSyntax = SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword));
        }
        else
        {
            // 返回类型位置 void 是合法的，不能走 RenderStorage（那会把 void 写成 object）。
            returnSyntax = CSharpTypeRenderer.Render(returnType);
        }

        _expressions.LambdaBlockEmitter ??= EmitLambdaBlock;
        using var scope = _names.EnterParameters(body.Parameters);
        var parameters = SyntaxFactory.ParameterList(
            SyntaxFactory.SeparatedList(
                body.Parameters.Select(parameter =>
                {
                    var paramSyntax = SyntaxFactory.Parameter(SyntaxFactory.Identifier(_names.Parameter(parameter)));
                    if (parameter.Type is TypeConstraint.ManagedByRef byRef)
                    {
                        TypeConstraint referent = byRef.Type is { } key
                            ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                            : new TypeConstraint.Unknown(byRef.Evidence);
                        var keyword = byRef.Direction switch
                        {
                            ByRefDirection.Out => SyntaxKind.OutKeyword,
                            ByRefDirection.In => SyntaxKind.InKeyword,
                            _ => SyntaxKind.RefKeyword
                        };
                        return paramSyntax
                            .WithType(CSharpTypeRenderer.RenderStorage(referent))
                            .AddModifiers(SyntaxFactory.Token(keyword));
                    }

                    return paramSyntax.WithType(CSharpTypeRenderer.RenderStorage(parameter.Type));
                })));
        // 若体里含本层 await 且返回类型是 Task<T>/UniTask<T>/ValueTask<T>，体里的 return 语句需按解包后的 T 做转换。
        var effectiveReturn = body.StructuredBody is { } checkBody
            && StructuredExpressionWalk.All(checkBody).Any(expr =>
                expr is SemanticExpression.Await or SemanticExpression.RuntimeIntrinsic { Name: "await" })
            && returnType is not null
            && CSharpEmitter.UnwrapTaskReturnType(returnType) is { } unwrappedTaskResult
                ? unwrappedTaskResult
                : returnType;
        var block = body.StructuredBody is { } structured
            ? EmitLambdaBlock(structured, effectiveReturn, body.Graph)
            : StraightBody(body);
        var function = SyntaxFactory.LocalFunctionStatement(returnSyntax, SyntaxFactory.Identifier(CSharpNames.MethodIdentifier(name, "LocalFunction")))
            .WithParameterList(parameters)
            .WithBody(block);
        if (!body.TypeParameters.IsDefaultOrEmpty)
        {
            function = function.WithTypeParameterList(
                SyntaxFactory.TypeParameterList(
                    SyntaxFactory.SeparatedList(body.TypeParameters.Select(SyntaxFactory.TypeParameter))));
        }
        // 体里有本层的 await 且返回类型合法（void / Task / ValueTask / IAsync* / UniTask / Awaitable）才是 async 局部函数（不进嵌套的 lambda / 局部函数）。
        var isAsync = IsLegalLocalAsyncReturn(returnSyntax, returnType)
            && block
                .DescendantNodesAndSelf(node => node is not LambdaExpressionSyntax and not AnonymousMethodExpressionSyntax and not LocalFunctionStatementSyntax)
                .OfType<AwaitExpressionSyntax>()
                .Any();
        if (isAsync)
        {
            return function.AddModifiers(SyntaxFactory.Token(SyntaxKind.AsyncKeyword));
        }

        var strippedBlock = RewriteAwaitToGetResult(block);
        return ReferenceEquals(strippedBlock, block) ? function : function.WithBody(strippedBlock);
    }

    internal static BlockSyntax RewriteAwaitToGetResult(BlockSyntax body) =>
        (BlockSyntax)new AwaitStripRewriter().Visit(body)!;

    private sealed class AwaitStripRewriter : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitAnonymousMethodExpression(AnonymousMethodExpressionSyntax node) => node;
        public override SyntaxNode? VisitSimpleLambdaExpression(SimpleLambdaExpressionSyntax node) => node;
        public override SyntaxNode? VisitParenthesizedLambdaExpression(ParenthesizedLambdaExpressionSyntax node) => node;
        public override SyntaxNode? VisitLocalFunctionStatement(LocalFunctionStatementSyntax node) => node;

        public override SyntaxNode? VisitAwaitExpression(AwaitExpressionSyntax node)
        {
            var operand = (ExpressionSyntax)Visit(node.Expression)!;
            if (operand.IsKind(SyntaxKind.NullLiteralExpression) || operand.IsKind(SyntaxKind.DefaultLiteralExpression))
            {
                operand = SyntaxFactory.CastExpression(
                    SyntaxFactory.ParseTypeName("System.Threading.Tasks.Task"),
                    operand);
            }

            var receiver = operand is IdentifierNameSyntax
                or MemberAccessExpressionSyntax
                or InvocationExpressionSyntax
                or ElementAccessExpressionSyntax
                or ParenthesizedExpressionSyntax
                or ThisExpressionSyntax
                or BaseExpressionSyntax
                or DefaultExpressionSyntax
                ? operand
                : SyntaxFactory.ParenthesizedExpression(operand);

            var getAwaiter = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    receiver,
                    SyntaxFactory.IdentifierName("GetAwaiter")));

            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    getAwaiter,
                    SyntaxFactory.IdentifierName("GetResult")))
                .WithTriviaFrom(node);
        }
    }

    private static bool IsLegalLocalAsyncReturn(TypeSyntax returnSyntax, TypeConstraint? returnType)
    {
        if (returnSyntax is PredefinedTypeSyntax { Keyword.RawKind: (int)SyntaxKind.VoidKeyword })
        {
            return true;
        }

        if (returnType is TypeConstraint.ManagedByRef)
        {
            return false;
        }

        TypeKey? key = returnType switch
        {
            TypeConstraint.ManagedReference { Type: { } refKey } => refKey,
            TypeConstraint.ManagedValue { Type: var valKey } => valKey,
            _ => null
        };
        if (key is null)
        {
            return false;
        }

        var rawName = key.Value.Name;
        var genericCut = rawName.IndexOfAny(['`', '<']);
        var simple = genericCut >= 0 ? rawName[..genericCut] : rawName;
        return (key.Value.Namespace, simple) switch
        {
            ("System.Threading.Tasks", "Task" or "ValueTask") => true,
            ("System.Collections.Generic", "IAsyncEnumerable" or "IAsyncEnumerator") => true,
            ("Cysharp.Threading.Tasks", "UniTask" or "UniTaskVoid") => true,
            ("UnityEngine", "Awaitable") => true,
            _ => false
        };
    }

    /// <summary>
    /// 块以 noreturn 调用收尾时，lowering 会补一句
    /// <c>throw new InvalidOperationException("Bxx 以已证不返回的调用收尾")</c>
    /// 好让 CFG 有终结符。源码里没有这句，调用本身就是终点。
    /// </summary>
    private static bool IsSyntheticNoreturnTail(SemanticStatement statement) =>
        SyntheticNoreturn.IsTerminator(statement);

    private StatementSyntax EmitSemantic(SemanticStatement statement) => statement switch
    {
        SemanticStatement.Assign assign => EmitAssign(assign),
        SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic
            {
                Name: "yield.return",
                Arguments: [var yielded]
            }
        } =>
            SyntaxFactory.YieldStatement(
                SyntaxKind.YieldReturnStatement,
                YieldedValue(yielded)),
        SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.break" }
        } =>
            SyntaxFactory.YieldStatement(SyntaxKind.YieldBreakStatement),
        SemanticStatement.Expression expression =>
            EmitValueExpression(expression.Value),
        SemanticStatement.Return
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.break" }
        } =>
            SyntaxFactory.YieldStatement(SyntaxKind.YieldBreakStatement),
        SemanticStatement.Return
        {
            Value: SemanticExpression.RuntimeIntrinsic
            {
                Name: "yield.return",
                Arguments: [var yielded]
            }
        } =>
            SyntaxFactory.YieldStatement(
                SyntaxKind.YieldReturnStatement,
                YieldedValue(yielded)),
        SemanticStatement.Return result => result.Value is null
            ? SyntaxFactory.ReturnStatement()
            // 按引用返回的方法返回的是一处存储（字段、数组元素、ref 形参、ref 局部、另一次按引用返回的调用）：`return ref x;`。
            : _returnType is TypeConstraint.ManagedByRef byRefReturn
                ? EmitByRefReturn(result.Value, byRefReturn)
            // 返回位和赋值位一样要汇合：SSA 常把值定成 object 或寄存器宽整数，
            // 而方法签名上的返回类型来自 metadata，两边对不上照样编不过。
            : SyntaxFactory.ReturnStatement(_returnType is { } declared
                ? Coerce(result.Value, declared)
                : _expressions.Emit(result.Value)),
        SemanticStatement.Throw { IsRethrow: true } when _catchDepth > 0 =>
            SyntaxFactory.ThrowStatement(),
        SemanticStatement.Throw thrown =>
            SyntaxFactory.ThrowStatement(_expressions.Emit(thrown.Value)),
        SemanticStatement.MemoryFence =>
            SyntaxFactory.ExpressionStatement(
                SyntaxFactory.InvocationExpression(
                    SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.SimpleMemberAccessExpression,
                        SyntaxFactory.ParseTypeName("System.Threading.Thread"),
                        SyntaxFactory.IdentifierName("MemoryBarrier")))),
        SemanticStatement.StoreIntrinsic store => EmitStoreIntrinsic(store),
        SemanticStatement.Branch branch => EmitBranch(branch),
        SemanticStatement.ConditionalBranch branch => EmitConditionalBranch(branch),
        SemanticStatement.IndirectBranch => SyntaxFactory.ThrowStatement(
            SyntaxFactory.ObjectCreationExpression(
                    SyntaxFactory.ParseTypeName("System.InvalidOperationException"))
                .WithArgumentList(
                    SyntaxFactory.ArgumentList(
                        SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.Argument(
                                SyntaxFactory.LiteralExpression(
                                    SyntaxKind.StringLiteralExpression,
                                    SyntaxFactory.Literal(
                                        "未解析的间接分支"))))))),
        _ => throw new NotSupportedException($"不支持的语义语句：{statement.GetType().Name}")
    };

    private StatementSyntax EmitStoreIntrinsic(SemanticStatement.StoreIntrinsic store)
    {
        // STP 组合写入 Span<T> / ReadOnlySpan<T> 栈槽（store.compound(ptr, len, spanLocal[, 0])）
        // 直接物化为合法 C# Span 构造，避免残留未定义指针或 store.compound 伪调用。
        if (store.Name == "store.compound"
            && store.Arguments.Length is 3 or 4
            && store.Arguments[2] is SemanticExpression.Local dest
            && (store.Arguments.Length == 3
                || (SemanticConstants.TryInt64(store.Arguments[3], out var off) && off == 0)))
        {
            var solvedType = TypeOf(dest);
            var spanType = ArrayAddressing.IsSpanValue(solvedType)
                ? solvedType
                : ArrayAddressing.IsSpanValue(dest.Type)
                    ? dest.Type
                    : null;
            if (spanType is not null)
            {
                var voidPtr = SyntaxFactory.PointerType(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
                var ptrArg = SyntaxFactory.CastExpression(
                    voidPtr,
                    SyntaxFactory.ParenthesizedExpression(
                        SyntaxFactory.CastExpression(
                            SyntaxFactory.IdentifierName("nint"),
                            SyntaxFactory.ParenthesizedExpression(
                                _expressions.EmitResidueArgument(store.Arguments[0])))));
                var lenArg = SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                    SyntaxFactory.ParenthesizedExpression(
                        _expressions.EmitResidueArgument(store.Arguments[1])));
                var spanCtor = SyntaxFactory.ObjectCreationExpression(
                    CSharpTypeRenderer.Render(spanType),
                    SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                    [
                        SyntaxFactory.Argument(ptrArg),
                        SyntaxFactory.Argument(lenArg)
                    ])),
                    initializer: null);
                return SyntaxFactory.ExpressionStatement(
                    SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        _expressions.Emit(dest),
                        spanCtor));
            }
        }

        return SyntaxFactory.ExpressionStatement(
            EmitIntrinsicVoid(store.Name, store.Arguments, store.Evidence));
    }

    private StatementSyntax EmitAssign(SemanticStatement.Assign assign)
    {
        // 常量不是左值。±Inf 折进寄存器后，对这个 SSA 值再写会变成
        // `float.PositiveInfinity = count`。纯右值直接丢掉；调用留成语句。
        if (assign.Target is SemanticExpression.Constant)
        {
            return assign.Value is SemanticExpression.Call
                ? SyntaxFactory.ExpressionStatement(_expressions.Emit(assign.Value))
                : SyntaxFactory.EmptyStatement();
        }

        // void 虚调用被收成 ssa.select 时，结果寄存器没有值。写成 if/else，
        // 不要 `x = cond ? A() : B()`。
        if (TryEmitVoidSelect(assign.Value) is { } selectedAssign)
        {
            return selectedAssign;
        }

        // Span<T> / ReadOnlySpan<T> 的私有只读字段 _length 不可写入（如内联拷贝残留 `buffer._length = buffer.Length`），直接跳过避免 CS1061。
        if (assign.Target is SemanticExpression.Field
            {
                IsStatic: false,
                Key.Name: "_length",
                Receiver: not null
            } spanLengthField
            && ArrayAddressing.IsSpanType(spanLengthField.Key.DeclaringType))
        {
            return SyntaxFactory.EmptyStatement();
        }

        if (assign.Target is SemanticExpression.ArrayElement element
            && (ManagedArrayType.IsArray(TypeOf(element.Array))
                || ManagedArrayType.IsArray(element.Array.Type)
                || ArrayAddressing.IsNativeArrayValue(TypeOf(element.Array))
                || ArrayAddressing.IsNativeArrayValue(element.Array.Type)
                || ArrayAddressing.IsSpanValue(TypeOf(element.Array))
                || ArrayAddressing.IsSpanValue(element.Array.Type)))
        {
            if (TryEmitSelfUpdate(assign) is { } arrayStep)
            {
                return arrayStep;
            }

            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    _expressions.Emit(element),
                    Coerce(assign.Value, TypeOf(element))));
        }

        if (assign.Target is SemanticExpression.ArrayElement untyped)
        {
            // 读那一侧按元素类型写成 `((T[])arr)[i]`：写用同一个左值（指针的第 0 个元素是 `*p`，同样是左值）。元素类型也未知才退回 array.set。
            if (_expressions.Emit(untyped) is var written
                && (written is ElementAccessExpressionSyntax || written.IsKind(SyntaxKind.PointerIndirectionExpression))
                && written is var slot)
            {
                return SyntaxFactory.ExpressionStatement(
                    SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        slot,
                        Coerce(assign.Value, TypeOf(untyped))));
            }

            return SyntaxFactory.ExpressionStatement(
                EmitIntrinsicVoid(
                    "array.set",
                    untyped.Second is { } trailing
                        ? [untyped.Array, untyped.Index, trailing, assign.Value]
                        : [untyped.Array, untyped.Index, assign.Value]));
        }

        // 写 CLR 基元值类型的 `m_value`（例如 `out long x` 经偏移 0 回推成 `(x).m_value = v`）就是给该存储整体赋值。
        if (assign.Target is SemanticExpression.Field { Receiver: { } primitiveStorage } primitiveValue
            && CSharpExpressionEmitter.IsPrimitiveValueField(primitiveValue))
        {
            var storageType = TypeOf(primitiveStorage);
            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    _expressions.EmitStorage(primitiveStorage),
                    Coerce(assign.Value, storageType)));
        }

        // 写枚举的 value__ 就是给这颗枚举整体赋值（I2 InitAlignment_TMPro 的 `alignRTL.value__ = 260` 是 `alignRTL = TextAlignmentOptions.TopRight`，
        // C# 里 value__ 不是可访问的成员）：值按枚举定型，常量写成成员名，(int)e 转回同一个枚举就是 e。
        if (assign.Target is SemanticExpression.Field { Receiver: { } enumStorage } enumValue
            && _expressions.IsEnumValueField(enumValue))
        {
            var underlying = enumValue.Type as TypeConstraint.Integer
                ?? new TypeConstraint.Integer(32, Signedness.Signed, enumValue.Evidence);
            var enumType = new TypeConstraint.Enum(enumValue.Key.DeclaringType, underlying, enumValue.Evidence);
            var written = Coerce(assign.Value, enumType);
            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    _expressions.EmitStorage(enumStorage),
                    // 成员表里没有这个值：非零整数到枚举要写转换。
                    written is LiteralExpressionSyntax { Token.Value: not (0 or 0L or 0U or 0UL) } && written.IsKind(SyntaxKind.NumericLiteralExpression)
                        ? SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(enumType), written)
                        : written));
        }

        if (assign.Target is SemanticExpression.Field field
            && !CSharpExpressionEmitter.CanEmitFieldDirectly(field))
        {
            return SyntaxFactory.ExpressionStatement(
                EmitIntrinsicVoid(
                    $"field.set:{field.Key}",
                    field.Receiver is null
                        ? [assign.Value]
                        : [field.Receiver, assign.Value]));
        }

        // ref 局部：`ref T x = ref M();` / `ref readonly T x = ref M();`。绑定是它唯一的一次赋值（RefLocalBinding 保证），调用的类型已经写成被引用的类型。
        if (assign.Target is SemanticExpression.Local bound
            && RefLocalBinding.IsRefLocal(bound)
            && assign.Value is SemanticExpression.Call)
        {
            var reference = SyntaxFactory.RefExpression(_expressions.Emit(assign.Value));
            if (_expressions.Declares(bound))
            {
                var refType = bound.Type is TypeConstraint.ManagedByRef boundByRef
                    ? SyntaxFactory.RefType(CSharpTypeRenderer.RenderByRefElement(boundByRef))
                        .WithReadOnlyKeyword(boundByRef.Direction == ByRefDirection.In
                            ? SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword)
                            : default)
                    : SyntaxFactory.RefType(CSharpTypeRenderer.RenderStorage(bound.Type));
                return SyntaxFactory.LocalDeclarationStatement(
                    SyntaxFactory.VariableDeclaration(refType)
                        .WithVariables(SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(bound)))
                                .WithInitializer(SyntaxFactory.EqualsValueClause(reference)))));
            }

            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    SyntaxFactory.IdentifierName(_names.Local(bound)),
                    reference));
        }

        if (assign.Target is SemanticExpression.Local local
            && _expressions.Declares(local))
        {
            var declared = TypeOf(local);
            var declarator = SyntaxFactory.VariableDeclarator(
                SyntaxFactory.Identifier(_names.Local(local)));
            if (assign.Value is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Uninitialized"
                })
            {
                declarator = declarator.WithInitializer(
                    SyntaxFactory.EqualsValueClause(Coerce(assign.Value, declared)));
            }

            return SyntaxFactory.LocalDeclarationStatement(
                SyntaxFactory.VariableDeclaration(CSharpTypeRenderer.RenderStorage(declared))
                    .WithVariables(SyntaxFactory.SingletonSeparatedList(declarator)));
        }

        // `x = Uninitialized()` 只是 φ 的占位：值无意义、随后必被覆盖。声明已在别处（作用域提升、合并尾巴后换了名）时
        // 这次写什么也不表达，不写。
        if (assign.Target is SemanticExpression.Local
            && assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" })
        {
            return SyntaxFactory.EmptyStatement();
        }

        if (TryEmitDelegateCombine(assign) is { } subscription)
        {
            return subscription;
        }

        if (TryEmitSelfUpdate(assign) is { } compact)
        {
            return compact;
        }

        return SyntaxFactory.ExpressionStatement(
            SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                _expressions.EmitStorage(assign.Target),
                Coerce(assign.Value, TypeOf(assign.Target))));
    }

    /// <summary>
    /// 委托字段的订阅：<c>f = (D)Delegate.Combine(f, x)</c> 是 <c>f += x</c>，<c>Delegate.Remove</c> 是 <c>-=</c>。
    /// 识别靠被调方法的 metadata 身份（<c>System.Delegate::Combine / Remove</c>，两个实参，第一个就是被赋值的存储位置），
    /// 外面套的转换（<c>(D)</c> / <c>as D</c>）不影响；右侧按目标字段的委托类型 D 定型。
    /// 不满足（第一个实参不是同一个字段、方法不是这两个）就保持原样。
    /// </summary>
    private StatementSyntax? TryEmitDelegateCombine(SemanticStatement.Assign assign)
    {
        if (assign.Target is not SemanticExpression.Field)
        {
            return null;
        }

        var value = assign.Value;
        while (value is SemanticExpression.Unary { Operator: "cast" or "as" or "float_convert" } cast
            || value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [_] })
        {
            value = value is SemanticExpression.Unary unary
                ? unary.Operand
                : ((SemanticExpression.RuntimeIntrinsic)value).Arguments[0];
        }

        if (value is not SemanticExpression.Call
            {
                Method: { Name: "Combine" or "Remove", DeclaringType: { Name: "Delegate", Namespace: "System" } } method,
                Arguments: [var current, var handler]
            })
        {
            return null;
        }

        var first = current;
        while (first is SemanticExpression.Unary { Operator: "cast" or "as" } peeled)
        {
            first = peeled.Operand;
        }

        if (!SameStorage(first, assign.Target))
        {
            return null;
        }

        return SyntaxFactory.ExpressionStatement(
            SyntaxFactory.AssignmentExpression(
                method.Name == "Combine"
                    ? SyntaxKind.AddAssignmentExpression
                    : SyntaxKind.SubtractAssignmentExpression,
                _expressions.Emit(assign.Target),
                Coerce(handler, TypeOf(assign.Target))));
    }

    /// <summary>
    /// <c>i = i + 1</c> 写回 <c>i++</c>、<c>i = i + n</c> 写回 <c>i += n</c>。这不是省字数：
    /// 循环步进在源码里就是这个形状，摊成完整赋值会让读者多绕一圈去核对两侧是不是同一个变量。
    ///
    /// 只在两侧定型一致时改写——需要补转换的赋值（<c>object</c> 之类）用复合运算符表达不出来。
    /// </summary>
    private StatementSyntax? TryEmitSelfUpdate(SemanticStatement.Assign assign)
    {
        // 形参（含 ref / out 形参：<c>count = count + 1</c> 就是 <c>count++</c>）也是存储；<c>this</c> 不是。
        if (assign.Target is not (SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Parameter { Index: >= 0, Name: not "this" }
            or SemanticExpression.Call { Method.Name: var _ }))
        {
            return null;
        }

        if (TryEmitOperatorStep(assign) is { } stepped)
        {
            return stepped;
        }

        if (TryEmitStringAppend(assign) is { } appended)
        {
            return appended;
        }

        var target = assign.Target;
        var stored = CSharpTypeRenderer.RenderName(TypeOf(target));
        if (PeelForSelfUpdate(assign.Value, stored) is not SemanticExpression.Binary binary)
        {
            return null;
        }
        var computed = CSharpTypeRenderer.RenderName(
            binary.Type is TypeConstraint.Unknown or TypeConstraint.Conflict
                ? TypeOf(target)
                : binary.Type);
        var userStorage = IsUserValueStorage(TypeOf(target));

        // 结果比存储宽是常态：32 位字段的加法在 64 位寄存器里做完再写回去。复合运算符本身
        // 就含一次回转，所以只要窄的那端是存储端就还原得回去；反过来会丢位，不动。
        // 用户值类型（ObscuredInt 一类）是 <c>t = (T)((int)t + n)</c>，算术在
        // 数值上做，回写靠 op_Implicit。il2cpp 2020–6000 都是这个形状。
        // 枚举存储按底层类型比宽度（`and w8, w8, #0xfffffff7` 在寄存器里是 64 位的，写回 32 位的枚举字段）。
        var enumStorage = EnumUnderlying(TypeOf(target));
        var storedWidth = enumStorage is { } storedUnderlying ? CSharpTypeRenderer.RenderName(storedUnderlying) : stored;
        if (stored != computed
            && storedWidth != computed
            && !IsWidening(storedWidth, computed)
            && !(userStorage && CSharpCoercion.IsNumericName(computed)))
        {
            return null;
        }

        var operation = CompoundOperator(binary.Operator);
        // `>>u`（无符号逻辑右移）在有符号目标上不可写回 `x >>= k`（C# 会做算术右移）。
        if (binary.Operator == ">>u"
            && TypeOf(target) is TypeConstraint.Integer { Signedness: not Signedness.Unsigned })
        {
            return null;
        }

        // float 精度在 double 上计算后再截回 float（`x = (float)((double)x + d)`）：不能折叠为 `x += d`（改变精度/舍入且 CS0266）。
        if (stored == "float" && computed == "double")
        {
            return null;
        }

        // 64 位右移/除法/取模折进 32 位复合赋值会改语义：`int >>= 32` 按 31 取模变成空操作，
        // `int.MinValue /= -1` 会抛 OverflowException 而 `(int)((long)int.MinValue / -1L)` 不会！
        if (operation is ">>" or "/" or "%"
            && computed is "long" or "ulong"
            && storedWidth is "int" or "uint" or "short" or "ushort" or "sbyte" or "byte" or "char")
        {
            return null;
        }

        var operand = (operation, PeelForSelfUpdate(binary.Left, stored), PeelForSelfUpdate(binary.Right, stored)) switch
        {
            ("+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>", var left, _)
                when SameStorage(left, target) => binary.Right,
            // 加法与位运算的两个操作数编译器摆成什么顺序都有，减法与移位不能交换。
            ("+" or "*" or "&" or "|" or "^", _, var right)
                when SameStorage(right, target) && LeavesStorageAlone(binary.Left, target) => binary.Left,
            _ => null
        };
        if (operand is null)
        {
            return null;
        }

        // 不对右操作数剥离截断/强转（如 `x = x + (byte)y` 或 `x = x + (int)d` 绝不可变成 `x += y` / `x += d`！）；
        // 仅允许剥离与存储同宽或加宽的寄存器扩展（如 `(long)1` / `sign_extend(y)`）。
        operand = PeelWideningIntegerConversion(operand, stored);

        // 枚举上能写复合赋值的只有 &、|、^（另一侧是这个枚举）和 +、-（另一侧是底层整数，ECMA-334 §12.12.6）。
        if (enumStorage is not null && operation is not ("&" or "|" or "^" or "+" or "-"))
        {
            return null;
        }

        // 移位计数在 C# 里总是 int（ECMA-334 §12.11）：<c>x &lt;&lt;= 1L</c> 编译不过（CS0019）。
        // 字面量改写成 int；别的表达式本身就得是 int 或能隐式落到 int。
        if (operation is "<<" or ">>")
        {
            // 用户值类型（ObscuredInt 一类）的复合移位要靠它自己的运算符，这里不写。
            if (userStorage)
            {
                return null;
            }

            var count = operand is SemanticExpression.Constant shift
                ? CSharpLiteralTyping.Retype(shift, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence))
                : CSharpTypeRenderer.RenderName(TypeOf(operand)) is "int" or "short" or "sbyte" or "byte" or "ushort" or "char"
                    ? operand
                    : null;
            return count is null
                ? null
                : SyntaxFactory.ExpressionStatement(
                    SyntaxFactory.AssignmentExpression(
                        CompoundOperators[operation],
                        _expressions.EmitStorage(target),
                        _expressions.Emit(count)));
        }

        // bool 操作数写出来就是 <c>b ? 1 : 0</c>（按存储取 int / float 臂），本身能落到存储上：
        // <c>count = count + (ok ? 1 : 0)</c> 的源码是 <c>count += ok ? 1 : 0</c>（GameManager.GetInitializationProgress）。
        if (operation is "+" or "-" && !userStorage && _expressions.TryEmitBooleanAs(operand, TypeOf(target)) is { } flagged)
        {
            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(CompoundOperators[operation], _expressions.EmitStorage(target), flagged));
        }

        // 右操作数得能隐式落到存储类型上，否则 <c>x += y</c> 编译不过。字面量按存储类型重写
        // 就行（<c>1L</c> 写成 <c>1</c>），别的表达式必须本来就不比存储宽。
        var from = CSharpTypeRenderer.RenderName(TypeOf(operand));
        // 枚举存储上的按位运算（`filter &= ~UpdateFilter.Smart`）：常量按这个枚举写——C# 只给枚举定义了 E &amp; E，没有 E &amp; int。
        // 加减（`e += 1`）的另一侧是底层整数，不按枚举写（E + E 没有定义）。
        var retyped = operand is SemanticExpression.Constant constant
            ? (enumStorage is { } underlying && operation is "+" or "-"
                ? CSharpLiteralTyping.Retype(constant, underlying) ?? (CSharpTypeRenderer.RenderName(constant.Type) == CSharpTypeRenderer.RenderName(underlying) ? constant : null)
                : CSharpLiteralTyping.Retype(constant, TypeOf(target), operation is "&" or "|" or "^" ? _enums : null))
                // 用户值类型（ObscuredInt 一类）的 `x += c` 是经隐式转换到 int 算的：寄存器宽度带来的 `3L` 让结果成了 long，转不回存储（CS0266）。
                ?? (userStorage && SemanticConstants.TryInt64(constant, out var small) && small is >= int.MinValue and <= int.MaxValue
                    ? CSharpLiteralTyping.Retype(constant, new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence))
                    : null)
            : null;
        if (retyped is null
            && from != stored
            && !IsWidening(from, stored)
            && !(enumStorage is { } enumUnderlying && operation is "+" or "-"
                && (from == CSharpTypeRenderer.RenderName(enumUnderlying) || IsWidening(from, CSharpTypeRenderer.RenderName(enumUnderlying))))
            && !(userStorage && CSharpCoercion.IsNumericName(from)))
        {
            return null;
        }

        operand = retyped ?? operand;
        // `num += 12`：存储是 long，字面量按 int 写就行。
        if (stored == "long" && operand is SemanticExpression.Constant wide && CSharpLiteralTyping.InLongContext(wide) is { } plain)
        {
            operand = plain;
        }

        // 加一个负常数就是减它的绝对值：`last += -1` 是 `last--`，`x += -0.5f` 是 `x -= 0.5f`
        // （整数按模运算相同；IEEE 754 的减法就定义为加相反数，逐位相同）。绝对值写不出来的最小值不动。
        if (operation is "+" or "-" && operand is SemanticExpression.Constant signed && Magnitude(signed) is { } magnitude)
        {
            operation = operation == "+" ? "-" : "+";
            operand = magnitude;
        }

        var name = _expressions.EmitStorage(target);
        // 用户值类型的 <c>++</c> 必须有 op_Increment，那种由 TryEmitOperatorStep
        // 收。这里只写 <c>+=</c>，<c>t = (int)t + 1</c> 的源码是 <c>t += 1</c>。
        if (!userStorage && operation is "+" or "-" && IsOne(operand))
        {
            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.PostfixUnaryExpression(
                    operation == "+"
                        ? SyntaxKind.PostIncrementExpression
                        : SyntaxKind.PostDecrementExpression,
                    name));
        }

        return CompoundOperators.TryGetValue(operation, out var kind)
            ? SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(kind, name, _expressions.Emit(operand)))
            : null;
    }

    /// <summary>
    /// <c>n = ObscuredInt.op_Increment(n)</c> 写回 <c>n++</c>。自己定义了 <c>++</c> 的类型
    /// （Unity 项目里的反作弊包装类型都这样）在 IL 里就是读一次、调一次、写回去，源码里
    /// 只是一个 <c>n++</c>；而 C# 根本不允许显式调用运算符（CS0571）。
    ///
    /// 判定走 <see cref="CSharpOperators.Classify"/>，跟桩声明端同一个：它认这是个 <c>++</c>
    /// 运算符，桩里才会有 <c>operator ++</c> 接住这里写出来的 <c>n++</c>。
    /// </summary>
    private StatementSyntax? TryEmitOperatorStep(SemanticStatement.Assign assign)
    {
        // 用户定义的二元运算符写回左操作数（`vel = vel + dir * dt`）：C# 的 `x += y` 就是 `x = x + y`、x 只求值一次，选中的仍是这个重载。
        // 存储在右边只认引擎数学类型的 `+`（`x = y + x`，LLVM 交换过操作数）：`x = y * x` 不是 `x *= y`（四元数乘不可交换，换边也换了重载）。
        if (assign.Value is SemanticExpression.Call { Receiver: null, Arguments: [var left, var right] } pair
            && pair.Method is { } binaryMethod
            && CSharpOperators.Classify(binaryMethod, 2, hasReceiver: false, CSharpOperators.ParameterTypes(pair), pair.Type)
                is { Kind: CSharpOperators.Kind.Binary } binarySugar
            && binarySugar.Token switch
            {
                "+" => SyntaxKind.AddAssignmentExpression,
                "-" => SyntaxKind.SubtractAssignmentExpression,
                "*" => SyntaxKind.MultiplyAssignmentExpression,
                "/" => SyntaxKind.DivideAssignmentExpression,
                _ => SyntaxKind.None
            } is var compound and not SyntaxKind.None
            && (SameStorage(left, assign.Target)
                ? right
                : binarySugar.Token == "+"
                    && KnownPureCalls.IsPure(pair)
                    && SameStorage(right, assign.Target)
                    && LeavesStorageAlone(left, assign.Target)
                        ? left
                        : null) is { } added)
        {
            return SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(compound, _expressions.EmitStorage(assign.Target), _expressions.Emit(added)));
        }

        if (assign.Value is not SemanticExpression.Call { Receiver: null } call
            || call.Method is not { } method
            || call.Arguments.Length != 1
            || !SameStorage(call.Arguments[0], assign.Target))
        {
            return null;
        }

        if (CSharpOperators.Classify(
                method,
                1,
                hasReceiver: false,
                CSharpOperators.ParameterTypes(call),
                call.Type)
            is not { Kind: CSharpOperators.Kind.Unary } sugar)
        {
            return null;
        }

        var kind = sugar.Token switch
        {
            "++" => SyntaxKind.PostIncrementExpression,
            "--" => SyntaxKind.PostDecrementExpression,
            _ => SyntaxKind.None
        };
        return kind == SyntaxKind.None
            ? null
            : SyntaxFactory.ExpressionStatement(
                SyntaxFactory.PostfixUnaryExpression(kind, _expressions.EmitStorage(assign.Target)));
    }

    /// <summary>
    /// 字符串的读改写：<c>s = s + a + b</c> 是 <c>s += a + b</c>（拼接满足结合律，空串和 null 也一样）。
    /// </summary>
    private StatementSyntax? TryEmitStringAppend(SemanticStatement.Assign assign) =>
        CSharpExpressionEmitter.IsManagedString(TypeOf(assign.Target))
        && CSharpExpressionEmitter.ConcatOperands(assign.Value) is { } operands
        && SameStorage(operands[0], assign.Target)
        && _expressions.EmitAppended(operands.RemoveAt(0)) is { } appended
            ? SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(SyntaxKind.AddAssignmentExpression, _expressions.EmitStorage(assign.Target), appended))
            : null;

    /// <summary>
    /// 属性和索引器的读改写：<c>R.set_P(R.get_P() op Y)</c> 是 <c>R.P op= Y</c>（<c>transform.position += v * dt</c>、<c>list[i] -= d</c>、<c>gameObject.name += "x"</c>）。
    /// 取值器就是那处存储，判定和字段、局部同一条路（<see cref="TryEmitSelfUpdate"/>）。R 和下标得是求值两次也一样的：C# 的复合赋值只求值一次。
    /// </summary>
    private StatementSyntax? TryEmitAccessorUpdate(SemanticExpression.Call setter)
    {
        if (setter.Method is not { } method
            || !CSharpNames.IsSetter(method.Name)
            || setter.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        var value = setter.Arguments[^1];
        return AccessorRead(value, "get_" + method.Name["set_".Length..]) is { } read
            && read.Dispatch == setter.Dispatch
            && read.Arguments.Length == setter.Arguments.Length - 1
            && TypeKey.SameDefinition(read.Method!.Value.DeclaringType, method.DeclaringType)
            && SameInstance(read.Receiver, setter.Receiver)
            && SameIndices(read.Arguments, setter.Arguments.RemoveAt(setter.Arguments.Length - 1))
                ? TryEmitSelfUpdate(new SemanticStatement.Assign(read, value, setter.Evidence))
                : null;
    }

    /// <summary>值里对这个取值器的那次读：运算的操作数、转换的里面。不认更深的地方，那不是读改写。</summary>
    private static SemanticExpression.Call? AccessorRead(SemanticExpression value, string getter) =>
        value switch
        {
            SemanticExpression.Call { Method: { Name: var name } } read when name == getter => read,
            SemanticExpression.Binary binary => AccessorRead(binary.Left, getter) ?? AccessorRead(binary.Right, getter),
            SemanticExpression.Unary unary => AccessorRead(unary.Operand, getter),
            SemanticExpression.Call { Receiver: null, Arguments: var arguments } when !arguments.IsDefault =>
                arguments.Select(argument => AccessorRead(argument, getter)).FirstOrDefault(read => read is not null),
            _ => null
        };

    /// <summary>
    /// 换到存储前面求值（<c>x = y + x</c> 写成 <c>x += y</c>，读 x 提到 y 之前）看不出差别：局部没人改得到；别的存储要 y 不写任何东西。
    /// </summary>
    private static bool LeavesStorageAlone(SemanticExpression operand, SemanticExpression storage) =>
        storage is SemanticExpression.Local || IsQuiet(operand);

    private static bool IsQuiet(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field field => field.Receiver is null || IsQuiet(field.Receiver),
            SemanticExpression.ArrayElement element => IsQuiet(element.Array) && IsQuiet(element.Index) && (element.Second is null || IsQuiet(element.Second)),
            SemanticExpression.Binary binary => IsQuiet(binary.Left) && IsQuiet(binary.Right),
            SemanticExpression.Unary unary => IsQuiet(unary.Operand),
            SemanticExpression.Call call =>
                (KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || KnownPureCalls.IsReadOnly(call))
                && (call.Receiver is null || IsQuiet(call.Receiver))
                && (call.Arguments.IsDefault || call.Arguments.All(IsQuiet)),
            _ => false
        };

    /// <summary>
    /// 两个表达式指的是不是同一个存储位置。局部按编号认；字段要同名、同静态性，接收者也得
    /// 是同一个（<c>this.n</c> 与 <c>other.n</c> 不是一回事）。下标要同一数组、同一
    /// 下标，且两边都没有副作用（<c>f()[i]++</c> 会少调一次）。读一次再写回去的形状
    /// （<c>n = n + 1</c>）本来就是源码里的 <c>n++</c>，认得出来才写得回去。
    /// </summary>
    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && a.IsStatic == b.IsStatic
                && SameFieldReceiver(a, b),
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                IsPureReceiver(a.Array)
                && IsPureIndex(a.Index)
                && (a.Second is null || IsPureIndex(a.Second))
                && SameStorage(a.Array, b.Array)
                && SameStorage(a.Index, b.Index)
                && SameOptionalIndex(a.Second, b.Second),
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            (SemanticExpression.Call { Method: { } first } a, SemanticExpression.Call { Method: { } second } b) =>
                first.Name == second.Name
                && first.Name.StartsWith("get_", StringComparison.Ordinal)
                && TypeKey.SameDefinition(first.DeclaringType, second.DeclaringType)
                && SameInstance(a.Receiver, b.Receiver)
                && SameIndices(a.Arguments, b.Arguments),
            // 下标里的算术（`list[i + 1]`）。
            (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                a.Operator == b.Operator && SameStorage(a.Left, b.Left) && SameStorage(a.Right, b.Right),
            (SemanticExpression.Unary a, SemanticExpression.Unary b) =>
                a.Operator == b.Operator && SameStorage(a.Operand, b.Operand),
            _ => false
        };

    private static bool SameIndices(ImmutableArray<SemanticExpression> left, ImmutableArray<SemanticExpression> right) =>
        left.IsDefaultOrEmpty
            ? right.IsDefaultOrEmpty
            : !right.IsDefault
                && left.Length == right.Length
                && left.Zip(right).All(pair => IsPureIndex(pair.First) && SameStorage(pair.First, pair.Second));

    private static bool SameOptionalIndex(SemanticExpression? left, SemanticExpression? right) =>
        left is null && right is null
        || left is { } first && right is { } second && SameStorage(first, second);

    /// <summary>
    /// 实例字段的接收者在 IR 里经常不一致：load 一侧是隐式 <c>this</c>（null），
    /// store 一侧是 <c>Parameter(-1)</c>。源码都是同一个字段，<c>x += dt</c> 认不出来
    /// 就会留下 <c>x = x + dt</c>。静态字段没有实例接收者。
    /// </summary>
    private static bool SameFieldReceiver(
        SemanticExpression.Field left,
        SemanticExpression.Field right) =>
        left.IsStatic || SameInstance(left.Receiver, right.Receiver);

    private static bool SameInstance(SemanticExpression? left, SemanticExpression? right)
    {
        if (IsThisReceiver(left) && IsThisReceiver(right))
        {
            return left is null
                || right is null
                || IsPureReceiver(left);
        }

        return left is not null
            && right is not null
            && IsPureReceiver(left)
            && SameStorage(left, right);
    }

    private static bool IsThisReceiver(SemanticExpression? expression) =>
        expression is null
        || expression is SemanticExpression.Parameter { Name: "this" }
        || expression is SemanticExpression.Parameter { Index: < 0 }
        || expression is SemanticExpression.Local { PreferredName: "this" };

    /// <summary>接收者本身不能带副作用：<c>f().n = f().n + 1</c> 收成 <c>++</c> 会少调一次。只读的引擎取值（<c>this.transform</c>）读几次都一样。</summary>
    private static bool IsPureReceiver(SemanticExpression receiver) =>
        receiver switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { Receiver: var owner } => owner is null || IsPureReceiver(owner),
            SemanticExpression.ArrayElement element =>
                IsPureReceiver(element.Array) && IsPureIndex(element.Index) && (element.Second is null || IsPureIndex(element.Second)),
            SemanticExpression.Call { Receiver: var owner, Arguments.Length: 0 } call when KnownPureCalls.IsReadOnly(call) =>
                owner is null || IsPureReceiver(owner),
            _ => false
        };

    private static bool IsPureIndex(SemanticExpression index) =>
        index switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field => IsPureReceiver(index),
            SemanticExpression.Binary binary => IsPureIndex(binary.Left) && IsPureIndex(binary.Right),
            SemanticExpression.Unary unary => IsPureIndex(unary.Operand),
            _ => false
        };

    private static bool IsOne(SemanticExpression expression) =>
        PeelIntegerConversion(expression) is SemanticExpression.Constant { Value: { } value }
        && SemanticConstants.TryInt64(value, out var bits)
        && bits == 1;

    /// <summary>负常数的绝对值（装箱种类不变）；不是负数，或绝对值在有符号的这个宽度里写不出来（int.MinValue）时为 null。</summary>
    private static SemanticExpression.Constant? Magnitude(SemanticExpression.Constant constant) =>
        constant.Value switch
        {
            float single when single < 0 => constant with { Value = -single },
            double wide when wide < 0 => constant with { Value = -wide },
            sbyte or short or int or long or byte or ushort or uint or ulong
                when constant.Type is TypeConstraint.Integer { Width: > 1 and var width, Signedness: not Signedness.Unsigned, IsCharacter: false }
                    && SemanticConstants.TryInt64(constant, out var bits)
                    && bits < 0
                    && bits > (width >= 64 ? long.MinValue : -(1L << (width - 1))) =>
                constant with { Value = Convert.ChangeType(-bits, constant.Value.GetType(), System.Globalization.CultureInfo.InvariantCulture) },
            _ => null
        };

    /// <summary>
    /// 机器层的浮点四则是 <c>+f</c>/<c>*f</c>（ARM64 <c>fadd</c>/<c>fmul</c>，
    /// il2cpp 2020–6000 都这样）。C# 里仍是 <c>+</c>/<c>*</c>，复合赋值必须认这套操作码，
    /// 否则会留下 <c>x = x + dt</c>。
    /// </summary>
    private static string CompoundOperator(string operation) => operation switch
    {
        "+" or "+f" or "fadd" or "add" => "+",
        "-" or "-f" or "fsub" or "sub" => "-",
        "*" or "*f" or "fmul" or "mul" => "*",
        "/" or "/f" or "fdiv" or "div" => "/",
        _ => operation
    };

    /// <summary>
    /// 复合赋值自带回写到存储类型。包在加法外面、结果又正是存储类型的
    /// <c>float_convert</c> 与整数宽度转换一样，不是另一次计算。
    /// 不剥结果类型和存储不同的转换，否则 <c>int x = (float)(x + 1)</c> 会收成 <c>x++</c>。
    /// </summary>
    private static SemanticExpression PeelForSelfUpdate(SemanticExpression expression, string stored)
    {
        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var wrapped]
            } call
            && call.Method is null or { Name: "op_Implicit" }
            && CSharpTypeRenderer.RenderName(expression.Type) == stored)
        {
            return PeelForSelfUpdate(wrapped, stored);
        }

        var peeled = PeelIntegerConversion(expression);
        if (peeled is SemanticExpression.Unary
            {
                Operator: "float_convert" or "cast",
                Type: var type
            } unary
            && CSharpTypeRenderer.RenderName(type) == stored)
        {
            return PeelForSelfUpdate(unary.Operand, stored);
        }

        return peeled;
    }

    /// <summary>
    /// 自己定义了到数值的隐式转换的值类型。System / UnityEngine 里的
    /// <c>Decimal</c>、<c>Vector3</c> 有自己的运算符，不走这条。
    /// 枚举不是：它没有从整数来的隐式转换（只有字面量 0），<c>filter &amp;= 4294967287L</c> 编不过（CS0019，Cinemachine CinemachineCore）。
    /// </summary>
    /// <summary>枚举存储的底层整数类型（int、byte…）；不是枚举、或不知道底层类型时为 null。</summary>
    private TypeConstraint.Integer? EnumUnderlying(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Enum enumeration => enumeration.Underlying,
            TypeConstraint.ManagedValue { Type: var key } when _enums?.IsEnum(key) == true && _enums.Underlying(key) is { } underlying =>
                new TypeConstraint.Integer(underlying.Width, underlying.Signed ? Signedness.Signed : Signedness.Unsigned, type.Evidence),
            _ => null
        };

    private bool IsUserValueStorage(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { } key }
        && key.Namespace is not "System" and not "UnityEngine"
        && _enums?.IsEnum(key) != true
        && !CSharpCoercion.IsNumericName(CSharpTypeRenderer.RenderName(type));

    /// <summary>
    /// 寄存器宽度转换不是另一次计算。步进常是 <c>i = (long)(i + 1)</c>，剥掉才能认出
    /// <c>i++</c>。绝不剥离浮点→整数截断、窄化截断（如 <c>(byte)y</c>）或改符号性的转换。
    /// </summary>
    private static SemanticExpression PeelIntegerConversion(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast" or "truncate"
            } unary)
        {
            // 绝不剥离浮点到整数的截断转换（`int x = (int)d`）
            if (unary.Operand.Type is TypeConstraint.Float)
            {
                return expression;
            }

            // 绝不剥离比操作数更窄的截断（`(byte)y` / `(short)y`）或从有符号改为无符号的强转（`(uint)x >> 1`）
            if (unary.Type is TypeConstraint.Integer targetInt
                && unary.Operand.Type is TypeConstraint.Integer sourceInt)
            {
                if (targetInt.Width < sourceInt.Width
                    && unary.Operator is "truncate" or "cast" or "int_convert" or "uint_convert"
                    && !(targetInt.Width == 32 && sourceInt.Width == 64 && unary.Operand is SemanticExpression.Binary))
                {
                    return expression;
                }

                // 绝不剥离改变符号性的强转（Signed -> Unsigned 或 Unsigned -> Signed，如 `(uint)((int)u >> 1)` 会把算术右移错变成逻辑右移！）
                if (targetInt.Signedness != sourceInt.Signedness
                    && targetInt.Signedness != Signedness.Unknown
                    && sourceInt.Signedness != Signedness.Unknown
                    && targetInt.Width >= 32)
                {
                    return expression;
                }
            }

            return PeelIntegerConversion(unary.Operand);
        }

        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } && expression.Type is TypeConstraint.Integer
                or TypeConstraint.Unknown
                or TypeConstraint.Conflict)
        {
            return PeelIntegerConversion(converted);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "abi.return_cast",
                Arguments: [var inner]
            })
        {
            return PeelIntegerConversion(inner);
        }

        return expression;
    }

    private static SemanticExpression PeelWideningIntegerConversion(SemanticExpression expression, string stored)
    {
        if (expression is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast",
                Type: TypeConstraint.Integer outer,
                Operand: { Type: TypeConstraint.Integer inner } operand
            }
            && outer.Width >= inner.Width
            && !(outer.Signedness == Signedness.Unsigned && inner.Signedness == Signedness.Signed && outer.Width >= 32)
            && CSharpTypeRenderer.RenderName(outer) == stored)
        {
            return PeelWideningIntegerConversion(operand, stored);
        }

        return expression;
    }

    private static readonly Dictionary<string, SyntaxKind> CompoundOperators = new()
    {
        ["+"] = SyntaxKind.AddAssignmentExpression,
        ["-"] = SyntaxKind.SubtractAssignmentExpression,
        ["*"] = SyntaxKind.MultiplyAssignmentExpression,
        ["/"] = SyntaxKind.DivideAssignmentExpression,
        ["%"] = SyntaxKind.ModuloAssignmentExpression,
        ["&"] = SyntaxKind.AndAssignmentExpression,
        ["|"] = SyntaxKind.OrAssignmentExpression,
        ["^"] = SyntaxKind.ExclusiveOrAssignmentExpression,
        ["<<"] = SyntaxKind.LeftShiftAssignmentExpression,
        [">>"] = SyntaxKind.RightShiftAssignmentExpression
    };

    /// <summary>
    /// 复合运算符自带一次到左侧类型的隐式回转，所以右操作数比结果窄没问题；反过来不行。
    /// </summary>
    private static bool IsWidening(string from, string to) =>
        (to, from) is ("long", "int" or "short" or "sbyte" or "byte" or "ushort" or "char")
            or ("ulong", "uint" or "ushort" or "byte" or "char")
            or ("int", "short" or "sbyte" or "byte" or "ushort" or "char")
            or ("uint", "ushort" or "byte" or "char")
            or ("double", "float" or "int" or "long" or "uint" or "ulong")
            or ("float", "int" or "long" or "uint" or "ulong");

    /// <summary>赋值两端定型不同时补一个显式转换，规则与实参对形参的一致。</summary>
    /// <summary>引用类型的目标：字符串、数组，或 metadata 说不是值类型的类型（类型形参 T 可能是值类型，不算）。</summary>
    /// <summary>
    /// 零值接到引用上写 null：metadata 确认是类（或 string / object / 数组）；或者零值本身是寄存器里的数值零
    /// （il2cpp 的引用就是一枚指针，0 指针即 null），而 metadata 没说那是值类型。
    /// </summary>
    private static bool IsNullReference(SemanticExpression.RuntimeIntrinsic zero, TypeConstraint target) =>
        IsKnownReference(target)
        || target is TypeConstraint.ManagedReference { Type: { Assembly: { Length: > 0 } } key }
            && zero.Type is TypeConstraint.Integer or TypeConstraint.Float
            && CSharpCoercion.IsValueType?.Invoke(key) != true;

    private static bool IsKnownReference(TypeConstraint target) =>
        target is TypeConstraint.ManagedReference { Type: { Assembly: { Length: > 0 } } key }
        && (key is { Namespace: "System", Name: "String" or "Object" }
            || key.Name.EndsWith("[]", StringComparison.Ordinal)
            || CSharpCoercion.IsValueType?.Invoke(key) == false);

    /// <summary>
    /// <c>yield return v</c> 写的是 <c>&lt;&gt;2__current</c>，按迭代器的元素类型写：非泛型 IEnumerator / IEnumerable 是 object——
    /// 寄存器里的整数 0 接上去是 null（Unity 协程的 <c>yield return null;</c> 是 <c>str xzr</c>，常数传播把循环外存着 0 的寄存器代进来之后
    /// 写成了 <c>yield return 0L;</c>）；装箱的 0 走 value_box，不会是裸常数。泛型迭代器的元素类型是类型实参，只在它确定是引用类型
    /// （string / object）时转换，值类型实参的 0 就是 0。
    /// 元素类型是类型形参（<c>IEnumerator&lt;T&gt;</c>）时同样按元素类型写：共享体按引用实例化编出来，<c>yield return default(T);</c> 在机器码里
    /// 就是往 <c>&lt;&gt;2__current</c> 写零，这颗零不带 T；T 可能是值类型，C# 里只能写 <c>default(T)</c>（CS0403），写在赋值、返回位上的零本来就是这么写的。
    /// </summary>
    private ExpressionSyntax YieldedValue(SemanticExpression yielded) =>
        YieldElementType() is { } element ? Coerce(yielded, element) : _expressions.Emit(yielded);

    private TypeConstraint? YieldElementType()
    {
        if (_returnType is not TypeConstraint.ManagedReference { Type: { } type } iterator)
        {
            return null;
        }

        if (type is { Namespace: "System.Collections", Name: "IEnumerator" or "IEnumerable", IsConstructed: false })
        {
            return new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), iterator.Evidence);
        }

        return type is
            {
                Namespace: "System.Collections.Generic",
                Name: "IEnumerator`1" or "IEnumerable`1" or "IEnumerator" or "IEnumerable"
                    or "IAsyncEnumerator`1" or "IAsyncEnumerable`1" or "IAsyncEnumerator" or "IAsyncEnumerable"
            }
            && type.Arguments is [{ } argument]
            && (!s_rawTypeParameterElement || !CSharpCoercion.IsUnboundTypeParameter(argument))
                ? ConstraintOfTypeKey(argument, iterator.Evidence)
                : null;
    }

    private static TypeConstraint? ConstraintOfTypeKey(TypeKey key, EvidenceSet evidence)
    {
        if (key.Namespace == "System")
        {
            switch (key.Name)
            {
                case "Boolean": return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
                case "SByte": return new TypeConstraint.Integer(8, Signedness.Signed, evidence);
                case "Byte": return new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
                case "Int16": return new TypeConstraint.Integer(16, Signedness.Signed, evidence);
                case "UInt16": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence);
                case "Char": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true);
                case "Int32": return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                case "UInt32": return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
                case "Int64": return new TypeConstraint.Integer(64, Signedness.Signed, evidence);
                case "UInt64": return new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
                case "Single": return new TypeConstraint.Float(32, evidence);
                case "Double": return new TypeConstraint.Float(64, evidence);
                case "String" or "Object": return new TypeConstraint.ManagedReference(key, evidence);
            }
        }

        if (CSharpCoercion.IsUnboundTypeParameter(key) || ManagedArrayType.IsArray(key))
        {
            return new TypeConstraint.ManagedReference(key, evidence);
        }

        return CSharpCoercion.IsValueType?.Invoke(key) switch
        {
            true => new TypeConstraint.ManagedValue(key, evidence),
            false => new TypeConstraint.ManagedReference(key, evidence),
            null => null
        };
    }

    /// <summary>IL2CPP_NO_YIELD_TYPE_PARAMETER_ELEMENT=1：元素类型是类型形参的迭代器，yield 出去的值不按元素类型写（对照用）。</summary>
    private static readonly bool s_rawTypeParameterElement = Environment.GetEnvironmentVariable("IL2CPP_NO_YIELD_TYPE_PARAMETER_ELEMENT") == "1";

    private ExpressionSyntax Coerce(SemanticExpression value, TypeConstraint target) =>
        CSharpLiteralSuffix.PlainFor(CoerceWritten(value, target), CSharpTypeRenderer.RenderName(target));

    private ExpressionSyntax CoerceWritten(SemanticExpression value, TypeConstraint target)
    {
        // 单字段值类型的那个字段接到要这个值类型的位置上：就是那颗值本身（见 WholeOfSoleField）。
        value = _expressions.WholeOfSoleField(value, target);

        // 返回位上的 abi.return_cast 只是「转成返回类型」的标记，里面是字面量时同样直接按目标类型写：
        // float 方法里 `movi d0, #0; ret` 返回的 0 在寄存器里是 64 位整数，包着写就成了 `return 0L;`。
        // 零值占位（Default）也一样：返回拆分把汇合局部的清零初值沉进各臂之后，按返回类型写（引用是 null）。
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var literal]
            }
            && literal is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
        {
            value = literal;
        }

        // 显式装箱（两寄存器的值类型装进 object：语义层标明它不是首寄存器那一半）写进 object 的去处：C# 本来就隐式装箱，不写 `(object)`
        // （TinyJson ParseValue 的 `return result;`，result 是 decimal）。
        if (value is SemanticExpression.Unary { Operator: "box", Operand: { Type: TypeConstraint.ManagedValue } boxedValue }
            && CSharpTypeRenderer.RenderName(target) == "object")
        {
            return _expressions.Emit(boxedValue);
        }

        value = _expressions.NarrowModular(value, target) ?? value;
        value = _expressions.AsClosedInstance(value, target) ?? value;

        // 零值（定值分析补的初值、.locals init 的清零）按被赋的一侧定型：局部定成 int、占位还带着汇合前的 object，
        // 写出来就是 `int num = (int)(default(object));`。零值在任何类型下都是全零位，按目标写不改值：
        // metadata 确认是引用类型的写 null，寄存器里的整数零接到引用上也是空指针（写 null）；数值 / bool 写零字面量，
        // 结构体、类型形参、查不到的写 default(T)。零值自己是 T、目标是别的引用时是装箱，不按目标写（见 BoxesTypeParameterZero）。
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "Default" } zero
            && target is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            && !CSharpCoercion.BoxesTypeParameterZero(zero.Type, target)
            && !CSharpCoercion.BoxesValueTypeZero(zero.Type, target))
        {
            return IsNullReference(zero, target)
                ? SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)
                : _expressions.Emit(zero with { Type = target });
        }

        // 常量选择树（单层/嵌套 ssa.select / cselect）与稠密查表（const.lookup）接到枚举上：
        // 逐臂按枚举写，写成 `c ? E.inactive : E.ready` 或枚举 switch 表达式，不写裸整型。
        if (_expressions.RetypeEnumTree(value, target) is { } retypedEnum)
        {
            return _expressions.Emit(retypedEnum);
        }

        // 字面量不必转换，直接按目标类型写出来：<c>(float)(0)</c> 是 <c>0f</c>，
        // <c>(int)(1L)</c> 是 <c>1</c>。
        if (value is SemanticExpression.Constant constant)
        {
            if (IsFloatTarget(target)
                && constant.Value is not float and not double
                && constant.Value is not null
                && ConstantPoolFolding.TryIntegerBitsForEmit(constant.Value) is { } bits
                && ConstantPoolFolding.TryNiceFloat(bits) is { } nice)
            {
                return _expressions.Emit(
                    new SemanticExpression.Constant(
                        nice,
                        target is TypeConstraint.Float ? target : new TypeConstraint.Float(32, constant.Evidence),
                        constant.Evidence));
            }

            // 零常量接到结构体（非枚举、非 Nullable、非基元）上：全零位就是 default(T)，不是 null（JSONNode 的 TimeSpan 返回
            // `return abi.return_cast(0)`）。Nullable 的全零是 HasValue = false，照旧写 null。
            // 约束种类不可靠：out string、Action<bool> 这类引用类型也会停在 ManagedValue 上，metadata 说是引用类型就仍是 null。
            if (target is TypeConstraint.ManagedValue { Type: var structure }
                && CSharpCoercion.IsValueType?.Invoke(structure) != false
                && _enums?.IsEnum(structure) != true
                && !CSharpTypeRenderer.IsNullable(structure)
                && !(structure is { Namespace: "System" } && structure.Arguments.IsEmpty
                    && structure.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
                        or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Single" or "Double")
                && SemanticConstants.TryInt64(constant, out var structBits)
                && structBits == 0)
            {
                return _expressions.Emit(new SemanticExpression.RuntimeIntrinsic("Default", [], target, constant.Evidence));
            }

            if (CSharpLiteralTyping.Retype(constant, target, _enums) is { } typed)
            {
                return _expressions.Emit(CSharpLiteralTyping.InLongContext(typed) ?? typed);
            }

            // 放不进更窄整数目标的字面量：w 寄存器 / N 字节存储只留低位（int 返回的 `mov x0, #0xffffffff` 就是 -1），
            // 写成 `(int)4294967295L` 编不过（CS0221）。
            if (CSharpExpressionEmitter.LowBitsLiteral(constant, target) is { } low)
            {
                return _expressions.Emit(low);
            }

            // 赋给 long 的字面量：`long num = 0;`，不写 `0L`。
            if (CSharpTypeRenderer.RenderName(target) == "long"
                && CSharpLiteralTyping.InLongContext(constant) is { } plain)
            {
                return _expressions.Emit(plain);
            }
        }

        // 赋值 / 返回位上，C# 会走用户 op_Implicit（再接标准数值提升）。
        // 实参位仍由表达式发射器写成显式转换，避免 WriteLine(object)
        // 一类重载把包装类型装箱。
        if (TryPeelAssignmentImplicit(value, target) is { } peeled)
        {
            return _expressions.Emit(peeled);
        }

        // bool / 比较式接到数值 / 枚举上：c ? 1 : 0 / c ? E.B : E.A，不写 (T)(c ? 1 : 0)，
        // 且必须在 ConvertsImplicitly 之前处理：即使比较式 IR 类型已被标成目标枚举，C# 发射出的仍是 bool 比较式（否则 CS0029）。
        if (_expressions.TryEmitBooleanAs(value, target) is { } chosen)
        {
            return chosen;
        }

        // 赋值 / 返回位目标标量类型已明确时，把内层未定型 bit_cast 直接按目标类型位重解释（BitConverter / 恒等），
        // 避免落成 `(double)Il2CppIntrinsics.Unary<object>("bit_cast", …)`。
        if (_expressions.TryEmitBitCastForTarget(value, target) is { } bitCast)
        {
            return bitCast;
        }

        // op_Implicit 被内联掉、只剩类型不同的值（`uv2 = color` 的 Color 接到 Vector4 上）：赋值 / 返回位上 C# 自己转，不补强转。
        if (_expressions.ConvertsImplicitly(value, target))
        {
            return _expressions.Emit(value);
        }

        return _expressions.TryNarrowedBinary(value, target) ?? CSharpCoercion.Apply(_expressions.Emit(value), TypeOf(value), target);
    }

    /// <summary>
    /// 剥掉接到目标类型时 C# 本来就会做的隐式转换。只剥一层用户
    /// <c>op_Implicit</c>：标准转换可以叠，用户转换在 C# 里最多一次。
    /// 不剥 <c>op_Explicit</c>。
    /// </summary>
    private SemanticExpression? TryPeelAssignmentImplicit(
        SemanticExpression value,
        TypeConstraint target)
    {
        if (_expressions.TryPeelLosslessEnumRoundTrip(value, target) is { } enumValue)
        {
            return enumValue;
        }

        var current = value;
        var changed = false;
        // 被剥的这一层自己也得是隐式（保值）转换：`zero_extend((uint)x)` 接到 long 上，外层的零扩展可以交给 C# 的 uint→long，
        // 里层 int→uint 换了值（负数零扩展成大正数），剥掉就成了 `long v = x`（符号扩展），静默改了值。
        // 加宽同理：C# 按 inner 写出来的有无符号决定符号 / 零扩展，与机器的扩展方式不一致时（`uxtw` 一个 int）剥成按另一种有无符号读的 inner（`(uint)x`）就停。
        while (current is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert" or "cast"
                    or "sign_extend" or "zero_extend",
                Operand: { } inner
            } conversion
            && (AcceptsImplicitly(TypeOf(inner), target) && AcceptsImplicitly(TypeOf(inner), TypeOf(conversion))
                || IsUserImplicit(inner, target, out _)))
        {
            changed = true;
            if (conversion.Operator is "sign_extend" or "zero_extend"
                && _expressions.ExtensionOperand(conversion) is var extended
                && !ReferenceEquals(extended, inner))
            {
                current = extended;
                break;
            }

            current = inner;
        }

        if (IsUserImplicit(current, target, out var converted))
        {
            current = converted;
            changed = true;
        }

        return changed ? current : null;
    }

    private bool IsUserImplicit(
        SemanticExpression expression,
        TypeConstraint target,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } call
            || call.Method is { Name: not "op_Implicit" }
            || !AcceptsImplicitly(TypeOf(expression), target)
            || !_expressions.CanPeelImplicitConversion(call, converted))
        {
            return false;
        }

        // 运算符吃的是数值、交进去的是比较结果（cset 出来的 0/1）：交给运算符的是 `c ? 1 : 0`，直接写 bool 就成了 bool 接到 ObscuredInt 上（CS0029）。
        operand = CSharpExpressionEmitter.AsOperatorOperand(converted, call, _enums);
        return true;
    }

    private bool AcceptsImplicitly(TypeConstraint source, TypeConstraint target)
    {
        var from = CSharpTypeRenderer.RenderName(source);
        var to = CSharpTypeRenderer.RenderName(target);
        return from == to
            || CSharpCoercion.IsNumericName(from)
                && CSharpCoercion.IsNumericName(to)
                && CSharpCoercion.IsImplicitNumeric(from, to);
    }

    private static bool IsFloatTarget(TypeConstraint target) =>
        target is TypeConstraint.Float
            or TypeConstraint.ManagedValue { Type.Name: "Single" }
            || CSharpTypeRenderer.RenderName(target) is "float" or "Single" or "double";

    private static bool IsNumericName(string name) => CSharpCoercion.IsNumericName(name);

    private StatementSyntax EmitValueExpression(SemanticExpression value)
    {
        if (TryEmitVoidSelect(value) is { } selected)
        {
            return selected;
        }

        if (value is SemanticExpression.Call throwHelperCall
            && TryEmitThrowHelper(throwHelperCall) is { } thrownStatement)
        {
            return thrownStatement;
        }

        if (value is SemanticExpression.Call setter && TryEmitAccessorUpdate(setter) is { } update)
        {
            return update;
        }

        var expression = _expressions.Emit(value);

        // 调用本身就是一条合法的语句，返回值不要就直接不接。`_ =` 只有在表达式不能单独
        // 成句时才必要（比如一次纯粹的读），那种情况留着弃元占位。
        return CSharpTypeRenderer.RenderName(value.Type) == "void"
            || expression is InvocationExpressionSyntax
                or ObjectCreationExpressionSyntax
                or AwaitExpressionSyntax
                or AssignmentExpressionSyntax
            ? SyntaxFactory.ExpressionStatement(expression)
            : SyntaxFactory.ExpressionStatement(
                SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    SyntaxFactory.IdentifierName("_"),
                    expression));
    }

    /// <summary>
    /// BCL 内部辅助类 <c>System.ThrowHelper.Throw*()</c> 在源码里被内联的 <c>Span&lt;T&gt;</c> / 集合方法调用，
    /// 外部程序集不可访问（CS0103）。直接降为对应的公开 <c>throw new System.*Exception()</c> 语句。
    /// </summary>
    private static StatementSyntax? TryEmitThrowHelper(SemanticExpression.Call call)
    {
        if (call.Receiver is not null
            || call.Method is not { DeclaringType: { Namespace: "System", Name: "ThrowHelper" }, Name: var name }
            || !name.StartsWith("Throw", StringComparison.Ordinal))
        {
            return null;
        }

        var exceptionType = name switch
        {
            "ThrowArgumentOutOfRangeException" => "System.ArgumentOutOfRangeException",
            "ThrowArgumentNullException" => "System.ArgumentNullException",
            "ThrowArgumentException" or "ThrowInvalidTypeWithPointersNotSupported" => "System.ArgumentException",
            "ThrowIndexOutOfRangeException" => "System.IndexOutOfRangeException",
            "ThrowInvalidOperationException" => "System.InvalidOperationException",
            "ThrowNotSupportedException" => "System.NotSupportedException",
            "ThrowKeyNotFoundException" => "System.Collections.Generic.KeyNotFoundException",
            "ThrowFormatException" => "System.FormatException",
            "ThrowOverflowException" => "System.OverflowException",
            "ThrowUnauthorizedAccessException" => "System.UnauthorizedAccessException",
            _ => "System.Exception"
        };

        return SyntaxFactory.ThrowStatement(
            SyntaxFactory.ObjectCreationExpression(SyntaxFactory.ParseTypeName(exceptionType))
                .WithArgumentList(SyntaxFactory.ArgumentList()));
    }

    /// <summary>
    /// 条件位置要的是 <c>bool</c>。il2cpp 把布尔值放在整数寄存器里，条件常常一路停在
    /// <c>long</c> 上，直接写进 <c>if</c> / <c>while</c> 就是一条「不能隐式转 bool」。
    /// 交给转换那一层补 <c>!= 0</c>；本来就是 bool 时它什么都不做。
    /// </summary>
    /// <summary>
    /// 两个 void 调用的 <c>ssa.select</c> 不是合法的三元表达式。
    /// 它来自 <c>csel</c> 选虚表槽再 <c>blr</c>，源码是 if/else。
    /// </summary>
    private StatementSyntax? TryEmitVoidSelect(SemanticExpression value)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            || whenTrue is not SemanticExpression.Call { Type: var armType }
            || whenFalse is not SemanticExpression.Call
            || CSharpTypeRenderer.RenderName(value.Type) != "void" && CSharpTypeRenderer.RenderName(armType) != "void")
        {
            return null;
        }

        // csel 按条件码的哪一面选只是寄存器分配的结果。
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var positive })
        {
            (condition, whenTrue, whenFalse) = (positive, whenFalse, whenTrue);
        }

        return SyntaxFactory.IfStatement(
            EmitCondition(condition),
            SyntaxFactory.Block(SyntaxFactory.ExpressionStatement(_expressions.Emit(whenTrue))),
            SyntaxFactory.ElseClause(
                SyntaxFactory.Block(SyntaxFactory.ExpressionStatement(_expressions.Emit(whenFalse)))));
    }

    private ExpressionSyntax EmitCondition(SemanticExpression condition)
    {
        var emitted = _expressions.Emit(condition);

        // 发射出来已经是布尔式子的就别再补。`1 & ~flag` 的语义类型还停在 64 位整数上，可它
        // 已经化简成了 `!flag`；照类型再转一次就成了 `(!flag) != 0`。这一步只能看语法，
        // 语义类型在这里是过时的。
        return IsBooleanSyntax(emitted)
            ? emitted
            : CSharpCoercion.Apply(
                emitted,
                TypeOf(condition),
                new TypeConstraint.Integer(1, Signedness.Unsigned, condition.Evidence));
    }

    /// <summary>写出来就已经是 <c>bool</c> 的式子。</summary>
    private static bool IsBooleanSyntax(ExpressionSyntax expression) => expression switch
    {
        ParenthesizedExpressionSyntax parenthesized =>
            IsBooleanSyntax(parenthesized.Expression),
        PrefixUnaryExpressionSyntax unary =>
            unary.Kind() == SyntaxKind.LogicalNotExpression,
        BinaryExpressionSyntax binary => binary.Kind() is SyntaxKind.EqualsExpression
            or SyntaxKind.NotEqualsExpression
            or SyntaxKind.LessThanExpression
            or SyntaxKind.GreaterThanExpression
            or SyntaxKind.LessThanOrEqualExpression
            or SyntaxKind.GreaterThanOrEqualExpression
            or SyntaxKind.LogicalAndExpression
            or SyntaxKind.LogicalOrExpression,
        LiteralExpressionSyntax literal => literal.Kind() is SyntaxKind.TrueLiteralExpression
            or SyntaxKind.FalseLiteralExpression,
        IsPatternExpressionSyntax => true,
        _ => false
    };

    private IEnumerable<StatementSyntax> EmitIfStatements(StructuredStatement.If conditional)
    {
        // 两支都在：归约器照 CFG 摆，then 是跳转目标，条件是跳转的条件。clang 把源码的 then 排在落空路径上，
        // 所以跳转条件是源码条件取反、跳转目标是源码的 else：对调才回到源码的写法。
        // else 臂是 else-if 链的一环（then 臂不是单个 if，或链比 then 臂深）：对调会把链挤进 then，一层层嵌下去，不对调。
        if (conditional.Else is { } otherwise
            && !StructuredElseIfChainPass.KeepsChainInElse(conditional.Then, otherwise)
            && _expressions.InvertHere(conditional.Condition) is { } positive)
        {
            conditional = conditional with
            {
                Condition = positive,
                Then = otherwise,
                Else = conditional.Then
            };
        }

        if (TryNullCheckedReturn(conditional) is { } thenBody)
        {
            yield return SyntaxFactory.IfStatement(
                EmitCondition(conditional.Condition),
                thenBody);
            yield break;
        }

        var thenAbi = IsAbiOnly(conditional.Then);
        var elseAbi = conditional.Else is null || IsAbiOnly(conditional.Else);
        if (thenAbi && elseAbi)
        {
            // 查找失败边上只剩 caller-saved / 未绑定 live-in。源码没有这个空 if。
            // 真正空的 then（测试里用来看条件）不含 ABI 占位，会走下面照常发射。
            if (HasObservableEffect(conditional.Condition))
            {
                var emittedCond = EmitCondition(conditional.Condition);
                yield return IsValidExpressionStatement(emittedCond)
                    ? SyntaxFactory.ExpressionStatement(emittedCond)
                    : UnwrapEffectStatement(conditional.Condition, emittedCond);
            }

            yield break;
        }

        if (thenAbi && conditional.Else is { } work)
        {
            conditional = conditional with
            {
                Condition = _expressions.InvertHere(conditional.Condition)
                    ?? new SemanticExpression.Unary(
                        "!",
                        conditional.Condition,
                        conditional.Condition.Type,
                        conditional.Evidence),
                Then = work,
                Else = null
            };
        }
        else if (!thenAbi && conditional.Else is { } leftover && IsAbiOnly(leftover))
        {
            conditional = conditional with { Else = null };
        }

        if (TryEmitNullConditionalCall(conditional) is { } guarded)
        {
            yield return guarded;
            yield break;
        }

        yield return EmitIf(conditional);
    }

    /// <summary><c>if (x != null) { x.M(a); }</c> 就是 <c>x?.M(a);</c>。</summary>
    private StatementSyntax? TryEmitNullConditionalCall(StructuredStatement.If conditional)
    {
        if (conditional is not
            {
                Else: null,
                Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call } }]
            }
            || CSharpNullConditional.NullTest(conditional.Condition, TypeOf) is not ({ } tested, true))
        {
            return null;
        }

        // ECMA-334 §12.8.8：`box?.structField.Mutate()` 会对值类型字段产生防御性拷贝，静默丢失结构体修改！
        if (TraversesValueTypeReceiver(call.Receiver, tested))
        {
            return null;
        }

        var localsSnapshot = _expressions.SnapshotDeclaredLocals();
        var emittedCall = _expressions.Emit(call);
        // 仅允许本身能作合法语句的调用/赋值改写为 `x?.M()`，绝不发射 `x?.Prop;`（CS0201）。
        if (emittedCall is not (InvocationExpressionSyntax or AssignmentExpressionSyntax))
        {
            _expressions.RestoreDeclaredLocals(localsSnapshot);
            return null;
        }

        var testedSyntax = tested is SemanticExpression.Local testedLocal
            && _expressions.LocalAliases.TryGetValue(testedLocal.Id, out var aliasedReceiver)
            ? aliasedReceiver
            : _expressions.Emit(tested);
        if (CSharpNullConditional.Bind(testedSyntax, emittedCall) is { } access)
        {
            return SyntaxFactory.ExpressionStatement(access);
        }

        _expressions.RestoreDeclaredLocals(localsSnapshot);
        return null;
    }

    private bool TraversesValueTypeReceiver(SemanticExpression? receiver, SemanticExpression tested)
    {
        var current = receiver;
        while (current is not null && !StructuralEquality.Equal(current, tested))
        {
            var type = TypeOf(current);
            if (type is TypeConstraint.ManagedValue
                || type is TypeConstraint.ManagedReference { Type: { } key } && CSharpCoercion.IsValueType?.Invoke(key) == true)
            {
                return true;
            }

            current = current switch
            {
                SemanticExpression.Field { Receiver: { } next } => next,
                SemanticExpression.Call { Receiver: { } next } => next,
                SemanticExpression.ArrayElement { Array: var next } => next,
                SemanticExpression.Unary { Operand: var next } => next,
                _ => null
            };
        }

        return false;
    }

    private static bool IsValidExpressionStatement(ExpressionSyntax expr) =>
        expr is InvocationExpressionSyntax
            or ObjectCreationExpressionSyntax
            or AssignmentExpressionSyntax
            or PostfixUnaryExpressionSyntax
            or PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.PreIncrementExpression or (int)SyntaxKind.PreDecrementExpression }
            or AwaitExpressionSyntax
            or ConditionalAccessExpressionSyntax { WhenNotNull: InvocationExpressionSyntax or AssignmentExpressionSyntax or MemberBindingExpressionSyntax };

    private StatementSyntax UnwrapEffectStatement(SemanticExpression condition, ExpressionSyntax emittedCond)
    {
        var unwrapped = condition;
        while (unwrapped is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            unwrapped = inner;
        }

        if (unwrapped is SemanticExpression.Binary { Operator: "==" or "!=" } bin)
        {
            if (bin.Right is SemanticExpression.Constant && !HasObservableEffect(bin.Right))
            {
                unwrapped = bin.Left;
            }
            else if (bin.Left is SemanticExpression.Constant && !HasObservableEffect(bin.Left))
            {
                unwrapped = bin.Right;
            }
        }

        if (!ReferenceEquals(unwrapped, condition))
        {
            var innerExpr = _expressions.Emit(unwrapped);
            if (IsValidExpressionStatement(innerExpr))
            {
                return SyntaxFactory.ExpressionStatement(innerExpr);
            }
        }

        return SyntaxFactory.ExpressionStatement(
            SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                SyntaxFactory.IdentifierName("_"),
                emittedCond));
    }

    private IfStatementSyntax EmitIf(StructuredStatement.If conditional)
    {
        var statement = SyntaxFactory.IfStatement(
            EmitCondition(conditional.Condition),
            EmitBlock(conditional.Then));
        if (conditional.Else is null)
        {
            return statement;
        }

        // 假支只剩一个 if 时写成 else if，不要再套一层花括号。
        // il2cpp 2020–6000 的 if/else-if 链编译后都是这个形状。
        if (TrySoleIf(conditional.Else) is { } inner)
        {
            return statement.WithElse(SyntaxFactory.ElseClause(EmitIf(inner)));
        }

        // 臂里的语句都被前面的趟删光了（死赋值、空守卫）：空 else 什么也不做，不写。
        var otherwise = EmitBlock(conditional.Else);
        return otherwise.Statements.All(item => item is EmptyStatementSyntax)
            ? statement
            : statement.WithElse(SyntaxFactory.ElseClause(otherwise));
    }

    private static StructuredStatement.If? TrySoleIf(StructuredStatement.Block block)
    {
        StructuredStatement.If? found = null;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                return found is null ? TrySoleIf(nested) : null;
            }

            if (statement is not StructuredStatement.If inner || found is not null)
            {
                return null;
            }

            found = inner;
        }

        return found;
    }

    /// <summary>
    /// then/else 里只剩 ABI 占位时，发射层本来就会把这些赋值丢掉，留下空 if。
    /// 空块本身（用户或测试写的 <c>if (c) { }</c>）不是 ABI，不要删。
    /// </summary>
    private static bool IsAbiOnly(StructuredStatement.Block block) =>
        block.Statements.Length > 0 && block.Statements.All(IsAbiOnly);

    private static bool IsAbiOnly(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: { } semantic } =>
                SemanticAbi.IsPlaceholderStatement(semantic),
            StructuredStatement.Block nested => IsAbiOnly(nested),
            _ => false
        };

    private static bool HasObservableEffect(SemanticExpression expression)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            switch (node)
            {
                case SemanticExpression.Call:
                case SemanticExpression.NewObject:
                case SemanticExpression.NewArray:
                    return true;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name is not (
                        "ssa.select"
                        or "compare" or "compare.f" or "ssa.floatcompare"
                        or "arm64.cmp" or "arm64.fcmp"
                        or "truncate" or "zero_extend" or "sign_extend"
                        or "int_convert" or "uint_convert" or "float_convert"
                        or "cast" or "op_Implicit" or "op_Explicit"):
                    return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>if (x == null) return x;</c> 在机器码里就是把刚比过的同一个寄存器送回。
    /// 源码写的是 <c>return null</c>。送回的是零，按返回类型写（引用类型就是 null）：方法返回枚举、整数时是那个零值
    /// （ProgressRewardsManager.GetRewardItemState 的 <c>if (state == 0) return ProgressRewardState.locked;</c>，
    /// 原来写成 <c>return null;</c>，CS0037）。
    /// </summary>
    private BlockSyntax? TryNullCheckedReturn(StructuredStatement.If conditional)
    {
        if (conditional.Else is not null
            || !IsNullComparison(conditional.Condition, out var local)
            || !IsReturnOf(conditional.Then, local))
        {
            return null;
        }

        return SyntaxFactory.Block(
            SyntaxFactory.ReturnStatement(
                _returnType is { } declared
                    ? Coerce(new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, local.Evidence), local.Evidence), declared)
                    : SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
    }

    private static bool IsNullComparison(SemanticExpression expression, out SemanticExpression.Local local)
    {
        local = null!;
        if (expression is not SemanticExpression.Binary { Operator: "==" } binary)
        {
            return false;
        }

        if (binary.Left is SemanticExpression.Local left && IsNullLiteral(binary.Right))
        {
            local = left;
            return true;
        }

        if (binary.Right is SemanticExpression.Local right && IsNullLiteral(binary.Left))
        {
            local = right;
            return true;
        }

        return false;
    }

    private static bool IsNullLiteral(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0U or 0UL };

    private static bool IsReturnOf(StructuredStatement.Block block, SemanticExpression.Local local)
    {
        if (block.Statements.Length != 1
            || block.Statements[0] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return { Value: { } value }
            })
        {
            return false;
        }

        var returned = value;
        if (returned is SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var inner]
            })
        {
            returned = inner;
        }

        return returned is SemanticExpression.Local same && same.Id == local.Id;
    }

    private SwitchStatementSyntax EmitSwitch(StructuredStatement.Switch selection)
    {
        var enumType = SwitchEnumType(selection);
        var sections = selection.Cases.Select(item =>
        {
            var labels = item.Matches
                .Select(match => (SwitchLabelSyntax)SyntaxFactory.CaseSwitchLabel(
                    CSharpLiteralSuffix.Plain(EmitSwitchMatch(match, enumType, selection.Selector))))
                .ToList();
            if (item.IncludesDefault)
            {
                labels.Add(SyntaxFactory.DefaultSwitchLabel());
            }

            return SyntaxFactory.SwitchSection()
                .WithLabels(SyntaxFactory.List(labels))
                .WithStatements(TerminatedSection(EmitBlock(item.Body).Statements));
        });

        // 空的 default 不发。C# 不许控制流从最后一个 case 标签落出去（CS8070），
        // 而没有 default 的 switch 对未匹配值本来就是什么都不做——语义一样，
        // 也更接近源码：越界那一路是编译器给稠密 switch 加的，源码里没写。
        var fallback = TerminatedSection(EmitBlock(selection.Default).Statements);
        if (fallback.Count > 0 && selection.Cases.All(item => !item.IncludesDefault))
        {
            sections = sections.Append(
                SyntaxFactory.SwitchSection()
                    .WithLabels(
                        SyntaxFactory.SingletonList<SwitchLabelSyntax>(
                            SyntaxFactory.DefaultSwitchLabel()))
                    .WithStatements(fallback));
        }

        return SyntaxFactory.SwitchStatement(EmitSwitchSelector(selection.Selector, enumType))
            .WithSections(SyntaxFactory.List(sections));
    }

    /// <summary>
    /// 选择子或 case 已经是枚举定型时，按那个类型发成员名，并把整数选择子
    /// 写成 <c>switch ((E)i)</c>。类型来自结构化层的 GetValues 查找循环或
    /// 选择子自己的枚举定型，不按「哪个枚举碰巧有这些数」猜。
    /// </summary>
    private TypeKey? SwitchEnumType(StructuredStatement.Switch selection)
    {
        if (EnumTypeOf(selection.Selector) is { } selector)
        {
            return selector;
        }

        foreach (var item in selection.Cases)
        {
            foreach (var match in item.Matches)
            {
                if (EnumTypeOf(match) is { } key)
                {
                    return key;
                }
            }
        }

        return null;
    }

    private TypeKey? EnumTypeOf(SemanticExpression expression)
    {
        var type = TypeOf(expression);
        return type switch
        {
            TypeConstraint.Enum enumeration => enumeration.Type,
            TypeConstraint.ManagedValue managed when _enums?.IsEnum(managed.Type) == true =>
                managed.Type,
            TypeConstraint.ManagedReference { Type: { } key } when _enums?.IsEnum(key) == true =>
                key,
            _ => null
        };
    }

    private ExpressionSyntax EmitSwitchSelector(SemanticExpression selector, TypeKey? enumType)
    {
        var emitted = _expressions.Emit(selector);
        // 用选择子自己的定型，不用全方法统一后的 TypeOf：查找循环的 i
        // 声明仍是整数，case 被收成枚举之后统一层可能把 i 也并成枚举，
        // 源码写的是 switch ((E)i)。枚举字段 / 返回值按 metadata 定成的是值类型 E（ManagedValue），
        // 和 TypeConstraint.Enum 是同一个类型的两种写法：`switch (GameData.data.BonusType)` 不必再转。
        if (enumType is null
            || DeclaredEnumOf(selector.Type) is { } already
                && TypeKey.SameDefinition(already, enumType.Value))
        {
            return emitted;
        }

        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(new TypeConstraint.Enum(
                enumType.Value,
                new TypeConstraint.Integer(32, Signedness.Signed, selector.Evidence),
                selector.Evidence)),
            ParenthesizeSwitchOperand(emitted));
    }

    private static TypeKey? DeclaredEnumOf(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Enum enumeration => enumeration.Type,
            TypeConstraint.ManagedValue managed => managed.Type,
            _ => null
        };

    private static SemanticExpression PeelWideningSelector(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast",
                Operand: var inner
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && inner.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            current = inner;
        }

        return current;
    }

    private ExpressionSyntax EmitSwitchMatch(
        SemanticExpression match,
        TypeKey? enumType,
        SemanticExpression selector)
    {
        if (enumType is { } key
            && match is SemanticExpression.Constant constant
            && EnumMemberNamer.Bits(constant.Value) is { } bits)
        {
            var underlying = constant.Type as TypeConstraint.Integer
                ?? new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence);
            return CSharpExpressionPrimitives.Constant(
                constant with
                {
                    Type = new TypeConstraint.Enum(key, underlying, constant.Evidence)
                },
                _enums);
        }

        // 选择子已经是 char（或经无损拓宽转换包装的 char）时，case 立即数按字符写。编译器把
        // switch (c) 编成整数比较，IR 里 case 常是 91 / 125，源码是 '[' / '}'。
        var effectiveSelector = PeelWideningSelector(selector);
        if (CSharpTypeRenderer.IsCharacter(TypeOf(effectiveSelector))
            && match is SemanticExpression.Constant character)
        {
            return CSharpExpressionPrimitives.Constant(
                character with
                {
                    Type = new TypeConstraint.Integer(
                        16,
                        Signedness.Unsigned,
                        character.Evidence,
                        IsCharacter: true)
                },
                _enums);
        }

        // case 常量的类型是选择子的类型（C# 要求能隐式转换过去）：选择子定成 int 之后，
        // 寄存器宽度留下的 `case 1L:` 编译不过（CS0266）。值放不进选择子类型时保持原样。
        if (match is SemanticExpression.Constant literal
            && selector is not SemanticExpression.Constant
            && TypeOf(selector) is TypeConstraint.Integer { IsCharacter: false } selectorType
            && literal.Type is TypeConstraint.Integer
            && CSharpLiteralTyping.Retype(literal, selectorType, _enums) is { } typed)
        {
            return _expressions.Emit(typed);
        }

        return _expressions.Emit(match);
    }

    private static ExpressionSyntax ParenthesizeSwitchOperand(ExpressionSyntax expression) =>
        expression is IdentifierNameSyntax
            or LiteralExpressionSyntax
            or MemberAccessExpressionSyntax
            or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax
            or CastExpressionSyntax
            or ParenthesizedExpressionSyntax
            or ThisExpressionSyntax
            ? expression
            : SyntaxFactory.ParenthesizedExpression(expression);

    /// <summary>
    /// C# 禁止非空 case 贯穿到下一节（CS0163）。结构化层漏了 break/goto 时，
    /// 这里补 <c>break</c>——语义是离开 switch 落到后面的汇合，不是掉进下一个 case。
    /// </summary>
    private static SyntaxList<StatementSyntax> TerminatedSection(
        SyntaxList<StatementSyntax> statements)
    {
        if (statements.Count > 0 && IsJumpSyntax(statements[^1]))
        {
            return statements;
        }

        return statements.Add(SyntaxFactory.BreakStatement());
    }

    private static bool IsJumpSyntax(StatementSyntax statement) =>
        statement is BreakStatementSyntax
            or ContinueStatementSyntax
            or GotoStatementSyntax
            or ReturnStatementSyntax
            or ThrowStatementSyntax;

    private StatementSyntax EmitForEach(StructuredStatement.ForEach loop)
    {
        var savedLocals = _expressions.DeclaredLocals.ToHashSet();
        try
        {
            // 循环变量由 foreach 自己声明；体里没读 Current 时用丢弃名。
            string name;
            if (loop.Item is { } item)
            {
                _expressions.DeclaredLocals.Add(item.Id);
                name = _names.Local(item);
            }
            else
            {
                name = "_";
            }

            // 若集合局部因方法内 `is T` / `as T` 类型测试保持为 `object`，但当前 foreach 节点在分支收窄后已带有具体集合类型
            // （如 `if (value is Dictionary<string, object>) foreach (var item in (Dictionary<string, object>)value)`），按节点类型补强转避免 CS1579。
            var collection = loop.Collection is SemanticExpression.Local collLocal
                && _localTypes.TryGetValue(collLocal.Id, out var declaredCollection)
                && CSharpTypeRenderer.RenderName(declaredCollection) == "object"
                && loop.Collection.Type is TypeConstraint.ManagedReference { Type: { } narrowedColl }
                && narrowedColl.FullName != "System.Object"
                ? Coerce(loop.Collection, loop.Collection.Type)
                : _expressions.Emit(loop.Collection);

            return SyntaxFactory.ForEachStatement(
                loop is { TypedItem: true, Item: { } typed }
                    ? CSharpTypeRenderer.RenderStorage(TypeOf(typed))
                    : SyntaxFactory.IdentifierName("var"),
                SyntaxFactory.Identifier(name),
                collection,
                EmitBlock(loop.Body));
        }
        finally
        {
            _expressions.DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    private StatementSyntax EmitUsing(StructuredStatement.Using scoped)
    {
        if (scoped.IsLock)
        {
            return SyntaxFactory.LockStatement(_expressions.Emit(scoped.Initializer), EmitBlock(scoped.Body));
        }

        var savedLocals = _expressions.DeclaredLocals.ToHashSet();
        try
        {
            _expressions.DeclaredLocals.Add(scoped.Resource.Id);
            var declarator = SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(scoped.Resource)))
                .WithInitializer(SyntaxFactory.EqualsValueClause(_expressions.Emit(scoped.Initializer)));
            return SyntaxFactory.UsingStatement(EmitBlock(scoped.Body))
                .WithDeclaration(
                    SyntaxFactory.VariableDeclaration(CSharpTypeRenderer.RenderStorage(TypeOf(scoped.Resource)))
                        .WithVariables(SyntaxFactory.SingletonSeparatedList(declarator)));
        }
        finally
        {
            _expressions.DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    private IEnumerable<StatementSyntax> EmitFor(StructuredStatement.For loop, bool restated = false)
    {
        var savedLocals = _expressions.DeclaredLocals.ToHashSet();
        var preceding = new List<StatementSyntax>();
        try
        {
            // 先占住循环变量再发射体。体里的 `i = f(i)`（for + continue）若先发射，
            // 会把 `int i` 写进臂里，头部变成非法的 `for (; i < n; i++)`。
            TypeSyntax? declaredType = null;
            string? declaredName = null;
            SemanticExpression.Local? iterator = null;
            if (loop.Initializer.Target is SemanticExpression.Local local
                && _expressions.Declares(local))
            {
                iterator = local;
                declaredType = CSharpTypeRenderer.RenderStorage(TypeOf(local));
                declaredName = _names.Local(local);
            }

            var extraDeclarators = new List<VariableDeclaratorSyntax>();
            var extraInitExpressions = new List<ExpressionSyntax>();
            if (!loop.ExtraInitializers.IsDefaultOrEmpty)
            {
                foreach (var extra in loop.ExtraInitializers)
                {
                    if (declaredType is not null
                        && extra.Target is SemanticExpression.Local extraLocal
                        && _expressions.Declares(extraLocal))
                    {
                        var extraType = CSharpTypeRenderer.RenderStorage(TypeOf(extraLocal));
                        if (string.Equals(extraType.ToString(), declaredType.ToString(), StringComparison.Ordinal))
                        {
                            var extraInitExpr = CSharpLiteralSuffix.PlainFor(
                                Coerce(ForInitializer(extra.Value, extraLocal), TypeOf(extraLocal)),
                                extraType.ToString());
                            extraDeclarators.Add(SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(extraLocal)))
                                .WithInitializer(SyntaxFactory.EqualsValueClause(extraInitExpr)));
                            continue;
                        }

                        // 不同类型无法放入同一 for 头部声明：提升为紧邻 for 之前的声明语句。
                        var extraInit = CSharpLiteralSuffix.PlainFor(
                            Coerce(ForInitializer(extra.Value, extraLocal), TypeOf(extraLocal)),
                            extraType.ToString());
                        preceding.Add(SyntaxFactory.LocalDeclarationStatement(
                            SyntaxFactory.VariableDeclaration(
                                extraType,
                                SyntaxFactory.SingletonSeparatedList(
                                    SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(extraLocal)))
                                        .WithInitializer(SyntaxFactory.EqualsValueClause(extraInit))))));
                        continue;
                    }

                    if (declaredType is not null)
                    {
                        // 主初值是 Declaration，C# 语法不允许同头部混写普通赋值：提升到 for 之前。
                        preceding.Add(SyntaxFactory.ExpressionStatement(Assignment(extra)));
                    }
                    else if (extra.Target is SemanticExpression.Local extraDeclLocal && _expressions.Declares(extraDeclLocal))
                    {
                        var extraType = CSharpTypeRenderer.RenderStorage(TypeOf(extraDeclLocal));
                        var extraInit = CSharpLiteralSuffix.PlainFor(
                            Coerce(ForInitializer(extra.Value, extraDeclLocal), TypeOf(extraDeclLocal)),
                            extraType.ToString());
                        preceding.Add(SyntaxFactory.LocalDeclarationStatement(
                            SyntaxFactory.VariableDeclaration(
                                extraType,
                                SyntaxFactory.SingletonSeparatedList(
                                    SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(extraDeclLocal)))
                                        .WithInitializer(SyntaxFactory.EqualsValueClause(extraInit))))));
                    }
                    else
                    {
                        extraInitExpressions.Add(Assignment(extra));
                    }
                }
            }

            var incrementors = new List<ExpressionSyntax> { Iterator(loop.Iterator) };
            if (!loop.ExtraIterators.IsDefaultOrEmpty)
            {
                foreach (var extra in loop.ExtraIterators)
                {
                    incrementors.Add(Iterator(extra));
                }
            }

            var statement = SyntaxFactory.ForStatement(EmitBlock(loop.Body))
                .WithCondition(EmitCondition(loop.Condition))
                .WithIncrementors(SyntaxFactory.SeparatedList(incrementors));
            ForStatementSyntax forStatement;
            if (declaredType is not null && declaredName is not null && iterator is not null)
            {
                var initializer = CSharpLiteralSuffix.PlainFor(
                    Coerce(ForInitializer(loop.Initializer.Value, iterator), TypeOf(iterator)),
                    declaredType.ToString());
                var declarator = SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(declaredName))
                    .WithInitializer(SyntaxFactory.EqualsValueClause(initializer));
                var allDeclarators = new List<VariableDeclaratorSyntax>(1 + extraDeclarators.Count) { declarator };
                allDeclarators.AddRange(extraDeclarators);
                forStatement = statement.WithDeclaration(
                    SyntaxFactory.VariableDeclaration(declaredType)
                        .WithVariables(SyntaxFactory.SeparatedList(allDeclarators)));
            }
            else if (restated)
            {
                // 循环变量在 for 之前已经是这个值（StructuredForInitializers）：查找循环在表后还要用下标，
                // 初值留在前面，头部不再写。不是重述的照写赋值——变量在前面声明过不等于值已经在了。
                forStatement = extraInitExpressions.Count > 0
                    ? statement.WithInitializers(SyntaxFactory.SeparatedList(extraInitExpressions))
                    : statement;
            }
            else
            {
                var allInits = new List<ExpressionSyntax>(1 + extraInitExpressions.Count) { Assignment(loop.Initializer) };
                allInits.AddRange(extraInitExpressions);
                forStatement = statement.WithInitializers(SyntaxFactory.SeparatedList(allInits));
            }

            preceding.Add(forStatement);
            return preceding;
        }
        finally
        {
            _expressions.DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    /// <summary>
    /// <c>for (int i = 1L; …)</c> 编不过。ARM64 初值是 64 位立即数，循环变量已经
    /// 收成 int 时按存储类型重写字面量。
    /// </summary>
    private SemanticExpression ForInitializer(
        SemanticExpression value,
        SemanticExpression.Local iterator) =>
        value is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, TypeOf(iterator), _enums) is { } retyped
            ? retyped
            : value;

    private AssignmentExpressionSyntax Assignment(SemanticStatement.Assign assign) =>
        SyntaxFactory.AssignmentExpression(
            SyntaxKind.SimpleAssignmentExpression,
            _expressions.EmitStorage(assign.Target),
            Coerce(assign.Value, TypeOf(assign.Target)));

    /// <summary>
    /// 步进位上同样把 <c>i = i + 1</c> 收成 <c>i++</c>；那里只能放表达式，所以复用
    /// <see cref="TryEmitSelfUpdate"/> 生成的语句再把表达式取回来。
    /// </summary>
    private ExpressionSyntax Iterator(SemanticStatement.Assign iterator) =>
        TryEmitSelfUpdate(iterator) is ExpressionStatementSyntax { Expression: { } compact }
            ? compact
            : Assignment(iterator);

    private StatementSyntax EmitBranch(SemanticStatement.Branch branch)
    {
        return SyntaxFactory.GotoStatement(
            SyntaxKind.GotoStatement,
            SyntaxFactory.IdentifierName($"B{branch.TargetBlock}"));
    }

    private StatementSyntax EmitConditionalBranch(SemanticStatement.ConditionalBranch branch)
    {
        StatementSyntax trueStatement = SyntaxFactory.GotoStatement(
            SyntaxKind.GotoStatement,
            SyntaxFactory.IdentifierName($"B{branch.TrueBlock}"));
        StatementSyntax falseStatement = SyntaxFactory.GotoStatement(
            SyntaxKind.GotoStatement,
            SyntaxFactory.IdentifierName($"B{branch.FalseBlock}"));
        return SyntaxFactory.IfStatement(
                EmitCondition(branch.Condition),
                trueStatement)
            .WithElse(SyntaxFactory.ElseClause(falseStatement));
    }

    private StatementSyntax EmitByRefReturn(SemanticExpression value, TypeConstraint.ManagedByRef byRefReturn)
    {
        var unwrapped = value;
        while (unwrapped is SemanticExpression.AddressOf addr)
        {
            unwrapped = addr.Target;
        }

        if (_expressions.TryEmitVariable(unwrapped) is { } variable
            && !(byRefReturn.Direction != ByRefDirection.In && IsReadOnlyByRefSource(unwrapped)))
        {
            var unwrappedType = TypeOf(unwrapped);
            var actualName = unwrappedType is TypeConstraint.ManagedByRef unwrappedByRef
                ? CSharpTypeRenderer.RenderByRefElementName(unwrappedByRef)
                : CSharpTypeRenderer.RenderName(unwrappedType);
            if (byRefReturn.Type is null
                || string.Equals(
                    actualName,
                    CSharpTypeRenderer.RenderByRefElementName(byRefReturn),
                    StringComparison.Ordinal))
            {
                return SyntaxFactory.ReturnStatement(SyntaxFactory.RefExpression(variable));
            }
        }

        return SyntaxFactory.ThrowStatement(
            SyntaxFactory.ParseExpression("Il2CppIntrinsics.Unknown<System.Exception>(\"无法按引用返回的表达式\")"));
    }

    private bool IsReadOnlyByRefSource(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] })
        {
            return IsReadOnlyByRefSource(inner);
        }

        if (TypeOf(expression) is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In })
        {
            return true;
        }

        if (expression is SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } }
            or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } }
            or SemanticExpression.Call { Type: TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } })
        {
            return true;
        }

        if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }
            && IsValueTypeReceiver(receiver))
        {
            return IsReadOnlyByRefSource(receiver);
        }

        return false;

        bool IsValueTypeReceiver(SemanticExpression candidate) => TypeOf(candidate) switch
        {
            TypeConstraint.ManagedValue { Type: var valueKey } =>
                CSharpCoercion.IsValueType?.Invoke(valueKey) != false,
            TypeConstraint.ManagedByRef { ErasedReference: true } => false,
            TypeConstraint.ManagedByRef { Type: { } refKey, Direction: var direction } =>
                CSharpCoercion.IsValueType?.Invoke(refKey) switch
                {
                    true => true,
                    false => false,
                    null => CSharpCoercion.IsEnumType?.Invoke(refKey) == true
                        || (!ManagedArrayType.IsArray(refKey)
                            && refKey.FullName is not ("System.String" or "System.Object")
                            && (direction == ByRefDirection.In
                                || ManagedArrayType.ConstraintOf(refKey, candidate.Evidence) is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedValue))
                },
            TypeConstraint.ManagedByRef { Direction: ByRefDirection.In, ErasedReference: false } => true,
            _ => false
        };
    }

    private InvocationExpressionSyntax EmitIntrinsicVoid(
        string name,
        IEnumerable<SemanticExpression> arguments,
        EvidenceSet? evidence = null)
    {
        _expressions.TraceInvoke(name, arguments, evidence ?? EvidenceSet.Empty);
        var target = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
            SyntaxFactory.IdentifierName("InvokeVoid"));
        var emitted = new[]
        {
            SyntaxFactory.Argument(
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(name)))
        }.Concat(arguments.Select(argument =>
            SyntaxFactory.Argument(_expressions.EmitResidueArgument(argument))));
        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(emitted)));
    }
}
