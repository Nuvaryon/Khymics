using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

public abstract record StructuredStatement(EvidenceSet Evidence)
{
    public sealed record Semantic(
        SemanticStatement Statement,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record Block(
        ImmutableArray<StructuredStatement> Statements,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record If(
        SemanticExpression Condition,
        Block Then,
        Block? Else,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record While(
        SemanticExpression Condition,
        Block Body,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record DoWhile(
        Block Body,
        SemanticExpression Condition,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record For(
        SemanticStatement.Assign Initializer,
        SemanticExpression Condition,
        SemanticStatement.Assign Iterator,
        Block Body,
        EvidenceSet Evidence) : StructuredStatement(Evidence)
    {
        /// <summary>支持多初始化器（<c>for (int i = 0, j = n - 1; ...)</c>）的附加初始化赋值。</summary>
        public ImmutableArray<SemanticStatement.Assign> ExtraInitializers { get; init; } = [];

        /// <summary>支持多步进器（<c>for (...; ...; i++, j--)</c>）的附加步进赋值。</summary>
        public ImmutableArray<SemanticStatement.Assign> ExtraIterators { get; init; } = [];
    }

    /// <summary>
    /// <c>foreach (var Item in Collection) Body</c>。由「GetEnumerator + try { while (MoveNext) { Current … } } +
    /// finally 里的 Dispose」收成；枚举器局部不再出现。<paramref name="Item"/> 为空表示体里没读 Current。
    /// <paramref name="TypedItem"/>：枚举器是非泛型的 <c>IEnumerator</c>（Current 是 object），C# 编译器按声明的
    /// 循环变量类型插了 castclass / unbox.any——循环变量得写出类型，写 <c>var</c> 就成了 object。
    /// </summary>
    public sealed record ForEach(
        SemanticExpression.Local? Item,
        SemanticExpression Collection,
        Block Body,
        EvidenceSet Evidence,
        bool TypedItem = false) : StructuredStatement(Evidence);

    /// <summary><c>using (T Resource = Initializer) { Body }</c>：资源局部由语句自己声明。</summary>
    public sealed record Using(
        SemanticExpression.Local Resource,
        SemanticExpression Initializer,
        Block Body,
        EvidenceSet Evidence,
        bool IsLock = false) : StructuredStatement(Evidence);

    public sealed record Break(EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record Continue(EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record Label(
        string Name,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record Goto(
        string TargetLabel,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    /// <summary>switch 内跳转到另一分支：<c>goto case CaseValue;</c> 或 <c>goto default;</c>（CaseValue 为空）。</summary>
    public sealed record GotoCase(
        SemanticExpression? CaseValue,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    public sealed record SwitchCase(
        ImmutableArray<SemanticExpression> Matches,
        Block Body,
        EvidenceSet Evidence,
        bool IncludesDefault = false)
    {
        public SwitchCase(SemanticExpression match, Block body, EvidenceSet evidence)
            : this(ImmutableArray.Create(match), body, evidence)
        {
        }

        public SemanticExpression Match =>
            Matches.Length > 0
                ? Matches[0]
                : throw new InvalidOperationException("switch 分支没有匹配值。");
    }

    public sealed record Switch(
        SemanticExpression Selector,
        ImmutableArray<SwitchCase> Cases,
        Block Default,
        EvidenceSet Evidence) : StructuredStatement(Evidence);

    /// <summary>单个 <c>catch (CatchType Exception) when (Filter) { Body }</c> 子句。</summary>
    public sealed record CatchClause(
        Block Body,
        EvidenceSet Evidence,
        SemanticExpression.Local? Exception = null,
        TypeConstraint? CatchType = null,
        SemanticExpression? Filter = null);

    /// <summary>
    /// <c>try { Body } catch (T1 e1) when (f1) { ... } catch (T2 e2) { ... } finally { ... }</c>；
    /// 保持对单处理器历史构造的 100% 兼容：当 <see cref="Catches"/> 为空时按旧口径
    /// （<see cref="IsFinally"/> 为真则 <c>finally { Handler }</c>，否则单个 <c>catch (CatchType Exception) { Handler }</c>）；
    /// 当 <see cref="Catches"/> 非空或 <see cref="Finally"/> 非空时，一等表达多 catch、异常过滤器（<c>when</c>）、<c>finally</c> 与 CLR <c>fault</c>。
    /// </summary>
    public sealed record Try(
        Block Body,
        Block Handler,
        EvidenceSet Evidence,
        SemanticExpression.Local? Exception = null,
        TypeConstraint? CatchType = null,
        bool IsFinally = false) : StructuredStatement(Evidence)
    {
        public ImmutableArray<CatchClause> Catches { get; init; }

        public Block? Finally { get; init; }

        public bool IsFault { get; init; }

        public IEnumerable<CatchClause> AllCatches()
        {
            if (!Catches.IsDefaultOrEmpty)
            {
                return Catches;
            }

            return IsFinally
                ? []
                : [new CatchClause(Handler, Evidence, Exception, CatchType)];
        }

        public Block? EffectiveFinally =>
            Finally ?? (IsFinally ? Handler : null);

        public IEnumerable<Block> AllBlocks()
        {
            yield return Body;
            foreach (var clause in AllCatches())
            {
                yield return clause.Body;
            }

            if (EffectiveFinally is { } finallyBlock)
            {
                yield return finallyBlock;
            }
        }

        public Try MapBlocks(Func<Block, Block> map) => this with
        {
            Body = map(Body),
            Handler = map(Handler),
            Catches = Catches.IsDefaultOrEmpty
                ? Catches
                : Catches.Select(clause => clause with { Body = map(clause.Body) }).ToImmutableArray(),
            Finally = Finally is null ? null : map(Finally)
        };
    }
}

public enum StructuringFallback
{
    Structured,
    Goto,

    /// <summary>
    /// 区域归约失败的可约图按支配树结构化（<see cref="DominatorTreeStructurer"/>）：
    /// 循环与单入口分支照常嵌套，合流点以 goto 进入。
    /// </summary>
    DominatorTree
}

public sealed record StructuredMethod(
    MethodKey Method,
    bool IsStatic,
    TypeConstraint ReturnType,
    ImmutableArray<SemanticExpression.Parameter> Parameters,
    StructuredStatement.Block Body,
    StructuringFallback Fallback,
    ImmutableArray<DecompilerDiagnostic> Diagnostics)
{
    // Emit 无需理解边映射；它只供结构化阶段和审计工具验证语义闭合。
    public ControlFlowCoverageReport? EdgeCoverage { get; init; }

    /// <summary>语义阶段汇总的权威局部符号表，供发射端补充未定型局部的声明类型。</summary>
    public SemanticLocalTable? Locals { get; init; }
}

internal sealed class StructuredBodyAdapter : IStructuredBodyAdapter
{
    public static readonly StructuredBodyAdapter Instance = new();

    public IEnumerable<SemanticExpression> DirectRoots(object structuredBody) =>
        structuredBody is StructuredStatement.Block block
            ? StructuredExpressionWalk.DirectRoots(block)
            : [];

    public object Map(
        object structuredBody,
        Func<SemanticExpression, SemanticExpression> map,
        bool readsOnly,
        bool descendIntoLambdas)
    {
        if (structuredBody is not StructuredStatement.Block block)
        {
            return structuredBody;
        }

        if (!descendIntoLambdas)
        {
            return readsOnly
                ? MapEvaluatedReads(block, map)
                : StructuredExpressionMap.MapEvaluated(block, map);
        }

        return readsOnly
            ? StructuredExpressionMap.MapReads(block, map)
            : StructuredExpressionMap.Map(block, map);
    }

    private static StructuredStatement.Block MapEvaluatedReads(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> map)
    {
        ArgumentNullException.ThrowIfNull(block);
        ArgumentNullException.ThrowIfNull(map);
        return (StructuredStatement.Block)MapEvaluatedReads((StructuredStatement)block, map);
    }

    private static StructuredStatement MapEvaluatedReads(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression> map)
    {
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        SemanticExpression Each(SemanticExpression expression) => SemanticExpressionMap.MapEvaluatedReads(expression, map);
        StructuredStatement.Block Nested(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(item => MapEvaluatedReads(item, map))] };
        SemanticStatement.Assign Header(SemanticStatement.Assign assign) =>
            SemanticExpressionMap.MapEvaluatedReads(assign, map) is SemanticStatement.Assign mapped ? mapped : assign;

        return statement switch
        {
            StructuredStatement.Semantic plain => plain with { Statement = SemanticExpressionMap.MapEvaluatedReads(plain.Statement, map) },
            StructuredStatement.Block block => Nested(block),
            StructuredStatement.If branch => branch with
            {
                Condition = Each(branch.Condition),
                Then = Nested(branch.Then),
                Else = branch.Else is { } otherwise ? Nested(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Condition = Each(loop.Condition), Body = Nested(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = Nested(loop.Body), Condition = Each(loop.Condition) },
            StructuredStatement.For loop => loop with
            {
                Initializer = Header(loop.Initializer),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(Header)],
                Condition = Each(loop.Condition),
                Iterator = Header(loop.Iterator),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(Header)],
                Body = Nested(loop.Body)
            },
            StructuredStatement.ForEach loop => loop with { Collection = Each(loop.Collection), Body = Nested(loop.Body) },
            StructuredStatement.Using scope => scope with { Initializer = Each(scope.Initializer), Body = Nested(scope.Body) },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with { CaseValue = Each(caseValue) },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Each(selection.Selector),
                Cases = [.. selection.Cases.Select(arm => arm with { Matches = [.. arm.Matches.Select(Each)], Body = Nested(arm.Body) })],
                Default = Nested(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Nested(guarded.Body),
                Handler = Nested(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } filter ? Each(filter) : null,
                        Body = Nested(clause.Body)
                    })],
                Finally = guarded.Finally is { } finallyBlock ? Nested(finallyBlock) : null
            },
            _ => statement
        };
    }

    [System.Runtime.CompilerServices.ModuleInitializer]
    internal static void Register() => StructuredBodyBridge.Register(Instance);
}
