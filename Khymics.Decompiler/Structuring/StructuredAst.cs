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
        public ImmutableArray<SemanticStatement.Assign> ExtraInitializers { get; init; }

        /// <summary>支持多步进器（<c>for (...; ...; i++, j--)</c>）的附加步进赋值。</summary>
        public ImmutableArray<SemanticStatement.Assign> ExtraIterators { get; init; }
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
