using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed record SwitchCaseStructure(
    SemanticExpression Match,
    int TargetBlock,
    EvidenceSet Evidence);

public sealed record SwitchStructure(
    SemanticExpression Selector,
    ImmutableArray<SwitchCaseStructure> Cases,
    int DefaultBlock,
    EvidenceSet Evidence)
{
    /// <summary>
    /// 提供者核实过的越界守卫块（<c>cmp idx, #count-1; b.hi default</c>）：能走到分发块的索引都在表内，
    /// 分发块自己的 default 走不到，真正的 default 是守卫越界那一侧。没有核实过守卫时为空。
    /// </summary>
    public int? GuardBlock { get; init; }
}

/// <summary>
/// 由反汇编前端提供 jump table 事实。接口以块为锚点，不猜测表范围或
/// case 值；结构化阶段只接受完整证据均达到 Fact 的结果。
/// </summary>
public interface ISwitchStructureProvider
{
    SwitchStructure? GetSwitch(SemanticMethod method, SemanticBlock block);
}

public sealed record StructuredResugaringContext(
    SemanticMethod Semantic,
    ControlFlowGraph Graph,
    IInstanceFieldLookup? FieldLookup = null,
    IEnumMemberNamer? Enums = null,
    IConstructorSignatureLookup? Constructors = null,
    IVirtualDispatchResolver? DispatchResolver = null,
    bool OriginalIrreducible = false,
    IValueFunctionTemplates? Functions = null,
    ICalleeOutliningFacts? Callees = null)
{
    public bool FuseParameterLocals { get; init; } = true;

    public bool AllowSingleUseInlining { get; init; } = true;

    /// <summary>
    /// 事实适配器通常同时实现字段查找和构造签名；没单独传入时沿用 <see cref="FieldLookup"/>。
    /// </summary>
    public IConstructorSignatureLookup? ConstructorLookup =>
        Constructors ?? FieldLookup as IConstructorSignatureLookup;

    /// <summary>
    /// 方法体里 <c>return</c> 语句实际对应的返回类型（async 方法解包 <c>Task&lt;T&gt;</c> → <c>T</c>，ECMA-334 §15.15）。
    /// </summary>
    public TypeConstraint? BodyReturnType =>
        AsyncStateMachineFolding.BodyReturnType(Semantic, FieldLookup);
}

/// <summary>
/// 可选语法糖重写。不得改图上的边。丢掉 il2cpp 插入、而 C# 下标 /
/// 成员访问本身会再抛的检查，与 <see cref="ImplicitCheckFolding"/> 同类，允许。
/// </summary>
public interface IStructuredResugaringPass
{
    StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context);
}

/// <summary>
/// 只改控制流形状的 resugaring：搬动 / 复制 / 删除语句和控制结构，可以取反或合并条件（<c>a &amp;&amp; b</c> 与嵌套 if 同形），
/// 但不改写语句或条件本身的内容，也不靠值域推理（<c>i &lt; n</c> 的区间、枚举范围）换条件。
/// 每趟这样的改写之后，<see cref="ControlFlowStructurer"/> 要核对控制流（<see cref="FlowEquivalence"/>）和改写之前相同，
/// 不同就撤回——这类改写按局部形状推理，在循环 / switch / 共享标签交错时会把 break / continue 绑到另一层、
/// 删掉落点、把跳转改落进后续。依赖值推理或改写语句内容的趟不得实现这个接口。
/// </summary>
public interface IControlFlowRewrite : IStructuredResugaringPass;

internal sealed class RepairLabelScopeStagePass : IStructuredResugaringPass
{
    public static RepairLabelScopeStagePass Instance { get; } = new();

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context) =>
        ControlFlowStructurer.RepairLabelScope(body);
}

internal sealed class GotoEliminationStagePass : IStructuredResugaringPass
{
    public static GotoEliminationStagePass Instance { get; } = new();

    public static ImmutableArray<IStructuredResugaringPass> PostEliminationSyntacticPasses { get; } =
    [
        new StructuredTailContinuePass(),
        new StructuredConstantConditionPass(),
        new ForLoopResugaringPass(),
        new StructuredZeroTripGuardPass(),
        new StructuredHoistedBoundPass(),
        new StructuredForIteratorTypingPass(),
        new StructuredEnumeratorLoopPass(),
        new StructuredForEachPass(),
        new StructuredUsingPass(),
        new StructuredUnusedAssignPass(),
        new StructuredTailContinuePass(),
        new StructuredElseIfChainPass()
    ];

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        for (var round = 0; round < 3; round++)
        {
            var before = body;
            body = new StructuredGotoEliminationPass(relayOuterLoopJumps: true).Rewrite(body, context);
            body = new StructuredFlagLoopPass().Rewrite(body, context);
            if (ReferenceEquals(before, body))
            {
                break;
            }

            body = new StructuredLoopJumpPass().Rewrite(body, context);
            body = new GotoCleanupPass().Rewrite(body, context);
            body = new SwitchJoinBreakPass().Rewrite(body, context);
            body = new SwitchArmInliningPass().Rewrite(body, context);
            body = new GotoCleanupPass().Rewrite(body, context);
        }

        return body;
    }
}

internal sealed class ParameterLocalFusionStagePass : IStructuredResugaringPass
{
    public static ParameterLocalFusionStagePass Instance { get; } = new();

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context) =>
        ParameterLocalFusion.Apply(body);
}

public sealed record StructuringOptions
{
    private static StructuringOptions? _default;
    private static StructuringOptions? _unified;

    public static StructuringOptions Default => _default ??= new();

    /// <summary>
    /// 统一纯语法糖化配置：使用去重且不含 38 个 §4.1 事后语义修补趟的 <see cref="UnifiedSyntacticPasses"/> 与 <see cref="UnifiedPostNormalizePasses"/>。
    /// </summary>
    public static StructuringOptions Unified => _unified ??= new()
    {
        ResugaringPasses = UnifiedSyntacticPasses,
        PostNormalizePasses = UnifiedPostNormalizePasses,
        UseUnifiedPostEliminationPasses = true
    };

    public bool EnableResugaring { get; init; } = true;

    /// <summary>是否在结构化末尾将入口形参拷贝局部融合回形参（<see cref="ParameterLocalFusion"/>）。</summary>
    public bool FuseParameterLocals { get; init; } = true;

    internal bool UseUnifiedPostEliminationPasses { get; init; } = true;

    public bool PreferGotoForIrreducible { get; init; } = true;

    /// <summary>多入口的环先按受控节点分裂改成单入口再归约（<see cref="IrreducibleEntrySplitting"/>）。关掉只为测分裂也救不了时的回退。</summary>
    public bool SplitIrreducibleEntries { get; init; } = true;

    public bool HasExceptionRegions { get; init; }

    /// <summary>
    /// 本次结构化的方法体自己的局部所在编号段（<see cref="SemanticLocalRenumbering.Bucket"/>）。外层方法是 0；
    /// 递归结构化 lambda 块图时是那个图自己的段。作用域归一化只给本段局部安排声明。
    /// </summary>
    public int LocalBucket { get; init; }

    /// <summary>
    /// 递归结构化 lambda 块图时，包住它的各层方法体自己的编号段（外层方法的 0 段、外围 lambda 的段）。这些段里的局部在体里出现就是捕获；
    /// 别的嵌套段（更里层的语句并进了这个体）算体自己的。外层方法是空集。
    /// </summary>
    public ImmutableHashSet<int> EnclosingBuckets { get; init; } = ImmutableHashSet<int>.Empty;

    /// <summary>每趟 resugaring 之间检查一次；导出给单个方法设了时间预算。</summary>
    public CancellationToken CancellationToken { get; init; }

    public ISwitchStructureProvider? SwitchProvider { get; init; }

    /// <summary>
    /// 结构化之后页基址常和 <c>load.unknown</c> 回到同一条语句序列。
    /// 有查找表才再跑一轮字段 / usage 折叠；没有就跳过。
    /// </summary>
    public IInstanceFieldLookup? FieldLookup { get; init; }

    /// <summary>
    /// metadata 枚举表。装箱被收成 <c>new SomeEnum(…)</c> 时用来认类型，
    /// 不依赖字段名或脚本。
    /// </summary>
    public IEnumMemberNamer? Enums { get; init; }

    /// <summary>
    /// 按声明类型 + 用户实参个数取唯一实例 <c>.ctor</c>。
    /// 未单独传入时，结构化上下文会尝试把 <see cref="FieldLookup"/> 当成同一查找表。
    /// </summary>
    public IConstructorSignatureLookup? Constructors { get; init; }

    /// <summary>
    /// 类 / 接口 vtable 定名。捕获异常绑定之后，结构化层再折一轮虚调用。
    /// </summary>
    public IVirtualDispatchResolver? DispatchResolver { get; init; }

    /// <summary>
    /// 纯值函数的模板（被调方自己的体）。被内联、拆成分量的 <c>Vector3.Cross</c> 一类调用按它写回
    /// （<see cref="StructuredComponentwiseVectorPass"/>）。
    /// </summary>
    public IValueFunctionTemplates? Functions { get; init; }

    /// <summary>反内联的事实（候选方法、访问性、被调方自己的体）。有返回值的小方法按它写回（<see cref="StructuredInlinedValueMethodPass"/>）。</summary>
    public ICalleeOutliningFacts? Callees { get; init; }

    /// <summary>
    /// 纯 C# 控制流与语法糖化趟列表（不含 38 个 §4.1 事后语义修补趟，作用域提升前阶段）。
    /// Wave 2 保持 <see cref="Default"/> 兼容旧测试，Wave 3（M5）原子切换默认调度至此列表。
    /// </summary>
    public static ImmutableArray<IStructuredResugaringPass> UnifiedSyntacticPasses { get; } =
    [
        new StructuredDeadFieldStorePass(),
        new StructuredLoopJumpPass(),
        new GotoCleanupPass(),
        new SwitchArmInliningPass(),
        new GotoCleanupPass(),
        new SwitchGuardHoistPass(),
        new SwitchBoundsGuardPass(),
        new GotoCleanupPass(),
        new SwitchJoinBreakPass(),
        new SwitchArmInliningPass(),
        new GotoCleanupPass(),
        new SwitchJoinBreakPass(),
        new GotoCleanupPass(),
        new BlockFlatteningPass(),
        new SwitchJoinBreakPass(),
        new StructuredWholeValueCopyPass(),
        new RegisterMotionPass(),
        new StructuredLoopCounterPass(subscriptOffsetsOnly: true),
        new ExpressionInliningPass(),
        new ConditionalAssignPass(),
        new StructuredCollectionInitializerPass(),
        new IfJoinResugarPass(IfJoinMode.TailMerge),
        new IfJoinResugarPass(),
        new NullCoalesceAssignPass(),
        new SwitchJoinBreakPass(),
        new BooleanConjunctAssignPass(),
        new MathRoundResugarPass(),
        new ConditionMergePass(),
        new StructuredConstantConditionPass(),
        new GotoCleanupPass(),
        new IfReturnInvertPass(),
        new ConditionMergePass(),
        new StructuredConstantConditionPass(),
        new StructuredMergedReturnSplitPass(),
        new StructuredGuardedDoWhilePass(),
        new StructuredGotoLatchLoopPass(),
        new StructuredLatchReloadPass(),
        new StructuredMidTestLoopPass(),
        new StructuredExitHeadLoopPass(),
        new StructuredHoistedExitStatementPass(),
        new StructuredHeadReadLoopPass(),
        new StructuredLoopReturnExitPass(),
        new ForLoopResugaringPass(),
        new StructuredEntryTestedDoWhilePass(),
        new GotoCleanupPass(sharedTailsOnly: true),
        new StructuredSelfGotoWhilePass(),
        new StructuredPrologueLoopPass(),
        new StructuredValueWebSplitPass(),
        new StructuredZeroInitSinkPass(),
        new StructuredTrivialConstructionPass(),
        new StructuredConstructionOverwritePass(),
        new StructuredObjectInitializerPass(),
        new StructuredValueWebSplitPass(),
        new ExpressionInliningPass(),
        new InductionRebasePass(),
        new StructuredGuardedLoopTestPass(),
        new IfJoinResugarPass(IfJoinMode.TailMerge),
        new IfJoinResugarPass(),
        new NullCoalesceAssignPass(),
        new ForLoopResugaringPass(),
        new StructuredGuardedLoopTestPass(),
        new StructuredZeroTripGuardPass(),
        new StructuredImplicitNullCheckPass(),
        new StructuredLandingPadCatchPass(),
        new StructuredStraightConstantBranchPass(),
        new TryFinallyPass(),
        new SwitchJoinBreakPass(),
        new GotoCleanupPass(),
        new StructuredDuplicatedCallPass(),
        new StructuredEnumSwitchPass(),
        new SwitchGuardHoistPass(),
        new SwitchBoundsGuardPass(),
        new StructuredForIteratorTypingPass(),
        new StructuredExclusiveArmLocalSplitPass(),
        new ExpressionInliningPass(),
        new StructuredValueCtorReplayPass(),
        new StructuredConstantLocalPropagationPass(),
        new StructuredConstantConditionPass(),
        new StructuredArrayInitializerPass(),
        new ExpressionInliningPass(),
        new StructuredSequentialTypeSplitPass(),
        new StructuredUnusedAssignPass(),
        new TryFinallyPass(),
        new StructuredDeadStructLocalPass(),
        new StructuredDeadFieldStorePass(),
        new ExpressionInliningPass(),
        new StructuredUnityRoundingPass(),
        new StructuredMathfPeriodicPass(),
        new StructuredCopyCoalescePass(),
        new IfJoinResugarPass(IfJoinMode.TailMerge),
        new IfJoinResugarPass(),
        new ConditionMergePass(),
        new StructuredConstantConditionPass(),
        new StructuredContinueGuardInvertPass(),
        new GotoCleanupPass(sharedTailsOnly: true),
        new StructuredSelfGotoWhilePass(),
        new StructuredEqualitySwitchPass(),
        new StructuredPivotSwitchMergePass(),
        new StructuredDecisionTreeSwitchPass(),
        new StructuredExclusiveArmLocalSplitPass(),
        new ExpressionInliningPass(),
        new StructuredDominatedIdentityAssignPass(),
        new StructuredUnusedAssignPass(),
        new StructuredConstructorChainArgumentPass(),
        new StructuredDelegateMethodChoicePass(),
        new StructuredBooleanValuePass(),
        new StructuredEnumLocalTypingPass(),
        new StructuredEnumRangeCheckPass(),
        new StructuredZeroInitSinkPass()
    ];

    /// <summary>
    /// 作用域提升（<see cref="LocalScopeNormalizer.Normalize"/>）之后的去重纯语法糖化趟列表（不含任何 §4.1 事后修补趟，
    /// 消除了旧 <c>Late</c> 列表对前段已收敛趟的重复重跑）。
    /// </summary>
    public static ImmutableArray<IStructuredResugaringPass> UnifiedPostNormalizePasses { get; } =
    [
        new StructuredImplicitNullCheckPass(),
        new StructuredTrivialConstructionPass(),
        new StructuredWholeValueCopyPass(),
        new StructuredArrayInitializerPass(),
        new StructuredCollectionInitializerPass(),
        new ExpressionInliningPass(),
        new StructuredUnusedAssignPass(),
        new ExpressionInliningPass(),
        new StructuredWholeValueCopyPass(),
        new StructuredDefaultArgumentOverloadPass(),
        new StructuredComponentwiseVectorPass(),
        new StructuredEulerAnglesPass(),
        new StructuredCopyCoalescePass(),
        new IfJoinResugarPass(IfJoinMode.TailMerge),
        new IfJoinResugarPass(),
        new StructuredRepeatedGuardPass(),
        new ConditionMergePass(),
        new StructuredContinueGuardInvertPass(),
        new StructuredLoopCounterPass(),
        new StructuredStringSwitchPass(),
        new StructuredTailContinuePass(),
        new StructuredConstantConditionPass(),
        new StructuredNextValueWhilePass(),
        new ForLoopResugaringPass(),
        new StructuredZeroTripGuardPass(),
        new StructuredHoistedBoundPass(),
        new InductionRebasePass(),
        new StructuredLoopCounterPass(),
        new StructuredEntryTestedDoWhilePass(),
        new StructuredForIteratorTypingPass(),
        new StructuredConstantConditionPass(),
        new TryFinallyPass(),
        new StructuredSingleStatementReceiverPass(),
        new StructuredEnumeratorLoopPass(),
        new StructuredForEachPass(),
        new StructuredUsingPass(),
        new StructuredUnusedAssignPass(),
        new StructuredCxaRethrowPass(),
        new GotoCleanupPass(),
        new StructuredLoopJumpPass(),
        new GotoCleanupPass(),
        new StructuredReduceNestingPass(),
        new StructuredGuardConstantPass(),
        new StructuredIfElseSelectPass(),
        new StructuredRemainderPass(),
        new StructuredComponentwiseVectorPass(),
        new StructuredLerpPass(),
        new ExpressionInliningPass(),
        new ForLoopResugaringPass(),
        new InductionRebasePass(),
        new StructuredForIteratorTypingPass(),
        new StructuredLoopCounterPass(includeLockstepCopies: true),
        new StructuredRemainderPass(),
        new StructuredSelectMemberPass(),
        new StructuredMathfPeriodicPass(),
        new StructuredComponentwiseVectorPass(),
        new StructuredIfElseSelectPass(),
        new StructuredAsCastPass(),
        new StructuredComponentwiseVectorPass(),
        new StructuredUnusedAssignPass(),
        new StructuredLerpPass(),
        new StructuredReturnForwardPass(),
        new StructuredBooleanValuePass(),
        new StructuredEnumLocalTypingPass(),
        new StructuredAliasCopyPass(),
        new StructuredSingleStatementReceiverPass(),
        new StructuredInlinedValueMethodPass(),
        new StructuredValuePropertyWritePass(),
        new StructuredSingleStatementReceiverPass(),
        new IfJoinResugarPass(IfJoinMode.WorkTailMerge),
        new StructuredCollectionInitializerPass(),
        new StructuredUnusedAssignPass(),
        new StructuredRedundantForGuardPass(),
        new StructuredTailContinuePass(),
        new StructuredJoinTempPass(),
        new StructuredElseIfChainPass(),
        new SwitchBoundsGuardPass(),
        RepairLabelScopeStagePass.Instance,
        GotoEliminationStagePass.Instance,
        new StructuredConstantConditionPass(),
        new StructuredLockPass(),
        new ConditionalAssignPass(),
        new ConditionMergePass(),
        new StructuredBitTestPass(),
        new StructuredRangeTestPass(),
        new StructuredImpliedComparisonPass(),
        new StructuredConstantConditionPass(),
        new StructuredIfElseSelectPass(),
        new StructuredDefaultCaseSplitPass(),
        new StructuredRedundantCasePass(),
        new StructuredConstantSinkPass(),
        new StructuredWholeValueCopyPass(),
        new StructuredSelfWritePass(),
        new StructuredUnusedAssignPass(),
        new StructuredEulerAnglesPass(),
        new StructuredSelfWritePass(),
        new StructuredOperatorComponentPass(),
        new StructuredUnusedAssignPass(),
        new StructuredInlinedValueMethodPass(),
        ParameterLocalFusionStagePass.Instance,
        new StructuredCaughtBindingPass()
    ];

    public ImmutableArray<IStructuredResugaringPass> PostNormalizePasses { get; init; } =
        UnifiedPostNormalizePasses;

    /// <summary>
    /// 作用域提升前的去重纯语法糖化趟列表（默认即使用 <see cref="UnifiedSyntacticPasses"/>）。
    /// </summary>
    public ImmutableArray<IStructuredResugaringPass> ResugaringPasses { get; init; } =
        UnifiedSyntacticPasses;
}
