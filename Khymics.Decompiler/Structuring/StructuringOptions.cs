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

public sealed record StructuringOptions
{
    public static StructuringOptions Default { get; } = new();

    public bool EnableResugaring { get; init; } = true;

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
    /// 先代入表达式再认循环：块串成语句序列之后才看得出"定义紧挨使用"，而 <c>for</c> 的形状
    /// （条件里读循环变量、体末步进）也要等那些中间搬运收掉才浮出来。循环变量的基准要等
    /// <c>for</c> 成形、初值进了头部才有得对齐，所以放在最后。
    /// </summary>
    public ImmutableArray<IStructuredResugaringPass> ResugaringPasses { get; init; } =
    [
        // 调用处 byref 实参的 ref / out / in 按被调方法 metadata 的形参属性定：后面的死写、定值分析都看这个方向。
        new StructuredByRefDirectionPass(),
        // 只经一个字段读写的值类型局部其实就是那个字段（一格栈装过枚举也装过 int、q0 定成 Rect 却只算第一条 lane）：要在汇合的两次赋值并成选择之前。
        new StructuredSoleMemberLocalPass(),
        // 区域归约切出来的 goto 若落点正是所在循环的出口 / 下一圈，先写回 break / continue：后面几趟会用「把目标抄进 goto 处」
        // 消 goto，循环之后的收尾就被抄进循环体多出一份。支配树产物跳过这一趟（它的 break / continue 留到最后才写回）。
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
        // 逐字段抄满整个值类型（q.x = r.x; … q.w = r.w;）写回 q = r：先收成整颗赋值，内联才把它们当一次拷贝。
        new StructuredWholeValueCopyPass(),
        new RegisterMotionPass(),
        // 缓存读折成 lambda 之后剩下的判空（f = (i) => …; if (f == null) f = (i) => …;）恒假，删掉才代得回使用点。
        new StructuredConstructedNullTestPass(),
        new ExpressionInliningPass(),
        new StructuredUnknownLoadPass(),
        // LLVM 为符号扩展寻址留下的高半字计数器（`w = (long)i << 32; … a[w >> 32] …; w += 1L << 32`）写回 int 计数器：
        // 之后的循环与归纳变量识别看到的才是普通的 `i++`。
        new StructuredHighWordCounterPass(),
        // 语义层没对上的内联 List<T>.Add（值的计算夹在中间、快路径按字段写槽）：这里已在同一块里，收成 R.Add(x)。
        new StructuredInlineListAddPass(),
        new ConditionalAssignPass(),
        // 换名 / 洞的尾巴合并不受闸门检查，单独先跑；IfJoin 只合严格相同的尾巴。
        new TailMergePass(),
        new IfJoinResugarPass(),
        // φ 恒等拷贝臂：if (x != null) y = x; else y = E; → y = x ?? E。
        new NullCoalesceAssignPass(),
        new SwitchJoinBreakPass(),
        new BooleanConjunctAssignPass(),
        new MathRoundResugarPass(),
        new ConditionMergePass(),
        new StructuredHasParentUnsafePass(),
        new GotoCleanupPass(),
        new IfReturnInvertPass(),
        // invert 之后才是 if (a) { if (b) 工作 }，再合成 &&。
        new ConditionMergePass(),
        new StructuredHasParentUnsafePass(),
        // 两个返回并成 `return flag` 的循环拆回 `if (c) break; … return 常量`，下面的 while / for 才认得出循环条件。
        new StructuredMergedReturnSplitPass(),
        // if (n <= k) { do S while (n < k+1) } 就是源码 while (n < k+1)。
        // 先收成 while，后面的 for 才能看见入口测试。
        new StructuredGuardedDoWhilePass(),
        // while 的加宽副本 + 字段+1 latch：写回字段，避免丢掉的 str 变成死循环。
        // async / 迭代器循环：提升字段 + 寄存器副本两个计数器收成一个，体尾 i = i + 1，后面的 for 才认得出。
        new StructuredInductionCopyMergePass(),
        // 摊成 goto 的 counted for：体末 i=t+1 / i++ 再 if (i<n) goto 头。
        new StructuredGotoLatchLoopPass(),
        // 循环头上的读被循环旋转拆成「循环前一份 + 回边一份」：合回循环头（DataAds data = DataAds.data; while (true) { …; data = DataAds.data; }）。
        new StructuredLatchReloadPass(),
        // 出口在中段的 while (true)（先算好下一个下标、测完再拷回）：出口挪到体末，下一值临时量收回 i = i + 1。
        new StructuredMidTestLoopPass(),
        // 循环头上的出口写回循环条件：while (true) { if (i >= n) return true; …; if (bad) break; i++; } return false;
        // → while (i < n) { …; if (bad) return false; i++; } return true;（之后的 for 识别接着收成 for）。
        new StructuredExitHeadLoopPass(),
        // 出口测试前两条后继共有、被提上来的那句放回两边（ParticleManager.Awake），下面的头部读值才认得出。
        new StructuredHoistedExitStatementPass(),
        // 先读后测的 while (true) { v = e; if (C(v)) break; … }：e 代进条件、体开头与循环后各抄一份读（FortuneManager.NewDayEvent）。
        new StructuredHeadReadLoopPass(),
        // 出口是 return 的 while (true)：落到「循环后紧接 return E」的 break 写成 return E；体末 if (c) continue; return R 写成 if (!c) break、
        // return R 挪到循环后——下面的 do-while / for 识别才认得出（UINavbar.GetItemCenterX 的计数循环带早退）。
        new StructuredLoopReturnExitPass(),
        // 缓存进局部、调用之后 / 回边上重读的字段读收回原读：上界是 `this.items.Length` 而不是那份拷贝，下面的 for 才认得出。
        new StructuredReloadedReadPass(),
        new ForLoopResugaringPass(),
        // for 识别把 while (true) { …; if (!c) break; } 收成的 do-while 里，首轮测试在入口处必定成立（守卫 / 初值推得出）的就是 while；
        // 守卫与首轮测试说的是同一件事时连守卫一起去掉，初值与循环落进同一块，下面第二次 for 识别才收得成 for。
        new StructuredEntryTestedDoWhilePass(),
        // latch-for 才把 switch 共享尾巴收进循环体，早趟 GotoCleanup 看不见。
        new StructuredSharedGotoTailPass(),
        // for 体里的自回边：L: 守卫; goto L，出口 continue 外层。
        new StructuredSelfGotoWhilePass(),
        // 空范围 if 里的 goto L 而 L 是刚收好的 for：只搬这一处，
        // 不跑完整 skip-goto 反转。
        new StructuredPrologueLoopPass(),
        // 栈着色共用一个栈槽的结构体局部按定义网拆开（整颗赋值是新值）：拆出来的单次定义才内联得掉，方法头也不用为它写 default。
        new StructuredValueWebSplitPass(),
        // 拆出来的每张网按用法定型：整值只当 Vector3 形参用、字段按布局对得上的 Quaternion 槽就是 Vector3。
        new StructuredValueRetypePass(),
        // 内联掉的平凡构造器写回 new：v = default; v.x = a; v.z = c; → v = new Vector3(a, 0f, c)（按用法定型之后，类型才对）。
        // 方法头的清零先沉到第一次用的地方（常在 if 臂里），清掉多余零写与紧邻覆写后再收嵌套/外层构造调用。
        new StructuredZeroInitSinkPass(),
        new StructuredZeroedFieldStorePass(),
        new StructuredOverwrittenStorePass(),
        new StructuredTrivialConstructionPass(),
        // 整颗赋值紧跟着改写其中一个字段（HFA 的 x/y 整写、z 补写）：T = new V(a, b, c); T.z = d → T = new V(a, b, d)；T = E; T.f = E.f 删后一句。
        new StructuredConstructionOverwritePass(),
        // 引用类型 x = new T(); x.f = a; x.P = b; → x = new T { f = a, P = b }（值类型由上面那趟收）。
        new StructuredObjectInitializerPass(),
        // 收成整颗赋值之后复用栈槽的每次构造各是一张网，拆开后下面的内联才能把它们代进使用点（dict.Add(k, new T { … })）。
        new StructuredValueWebSplitPass(),
        new ExpressionInliningPass(),
        // 合成一个寄存器的下标偏移（index = i + 1; … a[index] … b[index]）写回下标；排到体中间的步进沉到体尾，后面的 for 才收得成 i += 3。
        new StructuredIndexOffsetPass(),
        new InductionRebasePass(),
        // 字节偏移游标写回下标（for (i = 32; i != 160; i += 8) … [(i - 32) / 8] → for (j = 0; j < 16; j++) … [j]），LFTR 的 != 写回 <。
        // 与下标并行走的字节偏移（p = 32; i = -1; … i++; … arr[(p - 32) / 24] … p += 24）写回 arr[i]。
        new StructuredPairedInductionPass(),
        // 没有伙伴下标的字节偏移计数器（for (j = 0; j != 128; j += 8) … [j / 8]）换回元素下标。
        new StructuredScaledCounterPass(),
        // 守卫证明 n ≥ 初值时 LFTR 的 i != n 写回 i < n（for (long i = 0L; segments != i; i++)，前面有 if (segments < 1) return;）。
        new StructuredGuardedLoopTestPass(),
        // for 循环里与下标并行的元素指针（p = arr + 32; … p[0] … p += 元素宽）写回 arr[i]。
        // 换名 / 洞的尾巴合并不受闸门检查，单独先跑；IfJoin 只合严格相同的尾巴。
        new TailMergePass(),
        new IfJoinResugarPass(),
        new NullCoalesceAssignPass(),
        // IfJoin 把两臂共同的前缀提出来之后，for 的入口守卫才是单臂的 if (len >= 1) { for (i = 0; i < len; i++) … }
        //（Car.FixedUpdate：之前是 if (len < 1) { a = 0; } else { a = 0; for … }），再收一轮 for。
        new ForLoopResugaringPass(),
        // 入口测试必过的 do-while 写成的 while 到这一轮才成 for：LFTR 的 i != n 在这里写回 i < n（TrackTerrain.BuildMesh 的
        // `for (; num7 != num12; num12++)`，num7 = Math.Max(1, num4)）；零次守卫要看 < 形，排在它前面。
        new StructuredGuardedLoopTestPass(),
        // for 成形之后，旋转留下的零次守卫（if (n < 1) return 0; … for (i = 0; i < n; …) … return num;，num 初值 0）才认得出来。
        new StructuredZeroTripGuardPass(),
        // IfJoin 把只读 load 钻石拆开之后，条件里的 load.unknown 才挨着
        // 父块的数组赋值。再折一轮 Length / [i]，不绑脚本。
        new StructuredUnknownLoadPass(),
        new StructuredImplicitNullCheckPass(),
        // jump table 复用寄存器时，比较残留成错误类型的 live-in。
        // Length if 摊平之后，select 和 arr[i] = const 才挨着。
        // 整元素写回之后，值类型下一字常被收成 arr[i+1] = live-in。
        // helper 折完后的空 once-flag：语义层不改共享尾的可达性，这里摊。
        // this / 局部类型齐了之后，相邻字段的 store.compound 再认一次。
        // 值类型按字段打进丢失栈槽、汇合后又收成 default(T) 的往返。
        new StructuredLostStackSlotPass(),
        // fallback 里每臂一个 try+goto 落地点，收成源码那个 try/catch。
        new StructuredLandingPadCatchPass(),
        // 刚定名的虚调用的 byref 实参方向。
        new StructuredByRefDirectionPass(),
        // 各出口抄进来的 leave 目标分派（num = 5; … if (num == 6)）先按直线常量定掉，各出口前才只剩那份 F。
        new StructuredStraightConstantBranchPass(),
        // catch-all + 再抛 + 正常路上同一份 F → try/finally。
        new TryFinallyPass(),
        // 后面的 if/for/内联会把 switch 和汇合标签重新摆到同一层，
        // 或把已经收成 break 的汇合又写成 goto。最后再认一次。
        new SwitchJoinBreakPass(),
        new GotoCleanupPass(),
        // 汇合/内联可能把同一条 void 调用再抄进已经含这次调用的臂。
        new StructuredDuplicatedCallPass(),
        // GetValues 查找循环成形之后，才能给 switch case 补枚举定型。
        new StructuredEnumSwitchPass(),
        // 剥完 value__ 之后，包着 switch 的 jump table 上界 if 才能对上选择子。
        new SwitchGuardHoistPass(),
        new SwitchBoundsGuardPass(),
        // 计数 for 的 Conflict 迭代器收成整数，步进才能写成 i++。
        new StructuredForIteratorTypingPass(),
        // 只当下标用的 `long num = (long)task` 收成 int（il2cpp 的下标就是 int，sxtw 只是寻址）；单次使用的随后内联掉。
        new StructuredIndexLocalTypingPass(),
        // typeof(System.Enum).ToString 收成查找下标 / 枚举选择子。
        // 互斥臂里的局部拆开，normalize 才不会提到 switch 前写 default。
        new StructuredExclusiveArmLocalSplitPass(),
        new ExpressionInliningPass(),
        // 已被 switch 吃掉的 jump table 上界 compare。
        // 值类型先 new/Default 再 .ctor 收成一次 new T(args)。
        // 必须在哨兵之前：new 要落在 .ctor 原处，后面的 fcmp 才看得到到达定义。
        new StructuredValueCtorReplayPass(),
        // 常量池复用的 `double num = 500.0` 回填成字面量。
        new StructuredConstantLocalPropagationPass(),
        // 常量代进条件之后：leave 目标分派剩下的 `if ((uint)13 <= 13)`、已证不为空再判空，按真值只留一臂。
        new StructuredConstantConditionPass(),
        // a = new T[n]; a[0..n-1] = … 收成 new T[] { … }；元素表达式此时已内联到位，
        // 紧接的内联再把单次使用的初始化器送进调用实参。
        new StructuredArrayInitializerPass(),
        new ExpressionInliningPass(),
        // NZCV 上的 fcmp + INT_MIN 哨兵收成 (int)x。
        // 放在内联之后：+Inf 被代进 select 之后才看得出位型/double。
        // 同一寄存器先装值类型再装 ToString 时拆开，后面才能按 string 内联。
        new StructuredSequentialTypeSplitPass(),
        // 无副作用的转换 / 纯读不能单独成句。
        new StructuredDiscardedValuePass(),
        // 枚举装箱被收成 new T(ABI 残留) 时折回底层值。必须在
        // Unused 之前，后面的 live-in / Default 局部才成未读。
        new StructuredEnumBoxPass(),
        // 枚举形参上的未绑定 live-in（ARM64 的 wzr）收成默认 0。
        // 必须在 Unused 之前，折完的 xN = unknown 才能删。
        new StructuredUnboundEnumArgumentPass(),
        // 已绑定调用尾部的 W 寄存器残留（整宽掩码 / 与 0 比较）。
        // 必须在 Unused 之前，抄残留的局部才成未读。
        // 65535 & char 是空操作。必须在 Unused 之前，拷贝局部才成未读。
        new StructuredWidthMaskPass(),
        // default(T) + t.f = x.f + (U)t：整颗值类型拷贝只剩字段。
        // 必须在 Unused 之前，折完的 default / 字段写才成未读。
        new StructuredProjectedValueCopyPass(),
        // 剥 typeof(T)(local) 的多余实参，再删从未读过的纯赋值。
        new StructuredUnusedAssignPass(),
        // 删完之后体空了的 try：catch 的处理器到不了，finally 的就是那几句。
        new StructuredEmptyTryPass(),
        // 从没被读过的值类型局部连同写它字段的几句（Unused 把字段写当成读）。
        new StructuredDeadStructLocalPass(),
        // 值类型局部上读不到的字段写（`.locals init` 清零折成的逐字段写 0，之后先被 out 实参整颗写掉才读）。
        new StructuredDeadFieldStorePass(),
        // 紧接着就被整颗盖掉的字段写（重叠拷贝落下的 `keys[0].m_OutWeight = k.m_OutWeight; keys[0] = k;`）。
        new StructuredOverwrittenStorePass(),
        new ExpressionInliningPass(),
        // 单精度取整写回 Mathf（frintm s → Mathf.Floor、内联的 RoundToInt → Mathf.RoundToInt）；内联之后转换和取整才在同一棵表达式里。
        new StructuredUnityRoundingPass(),
        // Clamp 与 Floor 都收回之后，内联的 Mathf.Repeat / DeltaAngle 写回去（SmoothDampAngle 要等后段内联把 DeltaAngle 代进去）。
        new StructuredMathfPeriodicPass(),
        // 单次使用已经内联完，剩下的 t = x+y; x = t; 用(t) 收成 x += y; 用(x)。
        new StructuredCopyCoalescePass(),
        // 内联之后可能再露出一次 get_Chars 的宽度掩码。
        new StructuredWidthMaskPass(),
        // 内联之后无 else 的 if 才和后面的兄弟句对得上同一份尾巴。
        // ExclusiveArmSplit 已经跑过，这里不再拆局部。
        // 换名 / 洞的尾巴合并不受闸门检查，单独先跑；IfJoin 只合严格相同的尾巴。
        new TailMergePass(),
        new IfJoinResugarPass(),
        new ConditionMergePass(),
        new StructuredHasParentUnsafePass(),
        // 额度未满的包着走：if (n <= k) { 工作; n++; } 收尾 → 早退。
        // 必须在最后一次 IfJoin 之后，否则汇合会把早退再并回去。
        new StructuredContinueGuardInvertPass(),
        // 汇合后 list.Clear() 与 Array.Clear(_items) 才是兄弟句。
        // 内联之后的 default / continue 尾巴才是相等级联的叶子。
        new StructuredSharedGotoTailPass(),
        new StructuredSelfGotoWhilePass(),
        // 相等级联 / 二分树的相等叶子收成 switch。区间叶子不动。
        new StructuredEqualitySwitchPass(),
        // 同一选择子被关系枢轴劈开的两张 switch 合成一张。
        new StructuredPivotSwitchMergePass(),
        // 整棵二分查找树（关系枢轴 + 相等叶 + 小 switch，叶子各自 return）按值域收成一张 switch。
        new StructuredDecisionTreeSwitchPass(),
        // 收树把共享尾巴抄进了每个 case（`x = Instance; k = 3728; return x.Get(k)`）：同一个局部在各臂各定义一次，按臂拆开才代得回去。
        new StructuredExclusiveArmLocalSplitPass(),
        new ExpressionInliningPass(),
        // if (x == C) { x = C; } 是汇合边抄立即数。
        new StructuredDominatedIdentityAssignPass(),
        // 枢轴合并之后，phi 临时量上的 Default 才成未读。
        new StructuredUnusedAssignPass(),
        // `: this(other != null ? other.a : -1f)` 的三目编成了 if/else 给局部赋值：局部提不进构造初始化器。
        new StructuredConstructorChainArgumentPass(),
        // 方法在运行时才选定的委托构造（各分支赋方法指针、汇合处 new D(this, x)）分到每个方法上。
        new StructuredDelegateMethodChoicePass(),
        // 整字加载的 Nullable<T>：hasValue 在第一字节（il2cpp 2020–6000）。
        new StructuredNullablePackedComparePass(),
        // 汇合下标只被赋过整数时收成 int。
        new StructuredIntegerJoinTypingPass(),
        // LLVM 加宽成 64 位的 int 计数器收回 int（(int)num < arr.Length → num < arr.Length）。要在汇合定型之后，那里定成整数的局部也算。
        new StructuredWidenedCounterPass(),
        // 改基 / 内联代进来的叠加常数偏移合成一个（i - 1 + 1 → i）；类型都定了之后再合，同宽才合。
        new StructuredConstantOffsetFoldPass(),
        // 只看真假的 0 / 1 值写回 bool：(E & 1) != 0 写回 E，定义全是布尔值、出现全在只看真假的位置上的整数局部定成 bool。
        new StructuredBooleanValuePass(),
        // 值是枚举、按寄存器定成整数的局部定成那个枚举（return (TaskState)num → num 本身就是 TaskState）。
        new StructuredEnumLocalTypingPass(),
        // switch (E) 之后的 (x - C) 区间检查：C 收成 E 的成员。
        new StructuredEnumRangeCheckPass(),
        // 方法头的清零占位挪到第一次用到它的地方（声明跟着走），紧跟整颗赋值的直接删。
        new StructuredZeroInitSinkPass()
    ];
}
