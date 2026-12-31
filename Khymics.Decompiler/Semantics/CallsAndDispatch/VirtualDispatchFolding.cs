using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record VirtualDispatchFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 IL2CPP 虚/接口方法分发的内联代码折回一次方法调用。
///
/// 源码里一句 <c>obj.M()</c>，codegen 会展开成：读 <c>obj-&gt;klass</c>，再从
/// <c>klass-&gt;vtable[slot]</c> 取出 <c>VirtualInvokeData</c> 去 <c>blr</c>。
/// 接口调用还会先遍历 <c>interfaceOffsets</c> 或走运行时 helper。照实翻译就是
/// 几句 <c>load.unknown</c> 加一句 <c>call.indirect</c>。
///
/// 具体类型上的虚调用槽号是编译期常量，按接收者静态类型 + metadata <c>slot</c>
/// 定名。接口派发另走快/慢路径：慢路径的 resolve 调用给出接口类型与 interface slot；
/// 快路径从 interfaceOffsets 循环与 methodPtr 地址反推。任一环节对不上就整体不折叠。
/// </summary>
public sealed partial class VirtualDispatchFolding
{
    private VirtualDispatchFolding()
    {
    }

    private const string MetadataTypePrefix = "metadata.type:";

    /// <summary>
    /// 一次接口派发要折叠掉的「事实」。慢路径（无 interfaceOffsets 的兜底 helper）能给全四项；
    /// 快路径（遍历 klass-&gt;interfaceOffsets 的循环）里没有那条 resolve 调用，但 receiver、
    /// 接口类型、slot 这三样在循环条件与 methodPtr 计算里都以编译期常量形式出现，一样确凿。
    /// 拿不到 slot 的快路径（比如 slot 只藏在 methodPtr 的地址常量里、且没有 metadata.type
    /// 佐证接口）不折叠——宁缺毋滥。
    /// </summary>
    private sealed record DispatchTarget(
        SemanticExpression Receiver,
        string InterfaceFullName,
        int Slot,
        ImmutableArray<SemanticExpression> UserArguments,
        TypeKey? Closed = null);

    /// <summary>IL2CPP_TRACE_PHASES=1：各子步耗时。</summary>
    private static readonly bool TracePhases = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";

    public static VirtualDispatchFoldingResult Apply(
        SemanticMethod method,
        IVirtualDispatchResolver? resolver,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (resolver is null)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var clock = System.Diagnostics.Stopwatch.StartNew();
        void Lap(string name)
        {
            if (TracePhases)
            {
                Console.Error.WriteLine($"[dispatch {name}] {clock.ElapsedMilliseconds}ms");
            }

            clock.Restart();
        }

        method = NormalizeGenericVirtualLookups(method);
        var run = new VirtualDispatchFolding
        {
            t_contextType = method.Method.DeclaringType,
            t_instanceFields = resolver.InstanceFields,
            t_pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, resolver.InstanceFields),
            t_coreLib = SemanticLayoutHelper.CoreLibAssembly(method, resolver.InstanceFields),
            t_registerDefinitions = CollectRegisterDefinitions(method),
            t_registerParameters = RegisterValueParameters(method, abi)
        };
        // 接口槽查询（慢路径）的结果会被当 invoke data 读；invoker 的结果就是方法返回值。invoker 要先定名：
        // 同一 (对象, 接口, 槽) 的内联派发折叠时，会把「实参相同的查询」当成它自己的簿记删掉（冷路径上 abTests.Count 就这样丢了）。
        var invokers = run.FoldInterfaceInvokers(method, resolver, abi);
        var core = run.ApplyCore(invokers.Method, resolver, abi, Lap);
        return core with { Folded = core.Folded + invokers.Folded };
    }

    /// <summary>当前这趟派发折叠所在方法的声明类型（按字段布局认两格寄存器值时作泛型上下文）。</summary>
    private TypeKey? t_contextType;

    /// <summary>按值传进来、装在通用寄存器里的值类型形参（见 <see cref="IsFirstRegisterWord"/>）。</summary>
    private HashSet<int>? t_registerParameters;

    /// <summary>
    /// 声明成按值传的值类型形参里，整颗装在通用寄存器里的那些（AAPCS64 C.12–C.14：不超过 16 字节、不是 HFA 的聚合按字装进连续的通用寄存器）。
    /// 按引用传的（ref / out / in，声明类型是 byref）、值类型方法的 this、体积量不出或还带着没绑定类型形参的（共享实现按指针传）都不算：
    /// 那些形参在寄存器里是地址。
    /// </summary>
    private static HashSet<int>? RegisterValueParameters(SemanticMethod method, IAbiLayoutClassifier? abi) =>
        abi is null
            ? null
            :
            [
                .. method.Parameters
                    .Where(parameter => parameter.Index >= 0
                        && parameter.Type is TypeConstraint.ManagedValue { Type: var key }
                        && AbiTypeKeys.IsFullyBound(key)
                        && abi.TryClassifyValueTypeReturn(parameter.Type) is { IsHomogeneousFloatingAggregate: false, Size: > 0 and <= 16 })
                    .Select(parameter => parameter.Index)
            ];

    /// <summary>
    /// <paramref name="argument"/> 所在的那个寄存器里装的就是 <paramref name="receiver"/>：IR 用裸的形参代表「装在寄存器里的值类型形参」的第 0 个寄存器字，
    /// 而接收者是它偏移 0 上那个引用字段——同一个寄存器里的同一个指针（<c>StructMultiKey&lt;Type, NamingStrategy&gt; key</c> 的 x0 就是 <c>key.Value1</c>）。
    /// </summary>
    private bool IsFirstRegisterWord(SemanticExpression argument, SemanticExpression receiver, TypeKey context) =>
        argument is SemanticExpression.Parameter { Index: var index, Type: TypeConstraint.ManagedValue { Type: var structure } }
        && t_registerParameters?.Contains(index) == true
        && receiver is SemanticExpression.Field
        {
            IsStatic: false,
            Type: TypeConstraint.ManagedReference,
            Receiver: SemanticExpression.Parameter { Index: var holder }
        } field
        && holder == index
        && t_instanceFields?.FindInstanceField(structure, 0, context) is { } first
        && FieldKey.TokenCompatibleEquals(first.Key, field.Key);

    /// <summary>当前这趟派发折叠用的字段表（两寄存器复合实参按字段布局打包要用）。</summary>
    private IInstanceFieldLookup? t_instanceFields;

    private int t_pointerSize = 8;

    private string t_coreLib = "mscorlib.dll";

    private string CoreLibAssemblyName() => t_coreLib;

    private InterfaceDispatchFacts? EffectiveVtableLayout(IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is { Vtable: > 0 } explicitLayout)
        {
            return explicitLayout.InterfaceOffsetPairSize > 0
                ? explicitLayout
                : explicitLayout with { InterfaceOffsetPairSize = 2L * t_pointerSize };
        }

        var staticLookup = resolver as IStaticFieldLookup ?? resolver.InstanceFields as IStaticFieldLookup;
        if (staticLookup?.VtableDisplacement is { } vtableDisp and > 0)
        {
            return new InterfaceDispatchFacts(
                InterfaceOffsetsCount: 0,
                InterfaceOffsets: 0,
                Vtable: vtableDisp,
                InterfaceOffsetPairSize: 2L * t_pointerSize);
        }

        return null;
    }

    private VirtualDispatchFoldingResult ApplyCore(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        Action<string> Lap)
    {
        var vtableLayout = EffectiveVtableLayout(resolver);
        var direct = FoldDirectVirtualCalls(method, resolver, abi);
        method = direct.Method;
        var folded = direct.Folded;
        method = CollapseLazyVtableGuards(method, vtableLayout, ref folded);
        Lap("direct");
        TraceStep("direct", method);

        var selectSlots = SpecializeSelectMergedDispatchSlots(method, resolver, abi);
        method = selectSlots.Method;
        folded += selectSlots.Folded;

        // 两个接口方法（或异构接口 + 虚方法）共用一段 `+vtable; ldp; blr` 时，先按到达槽拆开再收。
        // 不拆的话 FindFastPathSlot 只能给出一个槽，整段会放弃，方法退成 Goto。
        var shared = SpecializeSharedInterfaceTails(method, resolver, abi);
        method = shared.Method;
        folded += shared.Folded;
        // 普通虚调用的同一种尾部合并：各臂从 vtable 取不同的槽、跳进同一个 blr。
        TraceStep("sharedInterfaceTails", method);
        var sharedVirtual = SpecializeSharedVirtualTails(method, resolver, abi);
        method = sharedVirtual.Method;
        folded += sharedVirtual.Folded;
        Lap("sharedTails");
        TraceStep("sharedVirtualTails", method);

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var callBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(callBlock.Id))
            {
                continue;
            }

            var plan = TryPlanGenericVirtualDispatch(
                    method, callBlock, blocks, predecessors, singleAssignments, assignments, resolver, abi)
                ?? TryPlanInterfaceDispatch(
                    method, callBlock, blocks, predecessors, singleAssignments, assignments, resolver, abi);
            if (plan is null)
            {
                continue;
            }

            var overlaps = plan.Rewrites.Keys.Any(rewritten.ContainsKey);
            if (overlaps)
            {
                continue;
            }

            foreach (var (id, block) in plan.Rewrites)
            {
                rewritten[id] = block;
            }

            folded++;
        }

        Lap("interfacePlans");
        var current = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        TraceStep("interfacePlans", current);
        current = FoldInterfaceMethodPointers(current, resolver);
        TraceStep("methodPointers", current);
        var groups = FoldDelegateMethodGroups(current, resolver);
        Lap("methodGroups");
        var skipped = SkipDeadMethodGroupDispatch(groups.Method);
        Lap("deadGroups");
        var invokers = FoldInterfaceInvokers(skipped.Method, resolver, abi);
        Lap("invokers");
        TraceStep("invokers", invokers.Method);
        // 共享尾巴拆开之后，interfaceOffsets 搜索还可能留着：clang 常把
        // obj->klass 写成字段、blr 写成局部拷贝，第一趟按 ReceiverKey 对不上。
        // 命名接口调用已经在了，按别名再收一次搜索循环。
        var leftover = SkipRemainingOffsetSearches(invokers.Method, resolver);
        Lap("offsetSearches");
        // 直接调用已经定名之后，interfaceOffsets 搜索两边汇到同一次调用，
        // 算出来的 vtable 指针没有人读。搜索本身不是源码。
        var collapsed = CollapseReconvergedInterfaceSearches(leftover.Method, resolver);
        var collapsedMethod = CollapseLazyVtableGuards(collapsed.Method, vtableLayout, ref folded);
        Lap("reconverged");
        var lambdas = FoldLambdas(collapsedMethod, resolver, abi);
        Lap("lambdas");
        return new VirtualDispatchFoldingResult(
            lambdas.Method,
            folded + groups.Folded + skipped.Folded + invokers.Folded + leftover.Folded + collapsed.Folded + lambdas.Folded);
    }

    private static VirtualDispatchFoldingResult FoldLambdas(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        var folded = 0;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Lambda lambda)
            {
                return expression;
            }

            var graph = lambda.Graph;
            if (graph is not null)
            {
                var graphResult = Apply(graph, resolver, abi);
                if (graphResult.Folded > 0)
                {
                    graph = graphResult.Method;
                    folded += graphResult.Folded;
                }
            }

            var body = lambda.Body;
            if (!body.IsDefaultOrEmpty)
            {
                var synthetic = new SemanticMethod(
                    method.Method,
                    true,
                    lambda.Type,
                    lambda.Parameters)
                {
                    EntryBlockId = 0,
                    Abi = method.Abi
                };
                synthetic.AddBlock(new SemanticBlock(0, body, ImmutableArray<int>.Empty));
                synthetic.Locals.CopyFrom(method.Locals);
                var bodyResult = Apply(synthetic, resolver, abi);
                if (bodyResult.Folded > 0)
                {
                    folded += bodyResult.Folded;
                    if (bodyResult.Method.Blocks.Count == 1)
                    {
                        body = bodyResult.Method.Blocks[0].Statements;
                    }
                    else
                    {
                        body = ImmutableArray<SemanticStatement>.Empty;
                        graph = bodyResult.Method;
                    }
                }
            }

            return ReferenceEquals(graph, lambda.Graph) && ReferenceEquals(body, lambda.Body)
                ? lambda
                : lambda with { Body = body, Graph = graph };
        });

        return new VirtualDispatchFoldingResult(mapped, folded);
    }

    /// <summary>IL2CPP_TRACE_VDSTEP=局部号：派发折叠每个子步之后打印给这个局部赋值的语句（查是哪一步把调用绑成了什么）。</summary>
    private static readonly int? s_traceStepLocal =
        int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_TRACE_VDSTEP"), out var stepLocal) ? stepLocal : null;

    private static void TraceStep(string step, SemanticMethod method)
    {
        if (s_traceStepLocal is not { } local)
        {
            return;
        }

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == local)
                {
                    var text = SemanticDump.Statement(statement);
                    Console.Error.WriteLine($"[vdstep {step}] B{block.Id}: {(text.Length > 260 ? text[..260] : text)}");
                }
            }
        }
    }

    /// <summary>
    /// <c>InterfaceFuncInvokerN&lt;R, …&gt;::Invoke(slot, itf, obj, args…)</c> / <c>InterfaceActionInvokerN</c>：il2cpp 把"查接口槽 + blr"
    /// 包在一个模板函数里，调用点只剩一次 <c>bl</c>，结果就是接口方法的返回值。helper 绑定按体认出它（查完经方法指针 <c>br</c> / <c>blr</c>
    /// 过去，<see cref="SemanticExpression.RuntimeIntrinsic.CallsResolvedMethod"/>），实参已按 (obj, itf, slot, …) 规范化：直接按 (接口, 槽) 定名，
    /// 剩余实参就是方法实参。交回 invoke data 的查询（同一调用协议、体里 <c>ret</c>）不在此列——以前按「结果有没有被当基址读」分，
    /// 查询的读被别的趟删掉之后就被折成一次接口调用（trench LTDescr 循环里 MoveNext 调两次）。
    /// </summary>
    private VirtualDispatchFoldingResult FoldInterfaceInvokers(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                SemanticExpression.Call? TryRewriteInvoker(SemanticExpression.RuntimeIntrinsic invoker)
                {
                    if (invoker is not
                        {
                            Name: "call.unknown",
                            Operation: RuntimeOperation.Interface,
                            Arguments.Length: >= 3
                        }
                        // invoker 的身份由 helper 绑定按体定（查完经方法指针跳过去的才是）；没这个身份的是交回 invoke data 的查询，
                        // 它的结果没人当基址读只说明那次调用已经改写或被别的趟删了读，不是「这是一次接口调用」。
                        || !invoker.CallsResolvedMethod
                        || InterfaceOf(invoker.Arguments[1], singleAssignments, assignments) is not { } named
                        || SmallConstant(invoker.Arguments[2]) is not { } slot
                        || resolver.ResolveInterfaceMethod(named.Name, slot, method.Method.DeclaringType) is not { } resolved
                        || resolved.IsStatic == true)
                    {
                        return null;
                    }

                    var info = Inflate(resolved, named.Closed);

                    var receiver = invoker.Arguments[0];
                    var remaining = invoker.Arguments.Length > 3
                        ? invoker.Arguments.RemoveRange(0, 3)
                        : [];
                    var extras = CollectFramePassedAggregates(method, block, index, singleAssignments, abi);
                    if (BindPackedUserArguments(remaining, info, singleAssignments, abi, extras)
                        is not { } arguments
                        || arguments.Length != info.ParameterCount)
                    {
                        return null;
                    }

                    return new SemanticExpression.Call(
                        info.Method,
                        info.Name,
                        receiver,
                        arguments,
                        CallDispatch.Interface,
                        info.ReturnType ?? invoker.Type,
                        invoker.Evidence,
                        info.ParameterTypes,
                        StructureReturn: IndirectResultAbi.Admit(info.ReturnType, invoker.StructureReturn, abi));
                }

                // 顶层 Assign / Expression 保持同步更新结果局部类型；同时支持 Return（尾调用返回）或被 cast/abi.return_cast 包裹的接口 invoker。
                var topValue = statement switch
                {
                    SemanticStatement.Assign { Target: SemanticExpression.Local } assign => assign.Value,
                    SemanticStatement.Expression expression => expression.Value,
                    _ => null
                };
                if (topValue is SemanticExpression.RuntimeIntrinsic topInvoker
                    && TryRewriteInvoker(topInvoker) is { } topCall)
                {
                    statements[index] = statement switch
                    {
                        SemanticStatement.Assign assign => assign with
                        {
                            Target = assign.Target is SemanticExpression.Local local && topCall.Type is not TypeConstraint.Unknown
                                ? local with { Type = topCall.Type }
                                : assign.Target,
                            Value = topCall
                        },
                        SemanticStatement.Expression expression => expression with { Value = topCall },
                        _ => statement
                    };
                    changed = true;
                    folded++;
                    continue;
                }

                var localFolded = 0;
                var mapped = SemanticExpressionMap.Map(
                    statement,
                    expression => expression is SemanticExpression.RuntimeIntrinsic nestedInvoker
                        && TryRewriteInvoker(nestedInvoker) is { } nestedCall
                            ? (localFolded++ >= 0 ? nestedCall : nestedCall)
                            : expression);
                if (localFolded > 0)
                {
                    statements[index] = mapped;
                    changed = true;
                    folded += localFolded;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 具体类型上的虚调用：<c>klass = obj-&gt;klass; blr klass-&gt;vtable[slot]</c>。
    /// 没有 interfaceOffsets 循环，槽号是编译期常量，按接收者静态类型 + metadata
    /// <c>slot</c> 定名。嵌套在条件里的 <c>call.indirect</c> 也要收——单次使用会被
    /// 前向代换成表达式。代换之后接收者经常不再是局部：字段、
    /// <c>load.unknown(this, off)</c> 都是同一条链，Unity 2022 尤其爱把字段再 load
    /// 一次给 klass、另一次给 <c>x0</c>。
    /// </summary>
    private VirtualDispatchFoldingResult FoldDirectVirtualCalls(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        if (EffectiveVtableLayout(resolver) is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        // 多条经不同类型测试（`x is T1 || x is T2`）进入的公共虚调用尾块（clang 把恰好落在同一 vtable 槽号的调用
        // 尾合并成一次 `blr`，如 `PropertyInfo.GetValue` 与 `FieldInfo.GetValue` 同占 slot 27）：
        // 先按进入边拆成独立尾块，随后的 ApplyTypeFlow 即可把每条边上的接收者精确收窄到 T1 / T2 并解出各自的方法。
        method = SplitTypeTestedVirtualJoins(method, layout, resolver);

        // GetComponent/AddComponent 的声明类型是 Component；源码先 as T / is T
        // 再调 T 上的虚方法。vtable 槽要从 T 往基类走，从 Component 起会先撞上
        // 基类同槽方法。2020–6000 的 isinst 都是 (obj as T) 加判空。
        _narrowedReceivers.Clear();
        method = ApplyTypeFlow(method, resolver.InstanceFields, HierarchyLayout(resolver), _narrowedReceivers);

        var assignments = SingleAssignments(method);
        AddAgreedMultiAssignments(method, assignments, layout);
        var clobberReceivers = ClobberLocalToPriorReceiver(method);
        var joinedLocals = CollectJoinedLocals(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                // 帧上按值传的聚合只在折 call.indirect 时用得上；别的语句不必往回扫整张图。
                var extras = SemanticExpressionWalk.All(statements[index]).Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" })
                    ? CollectFramePassedAggregates(method, block, index, assignments, abi)
                    : [];
                var next = RewriteDirectVirtual(
                    statements[index],
                    method.Method.DeclaringType,
                    layout,
                    assignments,
                    resolver,
                    abi,
                    extras,
                    clobberReceivers,
                    joinedLocals,
                    ref folded);
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assigned,
                        Value: SemanticExpression.Call foldedCall
                    })
                {
                    assignments[assigned.Id] = foldedCall;
                }

                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private SemanticMethod SplitTypeTestedVirtualJoins(
        SemanticMethod method,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver)
    {
        if (method.Blocks.Count < 3
            || method.Blocks.Any(block => block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch))
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }
        }

        var assignments = SingleAssignments(method);
        var nextBlockId = method.Blocks.Select(block => block.Id).DefaultIfEmpty(0).Max() + 1;
        var nextLocalId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var updatedBlocks = new Dictionary<int, SemanticBlock>();
        var appendedBlocks = new List<SemanticBlock>();

        foreach (var join in method.Blocks)
        {
            if (exceptionTargets.Contains(join.Id)
                || join.Statements.IsDefaultOrEmpty
                || join.Statements.Length > 8
                || join.Statements[^1] is not (SemanticStatement.Return or SemanticStatement.Throw)
                || !predecessors.TryGetValue(join.Id, out var incoming)
                || incoming.Distinct().Count() < 2)
            {
                continue;
            }

            var preds = incoming.Distinct().ToArray();
            if (preds.Any(predId => updatedBlocks.ContainsKey(predId)))
            {
                continue;
            }

            // 寻找块内无法在声明类型上解出的直接虚表调用。
            SemanticExpression? targetReceiver = null;
            var targetSlot = -1;
            foreach (var call in join.Statements
                         .SelectMany(SemanticExpressionWalk.All)
                         .OfType<SemanticExpression.RuntimeIntrinsic>()
                         .Where(node => node.Name == "call.indirect" && node.Arguments.Length >= 2))
            {
                if (call.Arguments[0] is not (SemanticExpression.Local or SemanticExpression.Parameter)
                    || !TryDirectVirtualSlot(call.Arguments[^1], call.Arguments[0], layout, assignments, out var slot))
                {
                    continue;
                }

                var declared = ReceiverDeclaredType(
                    call.Arguments[0], method.Method.DeclaringType, assignments, resolver.InstanceFields, resolver as INamedMethodResolver);
                if (ResolveVirtualOnReceiver(call.Arguments[0], declared, slot, resolver) is not null)
                {
                    continue;
                }

                targetReceiver = call.Arguments[0];
                targetSlot = slot;
                break;
            }

            if (targetReceiver is null || targetSlot < 0)
            {
                continue;
            }

            var testedTypes = new List<TypeKey>(preds.Length);
            var ok = true;
            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var pred)
                    || pred.Statements.IsDefaultOrEmpty
                    || pred.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                    || !TryTypeTestedEdge(branch, join.Id, targetReceiver, assignments, out var testedType)
                    || resolver.ResolveVirtualMethodAlongChain(testedType, targetSlot) is null)
                {
                    ok = false;
                    break;
                }

                testedTypes.Add(testedType);
            }

            if (!ok || testedTypes.Distinct().Count() < 2)
            {
                continue;
            }

            // 保留第一条进入边直连原 join 块，其余进入边各自克隆一份带全新局部编号的 join 尾块。
            var definedInsideJoin = join.Statements
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();

            for (var i = 1; i < preds.Length; i++)
            {
                var pred = blocks[preds[i]];
                var branch = (SemanticStatement.ConditionalBranch)pred.Statements[^1];
                var cloneId = nextBlockId++;
                var renames = new Dictionary<int, int>(definedInsideJoin.Count);
                foreach (var localId in definedInsideJoin)
                {
                    renames[localId] = nextLocalId++;
                }

                var clonedStatements = join.Statements
                    .Select(stmt => renames.Count == 0
                        ? stmt
                        : SemanticExpressionMap.Map(
                            stmt,
                            expr => expr is SemanticExpression.Local loc && renames.TryGetValue(loc.Id, out var renamed)
                                ? loc with { Id = renamed }
                                : expr))
                    .ToImmutableArray();
                appendedBlocks.Add(new SemanticBlock(cloneId, clonedStatements, join.ExceptionSuccessors));

                var retargeted = branch.TrueBlock == join.Id
                    ? branch with { TrueBlock = cloneId }
                    : branch with { FalseBlock = cloneId };
                updatedBlocks[pred.Id] = pred with { Statements = pred.Statements.SetItem(pred.Statements.Length - 1, retargeted) };
            }
        }

        if (appendedBlocks.Count == 0)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(updatedBlocks.GetValueOrDefault(block.Id, block));
        }

        foreach (var added in appendedBlocks)
        {
            result.AddBlock(added);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private static bool TryTypeTestedEdge(
        SemanticStatement.ConditionalBranch branch,
        int targetBlockId,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out TypeKey testedType)
    {
        testedType = default;
        var isTrueEdge = branch.TrueBlock == targetBlockId && branch.FalseBlock != targetBlockId;
        var isFalseEdge = branch.FalseBlock == targetBlockId && branch.TrueBlock != targetBlockId;
        if (!isTrueEdge && !isFalseEdge)
        {
            return false;
        }

        var cond = branch.Condition;
        var expectNonNull = isTrueEdge;
        while (cond is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            cond = negated;
            expectNonNull = !expectNonNull;
        }

        SemanticExpression? testedExpr = null;
        if (cond is SemanticExpression.Binary { Operator: "!=" or "==", Left: var left, Right: var right } cmp)
        {
            var cmpNonNull = cmp.Operator == "!=";
            if (IsNullOrZero(right))
            {
                testedExpr = left;
                expectNonNull = expectNonNull ? cmpNonNull : !cmpNonNull;
            }
            else if (IsNullOrZero(left))
            {
                testedExpr = right;
                expectNonNull = expectNonNull ? cmpNonNull : !cmpNonNull;
            }
        }
        else
        {
            testedExpr = cond;
        }

        if (!expectNonNull || testedExpr is null)
        {
            return false;
        }

        var resolved = Unwrap(testedExpr, assignments);
        if (resolved is SemanticExpression.Unary
            {
                Operator: "as",
                Operand: var asOperand,
                Type: TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } asType }
            }
            && SameReceiver(asOperand, receiver, assignments))
        {
            testedType = asType;
            return true;
        }

        if (resolved is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.IsInst,
                Arguments: [var instOperand, var klassArg, ..]
            }
            && SameReceiver(instOperand, receiver, assignments)
            && Unwrap(klassArg, assignments) is SemanticExpression.RuntimeIntrinsic klassIntrinsic
            && TypeKeyOf(klassIntrinsic) is { Name.Length: > 0 } instType)
        {
            testedType = instType;
            return true;
        }

        return false;

        static bool IsNullOrZero(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: null }
            || SemanticConstants.TryInt64(expr, out var n) && n == 0;

        static bool SameReceiver(
            SemanticExpression a,
            SemanticExpression b,
            IReadOnlyDictionary<int, SemanticExpression> defs) =>
            (a, b) switch
            {
                (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
                (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
                _ => SemanticDefinitions.StructurallyEqual(Unwrap(a, defs), Unwrap(b, defs))
            };
    }

    private SemanticStatement RewriteDirectVirtual(
        SemanticStatement statement,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteDirectVirtual(
                    assign.Value, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteDirectVirtual(
                    expression.Value, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = RewriteDirectVirtual(
                        value, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = RewriteDirectVirtual(
                        thrown.Value, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteDirectVirtual(
                    branch.Condition, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteDirectVirtual(
                    store.Arguments, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            _ => statement
        };

    private ImmutableArray<SemanticExpression> RewriteDirectVirtual(
        ImmutableArray<SemanticExpression> expressions,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteDirectVirtual(
                builder[index], declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression RewriteDirectVirtual(
        SemanticExpression expression,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals,
        ref int folded)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? RewriteDirectVirtual(
                        nested, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
                    : null,
                Arguments = RewriteDirectVirtual(
                    call.Arguments, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteDirectVirtual(
                        receiver, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteDirectVirtual(
                    binary.Left, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded),
                Right = RewriteDirectVirtual(
                    binary.Right, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteDirectVirtual(
                    unary.Operand, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteDirectVirtual(
                    created.Arguments, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = RewriteDirectVirtual(
                    array.Length, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded),
                ExtraLengths = RewriteDirectVirtual(
                    array.ExtraLengths, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded),
                Elements = RewriteDirectVirtual(
                    array.Elements, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteDirectVirtual(
                    element.Array, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded),
                Index = RewriteDirectVirtual(
                    element.Index, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded),
                Second = element.Second is { } trailing
                    ? RewriteDirectVirtual(trailing, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
                    : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambdaBody(
                    lambda.Body, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = RewriteDirectVirtual(
                    awaitExpression.Expression,
                    declaring,
                    layout,
                    assignments,
                    resolver,
                    abi,
                    extras,
                    clobberReceivers,
                    joinedLocals,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteDirectVirtual(
                    intrinsic.Arguments, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded)
            },
            _ => expression
        };

        // 实参改写会造出新的调用结点：类型流按结点记下的形参接收者收窄跟着它走。
        if (expression is SemanticExpression.RuntimeIntrinsic original
            && rewritten is SemanticExpression.RuntimeIntrinsic copy
            && !ReferenceEquals(original, copy)
            && NarrowedReceiverOf(original) is { } narrowed)
        {
            _narrowedReceivers[copy] = narrowed;
        }

        if (rewritten is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } callIndirect
            && TryFoldDirectVirtualCall(
                callIndirect, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals) is { } foldedCall)
        {
            folded++;
            return foldedCall;
        }

        return rewritten;
    }

    /// <summary>lambda 体有自己的帧：外层那次调用的栈传实参表在里面不算数。</summary>
    private ImmutableArray<SemanticStatement> RewriteLambdaBody(
        ImmutableArray<SemanticStatement> body,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals,
        ref int folded)
    {
        var outer = t_stackArguments;
        t_stackArguments = null;
        try
        {
            return RewriteDirectVirtualBody(
                body, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded);
        }
        finally
        {
            t_stackArguments = outer;
        }
    }

    private ImmutableArray<SemanticStatement> RewriteDirectVirtualBody(
        ImmutableArray<SemanticStatement> body,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteDirectVirtual(
                builder[index], declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression? TryFoldDirectVirtualCall(
        SemanticExpression.RuntimeIntrinsic call,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        if (call.Arguments.Length < 2 || IsMetadataUsage(call.Arguments[0]))
        {
            return null;
        }

        // 目标是 method->invoker_method：实参在 args[] 里、结果写返回缓冲（Invoker 协议），归 MethodInfoCallFolding 按协议拆。
        // 这里按寄存器当普通虚调用收，实参就成了方法指针和 MethodInfo 本身（完全共享体经 vtable 槽 MethodInfo 的 invoker 调虚方法）。
        if (MethodInfoCallFolding.IsInvokerProtocolCall(call, assignments, resolver.InstanceFields as IStaticFieldLookup))
        {
            return null;
        }

        // 目标函数指针来自接口查表 helper（`call.unknown<interface>(obj, itf, slot)` 返回的 VirtualInvokeData*）：
        // 这是接口派发，绝不是直接 vtable 虚调用，交给随后的 TryPlanInterfaceDispatch 处理，避免误绑成 Object.Finalize()。
        if (IsInterfaceLookupInvokeTarget(call.Arguments[^1], assignments))
        {
            return null;
        }

        if (s_traceDirectVirtual)
        {
            var hasSlot = TryDirectVirtualSlot(call.Arguments[^1], call.Arguments[0], layout, assignments, out var tracedSlot);
            var declared = ReceiverDeclaredType(call.Arguments[0], declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver);
            var tracedInfo = hasSlot ? ResolveVirtualOnReceiver(call.Arguments[0], declared, tracedSlot, resolver) : null;
            Console.Error.WriteLine(
                $"[vdispatch] {SemanticDump.Expression(call)[..Math.Min(160, SemanticDump.Expression(call).Length)]}"
                + $" slot={(hasSlot ? tracedSlot.ToString() : "-")} receiver={declared?.FullName ?? "?"} method={tracedInfo?.Name ?? "-"}"
                + $" args={(tracedInfo is null ? "-" : TryExtractUserArguments(call, tracedInfo, assignments, abi, extras) is { } extracted ? extracted.Length.ToString() : "fail")}");
        }

        if (TryDirectVirtualSlot(
                call.Arguments[^1], call.Arguments[0], layout, assignments, out var slot)
            && ResolveVirtualOnReceiver(
                call.Arguments[0],
                ReceiverDeclaredType(
                    call.Arguments[0], declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                slot,
                resolver) is { } info
            && !IsLeftoverArrayThis(call.Arguments[0], info.Method.DeclaringType)
            && TryExtractUserArguments(call, info, assignments, abi, extras) is { } userArguments)
        {
            return new SemanticExpression.Call(
                info.Method,
                info.Name,
                call.Arguments[0],
                userArguments,
                CallDispatch.Virtual,
                info.ReturnType ?? call.Type,
                call.Evidence,
                info.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(info.ReturnType, call.StructureReturn, abi));
        }

        // 密封类的 `x is T` 成功之后 klass(x) 已知就是 T：clang 直接从 T 的 TypeInfo 上取 vtable 槽（`ldp x8, x1, [x_T, #360]`），不再经 x。
        if (Unwrap(UnwrapInvokeDataHalf(call.Arguments[^1], assignments), assignments) is var slotRead
            && TryMemoryOffset(slotRead, assignments, out var literalBasis, out var literalOffset)
            && Unwrap(literalBasis, assignments) is SemanticExpression.RuntimeIntrinsic { Name: ['m', 'e', 't', 'a', 'd', 'a', 't', 'a', '.', 't', 'y', 'p', 'e', ':', ..] } literalKlass
            && TypeKeyOf(literalKlass) is { } literalType
            && VtableSlot(literalOffset, layout) is { } literalSlot
            && resolver.ResolveVirtualMethodAlongChain(literalType, literalSlot) is { } literalInfo
            && TryExtractUserArguments(call, literalInfo, assignments, abi, extras) is { } literalArguments)
        {
            return new SemanticExpression.Call(
                literalInfo.Method,
                literalInfo.Name,
                call.Arguments[0],
                literalArguments,
                CallDispatch.Virtual,
                literalInfo.ReturnType ?? call.Type,
                call.Evidence,
                literalInfo.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(literalInfo.ReturnType, call.StructureReturn, abi));
        }

        // 接收者在类型测试的成功边上：静态类型的链上没有这个槽，按收窄的类型定槽，接收者写成 `(T)x`。形参的出现不改型；
        // 局部的静态类型与测试的类型互不为子类型时（接口 IPointerEvent 与类 EventBase：`x as EventBase` 成功后对象两者都是）出现也不改，
        // 只在这里按测试的类型定槽（类型流记在调用结点上，见 NarrowedReceiver）。
        if (TryDirectVirtualSlot(call.Arguments[^1], call.Arguments[0], layout, assignments, out var narrowedSlot)
            && call.Arguments[0] is SemanticExpression.Parameter or SemanticExpression.Local
            && call.Arguments[0] is var narrowedReceiver
            && NarrowedReceiverOf(call) is { } narrowedType
            && resolver.ResolveVirtualMethodAlongChain(narrowedType, narrowedSlot) is { } narrowedInfo
            && TryExtractUserArguments(call, narrowedInfo, assignments, abi, extras) is { } narrowedArguments)
        {
            var converted = new TypeConstraint.ManagedReference(narrowedType, narrowedReceiver.Evidence);
            return new SemanticExpression.Call(
                narrowedInfo.Method,
                narrowedInfo.Name,
                new SemanticExpression.Unary("cast", narrowedReceiver, converted, narrowedReceiver.Evidence),
                narrowedArguments,
                CallDispatch.Virtual,
                narrowedInfo.ReturnType ?? call.Type,
                call.Evidence,
                narrowedInfo.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(narrowedInfo.ReturnType, call.StructureReturn, abi));
        }

        return TryFoldWithDisplacedReceiver(
                call, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals)
            ?? TryFoldWithUniqueTypedReceiver(
                call, declaring, layout, assignments, resolver, abi, extras, clobberReceivers, joinedLocals)
            ?? TryFoldSelectedVirtualSlots(
                call, declaring, layout, assignments, resolver, abi, extras, joinedLocals);
    }

    /// <summary>
    /// 虚调用的 <c>this</c> 在 AAPCS64 走 x0。前一次调用或 lowering 把实参排乱之后，
    /// 现场是 <c>call.indirect(key, methodInfo, obj, load.compound(klass, vtable+slot×16))</c>：
    /// 槽号仍在画像 vtable 位移上（2020–6000 同一套 <c>VirtualInvokeData</c>），
    /// 接收者是唯一那个「非字面量、且该槽在其 vtable 上能定名」的托管引用。
    /// 字面量（索引键、立即数）不能当 <c>this</c>。对不上或有两个都定得上就放弃。
    /// </summary>
    private SemanticExpression.Call? TryFoldWithUniqueTypedReceiver(
        SemanticExpression.RuntimeIntrinsic call,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        if (!TryVtableSlotFromArguments(call.Arguments, layout, assignments, out var slot))
        {
            return null;
        }

        SemanticExpression? receiver = null;
        DispatchMethodInfo? info = null;
        // klass = obj->klass 时 obj 就是 this。它在汇合块里常常是 φ，
        // 旁边的字符串键即使在同号槽上有自己的方法（String.CompareTo），也不能拿来当 this。
        if (RecoverKlassObject(
                TryKlassObjectFromArguments(call.Arguments, layout, assignments),
                assignments,
                clobberReceivers) is { } klassObject)
        {
            var joined = PreferJoinedReceiver(klassObject, call.Arguments, joinedLocals);
            if (call.Arguments.Any(argument =>
                    argument is SemanticExpression.Local local
                    && joined is SemanticExpression.Local phi
                    && local.Id == phi.Id))
            {
                if (ReceiverDeclaredType(
                        joined, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is not { } objectType
                    || ResolveVirtualOnType(joined, objectType, slot, resolver) is not { } objectMethod
                    || IsLeftoverArrayThis(joined, objectMethod.Method.DeclaringType))
                {
                    return null;
                }

                receiver = joined;
                info = objectMethod;
            }
        }

        // AAPCS64 的 this 在 x0。多个实参都能在该槽定名时（两个无关类都有
        // 足够长的 vtable），第一项才是接收者，其余是用户实参。
        // 上面已经按 klass 对象定过 this 时，不再改。
        if (receiver is null && !IsLiteralReceiver(call.Arguments[0], assignments)
            && !IsVtableInvokePayload(call.Arguments[0], layout, assignments)
            && ReceiverDeclaredType(
                call.Arguments[0], declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is { } firstType
            && ResolveVirtualOnType(call.Arguments[0], firstType, slot, resolver) is { } firstResolved
            && !IsLeftoverArrayThis(call.Arguments[0], firstResolved.Method.DeclaringType))
        {
            receiver = call.Arguments[0];
            info = firstResolved;
        }
        else if (receiver is null)
        {
            foreach (var argument in call.Arguments)
            {
                // AAPCS64 虚调用的 this 必须在通用寄存器中传递且为托管引用；浮点/SIMD 寄存器（如被破坏的 v0）、
                // 未装箱值类型（无 klass 对象头）及调用破坏占位绝不能被误选为虚调用接收者。
                if (IsLiteralReceiver(argument, assignments)
                    || IsVtableInvokePayload(argument, layout, assignments)
                    || IsFloatingRegisterLocal(argument)
                    || argument.Type is TypeConstraint.ManagedValue or TypeConstraint.Float
                    || Unwrap(argument, assignments) is SemanticExpression.Unknown
                    || ReceiverDeclaredType(
                        argument, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is not { } type
                    || ResolveVirtualOnType(argument, type, slot, resolver) is not { } resolved
                    || IsLeftoverArrayThis(argument, resolved.Method.DeclaringType))
                {
                    continue;
                }

                if (receiver is not null && !SameReceiver(receiver, argument, assignments))
                {
                    return null;
                }

                receiver = argument;
                info = resolved;
            }
        }

        if (receiver is null || info is null)
        {
            return null;
        }

        // vtable 从 A->klass 取出，现场 this 却是同类型的 B：不能把 B 收成这次调用。
        receiver = PreferJoinedReceiver(receiver, call.Arguments, joinedLocals);
        if (RecoverKlassObject(
                TryKlassObjectFromArguments(call.Arguments, layout, assignments),
                assignments,
                clobberReceivers) is { } owner
            && !IsLiteralReceiver(owner, assignments)
            && ReceiverDeclaredType(
                owner, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is not null
            && !SameReceiver(owner, receiver, assignments))
        {
            return null;
        }

        var synthetic = SameReceiver(call.Arguments[0], receiver, assignments)
            ? call
            : call with { Arguments = call.Arguments.Insert(0, receiver) };
        if (TryExtractUserArguments(synthetic, info, assignments, abi, extras) is not { } userArguments)
        {
            return null;
        }

        return new SemanticExpression.Call(
            info.Method,
            info.Name,
            receiver,
            userArguments,
            CallDispatch.Virtual,
            info.ReturnType ?? call.Type,
            call.Evidence,
            info.ParameterTypes,
            StructureReturn: IndirectResultAbi.Admit(info.ReturnType, call.StructureReturn, abi));
    }

    /// <summary>
    /// <c>csel</c> 在两个 <c>VirtualInvokeData</c> 槽之间选，再 <c>blr</c>。
    /// 源码是 <c>cond ? obj.A() : obj.B()</c>。槽宽和 method/methodInfo 的 +8
    /// 来自画像（2020–6000 都是 16 字节一对），不认具体方法名。
    /// 两槽签名不一致，或条件对不上，就保持间接调用。
    /// </summary>
    private SemanticExpression? TryFoldSelectedVirtualSlots(
        SemanticExpression.RuntimeIntrinsic call,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        if (call.Arguments.Length < 3)
        {
            return null;
        }

        SelectedVtable? first = null;
        SelectedVtable? second = null;
        var payloads = new HashSet<int>();
        var sawFixedSlot = false;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (TrySelectedVtable(call.Arguments[index], layout, assignments, out var selected))
            {
                payloads.Add(index);
                if (first is null)
                {
                    first = selected;
                }
                else if (second is null)
                {
                    second = selected;
                }
                else
                {
                    return null;
                }

                continue;
            }

            var current = UnwrapInvokeDataHalf(call.Arguments[index], assignments);
            if (TryMemoryOffset(current, assignments, out _, out var offset)
                && VtableSlot(offset, layout) is not null)
            {
                sawFixedSlot = true;
            }
        }

        if (first is null || second is null || sawFixedSlot
            || !SameReceiver(first.Basis, second.Basis, assignments))
        {
            return null;
        }

        var aligned = second;
        if (!StructuredEquality.Same(first.Condition, second.Condition))
        {
            if (!StructuredEquality.SameInverted(first.Condition, second.Condition))
            {
                return null;
            }

            aligned = second with
            {
                TrueOffset = second.FalseOffset,
                FalseOffset = second.TrueOffset
            };
        }

        if (VtableSlot(first.TrueOffset, layout) is not { } trueSlot
            || VtableSlot(aligned.TrueOffset, layout) is not { } trueOther
            || trueSlot != trueOther
            || VtableSlot(first.FalseOffset, layout) is not { } falseSlot
            || VtableSlot(aligned.FalseOffset, layout) is not { } falseOther
            || falseSlot != falseOther)
        {
            return null;
        }

        var receiver = ReceiverOfSelectedSlots(
            call.Arguments, payloads, first.Basis, assignments, joinedLocals);
        if (receiver is null
            || ReceiverDeclaredType(
                receiver, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is not { } receiverType)
        {
            return null;
        }

        if (ResolveVirtualOnReceiver(receiver, receiverType, trueSlot, resolver) is not { } trueInfo
            || ResolveVirtualOnReceiver(receiver, receiverType, falseSlot, resolver) is not { } falseInfo
            || IsLeftoverArrayThis(receiver, trueInfo.Method.DeclaringType)
            || IsLeftoverArrayThis(receiver, falseInfo.Method.DeclaringType)
            || trueInfo.ReturnsVoid != falseInfo.ReturnsVoid
            || trueInfo.ParameterCount != falseInfo.ParameterCount)
        {
            return null;
        }

        var remaining = RemainingUserArguments(call.Arguments, payloads, receiver, assignments);
        if (BindSelectedUsers(trueInfo, remaining, assignments, abi, extras) is not { } trueArguments
            || BindSelectedUsers(falseInfo, remaining, assignments, abi, extras) is not { } falseArguments
            || trueArguments.Length != falseArguments.Length)
        {
            return null;
        }

        var returnType = trueInfo.ReturnsVoid
            ? VoidType(call.Evidence)
            : trueInfo.ReturnType ?? falseInfo.ReturnType ?? call.Type;
        var whenTrue = VirtualCall(trueInfo, receiver, trueArguments, returnType, call.Evidence);
        if (trueSlot == falseSlot)
        {
            return whenTrue;
        }

        var whenFalse = VirtualCall(falseInfo, receiver, falseArguments, returnType, call.Evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [first.Condition, whenTrue, whenFalse],
            returnType,
            call.Evidence);
    }

    private sealed record SelectedVtable(
        SemanticExpression Condition,
        long TrueOffset,
        long FalseOffset,
        SemanticExpression Basis);

    private static bool TrySelectedVtable(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SelectedVtable selected)
    {
        selected = null!;
        var current = UnwrapInvokeDataHalf(expression, assignments);
        if (TrySelectedAddress(current, layout, assignments, out selected))
        {
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: 2 } load
            || !IsMemoryLoad(load.Name))
        {
            return false;
        }

        var index = Unwrap(load.Arguments[1], assignments);
        if (index is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            || !SemanticConstants.TryInt64(Unwrap(whenTrue, assignments), out var trueOffset)
            || !SemanticConstants.TryInt64(Unwrap(whenFalse, assignments), out var falseOffset)
            || VtableSlot(trueOffset, layout) is null
            || VtableSlot(falseOffset, layout) is null)
        {
            return false;
        }

        selected = new SelectedVtable(
            Unwrap(condition, assignments),
            trueOffset,
            falseOffset,
            load.Arguments[0]);
        return true;
    }

    /// <summary>
    /// 地址线性形：<c>load(select(c, b + o1, b + o2) [+ k])</c> 就是在同一个基址 b 上读 <c>select(c, o1, o2) + k</c>——
    /// clang 先把两个槽的地址选好再读一次（<c>add x9, x8, #376; add x10, x8, #408; csel …; ldr</c>）。
    /// 两边基址必须是同一个值。
    /// </summary>
    private static bool TrySelectedAddress(
        SemanticExpression current,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SelectedVtable selected)
    {
        selected = null!;
        if (current is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: 1 or 2 } load
            || !IsMemoryLoad(load.Name))
        {
            return false;
        }

        var extra = 0L;
        if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(Unwrap(load.Arguments[1], assignments), out extra))
        {
            return false;
        }

        if (Unwrap(load.Arguments[0], assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            || !TryBasePlusConstant(Unwrap(whenTrue, assignments), out var trueBasis, out var trueOffset)
            || !TryBasePlusConstant(Unwrap(whenFalse, assignments), out var falseBasis, out var falseOffset)
            || !SameReceiver(trueBasis, falseBasis, assignments)
            || VtableSlot(trueOffset + extra, layout) is null
            || VtableSlot(falseOffset + extra, layout) is null)
        {
            return false;
        }

        selected = new SelectedVtable(Unwrap(condition, assignments), trueOffset + extra, falseOffset + extra, trueBasis);
        return true;
    }

    private static bool TryBasePlusConstant(SemanticExpression address, out SemanticExpression basis, out long offset)
    {
        basis = address;
        offset = 0;
        switch (address)
        {
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(right, out offset):
                basis = left;
                return true;
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(left, out offset):
                basis = right;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                when SemanticConstants.TryInt64(right, out offset):
                basis = left;
                return true;
            default:
                return false;
        }
    }

    private static SemanticExpression? ReceiverOfSelectedSlots(
        ImmutableArray<SemanticExpression> arguments,
        HashSet<int> payloads,
        SemanticExpression basis,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        SemanticExpression? receiver = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (payloads.Contains(index) || !IsKlassOf(basis, arguments[index], assignments))
            {
                continue;
            }

            if (receiver is not null && !SameReceiver(receiver, arguments[index], assignments))
            {
                return null;
            }

            receiver = arguments[index];
        }

        return receiver is null
            ? null
            : PreferJoinedReceiver(receiver, arguments, joinedLocals);
    }

    private static ImmutableArray<SemanticExpression> RemainingUserArguments(
        ImmutableArray<SemanticExpression> arguments,
        HashSet<int> payloads,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = 0; index < arguments.Length; index++)
        {
            if (payloads.Contains(index) || SameReceiver(arguments[index], receiver, assignments))
            {
                continue;
            }

            builder.Add(arguments[index]);
        }

        return builder.ToImmutable();
    }

    private ImmutableArray<SemanticExpression>? BindSelectedUsers(
        DispatchMethodInfo info,
        ImmutableArray<SemanticExpression> remaining,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras)
    {
        if (info.ParameterCount == 0)
        {
            // 方法表里的形参个数是 0。blr 上还活着的寄存器（外层参数、
            // 上一次调用的返回值）不是这次虚调用的实参。
            return [];
        }

        return BindPackedUserArguments(remaining, info, assignments, abi, extras);
    }

    private static SemanticExpression.Call VirtualCall(
        DispatchMethodInfo info,
        SemanticExpression receiver,
        ImmutableArray<SemanticExpression> arguments,
        TypeConstraint returnType,
        EvidenceSet evidence,
        string coreLib = "mscorlib.dll") =>
        new(
            info.Method,
            info.Name,
            receiver,
            arguments,
            CallDispatch.Virtual,
            info.ReturnsVoid ? VoidType(evidence, coreLib) : info.ReturnType ?? returnType,
            evidence,
            info.ParameterTypes);

    private static TypeConstraint VoidType(EvidenceSet evidence, string coreLib = "mscorlib.dll") =>
        new TypeConstraint.ManagedValue(new TypeKey(coreLib, "System", "Void"), evidence);

    private static bool TryVtableSlotFromArguments(
        ImmutableArray<SemanticExpression> arguments,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int slot)
    {
        slot = 0;
        int? found = null;
        foreach (var argument in arguments)
        {
            if (IsFloatingRegisterLocal(argument))
            {
                continue;
            }

            if (TryLazyVirtualSlotRef(argument, layout, assignments, out _, out var lazySlot))
            {
                if (found is null)
                {
                    found = lazySlot;
                    continue;
                }

                if (found != lazySlot)
                {
                    return false;
                }

                continue;
            }

            var current = UnwrapInvokeDataHalf(argument, assignments);
            if (!TryMemoryOffset(current, assignments, out var basis, out var offset)
                || !CanBeVtableKlassBase(basis, assignments)
                || VtableSlot(offset, layout) is not { } resolved)
            {
                continue;
            }

            if (found is null)
            {
                found = resolved;
                continue;
            }

            if (found != resolved)
            {
                return false;
            }
        }

        if (found is not { } agreed)
        {
            return false;
        }

        slot = agreed;
        return true;
    }

    private static SemanticExpression? TryKlassObjectFromArguments(
        ImmutableArray<SemanticExpression> arguments,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var argument in arguments)
        {
            if (IsFloatingRegisterLocal(argument))
            {
                continue;
            }

            if (TryLazyVirtualSlotRef(argument, layout, assignments, out var lazyReceiver, out _))
            {
                return lazyReceiver;
            }

            var current = UnwrapInvokeDataHalf(argument, assignments);
            if (!TryMemoryOffset(current, assignments, out var basis, out var offset)
                || !CanBeVtableKlassBase(basis, assignments)
                || VtableSlot(offset, layout) is null)
            {
                continue;
            }

            var klass = Unwrap(basis, assignments);
            if (klass is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1
                } load)
            {
                return load.Arguments[0];
            }

            if (klass is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 2
                } keyed
                && SmallConstant(keyed.Arguments[1]) is 0)
            {
                return keyed.Arguments[0];
            }

            // klass = obj->klass 被前向代换成 obj 之后，vtable 位移直接加在实例上。
            if (!IsMetadataUsage(klass))
            {
                return klass;
            }
        }

        return null;
    }

    /// <summary>
    /// 浮点 / NEON 寄存器（v/q/d/s）绝不承载 <c>VirtualInvokeData</c>（函数指针或 MethodInfo* 都在通用寄存器里）。
    /// 排除它们可避免把帧上加载的 16 字节聚合（如 <c>v0 = load.compound(sp, 336)</c>）错当成 <c>vtable[slot]</c>。
    /// </summary>
    private static bool IsFloatingRegisterLocal(SemanticExpression expression) =>
        expression is SemanticExpression.Local { PreferredName: { Length: > 1 } name }
        && name[0] is 'v' or 'q' or 'd' or 's'
        && char.IsAsciiDigit(name[1]);

    /// <summary>间接调用目标函数指针来自 <c>call.unknown&lt;interface&gt;</c> 查表返回的 <c>VirtualInvokeData</c>。</summary>
    private static bool IsInterfaceLookupInvokeTarget(
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = UnwrapInvokeDataHalf(target, assignments);
        return TryMemoryOffset(current, assignments, out var basis, out _)
            && Unwrap(basis, assignments) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Operation: RuntimeOperation.Interface
            };
    }

    /// <summary>
    /// <c>VirtualInvokeData</c> 的基址可以是 <c>obj-&gt;klass</c>（含跨分支汇合的多定义局部）、
    /// <c>metadata.type:*</c>、或 klass 读被前向代换后的托管对象引用；绝不能是栈指针 <c>sp</c> / 帧地址、
    /// 浮点/NEON 寄存器、字面量常量或值类型。否则 <c>load.compound(sp, 336)</c>（恰等于 <c>vtable(320) + 1*16</c>）
    /// 会被错认成槽 1（<c>Object.Finalize</c>）。
    /// </summary>
    private static bool CanBeVtableKlassBase(
        SemanticExpression basis,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var klass = Unwrap(basis, assignments);
        if (IsStackPointerAddress(klass, assignments)
            || IsFloatingRegisterLocal(klass)
            || klass is SemanticExpression.Constant
            // TryMemoryOffset 已剥离常数槽偏移；剩余基址若仍是算术/移位和（如接口快路径 `klass + (pair.offset << 4)`），
            // 则是带运行时下标的偏移地址而非 Il2CppClass* 基址，绝不能误当成直接 vtable 虚调用（例如把 slot 0 误绑为 Object.Equals）。
            || klass is SemanticExpression.Binary { Operator: "+" or "-" or "<<" or "add" or "sub" }
            || klass is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" }
            || klass is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: RuntimeOperation.Interface }
            || klass.Type is TypeConstraint.ManagedValue or TypeConstraint.Float)
        {
            return false;
        }

        if (klass is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 } load)
        {
            return !IsStackPointerAddress(Unwrap(load.Arguments[0], assignments), assignments);
        }

        if (klass is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 2 } keyed
            && SmallConstant(keyed.Arguments[1]) is 0)
        {
            return !IsStackPointerAddress(Unwrap(keyed.Arguments[0], assignments), assignments);
        }

        return true;
    }

    private static bool IsStackPointerAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.Local { PreferredName: "sp" or "fp" } => true,
            SemanticExpression.Local { PreferredName: { Length: > 2 } name }
                when name.StartsWith("sp#", StringComparison.Ordinal) => true,
            SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } =>
                IsStackPointerAddress(Unwrap(left, assignments), assignments, depth + 1)
                || IsStackPointerAddress(Unwrap(right, assignments), assignments, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var first, ..] } =>
                IsStackPointerAddress(Unwrap(first, assignments), assignments, depth + 1),
            _ => false
        };
    }

    /// <summary>
    /// <c>obj.M()</c> 的引用返回在 x0。lifting 常把结果记到 v0，再写一条
    /// <c>x0 = clobber</c>。随后 <c>load.unknown(x0)</c> 取 klass 时，那条 clobber
    /// 其实是调用前的 this（clang 把对象指针留在了死寄存器版本上）。
    /// 换成制造这条 clobber 的那次调用的接收者。只认 x0/w0，不碰 HFA 的 v0。
    /// </summary>
    private static SemanticExpression? RecoverKlassObject(
        SemanticExpression? owner,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers)
    {
        if (owner is null)
        {
            return null;
        }

        if (owner is SemanticExpression.Local local
            && clobberReceivers.TryGetValue(local.Id, out var recovered))
        {
            return recovered;
        }

        var current = Unwrap(owner, assignments);
        return current is SemanticExpression.Local unwrapped
            && clobberReceivers.TryGetValue(unwrapped.Id, out recovered)
            ? recovered
            : owner;
    }

    private static Dictionary<int, SemanticExpression> ClobberLocalToPriorReceiver(SemanticMethod method)
    {
        var map = new Dictionary<int, SemanticExpression>();
        foreach (var block in method.Blocks)
        {
            SemanticExpression? lastReceiver = null;
            foreach (var statement in block.Statements)
            {
                if (TryStatementCall(statement) is { Receiver: { } receiver })
                {
                    lastReceiver = receiver;
                }

                if (lastReceiver is not null
                    && statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.Unknown unknown
                    }
                    && IsCallerSavedX0(unknown))
                {
                    map[local.Id] = lastReceiver;
                }
            }
        }

        return map;
    }

    private static SemanticExpression.Call? TryStatementCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            _ => null
        };

    private static bool IsCallerSavedX0(SemanticExpression.Unknown unknown)
    {
        const string prefix = "调用破坏了 caller-saved 寄存器";
        if (!unknown.Reason.StartsWith(prefix, StringComparison.Ordinal))
        {
            return false;
        }

        var name = unknown.Reason[prefix.Length..].Trim();
        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        name = name.Trim();
        return name is "x0" or "w0";
    }

    private static bool IsVtableInvokePayload(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = UnwrapInvokeDataHalf(expression, assignments);
        return TryMemoryOffset(current, assignments, out _, out var offset)
            && VtableSlot(offset, layout) is not null;
    }

    private static bool IsLiteralReceiver(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(expression, assignments) is SemanticExpression.Constant;

    /// <summary>
    /// 数组指针占着 x0 时，槽号若在用户类型上定出名（<c>get_Layer</c>），
    /// 那是 leftover，不是 <c>T[]</c> 上的方法。
    /// </summary>
    private static bool IsLeftoverArrayThis(SemanticExpression receiver, TypeKey declaring) =>
        ManagedArrayType.IsLeftoverArrayThis(receiver.Type, declaring)
        || TypeKeyOf(receiver) is { } type
            && ManagedArrayType.IsArray(type)
            && !ManagedArrayType.IsArrayApi(declaring);

    /// <summary>
    /// AAPCS64 里 receiver 走 x0。前一次调用（Concat 等）的返回值占着 x0 时，
    /// receiver 的重新装载会被调度走，blr 现场只剩用户实参和 vtable 两槽——
    /// <c>call.indirect(text, methodInfo, methodPtr)</c> 里根本没有接收者。
    /// klass 链的根（<c>load.unknown(this.field)</c> 的基址）就是接收者，从那里找回。
    /// 第一个实参与找回的接收者同类型时不动：那可能本来就是没认出来的 receiver。
    /// </summary>
    private SemanticExpression.Call? TryFoldWithDisplacedReceiver(
        SemanticExpression.RuntimeIntrinsic call,
        TypeKey declaring,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras,
        IReadOnlyDictionary<int, SemanticExpression> clobberReceivers,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        // MethodInfo 常被排到 x0：`call.indirect(load(klass, vtable+slot×16+8), …)`。
        // 槽和 klass 对象在任意一个 vtable 载荷上，不要求最后一个实参才是 methodPtr。
        if (!TryVtableSlotFromArguments(call.Arguments, layout, assignments, out var slot)
            || RecoverKlassObject(
                TryKlassObjectFromArguments(call.Arguments, layout, assignments),
                assignments,
                clobberReceivers) is not { } recovered)
        {
            return null;
        }

        var receiver = PreferJoinedReceiver(recovered, call.Arguments, joinedLocals);
        // 第一个实参的寄存器里装的就是这颗接收者（装在寄存器里的值类型形参的第 0 个字 = 它偏移 0 上的引用字段）：接收者没有「另在别处」，
        // 它就在 x0。以前按两个式子写法不同当成错位，把接收者插到最前面、实参整排后移一位、最后一个真实参丢掉——
        // Json.NET EnumUtils：`key.Value1.GetField(key, name)`（应为 `GetField(name, 56)`）、`key.Value1.IsDefined(key.Value1, typeof(…) != null)`，后一句编得过。
        var inPlace = IsFirstRegisterWord(call.Arguments[0], ReceiverObject(receiver, assignments), declaring);
        if (SameReceiver(call.Arguments[0], receiver, assignments)
            || ReceiverDeclaredType(
                receiver, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver) is not { } receiverType
            || !inPlace
                && TypeKeyOf(Unwrap(call.Arguments[0], assignments)) is { } firstType
                && TypeKey.SameDefinition(firstType, receiverType))
        {
            return null;
        }

        if (ResolveVirtualOnType(receiver, receiverType, slot, resolver) is not { } info)
        {
            return null;
        }

        var synthetic = call with
        {
            Arguments = inPlace ? call.Arguments.SetItem(0, receiver) : call.Arguments.Insert(0, receiver)
        };
        if (TryExtractUserArguments(synthetic, info, assignments, abi, extras) is not { } userArguments)
        {
            return null;
        }

        return new SemanticExpression.Call(
            info.Method,
            info.Name,
            receiver,
            userArguments,
            CallDispatch.Virtual,
            info.ReturnType ?? call.Type,
            call.Evidence,
            info.ParameterTypes,
            StructureReturn: IndirectResultAbi.Admit(info.ReturnType, call.StructureReturn, abi));
    }

    private static readonly TypeKey SystemObject = new("mscorlib.dll", "System", "Object");

    /// <summary>
    /// 接收者静态类型知道就按它的 vtable 查；不知道时只按 <c>System.Object</c> 查。
    /// 任何类的 vtable 都以 Object 的虚方法开头（Equals / Finalize / GetHashCode / ToString，
    /// 槽号由本镜像的 metadata 给），槽号落在 Object 的 vtable 里就一定是那个方法；
    /// 落在外面就不猜别的类。单例客户端的唯一槽只留给接收者类型真是
    /// <c>Singleton&lt;T&gt;</c> 包装的时候。
    /// </summary>
    /// <summary>
    /// 接收者的静态类型是泛型形参（共享代码里的 T）时，运行时是哪个类说不准；但每个类的 vtable 都以
    /// System.Object 的那几格开头（派生类只往后接），落在这段里的槽就是 Object 的虚方法（ToString / Equals / GetHashCode）。
    /// </summary>
    private DispatchMethodInfo? ResolveVirtualOnReceiver(
        SemanticExpression receiver,
        TypeKey? receiverType,
        int slot,
        IVirtualDispatchResolver resolver) =>
        receiverType is { } known
            ? ResolveVirtualOnType(receiver, known, slot, resolver)
                // 带类约束的类型形参：共享实现里对 T 的虚调用按约束类的 vtable 编（IL 的 constrained. callvirt 写的就是约束类上的方法，
                // T 的实参只能是它的派生，vtable 前缀相同）。以前一律按 object 查，槽 4 起全查不到（UIElements BaseFieldTraits.Init 的
                // `m_Value.GetValueFromBag(bag, cc)`，m_Value 是 `TValueUxmlAttributeType : TypedUxmlAttributeDescription<TValueType>`）。
                ?? (IsGenericParameter(known) && resolver.InstanceFields?.ConstraintClassOf(known) is { } constraint
                    ? ResolveVirtualOnType(receiver, constraint, slot, resolver)
                    : null)
                ?? (IsGenericParameter(known) ? resolver.ResolveVirtualMethod(new TypeKey(CoreLibAssemblyName(), "System", "Object"), slot) : null)
                // 数组类没有自己的 metadata 定义：il2cpp 建数组类时 vtable 照抄父类 System.Array 的（Class::SetupVTable），
                // 再在后面追加泛型接口的实现。前面这些槽按 System.Array 定（stickman CBSettings 的 `androidPlatformLabels.Equals(value)`，接收者 string[]）。
                ?? (ManagedArrayType.IsArray(known) ? resolver.ResolveVirtualMethod(new TypeKey(CoreLibAssemblyName(), "System", "Array"), slot) : null)
            : resolver.ResolveVirtualMethod(new TypeKey(CoreLibAssemblyName(), "System", "Object"), slot);

    private static readonly TypeKey SystemArray = new("mscorlib.dll", "System", "Array");

    /// <summary>
    /// 按接收者的静态类型定槽；接收者这次出现上的类型比静态类型更派生（类型测试的成功边收窄出来的），
    /// 而静态类型的基类链上没有这个槽时，值在这里一定是收窄后的类型，按它的链定——
    /// 不再到静态类型的派生类里猜唯一同槽方法。静态类型的链上有这个槽就用它：那就是源码 callvirt 的目标。
    /// </summary>
    private DispatchMethodInfo? ResolveVirtualOnType(
        SemanticExpression receiver,
        TypeKey staticType,
        int slot,
        IVirtualDispatchResolver resolver)
    {
        // 实例方法里的 this 一定是声明类型的实例：它自己的基类链上有这个槽，那就是 callvirt 的目标。
        if (receiver is SemanticExpression.Parameter { Index: -1 }
            && resolver.ResolveVirtualMethodOnOwnChain(staticType, slot) is { } own)
        {
            return Inflate(own, staticType);
        }

        if (TypeKeyOf(receiver) is { Name.Length: > 0 } narrowed
            && !TypeKey.SameDefinition(narrowed, staticType)
            && resolver.InstanceFields?.IsAssignableTo(narrowed, staticType) is true
            && resolver.ResolveVirtualMethodAlongChain(staticType, slot) is null
            && resolver.ResolveVirtualMethodAlongChain(narrowed, slot) is { } precise)
        {
            return Inflate(precise, narrowed);
        }

        return resolver.ResolveVirtualMethod(staticType, slot) is { } resolved
            ? Inflate(resolved, staticType)
            : null;
    }

    /// <summary>没有程序集、没有命名空间、不带实参、名字里没有点：类型形参本身（<c>T</c>、<c>&lt;x&gt;j__TPar</c>）。</summary>
    private static bool IsGenericParameter(TypeKey type) =>
        string.IsNullOrEmpty(type.Assembly)
        && string.IsNullOrEmpty(type.Namespace)
        && type.Arguments.IsDefaultOrEmpty
        && !type.Name.Contains('.', StringComparison.Ordinal)
        && !type.Name.Contains('`', StringComparison.Ordinal);

    /// <summary>画像里 <c>Il2CppClass.typeHierarchy</c> / <c>typeHierarchyDepth</c> 的位移；量不到就不认内联 IsInstClass。</summary>
    private static (long Table, long Depth)? HierarchyLayout(IVirtualDispatchResolver resolver) =>
        resolver.InstanceFields is IStaticFieldLookup
        {
            TypeHierarchyDisplacement: { } table,
            TypeHierarchyDepthDisplacement: { } depth
        }
            ? (table, depth)
            : null;

    private static bool TryTypeTest(
        SemanticExpression condition,
        out SemanticExpression operand,
        out TypeKey type,
        out bool successWhenTrue,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        operand = condition;
        type = default;
        successWhenTrue = false;
        var inverted = false;
        var current = condition;
        for (var depth = 0; depth < 6; depth++)
        {
            while (current is SemanticExpression.Unary { Operator: "!" } negated)
            {
                inverted = !inverted;
                current = negated.Operand;
            }

            if (current is SemanticExpression.Local flagLocal
                && definitions is not null
                && definitions.TryGetValue(flagLocal.Id, out var flagDef))
            {
                current = flagDef;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "&", Left: var andL, Right: var andR })
            {
                if (SemanticConstants.TryInt64(andL, out var maskL) && maskL == 1)
                {
                    current = andR;
                    continue;
                }

                if (SemanticConstants.TryInt64(andR, out var maskR) && maskR == 1)
                {
                    current = andL;
                    continue;
                }
            }

            if (current is SemanticExpression.Binary { Operator: "==" or "!=" } flagCmp
                && (IsZero(flagCmp.Left) || IsZero(flagCmp.Right)))
            {
                var otherSide = IsZero(flagCmp.Left) ? flagCmp.Right : flagCmp.Left;
                if (!TryAsTypeOperand(otherSide, out _, out _))
                {
                    if (flagCmp.Operator == "==")
                    {
                        inverted = !inverted;
                    }

                    current = otherSide;
                    continue;
                }
            }

            break;
        }

        if (current is SemanticExpression.Unary
            {
                Operator: "is",
                Operand: var isOperand,
                Type: TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } isType }
            })
        {
            operand = isOperand;
            type = isType;
            successWhenTrue = !inverted;
            return true;
        }

        if (current is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return false;
        }

        if (!TryAsTypeOperand(binary.Left, out var tested, out type)
            && !TryAsTypeOperand(binary.Right, out tested, out type))
        {
            return false;
        }

        if (!IsZero(binary.Left) && !IsZero(binary.Right))
        {
            return false;
        }

        operand = tested;
        successWhenTrue = (binary.Operator == "!=") != inverted;
        return true;
    }

    private static bool TryHierarchyBranch(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Table, long Depth) layout,
        out SemanticExpression operand,
        out TypeKey type,
        out bool successWhenTrue)
    {
        var inverted = false;
        var current = condition;
        while (current is SemanticExpression.Unary { Operator: "!" } negated)
        {
            inverted = !inverted;
            current = negated.Operand;
        }

        successWhenTrue = !inverted;
        // 失配走开的写法（`typeHierarchy[T.depth - 1] != T` 跳到失败块）：同一次测试，成功在假边上。
        // 只认 `==` 时 UIElements ElementUnderPointer.CommitElementUnderPointers 的 `triggerPointerEvent as EventBase` 一次也没认出，
        // 随后对 EventBase 的虚调用（vtable 第 5 槽 get_eventTypeId）按接口类型的接收者解不出槽，整段留成 load.compound / call.indirect。
        if (current is SemanticExpression.Binary { Operator: "!=" or "ne" } unequal)
        {
            successWhenTrue = inverted;
            current = unequal with { Operator = "==" };
        }

        return TryHierarchyTest(current, definitions, layout, out operand, out type);
    }

    /// <summary>
    /// il2cpp 内联的 IsInstClass（libil2cpp <c>il2cpp-codegen.h</c>）：
    /// <c>klass(x)-&gt;typeHierarchy[T-&gt;typeHierarchyDepth - 1] == T</c>，表与深度的位移来自画像，下标按指针宽度（8，<c>&lt;&lt; 3</c>）。
    /// 成立时 x 的运行时类就是 T 或它的派生类；两处 T 是同一个 metadata.type。
    /// </summary>
    private static bool TryHierarchyTest(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Table, long Depth) layout,
        out SemanticExpression operand,
        out TypeKey type)
    {
        operand = condition;
        type = default;
        if (condition is not SemanticExpression.Binary { Operator: "==" } compare)
        {
            return false;
        }

        foreach (var (entry, expected) in new[] { (compare.Left, compare.Right), (compare.Right, compare.Left) })
        {
            if (ClassLiteral(expected, definitions) is { } tested
                && Il2CppClassFacts.TryHierarchySlot(entry, definitions, out var table, out var depthRead)
                && Unwrap(table, definitions) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [var klass, var tableOffset]
                }
                && SemanticConstants.TryInt64(tableOffset, out var tableDisplacement)
                && tableDisplacement == layout.Table
                && Unwrap(depthRead, definitions) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [var depthOwner, var depthOffset]
                }
                && SemanticConstants.TryInt64(depthOffset, out var depthDisplacement)
                && depthDisplacement == layout.Depth
                && ClassLiteral(depthOwner, definitions) is { } depthType
                && TypeKey.SameDefinition(depthType, tested)
                && Unwrap(klass, definitions) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [var instance, ..] klassArguments
                }
                && (klassArguments.Length == 1
                    || klassArguments.Length == 2
                        && SemanticConstants.TryInt64(klassArguments[1], out var klassOffset)
                        && klassOffset == 0))
            {
                operand = instance;
                type = tested;
                return true;
            }
        }

        return false;
    }

    /// <summary>metadata.type 用法（TypeInfo 槽读出的 klass）对应的类型。</summary>
    private static TypeKey? ClassLiteral(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Unwrap(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name } usage
        && name.StartsWith("metadata.type:", StringComparison.Ordinal)
        && TypeKeyOf(usage) is { Name.Length: > 0 } key
            ? key
            : null;

    private static bool TryAsTypeOperand(
        SemanticExpression expression,
        out SemanticExpression operand,
        out TypeKey type)
    {
        operand = expression;
        type = default;
        if (expression is SemanticExpression.Unary
            {
                Operator: "as" or "cast",
                Type: TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } tested }
            } unary)
        {
            operand = unary.Operand;
            type = tested;
            return true;
        }

        return false;
    }

    private static bool IsNoreturnBlock(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int depth)
    {
        if (depth > 4 || !blocks.TryGetValue(blockId, out var block))
        {
            return false;
        }

        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Throw:
                case SemanticStatement.Return:
                    return true;
                case SemanticStatement.ConditionalBranch:
                case SemanticStatement.IndirectBranch:
                    return false;
                case SemanticStatement.Branch branch:
                    return IsNoreturnBlock(branch.TargetBlock, blocks, depth + 1);
            }
        }

        return false;
    }

    private static TypeKey? ReceiverDeclaredType(
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? fields = null,
        INamedMethodResolver? named = null)
    {
        var current = Unwrap(receiver, assignments);
        var fromValue = TypeKeyOf(current);
        // load.unknown(display, off) 在字段折叠之前还没有类型。偏移上的声明类型
        // 就是这次虚调用的接收者（显示类捕获的 JSONNode、<>4__this 都是这样）。
        // 局部已经被标成 object 时也用字段类型：object 只覆盖 vtable 前缀。
        if (FieldDeclaredType(current, assignments, declaring, fields) is { } fromField
            && (fromValue is null || IsBareObject(fromValue.Value)))
        {
            return fromField;
        }

        // out/ref 槽或被标成值类型的类引用：`ldr x0, [json]` 读出的是对象指针，
        // 结果寄存器常常只剩 i64。基址已经是托管引用时，同形 ldr 是 obj->klass，不能当 this。
        // 只在 metadata 明确「这不是值类型」时认。2020–6000 的对象槽都是一枚指针。
        if (fromValue is null
            && TryReloadedClassReference(current, assignments, fields, declaring) is { } reloaded)
        {
            return reloaded;
        }

        // `(Type)array[i]` / `if (serializer is Serializer<T>)` 把局部收成更具体的派生类，定义仍是基类（不仅限于 System.Object）。
        // 虚槽要按收窄后的派生类型查，否则基类上找不到派生类声明的槽（如 Serializer<T>.ReadValue）。
        if (TypeKeyOf(receiver) is { Name.Length: > 0 } declared
            && !IsBareObject(declared)
            && (fromValue is null
                || IsBareObject(fromValue.Value)
                || (!TypeKey.SameDefinition(declared, fromValue.Value)
                    && fields?.IsAssignableTo(declared, fromValue.Value) is true)))
        {
            return declared;
        }

        if (fromValue is { Name.Length: > 0 })
        {
            return fromValue;
        }

        if (TypeKeyOf(receiver) is { Name.Length: > 0 } fromLocal)
        {
            return fromLocal;
        }

        // 接收者是 get_Default() / 其它已定名调用的返回值，局部还是 Unknown。
        // 返回类型就是这次 klass->vtable 的静态类型。对不上就保持未知。
        if (named is not null && TryProducedReferenceType(current, assignments, named) is { } produced)
        {
            return produced;
        }

        return receiver is SemanticExpression.Parameter { Index: -1 }
            || current is SemanticExpression.Parameter { Index: -1 }
            ? declaring
            : null;
    }

    private static TypeKey? TryProducedReferenceType(
        SemanticExpression current,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver named)
    {
        string? usage = current switch
        {
            SemanticExpression.Call { Method: { } key } call when TypeKeyOf(call) is null =>
                MethodUsage(key),
            SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } intrinsic =>
                DirectCalleeUsage(intrinsic, assignments),
            _ => null
        };
        if (usage is null)
        {
            return null;
        }

        TypeKey? found = null;
        foreach (var match in named.ResolveNamedMethods(usage))
        {
            if (ReturnTypeKey(match.ReturnType) is not { } type
                || type.Namespace == "System" && type.Name == "Void")
            {
                continue;
            }

            if (found is null)
            {
                found = type;
                continue;
            }

            if (!TypeKey.SameDefinition(found.Value, type))
            {
                return null;
            }
        }

        return found;
    }

    private static string? DirectCalleeUsage(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (intrinsic.Arguments.Length == 0)
        {
            return null;
        }

        var first = Unwrap(intrinsic.Arguments[0], assignments);
        return first is SemanticExpression.RuntimeIntrinsic token
            && token.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
            ? token.Name
            : null;
    }

    private static TypeKey? ReturnTypeKey(TypeConstraint? type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key } => key,
        TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } key } => key,
        _ => null
    };

    private static string MethodUsage(MethodKey key)
    {
        var type = key.DeclaringType;
        var fullName = string.IsNullOrEmpty(type.Namespace)
            ? type.Name
            : $"{type.Namespace}.{type.Name}";
        return string.IsNullOrEmpty(type.Assembly)
            ? $"metadata.method::{fullName}::{key.Name}"
            : $"metadata.method:{type.Assembly}:{fullName}::{key.Name}";
    }

    private static TypeKey? TryReloadedClassReference(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? fields,
        TypeKey declaring)
    {
        if (fields is null
            || expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load)
        {
            return null;
        }

        SemanticExpression basis;
        if (load.Arguments.Length == 1)
        {
            basis = load.Arguments[0];
        }
        else if (load.Arguments.Length >= 2 && SmallConstant(load.Arguments[1]) is 0)
        {
            basis = load.Arguments[0];
        }
        else
        {
            return null;
        }

        basis = Unwrap(basis, assignments);
        if (basis.Type is TypeConstraint.ManagedReference)
        {
            return null;
        }

        if (TypeKeyOf(basis) is not { Name.Length: > 0 } key
            || fields.IsValueType(key, declaring) != false)
        {
            return null;
        }

        return key;
    }

    private static bool IsBareObject(TypeKey type) =>
        string.Equals(type.Name, "Object", StringComparison.Ordinal)
        && type.Namespace is "System" or "";

    /// <summary>
    /// <c>load.unknown(owner, off)</c> / <c>load.compound(owner, off)</c> 的字段声明类型。
    /// owner 可以是已经标好类型的局部，也可以是 <c>new DisplayClass</c> 上的
    /// <c>metadata.type</c>。对不上或不是引用类型就放弃。
    /// </summary>
    private static TypeKey? FieldDeclaredType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        TypeKey declaring,
        IInstanceFieldLookup? fields)
    {
        if (fields is null
            || expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            || OwnerType(load.Arguments[0], assignments) is not { } owner)
        {
            return null;
        }

        return fields.FindInstanceField(owner, offset, declaring)?.Type
            is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } type }
            ? type
            : null;
    }

    private static TypeKey? OwnerType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (TypeKeyOf(current) is { Name.Length: > 0 } typed)
        {
            return typed;
        }

        if (TypeKeyOf(expression) is { Name.Length: > 0 } local)
        {
            return local;
        }

        if (current is SemanticExpression.RuntimeIntrinsic created
            && (created.Operation == RuntimeOperation.ObjectNew
                || created.Name.Contains("object_new", StringComparison.Ordinal))
            && created.Arguments.Length > 0)
        {
            return TypeUsageKey(created.Arguments[0]);
        }

        return null;
    }

    private static TypeKey? TypeUsageKey(SemanticExpression expression)
    {
        if (TypeKeyOf(expression) is { Name.Length: > 0 } typed)
        {
            return typed;
        }

        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            ? FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
            : null;
    }

    private static TypeKey? TypeKeyOf(SemanticExpression expression) => expression.Type switch
    {
        TypeConstraint.ManagedReference { Type: { } type } => type,
        TypeConstraint.ManagedByRef { Type: { } type } => type,
        TypeConstraint.ManagedValue { Type: var type } => type,
        _ => null
    };
}
