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

        var run = new VirtualDispatchFolding
        {
            t_contextType = method.Method.DeclaringType,
            t_instanceFields = resolver.InstanceFields,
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
        && first.Key == field.Key;

    /// <summary>当前这趟派发折叠用的字段表（两寄存器复合实参按字段布局打包要用）。</summary>
    private IInstanceFieldLookup? t_instanceFields;

    private VirtualDispatchFoldingResult ApplyCore(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi,
        Action<string> Lap)
    {
        var direct = FoldDirectVirtualCalls(method, resolver, abi);
        method = direct.Method;
        var folded = direct.Folded;
        Lap("direct");
        TraceStep("direct", method);

        // 两个接口方法共用一段 `+vtable; ldp; blr` 时，先按到达槽拆开再收。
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
                    method, callBlock, blocks, predecessors, singleAssignments, resolver, abi)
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
        Lap("reconverged");
        return new VirtualDispatchFoldingResult(
            collapsed.Method,
            folded + groups.Folded + skipped.Folded + invokers.Folded + leftover.Folded + collapsed.Folded);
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
        if (resolver.DispatchLayout is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout)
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
        method = ApplyTypeFlow(method, resolver.InstanceFields, HierarchyLayout(resolver));

        var assignments = SingleAssignments(method);
        AddAgreedMultiAssignments(method, assignments);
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
            s_narrowedReceivers.AddOrUpdate(copy, new NarrowedReceiver(narrowed));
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
        EvidenceSet evidence) =>
        new(
            info.Method,
            info.Name,
            receiver,
            arguments,
            CallDispatch.Virtual,
            info.ReturnsVoid ? VoidType(evidence) : info.ReturnType ?? returnType,
            evidence,
            info.ParameterTypes);

    private static TypeConstraint VoidType(EvidenceSet evidence) =>
        new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), evidence);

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
                ?? (IsGenericParameter(known) ? resolver.ResolveVirtualMethod(SystemObject, slot) : null)
                // 数组类没有自己的 metadata 定义：il2cpp 建数组类时 vtable 照抄父类 System.Array 的（Class::SetupVTable），
                // 再在后面追加泛型接口的实现。前面这些槽按 System.Array 定（stickman CBSettings 的 `androidPlatformLabels.Equals(value)`，接收者 string[]）。
                ?? (ManagedArrayType.IsArray(known) ? resolver.ResolveVirtualMethod(SystemArray, slot) : null)
            : resolver.ResolveVirtualMethod(SystemObject, slot);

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
        out bool successWhenTrue)
    {
        operand = condition;
        type = default;
        successWhenTrue = false;
        var inverted = false;
        var current = condition;
        while (current is SemanticExpression.Unary { Operator: "!" } negated)
        {
            inverted = !inverted;
            current = negated.Operand;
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

    /// <summary>
    /// <c>obj-&gt;klass-&gt;vtable[slot].method</c>（<c>VirtualInvokeData</c> 的后一半，单读 <c>+8</c> 或 <c>ldp</c> 的 part 1）就是 obj 上那个槽的虚方法：
    /// 按 obj 的静态类型（这次出现上收窄过的更准）定槽。完全共享体调参数 / 返回值里带 T 的虚方法时不直接 blr 槽里的方法指针，
    /// 而是取这一格的 MethodInfo 走它的 <c>invoker_method</c>（实参在 args[]、结果写返回缓冲：DOTween <c>DoStartup</c> 里
    /// <c>t.tweenPlugin.ConvertToStartValue(t, t.getter())</c>）。认不出时为 null。
    /// </summary>
    /// <summary>
    /// 完全共享体经接口调形参 / 返回值带 T 的方法时不 blr 调用数据里的方法指针，而是取它的 MethodInfo（<c>VirtualInvokeData.method</c>，+8）
    /// 交给 <c>invoker_method</c>（Mirror <c>SyncSet&lt;T&gt;.SymmetricExceptWith</c> 的 <c>enumerator.Current</c>）。MethodInfo 是 <c>load(D, 8)</c>，
    /// D 是 <c>GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c>（快 / 慢路径钻石与普通接口调用同一套，<see cref="TryTraceInterfaceResolve"/>）
    /// 交回的调用数据：方法按接口和槽号定，obj 必须就是 invoker 的接收者。
    /// </summary>
    internal static DispatchMethodInfo? InterfaceSlotMethod(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver)
    {
        if (ReceiverKey(receiver) is not { } receiverKey)
        {
            return null;
        }

        var read = Unwrap(methodInfo, assignments);
        var data = read switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var basis, var displacement] }
                when SmallConstant(displacement) == 8 => basis,
            // ldp x0, x1, [D]：成对读调用数据的第 1 路。
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] }
                when SmallConstant(part) == 1
                    && Unwrap(pair, assignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var pairBase, ..] } loaded
                    && (loaded.Arguments.Length == 1 || SmallConstant(loaded.Arguments[1]) == 0) => pairBase,
            _ => null
        };
        if (data is null
            || !TryTraceInterfaceResolve(
                data,
                receiverKey,
                assignments,
                ImmutableDictionary<int, ImmutableArray<SemanticExpression>>.Empty,
                resolver.DispatchLayout,
                out var interfaceName,
                out var slot,
                out var closed)
            || string.IsNullOrEmpty(interfaceName)
            || resolver.ResolveInterfaceMethod(interfaceName, slot, declaring) is not { } resolved)
        {
            return null;
        }

        return new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.Inflate(resolved, closed);
    }

    internal static DispatchMethodInfo? VtableSlotMethod(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout)
        {
            return null;
        }

        var read = Unwrap(methodInfo, assignments);
        var half = 0L;
        if (read is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] })
        {
            if (SmallConstant(part) != 1)
            {
                return null;
            }

            read = Unwrap(pair, assignments);
            half = 8;
        }

        if (!TryMemoryOffset(read, assignments, out var basis, out var offset)
            || !IsKlassOf(basis, receiver, assignments)
            || offset + half - layout.Vtable - 8 is var delta && (delta < 0 || delta % layout.InterfaceOffsetPairSize != 0))
        {
            return null;
        }

        var slot = (offset + half - layout.Vtable - 8) / layout.InterfaceOffsetPairSize;
        return slot is >= ushort.MaxValue
            ? null
            : new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.ResolveVirtualOnReceiver(
                receiver,
                ReceiverDeclaredType(receiver, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                (int)slot,
                resolver);
    }

    /// <summary>
    /// 控制流尾合并的多定义 vtable 槽（Clang 把两条分支的 <c>invoker(slot.ptr, slot.method, obj, args, ret)</c> 合到同一汇合块，
    /// 如 <c>SerializationUtility.DeserializeValue&lt;T&gt;</c> 的 <c>if (CanEmit) s = Get&lt;T&gt;(); else s = (Serializer&lt;T&gt;)Get(typeof(T)); return s.ReadValue(reader);</c>）：
    /// 当 <paramref name="methodInfo"/> 的每一条定义都从 <paramref name="receiver"/> 对应定义对象的 <c>klass</c> 在**同一个**合法 vtable 槽号处读出 MethodInfo，
    /// 且所有分支上接收者都具备同一静态声明类型（可按该槽号解出唯一虚方法）时，返回该虚方法。
    /// </summary>
    internal static DispatchMethodInfo? VtableSlotMethodMerged(
        SemanticExpression methodInfo,
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? allAssignments,
        IVirtualDispatchResolver resolver)
    {
        if (allAssignments is null
            || resolver.DispatchLayout is not { Vtable: > 0, InterfaceOffsetPairSize: > 0 } layout
            || methodInfo is not SemanticExpression.Local methodLocal
            || !allAssignments.TryGetValue(methodLocal.Id, out var methodDefs)
            || methodDefs.Length < 2)
        {
            return null;
        }

        var receiverDefs = receiver is SemanticExpression.Local receiverLocal && allAssignments.TryGetValue(receiverLocal.Id, out var rDefs) && rDefs.Length > 0
            ? rDefs
            : [receiver];

        long? commonSlot = null;
        foreach (var def in methodDefs)
        {
            var read = Unwrap(def, assignments);
            var half = 0L;
            if (read is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var part, ..] })
            {
                if (SmallConstant(part) != 1)
                {
                    return null;
                }

                read = Unwrap(pair, assignments);
                half = 8;
            }

            if (!TryMemoryOffset(read, assignments, out var basis, out var offset)
                || offset + half - layout.Vtable - 8 is var delta && (delta < 0 || delta % layout.InterfaceOffsetPairSize != 0))
            {
                return null;
            }

            // 每一条分支读的 klass 都必须对应接收者的一条定义对象。
            if (!receiverDefs.Any(arm => IsKlassOf(basis, arm, assignments)))
            {
                return null;
            }

            var slot = delta / layout.InterfaceOffsetPairSize;
            if (slot >= ushort.MaxValue || (commonSlot is { } prev && prev != slot))
            {
                return null;
            }

            commonSlot = slot;
        }

        if (commonSlot is not { } resolvedSlot)
        {
            return null;
        }

        // 所有分支的接收者必须同意同一个静态类型（每条分支的 DeclaredType 一致）。
        TypeKey? commonType = null;
        foreach (var arm in receiverDefs)
        {
            var armType = ReceiverDeclaredType(arm, declaring, assignments, resolver.InstanceFields, resolver as INamedMethodResolver);
            if (armType is null)
            {
                return null;
            }

            if (commonType is null)
            {
                commonType = armType;
            }
            else if (!TypeKey.SameDefinition(commonType.Value, armType.Value))
            {
                return null;
            }
        }

        return commonType is null
            ? null
            : new VirtualDispatchFolding { t_instanceFields = resolver.InstanceFields }.ResolveVirtualOnReceiver(receiver, commonType, (int)resolvedSlot, resolver);
    }

    private static bool TryDirectVirtualSlot(
        SemanticExpression methodPtr,
        SemanticExpression receiver,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int slot)
    {
        slot = 0;
        var current = UnwrapInvokeDataHalf(methodPtr, assignments);
        if (!TryMemoryOffset(current, assignments, out var basis, out var offset)
            || !IsKlassOf(basis, receiver, assignments)
            || VtableSlot(offset, layout) is not { } resolved)
        {
            return false;
        }

        slot = resolved;
        return true;
    }

    /// <summary>
    /// <c>ldp</c> 一次取出 <c>VirtualInvokeData</c> 时，methodPtr 是
    /// <c>load.compound_part(pair, 0)</c>，隐藏 MethodInfo* 是 part 1。
    /// 槽号在 pair 的基址偏移上，两半都指向同一槽。
    /// </summary>
    private static SemanticExpression UnwrapInvokeDataHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SmallConstant(part.Arguments[1]) is 0 or 1)
        {
            return Unwrap(part.Arguments[0], assignments);
        }

        return current;
    }

    private static int? VtableSlot(long offset, InterfaceDispatchFacts layout)
    {
        if (offset < layout.Vtable || layout.InterfaceOffsetPairSize <= 0)
        {
            return null;
        }

        var delta = offset - layout.Vtable;
        if (delta % layout.InterfaceOffsetPairSize == 0)
        {
            var slot = delta / layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? (int)slot : null;
        }

        if (delta >= 8 && (delta - 8) % layout.InterfaceOffsetPairSize == 0)
        {
            var slot = (delta - 8) / layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? (int)slot : null;
        }

        return null;
    }

    private static bool IsKlassOf(
        SemanticExpression expression,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 1
            } klass
            && SameReceiver(klass.Arguments[0], receiver, assignments))
        {
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 2
            } load
            && SameReceiver(load.Arguments[0], receiver, assignments)
            && SmallConstant(load.Arguments[1]) is 0)
        {
            return true;
        }

        // codegen 是 `klass = obj->klass; ldp [klass, #vtable+slot]`。klass 那次
        // load 被前向代换成接收者自己之后，vtable 位移就直接加在实例上。
        // 位移仍须落在画像里的 vtable 槽上（调用方 VtableSlot 已判），不是实例字段。
        // TypeInfo / metadata 句柄不是对象，不能走这条。
        return !IsMetadataUsage(current)
            && SameReceiver(current, receiver, assignments);
    }

    private static bool SameReceiver(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        left = ReceiverObject(left, assignments);
        right = ReceiverObject(right, assignments);
        if (ReceiverKey(left) is { } leftKey
            && ReceiverKey(right) is { } rightKey)
        {
            return leftKey == rightKey;
        }

        return SameExpression(left, right);
    }

    /// <summary>
    /// 引用类型之间的转换（castclass 成功、as 非空）与内联只读字段取值器（<c>InlinedAccessorKind.Getter</c>）都不换对象：
    /// <c>((T)obj).M()</c> 的 klass 从 <c>obj</c> 读，<c>enumerator.Current.M()</c> 的 klass 常仍从内联字段
    /// <c>enumerator._currentValue</c> 读，两边是同一个接收者实例（仅用于接收者同一性判别，不改写发射的接收者表达式）。
    /// </summary>
    private static SemanticExpression ReceiverObject(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        for (var depth = 0; depth < 4; depth++)
        {
            if (TryAsTypeOperand(current, out var operand, out _))
            {
                current = Unwrap(operand, assignments);
                continue;
            }

            if (current is SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: { } inlinedField,
                    Arguments.IsDefaultOrEmpty: true
                } inlinedGetter)
            {
                current = new SemanticExpression.Field(
                    inlinedField,
                    inlinedGetter.Receiver,
                    inlinedGetter.Receiver is null,
                    inlinedGetter.Type,
                    inlinedGetter.Evidence);
                continue;
            }

            break;
        }

        return current;
    }

    private static bool TryMemoryOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression basis,
        out long offset)
    {
        basis = expression;
        offset = 0;
        var current = Unwrap(expression, assignments);
        // 地址先单独算好再读（`add x8, x9, #0x1c8; …; ldr x2, [x8]`）：`load(klass + 位移)` 与 `load(klass, 位移)` 读的是同一格。
        // clang 把几条臂上的虚调用并成一次 `br`、各臂只算槽地址时就是这样（MMLineRendererCircle.DrawCircle 的三个 case），
        // 拆回各臂之后地址仍是一整个和，槽号认不出，三次 DrawCircleX/Y/Z() 留成了 call.indirect。
        if (current is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 1 } single
            && IsMemoryLoad(single.Name)
            && Unwrap(single.Arguments[0], assignments) is SemanticExpression.Binary { Operator: "+" } sum)
        {
            if (SemanticConstants.TryInt64(sum.Right, out offset))
            {
                basis = sum.Left;
                return true;
            }

            if (SemanticConstants.TryInt64(sum.Left, out offset))
            {
                basis = sum.Right;
                return true;
            }

            offset = 0;
            return false;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Arguments.Length: 2
            } load
            || !IsMemoryLoad(load.Name)
            || !SemanticConstants.TryInt64(load.Arguments[1], out offset))
        {
            return false;
        }

        basis = load.Arguments[0];
        return true;
    }

    private static bool IsMemoryLoad(string name) =>
        name is "load.unknown" or "load.compound";

    private sealed record FoldPlan(
        IReadOnlyDictionary<int, SemanticBlock> Rewrites);

    /// <summary>
    /// 泛型虚 / 接口调用（il2cpp <c>GenericInterfaceFuncInvoker</c> / <c>GenericVirtualFuncInvoker</c>）内联之后：读 klass、按 <c>M-&gt;slot</c> 算 vtable 项
    /// （接口要先搜 interfaceOffsets，搜不到走慢路径 resolve），<c>mi = GetGenericVirtualMethod(项.method, M)</c>，最后 <c>mi-&gt;virtualMethodPointer(obj, 实参…, mi)</c>。
    /// 名字来自 M，从 klass 读到查找整段都是派发协议，和普通接口调用一样一次跳过，不留给后面各层一条条认。
    /// </summary>
    private FoldPlan? TryPlanGenericVirtualDispatch(
        SemanticMethod method,
        SemanticBlock callBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        if (FindIndirectCall(callBlock) is not { } indirect
            || indirect.Call.Arguments.Length < 3
            || ReceiverKey(indirect.Call.Arguments[0]) is not { } receiverKey
            || GenericVirtualLookupNormalization.LookedUpMethod(indirect.Call, singleAssignments) is null
            || resolver is not INamedMethodResolver named)
        {
            return null;
        }

        // 接口快路径可能已被 InterfaceLookupFastPathFolding 折叠成单条 `call.unknown<interface>(obj, M->klass, M->slot)`，
        // 此时不存在前置 klassLoad 块；直接为该泛型虚/接口调用定名，前奏查表语句交由死局部与 DropSpentGenericVirtualLookups 清理。
        if (FindClosestKlassLoad(callBlock.Id, receiverKey, blocks, predecessors) is not { } klassBlock
            || FindKlassLoadIndex(klassBlock, receiverKey) is not { } klassLoadIndex
            || CollectRegion(klassBlock.Id, callBlock.Id, receiverKey, blocks) is not { } region
            || HasSideEntry(klassBlock.Id, region, predecessors))
        {
            if (MethodInfoCallFolding.NameGenericVirtualCall(method, indirect.Call, named, abi, t_instanceFields as IStaticFieldLookup) is not { } directCall)
            {
                return null;
            }

            var statementsOf = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.ToBuilder());
            statementsOf[callBlock.Id][indirect.Index] = ReplaceIndirectCall(callBlock.Statements[indirect.Index], directCall);
            var lookupLocal = GenericVirtualLookupNormalization.IsLoadedFromHidden(indirect.Call, singleAssignments);
            var candidates = new HashSet<(int Block, int Index)>();
            var entryLocals = new HashSet<int>();
            if (lookupLocal is { } lookupId
                && singleAssignments.TryGetValue(lookupId, out var lookupDef)
                && lookupDef is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var slotMethod, ..] })
            {
                if (Unwrap(slotMethod, singleAssignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local entryLocal, ..] }
                    && singleAssignments.TryGetValue(entryLocal.Id, out var entryDef)
                    && entryDef is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Interface })
                {
                    entryLocals.Add(entryLocal.Id);
                }

                foreach (var block in method.Blocks)
                {
                    var stmts = statementsOf[block.Id];
                    for (var idx = 0; idx < stmts.Count; idx++)
                    {
                        if (stmts[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                            && (target.Id == lookupId || entryLocals.Contains(target.Id)))
                        {
                            candidates.Add((block.Id, idx));
                        }
                    }
                }
            }

            var removed = DeadBookkeeping(method, statementsOf, candidates);
            var directRewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                if (block.Id != callBlock.Id && !removed.Any(item => item.Block == block.Id))
                {
                    continue;
                }

                var stmts = statementsOf[block.Id];
                for (var idx = stmts.Count - 1; idx >= 0; idx--)
                {
                    if (removed.Contains((block.Id, idx)))
                    {
                        stmts.RemoveAt(idx);
                    }
                }

                directRewritten[block.Id] = new SemanticBlock(block.Id, stmts.ToImmutable(), block.ExceptionSuccessors);
            }

            return new FoldPlan(directRewritten);
        }

        if (MethodInfoCallFolding.NameGenericVirtualCall(method, indirect.Call, named, abi, t_instanceFields as IStaticFieldLookup) is not { } call
            || ArgumentDefinitionsAfterKlassLoad(
                method, klassBlock, klassLoadIndex, region, callBlock.Id, indirect.Index, receiverKey, blocks, singleAssignments, null,
                call.Receiver is { } instance ? [instance, .. call.Arguments] : call.Arguments) is not { } kept)
        {
            return null;
        }

        var rewrittenKlass = new SemanticBlock(
            klassBlock.Id,
            klassBlock.Statements.Take(klassLoadIndex).Concat(kept).ToImmutableArray().Add(
                new SemanticStatement.Branch(callBlock.Id, klassBlock.Statements[klassLoadIndex].Evidence)),
            klassBlock.ExceptionSuccessors);
        return new FoldPlan(new Dictionary<int, SemanticBlock>
        {
            [klassBlock.Id] = rewrittenKlass,
            [callBlock.Id] = ReplaceStatement(callBlock, indirect.Index, ReplaceIndirectCall(callBlock.Statements[indirect.Index], call))
        });
    }

    /// <summary>
    /// 派发区域（读 klass 到 blr 之间）跳过时，入口块读 klass 之后的那一段里哪些语句得留下（按原来的次序，放到跳转之前）；留不住返回 null，这次不折。
    ///
    /// 能丢的只有派发协议自己的东西：没有副作用、折完之后又没人读的计算（klass、interfaceOffsets、槽号、vtable 项），和协议自己的查找调用
    /// （<see cref="IsDispatchLookup"/>）。区域里别的都是代码——编译器把什么都可能排进这一段：
    /// <list type="bullet">
    /// <item>实参的定义（clang 常把 <c>mov x20, "x"</c> 排在 klass 读后面），不留的话实参成了没赋过值的局部；</item>
    /// <item>后面还要读的值（<c>ldp q9, q1, [sp, #208]</c> 把一颗矩阵的两列读进 callee-saved 寄存器，调用之后才用：Cinemachine
    /// GetScreenSpaceGroupBoundingBox 里这几句连同整段一起丢了，矩阵的八个分量成了「未定义局部值」）——以前只留实参的定义；</item>
    /// <item>有副作用的语句（同臂的用户调用、未知调用）：以前结果不是实参的调用连同这一段一起丢了，是实参的整次不折。照原样留着。</item>
    /// </list>
    /// 「后面还读不读」按折完之后算：读它的语句自己在被跳过的那一段里的不算；blr 那一句只算折出来的调用用到的（目标指针、隐藏 MethodInfo 是协议）；
    /// 读它的是一句没有副作用的局部赋值、那颗局部折完之后又没人读的（从查找结果里取方法指针的那几句）也不算。
    /// 区域深处（不一定走到）的块里只能有协议：那里有代码、或者定义了后面要读的值，就不折。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? ArgumentDefinitionsAfterKlassLoad(
        SemanticMethod method,
        SemanticBlock klassBlock,
        int klassLoadIndex,
        IReadOnlySet<int> region,
        int callBlock,
        int callIndex,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments,
        IEnumerable<SemanticExpression> arguments)
    {
        var readers = ReadersOf(method);
        var callLocals = arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        var liveness = new Dictionary<int, bool>();
        bool Skipped(int block, int index) => region.Contains(block) && (block != klassBlock.Id || index >= klassLoadIndex);
        bool Live(int local)
        {
            if (liveness.TryGetValue(local, out var known))
            {
                return known;
            }

            // 环上的（互相只读对方的几颗局部）按没人读算。
            liveness[local] = false;
            foreach (var (block, index) in readers.Of(local))
            {
                if (Skipped(block, index))
                {
                    continue;
                }

                if (block == callBlock && index == callIndex)
                {
                    if (callLocals.Contains(local))
                    {
                        return liveness[local] = true;
                    }

                    continue;
                }

                if (blocks.TryGetValue(block, out var owner)
                    && owner.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: var read }
                    && AsyncStateMachineGraph.IsSideEffectFree(read)
                    && (copied.Id == local || !Live(copied.Id)))
                {
                    continue;
                }

                return liveness[local] = true;
            }

            return false;
        }

        bool Lookup(SemanticExpression value) => IsDispatchLookup(value, receiverKey, singleAssignments, assignments);
        string? owner = s_traceKept ? method.Method.ToString() : null;

        // 区域内必定执行的割点块（从 klassBlock 到 callBlock 的每条路径都必经、且块内没有跳出区域或早退的边）：
        // Clang 常把后续调用的 GOT 元数据加载 / 字符串常量排进泛接口查找的汇合块（如 B67），
        // 这些块和 klassBlock 一样必然执行，其中后面还要读的值照常保留并按原序放在跳转之前即可。
        var mustExecute = CollectMustExecuteRegionBlocks(klassBlock.Id, callBlock, region, blocks);
        var mustExecuteSet = mustExecute.ToHashSet();

        foreach (var id in region)
        {
            if (id == klassBlock.Id || id == callBlock || mustExecuteSet.Contains(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                var protocol = statement switch
                {
                    SemanticStatement.Branch or SemanticStatement.ConditionalBranch => true,
                    SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } =>
                        (AsyncStateMachineGraph.IsSideEffectFree(value) || Lookup(value)) && !Live(target.Id),
                    SemanticStatement.Expression { Value: var value } => Lookup(value),
                    _ => false
                };
                if (!protocol)
                {
                    if (owner is not null)
                    {
                        Console.Error.WriteLine($"[dispatch-keep] 不折 {owner} B{id}: {Shorten(SemanticDump.Statement(statement))}");
                    }

                    return null;
                }
            }
        }

        var needed = new HashSet<int>(callLocals);
        var kept = new List<SemanticStatement>();

        // 从靠近 callBlock 的必经割点块逆序扫回 klassBlock：kept.Insert(0, ...) 保证最终语句仍保持
        // klassBlock -> mustExecute[0] -> ... -> mustExecute[^1] -> callBlock 的精确执行次序。
        bool ScanBlockBackwards(SemanticBlock scanBlock, int startIndex)
        {
            for (var index = scanBlock.Statements.Length - 1; index >= startIndex; index--)
            {
                var statement = scanBlock.Statements[index];
                switch (statement)
                {
                    case SemanticStatement.Branch or SemanticStatement.ConditionalBranch:
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    {
                        var argument = needed.Contains(target.Id);
                        var wanted = argument || Live(target.Id);
                        if (Lookup(value))
                        {
                            if (wanted)
                            {
                                return false;
                            }

                            continue;
                        }

                        if (!wanted && AsyncStateMachineGraph.IsSideEffectFree(value))
                        {
                            continue;
                        }

                        if (owner is not null && !(argument && AsyncStateMachineGraph.IsSideEffectFree(value)))
                        {
                            Console.Error.WriteLine($"[dispatch-keep] 留下 {owner} B{scanBlock.Id}:{index}: {Shorten(SemanticDump.Statement(statement))}");
                        }

                        kept.Insert(0, statement);
                        needed.Remove(target.Id);
                        needed.UnionWith(SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        continue;
                    }

                    case SemanticStatement.Expression { Value: var value } when Lookup(value):
                        continue;
                    default:
                        if (owner is not null)
                        {
                            Console.Error.WriteLine($"[dispatch-keep] 留下 {owner} B{scanBlock.Id}:{index}: {Shorten(SemanticDump.Statement(statement))}");
                        }

                        kept.Insert(0, statement);
                        needed.UnionWith(SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        continue;
                }
            }

            return true;
        }

        for (var i = mustExecute.Count - 1; i >= 0; i--)
        {
            if (!ScanBlockBackwards(blocks[mustExecute[i]], 0))
            {
                return null;
            }
        }

        if (!ScanBlockBackwards(klassBlock, klassLoadIndex))
        {
            return null;
        }

        foreach (var id in region)
        {
            if (id != klassBlock.Id && id != callBlock && !mustExecuteSet.Contains(id) && blocks.TryGetValue(id, out var block)
                && block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && needed.Contains(target.Id)))
            {
                return null;
            }
        }

        return [.. kept];

        static string Shorten(string text) => text.Length > 160 ? text[..160] : text;
    }

    /// <summary>
    /// 找出派发区域内所有从 <paramref name="klassId"/> 到 <paramref name="callId"/> 必经且按严格线性顺序排列的内部割点块：
    /// 区域内任意不经过该块的路径均无法从 klassId 到达 callId，且该块所有后继均留在区域（含 callId）内。
    /// </summary>
    private static List<int> CollectMustExecuteRegionBlocks(
        int klassId,
        int callId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (klassId == callId || !blocks.ContainsKey(klassId))
        {
            return [];
        }

        // 先确认整块区域从 klassId 出发除了 callId 之外没有外逃边。
        bool CanReach(int start, int target, int forbidden)
        {
            if (start == forbidden)
            {
                return false;
            }

            var seen = new HashSet<int> { start };
            var queue = new Queue<int>();
            queue.Enqueue(start);
            while (queue.Count > 0)
            {
                var current = queue.Dequeue();
                if (current == target)
                {
                    return true;
                }

                if (!region.Contains(current) || current == callId || !blocks.TryGetValue(current, out var currentBlock))
                {
                    continue;
                }

                foreach (var next in SemanticReachability.Successors(currentBlock))
                {
                    if (next == forbidden)
                    {
                        continue;
                    }

                    if ((next == target || region.Contains(next)) && seen.Add(next))
                    {
                        queue.Enqueue(next);
                    }
                }
            }

            return false;
        }

        if (!CanReach(klassId, callId, forbidden: -1))
        {
            return [];
        }

        var cutVertices = new List<int>();
        foreach (var id in region)
        {
            if (id == klassId || id == callId || !blocks.TryGetValue(id, out var candidate))
            {
                continue;
            }

            // 异常边或跳出区域的边说明不是纯内部必经块。
            if (!candidate.ExceptionSuccessors.IsDefaultOrEmpty
                || SemanticReachability.Successors(candidate).Any(next => next != callId && !region.Contains(next)))
            {
                continue;
            }

            if (CanReach(klassId, id, forbidden: callId)
                && CanReach(id, callId, forbidden: klassId)
                && !CanReach(klassId, callId, forbidden: id))
            {
                cutVertices.Add(id);
            }
        }

        if (cutVertices.Count <= 1)
        {
            return cutVertices;
        }

        // 所有割点严格构成 klassId -> c1 -> c2 -> ... -> callId 的全序：按从 klassId 出发到达顺序排列。
        cutVertices.Sort((a, b) =>
        {
            if (a == b)
            {
                return 0;
            }

            return CanReach(klassId, a, forbidden: b) ? -1 : 1;
        });
        return cutVertices;
    }

    /// <summary>IL2CPP_TRACE_DISPATCHKEEP=1：跳过派发区域时留下的语句（实参的纯定义以外的：后面还要读的值、有副作用的代码），和因为区域深处有代码而不折的。</summary>
    private static readonly bool s_traceKept = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DISPATCHKEEP") == "1";

    /// <summary>
    /// 派发协议自己的查找调用：接口槽查询（全程序 helper 识别绑成 Interface / Virtual 的；没绑的看实参——(对象, 接口 klass, 槽号) 或 (槽号, 对象, 接口 klass)），
    /// 和泛型虚方法的 <c>mi = 查找(项, M)</c>（第二个实参是泛型方法 usage）。别的调用是代码，不是协议：
    /// 以前「三个以上实参的未知调用」一律算查询，<c>memcpy(dst, src, n)</c> 也是这个样子。
    /// </summary>
    private static bool IsDispatchLookup(
        SemanticExpression value,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } call)
        {
            return false;
        }

        if (call.Operation is { } bound)
        {
            return bound is RuntimeOperation.Interface or RuntimeOperation.Virtual;
        }

        return MatchInterfaceResolve(call, receiverKey, singleAssignments, assignments) is not null
            || call.Arguments.Length >= 2 && IsGenericMethodUsage(call.Arguments[1], singleAssignments);
    }

    private static bool IsGenericMethodUsage(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        for (var depth = 0; depth < 8 && value is SemanticExpression.Local local && singleAssignments.TryGetValue(local.Id, out var defined); depth++)
        {
            value = defined;
        }

        return value is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("metadata.method:", StringComparison.Ordinal);
    }

    /// <summary>局部 → 读它的语句（块号、语句位置）。赋值目标本身不算读，目标的接收者 / 下标算。</summary>
    private sealed class LocalReaders
    {
        private static readonly IReadOnlyList<(int Block, int Index)> None = [];
        private readonly Dictionary<int, List<(int Block, int Index)>> _readers = [];

        public LocalReaders(SemanticMethod method)
        {
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } ? written : null;
                    foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                    {
                        if (ReferenceEquals(local, target))
                        {
                            continue;
                        }

                        if (!_readers.TryGetValue(local.Id, out var sites))
                        {
                            _readers[local.Id] = sites = [];
                        }

                        if (sites.Count == 0 || sites[^1] != (block.Id, index))
                        {
                            sites.Add((block.Id, index));
                        }
                    }
                }
            }
        }

        public IReadOnlyList<(int Block, int Index)> Of(int local) => _readers.TryGetValue(local, out var sites) ? sites : None;
    }

    private sealed class MethodGraphCache
    {
        public readonly Lock Gate = new();
        public LocalReaders? Readers;
        public int BlocksCount = -1;
        public IReadOnlyDictionary<int, IReadOnlyList<int>>? Predecessors;
        public Dictionary<int, SemanticBlock>? Blocks;
    }

    private static readonly ConditionalWeakTable<SemanticMethod, MethodGraphCache> s_methodGraphCache = new();

    private static LocalReaders ReadersOf(SemanticMethod method)
    {
        var entry = s_methodGraphCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            return entry.Readers ??= new LocalReaders(method);
        }
    }

    private FoldPlan? TryPlanInterfaceDispatch(
        SemanticMethod method,
        SemanticBlock callBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        // 1) 本块里的 call.indirect（blr）：拿到 receiver。
        if (FindIndirectCall(callBlock) is not { } indirect)
        {
            return null;
        }

        var (callIndex, indirectCall) = indirect;
        if (indirectCall.Arguments.Length < 2
            || ReceiverKey(indirectCall.Arguments[0]) is not { } receiverKey
            || TargetsResolvedMethodInfo(indirectCall, singleAssignments))
        {
            return null;
        }

        var receiver = indirectCall.Arguments[0];

        // 慢路径经常被 try 拆开：resolve 在一个 catch 边块，blr 在另一个。
        // 那时没有完整的 klass-load 区域，但 VirtualInvokeData 的赋值链仍是确凿事实。
        if (TryPlanSlowPathByInvokeData(
                method,
                callBlock,
                callIndex,
                indirectCall,
                receiver,
                receiverKey,
                singleAssignments,
                assignments,
                resolver,
                abi) is { } slowPath)
        {
            return slowPath;
        }

        // 2) 分发子图入口必须先定：同一接收者上连续几次接口调用时，方法里会有好几段
        // klass load + resolve。按块表顺序拿第一段，会把后面几次的区域拉得太宽。
        // 从本 call.indirect 沿前驱找最近的那次 klass load，才是这一次派发的入口。
        if (FindClosestKlassLoad(
                callBlock.Id,
                receiverKey,
                blocks,
                predecessors) is not { } klassBlock
            || FindKlassLoadIndex(klassBlock, receiverKey) is not { } klassLoadIndex
            || CollectRegion(klassBlock.Id, callBlock.Id, receiverKey, blocks) is not { } region)
        {
            return null;
        }

        // 3) 定派发目标：只在这一段子图里找。整方法搜会把三次 `IGrabbable` 调用的
        // resolve 混在一起，旧逻辑直接放弃。
        var scoped = ScopedBlocks(region, callBlock.Id, blocks);
        var resolve = FindInterfaceResolve(scoped, receiverKey, singleAssignments, assignments);
        var target = resolve is not null
            ? new DispatchTarget(
                receiver,
                resolve.InterfaceFullName,
                resolve.Slot,
                ImmutableArray<SemanticExpression>.Empty,
                resolve.Closed)
            : FindFastPathTarget(
                scoped, receiver, receiverKey, resolver, singleAssignments, assignments);
        if (target is null)
        {
            return null;
        }

        // 4) metadata 定名，并据签名从内联调用里切出真正的用户参数。il2cpp 调用的实参
        // 顺序是 [receiver, 用户参数…, 隐藏 MethodInfo*, methodPtr]；只剩 receiver 是零参
        // 的特例。实参个数与签名对不上（不该出现的槽位被填了值）就不折叠，免得写错参数。
        if (resolver.ResolveInterfaceMethod(
                target.InterfaceFullName,
                target.Slot,
                method.Method.DeclaringType) is not { } resolved)
        {
            return null;
        }

        var info = Inflate(resolved, target.Closed);
        var extras = CollectFramePassedAggregates(method, callBlock, callIndex, singleAssignments, abi);
        if (TryExtractUserArguments(indirectCall, info, singleAssignments, abi, extras) is not { } userArguments)
        {
            return null;
        }

        target = target with { UserArguments = userArguments };

        // 5) 区域中间不能有外来边——否则跳过前缀会丢掉那些入口。
        // klass 块自己可以有多个前驱：foreach 的 continue 会回到「读 klass + 派发」
        // 那一块，那正好是下一次 MoveNext，不是另一段被共享的分发。
        // 改写策略是把 klass 块收成「前缀 + goto call」，并不去改入口边。
        if (HasSideEntry(klassBlock.Id, region, predecessors))
        {
            return null;
        }

        // 6) klass 块留下前缀，其后改跳到 call 块；slot 循环因此不可达。
        if (ArgumentDefinitionsAfterKlassLoad(
                method, klassBlock, klassLoadIndex, region, callBlock.Id, callIndex, receiverKey, blocks, singleAssignments, assignments,
                [receiver, .. target.UserArguments]) is not { } kept)
        {
            return null;
        }

        var prefix = klassBlock.Statements.Take(klassLoadIndex).Concat(kept).ToImmutableArray();
        var skipEvidence = klassBlock.Statements[klassLoadIndex].Evidence;
        var rewrittenKlass = new SemanticBlock(
            klassBlock.Id,
            prefix.Add(new SemanticStatement.Branch(callBlock.Id, skipEvidence)),
            klassBlock.ExceptionSuccessors);

        // 7) 重写 call 块：把 call.indirect 换成接口调用，其余副作用语句原样保留。
        var call = new SemanticExpression.Call(
            info.Method,
            info.Name,
            receiver,
            target.UserArguments,
            CallDispatch.Interface,
            info.ReturnType ?? indirectCall.Type,
            indirectCall.Evidence,
            info.ParameterTypes,
            StructureReturn: IndirectResultAbi.Admit(info.ReturnType, indirectCall.StructureReturn, abi));
        var originalStatement = callBlock.Statements[callIndex];
        var newCallBlock = ReplaceStatement(
            callBlock,
            callIndex,
            ReplaceIndirectCall(originalStatement, call));

        return new FoldPlan(new Dictionary<int, SemanticBlock>
        {
            [klassBlock.Id] = rewrittenKlass,
            [callBlock.Id] = newCallBlock
        });
    }

    /// <summary>
    /// il2cpp 的接口慢路径：<c>il2cpp_codegen_get_interface_invoke_data(slot, obj, iface)</c>
    /// 返回 <c>VirtualInvokeData { methodPtr, method }</c>，随后 <c>ldp</c> 拆成两个寄存器
    /// 再 <c>blr</c>。源码就是一次接口调用。try/catch 把这块拆开时，不能再要求完整的
    /// klass-load 区域——invoke data 的赋值链本身已经够当事实。
    /// </summary>
    private FoldPlan? TryPlanSlowPathByInvokeData(
        SemanticMethod method,
        SemanticBlock callBlock,
        int callIndex,
        SemanticExpression.RuntimeIntrinsic indirectCall,
        SemanticExpression receiver,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        _ = receiver;
        if (!TryTraceInterfaceResolveFromCall(
                indirectCall,
                receiverKey,
                singleAssignments,
                assignments,
                resolver.DispatchLayout,
                out var interfaceName,
                out var slot,
                out var closed))
        {
            return null;
        }

        var info = resolver.ResolveInterfaceMethod(
            interfaceName,
            slot,
            method.Method.DeclaringType) is { } resolved
            ? Inflate(resolved, closed)
            : null;
        var extras = CollectFramePassedAggregates(method, callBlock, callIndex, singleAssignments, abi);
        if (info is null
            || TryExtractUserArguments(indirectCall, info, singleAssignments, abi, extras) is null)
        {
            return null;
        }

        // 先把同一 (接收者, 接口, 槽) 的各次 blr 改成具名调用，再删簿记。簿记（槽查询、读 VirtualInvokeData 的那几句）
        // 只在它的值不再有别人读时才删：clang 把几次接口调用的 `ldp; blr` 并成一份时，共享块里那次调用的方法指针
        // 是几臂汇合的局部，同槽那几臂的定义也「追得到这个槽」。按追到的槽整方法删，汇合局部只剩别的槽那一臂的定义，
        // 下一轮共享调用就整个绑成那一臂的重载（StartAnimation：BackgroundPositionX/Y 两臂被绑成 FontDefinition 的 Start）。
        var statementsOf = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.ToBuilder());
        var calls = new HashSet<(int Block, int Index)>();
        var candidates = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            var statements = statementsOf[block.Id];
            for (var index = 0; index < statements.Count; index++)
            {
                if (FindNestedIndirectCall(statements[index]) is { } site
                    && ReceiverKey(site.Arguments[0]) == receiverKey
                    && TryTraceInterfaceResolveFromCall(
                        site,
                        receiverKey,
                        singleAssignments,
                        assignments,
                        resolver.DispatchLayout,
                        out var siteName,
                        out var siteSlot,
                        out var siteClosed)
                    && siteName == interfaceName
                    && siteSlot == slot
                    && siteClosed == closed
                    && TryExtractUserArguments(
                        site,
                        info,
                        singleAssignments,
                        abi,
                        CollectFramePassedAggregates(method, block, index, singleAssignments, abi)) is { } siteArgs)
                {
                    var siteCall = new SemanticExpression.Call(
                        info.Method,
                        info.Name,
                        site.Arguments[0],
                        siteArgs,
                        CallDispatch.Interface,
                        info.ReturnType ?? site.Type,
                        site.Evidence,
                        info.ParameterTypes,
                        StructureReturn: IndirectResultAbi.Admit(info.ReturnType, site.StructureReturn, abi));
                    statements[index] = ReplaceIndirectCall(statements[index], siteCall);
                    calls.Add((block.Id, index));
                    continue;
                }

                if (IsInvokeDataBookkeeping(
                    statements[index],
                    receiverKey,
                    interfaceName,
                    slot,
                    closed,
                    singleAssignments,
                    assignments,
                    resolver.DispatchLayout))
                {
                    candidates.Add((block.Id, index));
                }
            }
        }

        var removed = DeadBookkeeping(method, statementsOf, candidates);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!calls.Any(item => item.Block == block.Id) && !removed.Any(item => item.Block == block.Id))
            {
                continue;
            }

            var statements = statementsOf[block.Id];
            for (var index = statements.Count - 1; index >= 0; index--)
            {
                if (removed.Contains((block.Id, index)))
                {
                    statements.RemoveAt(index);
                }
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0 ? null : new FoldPlan(rewritten);
    }

    /// <summary>
    /// 候选簿记里真正没人要的那些：给局部 L 赋值的候选，L 的每个读者都是要删的候选、或帧上的写（出参区里的隐藏 MethodInfo：
    /// 调用改成具名之后它没人读，帧上死写删除随后收走）时才删；有一个别的读者（没改写的调用、别处的运算）就留着，
    /// 它读的那些候选也跟着留下。按不动点算：先当全都要删，留下一个就把它读的局部的定义重新放回。
    /// </summary>
    private static HashSet<(int Block, int Index)> DeadBookkeeping(
        SemanticMethod method,
        IReadOnlyDictionary<int, ImmutableArray<SemanticStatement>.Builder> statementsOf,
        HashSet<(int Block, int Index)> candidates)
    {
        if (candidates.Count == 0)
        {
            return candidates;
        }

        var definitions = SemanticDefinitions.Collect(method);
        // 簿记局部的纯拷贝也是簿记：快 / 慢路径汇合处 `D = 慢路径结果`，再 `load.compound(D)` 取 VirtualInvokeData。拷贝留下的话
        // 槽查询还有读者、跟着留下，结果却再也没人当 invoke data 读——同一趟随后的 invoker 折叠按「结果不当基址用」把它认成一次接口调用，
        // 循环里的 MoveNext 调了两次（trench LTDescr.<setColor>b__96_0：`enumerator.MoveNext(); if (enumerator.MoveNext())`，静默错码）。
        candidates = [.. candidates];
        for (var grown = true; grown;)
        {
            grown = false;
            var bookkept = candidates
                .Select(position => statementsOf[position.Block][position.Index])
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            foreach (var (blockId, statements) in statementsOf)
            {
                for (var index = 0; index < statements.Count; index++)
                {
                    if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local { Id: var source } }
                        && bookkept.Contains(source)
                        && candidates.Add((blockId, index)))
                    {
                        grown = true;
                    }
                }
            }
        }

        var readers = new Dictionary<int, List<(int Block, int Index)>>();
        var targets = new Dictionary<(int Block, int Index), int>();
        foreach (var (blockId, statements) in statementsOf)
        {
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                if (target is not null && candidates.Contains((blockId, index)))
                {
                    targets[(blockId, index)] = target.Id;
                }

                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (ReferenceEquals(local, target))
                    {
                        continue;
                    }

                    if (!readers.TryGetValue(local.Id, out var list))
                    {
                        list = [];
                        readers[local.Id] = list;
                    }

                    list.Add((blockId, index));
                }
            }
        }

        var removable = new HashSet<(int Block, int Index)>(candidates.Where(targets.ContainsKey));
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var candidate in removable.ToArray())
            {
                var local = targets[candidate];
                var kept = readers.GetValueOrDefault(local)?.Any(reader =>
                    !removable.Contains(reader)
                    && !(statementsOf[reader.Block][reader.Index] is SemanticStatement.StoreIntrinsic store
                        && IsFrameStore(store, definitions))) ?? false;
                if (kept)
                {
                    removable.Remove(candidate);
                    changed = true;
                }
            }
        }

        return removable;
    }

    private static bool IsFrameStore(SemanticStatement.StoreIntrinsic store, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var address = Analyst.AddressForm.Zero;
        foreach (var part in store.Arguments[^addressCount..])
        {
            address = address.Plus(Analyst.AddressForm.Of(part, definitions));
        }

        return address.IsFrame;
    }

    private static bool TryTraceInterfaceResolveFromCall(
        SemanticExpression.RuntimeIntrinsic call,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout,
        out string interfaceName,
        out int slot,
        out TypeKey? closed)
    {
        interfaceName = "";
        slot = 0;
        closed = null;
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        for (var index = call.Arguments.Length - 1; index >= 1; index--)
        {
            if (TryTraceInterfaceResolve(
                    call.Arguments[index],
                    receiverKey,
                    singleAssignments,
                    assignments,
                    layout,
                    out interfaceName,
                    out slot,
                    out closed))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryTraceInterfaceResolve(
        SemanticExpression expression,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout,
        out string interfaceName,
        out int slot,
        out TypeKey? closed,
        HashSet<int>? visiting = null)
    {
        interfaceName = "";
        slot = 0;
        closed = null;
        visiting ??= [];
        var current = expression;
        for (var depth = 0; depth < 12 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    if (!visiting.Add(local.Id))
                    {
                        return false;
                    }

                    if (singleAssignments.TryGetValue(local.Id, out var definition))
                    {
                        current = definition;
                        continue;
                    }

                    if (assignments.TryGetValue(local.Id, out var values) && values.Length == 1)
                    {
                        current = values[0];
                        continue;
                    }

                    if (assignments.TryGetValue(local.Id, out values)
                        && values.Length > 1
                        && TryCommonResolve(
                            values,
                            receiverKey,
                            singleAssignments,
                            assignments,
                            visiting,
                            layout) is { } shared)
                    {
                        interfaceName = shared.Name;
                        slot = shared.Slot;
                        closed = shared.Closed;
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.compound",
                    Arguments.Length: >= 1
                } load:
                    current = load.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown",
                    Arguments.Length: >= 3
                } call
                    when MatchInterfaceResolve(
                        call,
                        receiverKey,
                        singleAssignments,
                        assignments) is { } matched:
                    interfaceName = matched.Name;
                    slot = matched.Slot;
                    closed = matched.Closed;
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsInvokeDataBookkeeping(
        SemanticStatement statement,
        int receiverKey,
        string interfaceName,
        int slot,
        TypeKey? closed,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout)
    {
        if (statement is not SemanticStatement.Assign { Value: var value })
        {
            return false;
        }

        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 3
            } resolve
            && MatchInterfaceResolve(resolve, receiverKey, singleAssignments, assignments)
                is { } matched
            && matched.Name == interfaceName
            && matched.Slot == slot
            && matched.Closed == closed)
        {
            return true;
        }

        return value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            }
            && TryTraceInterfaceResolve(
                value,
                receiverKey,
                singleAssignments,
                assignments,
                layout,
                out var tracedName,
                out var tracedSlot,
                out var tracedClosed)
            && tracedName == interfaceName
            && tracedSlot == slot
            && tracedClosed == closed;
    }

    /// <summary>
    /// blr 的目标是一个已解析 MethodInfo 里的 methodPointer（最后一个实参是 <c>load(metadata.method:M)</c>）：共享泛型经方法 RGCTX
    /// 直调 M（Dreamteck <c>Swap&lt;T&gt;(list, …)</c>），不是派发。接收者上方刚做过一次 interfaceOffsets 搜索时，按接收者往回找会把
    /// 那次搜索认成这一次调用的，整段改写成 <c>list.get_Count()</c>、真正的 Count 调用连同循环计数一起被跳过。
    /// </summary>
    private static bool TargetsResolvedMethodInfo(
        SemanticExpression.RuntimeIntrinsic indirectCall,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        // 目标是从隐藏实参读的（mi->virtualMethodPointer(…, mi)）：vtable 派发的目标和隐藏实参是 VirtualInvokeData 的两格，从来不互相读。
        if (GenericVirtualLookupNormalization.IsLoadedFromHidden(indirectCall, singleAssignments) is not null)
        {
            return true;
        }

        if (Through(indirectCall.Arguments[^1]) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.Arguments.Length is 0 or > 2
            || load.Arguments.Length == 2 && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset) && offset == 0))
        {
            return false;
        }

        return Through(load.Arguments[0]) is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && name.StartsWith("metadata.method:", StringComparison.Ordinal);

        SemanticExpression Through(SemanticExpression expression)
        {
            for (var depth = 0; depth < 4 && expression is SemanticExpression.Local local && singleAssignments.TryGetValue(local.Id, out var value); depth++)
            {
                expression = value;
            }

            return expression;
        }
    }

    private static (int Index, SemanticExpression.RuntimeIntrinsic Call)? FindIndirectCall(
        SemanticBlock block)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (FindNestedIndirectCall(block.Statements[index]) is { } call)
            {
                return (index, call);
            }
        }

        return null;
    }

    private static SemanticExpression.RuntimeIntrinsic? FindNestedIndirectCall(
        SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Expression { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Return { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Throw { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.ConditionalBranch { Condition: var condition } =>
                FindNestedIndirectCall(condition),
            _ => null
        };

    private static SemanticExpression.RuntimeIntrinsic? FindNestedIndirectCall(
        SemanticExpression? expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } call => call,
            SemanticExpression.Unary unary => FindNestedIndirectCall(unary.Operand),
            _ => null
        };

    private static SemanticBlock ReplaceStatement(
        SemanticBlock block,
        int index,
        SemanticStatement replacement)
    {
        var statements = block.Statements.ToBuilder();
        statements[index] = replacement;
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    private static SemanticStatement ReplaceIndirectCall(
        SemanticStatement original,
        SemanticExpression call) =>
        original switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = ReplaceIndirectCall(assign.Value, call)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ReplaceIndirectCall(expression.Value, call)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = ReplaceIndirectCall(value, call) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = ReplaceIndirectCall(thrown.Value, call)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = ReplaceIndirectCall(branch.Condition, call)
            },
            _ => original
        };

    private static SemanticExpression ReplaceIndirectCall(
        SemanticExpression expression,
        SemanticExpression call) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } => call,
            SemanticExpression.Unary unary => unary with
            {
                Operand = ReplaceIndirectCall(unary.Operand, call)
            },
            _ => expression
        };

    private static (string Name, int Slot, TypeKey? Closed)? MatchInterfaceResolve(
        SemanticExpression.RuntimeIntrinsic call,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (call.Arguments.Length < 3 || call.CallsResolvedMethod)
        {
            return null;
        }

        // lowering 实参顺序随 ABI 猜测变化：有的是 (obj, iface, slot)，
        // 源码 helper 是 get_interface_invoke_data(slot, obj, iface)。
        if (ReceiverKey(call.Arguments[0]) == receiverKey
            && InterfaceOf(call.Arguments[1], singleAssignments, assignments) is { } named
            && SmallConstant(call.Arguments[2]) is { } slot)
        {
            return (named.Name, slot, named.Closed);
        }

        if (SmallConstant(call.Arguments[0]) is { } abiSlot
            && ReceiverKey(call.Arguments[1]) == receiverKey
            && InterfaceOf(call.Arguments[2], singleAssignments, assignments) is { } abiNamed)
        {
            return (abiNamed.Name, abiSlot, abiNamed.Closed);
        }

        return null;
    }

    private static (string Name, int Slot, TypeKey? Closed)? TryCommonResolve(
        ImmutableArray<SemanticExpression> values,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        HashSet<int> visiting,
        InterfaceDispatchFacts? layout)
    {
        string? name = null;
        int? slot = null;
        TypeKey? closed = null;
        var closedAgreed = true;
        foreach (var value in values)
        {
            // 快/慢路径钻石：慢臂是 get_interface_invoke_data(slot, obj, iface)，
            // 快臂是 klass + (pair.offset + slot) + vtable。两臂汇合到同一份
            // VirtualInvokeData* 再 ldp; blr。2020–6000 都是这套 interfaceOffsets
            // 布局，不是某个脚本的形状。一臂给出接口名、各臂槽号相同即可定名。
            if (TryTraceInterfaceResolve(
                    value,
                    receiverKey,
                    singleAssignments,
                    assignments,
                    layout,
                    out var foundName,
                    out var foundSlot,
                    out var foundClosed,
                    visiting))
            {
                if (string.IsNullOrEmpty(foundName))
                {
                    return null;
                }

                if (name is null)
                {
                    name = foundName;
                    closed = foundClosed;
                }
                else if (foundName != name)
                {
                    return null;
                }
                else if (foundClosed != closed)
                {
                    closedAgreed = false;
                }

                if (slot is null)
                {
                    slot = foundSlot;
                }
                else if (foundSlot != slot)
                {
                    return null;
                }

                continue;
            }

            if (layout is { } facts
                && TryFastPathSlot(value, facts, singleAssignments) is { } fastSlot)
            {
                if (slot is null)
                {
                    slot = fastSlot;
                    continue;
                }

                if (fastSlot != slot)
                {
                    return null;
                }

                continue;
            }

            return null;
        }

        return name is { Length: > 0 } && slot is { } agreed ? (name, agreed, closedAgreed ? closed : null) : null;
    }

    /// <summary>
    /// 快路径 methodPtr：<c>vtable + (klass + (pair.offset + slot))</c>，或
    /// <c>(pair.offset + slot) &lt;&lt; 4</c> / <c>klass + Vtable + slot×16</c>。
    /// 整数加法里 slot 常和画像 vtable 基址出现在同一棵和式上，不能把 312 当成槽。
    /// </summary>
    private static int? TryFastPathSlot(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments) =>
        FindInterfaceSlotAddend(expression, layout, singleAssignments, 0)
        ?? FindRelativeSlotInSum(expression, layout, singleAssignments)
        ?? FindVtableSlotConstant(expression, layout, singleAssignments, 0);

    private sealed record InterfaceResolve(string InterfaceFullName, int Slot, TypeKey? Closed = null);

    private static InterfaceResolve? FindInterfaceResolve(
        IEnumerable<SemanticBlock> blocks,
        int receiverId,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        InterfaceResolve? found = null;
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } call
                || MatchInterfaceResolve(call, receiverId, singleAssignments, assignments)
                    is not { } matched)
            {
                continue;
            }

            if (found is not null
                && (found.InterfaceFullName != matched.Name || found.Slot != matched.Slot))
            {
                // 这一段子图里还有另一处 resolve，对不上是哪一次调用——不折叠。
                return null;
            }

            found = new InterfaceResolve(
                matched.Name,
                matched.Slot,
                found is null || found.Closed == matched.Closed ? matched.Closed : null);
        }

        return found;
    }

    private static string? InterfaceNameOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments = null) =>
        InterfaceOf(expression, singleAssignments, assignments)?.Name;

    /// <summary>
    /// 接口 klass 的定义全名，以及它是哪个封闭实例：IMT 比较的 klass 来自 metadata usage / RGCTX，
    /// usage 的类型键带着实参（<c>IEnumerator&lt;KeyValuePair&lt;string, string&gt;&gt;</c>）。不是构造类型、
    /// 或多次赋值给出的实例不一致时 <c>Closed</c> 为 null，名字照旧。
    /// </summary>
    private static (string Name, TypeKey? Closed)? InterfaceOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments = null)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                // 同一接口 klass 局部在方法里可能被赋多次（每次派发都写一次 typeof），
                // 不能要求整方法单赋值；只要每次写的都是同一个 metadata.type 就仍确凿。
                case SemanticExpression.Local local
                    when UniqueAssignedInterface(local.Id, singleAssignments, assignments)
                        is { } repeated:
                    return repeated;
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out var fullName):
                    return string.IsNullOrWhiteSpace(fullName)
                        ? null
                        : (fullName, intrinsic.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true } closed } ? closed : null);
                case SemanticExpression.RuntimeIntrinsic { Name: var moved, Arguments: [var source, .. var rest] }
                    when moved.StartsWith("load.", StringComparison.Ordinal)
                        && rest.All(offset => SemanticConstants.TryInt64(offset, out var value) && value == 0):
                    // metadata usage 有时先经一次 load.compound 之类的搬运才成为 klass 指针。带位移的读（klass->rgctx_data[k]）不是搬运：
                    // 穿过去就把拥有 RGCTX 的类当成接口了，按接口槽解出来的是别的方法。
                    current = source;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static (string Name, TypeKey? Closed)? UniqueAssignedInterface(
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (assignments is null
            || !assignments.TryGetValue(localId, out var values)
            || values.Length < 2)
        {
            return null;
        }

        (string Name, TypeKey? Closed)? found = null;
        foreach (var value in values)
        {
            if (value is SemanticExpression.Local { Id: var id } && id == localId)
            {
                return null;
            }

            if (InterfaceOf(value, singleAssignments) is not { } named)
            {
                return null;
            }

            if (found is not { } seen)
            {
                found = named;
            }
            else if (seen.Name != named.Name)
            {
                return null;
            }
            else if (seen.Closed != named.Closed)
            {
                found = (seen.Name, null);
            }
        }

        return found;
    }

    /// <summary>
    /// 按接口定义名 + 槽解出的方法，签名里还是定义上的类型形参（<c>IEnumerator`1.get_Current</c> 返回 <c>T</c>）。
    /// 比较的接口 klass 是封闭实例时按它代换返回 / 形参类型（ECMA-335 II.9.4：实例上的成员签名是定义签名按实参代换）。
    /// 返回类型决定结果占哪几颗寄存器（AAPCS64：9–16 字节的非 HFA 值类型走 x0:x1，HFA 走 v0..v3），实参类型决定实参占几颗；
    /// 留着 <c>T</c> 时 x1 被当成调用破坏的垃圾。代换不了的部分保留原签名。
    /// </summary>
    private DispatchMethodInfo Inflate(DispatchMethodInfo info, TypeKey? closed)
    {
        if (closed is not { } instance
            || t_instanceFields is not IMethodReturnTypeLookup signatures)
        {
            return info;
        }

        if (!TypeKey.SameDefinition(instance, info.Method.DeclaringType))
        {
            if (info.Method.DeclaringType.Arity <= 0
                || signatures.ClosedSupertype(instance, info.Method.DeclaringType.Definition) is not { } inherited)
            {
                return info;
            }

            instance = inherited;
        }

        var method = info.Method with { DeclaringType = instance };
        var returnType = info.ReturnsVoid ? null : signatures.MethodReturnType(method);
        return info with
        {
            ReturnType = returnType ?? info.ReturnType,
            ParameterTypes = signatures.MethodParameterTypes(method) is { } parameters && parameters.Length == info.ParameterCount
                ? parameters
                : info.ParameterTypes
        };
    }

    /// <summary>只被赋值一次（或每条路径解引用后都赋同一个结构等价表达式）的局部才能安全代回其定义式。</summary>
    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!all.TryGetValue(local.Id, out var list))
                {
                    all[local.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        var values = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in all)
        {
            if (list.Count == 1)
            {
                values[id] = list[0];
            }
        }

        // 多路径（如各臂各自读取同一 metadata.method usage 后汇合进同一局部）：
        // 若所有赋值经单赋值表解引用后结构等价（或为同一 metadata.method:* usage），取代表式入表。
        for (var round = 0; round < 3; round++)
        {
            var added = false;
            foreach (var (id, list) in all)
            {
                if (list.Count < 2 || values.ContainsKey(id))
                {
                    continue;
                }

                var first = SemanticDefinitions.Deref(list[0], values);
                var agree = true;
                for (var index = 1; index < list.Count; index++)
                {
                    var other = SemanticDefinitions.Deref(list[index], values);
                    if (!SemanticDefinitions.StructurallyEqual(first, other)
                        && !(first is SemanticExpression.RuntimeIntrinsic { Name: var n1 }
                            && other is SemanticExpression.RuntimeIntrinsic { Name: var n2 }
                            && n1 == n2
                            && n1.StartsWith("metadata.method:", StringComparison.Ordinal)))
                    {
                        agree = false;
                        break;
                    }
                }

                if (agree)
                {
                    values[id] = first;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return values;
    }

    /// <summary>
    /// φ 汇合的虚调用：每条入口路径各自读 klass / vtable 槽，写进同一组局部，
    /// 汇合块里只剩一句 <c>call.indirect</c>。多赋值局部不在
    /// <see cref="SingleAssignments"/> 里，链就断了。所有赋值解引用后同构
    /// （同字段、同偏移、同槽）时，取哪条路径结论都一样，可以放进解引用表。
    /// 只用于判定；折叠输出保留原局部，不内联任何一条路径的值。
    /// </summary>
    private static void AddAgreedMultiAssignments(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> assignments)
    {
        var all = AllAssignments(method);
        for (var round = 0; round < 3; round++)
        {
            var changed = false;
            foreach (var (id, values) in all)
            {
                if (values.Length < 2 || assignments.ContainsKey(id))
                {
                    continue;
                }

                var agree = true;
                for (var index = 1; index < values.Length && agree; index++)
                {
                    agree = SameResolved(values[0], values[index], assignments, depth: 0);
                }

                if (agree)
                {
                    assignments[id] = values[0];
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        // 结构不完全相同、但每条路径都是同一种返回类型的调用（两边都是
        // node.get_Item(...)）时，汇合局部仍按这个类型查 vtable。
        // 代表值只给解引用用；折叠输出要换成汇合局部，不能拿某一侧的版本。
        foreach (var (id, values) in all)
        {
            if (values.Length < 2 || assignments.ContainsKey(id))
            {
                continue;
            }

            TypeKey? agreedType = null;
            var sameType = true;
            foreach (var value in values)
            {
                if (TypeKeyOf(Unwrap(value, assignments)) is not { } typed
                    || (agreedType is { } seen && !TypeKey.SameDefinition(seen, typed)))
                {
                    sameType = false;
                    break;
                }

                agreedType = typed;
            }

            if (sameType && agreedType is not null)
            {
                assignments[id] = values[0];
            }
        }
    }

    /// <summary>
    /// <c>phi = a; phi = b</c> 这种汇合拷贝。a/b 只被这一个 φ 接住时，
    /// 记下来：vtable 从 a 读出来，调用点上的 this 其实是 phi。
    /// </summary>
    private static Dictionary<int, SemanticExpression.Local> CollectJoinedLocals(SemanticMethod method)
    {
        var claims = new Dictionary<int, SemanticExpression.Local>();
        var ambiguous = new HashSet<int>();
        var copies = new Dictionary<int, int>();
        var pending = new List<(SemanticExpression.Local Phi, SemanticExpression.Local Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local phi,
                    Value: SemanticExpression.Local source
                })
            {
                continue;
            }

            copies[phi.Id] = copies.GetValueOrDefault(phi.Id) + 1;
            pending.Add((phi, source));
        }

        foreach (var (phi, source) in pending)
        {
            if (copies.GetValueOrDefault(phi.Id) < 2 || ambiguous.Contains(source.Id))
            {
                continue;
            }

            if (claims.TryGetValue(source.Id, out var existing) && existing.Id != phi.Id)
            {
                claims.Remove(source.Id);
                ambiguous.Add(source.Id);
                continue;
            }

            claims[source.Id] = phi;
        }

        return claims;
    }

    /// <summary>
    /// vtable 从某一侧的对象读出，汇合块里的实参是 φ。输出用 φ，不用只在一侧活着的版本。
    /// </summary>
    private static SemanticExpression PreferJoinedReceiver(
        SemanticExpression receiver,
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        if (receiver is SemanticExpression.Local local
            && joinedLocals.TryGetValue(local.Id, out var phi)
            && arguments.Any(argument => argument is SemanticExpression.Local candidate && candidate.Id == phi.Id))
        {
            return phi;
        }

        return receiver;
    }

    private static bool SameResolved(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int depth)
    {
        if (depth > 6)
        {
            return false;
        }

        // 同一颗局部就是同一个值；先展开再比的话，定义是数组元素读这类下面没列的形状时会判成不同
        // （actor-controller BodyShape.Deserialize：各臂都从 `property = array[i]` 的类上读同一个 vtable 槽）。
        if (left is SemanticExpression.Local { Id: var leftId } && right is SemanticExpression.Local { Id: var rightId } && leftId == rightId)
        {
            return true;
        }

        left = Unwrap(left, assignments);
        right = Unwrap(right, assignments);
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) =>
                a.Id == b.Id
                || (assignments.TryGetValue(a.Id, out var leftDef)
                    && assignments.TryGetValue(b.Id, out var rightDef)
                    && SameResolved(leftDef, rightDef, assignments, depth + 1)),
            (SemanticExpression.Call a, SemanticExpression.Call b) =>
                string.Equals(a.DisplayName, b.DisplayName, StringComparison.Ordinal)
                && (a.Method, b.Method) switch
                {
                    (null, null) => true,
                    ({ } leftMethod, { } rightMethod) =>
                        string.Equals(leftMethod.Name, rightMethod.Name, StringComparison.Ordinal)
                        && TypeKey.SameDefinition(leftMethod.DeclaringType, rightMethod.DeclaringType),
                    _ => false
                }
                && (a.Receiver, b.Receiver) switch
                {
                    (null, null) => true,
                    ({ } leftReceiver, { } rightReceiver) =>
                        SameResolved(leftReceiver, rightReceiver, assignments, depth + 1),
                    _ => false
                }
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments
                    .Zip(b.Arguments, (leftArg, rightArg) =>
                        SameResolved(leftArg, rightArg, assignments, depth + 1))
                    .All(same => same),
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && a.IsStatic == b.IsStatic
                && (a.Receiver, b.Receiver) switch
                {
                    (null, null) => true,
                    ({ } ar, { } br) => SameResolved(ar, br, assignments, depth + 1),
                    _ => false
                },
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                string.Equals(a.Name, b.Name, StringComparison.Ordinal)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments
                    .Zip(b.Arguments, (x, y) => SameResolved(x, y, assignments, depth + 1))
                    .All(same => same),
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                SameResolved(a.Array, b.Array, assignments, depth + 1)
                && SameResolved(a.Index, b.Index, assignments, depth + 1)
                && (a.Second, b.Second) switch
                {
                    (null, null) => true,
                    ({ } leftSecond, { } rightSecond) => SameResolved(leftSecond, rightSecond, assignments, depth + 1),
                    _ => false
                },
            _ => false
        };
    }

    private static Dictionary<int, ImmutableArray<SemanticExpression>> AllAssignments(
        SemanticMethod method)
    {
        var values = new Dictionary<int, ImmutableArray<SemanticExpression>.Builder>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!values.TryGetValue(local.Id, out var builder))
                {
                    builder = ImmutableArray.CreateBuilder<SemanticExpression>();
                    values[local.Id] = builder;
                }

                builder.Add(assign.Value);
            }
        }

        return values.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    /// <summary>
    /// 快路径接口派发：methodPtr 的地址是 <c>klass + Vtable + baseSlot×16 + 8</c>（pair 宽 16，
    /// method_ptr 在 pair 内偏移 0、MethodInfo* 在 8）。它把「vtable 槽位」以编译期常量形式
    /// 暴露出来——这就是快路径能确证 slot 的事实来源。接口类型则取方法里那条 metadata.type。
    /// 两个事实都缺一个就返回 null，绝不拿半成品去折叠。
    /// </summary>
    private static DispatchTarget? FindFastPathTarget(
        IReadOnlyList<SemanticBlock> blocks,
        SemanticExpression receiver,
        int receiverKey,
        IVirtualDispatchResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        if (resolver.DispatchLayout is not { } layout)
        {
            return null;
        }

        // 快路径的必要条件：这一段子图里确实存在 receiver->klass、klass->interface_offsets_count、
        // 以及 interfaceOffsets 这一组布局访问。缺任何一个，这个「快路径」就不成立。
        if (!HasLayoutAccess(blocks, receiverKey, 0, layout.InterfaceOffsetsCount, singleAssignments)
            || !HasLayoutAccess(blocks, receiverKey, 0, layout.InterfaceOffsets, singleAssignments))
        {
            return null;
        }

        if (FindFastPathInterface(blocks, singleAssignments, assignments) is not { } named)
        {
            return null;
        }

        // 遍历 interfaceOffsets 的快路径里，匹配接口后取 pair.offset（vtable 基槽），
        // methodPtr = vtable[baseSlot + methodSlot]。绝对槽位藏在 call.indirect 的 methodPtr
        // 地址里；没有 metadata.type 旁的 slot 佐证时，就照「布局基址 + 槽宽」反推。
        // 这一步只做识别：真正的实参切分仍交给上游按签名做。
        var slot = FindFastPathSlot(blocks, layout, singleAssignments);
        return slot is { } s
            ? new DispatchTarget(receiver, named.Name, s, ImmutableArray<SemanticExpression>.Empty, named.Closed)
            : null;
    }

    /// <summary>方法里是否出现 receiver→(klass)→(klass+fieldOffset) 这一级布局访问。</summary>
    private static bool HasLayoutAccess(
        IEnumerable<SemanticBlock> blocks,
        int receiverId,
        long klassOffset,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (ContainsLayoutLoad(
                    value, receiverId, klassOffset, fieldOffset, singleAssignments, 0))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// codegen 常把 <c>interfaceOffsets</c> 嵌进 <c>8 + load.unknown(klass, off)</c>
    /// （指针先落到 pair 的 offset 字段，比较类型时再 <c>ldr [ptr, #-8]</c>）。
    /// 只看语句顶层的 load 会漏掉 2022 的 foreach 快路径。
    /// </summary>
    private static bool ContainsLayoutLoad(
        SemanticExpression? expression,
        int receiverId,
        long klassOffset,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 10)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return ContainsLayoutLoad(
                    definition, receiverId, klassOffset, fieldOffset, singleAssignments, depth + 1);
            case SemanticExpression.Binary binary:
                return ContainsLayoutLoad(
                           binary.Left,
                           receiverId,
                           klassOffset,
                           fieldOffset,
                           singleAssignments,
                           depth + 1)
                    || ContainsLayoutLoad(
                           binary.Right,
                           receiverId,
                           klassOffset,
                           fieldOffset,
                           singleAssignments,
                           depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: >= 2 } load
                when SmallConstant(load.Arguments[^1]) == fieldOffset:
            {
                var basis = load.Arguments.Length == 2 ? load.Arguments[0] : load.Arguments[^2];
                return ResolvesToReceiverKlass(basis, receiverId, klassOffset, singleAssignments);
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (ContainsLayoutLoad(
                            argument,
                            receiverId,
                            klassOffset,
                            fieldOffset,
                            singleAssignments,
                            depth + 1))
                    {
                        return true;
                    }
                }

                return false;
            default:
                return false;
        }
    }

    /// <summary>这个表达式沿单赋值链是否能解回「receiver 或 receiver->klass」。</summary>
    private static bool ResolvesToReceiverKlass(
        SemanticExpression expression,
        int receiverId,
        long klassOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    if (ReceiverKey(local) == receiverId)
                    {
                        return true;
                    }

                    if (singleAssignments.TryGetValue(local.Id, out var definition))
                    {
                        current = definition;
                        continue;
                    }

                    return false;
                case SemanticExpression.Parameter parameter
                    when ReceiverKey(parameter) == receiverId:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: >= 1 } load:
                    // receiver->klass：load.unknown(receiver) 或 load.unknown(receiver, klassOffset)。
                    var first = load.Arguments[0];
                    if (ReceiverKey(first) == receiverId)
                    {
                        return true;
                    }

                    current = first;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>快路径里接口类型靠那条独立的 metadata.type 给出（它同时是 receiver 之外的佐证）。</summary>
    private static (string Name, TypeKey? Closed)? FindFastPathInterface(
        IEnumerable<SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        (string Name, TypeKey? Closed)? found = null;
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (value is not null
                && InterfaceOf(value, singleAssignments, assignments) is { } named
                && !IsDelegateFullName(named.Name))
            {
                if (found is { } seen && seen.Name != named.Name)
                {
                    return null;
                }

                found = found is { } agreed && agreed.Closed != named.Closed ? (named.Name, null) : named;
            }
        }

        return found;
    }

    /// <summary>
    /// 快路径的 slot 来自 methodPtr 的地址常量：<c>klass + Vtable + (baseSlot+slot)×16 + 8</c>。
    /// 在 <c>arm64.add</c>/<c>ptr.add</c> 或 load 的地址里找符合布局基址的常量，反推出槽号。
    /// 反推不出（地址被拆成多步、或不含布局基址）就返回 null。
    /// </summary>
    private static int? FindFastPathSlot(
        IEnumerable<SemanticBlock> blocks,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            var slot = TryFastPathSlot(value, layout, singleAssignments);
            if (slot is not null)
            {
                return slot;
            }
        }

        return null;
    }

    private static int? FindVtableSlotConstant(
        SemanticExpression? expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 12)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return FindVtableSlotConstant(definition, layout, singleAssignments, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                // klass + N：N 拆掉 vtable 基址与 method_ptr 偏移后应被槽宽整除。
                // 常量可能在左（`312 + (klass + (off << 4))`）也可能在右。
                if (BinaryAddendConstant(binary) is { } raw
                    && raw >= layout.Vtable
                    && SlotFromVtableOffset(raw, layout) is { } constantSlot)
                {
                    return constantSlot;
                }

                return FindVtableSlotConstant(binary.Left, layout, singleAssignments, depth + 1)
                    ?? FindVtableSlotConstant(binary.Right, layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (FindVtableSlotConstant(argument, layout, singleAssignments, depth + 1)
                        is { } slot)
                    {
                        return slot;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static int? BinaryAddendConstant(SemanticExpression.Binary binary)
    {
        if (binary.Right is SemanticExpression.Constant { Value: { } right }
            && TryConvertToInt(right) is { } rightValue)
        {
            return rightValue;
        }

        if (binary.Left is SemanticExpression.Constant { Value: { } left }
            && TryConvertToInt(left) is { } leftValue)
        {
            return leftValue;
        }

        return null;
    }

    private static int? SlotFromVtableOffset(int raw, InterfaceDispatchFacts layout)
    {
        if (layout.InterfaceOffsetPairSize <= 0 || raw < layout.Vtable)
        {
            return null;
        }

        var delta = raw - (int)layout.Vtable;
        // 画像里的 vtable 基址本身不是槽号。foreach 快路径是
        // `312 + (klass + (offset+slot)<<4)`，312 出现在 MoveNext 和 Current 里。
        if (delta == 0)
        {
            return null;
        }

        if (delta % (int)layout.InterfaceOffsetPairSize == 0)
        {
            var slot = delta / (int)layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? slot : null;
        }

        if (delta >= 8 && (delta - 8) % (int)layout.InterfaceOffsetPairSize == 0)
        {
            var slot = (delta - 8) / (int)layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? slot : null;
        }

        return null;
    }

    /// <summary>
    /// 快路径循环：<c>vtable[interfaceOffsets[i].offset + slot]</c>。slot 是编译期
    /// 常量，出现在 <c>(slot + pair.offset) &lt;&lt; 4</c> 或
    /// <c>arm64.add(klass, slot + pair.offset)</c>（比例寻址，尺度=pair 宽）里。
    /// 不能把画像里的 vtable 基址当成 slot 0。
    /// </summary>
    private static int? FindInterfaceSlotAddend(
        SemanticExpression? expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 12 || layout.InterfaceOffsetPairSize <= 0)
        {
            return null;
        }

        if (ContainsAdditiveConstant(expression, layout.Vtable, singleAssignments, 0)
            && TrySlotFromShiftedPairOffset(expression, layout, singleAssignments, 0) is { } slot)
        {
            return slot;
        }

        return expression switch
        {
            SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition) =>
                FindInterfaceSlotAddend(definition, layout, singleAssignments, depth + 1),
            SemanticExpression.Binary binary =>
                FindInterfaceSlotAddend(binary.Left, layout, singleAssignments, depth + 1)
                ?? FindInterfaceSlotAddend(binary.Right, layout, singleAssignments, depth + 1),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments
                    .Select(argument => FindInterfaceSlotAddend(
                        argument, layout, singleAssignments, depth + 1))
                    .FirstOrDefault(found => found is not null),
            _ => null
        };
    }

    private static int? TrySlotFromShiftedPairOffset(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (depth > 12)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return TrySlotFromShiftedPairOffset(
                    definition, layout, singleAssignments, depth + 1);
            case SemanticExpression.Binary { Operator: "<<" } shift
                when SmallConstant(shift.Right) is { } bits
                    && (1L << bits) == layout.InterfaceOffsetPairSize:
                return TrySlotFromPairIndex(shift.Left, singleAssignments, 0);
            case SemanticExpression.Binary binary:
                return TrySlotFromShiftedPairOffset(
                           binary.Left, layout, singleAssignments, depth + 1)
                    ?? TrySlotFromShiftedPairOffset(
                           binary.Right, layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: 2
            } add:
                return TrySlotFromPairIndex(add.Arguments[1], singleAssignments, 0)
                    ?? TrySlotFromShiftedPairOffset(
                        add.Arguments[0], layout, singleAssignments, depth + 1)
                    ?? TrySlotFromShiftedPairOffset(
                        add.Arguments[1], layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (TrySlotFromShiftedPairOffset(
                            argument, layout, singleAssignments, depth + 1) is { } slot)
                    {
                        return slot;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static int? TrySlotFromPairIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var current = expression;
        for (var step = 0; step < 8 && current is not null; step++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1
                } loaded when !IsObjectKlassLoad(loaded):
                    return 0;
                case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                    if (SmallConstant(binary.Left) is { } left
                        && IsPairOffsetLoad(binary.Right, singleAssignments, depth + 1))
                    {
                        return left;
                    }

                    if (SmallConstant(binary.Right) is { } right
                        && IsPairOffsetLoad(binary.Left, singleAssignments, depth + 1))
                    {
                        return right;
                    }

                    return TrySlotFromPairIndex(binary.Left, singleAssignments, depth + 1)
                        ?? TrySlotFromPairIndex(binary.Right, singleAssignments, depth + 1);
                default:
                    return IsPairOffsetLoad(current, singleAssignments, depth) ? 0 : null;
            }
        }

        return null;
    }

    private static bool IsPairOffsetLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var current = expression;
        for (var step = 0; step < 6 && current is not null && depth + step < 12; step++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1
                } loaded when !IsObjectKlassLoad(loaded):
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>ldr [obj]</c> 是 <c>obj-&gt;klass</c>。pair.offset 的一参 load 基址是整数游标。
    /// 把 klass 读当成 slot 0 时，常量槽号会被丢掉。
    /// </summary>
    private static bool IsObjectKlassLoad(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments[0].Type is TypeConstraint.ManagedReference
        || load.Arguments[0] is SemanticExpression.Field { Type: TypeConstraint.ManagedReference }
        || load.Arguments[0] is SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference };

    private static bool ContainsAdditiveConstant(
        SemanticExpression expression,
        long expected,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var constants = new List<long>();
        CollectAdditiveConstants(expression, singleAssignments, constants, depth);
        return constants.Contains(expected);
    }

    /// <summary>
    /// 接收者可能是局部，也可能是方法参数（<c>HandleGrab(item)</c> 里的 <c>item</c>）。
    /// 参数下标编成负数，避免和局部 id 撞车。
    /// </summary>
    /// <summary>
    /// 接收者的身份键。局部按 id、形参按负下标；字段读（`this._currentTool`：字段值被拷贝传播进每个用点之后，
    /// klass 读与 blr 的接收者都是同一个字段表达式）按结构哈希落到 -1_000_000 以下的一段——
    /// 键只在一个方法内用来把 klass load / interfaceOffsets / blr 归到同一次派发上。
    /// </summary>
    private static int? ReceiverKey(SemanticExpression? expression) => expression switch
    {
        SemanticExpression.Local local => local.Id,
        SemanticExpression.Parameter parameter => -1 - parameter.Index,
        SemanticExpression.Field field when IsStableFieldReceiver(field) =>
            -1_000_000 - (int)((uint)FieldReceiverHash(field) & 0x3FFF_FFFF),
        _ => null
    };

    private static bool IsStableFieldReceiver(SemanticExpression.Field field) =>
        field.Receiver is null
        || field.Receiver is SemanticExpression.Parameter
        || field.Receiver is SemanticExpression.Local
        || field.Receiver is SemanticExpression.Field nested && IsStableFieldReceiver(nested);

    private static int FieldReceiverHash(SemanticExpression.Field field)
    {
        var hash = HashCode.Combine(field.Key.DeclaringType.Namespace, field.Key.DeclaringType.Name, field.Key.Name, field.IsStatic);
        return field.Receiver switch
        {
            null => hash,
            SemanticExpression.Parameter parameter => HashCode.Combine(hash, 'p', parameter.Index),
            SemanticExpression.Local local => HashCode.Combine(hash, 'l', local.Id),
            SemanticExpression.Field nested => HashCode.Combine(hash, 'f', FieldReceiverHash(nested)),
            _ => hash
        };
    }

    /// <summary>
    /// 接口 pair 的 <c>ldr [p, #-8]</c> 在语义层常是无符号补码
    /// <c>18446744073709551608</c>，不是小于 4096 的正槽号。
    /// </summary>
    private static int? SignedDisplacement(SemanticExpression expression)
    {
        if (SmallConstant(expression) is { } positive)
        {
            return positive;
        }

        return SemanticConstants.TryInt64(expression, out var bits)
            && bits is >= int.MinValue and <= int.MaxValue
            ? (int)bits
            : null;
    }

    private static int? SmallConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && TryConvertToInt(value) is { } slot
        && slot is >= 0 and < 4096
            ? slot
            : null;

    private static int? TryConvertToInt(object value) => value switch
    {
        int i => i,
        long l when l is >= int.MinValue and <= int.MaxValue => (int)l,
        uint u when u <= int.MaxValue => (int)u,
        ulong u when u <= int.MaxValue => (int)u,
        short s => s,
        ushort s => s,
        byte b => b,
        sbyte b => b,
        _ => null
    };

    /// <summary>
    /// 从内联接口调用里切出真正的用户参数。
    ///
    /// <c>blr</c> 的输入顺序是 AAPCS64 的 <c>x0–x7, v0–v7</c> 再加目标指针。没用到的
    /// 寄存器在 lowering 里会被丢掉，于是 <c>v0</c> 会紧挨着 methodPtr。旧逻辑把
    /// 「倒数第二个」当成隐藏 <c>MethodInfo*</c>，浮点实参就会和
    /// <c>VirtualInvokeData.method</c> 换位。
    ///
    /// 正确切分：末尾是 methodPtr；与它同一次 <c>ldp</c> 拆出来的
    /// <c>load.compound_part(_, 1)</c> 才是隐藏 MethodInfo*；剩下的按声明类型把
    /// GPR 实参和 SIMD 实参对回去。对不上再退回「末尾两槽固定是隐藏+指针」。
    /// </summary>
    private ImmutableArray<SemanticExpression>? TryExtractUserArguments(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi = null,
        ImmutableArray<SemanticExpression> extras = default)
    {
        var arguments = call.Arguments;
        while (arguments.Length >= 4 && SameExpression(arguments[^1], arguments[^2]))
        {
            arguments = arguments[..^1];
        }

        // blr 的目标寄存器（x2 / x3…）也在整数实参格里：那一格是 methodPtr 的现场快照，不是用户实参——
        // 托管实参不会是代码地址。浮点实参排在整数格后面时，它和末尾的目标不相邻，上面的去重够不着。
        if (arguments.Length >= 3)
        {
            var target = arguments[^1];
            var middle = arguments[1..^1].RemoveAll(argument => SameExpression(argument, target));
            if (middle.Length != arguments.Length - 2)
            {
                arguments = [arguments[0], .. middle, target];
            }
        }

        t_abiGaveUp = null;
        if (TryExtractByRegisters(call, info, abi, assignments: assignments) is { } byRegisters)
        {
            return byRegisters;
        }

        // 签名和各实参所在的寄存器都清楚，却有形参取不出值（寄存器在调用前没有定义、HFA 的几格拼不成一颗、栈上那格没找到）：
        // 这次不绑。下面按位置的旧逻辑不看寄存器——浮点形参会拿到整数寄存器里的值、后面的形参整排错位，
        // 同一块里别处存过的一颗同型 HFA 会被当成这次的实参（g9 ThemeSettings.Apply：`CrossFadeColor(graphic.color, 0f, true, true)`
        // 成了 `CrossFadeColor(highlightedColor, 1f, true, false)`，四个实参错了三个）。留成间接调用，后面的派发趟再绑。
        var gaveUp = t_abiGaveUp;
        if (gaveUp is not null && !s_traceAbiBind)
        {
            return null;
        }

        var previousFloats = t_floatRegisters;
        t_floatRegisters = call.FloatRegisters;
        try
        {
            var positional = TryExtractByInvokeData(arguments, info, assignments, abi, extras)
                ?? (SliceTrailingHidden(arguments, info.ParameterCount) is { } sliced
                    ? BindPackedUserArguments(sliced, info, assignments, abi, extras) ?? sliced
                    : (ImmutableArray<SemanticExpression>?)null);
            if (gaveUp is null)
            {
                return positional;
            }

            // IL2CPP_TRACE_ABIBIND：旧逻辑在这里本来会绑成什么（普查用，不采用）。它什么都绑不出时不列。
            if (positional is { } bound)
            {
                Console.Error.WriteLine(
                    $"[abibind-positional] {info.Method.DeclaringType.FullName}::{info.Name} 原因={gaveUp} 旧结果="
                    + string.Join(" | ", bound.Select(SemanticDump.Expression)));
            }

            return null;
        }
        finally
        {
            t_floatRegisters = previousFloats;
        }
    }

    /// <summary>最近一次按寄存器绑定放弃的原因类别（签名与寄存器标注都齐、却有形参取不出值）；不适用（没有标注 / 签名不全）为 null。</summary>
    private string? t_abiGaveUp;

    /// <summary>
    /// 按 AAPCS64 精确绑定：把签名（this + 形参 + 隐藏的 MethodInfo*）落到寄存器上，按降层记下的寄存器号
    /// （<see cref="SemanticExpression.RuntimeIntrinsic.ArgumentRegisters"/>）逐个形参取值。占两个 GPR 的 9–16 字节复合值
    /// 按字段布局就地打包，HFA 取连续的 v 寄存器（上一次调用留在 v 里的值也算，见 FloatRegisters）。
    /// 以前按实参在列表里的位置对形参：寄存器被丢掉一个、或有个结构体占了两个寄存器，后面的实参就整体错位
    /// （<c>OpenCmpSettingsScreen(bool, DataScreenInfo, …)</c> 把结构体的两个引用字段当成两个实参）。
    /// 形参类型说不清、实参没带寄存器标注（别的趟改过实参表）时不适用，交回按位置的旧逻辑；适用却有形参取不出值
    /// （寄存器在调用前没有定义、HFA 的几格拼不成一颗、栈上那格没找到）时这次不绑，也不交给旧逻辑（见 <see cref="t_abiGaveUp"/>）。
    /// </summary>
    private static readonly bool s_traceAbiBind = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABIBIND") is "1" or "2";

    /// <summary>IL2CPP_TRACE_ABIBIND=1 时连绑成的也列；=2 只列放弃的和旧逻辑本来会绑成的（整镜像普查用，量小）。</summary>
    private static readonly bool s_traceAbiBound = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABIBIND") == "1";

    /// <summary>IL2CPP_TRACE_VDISPATCH=1：每个直接虚调用候选的槽号、接收者静态类型、按槽定到的方法与实参切分结果。</summary>
    private static readonly bool s_traceDirectVirtual = Environment.GetEnvironmentVariable("IL2CPP_TRACE_VDISPATCH") == "1";

    /// <summary>IL2CPP_TRACE_ABIBIND=1：按寄存器绑定放弃的原因（<paramref name="kind"/> 非空：签名与标注都齐，这次不绑；空：不适用，退回按位置）。</summary>
    private ImmutableArray<SemanticExpression>? AbiGiveUp(DispatchMethodInfo info, string reason, string? kind = null)
    {
        t_abiGaveUp = kind;
        if (s_traceAbiBound)
        {
            Console.Error.WriteLine($"[abibind] {info.Method.DeclaringType.FullName}::{info.Name} {(kind is null ? "退回按位置" : "这次不绑")}：{reason}");
        }

        return null;
    }

    /// <summary>
    /// 按值传的形参在 AAPCS64 里的形状。不是 HFA 的 9–16 字节值类型占连续两个通用寄存器（与按值返回同一条规则，
    /// 泛型实例按实参重排体积）；<see cref="IAbiLayoutClassifier.Classify"/> 对它们给的是一枚指针（别处按那个形状工作），
    /// 照那个排会让后面的实参整排错一位。
    /// </summary>
    private static Disassembly.Aapcs64Type ParameterAbiType(TypeConstraint type, IAbiLayoutClassifier abi) =>
        abi.ClassifyParameter(type);

    /// <summary>
    /// extern 方法（icall）的本机函数：实参就是（this）+ 各形参，按 AAPCS64 排，没有托管方法末尾那颗隐藏的 <c>MethodInfo*</c>
    /// （il2cpp 生成的包装体：<c>_il2cpp_icall_func(实参…)</c>）。按寄存器标注逐个形参取值；标注不全、形参类型说不清或有形参取不出值时为 null。
    /// </summary>
    internal static (SemanticExpression? Receiver, ImmutableArray<SemanticExpression> Arguments)? BindNativeCall(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields)
    {
        if (info.IsStatic is not { } isStatic)
        {
            return null;
        }

        var run = new VirtualDispatchFolding { t_instanceFields = fields };
        if (run.TryExtractByRegisters(call, info, abi, hasThis: !isStatic, hasRuntimeMethod: false) is not { } arguments)
        {
            return null;
        }

        if (isStatic)
        {
            return (null, arguments);
        }

        var at = call.ArgumentRegisters.IndexOf("x0");
        return at >= 0 ? (call.Arguments[at], arguments) : null;
    }

    private ImmutableArray<SemanticExpression>? TryExtractByRegisters(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IAbiLayoutClassifier? abi,
        bool hasThis = true,
        bool hasRuntimeMethod = true,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null)
    {
        if (s_traceAbiBound && (abi is null || call.ArgumentRegisters.IsDefaultOrEmpty || call.ArgumentRegisters.Length != call.Arguments.Length))
        {
            return AbiGiveUp(info, $"abi={(abi is null ? "无" : "有")} 寄存器标注={(call.ArgumentRegisters.IsDefault ? "无" : call.ArgumentRegisters.Length.ToString())} 实参={call.Arguments.Length}");
        }

        if (abi is null
            || call.ArgumentRegisters.IsDefaultOrEmpty
            || call.ArgumentRegisters.Length != call.Arguments.Length
            || info.ParameterTypes.IsDefault
            || info.ParameterTypes.Length != info.ParameterCount
            || info.ParameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }))
        {
            return null;
        }

        var byRegister = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            byRegister.TryAdd(call.ArgumentRegisters[index], call.Arguments[index]);
        }

        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            for (var index = 0; index < call.FloatRegisters.Length; index++)
            {
                if (!SemanticExpression.Unknown.IsFloatRegisterHole(call.FloatRegisters[index]))
                {
                    byRegister.TryAdd($"v{index}", call.FloatRegisters[index]);
                }
            }
        }

        Disassembly.Aapcs64CallLayout layout;
        try
        {
            layout = Disassembly.Aapcs64Abi.Instance.Classify(
                new Disassembly.Aapcs64MethodSignature(
                    Disassembly.Aapcs64Type.Void,
                    info.ParameterTypes.Select((type, index) => new Disassembly.Aapcs64Parameter($"p{index}", ParameterAbiType(type, abi))),
                    hasThis: hasThis,
                    hasRuntimeMethod: hasRuntimeMethod));
        }
        catch (ArgumentException)
        {
            return null;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(info.ParameterCount);
        var user = 0;
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind != Disassembly.Aapcs64HiddenArgumentKind.None)
            {
                continue;
            }

            var declared = info.ParameterTypes[user++];
            var location = parameter.Location;
            if (location.Kind is Disassembly.Aapcs64LocationKind.Stack or Disassembly.Aapcs64LocationKind.IndirectStack
                && location.StackOffset is { } stackOffset)
            {
                var slotSize = location.Kind == Disassembly.Aapcs64LocationKind.IndirectStack ? 8 : location.Size;
                if (StackArgument(declared, stackOffset, slotSize, abi, call.Evidence) is not { } stacked)
                {
                    return AbiGiveUp(
                        info,
                        $"形参 {user - 1} 在栈上 +{stackOffset}，调用前没找到写进出参区的值"
                        + $"（出参区：{(t_stackArguments is { } seen ? string.Join(",", seen.Keys.Order()) : "无")}；{t_stackTrace}）",
                        "stack");
                }

                builder.Add(stacked);
                continue;
            }

            if (location.Kind is not (Disassembly.Aapcs64LocationKind.GeneralRegisters
                    or Disassembly.Aapcs64LocationKind.VectorRegisters
                    or Disassembly.Aapcs64LocationKind.IndirectGeneralRegister)
                || location.Registers.IsDefaultOrEmpty)
            {
                return AbiGiveUp(info, $"形参 {user - 1} 在 {location.Kind}", "location");
            }

            var values = new List<SemanticExpression>(location.Registers.Length);
            foreach (var register in location.Registers)
            {
                if (!byRegister.TryGetValue(register, out var value))
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 {register} 不在实参里（有 {string.Join(",", call.ArgumentRegisters)}）", "missing");
                }

                // VirtualInvokeData.method（与 methodPtr 成对取出的隐藏 MethodInfo*）绝不能充当用户形参：
                // 常见于 SSA φ 合并污染了接收者类型后，零参虚调用撞上错类同槽号的单参方法（如 DescriptionAttribute.get_Description 撞上 Enum.ToBoolean(IFormatProvider)）。
                if (assignments is not null
                    && call.Arguments.Length >= 2
                    && IsHiddenMethodInfo(value, call.Arguments[^1], assignments))
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 {register} 实为隐藏 MethodInfo*，与目标方法形参个数冲突", "hidden-methodinfo");
                }

                values.Add(value);
            }

            if (values.Count == 1)
            {
                builder.Add(values[0]);
                continue;
            }

            // 已经是这颗值类型（前面的趟收好了）：第一格就是整颗。单赋值或多处赋值中装的只是一条标量 lane 的 v 寄存器不是
            // （AnimatorDriver 的 fcsel s8 标成 Vector3、NameplateController 一臂装 1f）：当整颗收会把 v(k+1).. 两条 lane 整条丢掉。
            if (declared is TypeConstraint.ManagedValue { Type: var valueType }
                && values[0].Type is TypeConstraint.ManagedValue { Type: var carried }
                && TypeKey.SameDefinition(carried, valueType)
                && !(location.Kind == Disassembly.Aapcs64LocationKind.VectorRegisters
                    && (assignments is not null
                        ? IsSingleLaneRegister(values[0], assignments)
                        : HoldsOnlyALaneSomewhere(values[0]))))
            {
                builder.Add(values[0]);
                continue;
            }

            // 两格通用寄存器正好是同一颗 T 值的第 0、1 个 8 字节（`ldp x1, x2, [V]` 读出来、前面的趟把两格分别收成
            // `compound_part(V, 0)` / 偏移 8 的字段读，或同一托管基址上连续两个偏移 [off, off+8) 对应 T 型字段）：实参就是 V。
            // 传入 assignments 看穿局部定义，使按寄存器读入的两个局部也能认出整颗值类型字段。
            if (values.Count == 2
                && location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters
                && declared is TypeConstraint.ManagedValue { Type: var pairType }
                && t_instanceFields is { } pairFields
                && (assignments is not null
                    ? RegisterValueConstructionFolding.WholeOfLanePair(values[0], values[1], pairType, pairFields, t_contextType ?? info.Method.DeclaringType, assignments)
                    : RegisterValueConstructionFolding.WholeOfLanePair(values[0], values[1], pairType, pairFields, t_contextType ?? info.Method.DeclaringType)) is { } whole)
            {
                builder.Add(whole);
                continue;
            }

            if (location.Kind == Disassembly.Aapcs64LocationKind.VectorRegisters)
            {
                // 这几格正是前面一次调用原样留在 v0..v(n-1) 里的返回值（AAPCS64：HFA 的第 k 个元素在 v_k 返回、也在 v_k 传入）：
                // 实参就是那颗返回值——前提是那次调用解出来返回的正是这个类型。还没解出时这一趟不绑，后面的派发趟再来。
                if (location.Registers[0] == "v0" && ReturnedInPlace(values) is { } returned)
                {
                    if (declared is TypeConstraint.ManagedValue { Type: var wanted }
                        && t_registerDefinitions?.TryGetValue(returned.Id, out var producers) == true
                        && producers is [SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var produced } }]
                        && TypeKey.SameDefinition(produced, wanted))
                    {
                        builder.Add(returned with { Type = declared });
                        continue;
                    }

                    return AbiGiveUp(info, $"形参 {user - 1} 是调用 #{returned.Id} 留在 v0.. 里的返回值，那次调用还没解出返回 {SemanticDump.Type(declared)}", "producer");
                }

                if (HfaValuePacking.TryPackRegisterLanes([.. values], declared, abi, call.Evidence, zeroIsValue: true) is not { } hfa)
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 HFA 拼不出：{string.Join(" | ", values.Select(SemanticDump.Expression))}", "hfa");
                }

                builder.Add(hfa);
                continue;
            }

            if (values.Count != 2
                || declared is not TypeConstraint.ManagedValue managed
                || t_instanceFields is not { } fields
                || IntegerAggregateArgumentPacking.TryPack(managed, location.Size, values[0], values[1], fields, call.Evidence) is not { } packed)
            {
                return AbiGiveUp(info, $"形参 {user - 1} 的两格拼不出：{string.Join(" | ", values.Select(SemanticDump.Expression))}", "pair");
            }

            builder.Add(packed);
        }

        if (builder.Count != info.ParameterCount)
        {
            return AbiGiveUp(info, $"只绑到 {builder.Count}/{info.ParameterCount} 个形参", "count");
        }

        if (s_traceAbiBound)
        {
            Console.Error.WriteLine(
                $"[abibind] {info.Method.DeclaringType.FullName}::{info.Name}({string.Join(", ", info.ParameterTypes.Select(SemanticDump.Type))}) 按寄存器："
                + string.Join(" | ", builder.Select(SemanticDump.Expression)));
        }

        return builder.MoveToImmutable();
    }

    /// <summary>
    /// 几格 v 寄存器的现场值是同一次调用的返回值原样留下的：第一格是那次调用的结果局部（v0），其余各格是降层记下的
    /// 「它的第 k 个元素」（<see cref="LateHfaReturnElementFolding.Marker"/>），k 正是格号。给出那颗结果局部。
    /// </summary>
    private SemanticExpression.Local? ReturnedInPlace(IReadOnlyList<SemanticExpression> lanes)
    {
        if (lanes.Count < 2 || lanes[0] is not SemanticExpression.Local result)
        {
            return null;
        }

        for (var index = 1; index < lanes.Count; index++)
        {
            if (lanes[index] is not SemanticExpression.Unknown { Reason: var reason }
                || LateHfaReturnElementFolding.ProducerElement(reason) != (result.Id, index))
            {
                return null;
            }
        }

        return result;
    }

    /// <summary>正在绑定的那次间接调用旁路上记着的 v0、v1… 现场值（RuntimeIntrinsic.FloatRegisters）。</summary>
    private ImmutableArray<SemanticExpression> t_floatRegisters;

    private ImmutableArray<SemanticExpression>? TryExtractByInvokeData(
        ImmutableArray<SemanticExpression> arguments,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras)
    {
        if (arguments.Length < 2)
        {
            return null;
        }

        var methodPtr = arguments[^1];
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = 1; index < arguments.Length - 1; index++)
        {
            var argument = arguments[index];
            if (IsHiddenMethodInfo(argument, methodPtr, assignments))
            {
                continue;
            }

            if (IsMetadataUsage(argument))
            {
                return null;
            }

            builder.Add(argument);
        }

        var remaining = builder.ToImmutable();
        // AAPCS64 没用到的寄存器会把现场值带进 blr。签名说零参时那些都是残渣；
        // 多出来的按声明类型把 GPR / SIMD 对回去，对不上的丢掉。
        //
        // 形参表没读出来时 ParameterCount 也是 0。真正的用户实参（当前方法的
        // 形参、托管引用）还在 x1，不能当 SIMD 残渣丢掉——2022 的虚 setter
        // 经常是这个形状。float / 常量 0 仍按残渣收。
        if (info.ParameterCount == 0)
        {
            return KeepDeclaredUserArguments(remaining, assignments);
        }

        return BindPackedUserArguments(remaining, info, assignments, abi, extras);
    }

    /// <summary>
    /// AAPCS64：HFA 走连续 SIMD 寄存器；v0–v7 装不下时整颗进栈，
    /// blr 现场看不到那颗值，只剩同块里的 <c>store.compound(HFA, …, sp)</c>。
    /// 已经打包的 <c>ManagedValue</c> 按形参收，lane 残渣丢掉；小整数走 GPR
    /// （默认 <c>bool</c> 常被编成 0）。只靠 ABI 同构计数，不钉类型名。
    /// </summary>
    private ImmutableArray<SemanticExpression>? BindPackedUserArguments(
        ImmutableArray<SemanticExpression> remaining,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras)
    {
        if (info.ParameterTypes.IsDefaultOrEmpty
            || info.ParameterTypes.Length != info.ParameterCount)
        {
            return remaining.Length == info.ParameterCount ? remaining : null;
        }

        var cleaned = DropPackedLanes(remaining, assignments);
        var withStores = AppendUnique(cleaned, extras);
        var evidence = remaining.Length > 0
            ? remaining[0].Evidence
            : withStores.Length > 0
                ? withStores[0].Evidence
                : EvidenceSet.Empty;

        if (abi is not null)
        {
            if (BindByAapcs64(cleaned, info, assignments, abi, extras, evidence) is { } abiBound)
            {
                return abiBound;
            }

            if (HfaValuePacking.TryPackArguments(
                    withStores, info.ParameterTypes, abi, evidence, argument => IsSingleLaneRegister(argument, assignments)) is { } packed)
            {
                return packed;
            }

            if (HfaValuePacking.TryPackArguments(
                    cleaned, info.ParameterTypes, abi, evidence, argument => IsSingleLaneRegister(argument, assignments)) is { } packedClean)
            {
                return packedClean;
            }
        }

        if (remaining.Length == info.ParameterCount)
        {
            return BindDeclaredArguments(remaining, info.ParameterTypes, assignments, abi) ?? remaining;
        }

        if (remaining.Length < info.ParameterCount)
        {
            return null;
        }

        return BindDeclaredArguments(remaining, info.ParameterTypes, assignments, abi);
    }

    private ImmutableArray<SemanticExpression> DropPackedLanes(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var packed = arguments
            .Where(argument => argument.Type is TypeConstraint.ManagedValue && !IsSingleLaneRegister(argument, assignments))
            .ToArray();
        if (packed.Length == 0)
        {
            return arguments;
        }

        return [.. arguments.Where(argument => !IsLaneOfPacked(argument, packed, assignments))];
    }

    private static bool IsLaneOfPacked(
        SemanticExpression argument,
        IReadOnlyList<SemanticExpression> packed,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var candidate in packed)
        {
            if (SameExpression(argument, candidate)
                || SameExpression(Unwrap(argument, assignments), Unwrap(candidate, assignments)))
            {
                return false;
            }
        }

        var current = Unwrap(argument, assignments);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.compound",
                    Arguments.Length: >= 1
                } part)
            {
                return false;
            }

            var parent = part.Arguments[0];
            var parentValue = Unwrap(parent, assignments);
            foreach (var candidate in packed)
            {
                var unpacked = Unwrap(candidate, assignments);
                if (SameExpression(parent, candidate)
                    || SameExpression(parentValue, candidate)
                    || SameExpression(parent, unpacked)
                    || SameExpression(parentValue, unpacked))
                {
                    return true;
                }
            }

            current = parentValue;
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> AppendUnique(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<SemanticExpression> extras)
    {
        if (extras.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.IsDefault
            ? ImmutableArray.CreateBuilder<SemanticExpression>()
            : arguments.ToBuilder();
        foreach (var extra in extras)
        {
            if (builder.Any(existing => SameExpression(existing, extra)))
            {
                continue;
            }

            builder.Add(extra);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// AAPCS64 实例调用：this 占 x0，用户 GPR 从 x1 起；HFA 占连续 v 寄存器，
    /// <c>NSRN + n &gt; 8</c> 时整颗进栈。实参列表是寄存器现场（GPR 默认值、SIMD
    /// lane、已打包的 HFA 混在一起），按形参的同构计数收，不按出现顺序硬绑。
    /// </summary>
    private ImmutableArray<SemanticExpression>? BindByAapcs64(
        ImmutableArray<SemanticExpression> remaining,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        ImmutableArray<SemanticExpression> extras,
        EvidenceSet evidence)
    {
        var used = new bool[remaining.Length];
        var extraUsed = extras.IsDefaultOrEmpty ? [] : new bool[extras.Length];
        var simd = 0;
        var gpr = 1; // x0 = this，用户 GPR 从 x1 (NGRN=1) 起
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(info.ParameterTypes.Length);
        foreach (var type in info.ParameterTypes)
        {
            var count = HfaValuePacking.HomogeneousCount(type, abi);
            if (count > 1)
            {
                if (simd + count > 8)
                {
                    // AAPCS64 C.3：HFA 放不下剩余 v 寄存器而溢出到栈时，必须将 NSRN 置满为 8，
                    // 后续任何标量浮点形参不得再回头使用剩余的 v6/v7！
                    simd = 8;
                    if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stacked)
                    {
                        return null;
                    }

                    builder.Add(stacked);
                    continue;
                }

                SemanticExpression? fitted = TakeNextPacked(remaining, used, type, assignments, abi)
                    ?? TryTakeFloatLanes(remaining, used, count, type, assignments, evidence)
                    ?? TakeUnusedPacked(remaining, used, type, assignments, abi)
                    ?? TakeUnusedExtra(extras, extraUsed, type, abi);
                if (fitted is null)
                {
                    return null;
                }

                builder.Add(fitted);
                simd += count;
                continue;
            }

            if (IsFloatParameter(type))
            {
                if (simd >= 8)
                {
                    if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedFloat)
                    {
                        return null;
                    }

                    builder.Add(CoerceFloat(stackedFloat, type));
                    continue;
                }

                // 实参表里没有可用的 SIMD lane 时，按 NSRN 取调用现场 v[NSRN] 里的值（上一次调用的浮点返回原样留在那里）。
                if ((TakeNextSimdLane(remaining, used, assignments)
                        ?? (!t_floatRegisters.IsDefault && simd < t_floatRegisters.Length && !SemanticExpression.Unknown.IsFloatRegisterHole(t_floatRegisters[simd]) ? t_floatRegisters[simd] : null)) is not { } scalar)
                {
                    return null;
                }

                builder.Add(CoerceFloat(scalar, type));
                simd++;
                continue;
            }

            // 9–16 字节非 HFA 结构体：若剩余 GPR 不足 2 格（gpr + 2 > 8，即 NGRN==7），AAPCS64 C.13 溢出到栈并置 NGRN=8。
            var isTwoReg = type is TypeConstraint.ManagedValue twoRegCheck
                && abi.TryClassifyValueTypeReturn(type) is { } aggCheck
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggCheck);
            if (isTwoReg && gpr + 2 > 8)
            {
                gpr = 8;
                if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedTwoReg)
                {
                    return null;
                }

                builder.Add(stackedTwoReg);
                continue;
            }

            if (gpr >= 8)
            {
                if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedGpr)
                {
                    return null;
                }

                builder.Add(stackedGpr);
                continue;
            }

            if (TakeNextGeneral(remaining, used, assignments, abi) is not { } general)
            {
                return null;
            }

            // 9–16 字节、不是 HFA 的值类型：AAPCS64 连续占两个 GPR（DataScreenInfo{string, string}）。
            // 第一格已经是打包好的同一个值类型就是整颗；否则再取一格，按字段布局拼回去。
            if (type is TypeConstraint.ManagedValue twoRegister
                && abi.TryClassifyValueTypeReturn(type) is { } aggregate
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggregate))
            {
                gpr += 2;
                if (general.Type is TypeConstraint.ManagedValue { Type: var carried }
                    && TypeKey.SameDefinition(carried, twoRegister.Type))
                {
                    builder.Add(general);
                    continue;
                }

                if (TakeNextGeneral(remaining, used, assignments, abi) is not { } high
                    || t_instanceFields is not { } fields)
                {
                    return null;
                }

                var packedValue = RegisterValueConstructionFolding.WholeOfLanePair(
                        general, high, twoRegister.Type, fields, t_contextType ?? info.Method.DeclaringType, assignments)
                    ?? IntegerAggregateArgumentPacking.TryPack(twoRegister, aggregate.Size, general, high, fields, evidence);
                if (packedValue is null)
                {
                    return null;
                }

                builder.Add(packedValue);
                continue;
            }

            gpr++;
            builder.Add(general);
        }

        for (var index = 0; index < remaining.Length; index++)
        {
            // 浮点值只经 v 寄存器传（非变参）：签名用到 v[NSRN-1] 为止，之后 v[NSRN..7] 里的现场值被调方不读，不是实参。
            if (used[index]
                || HfaValuePacking.IsPlaceholderComponent(remaining[index])
                || remaining[index] is SemanticExpression.Unknown
                || IsSimdLane(remaining[index], assignments))
            {
                continue;
            }

            return null;
        }

        return builder.Count == info.ParameterTypes.Length
            ? builder.MoveToImmutable()
            : null;
    }

    private SemanticExpression? TakeNextPacked(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        var next = NextUnusedIndex(used);
        if (next < 0 || !IsPacked(arguments[next], type, assignments, abi))
        {
            return null;
        }

        used[next] = true;
        return arguments[next];
    }

    private SemanticExpression? TakeUnusedPacked(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index] || !IsPacked(arguments[index], type, assignments, abi))
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TryTakeFloatLanes(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        int count,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence)
    {
        var parts = new SemanticExpression[count];
        var chosen = new int[count];
        var found = 0;
        for (var index = 0; index < arguments.Length && found < count; index++)
        {
            if (used[index] || !IsSimdLane(arguments[index], assignments))
            {
                continue;
            }

            chosen[found] = index;
            parts[found] = arguments[index];
            found++;
        }

        if (found < count || HfaValuePacking.Create(type, parts, evidence) is not { } packed)
        {
            return null;
        }

        for (var index = 0; index < count; index++)
        {
            used[chosen[index]] = true;
        }

        return packed;
    }

    private static SemanticExpression? TakeNextSimdLane(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index] || !IsSimdLane(arguments[index], assignments))
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TakeNextGeneral(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index]
                || IsSimdLane(arguments[index], assignments)
                || HfaValuePacking.HomogeneousCount(arguments[index].Type, abi) > 1)
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TakeUnusedExtra(
        ImmutableArray<SemanticExpression> extras,
        bool[] used,
        TypeConstraint type,
        IAbiLayoutClassifier abi)
    {
        if (extras.IsDefaultOrEmpty)
        {
            return null;
        }

        for (var index = 0; index < extras.Length; index++)
        {
            if (used[index] || !HfaValuePacking.IsPackedValue(extras[index], type, abi))
            {
                continue;
            }

            used[index] = true;
            return extras[index];
        }

        return null;
    }

    private static int NextUnusedIndex(bool[] used)
    {
        for (var index = 0; index < used.Length; index++)
        {
            if (!used[index])
            {
                return index;
            }
        }

        return -1;
    }

    /// <summary>
    /// 降层按寄存器给名的 SIMD 寄存器（<c>vN</c>）。AAPCS64 的浮点实参和 HFA 的每个成员各占一个，
    /// 一个寄存器装不下多成员的 HFA（s0 只是 Color 的一条 lane）。
    /// </summary>
    internal static bool IsSimdRegister(SemanticExpression argument) =>
        argument is SemanticExpression.Local { PreferredName: ['v', _, ..] name } && name[1..].All(char.IsAsciiDigit);

    /// <summary>
    /// 调用处标成 HFA 的 SIMD 寄存器，定义却只是一条 lane（<c>ldp s0, s1</c> 读出的 s0）：它是那颗值的一个成员，
    /// 不是已经打包好的整颗。标注来自别处按签名的推断，以定义为准；定义查不到（多处赋值）时照旧信标注。
    /// </summary>
    private bool IsSingleLaneRegister(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        IsSingleLaneRegister(argument, assignments, t_registerDefinitions);

    /// <summary>
    /// 同上，寄存器局部的全部赋值由调用方给（<see cref="CollectRegisterDefinitions"/>）：按 MethodInfo 绑定的调用（MethodInfoCallFolding）
    /// 打包 HFA 实参时同样要问——sa Mirror 的 `WriteBlittable&lt;Vector3&gt;(v8)` 里 v8 是汇合的 s8，两臂各读 `m_net_angularVelocity.x`，
    /// 当整颗收就只剩 `FromPointer&lt;Vector3&gt;(x)`，v9 / v10 两条 lane 丢掉。
    /// </summary>
    internal static bool IsSingleLaneRegister(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>>? registers) =>
        IsSimdRegister(argument)
        && (Unwrap(argument, assignments) is var definition
                && !ReferenceEquals(definition, argument)
                && definition.Type is not TypeConstraint.ManagedValue
                && definition is not SemanticExpression.NewObject
            // 多处赋值的寄存器：有一处装的只是一条 lane（汇合前一臂是 GetFactionColor() 整颗、另一臂只给 s0 装了 1f），
            // 它就不是打包好的整颗；只信标注的话 v1..v3 那三条 lane 整个丢掉。
            || HoldsOnlyALaneSomewhere(argument, registers));

    private bool HoldsOnlyALaneSomewhere(SemanticExpression argument) =>
        HoldsOnlyALaneSomewhere(argument, t_registerDefinitions);

    private static bool HoldsOnlyALaneSomewhere(SemanticExpression argument, IReadOnlyDictionary<int, List<SemanticExpression>>? registers) =>
        IsSimdRegister(argument)
        && argument is SemanticExpression.Local { Id: var id }
        && registers?.TryGetValue(id, out var values) == true
        && values.Count > 1
        && values.Exists(value => value.Type is not TypeConstraint.ManagedValue && value is not SemanticExpression.NewObject);

    /// <summary>当前这趟派发折叠里 SIMD 寄存器局部的全部赋值（多处赋值时看每一处是不是整颗）。</summary>
    private Dictionary<int, List<SemanticExpression>>? t_registerDefinitions;

    internal static Dictionary<int, List<SemanticExpression>> CollectRegisterDefinitions(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && IsSimdRegister(target))
            {
                if (!definitions.TryGetValue(target.Id, out var values))
                {
                    definitions[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        return definitions;
    }

    private bool IsPacked(
        SemanticExpression argument,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi) =>
        HfaValuePacking.IsPackedValue(argument, type, abi) && !IsSingleLaneRegister(argument, assignments);

    private static bool IsSimdLane(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(argument, assignments);
        return IsSimdRegister(argument)
            || current.Type is TypeConstraint.Float
            || argument.Type is TypeConstraint.Float
            || current is SemanticExpression.Field { Type: TypeConstraint.Float }
            || current is SemanticExpression.Call { Type: TypeConstraint.Float }
            || (current is SemanticExpression.Binary binary
                && (binary.Type is TypeConstraint.Float
                    || binary.Operator is "+f" or "-f" or "*f" or "/f"));
    }

    private ImmutableArray<SemanticExpression> CollectFramePassedAggregates(
        SemanticMethod method,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi)
    {
        // 这次调用的栈传实参表跟着同一个现场一起备好：每个绑定点都在绑实参之前问一次这里。
        t_stackArguments = block is null ? null : CollectOutgoingStackArguments(method, block, beforeIndex);
        if (block is null || abi is null)
        {
            return [];
        }

        // 同一个方法上反复问（每个调用点一次）：前驱表与块表按方法弱引用缓存，随方法自然回收。
        var entry = s_methodGraphCache.GetOrCreateValue(method);
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors;
        Dictionary<int, SemanticBlock> blocks;
        lock (entry.Gate)
        {
            if (entry.Blocks is null || entry.Predecessors is null || entry.BlocksCount != method.Blocks.Count)
            {
                entry.Predecessors = BuildPredecessors(method);
                entry.Blocks = method.Blocks.ToDictionary(item => item.Id);
                entry.BlocksCount = method.Blocks.Count;
            }

            predecessors = entry.Predecessors;
            blocks = entry.Blocks;
        }
        var found = ImmutableArray.CreateBuilder<SemanticExpression>();
        var seen = new HashSet<int>();
        var pending = new Queue<(SemanticBlock Block, int Before)>();
        pending.Enqueue((block, beforeIndex));
        while (pending.Count > 0)
        {
            var (current, before) = pending.Dequeue();
            if (!seen.Add(current.Id))
            {
                continue;
            }

            var limit = current.Id == block.Id
                ? Math.Min(before, current.Statements.Length)
                : current.Statements.Length;
            for (var index = limit - 1; index >= 0; index--)
            {
                if (TrySpilledHfaValue(current.Statements[index], assignments, abi) is { } value
                    && found.All(existing => !SameExpression(existing, value)))
                {
                    found.Add(value);
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming))
            {
                continue;
            }

            foreach (var id in incoming)
            {
                if (blocks.TryGetValue(id, out var previous))
                {
                    pending.Enqueue((previous, previous.Statements.Length));
                }
            }
        }

        return found.ToImmutable();
    }

    private static SemanticExpression? TrySpilledHfaValue(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        if (TryFrameAggregateStore(statement, assignments, abi) is { } stored)
        {
            return stored;
        }

        var produced = statement switch
        {
            SemanticStatement.Expression { Value: { } value } => value,
            _ => null
        };
        return produced is not null
            && produced is not SemanticExpression.RuntimeIntrinsic { Name: "store.compound" or "store.unknown" }
            && HfaValuePacking.HomogeneousCount(produced.Type, abi) > 1
                ? produced
                : null;
    }

    private static SemanticExpression? TryFrameAggregateStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        ImmutableArray<SemanticExpression> arguments = default;
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound" or "store.unknown",
                Arguments.Length: >= 2
            } store:
                arguments = store.Arguments;
                break;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments.Length: >= 2
                } expressed
            }:
                arguments = expressed.Arguments;
                break;
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments.Length: >= 2
                } assigned
            }:
                arguments = assigned.Arguments;
                break;
            default:
                return null;
        }

        var value = arguments[0];
        if (HfaValuePacking.HomogeneousCount(value.Type, abi) <= 1)
        {
            return null;
        }

        for (var index = 1; index < arguments.Length; index++)
        {
            if (IsFrameStoreAddress(arguments[index], assignments))
            {
                return value;
            }
        }

        return null;
    }

    private static bool IsFrameStoreAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(address, assignments);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local
                {
                    PreferredName: "sp" or "wsp" or "fp" or "x29"
                })
            {
                return true;
            }

            if (FramePointerAddressFolding.IsFrameAddress(current)
                || FramePointerAddressFolding.IsLostStackAllocation(current))
            {
                return true;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "-" } binary
                && binary.Right is SemanticExpression.Constant)
            {
                current = Unwrap(binary.Left, assignments);
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.add" or "arm64.sub" or "ptr.add" or "ptr.subtract",
                    Arguments.Length: >= 1
                } arithmetic)
            {
                current = Unwrap(arithmetic.Arguments[0], assignments);
                continue;
            }

            return false;
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> KeepDeclaredUserArguments(
        ImmutableArray<SemanticExpression> remaining,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        foreach (var argument in remaining)
        {
            if (IsDeclaredUserArgument(argument, assignments))
            {
                builder.Add(argument);
            }
        }

        return builder.ToImmutable();
    }

    private static bool IsDeclaredUserArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (IsFloatLike(argument, assignments))
        {
            return false;
        }

        var current = Unwrap(argument, assignments);
        if (current is SemanticExpression.Parameter { Index: >= 0 })
        {
            return true;
        }

        return current.Type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef;
    }

    private static ImmutableArray<SemanticExpression>? SliceTrailingHidden(
        ImmutableArray<SemanticExpression> arguments,
        int parameterCount)
    {
        var available = arguments.Length - 3;
        if (available != parameterCount || available < 0)
        {
            return null;
        }

        if (available == 0)
        {
            return ImmutableArray<SemanticExpression>.Empty;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(available);
        for (var index = 0; index < available; index++)
        {
            var argument = arguments[index + 1];
            if (IsMetadataUsage(argument))
            {
                return null;
            }

            builder.Add(argument);
        }

        return builder.MoveToImmutable();
    }

    private static ImmutableArray<SemanticExpression>? BindDeclaredArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> types,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi = null)
    {
        var general = new Queue<SemanticExpression>();
        var floating = new Queue<SemanticExpression>();
        foreach (var argument in arguments)
        {
            if (IsFloatLike(argument, assignments))
            {
                floating.Enqueue(argument);
            }
            else
            {
                general.Enqueue(argument);
            }
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(types.Length);
        foreach (var type in types)
        {
            if (IsFloatParameter(type))
            {
                if (floating.Count == 0)
                {
                    return null;
                }

                builder.Add(CoerceFloat(floating.Dequeue(), type));
                continue;
            }

            if (general.Count == 0)
            {
                return null;
            }

            // 9–16 字节、非 HFA 的值类型占两个通用寄存器（AAPCS64）：一格一参会让它只拿到低寄存器，后面的形参全错一位。
            // 这一格已经是打包好的那个值类型才收；否则这条按顺序的退路不成立（ABI 那条路没拼出来，就留着不收）。
            if (type is TypeConstraint.ManagedValue twoRegister
                && abi?.TryClassifyValueTypeReturn(type) is { } aggregate
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggregate)
                && !(general.Peek().Type is TypeConstraint.ManagedValue { Type: var carried } && TypeKey.SameDefinition(carried, twoRegister.Type)))
            {
                return null;
            }

            builder.Add(general.Dequeue());
        }

        return builder.Count == types.Length
            ? builder.MoveToImmutable()
            : null;
    }

    private static bool IsHiddenMethodInfo(
        SemanticExpression argument,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (IsVtableMethodInfoPair(argument, methodPtr, assignments))
        {
            return true;
        }

        var current = Unwrap(argument, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var index)
            || index != 1)
        {
            return false;
        }

        return SameInvokeData(part.Arguments[0], methodPtr, assignments);
    }

    private static bool SameInvokeData(
        SemanticExpression box,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var data = Unwrap(box, assignments);
        var pointer = Unwrap(methodPtr, assignments);
        if (SameExpression(data, pointer) || SameExpression(box, methodPtr))
        {
            return true;
        }

        if (pointer is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SemanticConstants.TryInt64(part.Arguments[1], out var index)
            && index == 0)
        {
            return SameExpression(data, Unwrap(part.Arguments[0], assignments))
                || SameExpression(box, part.Arguments[0]);
        }

        return pointer is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" }
            && (SameExpression(data, pointer) || SameExpression(box, pointer));
    }

    /// <summary>
    /// 类 vtable 上的 <c>VirtualInvokeData</c> 是相邻的 methodPtr / MethodInfo* 两槽
    /// （宽 16，method 在 +8）。有的 codegen 写成两次 <c>load.unknown(klass, off)</c>，
    /// 有的一次 <c>ldp</c> 再拆 <c>load.compound_part</c>。
    /// </summary>
    private static bool IsVtableMethodInfoPair(
        SemanticExpression methodInfo,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!TryMemoryOffset(methodInfo, assignments, out var infoBasis, out var infoOffset)
            || !TryMemoryOffset(methodPtr, assignments, out var ptrBasis, out var ptrOffset)
            || Math.Abs(infoOffset - ptrOffset) != 8)
        {
            return false;
        }

        return SameExpression(Unwrap(infoBasis, assignments), Unwrap(ptrBasis, assignments))
            || SameExpression(infoBasis, ptrBasis);
    }

    private static bool IsFloatParameter(TypeConstraint type) =>
        type is TypeConstraint.Float
        || type is TypeConstraint.ManagedValue { Type.FullName: "System.Single" or "System.Double" };

    private static bool IsFloatLike(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(argument, assignments);
        if (IsFloatParameter(current.Type) || IsFloatParameter(argument.Type))
        {
            return true;
        }

        return current is SemanticExpression.Constant
            && SemanticConstants.TryInt64(current, out var bits)
            && bits >= 0
            && (ulong)bits <= uint.MaxValue
            && ConstantPoolFolding.TryNiceFloat((uint)bits) is not null;
    }

    private static SemanticExpression CoerceFloat(SemanticExpression argument, TypeConstraint type)
    {
        if (!SemanticConstants.TryInt64(argument, out var bits)
            || bits < 0
            || (ulong)bits > uint.MaxValue
            || ConstantPoolFolding.TryNiceFloat((uint)bits) is not { } decoded)
        {
            return argument;
        }

        return new SemanticExpression.Constant(
            decoded,
            type is TypeConstraint.Float ? type : new TypeConstraint.Float(32, argument.Evidence),
            argument.Evidence);
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static bool SameExpression(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && a.IsStatic == b.IsStatic
                && SameMaybe(a.Receiver, b.Receiver),
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                string.Equals(a.Name, b.Name, StringComparison.Ordinal)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments, SameExpression).All(same => same),
            // 寄存器里那颗接收者后来被代成了它的定义（`kv.get_Value()`，纯取值器）：klass 那次读和 this 实参各是一份结点，
            // 记录相等按 ImmutableArray 的引用比对不上。纯取值器求两次是同一个值，结构相同就是同一个接收者
            // （AnyRPG PlayerController：完全共享的 `First<KeyValuePair<int, object>>()` 之后 `.Value` 上第 488 槽的虚调用，末尾那次派发才看得到类型）。
            (SemanticExpression.Call a, SemanticExpression.Call b) =>
                a.Equals(b)
                || (KnownPureCalls.IsPure(a) || KnownPureCalls.IsPureValueGetter(a) || InlinedAccessorPurity.IsPureLoad(a))
                && a.Method is { } leftMethod
                && b.Method is { } rightMethod
                && leftMethod.Equals(rightMethod)
                && SameMaybe(a.Receiver, b.Receiver)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments, SameExpression).All(same => same),
            _ => left.Equals(right)
        };

    private static bool SameMaybe(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (not null, not null) => SameExpression(left, right),
            _ => false
        };

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));

    private static IReadOnlyList<SemanticBlock> ScopedBlocks(
        IReadOnlySet<int> region,
        int callBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var scoped = new List<SemanticBlock>(region.Count + 1);
        foreach (var id in region)
        {
            if (blocks.TryGetValue(id, out var block))
            {
                scoped.Add(block);
            }
        }

        if (blocks.TryGetValue(callBlockId, out var call))
        {
            scoped.Add(call);
        }

        return scoped;
    }

    /// <summary>
    /// 从 call 块沿前驱找最近的一次 <c>receiver-&gt;klass</c>。同一接收者上的后一次
    /// 接口调用必须用它自己那次 klass load，不能复用方法里更早的那一段。
    /// </summary>
    private static SemanticBlock? FindClosestKlassLoad(
        int callBlockId,
        int receiverId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        var seen = new HashSet<int> { callBlockId };
        var pending = new Queue<int>();
        EnqueuePredecessors(callBlockId, predecessors, seen, pending);
        while (pending.TryDequeue(out var id))
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (FindKlassLoadIndex(block, receiverId) is not null)
            {
                return block;
            }

            EnqueuePredecessors(id, predecessors, seen, pending);
        }

        return null;
    }

    private static void EnqueuePredecessors(
        int id,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        HashSet<int> seen,
        Queue<int> pending)
    {
        if (!predecessors.TryGetValue(id, out var preds))
        {
            return;
        }

        foreach (var pred in preds)
        {
            if (seen.Add(pred))
            {
                pending.Enqueue(pred);
            }
        }
    }

    /// <summary>
    /// 从 klass load 块正向收集分发子图：除入口块的前缀外，所有块只做 slot 计算、
    /// 且出口不会逃出「区域 ∪ call 块」。期间只要出现对象状态写入（字段赋值 /
    /// store intrinsic）、返回、抛出或另一个 call.indirect，就说明这不是一段纯粹的
    /// slot 计算，返回 null（不折叠）。
    /// </summary>
    private static HashSet<int>? CollectRegion(
        int entryBlockId,
        int callBlockId,
        int receiverId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entryBlockId);
        while (pending.TryPop(out var current))
        {
            if (current == callBlockId || !region.Add(current))
            {
                continue;
            }

            if (!blocks.TryGetValue(current, out var block)
                || !IsRegionBlock(block, current == entryBlockId, receiverId))
            {
                return null;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                // 快慢两条路径各自一份 call.indirect。另一条不是 slot 计算，
                // 但它是这次派发的兄弟出口，不是「区域被污染」。
                if (successor == callBlockId
                    || HasIndirectCall(blocks, successor, receiverId))
                {
                    continue;
                }

                pending.Push(successor);
            }
        }

        return region.Count == 0 ? null : region;
    }

    private static bool HasIndirectCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int blockId,
        int receiverId) =>
        blocks.TryGetValue(blockId, out var block)
        && block.Statements.Any(statement =>
            statement switch
            {
                SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.indirect",
                        Arguments: { Length: > 0 } arguments
                    }
                } => ReceiverKey(arguments[0]) == receiverId,
                SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.indirect",
                        Arguments: { Length: > 0 } arguments
                    }
                } => ReceiverKey(arguments[0]) == receiverId,
                _ => false
            });

    private static bool IsRegionBlock(SemanticBlock block, bool isEntry, int receiverId)
    {
        if (!isEntry)
        {
            return IsPureSlotComputation(block);
        }

        return FindKlassLoadIndex(block, receiverId) is { } index
            && IsPureSlotComputation(block, index, allowUserCalls: true);
    }

    private static int? FindKlassLoadIndex(SemanticBlock block, int receiverId)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: { Length: > 0 } loadArguments
                    }
                })
            {
                continue;
            }

            if (ReceiverKey(loadArguments[0]) != receiverId)
            {
                continue;
            }

            // obj->klass：load.unknown(obj) 或 load.unknown(obj, 0)。
            if (loadArguments.Length == 1
                || SmallConstant(loadArguments[^1]) is 0)
            {
                return index;
            }
        }

        return null;
    }

    private static bool IsPureSlotComputation(
        SemanticBlock block,
        int start = 0,
        bool allowUserCalls = false)
    {
        // try 里的 resolve / blr 会挂 LSDA 落地点。异常边不是用户控制流，
        // 不能据此把这段 slot 计算打成「不纯」——2020–6000 的 foreach 都这样。
        for (var index = start; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local }:
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch:
                    break;
                case SemanticStatement.Expression { Value: var value }
                    when IsInterfaceResolveCall(value):
                    // 方法组折完之后，慢路径 helper 的返回值没人读，死局部会把它收成
                    // 一条表达式语句。仍是 slot 计算，不是用户副作用。
                    break;
                case SemanticStatement.Expression { Value: SemanticExpression.Call }:
                    // klass 读和 interfaceOffsets 循环之间，clang 常把同臂的用户调用
                    // （GetHiddenToolTransform 一类）排进来。入口块里留给前缀，不算污染。
                    if (allowUserCalls)
                    {
                        break;
                    }

                    return false;
                default:
                    // 字段写、store intrinsic、Expression 副作用、Return、Throw、IndirectBranch
                    // 都不属于 slot 计算，一律拒绝。
                    return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 区域的唯一外部入口块：它有一条边进入 klass load 块，自己却不在区域内。把那条边改指到
    /// call 块，klass load 块及其后的整段就不可达、由 KeepReachable 删掉。多于一个外部入口
    /// 说明这段分发被别处共享，保守起见不折叠。
    /// </summary>
    private static int? FindExternalEntry(
        int klassBlockId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        if (!predecessors.TryGetValue(klassBlockId, out var preds))
        {
            return null;
        }

        var external = preds.Where(pred => !region.Contains(pred)).Distinct().ToArray();
        return external.Length == 1 ? external[0] : null;
    }

    /// <summary>
    /// 除 klass 块外，区域中间不能再有外部前驱——否则跳过前缀、直达 call 会丢掉那些入口。
    /// </summary>
    private static bool HasSideEntry(
        int klassBlockId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        foreach (var id in region)
        {
            if (id == klassBlockId || !predecessors.TryGetValue(id, out var preds))
            {
                continue;
            }

            if (preds.Any(pred => !region.Contains(pred)))
            {
                return true;
            }
        }

        return false;
    }

    private static IReadOnlyDictionary<int, IReadOnlyList<int>> BuildPredecessors(
        SemanticMethod method)
    {
        var result = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                (result.TryGetValue(successor, out var list)
                    ? list
                    : result[successor] = []).Add(block.Id);
            }
        }

        return result.ToDictionary(
            entry => entry.Key,
            entry => (IReadOnlyList<int>)entry.Value);
    }

    /// <summary>
    /// 方法组转换没有 <c>blr</c>：codegen 走完接口 vtable 只为取出
    /// <c>MethodInfo*</c> / methodPtr，再 <c>new Action(target, ptr, 0)</c>。
    /// 槽号就在 <c>klass + (pair.offset + slot) + vtable</c> 里，接口类型是旁边的
    /// <c>metadata.type</c>。
    /// </summary>
    private VirtualDispatchFoldingResult FoldDelegateMethodGroups(
        SemanticMethod method,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var interfaceName = FindFastPathInterface(method.Blocks, singleAssignments, assignments)?.Name;

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            var reaching = new Dictionary<int, SemanticExpression>();
            for (var index = 0; index < statements.Count; index++)
            {
                var next = RewriteDelegateGroup(
                    statements[index],
                    interfaceName,
                    layout,
                    resolver,
                    method.Method.DeclaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }

                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    reaching[local.Id] = assign.Value;
                }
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

    /// <summary>
    /// 接口方法的 <c>ldvirtftn</c>（<c>new UnityAction(ui, ui.Close)</c>）：和接口调用一样查槽（快路径找 interfaceOffsets、慢路径 helper），可查到的
    /// VirtualInvokeData 只读 +8 上的 MethodInfo*，交给委托构造，没有 <c>blr</c>。这次读就是那个接口方法。
    /// 不趁现在收，慢路径 helper 后面会被当成 void 调用，这颗地址就没了定义，读成别的东西。
    /// </summary>
    private SemanticMethod FoldInterfaceMethodPointers(SemanticMethod method, IVirtualDispatchResolver resolver)
    {
        var assignments = AllAssignments(method);
        var reads = new HashSet<int>();
        var others = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || !ReferenceEquals(root, target))
                {
                    Visit(root);
                }
            }
        }

        reads.ExceptWith(others);
        var singleAssignments = SingleAssignments(method);
        var resolved = new Dictionary<int, DispatchMethodInfo>();
        foreach (var id in reads)
        {
            if (assignments.TryGetValue(id, out var values)
                && values.Length > 1
                && values.OfType<SemanticExpression.RuntimeIntrinsic>().FirstOrDefault(IsInterfaceResolveCall) is { Arguments: [var receiver, ..] }
                && ReceiverKey(receiver) is { } key
                && TryCommonResolve(values, key, singleAssignments, assignments, [id], resolver.DispatchLayout) is { } target
                && resolver.ResolveInterfaceMethod(target.Name, target.Slot, method.Method.DeclaringType) is { } info)
            {
                resolved[id] = Inflate(info, target.Closed);
            }
        }

        if (resolved.Count == 0)
        {
            return method;
        }

        // 查到的地址没人读了；慢路径 helper 留着会被认成接口调用（结果没人当 invoke data 用的就是 invoker）。
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements.RemoveAll(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && resolved.ContainsKey(target.Id));
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = block with { Statements = kept };
            }
        }

        return SemanticExpressionMap.Map(SemanticReachability.KeepReachable(method, rewritten), expression =>
            IsMethodPointerRead(expression, out var id) && resolved.TryGetValue(id, out var info)
                ? new SemanticExpression.RuntimeIntrinsic(MethodUsage(info), [], expression.Type, expression.Evidence)
                : expression);

        void Visit(SemanticExpression expression)
        {
            if (IsMethodPointerRead(expression, out var id))
            {
                reads.Add(id);
                return;
            }

            if (expression is SemanticExpression.Local local)
            {
                others.Add(local.Id);
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }

        static bool IsMethodPointerRead(SemanticExpression expression, out int id)
        {
            id = 0;
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local pointer, var offset] }
                && SemanticConstants.TryInt64(offset, out var at)
                && at == 8)
            {
                id = pointer.Id;
                return true;
            }

            return false;
        }
    }

    /// <summary>
    /// 方法组已经收成 <c>new Action(target, metadata.method)</c> 之后，后面那一段
    /// klass / interfaceOffsets / 慢路径 helper 只是在算已经用不到的 methodPtr。
    /// 从 NewObject 直落到真正使用委托的那一块，这段子图就不可达。
    /// </summary>
    private VirtualDispatchFoldingResult SkipDeadMethodGroupDispatch(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            if (!TryFindFoldedDelegate(
                    block,
                    out var actionId,
                    out var receiverKey,
                    out var assignIndex))
            {
                continue;
            }

            if (FindKlassLoadIndex(block, receiverKey) is { } sameIndex
                && sameIndex > assignIndex)
            {
                if (TrySkipFromKlass(
                        block.Id,
                        block.Id,
                        block.Id,
                        actionId,
                        receiverKey,
                        blocks,
                        predecessors,
                        out var sameRegion) is not { } sameExit
                    // 跳过的只能是派发协议：这一段里别的代码、后面还要读的值照样留在跳转之前（见 ArgumentDefinitionsAfterKlassLoad）。
                    || ArgumentDefinitionsAfterKlassLoad(
                        method, block, sameIndex, sameRegion!, sameExit, -1, receiverKey, blocks, singleAssignments, null, []) is not { } sameKept)
                {
                    continue;
                }

                var prefix = block.Statements.Take(sameIndex).Concat(sameKept).ToImmutableArray();
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    prefix.Add(new SemanticStatement.Branch(
                        sameExit,
                        block.Statements[sameIndex].Evidence)),
                    block.ExceptionSuccessors);
                folded++;
                continue;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                continue;
            }

            var successor = successors[0];
            if (FollowTrivialToKlassLoad(successor, receiverKey, blocks) is not { } klassId
                || klassId == block.Id
                || TrySkipFromKlass(
                    klassId,
                    block.Id,
                    successor,
                    actionId,
                    receiverKey,
                    blocks,
                    predecessors,
                    out var region) is not { } exit
                // 整块（连同它前面只做拷贝的几块）都绕过去：里面有一句留得住的代码 / 后面还要读的值，就不绕。
                || !blocks.TryGetValue(klassId, out var klassBlock)
                || ArgumentDefinitionsAfterKlassLoad(
                    method, klassBlock, 0, region!, exit, -1, receiverKey, blocks, singleAssignments, null, []) is not { Length: 0 }
                || RetargetTerminalBranch(block, successor, exit) is not { } next)
            {
                continue;
            }

            rewritten[block.Id] = next;
            folded++;
        }

        return folded == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static int? TrySkipFromKlass(
        int klassId,
        int expectedEntry,
        int pathSuccessor,
        int actionId,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        out HashSet<int>? skipped)
    {
        skipped = CollectOpenSlotRegion(klassId, receiverKey, blocks);
        if (skipped is not { } region
            || FindUniqueExit(region, blocks) is not { } exit
            || !blocks.TryGetValue(exit, out var exitBlock)
            || !BlockUsesLocal(exitBlock, actionId)
            || HasSideEntry(klassId, region, predecessors))
        {
            return null;
        }

        if (klassId != expectedEntry
            && (FindExternalEntry(klassId, region, predecessors) is not { } entry
                || entry != expectedEntry
                    && !IsOnTrivialPath(pathSuccessor, klassId, entry, blocks)))
        {
            return null;
        }

        return exit;
    }

    /// <summary>
    /// SSA 消解会在 NewObject 和 klass load 之间插只有 goto 的块。方法组残留的
    /// interfaceOffsets 循环入口因此不总是 NewObject 的直接后继。
    /// </summary>
    private static int? FollowTrivialToKlassLoad(
        int startId,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = startId;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            if (FindKlassLoadIndex(block, receiverKey) is not null)
            {
                return current;
            }

            if (!IsTrivialGotoBlock(block))
            {
                return null;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                return null;
            }

            current = successors[0];
        }

        return null;
    }

    private static bool IsOnTrivialPath(
        int startId,
        int klassId,
        int nodeId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = startId;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            if (current == nodeId)
            {
                return true;
            }

            if (current == klassId || !IsTrivialGotoBlock(block))
            {
                return false;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                return false;
            }

            current = successors[0];
        }

        return false;
    }

    private static bool IsTrivialGotoBlock(SemanticBlock block) =>
        block.ExceptionSuccessors.IsDefaultOrEmpty
        && block.Statements.Length > 0
        && block.Statements.Last() is SemanticStatement.Branch
        && block.Statements[..^1].All(IsCopyAssign);

    private static bool IsCopyAssign(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local or SemanticExpression.Parameter
        };

    private static HashSet<int>? CollectOpenSlotRegion(
        int entryBlockId,
        int receiverId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!region.Add(current))
            {
                continue;
            }

            if (region.Count > 48
                || !blocks.TryGetValue(current, out var block)
                || !IsLeftoverRegionBlock(block, current == entryBlockId, receiverId))
            {
                return null;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!blocks.TryGetValue(successor, out var next))
                {
                    continue;
                }

                if (!IsLeftoverSlotComputation(next)
                    && FindKlassLoadIndex(next, receiverId) is null)
                {
                    continue;
                }

                pending.Push(successor);
            }
        }

        return region.Count == 0 ? null : region;
    }

    private static int? FindUniqueExit(
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var exits = new HashSet<int>();
        foreach (var id in region)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!region.Contains(successor))
                {
                    exits.Add(successor);
                }
            }
        }

        return exits.Count == 1 ? exits.First() : null;
    }

    private static bool IsLeftoverRegionBlock(SemanticBlock block, bool isEntry, int receiverId)
    {
        if (!isEntry)
        {
            return IsLeftoverSlotComputation(block);
        }

        return FindKlassLoadIndex(block, receiverId) is { } index
            && IsLeftoverSlotComputation(block, index);
    }

    private static bool IsLeftoverSlotComputation(SemanticBlock block, int start = 0)
    {
        for (var index = start; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    when !IsNonSlotEffect(value):
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch:
                    break;
                case SemanticStatement.Expression { Value: var value }
                    when IsInterfaceResolveCall(value):
                    break;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool IsNonSlotEffect(SemanticExpression value) =>
        value is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" };

    private static bool IsInterfaceResolveCall(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown",
            Arguments.Length: >= 3
        };

    private bool TryFindFoldedDelegate(
        SemanticBlock block,
        out int actionId,
        out int receiverKey,
        out int assignIndex)
    {
        actionId = 0;
        receiverKey = 0;
        assignIndex = -1;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewObject created
                }
                || !IsDelegateType(created.ObjectType)
                || created.Arguments.Length < 2
                || !IsMetadataUsage(created.Arguments[1])
                || ReceiverKey(created.Arguments[0]) is not { } key)
            {
                continue;
            }

            actionId = local.Id;
            receiverKey = key;
            assignIndex = index;
        }

        return assignIndex >= 0;
    }

    private static SemanticBlock? RetargetTerminalBranch(
        SemanticBlock block,
        int from,
        int to)
    {
        if (block.Statements.Length == 0
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || branch.TargetBlock != from)
        {
            return null;
        }

        var statements = block.Statements.ToBuilder();
        statements[^1] = branch with { TargetBlock = to };
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    private static bool BlockUsesLocal(SemanticBlock block, int localId) =>
        block.Statements.Any(statement => StatementUsesLocal(statement, localId));

    private static bool StatementUsesLocal(SemanticStatement statement, int localId) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                ExpressionUsesLocal(assign.Value, localId)
                || assign.Target is not SemanticExpression.Local
                    && ExpressionUsesLocal(assign.Target, localId),
            SemanticStatement.Expression expression =>
                ExpressionUsesLocal(expression.Value, localId),
            SemanticStatement.Return { Value: { } value } =>
                ExpressionUsesLocal(value, localId),
            SemanticStatement.ConditionalBranch branch =>
                ExpressionUsesLocal(branch.Condition, localId),
            SemanticStatement.StoreIntrinsic store =>
                store.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            _ => false
        };

    private static bool ExpressionUsesLocal(SemanticExpression? expression, int localId)
    {
        if (expression is null)
        {
            return false;
        }

        if (expression is SemanticExpression.Local local && local.Id == localId)
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Call call =>
                ExpressionUsesLocal(call.Receiver, localId)
                || call.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.Field field => ExpressionUsesLocal(field.Receiver, localId),
            SemanticExpression.Binary binary =>
                ExpressionUsesLocal(binary.Left, localId)
                || ExpressionUsesLocal(binary.Right, localId),
            SemanticExpression.Unary unary => ExpressionUsesLocal(unary.Operand, localId),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.ArrayElement element =>
                ExpressionUsesLocal(element.Array, localId)
                || ExpressionUsesLocal(element.Index, localId)
                || element.Second is { } trailing && ExpressionUsesLocal(trailing, localId),
            _ => false
        };
    }

    private SemanticStatement RewriteDelegateGroup(
        SemanticStatement statement,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteDelegateGroup(
                    assign.Value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteDelegateGroup(
                    expression.Value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteDelegateGroup(
                    value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            _ => statement
        };

    private SemanticExpression RewriteDelegateGroup(
        SemanticExpression expression,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded)
    {
        if (TryFoldDelegateGroup(
                expression,
                interfaceName,
                layout,
                resolver,
                declaringType,
                singleAssignments,
                assignments,
                reaching) is { } foldedGroup)
        {
            folded++;
            return foldedGroup;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteDelegateGroup(
                        receiver,
                        interfaceName,
                        layout,
                        resolver,
                        declaringType,
                        singleAssignments,
                        assignments,
                        reaching,
                        ref folded)
                    : null,
                Arguments = RewriteDelegateGroup(
                    call.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteDelegateGroup(
                    created.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteDelegateGroup(
                    intrinsic.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            _ => expression
        };
    }

    private ImmutableArray<SemanticExpression> RewriteDelegateGroup(
        ImmutableArray<SemanticExpression> expressions,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteDelegateGroup(
                builder[index],
                interfaceName,
                layout,
                resolver,
                declaringType,
                singleAssignments,
                assignments,
                reaching,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression? TryFoldDelegateGroup(
        SemanticExpression expression,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        if (expression is not SemanticExpression.NewObject created
            || !IsDelegateType(created.ObjectType)
            || created.Arguments.Length is not (2 or 3)
            || created.Arguments.Length == 3 && !IsZero(created.Arguments[2]))
        {
            return null;
        }

        var methodArg = created.Arguments[1];
        if (IsMetadataUsage(methodArg))
        {
            return created.Arguments.Length == 2
                ? null
                : created with { Arguments = created.Arguments[..2] };
        }

        // 虚方法的方法组（AdsDebugScreen `Label("Enabled", config.enabled.ToString)`）：codegen 从目标的 klass->vtable[slot]
        // 取出 VirtualInvokeData 里的 MethodInfo*，不经 interfaceOffsets。槽按目标的静态类型定（装箱的值按装箱的类型）。
        var target = created.Arguments[0];
        if (TryDirectVirtualSlot(methodArg, target, layout, singleAssignments, out var virtualSlot)
            && ResolveVirtualOnReceiver(
                target,
                BoxedType(target, singleAssignments)
                    ?? ReceiverDeclaredType(target, declaringType, singleAssignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                virtualSlot,
                resolver) is { } virtualInfo)
        {
            return created with
            {
                Arguments =
                [
                    target,
                    new SemanticExpression.RuntimeIntrinsic(MethodUsage(virtualInfo), [], methodArg.Type, methodArg.Evidence)
                ]
            };
        }

        if (FindInterfaceRelativeSlot(
                methodArg, layout, singleAssignments, assignments, reaching) is not { } slot)
        {
            return null;
        }

        var resolvedName = FindInterfaceFromMethodArg(
                methodArg, singleAssignments, assignments, reaching)
            ?? interfaceName;
        if (resolvedName is null
            || resolver.ResolveInterfaceMethod(resolvedName, slot, declaringType) is not { } info)
        {
            return null;
        }

        var usage = MethodUsage(info);
        return created with
        {
            Arguments =
            [
                created.Arguments[0],
                new SemanticExpression.RuntimeIntrinsic(
                    usage,
                    [],
                    methodArg.Type,
                    methodArg.Evidence)
            ]
        };
    }

    /// <summary>目标是一次装箱（<c>box(klass(T), v)</c>）时的 T：vtable 是装出来那个对象的类的。</summary>
    private static TypeKey? BoxedType(
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(target, assignments) is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [var klass, ..] }
        && TypeKeyOf(klass) is { Name.Length: > 0 } boxed
            ? boxed
            : null;

    private static string? FindInterfaceFromMethodArg(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        foreach (var candidate in ReachableDefinitions(
                     expression, singleAssignments, assignments, reaching, 0))
        {
            if (candidate is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown",
                    Arguments.Length: >= 2
                } call
                && InterfaceNameOf(call.Arguments[1], singleAssignments, assignments) is { } name
                && !IsDelegateFullName(name))
            {
                return name;
            }
        }

        return null;
    }

    private static int? FindInterfaceRelativeSlot(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        var slow = new HashSet<int>();
        var any = new HashSet<int>();
        CollectInterfaceSlots(
            expression,
            layout,
            singleAssignments,
            assignments,
            reaching,
            slow,
            any,
            0);
        if (slow.Count == 1)
        {
            return slow.First();
        }

        return any.Count == 1 ? any.First() : null;
    }

    private static void CollectInterfaceSlots(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        HashSet<int> slowSlots,
        HashSet<int> slots,
        int depth)
    {
        if (depth > 12)
        {
            return;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when reaching.TryGetValue(local.Id, out var reached):
                CollectInterfaceSlots(
                    reached,
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                CollectInterfaceSlots(
                    definition,
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            case SemanticExpression.Local local
                when assignments.TryGetValue(local.Id, out var values):
                foreach (var value in values)
                {
                    CollectInterfaceSlots(
                        value,
                        layout,
                        singleAssignments,
                        assignments,
                        reaching,
                        slowSlots,
                        slots,
                        depth + 1);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 3
            } call
                when SmallConstant(call.Arguments[2]) is { } resolved
                    && InterfaceNameOf(call.Arguments[1], singleAssignments, assignments)
                        is { } name
                    && !IsDelegateFullName(name):
                slowSlots.Add(resolved);
                slots.Add(resolved);
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load:
                if (FindRelativeSlotInSum(load.Arguments[0], layout, singleAssignments)
                    is { } fromAddress)
                {
                    slots.Add(fromAddress);
                }

                CollectInterfaceSlots(
                    load.Arguments[0],
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            default:
                if (FindRelativeSlotInSum(expression, layout, singleAssignments) is { } fromSum)
                {
                    slots.Add(fromSum);
                }

                break;
        }
    }

    private static IEnumerable<SemanticExpression> ReachableDefinitions(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        int depth)
    {
        if (depth > 10)
        {
            yield break;
        }

        yield return expression;
        switch (expression)
        {
            case SemanticExpression.Local local
                when reaching.TryGetValue(local.Id, out var reached):
                foreach (var inner in ReachableDefinitions(
                             reached, singleAssignments, assignments, reaching, depth + 1))
                {
                    yield return inner;
                }

                break;
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                foreach (var inner in ReachableDefinitions(
                             definition, singleAssignments, assignments, reaching, depth + 1))
                {
                    yield return inner;
                }

                break;
            case SemanticExpression.Local local
                when assignments.TryGetValue(local.Id, out var values):
                foreach (var value in values)
                {
                    foreach (var inner in ReachableDefinitions(
                                 value, singleAssignments, assignments, reaching, depth + 1))
                    {
                        yield return inner;
                    }
                }

                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load:
                foreach (var inner in ReachableDefinitions(
                             load.Arguments[0],
                             singleAssignments,
                             assignments,
                             reaching,
                             depth + 1))
                {
                    yield return inner;
                }

                break;
        }
    }

    private static int? FindRelativeSlotInSum(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var constants = new List<long>();
        CollectAdditiveConstants(expression, singleAssignments, constants, 0);
        var hasVtable = constants.Any(value => value == layout.Vtable);
        var slots = constants
            .Where(value => value is >= 0 and <= 63 && value != layout.Vtable)
            .Select(value => (int)value)
            .Distinct()
            .ToArray();
        return hasVtable && slots.Length == 1 ? slots[0] : null;
    }

    private static void CollectAdditiveConstants(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        List<long> constants,
        int depth)
    {
        if (depth > 12)
        {
            return;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                CollectAdditiveConstants(definition, singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.Constant { Value: { } raw }
                when TryConvertToInt(raw) is { } number:
                constants.Add(number);
                break;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                CollectAdditiveConstants(binary.Left, singleAssignments, constants, depth + 1);
                CollectAdditiveConstants(binary.Right, singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: 2
            } add:
                CollectAdditiveConstants(add.Arguments[0], singleAssignments, constants, depth + 1);
                CollectAdditiveConstants(add.Arguments[1], singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    CollectAdditiveConstants(argument, singleAssignments, constants, depth + 1);
                }

                break;
        }
    }

    private static readonly TypeKey MulticastDelegate = new("mscorlib.dll", "System", "MulticastDelegate");

    private bool IsDelegateType(TypeKey type) =>
        type.Namespace == "System" && IsDelegateSimpleName(type.Name)
        || t_instanceFields?.IsAssignableTo(type, MulticastDelegate) == true;

    private static bool IsDelegateFullName(string name)
    {
        var simple = name.Contains('.', StringComparison.Ordinal)
            ? name[(name.LastIndexOf('.') + 1)..]
            : name;
        return IsDelegateSimpleName(simple);
    }

    private static bool IsDelegateSimpleName(string name) =>
        name.StartsWith("Action", StringComparison.Ordinal)
        || name.StartsWith("Func", StringComparison.Ordinal);

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U };

    private static string MethodUsage(DispatchMethodInfo info)
    {
        var type = info.Method.DeclaringType;
        return string.IsNullOrEmpty(type.Assembly)
            ? $"metadata.method::{type.FullName}::{info.Name}"
            : $"metadata.method:{type.Assembly}:{type.FullName}::{info.Name}";
    }
}
