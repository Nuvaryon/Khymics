using System.Collections.Generic;
using System.Globalization;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record MethodInfoCallFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把带着 <c>MethodInfo*</c> 的托管调用折回一次具名调用。
///
/// IL2CPP 源码里托管入口只有两套协议（<c>il2cpp-class-internals.h</c>）：
/// 1. 直接 ABI：<c>fn(this?, 用户实参…, MethodInfo*)</c>——普通 <c>bl</c>、
///    虚/接口取完 <c>VirtualInvokeData</c> 之后的 <c>blr</c>、委托
///    <c>invoke_impl</c> 都是这个；
/// 2. Invoker ABI：<c>InvokerMethod(methodPointer, method, obj, void** args, ret)</c>
///    ——<c>Runtime::Invoke</c>、constrained、共享泛型 redirect、数组 invoker
///    都是这个。constrained 只是前面多了 <c>type / box</c>，最后三格仍是
///    <c>obj, args, ret</c>。
///
/// 名字从 MethodInfo 的 metadata usage 来；generic virtual 只是先把 usage
/// 送进 <c>get_generic_virtual_method_internal</c>。对不上就原样保留。
/// </summary>
public sealed partial class MethodInfoCallFolding
{
    private MethodInfoCallFolding()
    {
    }

    private const string MetadataMethodPrefix = "metadata.method:";

    /// <summary>正在折的方法的声明类型（按接收者静态类型定 vtable 槽时，<c>this</c> 的类型从这里来）。</summary>
    private TypeKey t_declaring;

    /// <summary>这一遍里已规划的 invoker 调用读进实参的 args[] 格（帧基址局部, 位移）。</summary>
    private HashSet<(int Base, long Offset)>? t_consumedArgSlots;

    /// <summary>这一遍里已规划的 invoker 调用真正消费过的具体存储值（避免误删同一栈格上给未折叠调用写的值）。</summary>
    private HashSet<(int Base, long Offset, SemanticExpression Value)>? t_consumedArgSlotValues;

    /// <summary>这一遍里 SIMD 寄存器局部的全部赋值（打包 HFA 实参时看首寄存器是不是只装了一条 lane）。</summary>
    private Dictionary<int, List<SemanticExpression>>? t_registerDefinitions;

    /// <summary>这一遍按 Invoker 协议收出的、结果是定宽标量的调用：结果写在 ret 指着的缓冲里，见 <see cref="InvokerResultStores"/>。</summary>
    private Dictionary<SemanticExpression.Call, int>? t_invokerResultWidths;

    private int t_integerRegisterCount = 8;

    private long t_methodInfoCodePointerEnd = 16;

    private long t_pointerSize = 8;

    public static MethodInfoCallFoldingResult Apply(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi = null,
        IStaticFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup as IInstanceFieldLookup);
        var intRegs = TargetAbiDescriptor.For(method.Abi).Abi.ToSpec().IntArgumentRegisters.Count;
        long? codePtrEnd = lookup is { } l && l.PointerSize is > 0
            ? (l.MethodInfoVirtualMethodPointerDisplacement is not null ? (long)l.PointerSize * 2L : l.PointerSize)
            : (long)pointerSize * 2L;
        var run = new MethodInfoCallFolding
        {
            t_declaring = method.Method.DeclaringType,
            t_consumedArgSlots = [],
            t_consumedArgSlotValues = [],
            t_invokerResultWidths = new Dictionary<SemanticExpression.Call, int>(ReferenceEqualityComparer.Instance),
            t_registerDefinitions = VirtualDispatchFolding.CollectRegisterDefinitions(method),
            t_exactMethod = null,
            t_integerRegisterCount = intRegs > 0 ? intRegs : 8,
            t_methodInfoCodePointerEnd = Math.Max((long)pointerSize * 2L, codePtrEnd ?? 16L),
            t_pointerSize = pointerSize
        };
        return run.ApplyCore(method, resolver, abi, lookup);
    }

    private MethodInfoCallFoldingResult ApplyCore(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup)
    {
        var dispatch = resolver as IVirtualDispatchResolver;
        var preFolded = 0;
        if (dispatch is not null)
        {
            method = SplitSelectedInterfaceSlotCalls(method, ref preFolded);
        }

        var assignments = AssignmentsForMethodInfo(method, dispatch, lookup);
        method = WithoutCallingMethodHints(method, assignments);
        var methodInfoLocals = CollectMethodInfoLocals(
            method,
            assignments,
            dispatch,
            lookup);
        var argStores = CollectArgArrayStores(method, assignments, lookup);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = preFolded;
        var nextLocal = -1;
        HashSet<(int Block, int Index)>? deadStores = null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            HashSet<int>? passedOnStack = null;
            Dictionary<int, SemanticStatement[]>? expanded = null;
            for (var index = 0; index < statements.Count; index++)
            {
                // 实参多到走栈、末尾的 MethodInfo* 也在栈上的调用：先接上栈上那几格再认；认成具名调用，那几次写就是传参。
                // MethodInfo* 排到栈上说明八个整型寄存器都装着实参：认出来的方法得把它们和栈上的用户实参全用上，
                // 用不完的（按 usage 认到的方法只有三个形参，其余当成寄存器里的残渣）就不是这次调用的尾巴。
                if (WithStackPassedTail(block, index, assignments, argStores) is var (extended, stores))
                {
                    var attempted = folded;
                    var bound = Rewrite(extended, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref attempted);
                    var named = bound switch
                    {
                        SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
                        SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
                        _ => null
                    };
                    if (named is not null
                        && (named.Receiver is null ? 0 : 1) + named.Arguments.Length >= t_integerRegisterCount + stores.Length - 1)
                    {
                        folded = attempted;
                        statements[index] = bound;
                        if (InvokerResultStores(bound, method, (block.Id, index), ref deadStores, ref nextLocal) is { } boundStores)
                        {
                            (expanded ??= [])[index] = boundStores;
                        }

                        (passedOnStack ??= []).UnionWith(stores);
                        changed = true;
                        continue;
                    }
                }

                var next = Rewrite(
                    statements[index],
                    assignments,
                    resolver,
                    abi,
                    lookup,
                    methodInfoLocals,
                    argStores,
                    ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                if (InvokerResultStores(next, method, (block.Id, index), ref deadStores, ref nextLocal) is { } resultStores)
                {
                    (expanded ??= [])[index] = resultStores;
                }

                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    [.. statements.SelectMany((statement, index) =>
                        passedOnStack?.Contains(index) == true ? []
                        : expanded?.TryGetValue(index, out var pieces) == true ? pieces
                        : [statement])],
                    block.ExceptionSuccessors);
            }
        }

        var current = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        current = WithoutConsumedArgArrays(current, assignments, argStores.PointerSize);
        if (argStores.ConsumedConstrainedPreps is { Count: > 0 } spentPreps)
        {
            current = DropSpentConstrainedPreps(current, spentPreps);
        }

        t_invokerResultWidths = null;
        var stripped = StripCompilerHiddenMethodInfoArguments(current, assignments, resolver);
        var spent = DropSpentGenericVirtualLookups(stripped.Method, assignments);
        return new MethodInfoCallFoldingResult(spent.Method, folded + stripped.Folded + spent.Folded);
    }

    private SemanticStatement[]? InvokerResultStores(SemanticStatement statement, SemanticMethod method,
        (int Block, int Index) site, ref HashSet<(int Block, int Index)>? deadStores, ref int nextLocal)
    {
        SemanticExpression.Call? call;
        SemanticExpression.Local? assignedTarget = null;
        if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call exprCall })
        {
            call = exprCall;
        }
        else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Call assignCall })
        {
            call = assignCall;
            assignedTarget = target;
        }
        else
        {
            return null;
        }

        if (call.StructureReturn is not { } buffer
            || t_invokerResultWidths?.TryGetValue(call, out var width) != true)
        {
            return null;
        }

        // 合并后的寄存器局部可有多个定义。只验证本次调用留下的寄存器写，
        // 否则后续定义的读会阻止 retVal 写回，复用栈槽时会沿用上一次调用的结果。
        if (assignedTarget is not null && !(deadStores ??= DeadLocalElimination.DeadStores(method)).Contains(site))
        {
            return null;
        }

        if (nextLocal < 0)
        {
            nextLocal = method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .DefaultIfEmpty(0)
                .Max() + 1;
        }

        var evidence = statement.Evidence;
        var result = new SemanticExpression.Local(nextLocal++, null, call.Type, evidence);
        var storeArgs = TryCanonicalizeStackBufferStoreOperands(result, buffer, method, evidence);
        return
        [
            new SemanticStatement.Assign(result, call with { StructureReturn = null }, evidence),
            new SemanticStatement.StoreIntrinsic("store.unknown", storeArgs, evidence) { AccessWidth = width }
        ];
    }

    private static ImmutableArray<SemanticExpression> TryCanonicalizeStackBufferStoreOperands(
        SemanticExpression value,
        SemanticExpression buffer,
        SemanticMethod method,
        EvidenceSet evidence)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        var anchors = SemanticMethodWalk.AllStatements(method)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Where(local => local.PreferredName is { } n && (abi.IsStackPointerRegister(n) || string.Equals(n, abi.FramePointerRegister, StringComparison.OrdinalIgnoreCase) || n.StartsWith("sp#", StringComparison.Ordinal) || n.StartsWith("fp#", StringComparison.Ordinal)))
            .Select(local => local.Id)
            .ToHashSet();
        var defs = SemanticDefinitions.Collect(method)
            .Where(pair => !anchors.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        if (FrameAddresses.TryFlatten(buffer, defs, null, chaseLoads: false, out var root, out var offset)
            && !ReferenceEquals(root, buffer)
            && (root is SemanticExpression.Local rootLoc && anchors.Contains(rootLoc.Id)
                || root is SemanticExpression.Unknown { Reason: var r } && (r.Contains("sp#0", StringComparison.Ordinal) || r.Contains("x29#0", StringComparison.Ordinal))))
        {
            return offset == 0
                ? [value, root]
                : [value, root, new SemanticExpression.Constant(offset, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)];
        }

        return [value, buffer];
    }

    /// <summary>结果的字节数：只认大小不随类型实参变的标量（枚举按 metadata 的未装箱大小）；结构体、共享形（object / T）为 0，留给按缓冲认整颗的那几趟。</summary>
    private int InvokerResultWidth(TypeConstraint type, IInstanceFieldLookup? fields) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && fields?.FindInstanceFieldByName(key, "value__") is not null
        && fields.UnboxedInstanceSize(key) is (1 or 2 or 4 or 8) and var enumSize
            ? enumSize
            : IndirectResultAbi.MayReturnIndirectly(type)
            || type is TypeConstraint.ManagedReference { Type: { } refKey }
                && (fields?.IsValueType(refKey, t_declaring) == true
                    || (SharedGenericUseFolding.HasOpenGenericArgument(refKey)
                        && !ManagedArrayType.IsArray(refKey)
                        && fields?.IsValueType(refKey, t_declaring) != false))
            ? 0
            : type switch
            {
                TypeConstraint.Integer { Width: 1 } => 1,
                TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
                TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                TypeConstraint.ManagedValue { Type: { Name: "Boolean" or "Byte" or "SByte" } } => 1,
                TypeConstraint.ManagedValue { Type: { Name: "Char" or "Int16" or "UInt16" } } => 2,
                TypeConstraint.ManagedValue { Type: { Name: "Int32" or "UInt32" or "Single" } } => 4,
                TypeConstraint.ManagedValue { Type: { Name: "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" } } => 8,
                _ => 0
            };

    /// <summary>
    /// 直接 ABI <c>fn(this?, 用户实参…, MethodInfo*)</c> 的整型实参多于 8 个时，后面的走栈：<c>ValueTuple&lt;…8 个…&gt;..ctor(this, item1…item7, rest, method)</c>
    /// 的 rest 在 <c>[sp]</c>、method 在 <c>[sp + 8]</c>。目标认得出的调用由 <see cref="StackArgumentBinding"/> 按签名绑；目标认不出的
    /// （完全共享的方法体，地址不在方法表里）不知道有几个形参，栈上那几格没人认领，定名用的 MethodInfo* 又正好在其中——调用留成 call.unknown，
    /// 那几次写留成往栈上写的残留。
    ///
    /// 这里看调用前本块里写进栈指针局部 0 位移起连续几格的值：其中最低的一个方法 usage 是 method，它下面的是接在 x7 后面的用户实参。
    /// 返回接好实参的调用和那几次写的位置；寄存器实参里已经有 MethodInfo*、或栈上没有时为空。
    /// </summary>
    private (SemanticStatement Extended, ImmutableArray<int> Stores)? WithStackPassedTail(
        SemanticBlock block,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores argStores)
    {
        var statement = block.Statements[index];
        var call = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic value } => value,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic value } => value,
            _ => null
        };
        // 间接调用的末格是跳转目标，不是实参。
        if (call is not { Name: "call.unknown" or "call.indirect", Operation: null }
            || call.Arguments.Length < t_integerRegisterCount + (call.Name == "call.indirect" ? 1 : 0)
            || call.Arguments.Take(t_integerRegisterCount).Any(argument => IsMethodInfoPointer(argument, assignments)))
        {
            return null;
        }

        // 调用时的 sp 是那几次写用的栈指针局部。有 alloca 的方法调用前现挪 sp（`sub sp, x10, #16`）：往回走到这次赋值为止，再往前的写
        // 是按别的 sp 写的。连写带挪的压栈（`str x8, [x10, #-16]!` 再把写回的地址交给 sp）不一样：那次写的基址是挪之前的地址
        // （最低那块 alloca：一个减出来的地址），位移是负的——对象和帧格都不会往基址下面写。交给 sp 的那句赋值没人读、常常已经删了，
        // 所以按写本身认：最低的一格就是调用时的 sp。
        var cells = new Dictionary<long, (SemanticExpression Value, int Index, int Width)>();
        var below = new Dictionary<long, (SemanticExpression Value, int Index, int Width)>();
        int? root = null;
        for (var at = index - 1; at >= 0; at--)
        {
            var earlier = block.Statements[at];
            if (earlier is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "sp" }, Value: var position })
            {
                if (position is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback })
                {
                    continue;
                }

                break;
            }

            if (earlier is SemanticStatement.StoreIntrinsic store && StackCells(store) is var (written, based, offset))
            {
                // 往回走：离调用最近的那次写才是调用时这一格里的值。出参区在调用时的 sp 往上；栈指针局部负位移上的是本帧的局部
                // （有 alloca 的方法从帧指针那一版往下数），不算。几版栈指针里只认离调用最近的那一版。
                Dictionary<long, (SemanticExpression Value, int Index, int Width)>? area = null;
                if (based.PreferredName == "sp")
                {
                    if (offset >= 0 && (root is null || root == based.Id))
                    {
                        root = based.Id;
                        area = cells;
                    }
                }
                else if (offset < 0 && Unwrap(based, assignments) is SemanticExpression.Binary { Operator: "-" })
                {
                    area = below;
                }

                // 其余是别的对象 / 帧上别处的写。
                var stride = written.Length == 2 && store.AccessWidth == 8 ? 4 : 8;
                for (var lane = 0; area is not null && lane < written.Length; lane++)
                {
                    var cellOffset = offset + lane * stride;
                    area.TryAdd(cellOffset, (written[lane], at, store.AccessWidth == 16 && written.Length == 1 ? 16 : stride));
                }

                continue;
            }

            // 再往前是上一次调用的传参。
            if (CallExpressions(earlier).SelectMany(SemanticExpressionWalk.All).Any(node =>
                    node is SemanticExpression.Call or SemanticExpression.NewObject
                    || node is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" }))
            {
                break;
            }
        }

        if (cells.Count == 0 && below.Count > 0)
        {
            var lowest = below.Keys.Min();
            cells = below.ToDictionary(cell => cell.Key - lowest, cell => cell.Value);
        }

        var tail = ImmutableArray.CreateBuilder<SemanticExpression>();
        var stores = ImmutableArray.CreateBuilder<int>();
        for (var offset = 0L; cells.TryGetValue(offset, out var cell); offset += Math.Max(cell.Width, (int)t_pointerSize))
        {
            tail.Add(cell.Value);
            if (!stores.Contains(cell.Index))
            {
                stores.Add(cell.Index);
            }

            if (IsMethodInfoPointer(cell.Value, assignments))
            {
                var extended = call with { Arguments = call.Arguments.InsertRange(t_integerRegisterCount, tail) };
                if (argStores.Visible.TryGetValue(call, out var visible))
                {
                    argStores.Visible[extended] = visible;
                }

                return (statement switch
                {
                    SemanticStatement.Assign assign => assign with { Value = extended },
                    SemanticStatement.Expression expression => expression with { Value = extended },
                    _ => statement
                }, stores.ToImmutable());
            }
        }

        return null;
    }

    /// <summary>
    /// 往「局部 + 常数位移」上写的一格或相邻两格（<c>str x8/q0, [b, #d]</c> / <c>stp x9, x8, [b, #d]</c> / <c>stp w8, w9, [b, #d]</c>）：写进去的值、基址、起始位移。
    /// </summary>
    private static (ImmutableArray<SemanticExpression> Written, SemanticExpression.Local Based, long Offset)? StackCells(SemanticStatement.StoreIntrinsic store)
    {
        var (values, based, rest) = store switch
        {
            { Name: "store.unknown", Arguments: [var value, SemanticExpression.Local single, .. var tail] } => (ImmutableArray.Create(value), single, tail),
            { Name: "store.compound", AccessWidth: 8 or 16, Arguments: [var first, var second, SemanticExpression.Local pair, .. var tail] } => ([first, second], pair, tail),
            _ => (default(ImmutableArray<SemanticExpression>), null!, default(ImmutableArray<SemanticExpression>))
        };
        if (values.IsDefault || rest.Length > 1)
        {
            return null;
        }

        var offset = 0L;
        return rest is [var displaced] && !SemanticConstants.TryInt64(displaced, out offset) ? null : (values, based, offset);
    }

    /// <summary>这一格装的就是一个方法的 MethodInfo*（usage 本身，不是从它读出来的东西）。</summary>
    private static bool IsMethodInfoPointer(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
        && JointSolver.BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: false)
        && name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal);

    /// <summary>
    /// 第三种协议：<c>il2cpp_codegen_get_type(typeName[, throwOnError[, ignoreCase]], getTypeMethod, callingMethod)</c>，
    /// <c>Type.GetType(…)</c> 的 codegen 改写。它先按调用方所在程序集补全类型名，再 <c>Runtime::Invoke(getTypeMethod, null, args)</c>：
    /// 调用的是倒数第二格那个 MethodInfo，最后一格（调用方自己的 MethodInfo）只是查找提示。
    /// 去掉那格提示（连同 ABI 按寄存器多猜出来的尾巴），剩下的就是直接 ABI 的 <c>fn(用户实参…, MethodInfo*)</c>，照常按 usage 定名、绑实参。
    /// 判据：目标没认出的调用里，紧跟在另一个方法的 usage 后面的是本方法自己的 usage——托管调用的实参里不会有两个相邻的 MethodInfo*。
    /// </summary>
    private static SemanticMethod WithoutCallingMethodHints(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        // usage 名带着元数、token 后缀（<c>…::Foo`0[0x06001234]</c>）：按声明类型全名 + 方法名比。
        var declaring = method.Method.DeclaringType;
        var selfType = string.IsNullOrEmpty(declaring.Namespace) ? declaring.Name : $"{declaring.Namespace}.{declaring.Name}";
        bool IsSelf(string usage) =>
            FactDbVirtualDispatchResolver.TryParseUsageName(usage, out _, out var fullName, out var methodName)
            && methodName == method.Method.Name
            && fullName == selfType;
        string? Usage(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 8 && current is SemanticExpression.Local { Id: var id } && assignments.TryGetValue(id, out var definition); depth++)
            {
                current = definition;
            }

            return current is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                ? name
                : null;
        }

        bool IsSelfMethodHint(SemanticExpression expression)
        {
            if (Usage(expression) is { } hint && IsSelf(hint))
            {
                return true;
            }

            var current = expression;
            for (var depth = 0; depth < 8 && current is SemanticExpression.Local { Id: var id } && assignments.TryGetValue(id, out var definition); depth++)
            {
                current = definition;
            }

            return current is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);
        }

        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: null, Arguments: var arguments } call)
            {
                return expression;
            }

            for (var index = 1; index < arguments.Length; index++)
            {
                if (IsSelfMethodHint(arguments[index]) && Usage(arguments[index - 1]) is { } target && !IsSelf(target))
                {
                    changed = true;
                    // il2cpp_codegen_get_type 经 Runtime::Invoke(getTypeMethod, NULL, args) 仅调用静态重载（Type.GetType(string, ...)）；
                    // 留下事实标记使后续绑定排除 0 参实例重载 object.GetType()，避免实参尚未定型为 string 时发生二义性。
                    var markedEvidence = new EvidenceSet([
                        .. call.Evidence.Items,
                        new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, "methodinfo.static_only", target)
                    ]);
                    return call with { Arguments = arguments[..index], Evidence = markedEvidence };
                }
            }

            return expression;
        });
        return changed ? mapped : method;
    }

    /// <summary>泛型虚派发的 blr 按它查的那个方法 usage 定名，和这一层折普通调用走同一条路（代换 T、绑实参）。VirtualDispatchFolding 跳过派发区域时用。</summary>
    internal static SemanticExpression.Call? NameGenericVirtualCall(
        SemanticMethod method,
        SemanticExpression.RuntimeIntrinsic call,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup)
    {
        var run = new MethodInfoCallFolding
        {
            t_declaring = method.Method.DeclaringType,
            t_registerDefinitions = VirtualDispatchFolding.CollectRegisterDefinitions(method)
        };
        var dispatch = resolver as IVirtualDispatchResolver;
        var assignments = run.AssignmentsForMethodInfo(method, dispatch, lookup);
        var folded = 0;
        return run.Rewrite(
            call,
            assignments,
            resolver,
            abi,
            lookup,
            run.CollectMethodInfoLocals(method, assignments, dispatch, lookup),
            CollectArgArrayStores(method, assignments, lookup),
            ref folded) as SemanticExpression.Call;
    }

    /// <summary>
    /// 虚泛型派发的前奏 <c>GetGenericVirtualMethod(obj-&gt;klass-&gt;vtable[method-&gt;slot].method, method)</c>（il2cpp
    /// <c>GenericVirtualFuncInvoker</c>）只为随后那次 <c>blr</c> 找膨胀后的 MethodInfo。那次调用折成具名调用之后，这次查找的结果
    /// 没人用了（语句只剩表达式），留着就是一条 <c>call.unknown(…)</c> 残留，连带 klass 读、usage 局部。只删结构认得出的：第一个实参
    /// 按第二个实参（泛型方法 usage）的 slot 从 vtable 取（<c>load(klass + (load(method, slot) &lt;&lt; 4), …)</c>），或已具名的 helper。
    /// </summary>
    private static (SemanticMethod Method, int Folded) DropSpentGenericVirtualLookups(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var dropped = 0;
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !(statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic lookup }
                    && IsGenericVirtualLookup(lookup, assignments)))
                .ToImmutableArray();
            if (kept.Length == block.Statements.Length)
            {
                continue;
            }

            dropped += block.Statements.Length - kept.Length;
            rewritten[block.Id] = block with { Statements = kept };
        }

        return dropped == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), dropped);
    }

    internal static bool IsGenericVirtualLookup(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (call.Operation == RuntimeOperation.GenericVirtualMethodLookup)
        {
            return true;
        }

        if (IsGenericInvokeHelper(call.Name) && call.Name is not ("il2cpp.virtual" or "il2cpp.interface") && call.Arguments.Length == 2)
        {
            return TryHelperMethodUsage(call, assignments, out _, out _);
        }

        // 查找只有两个实参（项、M）；后面多出来的是 ABI 按寄存器活跃性多认的（调用前留在 x2 / x3 里的值）。规范化只在 blr 的隐藏实参
        // 单赋值时裁得掉，尾合并之后（几条臂各查一次再汇合）裁不掉——判据按前两个实参的结构，多认的不算。
        if (call is not { Name: "call.unknown", Arguments: [var slotMethod, var generic, ..] }
            || Unwrap(generic, assignments) is not SemanticExpression.RuntimeIntrinsic usage
            || !usage.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
            || Unwrap(slotMethod, assignments) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var entry, ..] })
        {
            return false;
        }

        bool IsFieldOfUsage(SemanticExpression value)
        {
            var unwrapped = Unwrap(value, assignments);
            if (unwrapped is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var owner, ..] }
                && Unwrap(owner, assignments) is SemanticExpression.RuntimeIntrinsic { Name: var ownerName }
                && ownerName == usage.Name)
            {
                return true;
            }

            // 兼容已降为原生指针解引用的 `*((ushort*)((byte*)usage + 80L))`。
            if (unwrapped is SemanticExpression.ArrayElement { Array: var arr })
            {
                var baseExpr = Unwrap(arr, assignments);
                if (baseExpr is SemanticExpression.Binary { Operator: "+" or "-", Left: var left })
                {
                    baseExpr = Unwrap(left, assignments);
                }

                return baseExpr is SemanticExpression.RuntimeIntrinsic { Name: var baseName }
                    && baseName == usage.Name;
            }

            return false;
        }

        var unwrappedEntry = Unwrap(entry, assignments);
        // 接口快路径已被折叠成 `call.unknown<interface>(obj, M->klass, M->slot)` 时，
        // `vdata->method` 的基址就是该接口解析 helper，其接口类或槽号来自同一泛型方法 usage M。
        if (unwrappedEntry is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.Interface,
                Arguments: [_, var ifaceArg, var slotArg, ..]
            })
        {
            return IsFieldOfUsage(slotArg) || IsFieldOfUsage(ifaceArg);
        }

        if (unwrappedEntry is not SemanticExpression.Binary { Operator: "+" } vtable)
        {
            return false;
        }

        // vtable 项按 slot 取：`klass + (slot << 4)`，slot 是从这个泛型方法 usage 上读的。
        bool IsSlotOfGeneric(SemanticExpression offset) =>
            Unwrap(offset, assignments) is SemanticExpression.Binary { Operator: "<<", Left: var slot }
            && IsFieldOfUsage(slot);

        return IsSlotOfGeneric(vtable.Left) || IsSlotOfGeneric(vtable.Right);
    }

    /// <summary>
    /// il2cpp 2020–6000 托管入口的直接 ABI 是
    /// <c>fn(this?, 用户实参…, MethodInfo*)</c>。隐藏的 <c>MethodInfo*</c> 不是源码实参；
    /// 留在 <c>get_Name</c> / <c>IsActive</c> 上会被发射层按「取值器 + 一个实参」收成
    /// <c>type[methodinfo]</c> 这种假索引器。
    /// 只剥 <c>runtime.methodinfo</c>，以及指向<strong>本次被调方法</strong>的
    /// <c>metadata.method:</c> usage。用户传入的 <c>MethodInfo</c> 局部/字段不要动；
    /// <c>Delegate.CreateDelegate(type, metadata.method:Foo)</c> 里的 usage 是源码实参。
    /// </summary>
    public static bool IsCompilerHiddenMethodInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        string? calleeName = null)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments is not null
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            if (current is not SemanticExpression.RuntimeIntrinsic intrinsic)
            {
                return false;
            }

            if (intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal))
            {
                return true;
            }

            return calleeName is { Length: > 0 }
                && FactDbVirtualDispatchResolver.TryParseUsageName(
                    intrinsic.Name,
                    out _,
                    out _,
                    out var usageMethod)
                && string.Equals(usageMethod, calleeName, StringComparison.Ordinal);
        }

        return false;
    }

    public static SemanticExpression.Call WithoutCompilerHiddenMethodInfo(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call;
        }

        var callee = call.Method?.Name;
        if (string.IsNullOrEmpty(callee))
        {
            callee = SemanticCallNames.MethodName(call);
        }

        // 当调用已携带声明形参列表时，落在用户形参槽位 `i < ParameterTypes.Length` 上的编译器隐藏 `MethodInfo*`
        // 是被调方经 Clang DAE 消掉死形参后调用方寄存器留下的残留，必须原位替换为 `Default(ParameterTypes[i])`，
        // 绝不可直接移除导致后续真实实参左移错位！只有位于 `ParameterTypes.Length` 之后的末尾隐藏槽才直接剥离。
        if (!call.ParameterTypes.IsDefaultOrEmpty)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            var declaredCount = call.ParameterTypes.Length;
            for (var i = 0; i < call.Arguments.Length; i++)
            {
                if (!IsCompilerHiddenMethodInfo(call.Arguments[i], assignments, callee))
                {
                    builder?.Add(call.Arguments[i]);
                    continue;
                }

                if (builder is null)
                {
                    builder = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
                    for (var prev = 0; prev < i; prev++)
                    {
                        builder.Add(call.Arguments[prev]);
                    }
                }

                if (i < declaredCount)
                {
                    var paramType = call.ParameterTypes[i];
                    var replacementType = paramType is TypeConstraint.Conflict
                        ? new TypeConstraint.Unknown(call.Arguments[i].Evidence)
                        : paramType;
                    builder.Add(new SemanticExpression.RuntimeIntrinsic(
                        "Default",
                        [],
                        replacementType,
                        call.Arguments[i].Evidence));
                }
            }

            return builder is null ? call : call with { Arguments = builder.ToImmutable() };
        }

        var kept = WithoutCompilerHiddenMethodInfo(call.Arguments, assignments, callee);
        return kept.Length == call.Arguments.Length ? call : call with { Arguments = kept };
    }

    public static ImmutableArray<SemanticExpression> WithoutCompilerHiddenMethodInfo(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        string? calleeName = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        foreach (var argument in arguments)
        {
            if (!IsCompilerHiddenMethodInfo(argument, assignments, calleeName))
            {
                builder.Add(argument);
            }
        }

        return builder.Count == arguments.Length ? arguments : builder.ToImmutable();
    }

    private static MethodInfoCallFoldingResult StripCompilerHiddenMethodInfoArguments(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver)
    {
        var folded = 0;
        var stripped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                && CarriesHiddenMethodInfoSlot(intrinsic.Name)
                && !intrinsic.Arguments.IsDefaultOrEmpty)
            {
                var kept = WithoutCompilerHiddenMethodInfo(intrinsic.Arguments, assignments);
                if (kept.Length != intrinsic.Arguments.Length)
                {
                    folded++;
                    return intrinsic with { Arguments = kept };
                }
            }

            if (expression is not SemanticExpression.Call call)
            {
                return expression;
            }

            var next = TrimToDeclaredArguments(
                WithoutCompilerHiddenMethodInfo(call, assignments),
                resolver);
            if (!ReferenceEquals(next, call))
            {
                folded++;
            }

            return next;
        });
        return new MethodInfoCallFoldingResult(stripped, folded);
    }

    /// <summary>
    /// 直接 ABI 的隐藏 <c>MethodInfo*</c> 不只出现在 <c>bl/blr</c> 末尾：<c>memcpy</c> 一类元数说不清的调用也会把调用方留下的那一格夹在实参里。
    /// 2020–6000 都是这个槽，不是源码里的 <c>MethodInfo</c> 值。内存写不在此列：写进去的 MethodInfo 是真写（把 x3 溢出到帧上，
    /// <c>stp x3, x1, [x29, #-0x30]</c>），删掉那一路成对写就错位，后面从那一格读回的 MethodInfo 成了另一路的值（11-16 cd KeyByValue）。
    /// </summary>
    private static bool CarriesHiddenMethodInfoSlot(string name) =>
        name.StartsWith("call.", StringComparison.Ordinal)
        || name is "memcpy" or "memmove" or "memset";

    /// <summary>
    /// 已经具名的调用若还多带了调用方残留寄存器，按 metadata 形参个数切开。
    /// 只在签名唯一时动手，避免 GetComponent() / GetComponent(Type) 互吃。
    /// </summary>
    private static SemanticExpression.Call TrimToDeclaredArguments(
        SemanticExpression.Call call,
        INamedMethodResolver? resolver)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call;
        }

        if (!call.ParameterTypes.IsDefaultOrEmpty
            && call.Arguments.Length > call.ParameterTypes.Length)
        {
            return call with { Arguments = call.Arguments[..call.ParameterTypes.Length] };
        }

        if (resolver is null || call.Method is not { } key)
        {
            return call;
        }

        var usage = UsageNameOf(key);
        var candidates = resolver.ResolveNamedMethods(usage);
        if (candidates.Count == 0)
        {
            return call;
        }

        var instance = call.Receiver is not null;
        DispatchMethodInfo? chosen = null;
        foreach (var candidate in candidates)
        {
            if (candidate.IsStatic is true == instance
                || candidate.ParameterCount > call.Arguments.Length)
            {
                continue;
            }

            if (chosen is not null
                && chosen.ParameterCount != candidate.ParameterCount)
            {
                return call;
            }

            chosen = candidate;
        }

        if (chosen is null || chosen.ParameterCount == call.Arguments.Length)
        {
            return call;
        }

        return call with { Arguments = call.Arguments[..chosen.ParameterCount] };
    }

    private static string UsageNameOf(MethodKey key)
    {
        var type = key.DeclaringType;
        var fullName = string.IsNullOrEmpty(type.Namespace)
            ? type.Name
            : $"{type.Namespace}.{type.Name}";
        return $"metadata.method:{type.Assembly}:{fullName}::{key.Name}";
    }

    private SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> methodInfoLocals,
        ArgArrayStores argStores,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = assign.Target is SemanticExpression.Local local
                    && methodInfoLocals.Contains(local.Id)
                    && IsGenericInvokePreludeCall(assign.Value)
                        ? RewriteChildren(assign.Value, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                        : Rewrite(assign.Value, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            _ => statement
        };

    private SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> methodInfoLocals,
        ArgArrayStores argStores,
        ref int folded)
    {
        if ((expression is SemanticExpression.RuntimeIntrinsic directIntrinsic ? directIntrinsic : TrySynthesizeIcfCollidedIntrinsic(expression, assignments)) is { } intrinsic
            // 泛型虚派发的查找（第一个实参是按这个 usage 的 slot 从 vtable 取出的项）不是对 M 的调用，只是 x1 正好装着 M 的 usage：
            // 折成调用就多出一次 `vtable项.M()`（colordots MoreMountains 的 FindAutomatedTarget<T>()，同一次派发在输出里调了两回）。
            // 留着，blr 折成具名调用之后由 DropSpentGenericVirtualLookups 删。
            && !IsGenericVirtualLookup(intrinsic, assignments)
            && TryPlan(intrinsic, assignments, resolver, abi, lookup, argStores, out var planned))
        {
            folded++;
            if (!planned.ConsumedArgSlots.IsDefaultOrEmpty)
            {
                t_consumedArgSlots?.UnionWith(planned.ConsumedArgSlots);
                if (t_consumedArgSlotValues is not null)
                {
                    var visible = StoresVisibleTo(intrinsic, argStores);
                    foreach (var slot in planned.ConsumedArgSlots)
                    {
                        if (visible.TryGetValue(slot, out var storedVal))
                        {
                            t_consumedArgSlotValues.Add((slot.Base, slot.Offset, storedVal.Value));
                        }
                    }
                }
            }

            var arguments = UnwrapStoredFrameArgs(
                planned.Arguments,
                assignments,
                argStores,
                intrinsic,
                planned.ParameterTypes,
                abi);
            var returned = CallType(planned, intrinsic, lookup as IInstanceFieldLookup);
            var named = new SemanticExpression.Call(
                planned.Method,
                planned.Name,
                planned.Receiver is { } receiver
                    ? Rewrite(receiver, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                    : null,
                Rewrite(arguments, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded),
                planned.Dispatch,
                returned,
                intrinsic.Evidence,
                planned.ParameterTypes,
                // 直接 ABI 的 sret 在 x8 上，不在实参表里：换名不能把它丢了，不然读结果的那段帧读就接不上调用。
                // Invoker 协议的 ret 格在 void 方法上没人写，寄存器里是上一个值：留着就成了调用读的东西，闭包体的 this.p 因此代不掉。
                (IsVoid(returned) ? null : planned.StructureReturn ?? IndirectResultAbi.Admit(returned, intrinsic.StructureReturn, abi)) is { } structure
                    ? Rewrite(structure, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                    : null)
            {
                UsageInstance = planned.UsageInstance,
                ConstrainedType = planned.ConstrainedType,
                IsFullySharedCallee = planned.IsFullySharedCallee,
                SharedGenericPointerParamBits = planned.SharedGenericPointerParamBits,
                ReceiverRead = planned.ReceiverRead
            };
            if (planned.InvokerResult && named.StructureReturn is not null && InvokerResultWidth(returned, lookup as IInstanceFieldLookup) is > 0 and var width)
            {
                t_invokerResultWidths?.TryAdd(named, width);
            }

            return named;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                    : null,
                Arguments = Rewrite(
                    UnwrapStoredFrameArgs(
                        call.Arguments,
                        assignments,
                        argStores,
                        call,
                        call.ParameterTypes,
                        abi),
                    assignments,
                    resolver,
                    abi,
                    lookup,
                    methodInfoLocals,
                    argStores,
                    ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic nested => nested with
            {
                Arguments = Rewrite(nested.Arguments, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded),
                Right = Rewrite(binary.Right, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded),
                Index = Rewrite(element.Index, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded),
                Second = element.Second is { } second
                    ? Rewrite(second, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
                    : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : Rewrite(element.ExtraIndices, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = Rewrite(deref.Pointer, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.AddressOf addr => addr with
            {
                Target = Rewrite(addr.Target, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            SemanticExpression.Lambda lambda => RewriteLambda(lambda, resolver, abi, lookup, ref folded),
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = Rewrite(
                    awaitExpression.Expression,
                    assignments,
                    resolver,
                    abi,
                    lookup,
                    methodInfoLocals,
                    argStores,
                    ref folded)
            },
            _ => expression
        };
    }

    private SemanticExpression.Lambda RewriteLambda(
        SemanticExpression.Lambda lambda,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        ref int folded)
    {
        var graph = lambda.Graph;
        if (graph is not null)
        {
            var graphResult = Apply(graph, resolver, abi, lookup);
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
                new MethodKey(t_declaring, ".lambda"),
                true,
                lambda.Type,
                lambda.Parameters)
            {
                EntryBlockId = 0
            };
            synthetic.AddBlock(new SemanticBlock(0, body, ImmutableArray<int>.Empty));
            var bodyResult = Apply(synthetic, resolver, abi, lookup);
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
    }

    private SemanticExpression RewriteChildren(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> methodInfoLocals,
        ArgArrayStores argStores,
        ref int folded) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic nested => nested with
            {
                Arguments = Rewrite(nested.Arguments, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
            },
            _ => Rewrite(expression, assignments, resolver, abi, lookup, methodInfoLocals, argStores, ref folded)
        };

    private ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> methodInfoLocals,
        ArgArrayStores argStores,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                assignments,
                resolver,
                abi,
                lookup,
                methodInfoLocals,
                argStores,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private sealed record PlannedCall(
        MethodKey Method,
        string Name,
        SemanticExpression? Receiver,
        ImmutableArray<SemanticExpression> Arguments,
        TypeConstraint? ReturnType = null,
        ImmutableArray<TypeConstraint> ParameterTypes = default,
        CallDispatch Dispatch = CallDispatch.Direct,
        SemanticExpression? StructureReturn = null,
        MethodKey? UsageInstance = null,
        ImmutableArray<(int Base, long Offset)> ConsumedArgSlots = default,
        bool InvokerResult = false,
        bool IsFullySharedCallee = false,
        System.Numerics.BigInteger SharedGenericPointerParamBits = default,
        bool? ReceiverRead = null,
        TypeKey? ConstrainedType = null);

    private bool TryPlan(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        ArgArrayStores argStores,
        out PlannedCall planned)
    {
        planned = default!;
        // 已绑定且不派发调用的助手把 MethodInfo 当作数据。例如 GetExecutingAssembly 读取当前方法的元数据。
        if (ProtocolOperation(call) is { } operation
            && (HelperOperationMap.DefaultEffects(operation) & HelperEffect.DispatchesCall) == 0)
        {
            return false;
        }

        if (call.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal))
        {
            // usage 自己当调用：MoveNext(enumerator)。两个整数常量则是 MethodInfo* 槽，不是调用；
            // 共享泛型里 `(method->rgctx_data, 40)` 也是槽地址，不是"对 rgctx 表调 b__0"。
            return !IsUsageSlotLoad(call.Arguments)
                && !IsRgctxSlotLoad(call.Arguments, assignments)
                && call.Arguments.Length > 0
                && !IsMethodInfoOnlyArguments(call.Arguments, assignments)
                && (TryBind(
                        call.Name,
                        call.Arguments,
                        assignments,
                        resolver,
                        abi,
                        call.Evidence,
                        out planned)
                    || TryFallbackNamedCall(call.Name, call.Arguments, assignments, out planned, resolver));
        }

        // get_generic_virtual_method_internal 两实参是 MethodInfo，不是用户调用。
        if (IsGenericInvokeHelper(call.Name) && call.Arguments.Length < 4)
        {
            return false;
        }

        // Unity 6000.5–6000.6 受限调用两步协议：il2cpp_codegen_get_runtime_[static_]constrained_call_data + 间接调用。
        if (TryPlanConstrainedCallData(call, assignments, resolver, abi, lookup, argStores, out planned))
        {
            return true;
        }

        if (TryPlanInvoker(call, assignments, resolver, abi, lookup, argStores, out planned))
        {
            return true;
        }

        // 已经认出 blr 目标是 invoker_method：不要再按直接 ABI 把 void** args
        // 当成用户实参（否则 get_Item 会收成 list[argsPtr]）。
        if (call.Operation == RuntimeOperation.ConstrainedCall || IsInvokerProtocolCall(call, assignments, lookup))
        {
            return false;
        }

        // get_generic_virtual_method_internal 等运行时 helper 是派发前奏；但被链接器 ICF（Identical Code Folding）
        // 合并到其它托管符号地址上的未决直接调用（如 `call.Dispose(metadata.method:RuntimeHelpers::IsReferenceOrContainsReferences<T>)`）
        // 携带显式权威的 MethodInfo* 实参，应按传入的 MethodInfo* 精确还原真实泛型调用目标。
        if (!IsCandidateForAuthoritativeMethodInfoBinding(call))
        {
            return false;
        }

        // 从最右侧的 MethodInfo* 实参向左逐个尝试绑定：正常调用的隐藏 MethodInfo* 位于实参列表右侧；
        // 对于间接调用 call.indirect，最后一格（call.Arguments[^1]）是 blr 跳转目标（常为 load(methodInfo, virtualMethodPointer)），
        // 排在全部 SIMD 实参（v0..v7）之后；必须优先扫描真正的实参槽 0..^2，仅当实参槽均无 MethodInfo* 时才兜底检查末格跳转目标。
        var hasIndirectTarget = call.Name == "call.indirect" && call.Arguments.Length >= 2;
        var firstPassStart = hasIndirectTarget ? call.Arguments.Length - 2 : call.Arguments.Length - 1;
        for (var candidateIndex = firstPassStart; candidateIndex >= 0; candidateIndex--)
        {
            if (TryPlanCandidateIndex(candidateIndex, out planned))
            {
                return true;
            }
        }

        if (hasIndirectTarget && TryPlanCandidateIndex(call.Arguments.Length - 1, out planned))
        {
            return true;
        }

        return false;

        bool TryPlanCandidateIndex(int candidateIndex, out PlannedCall bound)
        {
            bound = default!;
            return TryFindMethodInfoAt(
                    call.Arguments,
                    candidateIndex,
                    assignments,
                    resolver as IVirtualDispatchResolver,
                    lookup,
                    out var usageName,
                    out var methodTypeArgument,
                    out var dispatch,
                    out var exactMethod)
                && TryPlanAtMethodIndex(
                    call,
                    candidateIndex,
                    usageName,
                    methodTypeArgument,
                    dispatch,
                    exactMethod,
                    assignments,
                    resolver,
                    abi,
                    lookup,
                    out bound);
        }
    }

    /// <summary>
    /// 当链接器 ICF（Identical Code Folding）将 0 参静态泛型方法（如 <c>RuntimeHelpers.IsReferenceOrContainsReferences&lt;T&gt;(MethodInfo*)</c>）
    /// 与某个单参实例方法（如 <c>Enumerator.Dispose(this)</c>）折叠到同一机器码地址时，直接调用降级会误把 <c>x0 = MethodInfo*</c>
    /// 放进 <see cref="SemanticExpression.Call.Receiver"/>（或生成 <c>Method == null</c> 的未绑定 <c>Call</c>）。
    /// 一旦检测到 <c>Receiver</c> 实际是显式 <c>metadata.method:</c> / <c>rgctx.method:</c> 令牌，立即还原为待绑定调用交由权威 <c>MethodInfo*</c> 求解。
    /// </summary>
    private static SemanticExpression.RuntimeIntrinsic? TrySynthesizeIcfCollidedIntrinsic(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is not SemanticExpression.Call { Dispatch: CallDispatch.Direct } call)
        {
            return null;
        }

        static bool IsExplicitMethodInfoToken(SemanticExpression candidate, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var cur = candidate;
            var seen = new HashSet<int>();
            while (cur is SemanticExpression.Local loc && seen.Add(loc.Id) && defs.TryGetValue(loc.Id, out var next))
            {
                cur = next;
            }

            while (cur is SemanticExpression.Unary { Operator: "cast" or "bitcast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend", Operand: var inner })
            {
                cur = inner;
                while (cur is SemanticExpression.Local loc2 && seen.Add(loc2.Id) && defs.TryGetValue(loc2.Id, out var next2))
                {
                    cur = next2;
                }
            }

            return cur is SemanticExpression.RuntimeIntrinsic { Name: var n }
                && (n.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                    || n.StartsWith("rgctx.method:", StringComparison.Ordinal));
        }

        if (call.Receiver is { } recv
            && IsExplicitMethodInfoToken(recv, assignments)
            && call.Method?.DeclaringType.Name is not ("MethodInfo" or "MethodBase" or "RuntimeMethodHandle"))
        {
            ImmutableArray<SemanticExpression> rawArgs = [recv, .. call.Arguments];
            return new SemanticExpression.RuntimeIntrinsic("call.unknown", rawArgs, call.Type, call.Evidence);
        }

        if (call.Method is null)
        {
            var rawArgs = call.Receiver is { } r ? [r, .. call.Arguments] : call.Arguments;
            if (rawArgs.Any(arg => IsExplicitMethodInfoToken(arg, assignments)))
            {
                return new SemanticExpression.RuntimeIntrinsic("call.unknown", rawArgs, call.Type, call.Evidence);
            }
        }

        return null;
    }

    private static bool IsCandidateForAuthoritativeMethodInfoBinding(SemanticExpression.RuntimeIntrinsic call)
    {
        if (call.Name is "call.unknown" or "call.indirect")
        {
            return true;
        }

        if (call.Operation is not null || !call.Name.StartsWith("call.", StringComparison.Ordinal))
        {
            return false;
        }

        var callee = call.Name.AsSpan(5);
        if (callee.IsEmpty
            || callee.StartsWith("il2cpp", StringComparison.OrdinalIgnoreCase)
            || callee.StartsWith("__cxa", StringComparison.Ordinal)
            || callee.StartsWith("_Unwind", StringComparison.Ordinal)
            || callee.StartsWith("outlined.", StringComparison.Ordinal)
            || callee is "memset" or "memcpy" or "memmove" or "modf" or "modff" or "fmod" or "fmodf" or "sincos" or "sincosf")
        {
            return false;
        }

        return true;
    }

    private bool TryPlanAtMethodIndex(
        SemanticExpression.RuntimeIntrinsic call,
        int methodIndex,
        string usageName,
        TypeKey? methodTypeArgument,
        CallDispatch dispatch,
        DispatchMethodInfo? exactMethod,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        out PlannedCall planned)
    {
        planned = default!;
        // 按 (接口, 槽) 解出的方法定死了是哪个重载：只用它绑（同 vtable / 接口槽 invoker 那两条路的 pinned）。
        IReadOnlyList<DispatchMethodInfo>? exactCandidates = exactMethod is { } exactInfo ? [exactInfo] : null;
        var hidden = call.Arguments[..methodIndex];
        // new Action() 之后的那次调用是委托构造，MethodInfo 指向订阅目标
        // （OnNextDayArrived / b__0），不是 Action 上的实例方法。这里折成
        // x0.OnNextDayArrived(this) 会把全库事件订阅和 lambda 写错。
        if (hidden.Length >= 1 && IsFreshDelegateAllocation(hidden[0], assignments))
        {
            return false;
        }

        if (usageName.Contains("b__", StringComparison.Ordinal)
            && exactCandidates is null
            && (resolver is null || resolver.ResolveNamedMethods(usageName).Count == 0))
        {
            return false;
        }

        // AAPCS64：MethodInfo* 在 GPR，float 在 SIMD，未知调用按「先 GPR 后向量」
        // 列实参，隐藏槽会夹在用户实参中间。先按拼好的用户实参绑，绑不上再退回
        // MethodInfo 之前那一段（旧形状）。
        // 间接调用的最后一格是跳转目标（降层把它留在实参表末尾），不是实参。留着的话，返回大结构体的接口调用里它成了「多出来的那一格指针」，
        // 被当成 sret 缓冲、压过降层记下的 x8：结果接不回那段帧（g1 DigHandler.HandleToolHide 的 `GetHiddenTransformData()`）。
        var passed = call.Name == "call.indirect" && methodIndex < call.Arguments.Length - 1
            ? call.Arguments[..^1]
            : call.Arguments;
        var alignedRegisters = !call.ArgumentRegisters.IsDefault && call.ArgumentRegisters.Length == call.Arguments.Length
            ? (passed.Length < call.ArgumentRegisters.Length ? call.ArgumentRegisters[..passed.Length] : call.ArgumentRegisters)
            : default;
        var spliced = UserArguments(passed, alignedRegisters, methodIndex, assignments, out var gprCount);
        if (IsGenericInvokePrelude(spliced, assignments))
        {
            return false;
        }

        // 隐藏 MethodInfo 指的是构造（完全共享里在栈块上构造 `new UniTask<(T1, T2)>(promise, 0)`、对刚分配的对象调构造）：usage 的 token 已经钉死
        // 是哪一个构造，绑成对第一个实参（this）的 .ctor 调用，后面按值的槽 / 分配折叠再收成 `new T(args)`。
        var constructor = usageName.Contains("::.ctor", StringComparison.Ordinal);
        var staticOnly = call.Evidence.Items.Any(item => item.RuleId == "methodinfo.static_only");
        var usageInstance = UsageInstanceOf(call.Arguments, usageName, assignments);
        var hiddenRegisters = !alignedRegisters.IsDefault && hidden.Length <= alignedRegisters.Length
            ? alignedRegisters[..hidden.Length]
            : default;
        var hiddenGprCount = CountLeadingGprs(hidden, hiddenRegisters, assignments);
        var deadThisOmitted = false;
        if (!TryBind(usageName, spliced, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, staticOnly: staticOnly, allowConstructors: constructor, usageInstance: usageInstance, pinned: exactCandidates, gprCount: gprCount)
            && (spliced.Length == hidden.Length
                || !TryBind(usageName, hidden, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, staticOnly: staticOnly, allowConstructors: constructor, usageInstance: usageInstance, pinned: exactCandidates, gprCount: hiddenGprCount)))
        {
            // 被调方（例如 Unity 6000.3/6000.4 FGS 的 Async*MethodBuilder::Start<TStateMachine>(ref TStateMachine)
            // 或任意不触碰 this 字段的实例方法）的机器码不读 x0，ElfEntryRegisterUse 已将死 x0 从调用实参表移除，
            // 实参从 x1 开始（ArgumentRegisters 不含 "x0" 且首寄存器为 "x1"）。
            // 此时仅以 instanceOnly: true 补一个占位 default 接收者并标明 ReceiverRead = false 绑定该实例方法。
            var missingX0 = !staticOnly
                && !call.ArgumentRegisters.IsDefault
                && call.ArgumentRegisters.Length == call.Arguments.Length
                && call.ArgumentRegisters.Length > 0
                && !call.ArgumentRegisters.Contains("x0")
                && string.Equals(call.ArgumentRegisters[0], "x1", StringComparison.Ordinal);
            if (!missingX0)
            {
                return false;
            }

            var placeholder = new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.Unknown(call.Evidence), call.Evidence);
            var withDeadThis = spliced.Insert(0, placeholder);
            if (!TryBind(usageName, withDeadThis, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: true, allowConstructors: constructor, usageInstance: usageInstance, pinned: exactCandidates, gprCount: gprCount + 1))
            {
                return false;
            }

            deadThisOmitted = true;
            var ownerType = planned.Method.DeclaringType;
            var isVal = (lookup as IInstanceFieldLookup)?.IsValueType(ownerType, t_declaring) == true;
            var recvType = isVal
                ? (TypeConstraint)new TypeConstraint.ManagedValue(ownerType, call.Evidence)
                : new TypeConstraint.ManagedReference(ownerType, call.Evidence);
            planned = planned with
            {
                Receiver = new SemanticExpression.RuntimeIntrinsic("Default", [], recvType, call.Evidence),
                ReceiverRead = false
            };
        }

        planned = planned with { Dispatch = dispatch, ReceiverRead = deadThisOmitted ? false : planned.ReceiverRead };
        planned = methodTypeArgument is { } argument
            ? AttachHiddenInstantiation(planned, argument)
            : planned;
        return true;
    }

    /// <summary>
    /// 泛型方法实例（含任意泛型元数 GenericArity &gt;= 1 与泛型声明类型）经隐藏 <c>MethodInfo*</c> 调用时，
    /// 按 <paramref name="usageInstance"/> / <paramref name="methodTypeArguments"/> 对形参与返回类型作完整递归闭合代换
    /// （支持顶层 <c>T</c>、<c>ref T</c>、<c>T*</c>、<c>T[]</c>、<c>List&lt;T&gt;</c>、<c>UniTask&lt;T&gt;</c>、<c>ValueTuple&lt;...&gt;</c>），
    /// 优先查元数据精确代换，缺失时按开放位置递归闭合，确保 AAPCS64 寄存器分配与返回值类型准确。
    /// </summary>
    private static DispatchMethodInfo Instantiate(
        DispatchMethodInfo candidate,
        TypeKey? singleArgument,
        IInstanceFieldLookup? fields,
        MethodKey? usageInstance = null)
    {
        var methodArgs = usageInstance is { } u1 && !u1.GenericArguments.IsDefaultOrEmpty
            && u1.GenericArguments.Length == candidate.Method.GenericArity
                ? u1.GenericArguments
                : singleArgument is { } single && candidate.Method.GenericArity == 1
                    ? [single]
                    : ImmutableArray<TypeKey>.Empty;
        var declaringType = usageInstance is { } u2 && u2.DeclaringType.IsConstructed
            && TypeKey.SameDefinition(u2.DeclaringType, candidate.Method.DeclaringType)
                ? u2.DeclaringType
                : candidate.Method.DeclaringType;
        if (methodArgs.IsDefaultOrEmpty && !declaringType.IsConstructed)
        {
            return candidate;
        }

        // 仅当全部类型实参都是具体闭合类型（不含开放类型参数 T/T1 或 FGS 占位）时，才在 MethodInfoCallFolding 阶段提前闭合签名；
        // 含开放 T/T1 的 UsageInstance（如 FGS 方法体内的 StateTuple.Create<WhenAllPromise<T, T1>, Awaiter<T>>）保持原签名，
        // 留待 FullySharedValueFolding 与 GenericReceiverSignatureTyping.WithUsageInstance 处理。
        static bool ContainsOpenOrFgs(TypeKey key) =>
            IsOpenParameter(key)
            || FullySharedGenericAbi.IsFullySharedGenericType(key)
            || key.Arguments.Any(ContainsOpenOrFgs);

        if (methodArgs.Any(ContainsOpenOrFgs)
            || declaringType.Arguments.Any(ContainsOpenOrFgs))
        {
            return candidate;
        }

        var closedMethod = candidate.Method with
        {
            DeclaringType = declaringType,
            GenericArguments = methodArgs.IsDefaultOrEmpty ? candidate.Method.GenericArguments : methodArgs
        };
        var metadataLookup = fields as IMethodReturnTypeLookup;
        var metadataParams = metadataLookup?.MethodParameterTypes(closedMethod)
            ?? metadataLookup?.MethodParameterTypesInScope(closedMethod);
        var metadataReturn = metadataLookup?.MethodReturnType(closedMethod)
            ?? metadataLookup?.MethodReturnTypeInScope(closedMethod);

        TypeKey? SubstituteOpenName(TypeKey open)
        {
            if (!IsOpenParameter(open))
            {
                return null;
            }

            // 声明类型非泛型时，T / T0 / T1... 按位置对应 methodArgs；声明类型是泛型时，TM / TM0 / TM1... 对应 methodArgs，T / T0 / T1... 对应 declaringType.Arguments。
            var name = open.Name;
            if (!candidate.Method.GenericArguments.IsDefaultOrEmpty)
            {
                for (var idx = 0; idx < candidate.Method.GenericArguments.Length && idx < methodArgs.Length; idx++)
                {
                    if (string.Equals(candidate.Method.GenericArguments[idx].Name, name, StringComparison.Ordinal))
                    {
                        return methodArgs[idx];
                    }
                }
            }

            if (declaringType.IsConstructed && !candidate.Method.DeclaringType.Arguments.IsDefaultOrEmpty)
            {
                for (var idx = 0; idx < candidate.Method.DeclaringType.Arguments.Length && idx < declaringType.Arguments.Length; idx++)
                {
                    if (string.Equals(candidate.Method.DeclaringType.Arguments[idx].Name, name, StringComparison.Ordinal))
                    {
                        return declaringType.Arguments[idx];
                    }
                }
            }

            if (declaringType.IsConstructed)
            {
                if (name.StartsWith("TM", StringComparison.Ordinal))
                {
                    var idx = name.Length == 2 ? 0 : int.TryParse(name[2..], out var p) ? p : -1;
                    return idx >= 0 && idx < methodArgs.Length ? methodArgs[idx] : null;
                }

                if (name == "T" || (methodArgs.IsDefaultOrEmpty && declaringType.Arguments.Length == 1 && IsOpenParameter(open)))
                {
                    return declaringType.Arguments.Length > 0 ? declaringType.Arguments[0] : null;
                }

                if (name.StartsWith('T') && int.TryParse(name[1..], out var classPos))
                {
                    // 元数据常见 0-based (T1 -> index 1) 或 1-based (T1 -> index 0, T2 -> index 1)
                    if (classPos >= 0 && classPos < declaringType.Arguments.Length)
                    {
                        return declaringType.Arguments[classPos];
                    }

                    if (classPos >= 1 && classPos - 1 < declaringType.Arguments.Length)
                    {
                        return declaringType.Arguments[classPos - 1];
                    }
                }

                return null;
            }

            if (methodArgs.Length == 1)
            {
                return methodArgs[0];
            }

            if (name == "T")
            {
                return methodArgs.Length > 0 ? methodArgs[0] : null;
            }

            if (name.StartsWith('T') && int.TryParse(name[1..], out var mPos))
            {
                if (mPos >= 0 && mPos < methodArgs.Length)
                {
                    return methodArgs[mPos];
                }

                if (mPos >= 1 && mPos - 1 < methodArgs.Length)
                {
                    return methodArgs[mPos - 1];
                }
            }

            return null;
        }

        TypeKey CloseKey(TypeKey key, int depth)
        {
            if (depth > 8)
            {
                return key;
            }

            if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
            {
                var suffix = ManagedArrayType.RankSuffix(rank);
                var elemKey = key with { Name = key.Name[..^suffix.Length] };
                var closedElem = CloseKey(elemKey, depth + 1);
                return closedElem.Equals(elemKey) ? key : closedElem with { Name = closedElem.Name + suffix };
            }

            if (SubstituteOpenName(key) is { } replaced)
            {
                return replaced;
            }

            if (key.Arguments.IsDefaultOrEmpty)
            {
                return key;
            }

            var changed = false;
            var newArgs = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
            foreach (var arg in key.Arguments)
            {
                var closedArg = CloseKey(arg, depth + 1);
                changed |= !closedArg.Equals(arg);
                newArgs.Add(closedArg);
            }

            return changed ? key with { GenericArguments = newArgs.MoveToImmutable() } : key;
        }

        TypeConstraint Close(TypeConstraint type)
        {
            switch (type)
            {
                case TypeConstraint.ManagedReference { Type: { } open } when IsOpenParameter(open):
                    if (SubstituteOpenName(open) is { } directKey)
                    {
                        return fields?.IsValueType(directKey) == true
                            ? ManagedArrayType.ValueConstraintOf(directKey, type.Evidence)
                            : new TypeConstraint.ManagedReference(directKey, type.Evidence);
                    }

                    return type;

                case TypeConstraint.ManagedReference { Type: { } refKey }:
                {
                    var closedRef = CloseKey(refKey, 0);
                    if (fields?.IsValueType(closedRef) == true)
                    {
                        return ManagedArrayType.ValueConstraintOf(closedRef, type.Evidence);
                    }

                    return closedRef.Equals(refKey) ? type : new TypeConstraint.ManagedReference(closedRef, type.Evidence);
                }

                case TypeConstraint.ManagedValue { Type: var valKey }:
                {
                    var closedVal = CloseKey(valKey, 0);
                    return closedVal.Equals(valKey) ? type : ManagedArrayType.ValueConstraintOf(closedVal, type.Evidence);
                }

                case TypeConstraint.ManagedByRef { Type: { } byRefKey } byRef:
                {
                    var closedByRef = CloseKey(byRefKey, 0);
                    return closedByRef.Equals(byRefKey) ? type : byRef with { Type = closedByRef };
                }

                case TypeConstraint.NativePointer { Pointee: { } ptrElem } ptr:
                {
                    var closedPtr = Close(ptrElem);
                    return ReferenceEquals(closedPtr, ptrElem) ? type : ptr with { Pointee = closedPtr };
                }

                default:
                    return type;
            }
        }

        ImmutableArray<TypeConstraint> parameters;
        if (candidate.ParameterTypes.IsDefaultOrEmpty)
        {
            parameters = candidate.ParameterTypes;
        }
        else
        {
            var builder = ImmutableArray.CreateBuilder<TypeConstraint>(candidate.ParameterTypes.Length);
            for (var index = 0; index < candidate.ParameterTypes.Length; index++)
            {
                var declared = candidate.ParameterTypes[index];
                if (metadataParams is { IsDefault: false } closed
                    && closed.Length == candidate.ParameterTypes.Length
                    && SharedGenericUseFolding.MayHoldSharedArgument(declared)
                    && !SharedGenericUseFolding.MayHoldSharedArgument(closed[index]))
                {
                    builder.Add(closed[index]);
                }
                else
                {
                    builder.Add(Close(declared));
                }
            }

            parameters = builder.MoveToImmutable();
        }

        var returnType = candidate.ReturnType is { } returned
            ? metadataReturn is not null
                && SharedGenericUseFolding.MayHoldSharedArgument(returned)
                && !SharedGenericUseFolding.MayHoldSharedArgument(metadataReturn)
                    ? metadataReturn
                    : Close(returned)
            : null;

        return candidate with
        {
            Method = closedMethod,
            ParameterTypes = parameters,
            ReturnType = returnType
        };
    }

    private static bool IsOpenParameter(TypeKey key) =>
        key.Assembly.Length == 0
        && key.Namespace.Length == 0
        && key.Arguments.IsDefaultOrEmpty
        && key.Name.Length > 0
        && !key.Name.Contains('.', StringComparison.Ordinal)
        && !string.Equals(key.Name, "__Il2CppFullySharedGenericType", StringComparison.Ordinal);

    private static PlannedCall AttachHiddenInstantiation(PlannedCall planned, TypeKey argument) =>
        planned with
        {
            Method = planned.Method with { GenericArguments = [argument] }
        };

    internal static SemanticExpression.Call WithMethodTypeArgument(
        SemanticExpression.Call call,
        TypeKey argument,
        TypeConstraint? knownReturn = null) =>
        WithMethodTypeArguments(call, [argument], knownReturn);

    internal static SemanticExpression.Call WithMethodTypeArguments(
        SemanticExpression.Call call,
        ImmutableArray<TypeKey> arguments,
        TypeConstraint? knownReturn = null)
    {
        if (call.Method is not { } method
            || arguments.IsDefaultOrEmpty
            || (method.GenericArity > 0 && arguments.Length != method.GenericArity)
            || arguments.Any(arg => SharedGenericUseFolding.ConcreteWitness(arg) is null))
        {
            return call;
        }

        var stem = SharedGenericUseFolding.StripSharedSuffix(method.Name);
        var evidence = call.Evidence;
        var display = SharedGenericUseFolding.StripSharedSuffix(call.DisplayName);
        var instantiated = method with
        {
            Name = stem,
            GenericArguments = arguments
        };
        if (knownReturn is not null)
        {
            // 还没定型的引用（C++ 签名里的 `Il2CppObject*` 或 FGS 占位）定成这个具体类型；
            // 值类型返回若经共享返回缓冲交回（StructureReturn != null），也直接定成具体值类型！
            var adoptKnown = IsOpenReturn(call.Type)
                && (knownReturn is TypeConstraint.ManagedReference || call.StructureReturn is not null);
            return call with
            {
                Method = instantiated,
                DisplayName = display,
                Type = adoptKnown ? knownReturn : call.Type
            };
        }

        if (arguments.Length != 1)
        {
            return call with { Method = instantiated, DisplayName = display };
        }

        var argument = arguments[0];
        var reference = new TypeConstraint.ManagedReference(argument, evidence);
        TypeConstraint type = call.Type;
        if ((SharedGenericUseFolding.IsArrayReturningQuery(display)
                || SharedGenericUseFolding.IsArrayReturningQuery(stem))
            && ManagedArrayType.TryCreate(reference, out var array))
        {
            type = new TypeConstraint.ManagedReference(array, evidence);
        }
        else if (SharedGenericUseFolding.IsSequenceReturningQuery(display)
            || SharedGenericUseFolding.IsSequenceReturningQuery(stem))
        {
            type = new TypeConstraint.ManagedReference(
                SharedGenericUseFolding.EnumerableOf(argument),
                evidence);
        }
        else if (SharedGenericUseFolding.TryCloseContainer(
            call.Type,
            argument,
            evidence) is { } closed)
        {
            // GetRecords<T> 的声明返回是裸 List`1 / List<object>，T 是方法 inst。
            type = closed;
        }
        else if (IsOpenReturn(call.Type))
        {
            type = reference;
        }

        return call with { Method = instantiated, DisplayName = display, Type = type };
    }

    /// <summary>
    /// 跳过 MethodInfo 槽、其它 metadata 用法，以及夹在后面的占位寄存器。
    /// 后面的 float/对象是真用户实参，必须留下。
    /// </summary>
    private ImmutableArray<SemanticExpression> UserArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<string> argumentRegisters,
        int methodIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int gprCount)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        gprCount = 0;
        var seenSimd = false;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index == methodIndex
                || IsCompilerHiddenMethodInfo(arguments[index], assignments)
                || IsMetadataUsage(arguments[index])
                || TryMetadataMethod(arguments[index], assignments, out _, out _))
            {
                continue;
            }

            var reg = !argumentRegisters.IsDefault && index < argumentRegisters.Length
                ? argumentRegisters[index]
                : null;
            var isSimd = IsVectorArgument(arguments[index], reg, assignments);
            if ((index > methodIndex || isSimd) && IsPlaceholderArgument(arguments[index], assignments))
            {
                continue;
            }

            if (isSimd)
            {
                seenSimd = true;
            }
            else if (!seenSimd && (!argumentRegisters.IsDefault || index < methodIndex))
            {
                gprCount++;
            }

            builder.Add(arguments[index]);
        }

        return builder.ToImmutable();
    }

    private static int CountLeadingGprs(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<string> argumentRegisters,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var count = 0;
        for (var i = 0; i < arguments.Length; i++)
        {
            var reg = !argumentRegisters.IsDefault && i < argumentRegisters.Length ? argumentRegisters[i] : null;
            if (IsVectorArgument(arguments[i], reg, assignments))
            {
                break;
            }

            count++;
        }

        return count;
    }

    private static bool IsPlaceholderArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.Unknown;
    }

    /// <summary>约束调用项解出的方法：在证据里记一笔，调用折叠据此按约束调用协议认（§4.4 #7 relocated）。</summary>
    internal const string ConstrainedCallRule = "rgctx.constrained";

    internal static EvidenceSet ConstrainedEvidence(EvidenceSet evidence) =>
        evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, ConstrainedCallRule, "IL2CPP_RGCTX_DATA_CONSTRAINED"));

    /// <summary>方法实参来自约束调用 RGCTX 项（证据里有 <see cref="ConstrainedCallRule"/>）。</summary>
    private static bool IsConstrainedMethod(
        SemanticExpression method,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(method, assignments) is SemanticExpression.RuntimeIntrinsic { Evidence.Items: var items }
        && !items.IsDefaultOrEmpty
        && items.Any(item => item.RuleId == ConstrainedCallRule);

    /// <summary>约束调用的接收者类型：第一格是被约束的类型（rgctx 解出的 <c>metadata.type</c>），值就是那颗 T。说不清时不定型。</summary>
    private static TypeConstraint ConstrainedReceiverType(
        SemanticExpression type,
        ArgArrayStores argStores,
        EvidenceSet evidence) =>
        argStores.TypeHandles.Resolve(type) is { } key
            ? new TypeConstraint.ManagedValue(key, evidence)
            : new TypeConstraint.Unknown(evidence);

    /// <summary>
    /// 这次调用的 <c>MethodInfo*</c> 是哪枚 usage 说的实例（<see cref="SemanticExpression.RuntimeIntrinsic.UsageMethod"/>）。认出 MethodInfo 的那一格
    /// 不一定就是 usage 自己：经 RGCTX 的调用跳的是从它上面读出来的方法指针（<c>ldr x23, [x8]; blr x23</c>），usage 另作隐藏实参传进去——
    /// 实参里名字对得上的 usage（或对它的零位移读）都算；说法不一致就不认。
    /// </summary>
    private static MethodKey? UsageInstanceOf(
        ImmutableArray<SemanticExpression> arguments,
        string usageName,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        MethodKey? found = null;
        foreach (var argument in arguments)
        {
            var value = Unwrap(argument, assignments);
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var pointer] })
            {
                value = Unwrap(pointer, assignments);
            }

            // 泛型虚派发（il2cpp GenericVirtualFuncInvoker）：blr 收的 MethodInfo* 是 GetGenericVirtualMethod(槽里的方法, M) 查出来的，
            // usage M 是那次查找的第二个实参。不顺过去，usage 说的方法实例就丢了，返回类型里留着被调方的 T、类型实参写不出来
            // （Newtonsoft `ReflectionDelegateFactory.CreateMethodCall<object>(method)` 成了 `CallUnknown<MethodCall<T, object>>`）。
            if (value is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var looked, ..] } lookup
                && IsGenericVirtualLookup(lookup, assignments))
            {
                value = Unwrap(looked, assignments);
            }

            if (value is not SemanticExpression.RuntimeIntrinsic { UsageMethod: { } usage } intrinsic || intrinsic.Name != usageName)
            {
                continue;
            }

            if (found is { } known && !known.Equals(usage))
            {
                return null;
            }

            found = usage;
        }

        return found;
    }

    private bool TryBind(
        string usageName,
        ImmutableArray<SemanticExpression> prefix,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        out PlannedCall planned,
        TypeKey? methodTypeArgument = null,
        IInstanceFieldLookup? fields = null,
        bool instanceOnly = false,
        bool staticOnly = false,
        bool allowConstructors = false,
        MethodKey? usageInstance = null,
        IReadOnlyList<DispatchMethodInfo>? pinned = null,
        int gprCount = -1)
    {
        planned = default!;
        prefix = WithoutCompilerLeftoverArguments(prefix, assignments);
        var adjustedGprCount = gprCount >= 0 ? Math.Min(gprCount, prefix.Length) : -1;
        // 方法已经定死（按 vtable 槽认出来的）时只用它，不按名字查重载。
        var candidates = pinned
            ?? resolver?.ResolveNamedMethods(usageName)
            ?? Array.Empty<DispatchMethodInfo>();
        // usage 的 MethodSpec 已经给出精确方法定义 token（0x06xxxxxx）时，同名重载里直接锁定它，
        // 绝不让其它无关重载（如 16 个非泛型 DOTween.To 抢走 5 参泛型 DOTween.To<T1, T2, TPlugOptions>）参与竞争。
        if (pinned is null
            && candidates.Count > 1
            && usageInstance is { Token: { } specToken and not 0 }
            && candidates.Where(candidate => candidate.Method.Token == specToken).ToList() is { Count: > 0 } byToken)
        {
            candidates = byToken;
        }
        if (allowConstructors && Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1")
        {
            Console.Error.WriteLine($"[invoker]   {usageName} 候选 {candidates.Count} 个：{string.Join(" | ", candidates.Select(candidate => $"{candidate.Method} static={candidate.IsStatic} 形参 {candidate.ParameterTypes.Length}"))}");
        }

        if (candidates.Count == 0)
        {
            return TryFallbackNamedCall(usageName, prefix, assignments, out planned, resolver);
        }

        // 指向对象内部的偏移指针（`ptr.add(this, 40)` 即 `&this->core`，降层把基址类型贴在了结果上）
        // 不是外层对象本身，而是其值类型字段的地址，绝不能按外层对象的 ManagedReference 判成接收者失配。
        static bool IsInteriorFieldPointer(SemanticExpression? expression, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            if (expression is null)
            {
                return false;
            }

            var current = Unwrap(expression, defs);
            return current switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback, Arguments: [_, var offset] } =>
                    !(SemanticConstants.TryInt64(offset, out var zero) && zero == 0),
                SemanticExpression.Binary { Operator: "+" or "add", Right: var right } =>
                    !(SemanticConstants.TryInt64(right, out var zero) && zero == 0),
                _ => false
            };
        }

        // 实例重载的接收者当不了它的声明类型（元数据的超类型闭包说不行）：这个重载对不上。
        // usage 名不带 token 时同名重载都是候选：一个实参的 `Type.GetType(name)` 也对得上实例的 `Type.GetType()`（把 name 当接收者），
        // 可 name 是 string，不是 Type（il2cpp_codegen_get_type 的 getTypeMethod）。
        bool ReceiverMismatch(PlannedCall call)
        {
            if (IsInteriorFieldPointer(call.Receiver, assignments))
            {
                return false;
            }

            // 局部自己的标注常还是 Unknown（定义是还没定型的字段读）：沿定义找第一个说得出引用类型的。
            var receiver = call.Receiver;
            for (var depth = 0; depth < 8 && receiver is SemanticExpression.Local { Type: not TypeConstraint.ManagedReference, Id: var id } && assignments.TryGetValue(id, out var definition); depth++)
            {
                receiver = definition;
            }

            // 允许向上/向下转型（例如 `if (serializer is Serializer<T>) ((Serializer<T>)serializer).ReadValue(...)`
            // 中接收者静态类型为基类 Serializer、方法声明在派生类 Serializer<T> 上）；仅当两类型互不兼容（如 string 与 System.Type）时判定为失配。
            return receiver is { Type: TypeConstraint.ManagedReference { Type: { } receiverType } }
                && fields?.IsAssignableTo(receiverType, call.Method.DeclaringType) == false
                && fields.IsAssignableTo(call.Method.DeclaringType, receiverType) != true;
        }

        var effectiveMethodTypeArgument = methodTypeArgument;
        if (effectiveMethodTypeArgument is null
            && usageInstance is { GenericArguments.IsDefaultOrEmpty: false, GenericArguments: [var singleSpecArg] }
            && !IsOpenParameter(singleSpecArg)
            && !string.Equals(singleSpecArg.Name, "__Il2CppFullySharedGenericType", StringComparison.Ordinal))
        {
            effectiveMethodTypeArgument = singleSpecArg;
        }

        PlannedCall? exact = null;
        PlannedCall? residue = null;
        var residueConsumed = -1;
        var residueAmbiguous = false;
        foreach (var candidate in candidates)
        {
            if (candidate.Name is ".cctor"
                || candidate.Name is ".ctor" && !allowConstructors
                || instanceOnly && candidate.IsStatic == true
                || staticOnly && candidate.IsStatic == false)
            {
                continue;
            }

            var instantiated = Instantiate(candidate, effectiveMethodTypeArgument, fields, usageInstance);
            if (!TryMatch(instantiated, prefix, assignments, abi, evidence, out var next, out var unused, adjustedGprCount, rawGprCount: gprCount, openCandidate: candidate)
                || ReceiverMismatch(next))
            {
                if (allowConstructors && Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1")
                {
                    Console.Error.WriteLine($"[invoker]   候选 {candidate.Method} static={candidate.IsStatic} 形参 {candidate.ParameterTypes.Length} 个 对不上 [{string.Join(", ", prefix.Select(SemanticDump.Expression))}]");
                }

                continue;
            }

            // usage 自己说的方法实例（MethodSpec）记在调用上：形参先照定义留着（见 Call.UsageInstance），值模型处理完再按它代换。
            next = usageInstance is { } spec && (spec.IsConstructed || spec.DeclaringType.IsConstructed) ? next with { UsageInstance = spec } : next;
            if (unused == 0)
            {
                if (exact is not null && !SameShape(exact, next))
                {
                    return false;
                }

                exact = next;
                continue;
            }

            var consumed = next.Arguments.Length;
            if (residue is null)
            {
                residue = next;
                residueConsumed = consumed;
                continue;
            }

            if (SameShape(residue, next))
            {
                continue;
            }

            if (consumed > residueConsumed)
            {
                residue = next;
                residueConsumed = consumed;
                residueAmbiguous = false;
                continue;
            }

            if (consumed == residueConsumed)
            {
                residueAmbiguous = true;
            }
        }

        if (exact is not null)
        {
            planned = exact;
            return true;
        }

        if (residue is null || residueAmbiguous)
        {
            return false;
        }

        planned = residue;
        return true;
    }

    private static bool TryCallTargetAddress(EvidenceSet evidence, out ulong address)
    {
        address = 0;
        foreach (var item in evidence.Items)
        {
            if (!string.Equals(item.RuleId, "call.target", StringComparison.Ordinal)
                || item.Confidence != EvidenceConfidence.Fact)
            {
                continue;
            }

            // Lowering stores the exact branch target in AddressStart and also
            // keeps a hexadecimal note for diagnostics.  Require both, when a
            // note is present, to agree; a malformed record is not evidence.
            if (item.AddressStart is not { } start || start == 0)
            {
                continue;
            }

            var note = item.Note?.Trim();
            if (!string.IsNullOrEmpty(note)
                && note.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                && ulong.TryParse(
                    note[2..],
                    NumberStyles.AllowHexSpecifier,
                    CultureInfo.InvariantCulture,
                    out var noted)
                && noted != start)
            {
                continue;
            }

            address = start;
            return true;
        }

        return false;
    }

    private static List<(DispatchMethodInfo Candidate, PlannedCall Planned)> NarrowSignatureMatches(
        SemanticExpression.RuntimeIntrinsic call,
        string? usageNameHint,
        List<(DispatchMethodInfo Candidate, PlannedCall Planned)> matches)
    {
        var current = matches;
        var before = current.Count;

        // A metadata usage carries the declaring type, method stem and (when the
        // reader preserved it) generic arity.  TryPlanBySignature already applies
        // the first two to the resolver result; repeat them here on the validated
        // matches so callers which supplied a MethodInfo through a load/rgctx
        // chain cannot accidentally re-expand the set.
        if (TryMethodUsageShape(usageNameHint, out var declaringType, out var methodStem, out var genericArity))
        {
            var identity = current
                .Where(match => SameDeclaringType(match.Candidate.Method.DeclaringType, declaringType)
                    && string.Equals(MethodStem(match.Candidate.Name), methodStem, StringComparison.Ordinal))
                .ToList();
            if (identity.Count > 0)
            {
                current = identity;
            }

            if (genericArity is { } arity)
            {
                var generic = current
                    .Where(match => match.Candidate.Method.GenericArity == arity)
                    .ToList();
                if (generic.Count > 0)
                {
                    current = generic;
                }
            }
        }

        // A shared generic entry materialized through method->rgctx_data is not
        // an ordinary non-generic overload.  The rgctx marker is evidence of a
        // generic method, not a new user argument; prefer metadata rows carrying
        // generic arity when such rows exist, but keep the original set if the
        // metadata reader did not retain that bit.
        if (ContainsRgctxEvidence(call))
        {
            var rgctx = current
                .Where(match => match.Candidate.Method.GenericArity > 0
                    || match.Candidate.Method.GenericArguments.Length > 0)
                .ToList();
            if (rgctx.Count > 0)
            {
                current = rgctx;
            }
        }

        // An explicit receiver type is a stronger fact than an erased ABI word.
        // Use it for virtual/interface operations only when metadata has at least
        // one exact declaration; interfaces and base classes may legitimately be
        // represented by a derived receiver, so an empty result never filters.
        if (call.Operation is RuntimeOperation.Virtual or RuntimeOperation.Interface
            && TryReceiverType(call, out var receiverType))
        {
            var receiver = current
                .Where(match => TypeKey.SameDefinition(match.Candidate.Method.DeclaringType, receiverType))
                .ToList();
            if (receiver.Count > 0)
            {
                current = receiver;
            }
        }

        // ABI expansion can add a receiver, zero padding and a hidden MethodInfo
        // operand.  ParameterCount is the managed count, so retain only candidates
        // which can explain the observed argument lane count.  TryMatch has already
        // validated exact slices; this pass mainly removes generic rows that match
        // only because all their witnesses were Unknown.
        var userArgumentCount = CountUserArguments(call.Arguments);
        if (userArgumentCount >= 0)
        {
            var arity = current
                .Where(match => match.Candidate.ParameterCount == userArgumentCount
                    || !call.Arguments.IsDefaultOrEmpty
                        && match.Candidate.ParameterCount == userArgumentCount - 1)
                .ToList();
            if (arity.Count > 0)
            {
                current = arity;
            }

            // TryMatch has already separated an instance receiver from static
            // arguments.  When that receiver carries a managed TypeKey, use it
            // even for erased call.unknown operations (not only explicit
            // Virtual/Interface operations).  Static calls and unresolved
            // receivers remain in the original set; an empty intersection is
            // never treated as proof.
            var typedInstances = current
                .Where(match => match.Planned.Receiver is { } receiver
                    && TryExpressionType(receiver, out var receiverType)
                    && TypeKey.SameDefinition(match.Candidate.Method.DeclaringType, receiverType))
                .ToList();
            if (typedInstances.Count > 0)
            {
                current = typedInstances;
            }
        }

        if (string.Equals(
                Environment.GetEnvironmentVariable("IL2CPP_TRACE_CALL_REDUCTION"),
                "1",
                StringComparison.Ordinal))
        {
            var sample = string.Join(
                " | ",
                current.Take(8).Select(match =>
                    $"{match.Candidate.Method.DeclaringType.FullName}::{match.Candidate.Name}/{match.Candidate.ParameterCount}"));
            Console.Error.WriteLine(
                $"[call-reduction] method={call.Name} before={before} after={current.Count} "
                + $"usage={(usageNameHint ?? "-")} args={userArgumentCount} "
                + $"ops={call.Operation?.ToString() ?? "-"} evidence={string.Join(",", call.Evidence.Items.Select(item => item.RuleId).Distinct(StringComparer.Ordinal).Take(8))} sample={sample}");
            if (string.Equals(
                    Environment.GetEnvironmentVariable("IL2CPP_TRACE_CALL_EVIDENCE"),
                    "1",
                    StringComparison.Ordinal))
            {
                Console.Error.WriteLine(
                    "[call-evidence] "
                    + string.Join(" || ", call.Evidence.Items.Select(item =>
                        $"{item.RuleId}:{item.Note}@{item.AddressStart:X}")));
            }
        }

        return current;
    }

    private static bool ContainsRgctxEvidence(SemanticExpression.RuntimeIntrinsic call)
    {
        if (call.Name.Contains("rgctx", StringComparison.OrdinalIgnoreCase)
            || call.Operation == RuntimeOperation.Rgctx)
        {
            return true;
        }

        foreach (var argument in call.Arguments)
        {
            if (argument is SemanticExpression.RuntimeIntrinsic intrinsic
                && (intrinsic.Name.Contains("rgctx", StringComparison.OrdinalIgnoreCase)
                    || intrinsic.Name is "rgctx.methodinfo" or "rgctx.load"))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryMethodUsageShape(
        string? usageName,
        out string declaringType,
        out string methodStem,
        out int? genericArity)
    {
        declaringType = "";
        methodStem = "";
        genericArity = null;
        if (string.IsNullOrWhiteSpace(usageName)
            || !FactDbVirtualDispatchResolver.TryParseUsageName(
                usageName,
                out _,
                out declaringType,
                out var methodName))
        {
            return false;
        }

        var separator = usageName.LastIndexOf("::", StringComparison.Ordinal);
        var rawMethod = separator >= 0 ? usageName[(separator + 2)..] : methodName;
        var tick = rawMethod.IndexOf('`');
        if (tick >= 0)
        {
            var end = tick + 1;
            while (end < rawMethod.Length && char.IsDigit(rawMethod[end]))
            {
                end++;
            }

            if (int.TryParse(rawMethod.AsSpan(tick + 1, end - tick - 1), out var parsed))
            {
                genericArity = parsed;
            }
        }

        methodStem = MethodStem(methodName);
        return methodStem.Length > 0;
    }
}
