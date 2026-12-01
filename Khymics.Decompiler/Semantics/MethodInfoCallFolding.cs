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
public sealed class MethodInfoCallFolding
{
    private MethodInfoCallFolding()
    {
    }

    private const string MetadataMethodPrefix = "metadata.method:";

    /// <summary>正在折的方法的声明类型（按接收者静态类型定 vtable 槽时，<c>this</c> 的类型从这里来）。</summary>
    private TypeKey t_declaring;

    /// <summary>这一遍里已规划的 invoker 调用读进实参的 args[] 格（帧基址局部, 位移）。</summary>
    private HashSet<(int Base, long Offset)>? t_consumedArgSlots;

    /// <summary>这一遍里 SIMD 寄存器局部的全部赋值（打包 HFA 实参时看首寄存器是不是只装了一条 lane）。</summary>
    private Dictionary<int, List<SemanticExpression>>? t_registerDefinitions;

    /// <summary>这一遍按 Invoker 协议收出的、结果是定宽标量的调用：结果写在 ret 指着的缓冲里，见 <see cref="InvokerResultStores"/>。</summary>
    private Dictionary<SemanticExpression.Call, int>? t_invokerResultWidths;

    /// <summary>MethodInfo 开头的代码指针：methodPointer、（2021 起）virtualMethodPointer、invoker_method，之后才是 name、klass 这些数据。</summary>
    private const long MethodInfoCodePointerEnd = 16;

    public static MethodInfoCallFoldingResult Apply(
        SemanticMethod method,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi = null,
        IStaticFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var run = new MethodInfoCallFolding
        {
            t_declaring = method.Method.DeclaringType,
            t_consumedArgSlots = [],
            t_invokerResultWidths = new Dictionary<SemanticExpression.Call, int>(ReferenceEqualityComparer.Instance),
            t_registerDefinitions = VirtualDispatchFolding.CollectRegisterDefinitions(method),
            t_exactMethod = null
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
        var assignments = AssignmentsForMethodInfo(method, dispatch, lookup);
        method = WithoutCallingMethodHints(method, assignments);
        var methodInfoLocals = CollectMethodInfoLocals(
            method,
            assignments,
            dispatch,
            lookup);
        var argStores = CollectArgArrayStores(method, assignments, lookup);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var nextLocal = -1;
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
                if (WithStackPassedTail(block, index, assignments) is var (extended, stores))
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
                        && (named.Receiver is null ? 0 : 1) + named.Arguments.Length >= IntegerArgumentRegisters + stores.Length - 1)
                    {
                        folded = attempted;
                        statements[index] = bound;
                        if (InvokerResultStores(bound, method, ref nextLocal) is { } boundStores)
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
                if (InvokerResultStores(next, method, ref nextLocal) is { } resultStores)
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
        if (nextLocal >= 0)
        {
            // 写回的缓冲地址此刻还是交给过调用的那颗局部（`x4 = sp - 12`）：帧上各趟按 (栈指针局部, 位移) 记格子，
            // 不落成同一种写法的话，同一格先前的写照样被当成唯一的值前递过去。
            current = FrameOperandCanonicalization.Apply(current).Method;
        }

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

    /// <summary>AAPCS64 的整型实参寄存器 x0–x7。</summary>
    private const int IntegerArgumentRegisters = 8;

    /// <summary>
    /// Invoker 协议的存根对非 void 方法做的就是 <c>*(R*)ret = method(obj, args…)</c>：结果正好写 sizeof(R) 个字节进 ret 指着的缓冲。
    /// R 是定宽的标量（bool、整数、浮点、具体的类引用）时把它写成这一次写（<c>t = M(…); store(t, ret)</c>，宽度按 R），
    /// 之后和源码里先算再存一样：帧恢复按这次写给那一格定型、按到达定义拆网，ret 缓冲借用的帧格先前装过别的局部也分得开
    /// （Mirror SyncList.set_Item：<c>comparer.Equals</c> 的 bool 写进先前给 get_Item 传 index 的那一格，挂在调用上的缓冲当不了定义，
    /// 那格之后的读接到了 index 上，输出成 <c>if (i != 0) return;</c>）。值类型与共享形的 T（大小随实参变）照旧挂在调用上，由帧恢复按缓冲认整颗。
    /// </summary>
    private SemanticStatement[]? InvokerResultStores(SemanticStatement statement, SemanticMethod method, ref int nextLocal)
    {
        if (statement is not SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: { } buffer } call }
            || t_invokerResultWidths?.TryGetValue(call, out var width) != true)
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
        return
        [
            new SemanticStatement.Assign(result, call with { StructureReturn = null }, evidence),
            new SemanticStatement.StoreIntrinsic("store.unknown", [result, buffer], evidence) { AccessWidth = width }
        ];
    }

    /// <summary>结果的字节数：只认大小不随类型实参变的标量（枚举按 metadata 的未装箱大小）；结构体、共享形（object / T）为 0，留给按缓冲认整颗的那几趟。</summary>
    private static int InvokerResultWidth(TypeConstraint type, IInstanceFieldLookup? fields) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && fields?.FindInstanceFieldByName(key, "value__") is not null
        && fields.UnboxedInstanceSize(key) is (1 or 2 or 4 or 8) and var enumSize
            ? enumSize
            : IndirectResultAbi.MayReturnIndirectly(type)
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
    private static (SemanticStatement Extended, ImmutableArray<int> Stores)? WithStackPassedTail(
        SemanticBlock block,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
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
            || call.Arguments.Length < IntegerArgumentRegisters + (call.Name == "call.indirect" ? 1 : 0)
            || call.Arguments.Take(IntegerArgumentRegisters).Any(argument => IsMethodInfoPointer(argument, assignments)))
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
        for (var offset = 0L; cells.TryGetValue(offset, out var cell); offset += Math.Max(cell.Width, 8))
        {
            tail.Add(cell.Value);
            if (!stores.Contains(cell.Index))
            {
                stores.Add(cell.Index);
            }

            if (IsMethodInfoPointer(cell.Value, assignments))
            {
                var extended = call with { Arguments = call.Arguments.InsertRange(IntegerArgumentRegisters, tail) };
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
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: 0 }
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

        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: null, Arguments: var arguments } call)
            {
                return expression;
            }

            for (var index = 1; index < arguments.Length; index++)
            {
                if (Usage(arguments[index]) is { } hint && IsSelf(hint) && Usage(arguments[index - 1]) is { } target && !IsSelf(target))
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

        bool IsFieldOfUsage(SemanticExpression value) =>
            Unwrap(value, assignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var owner, ..] }
            && Unwrap(owner, assignments) is SemanticExpression.RuntimeIntrinsic { Name: var ownerName }
            && ownerName == usage.Name;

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
        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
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
                IsFullySharedCallee = planned.IsFullySharedCallee,
                SharedGenericPointerParamMask = planned.SharedGenericPointerParamMask,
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
        ulong SharedGenericPointerParamMask = 0,
        bool? ReceiverRead = null);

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
        // 已经认出是运行时帮手的调用就是那个帮手。`Box(klass, x0)` 的 x0 是上一次调用的结果，顺着定义能看到那次调用的 MethodInfo，那不是这次调用的目标
        // （sanandreas WorldSystem：`x0 = range.get_Length(); Box(Int16, x0)` 曾收成 `Int16.get_Length()`）。
        if (call.Operation is RuntimeOperation.Box or RuntimeOperation.Unbox or RuntimeOperation.IsInst or RuntimeOperation.CastClass
            or RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.WriteBarrier)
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
                    || TryFallbackNamedCall(call.Name, call.Arguments, assignments, out planned));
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
        if (TryStripInvokerTarget(call, assignments, lookup, out _))
        {
            return false;
        }

        // get_generic_virtual_method_internal 等是派发前奏，用户调用是随后的 blr。
        if (call.Name is not ("call.unknown" or "call.indirect"))
        {
            return false;
        }

        // 从最右侧的 MethodInfo* 实参向左逐个尝试绑定：正常调用的隐藏 MethodInfo* 位于实参列表右侧；
        // 但 0 参/少参静态泛型调用（如 RuntimeHelpers.IsReferenceOrContainsReferences<T>()，仅用 x0 传 MethodInfo*）
        // 的右侧常残留前序循环/调用的旧 MethodInfo*（如 List.Enumerator.Dispose 留在 x1）。
        // 若最右侧的 MethodInfo* 无法绑定，继续向左尝试前序位置即可恢复真正的静态泛型调用。
        for (var candidateIndex = call.Arguments.Length - 1; candidateIndex >= 0; candidateIndex--)
        {
            if (!TryFindMethodInfoAt(
                call.Arguments,
                candidateIndex,
                assignments,
                resolver as IVirtualDispatchResolver,
                lookup,
                out var usageName,
                out var methodTypeArgument,
                out var dispatch,
                out var exactMethod))
            {
                continue;
            }

            if (TryPlanAtMethodIndex(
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
                out planned))
            {
                return true;
            }
        }

        return false;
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

        if (usageName.Contains("b__", StringComparison.Ordinal))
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
        var spliced = UserArguments(passed, methodIndex, assignments, out var gprCount);
        if (IsGenericInvokePrelude(spliced, assignments))
        {
            return false;
        }

        // 隐藏 MethodInfo 指的是构造（完全共享里在栈块上构造 `new UniTask<(T1, T2)>(promise, 0)`、对刚分配的对象调构造）：usage 的 token 已经钉死
        // 是哪一个构造，绑成对第一个实参（this）的 .ctor 调用，后面按值的槽 / 分配折叠再收成 `new T(args)`。
        var constructor = usageName.Contains("::.ctor", StringComparison.Ordinal);
        var staticOnly = call.Evidence.Items.Any(item => item.RuleId == "methodinfo.static_only");
        var usageInstance = UsageInstanceOf(call.Arguments, usageName, assignments);
        var deadThisOmitted = false;
        if (!TryBind(usageName, spliced, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, staticOnly: staticOnly, allowConstructors: constructor, usageInstance: usageInstance, pinned: exactCandidates, gprCount: gprCount)
            && (spliced.Length == hidden.Length
                || !TryBind(usageName, hidden, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, staticOnly: staticOnly, allowConstructors: constructor, usageInstance: usageInstance, pinned: exactCandidates)))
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
            if (declaringType.IsConstructed)
            {
                if (name.StartsWith("TM", StringComparison.Ordinal))
                {
                    var idx = name.Length == 2 ? 0 : int.TryParse(name[2..], out var p) ? p : -1;
                    return idx >= 0 && idx < methodArgs.Length ? methodArgs[idx] : null;
                }

                if (name == "T")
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
        int methodIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int gprCount)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        gprCount = 0;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index == methodIndex
                || IsCompilerHiddenMethodInfo(arguments[index], assignments)
                || IsMetadataUsage(arguments[index])
                || TryMetadataMethod(arguments[index], assignments, out _, out _))
            {
                continue;
            }

            if (index > methodIndex && IsPlaceholderArgument(arguments[index], assignments))
            {
                continue;
            }

            if (index < methodIndex)
            {
                gprCount++;
            }

            builder.Add(arguments[index]);
        }

        return builder.ToImmutable();
    }

    private static bool IsPlaceholderArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.Unknown;
    }

    /// <param name="methodTypeArgument">usage 的 method_inst 实参（见 <see cref="Instantiate"/>）。</param>
    /// <summary>方法实参来自约束调用 RGCTX 项（证据里有 <see cref="RgctxTypeFolding.ConstrainedCallRule"/>）。</summary>
    private static bool IsConstrainedMethod(
        SemanticExpression method,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(method, assignments) is SemanticExpression.RuntimeIntrinsic { Evidence.Items: var items }
        && !items.IsDefaultOrEmpty
        && items.Any(item => item.RuleId == RgctxTypeFolding.ConstrainedCallRule);

    /// <summary>约束调用的接收者类型：第一格是被约束的类型（rgctx 解出的 <c>metadata.type</c>），值就是那颗 T。说不清时不定型。</summary>
    private static TypeConstraint ConstrainedReceiverType(
        SemanticExpression type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence) =>
        Unwrap(type, assignments) switch
        {
            SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.ManagedReference { Type: { } key } } => new TypeConstraint.ManagedValue(key, evidence),
            _ => new TypeConstraint.Unknown(evidence)
        };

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
        var beforeDrop = prefix.Length;
        prefix = WithoutCompilerLeftoverArguments(prefix, assignments);
        var adjustedGprCount = gprCount >= 0 ? Math.Max(0, gprCount - (beforeDrop - prefix.Length)) : -1;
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
            return TryFallbackNamedCall(usageName, prefix, assignments, out planned);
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

    private static string MethodStem(string name)
    {
        var tick = name.IndexOf('`');
        return tick < 0 ? name : name[..tick];
    }

    private static bool SameDeclaringType(TypeKey candidate, string usageType)
    {
        var candidateName = candidate.FullName;
        return string.Equals(candidateName, usageType, StringComparison.Ordinal)
            || string.Equals(StripTypeArity(candidateName), StripTypeArity(usageType), StringComparison.Ordinal);
    }

    private static string StripTypeArity(string value)
    {
        var builder = new System.Text.StringBuilder(value.Length);
        for (var index = 0; index < value.Length; index++)
        {
            if (value[index] != '`')
            {
                builder.Append(value[index]);
                continue;
            }

            index++;
            while (index < value.Length && char.IsDigit(value[index]))
            {
                index++;
            }

            index--;
        }

        return builder.ToString();
    }

    private static bool TryReceiverType(
        SemanticExpression.RuntimeIntrinsic call,
        out TypeKey receiverType)
    {
        receiverType = default;
        foreach (var argument in call.Arguments)
        {
            switch (argument.Type)
            {
                case TypeConstraint.ManagedReference { Type: { } type }:
                    receiverType = type;
                    return true;
                case TypeConstraint.ManagedByRef { Type: { } type }:
                    receiverType = type;
                    return true;
                case TypeConstraint.ManagedValue value:
                    receiverType = value.Type;
                    return true;
            }
        }

        return false;
    }

    private static bool TryExpressionType(SemanticExpression expression, out TypeKey type)
    {
        type = default;
        switch (expression.Type)
        {
            case TypeConstraint.ManagedReference { Type: { } key }:
                type = key;
                return true;
            case TypeConstraint.ManagedByRef { Type: { } key }:
                type = key;
                return true;
            case TypeConstraint.ManagedValue value:
                type = value.Type;
                return true;
            default:
                return false;
        }
    }

    private static int CountUserArguments(ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return 0;
        }

        var count = 0;
        foreach (var argument in arguments)
        {
            if (IsHiddenMethodInfoShape(argument))
            {
                continue;
            }

            count++;
        }

        return count;
    }

    private static bool IsHiddenMethodInfoShape(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
            || intrinsic.Name is "runtime.methodinfo" or "rgctx.methodinfo")
        {
            return true;
        }

        // Optimised shared-generic code commonly loads methodPointer/invoker
        // fields from a MethodInfo value before passing the resulting pointer as
        // the final ABI lane.  Follow only this short, metadata-shaped chain;
        // arbitrary user loads must remain arguments.
        if (intrinsic.Name is not ("load.unknown" or "load.compound" or "load.compound_part")
            || intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        var root = intrinsic.Arguments[0];
        return root is SemanticExpression.RuntimeIntrinsic rootIntrinsic
            && (rootIntrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                || rootIntrinsic.Name is "runtime.methodinfo" or "rgctx.methodinfo")
            || root is SemanticExpression.RuntimeIntrinsic nested
                && IsHiddenMethodInfoShape(nested);
    }

    /// <summary>
    /// 方法 inst 恰好一个 T 时：<c>GetComponent&lt;T&gt;</c> 返回 T，
    /// <c>GetComponents&lt;T&gt;</c> 返回 T[]，<c>Where&lt;T&gt;</c> 返回
    /// <c>IEnumerable&lt;T&gt;</c>。<c>HasComponent&lt;T&gt;</c> 的声明返回是
    /// <c>bool</c>，不能因为带了一个 T 就改成 T——那会把真值判断写成指针比较。
    /// </summary>
    private static TypeConstraint CallType(
        PlannedCall planned,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IInstanceFieldLookup? layout = null)
    {
        var declared = planned.ReturnType;
        if (declared is { } fixedReturn && IsFixedReturn(fixedReturn))
        {
            return InflateReturn(fixedReturn, planned, intrinsic.Evidence);
        }

        // 声明返回里没有类型形参（`object GetData<T>(string key)`）：返回的就是声明的那个类型，不是擦掉的 T
        // （见 WithMethodTypeArgument 的 literalReturn）。
        if (declared is null or TypeConstraint.ManagedReference or TypeConstraint.Unknown
            && layout is IMethodReturnTypeLookup returns
            && returns.FixedReturnType(planned.Method) is TypeConstraint.ManagedReference literal)
        {
            return literal;
        }

        if (planned.Method.Arguments.Length != 1)
        {
            return declared ?? intrinsic.Type;
        }

        var argument = planned.Method.Arguments[0];
        var reference = new TypeConstraint.ManagedReference(argument, intrinsic.Evidence);
        if ((SharedGenericUseFolding.IsArrayReturningQuery(planned.Name)
                || SharedGenericUseFolding.IsArrayReturningQuery(planned.Method.Name))
            && ManagedArrayType.TryCreate(reference, out var array))
        {
            return new TypeConstraint.ManagedReference(array, intrinsic.Evidence);
        }

        if (SharedGenericUseFolding.IsSequenceReturningQuery(planned.Name)
            || SharedGenericUseFolding.IsSequenceReturningQuery(planned.Method.Name))
        {
            return new TypeConstraint.ManagedReference(
                SharedGenericUseFolding.EnumerableOf(argument),
                intrinsic.Evidence);
        }

        if (SharedGenericUseFolding.TryCloseContainer(
            declared ?? intrinsic.Type,
            argument,
            intrinsic.Evidence) is { } closed)
        {
            return closed;
        }

        if (declared is not null && SharedGenericUseFolding.CloseContainerOverParameter(declared, argument, intrinsic.Evidence) is { } container)
        {
            return container;
        }

        // 返回的就是 T 本身：T 是值类型（`JToken.Value<float?>` 的 Nullable<float>）时结果是那颗值，不是引用——定成引用的话局部按寄存器
        // 落成 i64，`x0 >> 32` 取 value 字段就无从按布局解。
        return declared is null || IsOpenReturn(declared)
            ? layout?.IsValueType(argument) == true
                ? ManagedArrayType.ValueConstraintOf(argument, intrinsic.Evidence)
                : reference
            : InflateReturn(declared, planned, intrinsic.Evidence);
    }

    /// <summary>
    /// 声明返回已经是 bool / 整数 / void 这类与 T 无关的类型。
    /// 构造泛型（<c>IEnumerable&lt;object&gt;</c>）还要把 T 填进去。
    /// </summary>
    private static bool IsFixedReturn(TypeConstraint type) =>
        type is TypeConstraint.Integer
            or TypeConstraint.Float
            or TypeConstraint.Enum
        || IsVoid(type)
        || type is TypeConstraint.ManagedValue { Type.Namespace: "System", Type.Name: not "Object" }
        || type is TypeConstraint.ManagedReference { Type: { } key }
            && !SharedGenericUseFolding.IsSystemObject(key)
            && !SharedGenericUseFolding.IsTypeParameter(key)
            && !SharedGenericUseFolding.HasOpenGenericArgument(key);

    private static bool IsOpenReturn(TypeConstraint type) => SharedGenericUseFolding.IsOpenType(type);

    private static TypeConstraint InflateReturn(
        TypeConstraint declared,
        PlannedCall planned,
        EvidenceSet evidence)
    {
        if (planned.Method.Arguments.Length != 1)
        {
            return declared;
        }

        return SharedGenericUseFolding.TryCloseContainer(
            declared,
            planned.Method.Arguments[0],
            evidence) ?? declared;
    }

    private static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Void"
        };

    private bool TryMatch(
        DispatchMethodInfo candidate,
        ImmutableArray<SemanticExpression> prefix,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        out PlannedCall planned,
        out int unused,
        int gprCount = -1,
        int rawGprCount = -1,
        DispatchMethodInfo? openCandidate = null)
    {
        planned = default!;
        unused = 0;
        var beforeTrim = prefix.Length;
        prefix = WithoutCompilerHiddenMethodInfo(prefix, assignments, candidate.Name);
        prefix = DropLeadingArrayLeftovers(prefix, candidate, assignments);
        if (gprCount >= 0)
        {
            gprCount = Math.Max(0, Math.Min(prefix.Length, gprCount - (beforeTrim - prefix.Length)));
        }

        var types = !candidate.ParameterTypes.IsDefaultOrEmpty
            && candidate.ParameterTypes.Length == candidate.ParameterCount
                ? candidate.ParameterTypes
                : default;

        // 完整泛型共享（FGS）被调方经隐藏 il2cppRetVal 返回开放 T / 随 T 变值类型时，il2cppRetVal 紧贴在最后一个用户 GPR 之后、
        // MethodInfo* 之前：先剥离它记入 StructureReturn，避免后续误将其算作用户实参或抢走高 +1 元数重载。
        SemanticExpression? sharedReturnBuffer = null;
        var isFgsCallee = false;
        ulong fgsPointerParamMask = 0;
        var openRef = openCandidate ?? candidate;
        var openReturnsShared = openRef.ReturnType is { } openRet
            && FullySharedGenericAbi.IsOpenSharedReturn(openRet);
        if (openReturnsShared
            && gprCount >= 1
            && gprCount <= prefix.Length
            && candidate.IsStatic is { } fgsIsStatic)
        {
            var expectedUserGprs = fgsIsStatic ? 0 : 1;
            if (!types.IsDefaultOrEmpty && abi is not null)
            {
                // FGS 下开放 T 形参按 void* 占 1 个 GPR；固定形参按正常 ABI。
                var openParams = openRef.ParameterTypes;
                var fgsAbiTypes = new Aapcs64Type[types.Length];
                for (var i = 0; i < types.Length; i++)
                {
                    var isOpenParam = !openParams.IsDefaultOrEmpty
                        && i < openParams.Length
                        && openParams[i] is not TypeConstraint.ManagedByRef
                        && FullySharedGenericAbi.IsOpenSharedReturn(openParams[i]);
                    if (isOpenParam)
                    {
                        fgsAbiTypes[i] = Aapcs64Type.Pointer;
                        if (i < 64)
                        {
                            fgsPointerParamMask |= 1UL << i;
                        }
                    }
                    else
                    {
                        fgsAbiTypes[i] = abi.ClassifyParameter(types[i]);
                    }
                }

                expectedUserGprs = Aapcs64CallArgumentMap.RuntimeMethodInputIndex(fgsIsStatic, fgsAbiTypes) ?? expectedUserGprs;
            }
            else
            {
                expectedUserGprs += candidate.ParameterCount;
            }

            var candidateRetBuf = prefix[gprCount - 1];
            var explicitlyFgs = FullySharedGenericAbi.IsFullySharedGenericMethod(openRef.Method)
                || FullySharedGenericAbi.IsFullySharedGenericMethod(candidate.Method);
            if ((explicitlyFgs && gprCount == expectedUserGprs + 1)
                || (rawGprCount == expectedUserGprs + 1 && IsLikelyReturnBufferAddress(candidateRetBuf, assignments)))
            {
                sharedReturnBuffer = candidateRetBuf;
                prefix = prefix.RemoveAt(gprCount - 1);
                gprCount--;
                if (rawGprCount > 0)
                {
                    rawGprCount--;
                }

                isFgsCallee = true;
            }
        }
        // AAPCS64 硬约束：隐藏 MethodInfo* 紧跟在所有用户 GPR 实参之后（x_{expectedGprs}）。
        // 若候选重载所需 GPR 槽数严格大于调用点 MethodInfo* 所在的寄存器位（例如 4 参 Instantiate<T>(T, Vector3, Quaternion, Transform)
        // 需要 MethodInfo* 在 x2，而调用点 MethodInfo* 在 x1），该重载在 AAPCS64 下绝不可能被调用，直接排除，
        // 避免高元数残渣匹配抢走正确的低元数重载（导致把 position.y / position.z 当成 Quaternion / Transform）。
        if (!isFgsCallee
            && rawGprCount >= 0
            && abi is not null
            && !types.IsDefaultOrEmpty
            && candidate.IsStatic is { } candidateIsStatic)
        {
            var abiTypes = new Aapcs64Type[types.Length];
            for (var i = 0; i < types.Length; i++)
            {
                abiTypes[i] = abi.ClassifyParameter(types[i]);
            }

            if (Aapcs64CallArgumentMap.RuntimeMethodInputIndex(candidateIsStatic, abiTypes) is { } expectedGprs
                && expectedGprs > rawGprCount)
            {
                return false;
            }
        }
        var registers = t_registerDefinitions;
        bool IsLane(SemanticExpression argument) => VirtualDispatchFolding.IsSingleLaneRegister(argument, assignments, registers);
        // AAPCS64：call.unknown 的实参按「先全部 GPR（x0..x_{k-1}，以隐藏 MethodInfo* 截断）后全部 SIMD（v0..v_m）」排列。
        // 当候选签名的浮点/HFA 形参夹在整型/指针形参之前时，无论是常规调用还是 FGS 被调方（FGS 指针形参走 GPR、
        // 非 FGS 的具体 float/double/HFA 形参依然走 SIMD！），都必须按 AAPCS64 寄存器类别交错回源码形参顺序；
        // 若寄存器类别槽位不匹配，绝不能回退到未重排的物理顺序导致全部实参静默错位（MEC/Timing 错码根因）！
        var instancePrefix = prefix;
        var instanceRegisterMismatch = false;
        var instanceReorder = TryReorderAapcs64RegisterClasses(
            prefix,
            isInstance: true,
            types,
            abi,
            gprCount,
            IsLane,
            assignments,
            isFgsCallee,
            fgsPointerParamMask,
            out var alignedInstance);
        if (instanceReorder == RegisterClassReorderStatus.Reordered)
        {
            instancePrefix = alignedInstance;
        }
        else if (instanceReorder == RegisterClassReorderStatus.Mismatch)
        {
            instanceRegisterMismatch = true;
        }

        if (!isFgsCallee
            && !instanceRegisterMismatch
            && instancePrefix.Length > 0
            && HfaValuePacking.TryPackArguments(
                instancePrefix.RemoveAt(0),
                types,
                abi,
                evidence,
                IsLane,
                assignments) is { } packedInstance)
        {
            instancePrefix = packedInstance.Insert(0, instancePrefix[0]);
        }

        if (!isFgsCallee
            && !instanceRegisterMismatch
            && instancePrefix.Length > 0
            && TryPackTwoRegisterArguments(instancePrefix.RemoveAt(0), types, abi, evidence) is { } packedTwoRegInstance)
        {
            instancePrefix = packedTwoRegInstance.Insert(0, instancePrefix[0]);
        }

        var staticPrefix = prefix;
        var staticRegisterMismatch = false;
        var staticReorder = TryReorderAapcs64RegisterClasses(
            prefix,
            isInstance: false,
            types,
            abi,
            gprCount,
            IsLane,
            assignments,
            isFgsCallee,
            fgsPointerParamMask,
            out var alignedStatic);
        if (staticReorder == RegisterClassReorderStatus.Reordered)
        {
            staticPrefix = alignedStatic;
        }
        else if (staticReorder == RegisterClassReorderStatus.Mismatch)
        {
            staticRegisterMismatch = true;
        }

        if (!isFgsCallee
            && !staticRegisterMismatch
            && HfaValuePacking.TryPackArguments(staticPrefix, types, abi, evidence, IsLane, assignments) is { } packedStatic)
        {
            staticPrefix = packedStatic;
        }

        if (!isFgsCallee
            && !staticRegisterMismatch
            && TryPackTwoRegisterArguments(staticPrefix, types, abi, evidence) is { } packedTwoRegStatic)
        {
            staticPrefix = packedTwoRegStatic;
        }

        var instanceExact = !instanceRegisterMismatch
            && candidate.IsStatic is not true
            && instancePrefix.Length == candidate.ParameterCount + 1
            && instancePrefix.Length >= 1
            && !IsMetadataUsage(instancePrefix[0]);
        // IsStatic 未知时，有接收者形状的实参就只走实例：否则 GetComponent(Type)
        // 会把 receiver 当成静态的 Type 实参，和 GetComponent<T>() 一起报歧义。
        var staticExact = !staticRegisterMismatch
            && candidate.IsStatic is true
            && staticPrefix.Length == candidate.ParameterCount
            && staticPrefix.All(argument => !IsMetadataUsage(argument));
        if (!staticRegisterMismatch
            && candidate.IsStatic is null
            && staticPrefix.Length == 0
            && candidate.ParameterCount == 0)
        {
            staticExact = true;
        }

        // 静态扩展（OnComplete(tween, callback)）的 usage 常常没有 static 位。
        // 实参个数已经等于形参、且没有多出来的 receiver 时，只能是静态。
        // 下限 2 是为了避开 GetComponent() / GetComponent(Type) 的 1 实参歧义。
        if (!staticRegisterMismatch
            && candidate.IsStatic is null
            && staticPrefix.Length == candidate.ParameterCount
            && staticPrefix.Length >= 2
            && staticPrefix.All(argument => !IsMetadataUsage(argument)))
        {
            staticExact = true;
        }

        if (instanceExact != staticExact)
        {
            var ok = BindMatchedCall(
                candidate,
                instanceExact ? instancePrefix : staticPrefix,
                instanceExact,
                unused: 0,
                out planned,
                out unused);
            if (ok && isFgsCallee)
            {
                planned = planned with
                {
                    StructureReturn = sharedReturnBuffer ?? planned.StructureReturn,
                    IsFullySharedCallee = true,
                    SharedGenericPointerParamMask = fgsPointerParamMask
                };
            }

            return ok;
        }

        // AAPCS64 没用到的 GPR 会把调用方还活着的值带进下一次 bl。
        // usage 已经钉死方法名时，多出来的实参是残渣，不是源码实参。
        // IsStatic 未知不走这条，避免 GetComponent() / GetComponent(Type) 互吃。
        var instanceResidue = !instanceRegisterMismatch
            && candidate.IsStatic is false
            && instancePrefix.Length > candidate.ParameterCount + 1
            && !IsMetadataUsage(instancePrefix[0]);
        var staticResidue = !staticRegisterMismatch
            && candidate.IsStatic is true
            && staticPrefix.Length > candidate.ParameterCount
            && staticPrefix.All(argument => !IsMetadataUsage(argument));
        if (instanceResidue == staticResidue)
        {
            return false;
        }

        var residueOk = BindMatchedCall(
            candidate,
            instanceResidue ? instancePrefix : staticPrefix,
            instanceResidue,
            instanceResidue
                ? instancePrefix.Length - (candidate.ParameterCount + 1)
                : staticPrefix.Length - candidate.ParameterCount,
            out planned,
            out unused);
        if (residueOk && isFgsCallee)
        {
            planned = planned with
            {
                StructureReturn = sharedReturnBuffer ?? planned.StructureReturn,
                IsFullySharedCallee = true,
                SharedGenericPointerParamMask = fgsPointerParamMask
            };
        }

        return residueOk;
    }

    private static bool IsLikelyReturnBufferAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
        {
            return true;
        }

        if (!FrameAddresses.TryFlatten(expression, assignments, null, chaseLoads: false, out var root, out _))
        {
            return false;
        }

        return root switch
        {
            SemanticExpression.Local { PreferredName: var name } => name is "sp" or "fp" or "x29"
                || (name is not null && (name.StartsWith("sp#", StringComparison.Ordinal) || name.StartsWith("fp#", StringComparison.Ordinal))),
            SemanticExpression.Unknown { Reason: var reason } => reason.Contains("sp#0", StringComparison.Ordinal) || reason.Contains("x29#0", StringComparison.Ordinal),
            _ => false
        };
    }

    private enum RegisterClassReorderStatus
    {
        NotInterleaved,
        Reordered,
        Mismatch
    }

    /// <summary>
    /// 按 AAPCS64（含 FGS 指针形参规则）寄存器类别把 <c>call.unknown</c> 的「先 GPR（<c>prefix[..gprCount]</c>）后 SIMD（<c>prefix[gprCount..]</c>）」
    /// 实参重排回候选方法的 C# 形参顺序。仅在签名中确实存在位于 GPR 形参之前的浮点 / HFA 形参时触发；
    /// 若确实存在交错而任一类别槽位不足，返回 <see cref="RegisterClassReorderStatus.Mismatch"/> 明确拒绝该候选，
    /// 绝不静默回退到物理顺序导致全部实参左移错位！
    /// </summary>
    private static RegisterClassReorderStatus TryReorderAapcs64RegisterClasses(
        ImmutableArray<SemanticExpression> prefix,
        bool isInstance,
        ImmutableArray<TypeConstraint> parameterTypes,
        IAbiLayoutClassifier? abi,
        int gprCount,
        Func<SemanticExpression, bool> isLane,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        bool isFgsCallee,
        ulong fgsPointerParamMask,
        out ImmutableArray<SemanticExpression> reordered)
    {
        reordered = default;
        if (abi is null || parameterTypes.IsDefaultOrEmpty)
        {
            return RegisterClassReorderStatus.NotInterleaved;
        }

        var seenSimdParam = false;
        var hasInterleaved = false;
        var layouts = new Aapcs64Type[parameterTypes.Length];
        var paramUsesSimd = new bool[parameterTypes.Length];
        for (var i = 0; i < parameterTypes.Length; i++)
        {
            // FGS 被调方中按 void* 数据指针传参的开放 T / 布局随 T 变的值类型始终占 GPR（不走 SIMD），
            // 而具体非 FGS 的 float/double/Vector3 形参依然按 AAPCS64 走 SIMD v0..v7！
            var isFgsPointerParam = isFgsCallee && i < 64 && ((fgsPointerParamMask >> i) & 1UL) != 0;
            var layout = isFgsPointerParam
                ? Aapcs64Type.Pointer
                : abi.ClassifyParameter(parameterTypes[i]);
            layouts[i] = layout;
            var isSimdParam = !isFgsPointerParam
                && (layout.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64
                        or Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128
                    || layout.IsHomogeneousAggregate);
            paramUsesSimd[i] = isSimdParam;
            if (isSimdParam)
            {
                seenSimdParam = true;
            }
            else if (seenSimdParam)
            {
                hasInterleaved = true;
            }
        }

        if (!hasInterleaved)
        {
            return RegisterClassReorderStatus.NotInterleaved;
        }

        // 若调用点未带任何 SIMD 尾段（gprCount < 0 或 gprCount >= prefix.Length）：
        // 仅当 prefix 长度正好不足或完全未区分 GPR/SIMD（例如未拆 SIMD 尾段的旧合成测试调用，gprCount == -1）时按未交错放行；
        // 当 gprCount >= 0（明确标出了 GPR/SIMD 分界）且 SIMD 段完全缺失或 GPR 不足时，严格判 Mismatch 拒绝错误绑定！
        if (gprCount < 0)
        {
            return RegisterClassReorderStatus.NotInterleaved;
        }

        if (gprCount >= prefix.Length || (isInstance && gprCount == 0))
        {
            return RegisterClassReorderStatus.Mismatch;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(prefix.Length);
        var gprIndex = 0;
        var simdIndex = gprCount;
        var simdRegsUsed = 0;
        if (isInstance)
        {
            builder.Add(prefix[gprIndex++]);
        }

        for (var i = 0; i < parameterTypes.Length; i++)
        {
            var layout = layouts[i];
            if (paramUsesSimd[i]
                && layout.Kind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64
                    or Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128)
            {
                if (simdRegsUsed >= 8 || simdIndex >= prefix.Length)
                {
                    return RegisterClassReorderStatus.Mismatch;
                }

                builder.Add(prefix[simdIndex++]);
                simdRegsUsed++;
                continue;
            }

            if (paramUsesSimd[i] && layout.IsHomogeneousAggregate && layout.HomogeneousElementCount > 1)
            {
                if (simdRegsUsed + layout.HomogeneousElementCount > 8 || simdIndex >= prefix.Length)
                {
                    // AAPCS64 C.3：HFA/HVA 放不下剩余 v 寄存器时整体溢出栈且置 NSRN=8。
                    return RegisterClassReorderStatus.Mismatch;
                }

                var firstSimd = prefix[simdIndex];
                if (HfaValuePacking.IsPackedValue(firstSimd, parameterTypes[i], abi) && !isLane(firstSimd))
                {
                    builder.Add(firstSimd);
                    simdIndex++;
                    var remainingSimdParams = 0;
                    for (var next = i + 1; next < layouts.Length; next++)
                    {
                        if (paramUsesSimd[next])
                        {
                            remainingSimdParams++;
                        }
                    }

                    var maxTrailing = Math.Max(0, layout.HomogeneousElementCount - 1);
                    var skippedTrailing = 0;
                    while (simdIndex < prefix.Length
                        && skippedTrailing < maxTrailing
                        && (prefix.Length - simdIndex) > remainingSimdParams
                        && HfaValuePacking.IsTrailingLaneOf(prefix[simdIndex], firstSimd, assignments))
                    {
                        simdIndex++;
                        skippedTrailing++;
                    }
                }
                else
                {
                    if (simdIndex + layout.HomogeneousElementCount > prefix.Length)
                    {
                        return RegisterClassReorderStatus.Mismatch;
                    }

                    for (var lane = 0; lane < layout.HomogeneousElementCount; lane++)
                    {
                        builder.Add(prefix[simdIndex++]);
                    }
                }

                simdRegsUsed += layout.HomogeneousElementCount;
                continue;
            }

            if (!isFgsCallee
                && parameterTypes[i] is TypeConstraint.ManagedValue managed
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(layout))
            {
                if (gprIndex >= gprCount)
                {
                    return RegisterClassReorderStatus.Mismatch;
                }

                var current = prefix[gprIndex];
                if (current.Type is TypeConstraint.ManagedValue { Type: var currentKey }
                    && TypeKey.SameDefinition(currentKey, managed.Type))
                {
                    builder.Add(prefix[gprIndex++]);
                }
                else if (gprIndex + 1 < gprCount)
                {
                    builder.Add(prefix[gprIndex++]);
                    builder.Add(prefix[gprIndex++]);
                }
                else
                {
                    return RegisterClassReorderStatus.Mismatch;
                }

                continue;
            }

            if (gprIndex >= gprCount)
            {
                return RegisterClassReorderStatus.Mismatch;
            }

            builder.Add(prefix[gprIndex++]);
        }

        while (gprIndex < gprCount)
        {
            builder.Add(prefix[gprIndex++]);
        }

        while (simdIndex < prefix.Length)
        {
            builder.Add(prefix[simdIndex++]);
        }

        reordered = builder.ToImmutable();
        return RegisterClassReorderStatus.Reordered;
    }

    /// <summary>
    /// AAPCS64 B.3 / C.10：9–16 字节非 HFA 值类型实参按值传占连续两个通用寄存器 (x_k, x_{k+1})。
    /// 当候选签名闭合后该形参是 2-GPR 聚合而对应位置仍是两条未打包标量寄存器时，按 lane 打包成
    /// <c>insert.register_lane</c>，交给下游 <see cref="RegisterValueConstructionFolding"/> /
    /// <see cref="RegisterLaneReturnFieldFolding"/> 收成结构体构造或原值。
    /// </summary>
    private static ImmutableArray<SemanticExpression>? TryPackTwoRegisterArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence)
    {
        if (abi is null || parameterTypes.IsDefaultOrEmpty || arguments.Length <= parameterTypes.Length)
        {
            return null;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        var argIndex = 0;
        var packedAny = false;
        for (var paramIndex = 0; paramIndex < parameterTypes.Length; paramIndex++)
        {
            if (argIndex >= arguments.Length)
            {
                return null;
            }

            var parameterType = parameterTypes[paramIndex];
            if (parameterType is TypeConstraint.ManagedValue managed
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.ClassifyParameter(managed)))
            {
                var current = arguments[argIndex];
                if (current.Type is TypeConstraint.ManagedValue { Type: var currentKey }
                    && TypeKey.SameDefinition(currentKey, managed.Type))
                {
                    builder.Add(current);
                    argIndex++;
                    continue;
                }

                if (argIndex + 1 >= arguments.Length
                    || VirtualDispatchFolding.IsSimdRegister(current)
                    || VirtualDispatchFolding.IsSimdRegister(arguments[argIndex + 1]))
                {
                    return null;
                }

                var seed = new SemanticExpression.RuntimeIntrinsic("Default", [], managed, evidence);
                var combined = RegisterLanes.InsertLane(
                    RegisterLanes.InsertLane(seed, 0, current, evidence),
                    1,
                    arguments[argIndex + 1],
                    evidence);
                builder.Add(combined);
                argIndex += 2;
                packedAny = true;
                continue;
            }

            builder.Add(arguments[argIndex++]);
        }

        if (!packedAny)
        {
            return null;
        }

        while (argIndex < arguments.Length)
        {
            builder.Add(arguments[argIndex++]);
        }

        return builder.ToImmutable();
    }

    private static bool BindMatchedCall(
        DispatchMethodInfo candidate,
        ImmutableArray<SemanticExpression> prefix,
        bool instance,
        int unused,
        out PlannedCall planned,
        out int unusedArguments)
    {
        unusedArguments = unused;
        var arguments = instance ? prefix.RemoveAt(0) : prefix;
        if (arguments.Length > candidate.ParameterCount)
        {
            arguments = arguments[..candidate.ParameterCount];
        }

        planned = new PlannedCall(
            candidate.Method,
            candidate.Name,
            instance ? prefix[0] : null,
            arguments,
            candidate.ReturnType,
            candidate.ParameterTypes);
        if (unused > 0)
        {
            var allArgs = instance ? prefix.RemoveAt(0) : prefix;
            // 多出来的那一格只有「返回值不走寄存器」时才是 x8 上的 sret。
            // 引用 / 整数 / 浮点的返回在 x0 或 v0。AAPCS64 会把上一次调用还活着的
            // GPR 带进这次 bl，那是残渣，不是返回槽。2020–6000 都是这套。
            if (allArgs.Length == candidate.ParameterCount + 1
                && !candidate.ReturnsVoid
                && !ReturnsInRegister(candidate.ReturnType)
                && IsPointerLike(allArgs[^1], assignments: null)
                && !VirtualDispatchFolding.IsSimdRegister(allArgs[^1]))
            {
                planned = planned with { StructureReturn = allArgs[^1] };
            }
        }

        return true;
    }

    /// <summary>
    /// 声明返回已经能放进返回寄存器。这种调用没有 sret，多出来的指针不是返回缓冲。
    /// 返回类型未知时不在这里下结论，交给原来的指针形状。
    /// </summary>
    private static bool ReturnsInRegister(TypeConstraint? type) =>
        type is TypeConstraint.Integer
            or TypeConstraint.Float
            or TypeConstraint.Enum
            or TypeConstraint.ManagedReference
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedByRef;

    private static bool SameShape(PlannedCall left, PlannedCall right) =>
        string.Equals(left.Name, right.Name, StringComparison.Ordinal)
        && (left.Receiver is null) == (right.Receiver is null)
        && left.Arguments.Length == right.Arguments.Length;

    /// <summary>
    /// metadata 里同名泛型展开（每个 <c>List&lt;T&gt;.Enumerator</c> 一份）会让
    /// <see cref="INamedMethodResolver"/> 因类型不唯一而交空。usage 字符串里的方法名
    /// 仍是确凿事实，按实例/静态形状折回一次普通调用——任意游戏的 foreach / List
    /// 调用都是这个 IL2CPP 形状。
    /// </summary>
    private bool TryFallbackNamedCall(
        string usageName,
        ImmutableArray<SemanticExpression> prefix,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out PlannedCall planned)
    {
        planned = default!;
        if (!FactDbVirtualDispatchResolver.TryParseUsageName(
                usageName,
                out var assembly,
                out var fullName,
                out var methodName)
            || methodName is ".ctor" or ".cctor"
            || IsMethodInfoOnlyArguments(prefix, assignments))
        {
            return false;
        }

        prefix = WithoutCompilerHiddenMethodInfo(prefix, assignments, methodName);
        prefix = DropLeadingArrayLeftovers(prefix, fullName, assignments);
        SemanticExpression? receiver = null;
        var arguments = prefix;
        if (prefix.Length >= 1 && !IsMetadataUsage(prefix[0]))
        {
            receiver = UnwrapEnumeratorThis(prefix[0], fullName);
            arguments = prefix.RemoveAt(0);
        }

        arguments = WithoutCompilerHiddenMethodInfo(arguments, assignments, methodName);
        if (arguments.Any(IsMetadataUsage))
        {
            return false;
        }

        var type = FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
            ?? new TypeKey(assembly, "", fullName);
        planned = new PlannedCall(
            new MethodKey(type, methodName),
            methodName,
            receiver,
            arguments);
        return true;
    }

    /// <summary>
    /// 值类型 enumerator 的 this 是栈槽；codegen 常写成 <c>slot+16</c>（跳过对象头或
    /// 第一个字段）。方法在 Enumerator 上时，接收者就是槽本身。
    /// </summary>
    private static SemanticExpression UnwrapEnumeratorThis(
        SemanticExpression receiver,
        string typeName)
    {
        if (typeName.IndexOf("Enumerator", StringComparison.Ordinal) < 0)
        {
            return receiver;
        }

        // 只剥对象头（64 位 Il2CppObject = klass + monitor = 16）。
        // 枚举器本身常常住在 `sp+32`，那是槽基址，不是 this 调整；整段位移
        // 剥掉会让后续 Current 对不上布局。
        if (receiver is SemanticExpression.Binary
            {
                Operator: "+",
                Right: SemanticExpression.Constant
            } binary
            && IsBoxedObjectHeader(binary.Right))
        {
            return binary.Left;
        }

        if (receiver is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
            && IsBoxedObjectHeader(add.Arguments[1]))
        {
            return add.Arguments[0];
        }

        return receiver;
    }

    private static bool IsBoxedObjectHeader(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var offset) && offset == 16;

    private static bool IsUsageSlotLoad(ImmutableArray<SemanticExpression> arguments) =>
        arguments.Length == 0 || arguments.All(IsIntegerConstant);

    /// <summary>
    /// <c>metadata.method:M(表, 40)</c>：表沿 <c>load(…, 常量)</c> 链剥到 <c>runtime.methodinfo()</c>
    /// （<c>method-&gt;rgctx_data</c> / <c>method-&gt;klass-&gt;rgctx_data</c>）就是 RGCTX 槽地址。
    /// </summary>
    private static bool IsRgctxSlotLoad(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (arguments.Length is < 1 or > 2 || (arguments.Length == 2 && !IsIntegerConstant(arguments[1])))
        {
            return false;
        }

        var current = arguments[0];
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" })
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 1
                } load
                && (load.Arguments.Length == 1 || IsIntegerConstant(load.Arguments[1])))
            {
                current = load.Arguments[0];
                continue;
            }

            return false;
        }

        return false;
    }

    private bool IsMethodInfoOnlyArguments(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        arguments.Length > 0
        && arguments.All(argument =>
            IsIntegerConstant(argument)
            || TryMetadataMethod(argument, assignments, out _, out _));

    private static bool IsIntegerConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: not null } constant
        && constant.Value is not string
        && constant.Value.GetType().IsPrimitive;

    private bool TryFindMethodInfo(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup,
        out int index,
        out string usageName,
        out TypeKey? methodTypeArgument,
        out CallDispatch dispatch) =>
        TryFindMethodInfo(arguments, assignments, dispatchResolver, lookup, out index, out usageName, out methodTypeArgument, out dispatch, out _);

    private bool TryFindMethodInfoAt(
        ImmutableArray<SemanticExpression> arguments,
        int i,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup,
        out string usageName,
        out TypeKey? methodTypeArgument,
        out CallDispatch dispatch,
        out DispatchMethodInfo? exact)
    {
        usageName = "";
        methodTypeArgument = null;
        dispatch = CallDispatch.Direct;
        exact = null;
        t_exactMethod = null;
        if (!TryMetadataMethod(
            arguments[i],
            assignments,
            out var name,
            out var typeArgument,
            out var kind,
            dispatchResolver,
            lookup,
            DispatchObjects(arguments, i, assignments)))
        {
            t_exactMethod = null;
            return false;
        }

        usageName = name;
        methodTypeArgument = typeArgument;
        dispatch = kind;
        exact = t_exactMethod;
        t_exactMethod = null;
        return true;
    }

    /// <param name="exact">MethodInfo 是接口调用数据里那一格、按 (接口, 槽) 解出了确定的方法时给出它；按名字认的为 null。</param>
    private bool TryFindMethodInfo(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup,
        out int index,
        out string usageName,
        out TypeKey? methodTypeArgument,
        out CallDispatch dispatch,
        out DispatchMethodInfo? exact)
    {
        index = -1;
        usageName = "";
        methodTypeArgument = null;
        dispatch = CallDispatch.Direct;
        exact = null;
        for (var i = arguments.Length - 1; i >= 0; i--)
        {
            if (TryFindMethodInfoAt(
                arguments,
                i,
                assignments,
                dispatchResolver,
                lookup,
                out usageName,
                out methodTypeArgument,
                out dispatch,
                out exact))
            {
                index = i;
                return true;
            }
        }

        return false;
    }

    private bool TryMetadataMethod(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string name,
        out TypeKey? methodTypeArgument) =>
        TryMetadataMethod(expression, assignments, out name, out methodTypeArgument, out _);

    /// <summary>同一次调用其余实参里的对象局部（连同它们拷贝自的局部）。</summary>
    private static HashSet<int> DispatchObjects(
        ImmutableArray<SemanticExpression> arguments,
        int methodIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var objects = new HashSet<int>();
        for (var index = 0; index < arguments.Length; index++)
        {
            var current = index == methodIndex ? null : arguments[index];
            for (var depth = 0; depth < 8 && current is SemanticExpression.Local local && objects.Add(local.Id); depth++)
            {
                current = assignments.TryGetValue(local.Id, out var definition) ? definition : null;
            }
        }

        return objects;
    }

    private bool TryMetadataMethod(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string name,
        out TypeKey? methodTypeArgument,
        out CallDispatch dispatch,
        IVirtualDispatchResolver? dispatchResolver = null,
        IStaticFieldLookup? lookup = null,
        IReadOnlySet<int>? dispatchObjects = null)
    {
        name = "";
        methodTypeArgument = null;
        dispatch = CallDispatch.Direct;
        var current = expression;
        var fromMethodInfoLoad = false;
        var loads = 0;
        long lastReadOffset = 0;
        for (var depth = 0; depth < 16 && current is not null; depth++)
        {
            switch (current)
            {
                // obj->klass->vtable[slot].method：隔着两层读（klass、vtable 槽）落到同一次调用的另一个实参对象上，
                // 这个 MethodInfo* 按 obj 的运行期类分派，不是哪个 metadata usage（那是 VirtualDispatchFolding 的事）。
                // 再往下读就落到 obj 自己的定义上——一次调用的结果（`e.Current`）会被当成方法组，虚调用就被改名成它。
                // 只隔一层是 method->methodPointer：实参本身就是那个 MethodInfo*，照常认。
                case SemanticExpression.Local dispatched
                    when loads >= 2 && dispatchObjects?.Contains(dispatched.Id) == true:
                    return false;
                case SemanticExpression.Local local
                    when assignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                // 紧贴 usage 的那次读不在开头的代码指针格（methodPointer / virtualMethodPointer / invoker_method）上：
                // 读的是 M->slot、M->klass 这些数据，算出来的东西不是「经 M 调用」（接口慢路径 resolve(obj, iface, M->slot)）。
                case SemanticExpression.RuntimeIntrinsic { Name: var usageName }
                    when usageName.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal) && lastReadOffset is > MethodInfoCodePointerEnd:
                    return false;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal):
                    name = intrinsic.Name;
                    methodTypeArgument = SharedGenericUseFolding.UsageInstantiationArgument(intrinsic);
                    return true;
                // 泛型虚/接口：inflated = get_generic_virtual_method_internal(def, metadata.method)
                // 没有 helper 地址时就是 call.unknown(def, metadata.method)。
                // 随后 blr 的 MethodInfo* 是 helper 结果，不是 usage 本身。
                // call.unknown(metadata.method:Foo, arg) 是在调用 Foo，结果是返回值。
                // 从 klass->vtable 剥到这个结果时不能再把它当成 MethodInfo，
                // 否则 comparer.Equals 会被收成 get_Default()。2020–6000 的
                // VirtualInvokeData 和共享泛型 getter 都是这个形状。
                case SemanticExpression.RuntimeIntrinsic helper
                    when IsGenericInvokeHelper(helper.Name)
                        || helper.Name == "call.unknown" && helper.Arguments.Length == 2:
                    if (helper.Name == "call.unknown" && !IsUnboundGenericInvoke(helper, assignments))
                    {
                        return false;
                    }

                    if (!TryHelperMethodUsage(
                        helper,
                        assignments,
                        out name,
                        out methodTypeArgument))
                    {
                        return false;
                    }

                    dispatch = GenericInvokeDispatch(helper.Name);
                    return true;
                // usage 先被收成 0 实参方法组（`List<object>.Item`），再被当成
                // MethodInfo* 去 ldr methodPointer / invoker。只有从 load 走进来
                // 才认——真实的 `list.Count` 结果是用户值，不是 MethodInfo。
                // methodPointer / invoker_method 是 MethodInfo 自己的一格：只隔一次读。
                // 隔了几次读（obj->klass->vtable[slot].method）的根是用户对象，
                // 带接收者的调用更不会是 usage（`queue.Dequeue().type.Name` 的 vtable 读不是 Dequeue）。
                case SemanticExpression.Call { Method: { } key } group
                    when fromMethodInfoLoad && loads == 1 && group.Receiver is null && IsMethodGroupUsage(group):
                    name = UsageNameOf(key);
                    methodTypeArgument = key.Arguments.Length == 1 ? key.Arguments[0] : null;
                    return true;
                // VirtualInvokeData.method：接口慢路径 lookup 之后的第二格。
                // load(lookup, ptr) / load.compound_part(ldp, 1)，lookup 是
                // (obj, typeof(I), slot)。2020–6000 的 VirtualInvokeData 都是
                // { methodPtr, method }。
                case SemanticExpression.RuntimeIntrinsic load
                    when TryVirtualInvokeDataMethod(
                        load,
                        assignments,
                        dispatchResolver,
                        lookup,
                        out name,
                        out methodTypeArgument,
                        out dispatch):
                    return true;
                // 泛型/共享方法的隐藏实参经常是 MethodInfo* 再 ldr 出 methodPointer：
                // load.unknown(load.unknown(metadata.method, 32), 192)。根还是同一个 usage。
                // invokeData 则是 load.compound / load.compound_part。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } peeled:
                    lastReadOffset = peeled.Name != "load.compound_part" && peeled.Arguments.Length >= 2 && SemanticConstants.TryInt64(peeled.Arguments[1], out var read)
                        ? read
                        : 0;
                    current = peeled.Arguments[0];
                    fromMethodInfoLoad = true;
                    loads++;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private bool TryVirtualInvokeDataMethod(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? resolver,
        IStaticFieldLookup? lookup,
        out string name,
        out TypeKey? methodTypeArgument,
        out CallDispatch dispatch)
    {
        name = "";
        methodTypeArgument = null;
        dispatch = CallDispatch.Interface;
        if (resolver is null
            || load.Name is not ("load.unknown" or "load.compound" or "load.compound_part"))
        {
            return false;
        }

        var pointer = lookup?.PointerSize is > 0 and <= 8 ? lookup.PointerSize.Value : 8;
        SemanticExpression? lookupCall = null;
        if (load.Name == "load.compound_part"
            && load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var lane)
            && lane == 1)
        {
            var packed = Unwrap(load.Arguments[0], assignments);
            lookupCall = packed is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } inner
                ? inner.Arguments[0]
                : packed;
        }
        else if (load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset == pointer)
        {
            lookupCall = load.Arguments[0];
        }

        return lookupCall is not null
            && TryInterfaceLookupUsage(
                lookupCall,
                assignments,
                resolver,
                out name,
                out methodTypeArgument);
    }

    private bool TryInterfaceLookupUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver resolver,
        out string name,
        out TypeKey? methodTypeArgument)
    {
        name = "";
        methodTypeArgument = null;
        if (!TryReadInterfaceLookup(expression, assignments, out var interfaceName, out var assembly, out var slot)
            || resolver.ResolveInterfaceMethod(
                interfaceName,
                slot,
                contextDeclaringType: null,
                assembly) is not { } info)
        {
            return false;
        }

        name = UsageNameOf(info.Method);
        methodTypeArgument = info.Method.Arguments.Length == 1 ? info.Method.Arguments[0] : null;
        // 按 (接口, 槽) 解出的就是那一个方法：记下它，绑定时只用它（见 TryFindMethodInfo 的 exact）。usage 名只有名字，
        // 同名重载多的接口（IStylePropertyAnimations 十六个 Start）按名字再查会落到第一个重载。
        t_exactMethod = info;
        return true;
    }

    /// <summary>最近一次按 (接口, 槽) 解出的方法（TryFindMethodInfo 每次开始时清空）。</summary>
    private DispatchMethodInfo? t_exactMethod;

    /// <summary>
    /// lowering 实参顺序随 ABI 猜测变化：常见是 <c>(obj, iface, slot)</c>，
    /// helper 源码是 <c>get_interface_invoke_data(slot, obj, iface)</c>。
    /// 两种都认，不猜第三种排列。
    /// </summary>
    private static bool TryReadInterfaceLookup(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string interfaceName,
        out string assembly,
        out int slot)
    {
        interfaceName = "";
        assembly = "";
        slot = 0;
        var current = Unwrap(expression, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic lookup
            || (lookup.Name is not ("call.unknown" or "il2cpp.interface")
                && lookup.Operation != RuntimeOperation.Interface)
            || lookup.Arguments.Length < 3)
        {
            return false;
        }

        if (TryInterfaceTypeName(lookup.Arguments[1], assignments, out interfaceName, out assembly)
            && TryInterfaceSlot(lookup.Arguments[2], assignments, out slot))
        {
            return true;
        }

        return TryInterfaceSlot(lookup.Arguments[0], assignments, out slot)
            && TryInterfaceTypeName(lookup.Arguments[2], assignments, out interfaceName, out assembly);
    }

    private static bool TryInterfaceSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int slot)
    {
        slot = 0;
        if (!SemanticConstants.TryInt64(Unwrap(expression, assignments), out var value)
            || value is < 0 or > 256)
        {
            return false;
        }

        slot = checked((int)value);
        return true;
    }

    private static bool TryInterfaceTypeName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string fullName,
        out string assembly)
    {
        fullName = "";
        assembly = "";
        var current = Unwrap(expression, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out assembly,
                out fullName)
            && !string.IsNullOrWhiteSpace(fullName))
        {
            return true;
        }

        const string typeofPrefix = "typeof:";
        if (!intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        fullName = intrinsic.Name[typeofPrefix.Length..];
        assembly = "";
        return !string.IsNullOrWhiteSpace(fullName);
    }

    private static bool IsMethodGroupUsage(SemanticExpression.Call call) =>
        call.Arguments.IsDefaultOrEmpty;

    /// <summary>
    /// Invoker 协议（libil2cpp <c>il2cpp-class-internals.h</c>）：
    /// 2021–6000 是 <c>InvokerMethod(methodPointer, method, obj, void** args, ret)</c>；
    /// 2020 没有单独的 <c>ret</c>，返回值走 x0。
    /// <c>call.indirect</c> 的 blr 目标是 <c>method-&gt;invoker_method</c>，多一格。
    /// MethodInfo 在前几格；用户实参是写入 args[i] 的那些 store，不是寄存器。
    /// </summary>
    /// <summary>blr 的目标是 x1 那个 MethodInfo 的 <c>invoker_method</c>：Invoker 协议（实参在 args[]、结果写返回缓冲），不是按寄存器传参的调用。</summary>
    internal static bool IsInvokerProtocolCall(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup) =>
        call.Name == "call.indirect"
        && new MethodInfoCallFolding().TryStripInvokerTarget(ProtocolCall(call, assignments, out _), assignments, lookup, out _);

    /// <summary>
    /// 按位置对协议时不看 SIMD 寄存器里的东西；读 args[] 的到达写仍按原调用（同一个节点）找。
    /// 降层记下的寄存器表与实参对齐时按它认（实参表被别的趟改过、对不上时为空），否则按局部的寄存器名。
    /// </summary>
    private static SemanticExpression.RuntimeIntrinsic ProtocolCall(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out ImmutableArray<string> protocolRegisters)
    {
        var recorded = call.ArgumentRegisters is { IsDefault: false } aligned && aligned.Length == call.Arguments.Length
            ? aligned
            : default(ImmutableArray<string>);
        bool InVectorRegister(int index) =>
            IsVectorArgument(call.Arguments[index], recorded.IsDefault ? null : recorded[index], assignments);
        ImmutableArray<SemanticExpression> registers = [.. call.Arguments.Where((_, index) => !InVectorRegister(index))];
        // 与返回的调用的实参对齐的寄存器表。
        protocolRegisters = recorded.IsDefault
            ? default
            : [.. recorded.Where((_, index) => !InVectorRegister(index))];
        return registers.Length == call.Arguments.Length ? call : call with { Arguments = registers };
    }

    private bool TryPlanInvoker(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        ArgArrayStores argStores,
        out PlannedCall planned)
    {
        planned = default!;
        var protocolCall = ProtocolCall(call, assignments, out var protocolRegisters);
        var arguments = protocolCall.Arguments;
        var strippedTarget = TryStripInvokerTarget(protocolCall, assignments, lookup, out var protocol);
        if (strippedTarget)
        {
            arguments = protocol;
        }

        var traceInvoker = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1" && call.Name == "call.indirect";
        if (traceInvoker)
        {
            Console.Error.WriteLine($"[invoker] {SemanticDump.Expression(call)} 协议 {arguments.Length} 格 目标是 invoker：{strippedTarget}");
        }

        // 目标是 invoker_method 时协议是 (methodPointer, method, …)：RGCTX 解开之后 methodPointer（`load(method)`）也折成了同一个方法记号，
        // 第 0 格和第 1 格一模一样（UniTask 完全共享的 GetAwaiter 里 `invoker(WhenAll<…>, WhenAll<…>, null, args, &ret)`）：按第 1 格当 MethodInfo，
        // 第 0 格是方法指针、不是 this。
        var pointerIsMethod = strippedTarget
            && arguments.Length >= 5
            && SemanticDefinitions.StructurallyEqual(arguments[0], arguments[1]);
        var operandRegisters = !protocolRegisters.IsDefault && protocolRegisters.Length >= arguments.Length ? protocolRegisters[..arguments.Length] : default;
        int methodIndex;
        string usageName;
        TypeKey? methodTypeArgument;
        CallDispatch dispatch;
        // x1 是接收者（x2）vtable 槽里的 MethodInfo（完全共享体调形参 / 返回值带 T 的虚方法）：不是哪个 metadata usage，
        // 方法按接收者的静态类型和槽号定，是虚调用；绑定时就用这一个方法，不再按名字查重载。
        IReadOnlyList<DispatchMethodInfo>? pinned = null;
        if (strippedTarget
            && arguments.Length >= 5
            && resolver is IVirtualDispatchResolver vtableResolver
            && !TryFindMethodInfo(arguments, assignments, vtableResolver, lookup, out _, out _, out _, out _)
            && TryInvokerOperands(arguments, operandRegisters, 1, lookup, strippedTarget, out var vtableReceiver, out _, out _)
            && (VirtualDispatchFolding.VtableSlotMethod(arguments[1], vtableReceiver, t_declaring, assignments, vtableResolver)
                ?? VirtualDispatchFolding.VtableSlotMethodMerged(arguments[1], vtableReceiver, t_declaring, assignments, argStores.AllDefinitions, vtableResolver)) is { } slotMethod)
        {
            pinned = [slotMethod];
            methodIndex = 1;
            usageName = $"vtable:{slotMethod.Method}";
            methodTypeArgument = null;
            dispatch = CallDispatch.Virtual;
            if (traceInvoker)
            {
                Console.Error.WriteLine($"[invoker]   MethodInfo 是 {SemanticDump.Expression(vtableReceiver)} 的 vtable 槽：{slotMethod.Method}");
            }
        }
        // 同理经接口：x1 是 GetInterfaceInvokeDataFromVTable(接收者, 接口, 槽) 交回的调用数据里的 MethodInfo。
        else if (strippedTarget
            && arguments.Length >= 5
            && resolver is IVirtualDispatchResolver interfaceResolver
            && !TryFindMethodInfo(arguments, assignments, interfaceResolver, lookup, out _, out _, out _, out _)
            && TryInvokerOperands(arguments, operandRegisters, 1, lookup, strippedTarget, out var interfaceReceiver, out _, out _)
            && VirtualDispatchFolding.InterfaceSlotMethod(arguments[1], interfaceReceiver, t_declaring, assignments, interfaceResolver) is { } interfaceMethod)
        {
            pinned = [interfaceMethod];
            methodIndex = 1;
            usageName = $"interface:{interfaceMethod.Method}";
            methodTypeArgument = null;
            dispatch = CallDispatch.Interface;
            if (traceInvoker)
            {
                Console.Error.WriteLine($"[invoker]   MethodInfo 是 {SemanticDump.Expression(interfaceReceiver)} 的接口槽：{interfaceMethod.Method}");
            }
        }
        else if (arguments.Length < 4
            || !TryFindMethodInfo(
                arguments,
                assignments,
                resolver as IVirtualDispatchResolver,
                lookup,
                out methodIndex,
                out usageName,
                out methodTypeArgument,
                out dispatch))
        {
            if (traceInvoker)
            {
                Console.Error.WriteLine($"[invoker]   认不出 MethodInfo");
            }

            return false;
        }

        var isConstrainedCall = call.Operation == RuntimeOperation.ConstrainedCall
            || string.Equals(call.Name, "il2cpp_codegen_runtime_constrained_call", StringComparison.Ordinal)
            || IsConstrainedMethod(arguments[methodIndex], assignments);
        var isDelegateInvokeHelper = call.Operation == RuntimeOperation.DelegateInvoke
            || call.Name.StartsWith("il2cpp_codegen_delegate_invoke_", StringComparison.Ordinal);

        if (usageName.Contains("b__", StringComparison.Ordinal)
            || (methodIndex = pointerIsMethod && methodIndex == 0 ? 1 : methodIndex) > 2
            // 协议的第一格是方法指针。这里是托管对象：x0 是 this、x1 是隐藏 MethodInfo，后面几格是调用前 v 寄存器里的现场（sa DeadBody：`fmov s0, wzr` 之后的 `reader.ReadBlittable<Vector3>()`，被当成了对 v0 的调用）。
            // 方法来自约束调用 RGCTX 项或已绑定 ConstrainedCall 时是约束调用协议，第一格是被约束的类（<c>metadata.type::T</c>），不是 this。
            || methodIndex == 1
                && !pointerIsMethod
                && arguments[0].Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
                && !isConstrainedCall
                && !isDelegateInvokeHelper
            || !TryInvokerOperands(
                arguments,
                operandRegisters,
                methodIndex,
                lookup,
                strippedTarget,
                out var obj,
                out var argsPtr,
                out var ret,
                isConstrained: isConstrainedCall,
                isDelegateInvoke: isDelegateInvokeHelper))
        {
            if (traceInvoker)
            {
                Console.Error.WriteLine($"[invoker]   协议的几格对不上");
            }

            return false;
        }

        if (traceInvoker)
        {
            Console.Error.WriteLine($"[invoker]   方法 {usageName} obj={SemanticDump.Expression(obj)} args={SemanticDump.Expression(argsPtr)} ret={(ret is null ? "-" : SemanticDump.Expression(ret))}");
        }

        if (TryMetadataMethod(argsPtr, assignments, out _, out _)
            || ret is { } retSlot && TryMetadataMethod(retSlot, assignments, out _, out _)
            || IsFloatLike(obj)
            || IsFloatLike(argsPtr)
            || ret is { } retValue && IsFloatLike(retValue)
            || IsMetadataUsage(obj))
        {
            return false;
        }

        var raw = ReadArgArray(argsPtr, call, assignments, argStores, out var argSlots, out var argPointers);
        // 标量栈槽前递（ScalarAddressSlotFolding）在早趟把 1 元 args[]（`void* args[] = { arg0, ... }`）的地址直接折成了首元素本身（如 `reader:ref IDataReader`）：
        // 此时栈槽表里已无 args[] 写，只要 argsPtr 是非零、非帧地址且已具具体托管/标量类型的表达式，就把它作为单实参候选。
        if (raw.IsDefaultOrEmpty
            && IsScalarForwardedArg(argsPtr, assignments))
        {
            raw = [argsPtr];
        }
        if (traceInvoker)
        {
            Console.Error.WriteLine($"[invoker]   args[] = [{string.Join(", ", raw.Select(SemanticDump.Expression))}]");
        }

        // il2cpp_codegen_runtime_constrained_call(type, constrainedMethod, boxBuffer, objBuffer, args, retVal)：末三格同 Invoker，
        // 但 obj 是「那颗 T 的地址」（值类型指数据、引用类型指那个引用），被调的一律是实例方法（constrained. T callvirt）。
        // 方法来自约束调用 RGCTX 项时就是这个协议：接收者取 objBuffer 指着的值，候选只留实例方法——按名字解析时
        // Object.Equals(object) 与静态 Object.Equals(object, object) 都能吃下 [obj, item]，判成歧义后掉进直接 ABI，写成了
        // `object.Equals(objA, &array[i])`（g3 Dreamteck ArrayUtility.Contains<T> 的 `array[i].Equals(item)`）。
        if (isConstrainedCall)
        {
            var constrainedType = ConstrainedReceiverType(arguments[0], assignments, call.Evidence);
            var receiver = BuildConstrainedReceiver(obj, constrainedType, assignments, call.Evidence);
            if (!TryBind(usageName, raw.Insert(0, receiver), assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: true))
            {
                return false;
            }

            planned = planned with { Dispatch = CallDispatch.Virtual, StructureReturn = ret, ConsumedArgSlots = argSlots, InvokerResult = ret is not null };
            return true;
        }

        var usageInstance = UsageInstanceOf(arguments, usageName, assignments);
        var signatures = lookup as IInstanceFieldLookup;
        // 绑上的实参用到了 args[] 的每一格时，那几格只为这次调用而写（WithoutConsumedArgArrays 删掉它们）；
        // 去掉了和返回格重叠的、或缩短了才绑上的，说不清哪几格归这次调用，不删。
        bool usedEverySlot;
        if (usageName.Contains("[0x", StringComparison.Ordinal) || pinned is not null)
        {
            // 方法定死了（usage 带 token，或按 vtable 槽定的）：args[] 就是按形参顺序排的那几格，读多了的格子（返回缓冲的拷贝……）只会在后面。
            // 从全长往短试前缀，第一个绑得上的就是；不按「和返回格重叠」丢格——void 方法的返回寄存器里常是最后一个实参
            // （Mirror SyncList.AddOperation 调 `Callback.Invoke(op, itemIndex, oldItem, newItem)`，x4 = newItem 的数据指针），
            // 丢掉那一格，读多出来的 itemIndex 那格就顶上来当了 newItem（C20 起一直这样，静默错码）。
            var length = raw.Length;
            while (length >= 0
                && !TryBindInvokerUsers(usageName, obj, raw[..length], assignments, resolver, abi, call.Evidence, out planned, signatures, usageInstance, pinned))
            {
                length--;
            }

            if (length < 0)
            {
                if (traceInvoker)
                {
                    Console.Error.WriteLine($"[invoker]   方法定死了，args[] 的前缀都绑不上 {usageName}");
                }

                return false;
            }

            usedEverySlot = length == raw.Length || IsSharedReturnSlot(raw, raw[..length], ret, planned, assignments);
        }
        else
        {
            // Invoker 的 ret 格不是用户实参：FromJson<T>(json) 若把返回缓冲收进
            // args[] 会误绑 FromJson(string, Type)。void 方法的 ret 寄存器却常是
            // 最后一个用户值（set_Item 的 T*），先按「丢掉重叠」绑，失败再保留原槽。
            var user = ret is { } returned
                ? WithoutOverlappingSlot(raw, returned, assignments)
                : raw;
            usedEverySlot = user.Length == raw.Length;
            if (!TryBindInvokerUsers(usageName, obj, user, assignments, resolver, abi, call.Evidence, out planned, signatures, usageInstance, pinned))
            {
                if (user.Length == raw.Length
                    || !TryBindInvokerUsers(usageName, obj, raw, assignments, resolver, abi, call.Evidence, out planned, signatures, usageInstance, pinned))
                {
                    if (traceInvoker)
                    {
                        Console.Error.WriteLine($"[invoker]   按 {user.Length} / {raw.Length} 个实参都绑不上 {usageName}");
                    }

                    return false;
                }
            }
            else if (!usedEverySlot && IsSharedReturnSlot(raw, user, ret, planned, assignments))
            {
                usedEverySlot = true;
            }
        }

        planned = planned with
        {
            Dispatch = arguments[0] is SemanticExpression.RuntimeIntrinsic type
                && type.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    ? CallDispatch.Virtual
                    : dispatch is not CallDispatch.Direct
                        ? dispatch
                        : planned.Dispatch == CallDispatch.Direct
                            ? CallDispatch.Recovered
                            : planned.Dispatch
        };
        if (methodTypeArgument is { } argument)
        {
            planned = planned with
            {
                Method = planned.Method with { GenericArguments = [argument] }
            };
        }

        if (ret is { } retPtr)
        {
            planned = planned with { StructureReturn = retPtr, InvokerResult = true };
        }

        if (usedEverySlot)
        {
            planned = planned with { ConsumedArgSlots = argSlots };
        }

        planned = WithByRefPointers(planned, raw, argPointers);
        return true;
    }

    /// <summary>
    /// 按引用的形参（ref / out）：生成代码的 invoker 对指针类型的实参不再取址（<c>void* params[] = { p1, p2 }</c>），args[] 里那一格
    /// 放的就是变量的地址，不是指向值的指针。按值实参那样解一层就读成了那一格此刻的值：spine <c>OrderedDictionary.Contains</c>（完全共享）的
    /// <c>dictionary.TryGetValue(item.Key, out index)</c> 成了 <c>TryGetValue(item.Key, 0)</c>，随后的 <c>values[index]</c> 成了 <c>values[0]</c>。
    /// 绑定之后按形参类型把这几格换回 args[] 里原样的地址（按引用对回是哪一格：绑定可能去掉了与返回格重叠的那格、或只用了前缀）。
    /// </summary>
    private static PlannedCall WithByRefPointers(
        PlannedCall planned,
        ImmutableArray<SemanticExpression> unwrapped,
        ImmutableArray<SemanticExpression> pointers)
    {
        if (planned.ParameterTypes.IsDefaultOrEmpty
            || pointers.IsDefaultOrEmpty
            || pointers.Length != unwrapped.Length
            || !planned.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))
        {
            return planned;
        }

        var arguments = planned.Arguments.ToBuilder();
        for (var index = 0; index < Math.Min(arguments.Count, planned.ParameterTypes.Length); index++)
        {
            if (planned.ParameterTypes[index] is not TypeConstraint.ManagedByRef)
            {
                continue;
            }

            var slot = index < unwrapped.Length && ReferenceEquals(unwrapped[index], arguments[index])
                ? index
                : unwrapped.IndexOf(arguments[index], 0, ReferenceEqualityComparer.Instance);
            if (slot >= 0)
            {
                arguments[index] = pointers[slot];
            }
        }

        return planned with { Arguments = arguments.ToImmutable() };
    }

    /// <summary>
    /// Invoker 协议的几格（methodPointer、method、obj、args、ret）全是指针，走通用寄存器。SIMD 寄存器里的东西都不在这套协议里，
    /// 按位置对之前先剥掉：降层给还没解出目标的间接调用留下的 clobber（可能是虚 setter 的 float 实参），
    /// 以及调用前 v0… 里还活着的现场（上一段整块拷贝用的 q0–q2）。后一种留着会占三格：sa PedAI.GetClosestPathNodeToWalk 的
    /// <c>bl EqualityComparer&lt;PathNode&gt;.get_Default</c>（x0 是隐藏的 MethodInfo）被对成 <c>(method, obj = v0, args = v1, ret = v2)</c>，
    /// 调用带上了一个假的 sret（v2），那次 16 字节的读因此删不掉，输出里多一句 <c>int linkCount = x.Item1.LinkCount;</c>。
    /// </summary>
    private static bool IsVectorArgument(
        SemanticExpression argument,
        string? register,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        register is ['v', ..]
        || VirtualDispatchFolding.IsSimdRegister(argument)
        || IsVectorClobber(argument, assignments);

    private static bool IsVectorClobber(SemanticExpression argument, IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        argument is SemanticExpression.Local local
        && assignments.TryGetValue(local.Id, out var defined)
        && defined is SemanticExpression.Unknown { Reason: var reason }
        && reason.StartsWith("调用破坏了 caller-saved 寄存器 v", StringComparison.Ordinal);

    /// <summary>
    /// 静态 invoker 的 <c>obj</c> 是 nullptr，不能插进用户实参。
    /// </summary>
    private bool TryBindInvokerUsers(
        string usageName,
        SemanticExpression obj,
        ImmutableArray<SemanticExpression> user,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        out PlannedCall planned,
        IInstanceFieldLookup? fields = null,
        MethodKey? usageInstance = null,
        IReadOnlyList<DispatchMethodInfo>? pinned = null)
    {
        if (IsInvokerNullObject(obj))
        {
            return TryBind(usageName, user, assignments, resolver, abi, evidence, out planned, fields: fields, usageInstance: usageInstance, pinned: pinned);
        }

        // invoker 带着实例对象调构造（完全共享里 `new WhenAllPromise<T1, T2>(task1, task2)`：先分配，再经 invoker 调 .ctor，obj 就是新对象）：
        // 绑成对它的 .ctor 调用，分配折叠再收成 `new T(args)`。
        // 非空 obj 绑不上时只允许退回静态候选（按 libil2cpp RuntimeInvoker 协议，实例方法的 obj 必为 this，
        // 绝不可把 obj 丢掉并将 args[0] 错位成接收者，如 `token.GetResult((short)retBuf)`）。
        var instancePrefix = user.Insert(0, obj);
        return TryBind(usageName, instancePrefix, assignments, resolver, abi, evidence, out planned, fields: fields, allowConstructors: true, usageInstance: usageInstance, pinned: pinned)
            || TryBind(usageName, user, assignments, resolver, abi, evidence, out planned, fields: fields, staticOnly: true, usageInstance: usageInstance, pinned: pinned);
    }

    /// <summary>
    /// libil2cpp 的 Invoker 对静态方法把 <c>obj</c> 写成空指针，不是用户实参。
    /// </summary>
    private static bool IsInvokerNullObject(SemanticExpression obj) =>
        obj is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(obj, out var value) && value == 0;

    /// <summary>
    /// AAPCS64 没用完的 GPR 会把 TLS / 金丝雀 / 隐藏 MethodInfo 带进下一次
    /// <c>bl</c>。那不是源码实参：<c>FromJson&lt;T&gt;(json)</c> 会被收成
    /// <c>FromJson(json, load(tpidr, 40))</c>。
    /// </summary>
    /// <summary>
    /// AAPCS64 的 this 在 x0。算完 <c>entries[i]</c> 之后 x0 还是数组，随后
    /// <c>blr</c> 的隐藏 MethodInfo 已经钉死用户方法（<c>get_Layer</c> /
    /// <c>get_gameObject</c>）。数组不能当那些方法的 this——那是 leftover，
    /// 真正的接收者是后面那个已类型化的元素。
    /// </summary>
    private static ImmutableArray<SemanticExpression> DropLeadingArrayLeftovers(
        ImmutableArray<SemanticExpression> prefix,
        DispatchMethodInfo candidate,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (candidate.IsStatic == true
            || ManagedArrayType.IsArrayApi(candidate.Method.DeclaringType))
        {
            return prefix;
        }

        return DropLeadingArrayLeftovers(prefix, candidate.Method.DeclaringType.FullName, assignments);
    }

    private static ImmutableArray<SemanticExpression> DropLeadingArrayLeftovers(
        ImmutableArray<SemanticExpression> prefix,
        string declaringFullName,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (prefix.IsDefaultOrEmpty || LooksLikeArrayApi(declaringFullName))
        {
            return prefix;
        }

        var index = 0;
        while (index < prefix.Length && IsArrayLeftoverThis(prefix[index], assignments))
        {
            index++;
        }

        if (index == 0
            || index >= prefix.Length
            || IsMetadataUsage(prefix[index])
            || Unwrap(prefix[index], assignments) is SemanticExpression.Constant)
        {
            return prefix;
        }

        return prefix.RemoveRange(0, index);
    }

    private static bool IsArrayLeftoverThis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return ManagedArrayType.IsArray(current.Type)
            || ManagedArrayType.IsArray(expression.Type)
            || TypeKeyOf(current) is { } type && ManagedArrayType.IsArray(type);
    }

    private static bool LooksLikeArrayApi(string? fullName)
    {
        if (string.IsNullOrEmpty(fullName))
        {
            return false;
        }

        var name = fullName;
        var dot = name.LastIndexOf('.');
        if (dot >= 0)
        {
            name = name[(dot + 1)..];
        }

        return ManagedArrayType.RankOf(name) >= 1
            || name is "Array" or "Object";
    }

    private static TypeKey? TypeKeyOf(SemanticExpression expression) =>
        expression.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => type,
            TypeConstraint.ManagedByRef { Type: { } type } => type,
            TypeConstraint.ManagedValue { Type: { } type } => type,
            _ => null
        };

    private static ImmutableArray<SemanticExpression> WithoutCompilerLeftoverArguments(
        ImmutableArray<SemanticExpression> prefix,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (prefix.IsDefaultOrEmpty)
        {
            return prefix;
        }

        var kept = prefix;
        while (kept.Length > 0 && IsCompilerLeftoverArgument(kept[^1], assignments))
        {
            kept = kept.RemoveAt(kept.Length - 1);
        }

        return kept;
    }

    private static bool IsCompilerLeftoverArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic intrinsic)
            {
                if (intrinsic.Name is "arm64.mrs" or "stack_chk" or "stack_chk_guard"
                    or "runtime.methodinfo" or "runtime.shared_return")
                {
                    return true;
                }

                if (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                    && intrinsic.Arguments.Length >= 1)
                {
                    current = intrinsic.Arguments[0];
                    continue;
                }
            }

            return false;
        }

        return false;
    }

    /// <summary>
    /// 返回类型是共享形（FGS 的 T）的方法，本机签名多一个隐藏的 <c>il2cppRetVal</c>：IL2CPP 把返回缓冲也放进 <c>args[形参个数]</c>（它的 invoker 从那一格取），
    /// ret 寄存器里是同一枚指针（Mirror SnapshotInterpolation.GetFirstSecondAndDelta 调 <c>IList&lt;T&gt;.get_Item</c>：<c>stp &amp;index, buf, [args]; x4 = buf</c>）。
    /// 绑上的实参之外只多出末尾这一格、装的就是 ret 时，args[] 的每一格仍都归这次调用；不认的话那几次写留着，缓冲地址看着像存进了内存，
    /// 完全共享的值折叠因此整颗放弃（<c>_ = values[0]; memcpy(first, buf, size)</c>）。
    /// </summary>
    private static bool IsSharedReturnSlot(
        ImmutableArray<SemanticExpression> raw,
        ImmutableArray<SemanticExpression> bound,
        SemanticExpression? ret,
        PlannedCall planned,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        ret is not null
        && !raw.IsDefaultOrEmpty
        && bound.Length == raw.Length - 1
        && SameStored(raw[^1], ret, assignments)
        && planned.ReturnType is { } returned
        && !IsVoid(returned)
        && IndirectResultAbi.MayReturnIndirectly(returned);

    private static ImmutableArray<SemanticExpression> WithoutOverlappingSlot(
        ImmutableArray<SemanticExpression> values,
        SemanticExpression ret,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (values.IsDefaultOrEmpty)
        {
            return values;
        }

        var kept = values.Where(value => !SameStored(value, ret, assignments)).ToImmutableArray();
        return kept.Length == values.Length ? values : kept;
    }

    /// <summary>
    /// <c>call.indirect(methodPointer, method, obj, args, ret?, load(method, invoker))</c>：
    /// 末格是画像里的 <c>invoker_method</c> 位移，前面是 Invoker ABI 寄存器。
    /// 没有画像时只认指针宽的 +8 / +16——2020 的 name 也在 +16，但没人会对
    /// <c>method-&gt;name</c> 做 blr。
    /// </summary>
    private bool TryStripInvokerTarget(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup,
        out ImmutableArray<SemanticExpression> protocol)
    {
        protocol = call.Arguments;
        if (call.Name != "call.indirect"
            || call.Arguments.Length < 5
            || !TryMethodInfoFieldLoad(
                call.Arguments[^1],
                assignments,
                lookup,
                out var targetBase,
                out var targetOffset))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1" && call.Name == "call.indirect" && call.Arguments.Length >= 5)
            {
                Console.Error.WriteLine($"[invoker]   末格不是 MethodInfo 的字段读：{SemanticDump.Expression(call.Arguments[^1])} 定义 {(call.Arguments[^1] is SemanticExpression.Local last && assignments.TryGetValue(last.Id, out var lastDefinition) ? SemanticDump.Expression(lastDefinition) : "-")}");
            }

            return false;
        }

        if (lookup?.MethodInfoInvokerMethodDisplacement is { } invoker
            && targetOffset != invoker)
        {
            return false;
        }

        if (lookup?.MethodInfoInvokerMethodDisplacement is null
            && targetOffset is not (8 or 16))
        {
            return false;
        }

        // RGCTX 解开的方法记号已经把「再读一次 methodPointer」剥了进去（RgctxTypeFolding.PeelMethodPointerLoad）：第 0 格就是那个记号本身。
        // 调的是 x1 那个 MethodInfo 的 invoker_method，这本身就定了是 Invoker 协议。x0 的方法指针只是旁证：守卫后面 klass 是 φ（类初始化调用的结果 /
        // 原 klass）时，x1 那条 RGCTX 链这一趟还解不开，x0 却已被折成方法记号，两边认不出同根——以前因此不认，按「从末尾倒数」取格，
        // 把 blr 的目标当成了 ret，obj 错成 args 数组（UniTask WhenAny 续延里 `default(Awaiter).GetResult()`）。
        if (!SameMethodInfoRoot(call.Arguments[1], targetBase, assignments))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1")
            {
                Console.Error.WriteLine($"[invoker]   末格 = load({SemanticDump.Expression(targetBase)}, {targetOffset})，x1 不是它：不是 Invoker 协议");
            }

            return false;
        }

        protocol = call.Arguments.RemoveAt(call.Arguments.Length - 1);
        return true;
    }

    private static SemanticExpression BuildConstrainedReceiver(
        SemanticExpression obj,
        TypeConstraint constrainedType,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence)
    {
        // 1. obj 已经恢复为同定义的值类型局部/表达式，直接作接收者。
        if (obj.Type is TypeConstraint.ManagedValue { Type: var objType }
            && constrainedType is TypeConstraint.ManagedValue { Type: var targetType }
            && TypeKey.SameDefinition(objType, targetType))
        {
            return obj;
        }

        // 2. obj 是取地址表达式 `&target`（如 `&stateMachine`），直接解引用为 `target`，绝不包合成 `load.unknown(&target)`。
        var unwrapped = Unwrap(obj, assignments);
        if (unwrapped is SemanticExpression.Unary { Operator: "&" or "address_of", Operand: var target })
        {
            return target;
        }

        // 3. obj 是托管 ref 形参/引用（如 `AsyncTaskMethodBuilder.Start<TStateMachine>(ref TStateMachine stateMachine)`）：
        // 在 C# 语义里 ref T 本身就是实例调用接收者，绝不再包一层 `load.unknown(stateMachine)`。
        if (obj.Type is TypeConstraint.ManagedByRef { Type: var byRefType }
            && (obj is SemanticExpression.Parameter
                || constrainedType is TypeConstraint.Unknown
                || (byRefType is { } elemVal
                    && constrainedType is TypeConstraint.ManagedValue { Type: var reqVal }
                    && TypeKey.SameDefinition(elemVal, reqVal))))
        {
            return obj;
        }

        // 4. obj 是静态栈帧上的具体值类型地址（例如 `sp#0 - 80`，内联 `Start<TStateMachine>` 里的 `&stateMachine`）：
        // `constrained. T callvirt` 按地址传 this（会就地修改结构体字段，如 `MoveNext()` 写 `__1__state`/`__t__builder`）；
        // 绝不能包成只读的 `load.unknown<T>(sp - 80)`——那样既会让 StackSlotForwarding 误以为槽未被调用修改而前递旧值（静默错码），
        // 也会让 FrameVariableRecovery 看不见帧地址接收者！直接保留帧地址并标为 `ManagedByRef(T)`。
        // 动态 FGS alloca（`sp - aligned(sizeof(T))`）不是固定帧位移，`AddressForm.IsFrame` 为 false，照常留给 FullySharedValueFolding。
        if (constrainedType is TypeConstraint.ManagedValue { Type: var frameStructType }
            && Analyst.AddressForm.Of(obj, assignments) is { IsFrame: true })
        {
            var byRef = new TypeConstraint.ManagedByRef(frameStructType, evidence);
            return obj switch
            {
                SemanticExpression.Local loc => loc with { Type = byRef },
                SemanticExpression.Binary bin => bin with { Type = byRef },
                SemanticExpression.RuntimeIntrinsic intr => intr with { Type = byRef },
                _ => obj
            };
        }

        // 5. 若被约束类型未解析（例如纯合成测试未标 metadata.type 载荷）且 obj 本身已是局部/形参，直接沿用 obj，避免包一层无意义的 load.unknown<Unknown>(obj)。
        if (constrainedType is TypeConstraint.Unknown && obj is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return obj;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [obj],
            constrainedType,
            evidence);
    }

    private static bool TryInvokerOperands(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<string> registers,
        int methodIndex,
        IStaticFieldLookup? lookup,
        bool strippedTarget,
        out SemanticExpression obj,
        out SemanticExpression argsPtr,
        out SemanticExpression? ret,
        bool isConstrained = false,
        bool isDelegateInvoke = false)
    {
        obj = default!;
        argsPtr = default!;
        ret = null;
        // 优先信任画像显式给出的 MethodInfoInvokerHasReturnPointer（Unity 2021.1 有 virtualMethodPointer 但无独立 ret 指针）。
        var hasReturn = lookup?.MethodInfoInvokerHasReturnPointer
            ?? (lookup?.MethodInfoVirtualMethodPointerDisplacement is not null
                || lookup is null
                || strippedTarget && arguments.Length >= 5);

        // Unity 6000.3–6000.4 受限调用协议：
        // il2cpp_codegen_runtime_constrained_call(x0=type, x1=constrainedMethod, x2=boxBuffer, x3=objBuffer, x4=args, x5=retVal)
        // 严禁按末尾倒数把 x2=boxBuffer 错抓成 objBuffer！
        if (isConstrained)
        {
            if (!registers.IsDefault
                && registers.IndexOf("x3") is var constrainedObjAt and >= 0
                && registers.IndexOf("x4") is var constrainedArgsAt and >= 0)
            {
                obj = arguments[constrainedObjAt];
                argsPtr = arguments[constrainedArgsAt];
                ret = registers.IndexOf("x5") is var constrainedRetAt and >= 0
                    ? arguments[constrainedRetAt]
                    : null;
                return true;
            }

            if (arguments.Length >= methodIndex + 5)
            {
                obj = arguments[methodIndex + 2];
                argsPtr = arguments[methodIndex + 3];
                ret = arguments[methodIndex + 4];
                return true;
            }

            // void 受限调用若调用点省略死 x5（retVal=null），共 5 格：[type, method, boxBuffer, objBuffer, args]
            if (arguments.Length == methodIndex + 4)
            {
                obj = arguments[methodIndex + 2];
                argsPtr = arguments[methodIndex + 3];
                ret = null;
                return true;
            }

            return false;
        }

        // Unity 6000.6 外联委托分派助手：
        // il2cpp_codegen_delegate_invoke_*(x0=methodPtr, x1=method, x2=thisPtr, x3=args, x4=result)
        if (isDelegateInvoke)
        {
            if (!registers.IsDefault
                && registers.IndexOf("x2") is var delObjAt and >= 0
                && registers.IndexOf("x3") is var delArgsAt and >= 0)
            {
                obj = arguments[delObjAt];
                argsPtr = arguments[delArgsAt];
                ret = registers.IndexOf("x4") is var delRetAt and >= 0 ? arguments[delRetAt] : null;
                return true;
            }

            if (arguments.Length >= methodIndex + 4)
            {
                obj = arguments[methodIndex + 1];
                argsPtr = arguments[methodIndex + 2];
                ret = arguments[methodIndex + 3];
                return true;
            }

            if (arguments.Length == methodIndex + 3)
            {
                obj = arguments[methodIndex + 1];
                argsPtr = arguments[methodIndex + 2];
                ret = null;
                return true;
            }

            return false;
        }

        // 目标已认出是 invoker_method：寄存器是定的（x0 方法指针、x1 method、x2 obj、x3 args、x4 ret），按实参表记下的寄存器取。
        // 从末尾倒着数会被调用前残留的 v 寄存器（未绑定的 live-in）挤错一格：obj 成了 args 那个 0，ret 成了 v0。
        // 没有寄存器表（实参表被改过）时按位置说不清——被丢掉的未写寄存器会让后面的格前移——照旧倒着数。
        if (strippedTarget
            && hasReturn
            && methodIndex == 1
            && !registers.IsDefault
            && registers.IndexOf("x2") is var objectAt and >= 0
            && registers.IndexOf("x3") is var argumentsAt and >= 0
            && registers.IndexOf("x4") is var returnAt and >= 0)
        {
            obj = arguments[objectAt];
            argsPtr = arguments[argumentsAt];
            ret = arguments[returnAt];
            return true;
        }

        if (hasReturn
            && arguments.Length >= methodIndex + 4
            && methodIndex < arguments.Length - 2)
        {
            obj = arguments[^3];
            argsPtr = arguments[^2];
            ret = arguments[^1];
            return true;
        }

        if (!hasReturn
            && arguments.Length >= methodIndex + 3
            && methodIndex < arguments.Length - 1)
        {
            obj = arguments[^2];
            argsPtr = arguments[^1];
            return true;
        }

        if (lookup is null
            && arguments.Length >= 4
            && methodIndex < arguments.Length - 1)
        {
            obj = arguments[^2];
            argsPtr = arguments[^1];
            return true;
        }

        return false;
    }

    private static bool TryMethodInfoFieldLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup,
        out SemanticExpression methodInfo,
        out long offset,
        int depth = 0)
    {
        methodInfo = default!;
        offset = 0;
        if (depth >= 16)
        {
            return false;
        }

        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            && lane is >= 0 and <= 1024)
        {
            // ldp 两个指针：part 1 是下一格。MethodInfo 字段全是指针宽。
            // load.compound_part(load(MI, 8), 1) → MI+16 = 2021+ 的 invoker_method。
            var laneBytes = lookup?.PointerSize is > 0 and <= 8
                ? lookup.PointerSize.Value
                : 8;
            var laneOffset = lane * laneBytes;
            if (TryMethodInfoFieldLoad(
                    part.Arguments[0],
                    assignments,
                    lookup,
                    out methodInfo,
                    out var inner,
                    depth + 1))
            {
                if (inner > long.MaxValue - laneOffset)
                {
                    return false;
                }

                offset = inner + laneOffset;
                return true;
            }

            methodInfo = Unwrap(part.Arguments[0], assignments);
            offset = laneOffset;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        methodInfo = load.Arguments[0];
        if (load.Arguments.Length < 2)
        {
            return true;
        }

        return SemanticConstants.TryInt64(load.Arguments[1], out offset);
    }

    private bool SameMethodInfoRoot(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (left is SemanticExpression.Local rawLeft
            && right is SemanticExpression.Local rawRight
            && rawLeft.Id == rawRight.Id)
        {
            return true;
        }

        var a = Unwrap(left, assignments);
        var b = Unwrap(right, assignments);
        if (a is SemanticExpression.Local leftLocal
            && b is SemanticExpression.Local rightLocal
            && leftLocal.Id == rightLocal.Id)
        {
            return true;
        }

        if (a is SemanticExpression.Call leftCall
            && b is SemanticExpression.Call rightCall
            && leftCall.Method is { } leftKey
            && rightCall.Method is { } rightKey
            && string.Equals(UsageNameOf(leftKey), UsageNameOf(rightKey), StringComparison.Ordinal))
        {
            return true;
        }

        return TryMetadataMethod(left, assignments, out var leftName, out _)
            && TryMetadataMethod(right, assignments, out var rightName, out _)
            && string.Equals(leftName, rightName, StringComparison.Ordinal);
    }

    private sealed record ConstrainedCallPrep(
        int TargetLocalId,
        bool IsStatic,
        SemanticExpression TypeArg,
        SemanticExpression MethodArg,
        SemanticExpression? ObjBufferArg,
        SemanticExpression DataBufferArg,
        SemanticExpression? BoxBufferArg);

    private sealed record ArgArrayStores(
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> ByLocal,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> ByAddress,
        IReadOnlyDictionary<SemanticExpression, Dictionary<(int Base, long Offset), SemanticExpression>> Visible,
        long PointerSize,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? AllDefinitions = null,
        IReadOnlyDictionary<int, ConstrainedCallPrep>? ConstrainedPreps = null,
        HashSet<int>? ConsumedConstrainedPreps = null);

    private static Dictionary<int, ConstrainedCallPrep> CollectConstrainedPreps(SemanticMethod method)
    {
        var preps = new Dictionary<int, ConstrainedCallPrep>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic intr
                })
            {
                continue;
            }

            var isInstancePrep = intr.Operation == RuntimeOperation.ConstrainedCallData
                || string.Equals(intr.Name, "il2cpp_codegen_get_runtime_constrained_call_data", StringComparison.Ordinal);
            var isStaticPrep = intr.Operation == RuntimeOperation.StaticConstrainedCallData
                || string.Equals(intr.Name, "il2cpp_codegen_get_runtime_static_constrained_call_data", StringComparison.Ordinal);

            if (isInstancePrep && intr.Arguments.Length >= 4)
            {
                preps[target.Id] = new ConstrainedCallPrep(
                    target.Id,
                    IsStatic: false,
                    TypeArg: intr.Arguments[0],
                    MethodArg: intr.Arguments[1],
                    ObjBufferArg: intr.Arguments[2],
                    DataBufferArg: intr.Arguments[3],
                    BoxBufferArg: intr.Arguments.Length >= 5 ? intr.Arguments[4] : null);
            }
            else if (isStaticPrep && intr.Arguments.Length >= 3)
            {
                preps[target.Id] = new ConstrainedCallPrep(
                    target.Id,
                    IsStatic: true,
                    TypeArg: intr.Arguments[0],
                    MethodArg: intr.Arguments[1],
                    ObjBufferArg: null,
                    DataBufferArg: intr.Arguments[2],
                    BoxBufferArg: null);
            }
        }

        return preps;
    }

    private bool TryPlanConstrainedCallData(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        ArgArrayStores argStores,
        out PlannedCall planned)
    {
        planned = default!;
        if (call.Name != "call.indirect"
            || argStores.ConstrainedPreps is not { Count: > 0 } preps
            || call.Arguments.Length < 1)
        {
            return false;
        }

        // 直接间接调用：末格是 get_runtime_[static_]constrained_call_data 返回的 Il2CppMethodPointer；
        // 或经 invoker_method 间接调用：x0（arguments[0]）是该指针。
        ConstrainedCallPrep? prep = null;
        var invokedViaTarget = false;
        if (call.Arguments[^1] is SemanticExpression.Local targetLocal && preps.TryGetValue(targetLocal.Id, out var directPrep))
        {
            prep = directPrep;
            invokedViaTarget = true;
        }
        else if (call.Arguments.Length >= 5 && call.Arguments[0] is SemanticExpression.Local ptrLocal && preps.TryGetValue(ptrLocal.Id, out var invokerPrep))
        {
            prep = invokerPrep;
        }

        if (prep is null
            || !TryMetadataMethod(prep.MethodArg, assignments, out var usageName, out var methodTypeArgument))
        {
            return false;
        }

        ImmutableArray<SemanticExpression> userArgs;
        SemanticExpression? structureReturn = null;
        ImmutableArray<(int Base, long Offset)> consumedSlots = default;
        if (invokedViaTarget)
        {
            // 直接调用形态：
            // - 实例：ptr(callData.thisPtr, userArgs..., callData.method)
            // - 静态：ptr(userArgs..., resolvedMethod)
            var callArgs = call.Arguments.RemoveAt(call.Arguments.Length - 1);
            // 去掉末尾指向 DataBuffer 的 MethodInfo 读（callData.method 或 *resolvedMethod）
            if (callArgs.Length > 0 && ReferencesBuffer(callArgs[^1], prep.DataBufferArg, assignments))
            {
                callArgs = callArgs.RemoveAt(callArgs.Length - 1);
            }

            if (!prep.IsStatic && callArgs.Length > 0 && ReferencesBuffer(callArgs[0], prep.DataBufferArg, assignments))
            {
                callArgs = callArgs.RemoveAt(0);
            }

            userArgs = callArgs;
        }
        else
        {
            // invoker 形态：invoker(ptr, method, thisPtr, args, retVal, invokerTarget)
            var argsPtr = call.Arguments[3];
            structureReturn = call.Arguments.Length >= 6 ? call.Arguments[4] : null;
            userArgs = ReadArgArray(argsPtr, call, assignments, argStores, out consumedSlots, out _);
            if (userArgs.IsDefaultOrEmpty && IsScalarForwardedArg(argsPtr, assignments))
            {
                userArgs = [argsPtr];
            }
        }

        if (prep.IsStatic)
        {
            if (!TryBind(usageName, userArgs, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: false))
            {
                return false;
            }

            planned = planned with
            {
                Dispatch = CallDispatch.Direct,
                StructureReturn = structureReturn,
                ConsumedArgSlots = consumedSlots,
                InvokerResult = structureReturn is not null
            };
            argStores.ConsumedConstrainedPreps?.Add(prep.TargetLocalId);
            return true;
        }

        var constrainedType = ConstrainedReceiverType(prep.TypeArg, assignments, call.Evidence);
        var receiver = BuildConstrainedReceiver(prep.ObjBufferArg!, constrainedType, assignments, call.Evidence);
        if (!TryBind(usageName, userArgs.Insert(0, receiver), assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: true))
        {
            return false;
        }

        planned = planned with
        {
            Dispatch = CallDispatch.Virtual,
            StructureReturn = structureReturn,
            ConsumedArgSlots = consumedSlots,
            InvokerResult = structureReturn is not null
        };
        argStores.ConsumedConstrainedPreps?.Add(prep.TargetLocalId);
        return true;
    }

    private static bool ReferencesBuffer(
        SemanticExpression candidate,
        SemanticExpression buffer,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var unwrapped = Unwrap(candidate, assignments);
        if (unwrapped is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var ptr, ..] })
        {
            unwrapped = Unwrap(ptr, assignments);
        }

        var buf = Unwrap(buffer, assignments);
        if (SemanticDefinitions.StructurallyEqual(unwrapped, buf))
        {
            return true;
        }

        if (unwrapped is SemanticExpression.Binary { Operator: "+" or "add", Left: var l }
            && SemanticDefinitions.StructurallyEqual(Unwrap(l, assignments), buf))
        {
            return true;
        }

        return false;
    }

    private static SemanticMethod DropSpentConstrainedPreps(SemanticMethod method, IReadOnlySet<int> consumedLocals)
    {
        var reads = new Dictionary<int, int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(stmt);
            foreach (var expr in walked)
            {
                if (expr is SemanticExpression.Local loc)
                {
                    reads[loc.Id] = reads.GetValueOrDefault(loc.Id) + 1;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && consumedLocals.Contains(target.Id)
                    && reads.GetValueOrDefault(target.Id) == 0)
                {
                    changed = true;
                    continue;
                }

                builder.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static ArgArrayStores CollectArgArrayStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup)
    {
        var pointerSize = lookup?.PointerSize is > 0 and <= 8
            ? lookup.PointerSize.Value
            : 8L;
        var slots = new Dictionary<int, Dictionary<int, SemanticExpression>>();
        var addresses = new Dictionary<(int Base, long Offset), SemanticExpression>();
        var visible = new Dictionary<SemanticExpression, Dictionary<(int Base, long Offset), SemanticExpression>>(
            ReferenceEqualityComparer.Instance);
        var blockWrites = new Dictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>>();
        var callsInBlock = new Dictionary<int, List<(SemanticExpression Site, Dictionary<(int Base, long Offset), SemanticExpression> Prefix)>>();
        foreach (var block in method.Blocks)
        {
            var prefix = new Dictionary<(int Base, long Offset), SemanticExpression>();
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && store.Name is "store.unknown" or "store.compound")
                {
                    foreach (var (baseId, offset, value) in EnumerateArgStores(store, assignments, pointerSize))
                    {
                        prefix[(baseId, offset)] = value;
                        addresses[(baseId, offset)] = value;
                        if (offset >= 0 && IsPointerAligned(offset, pointerSize))
                        {
                            if (!slots.TryGetValue(baseId, out var bySlot))
                            {
                                bySlot = [];
                                slots[baseId] = bySlot;
                            }

                            bySlot[(int)(offset / pointerSize)] = value;
                        }
                    }
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic call
                        && (call.Name is "call.unknown" or "call.indirect" or "il2cpp_codegen_runtime_constrained_call"
                            || call.Operation is RuntimeOperation.ConstrainedCall or RuntimeOperation.DelegateInvoke
                            || call.Name.StartsWith("il2cpp_codegen_delegate_invoke_", StringComparison.Ordinal)))
                    {
                        if (!callsInBlock.TryGetValue(block.Id, out var listed))
                        {
                            listed = [];
                            callsInBlock[block.Id] = listed;
                        }

                        listed.Add((call, new Dictionary<(int Base, long Offset), SemanticExpression>(prefix)));
                    }
                    else if (expression is SemanticExpression.Call named)
                    {
                        if (!callsInBlock.TryGetValue(block.Id, out var listed))
                        {
                            listed = [];
                            callsInBlock[block.Id] = listed;
                        }

                        listed.Add((named, new Dictionary<(int Base, long Offset), SemanticExpression>(prefix)));
                    }
                }
            }

            blockWrites[block.Id] = prefix;
        }

        var reaching = ReachingStores(method, blockWrites);
        foreach (var (blockId, listed) in callsInBlock)
        {
            var incoming = reaching.TryGetValue(blockId, out var reached)
                ? reached
                : [];
            foreach (var (call, prefix) in listed)
            {
                visible[call] = OverlayStores(incoming, prefix);
            }
        }

        var byLocal = new Dictionary<int, ImmutableArray<SemanticExpression>>();
        foreach (var (baseId, bySlot) in slots)
        {
            var max = bySlot.Keys.DefaultIfEmpty(-1).Max();
            if (max < 0)
            {
                continue;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticExpression>(max + 1);
            for (var index = 0; index <= max; index++)
            {
                if (!bySlot.TryGetValue(index, out var value))
                {
                    builder.Clear();
                    break;
                }

                builder.Add(value);
            }

            if (builder.Count == max + 1)
            {
                byLocal[baseId] = builder.ToImmutable();
            }
        }

        var constrainedPreps = CollectConstrainedPreps(method);
        return new ArgArrayStores(
            byLocal,
            addresses,
            visible,
            pointerSize,
            AllAssignments(method),
            constrainedPreps.Count > 0 ? constrainedPreps : null,
            constrainedPreps.Count > 0 ? [] : null);
    }

    /// <summary>
    /// 每个块入口能看到的帧槽。Swap 把 <c>left</c> / <c>right</c> 轮流写进同一个
    /// <c>sp-12</c>，调用又在后继块里；只看本块或全局最后一次写都会把两次
    /// get_Item 收成同一个下标。前驱出口一致才继承，对不上就留空。
    /// </summary>
    private static Dictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>> ReachingStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>> blockWrites)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            predecessors[block.Id] = [];
        }

        foreach (var block in method.Blocks)
        {
            // 异常边不是「这条路径执行过这些 store」。把它们算进汇合会把
            // Swap 里 left/right 轮流写的同一槽收成空，随后只能退回全局最后一次写。
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var listed))
                {
                    listed.Add(block.Id);
                }
            }
        }

        var outgoing = new Dictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            outgoing[block.Id] = blockWrites.TryGetValue(block.Id, out var written)
                ? new Dictionary<(int Base, long Offset), SemanticExpression>(written)
                : [];
        }

        var incoming = new Dictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>>();
        var changed = true;
        for (var pass = 0; changed && pass < method.Blocks.Count + 2; pass++)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                var merged = MergeStores(predecessors[block.Id], outgoing);
                incoming[block.Id] = merged;
                var next = OverlayStores(
                    merged,
                    blockWrites.TryGetValue(block.Id, out var written) ? written : []);
                if (!SameStoreMap(outgoing[block.Id], next))
                {
                    outgoing[block.Id] = next;
                    changed = true;
                }
            }
        }

        return incoming;
    }

    private static Dictionary<(int Base, long Offset), SemanticExpression> MergeStores(
        List<int> predecessors,
        IReadOnlyDictionary<int, Dictionary<(int Base, long Offset), SemanticExpression>> outgoing)
    {
        if (predecessors.Count == 0)
        {
            return [];
        }

        Dictionary<(int Base, long Offset), SemanticExpression>? merged = null;
        foreach (var predecessor in predecessors)
        {
            if (!outgoing.TryGetValue(predecessor, out var stores))
            {
                return [];
            }

            if (merged is null)
            {
                merged = new Dictionary<(int Base, long Offset), SemanticExpression>(stores);
                continue;
            }

            foreach (var key in merged.Keys.ToArray())
            {
                if (!stores.TryGetValue(key, out var value) || !merged[key].Equals(value))
                {
                    merged.Remove(key);
                }
            }
        }

        return merged ?? [];
    }

    private static Dictionary<(int Base, long Offset), SemanticExpression> OverlayStores(
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> incoming,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> local)
    {
        if (incoming.Count == 0)
        {
            return new Dictionary<(int Base, long Offset), SemanticExpression>(local);
        }

        var overlay = new Dictionary<(int Base, long Offset), SemanticExpression>(incoming);
        foreach (var (key, value) in local)
        {
            overlay[key] = value;
        }

        return overlay;
    }

    private static bool SameStoreMap(
        Dictionary<(int Base, long Offset), SemanticExpression> left,
        Dictionary<(int Base, long Offset), SemanticExpression> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        foreach (var (key, value) in left)
        {
            if (!right.TryGetValue(key, out var other) || !value.Equals(other))
            {
                return false;
            }
        }

        return true;
    }

    private static IEnumerable<(int BaseId, long Offset, SemanticExpression Value)> EnumerateArgStores(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        if (store.Name == "store.compound"
            && store.Arguments.Length >= 4
            && TryLocalId(store.Arguments[2], out var pairBase)
            && SemanticConstants.TryInt64(store.Arguments[3], out var pairOffset)
            && IsPointerAligned(pairOffset, pointerSize))
        {
            yield return (pairBase, pairOffset, store.Arguments[0]);
            yield return (pairBase, pairOffset + pointerSize, store.Arguments[1]);
            yield break;
        }

        if (TryArgArrayStore(store, assignments, out var baseId, out var offset, out var value))
        {
            yield return (baseId, offset, value);
        }
    }

    private static bool IsPointerAligned(long offset, long pointerSize) =>
        pointerSize != 0 && offset % pointerSize == 0;

    private static bool TryArgArrayStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int baseId,
        out long offset,
        out SemanticExpression value)
    {
        baseId = -1;
        offset = 0;
        value = store.Arguments[0];
        if (store.Arguments.Length >= 3
            && TryLocalId(store.Arguments[1], out baseId)
            && SemanticConstants.TryInt64(store.Arguments[2], out offset))
        {
            return true;
        }

        if (store.Arguments.Length >= 2
            && store.Arguments[1] is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
            && TryLocalId(add.Arguments[0], out baseId)
            && SemanticConstants.TryInt64(add.Arguments[1], out offset))
        {
            return true;
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> ReadArgArray(
        SemanticExpression argsPtr,
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores argStores,
        out ImmutableArray<(int Base, long Offset)> slots,
        out ImmutableArray<SemanticExpression> pointers)
    {
        var visible = StoresVisibleTo(call, argStores);
        var fallback = argStores.Visible.ContainsKey(call) ? null : argStores.ByAddress;
        var pointer = argStores.PointerSize;
        ImmutableArray<(int Base, long Offset)> Slots(int baseId, long start, int count) =>
            [.. Enumerable.Range(0, count).Select(index => (baseId, start + index * pointer))];
        foreach (var id in LocalIds(argsPtr, assignments))
        {
            if (TrySequentialSlots(id, 0, visible, pointer) is { Length: > 0 } localSlots)
            {
                slots = Slots(id, 0, localSlots.Length);
                pointers = localSlots;
                return UnwrapArgSlots(localSlots, assignments, visible, fallback);
            }

            if (argStores.ByLocal.TryGetValue(id, out var values))
            {
                slots = Slots(id, 0, values.Length);
                pointers = values;
                return UnwrapArgSlots(values, assignments, visible, fallback);
            }
        }

        if (TryAddress(argsPtr, assignments, out var baseId, out var start)
            && IsPointerAligned(start, pointer)
            && TrySequentialSlots(baseId, start, visible, pointer) is { Length: > 0 } frameSlots)
        {
            slots = Slots(baseId, start, frameSlots.Length);
            pointers = frameSlots;
            return UnwrapArgSlots(frameSlots, assignments, visible, fallback);
        }

        foreach (var id in LocalIds(argsPtr, assignments))
        {
            if (TryContiguousStoreRun(id, visible, pointer) is { Length: > 0 } run)
            {
                var first = visible.Keys.Where(key => key.Base == id && IsPointerAligned(key.Offset, pointer)).Min(key => key.Offset);
                slots = Slots(id, first, run.Length);
                pointers = run;
                return UnwrapArgSlots(run, assignments, visible, fallback);
            }
        }

        slots = [];
        pointers = [];
        return [];
    }

    private static bool IsScalarForwardedArg(
        SemanticExpression argsPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (SemanticConstants.TryInt64(Unwrap(argsPtr, assignments), out var literal) && literal == 0
            || TryAddress(argsPtr, assignments, out _, out _)
            || Analyst.AddressForm.Of(argsPtr, assignments).IsFrame)
        {
            return false;
        }

        return argsPtr.Type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedValue
            or TypeConstraint.Enum
            or TypeConstraint.Float
            or TypeConstraint.Integer { Width: < 64 }
            or TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unknown };
    }

    /// <summary>
    /// 已规划的 invoker 调用把 args[] 读进了实参：那几格是 il2cpp 为这次调用临时搭的数组（<c>void* args[] = { … }</c>），调用之后
    /// 不会再有人读。写它们的语句（只写这些格的）删掉——留着的话 args[] 里装着的 alloca 块指针像是逃逸了，完全共享值模型就认不回那颗值
    /// （DOTween DOStartupDurationBased 交给 GetSpeedBasedDuration 的 <c>t.plugOptions</c> 拷贝）。这次写到达得了这些格的别的读、或地址的别的用处时不删：
    /// 按到达算，不按整个方法——clang 把这段栈又借给了后面的调用（下一次调用的 args[]、constrained 调用的返回缓冲，Mirror SnapshotInterpolation），
    /// 那些用处读的是之后重新写进去的值。
    /// </summary>
    private SemanticMethod WithoutConsumedArgArrays(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        if (t_consumedArgSlots is not { Count: > 0 } consumed)
        {
            return method;
        }

        // 别的读 / 地址的别的用处：落在这些格上的帧地址出现在写语句的地址操作数之外的任何地方。
        // 没人读的局部的定义（规划之后 args 指针 `x3 = fp - 56` 就没人用了，死代码还没删）不算。
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } ? local : null;
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local used && !ReferenceEquals(used, target))
                {
                    read.Add(used.Id);
                }
            }
        }

        var touches = new Dictionary<SemanticStatement, HashSet<(int Base, long Offset)>>(ReferenceEqualityComparer.Instance);
        // 交给还认不出的调用（call.*）的帧地址：被调方读几格不知道（invoker 按自己的形参个数读 args[]），那一格往上都可能被读。
        // 只算它碰到第一格的话，clang 把同一段栈先给 get_Item、再给 set_Item 的 args[] 时，后一次成对写的第二格（&item）
        // 看着没人读，被收成一格，set_Item 就绑不上了（g3 Dreamteck RemoveAtUnsorted 的 `list[i] = list[last]`）。
        var escapes = new Dictionary<SemanticStatement, List<(int Base, long Offset)>>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var escaped = new List<(int Base, long Offset)>();
            foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.RuntimeIntrinsic>())
            {
                if (call.Name.StartsWith("call.", StringComparison.Ordinal))
                {
                    foreach (var argument in call.Arguments)
                    {
                        if (TryAddress(argument, assignments, out var escapeBase, out var escapeOffset))
                        {
                            escaped.Add((escapeBase, escapeOffset));
                        }
                    }
                }
            }

            if (escaped.Count > 0)
            {
                escapes[statement] = escaped;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local unread } && !read.Contains(unread.Id))
            {
                continue;
            }

            var storeAddress = statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && EnumerateArgStores(store, assignments, pointerSize).Any()
                    ? store
                    : null;
            var touched = new HashSet<(int Base, long Offset)>();
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var basis, var at, ..] } load
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && TryLocalId(basis, out var loadBase)
                    && SemanticConstants.TryInt64(at, out var loadOffset))
                {
                    touched.Add((loadBase, loadOffset));
                }

                if (storeAddress is null && TryAddress(expression, assignments, out var addressBase, out var addressOffset))
                {
                    touched.Add((addressBase, addressOffset));
                }
            }

            if (touched.Count > 0)
            {
                touches[statement] = touched;
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var removed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var narrowed = new Dictionary<SemanticStatement, SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    || EnumerateArgStores(store, assignments, pointerSize).ToList() is not { Count: > 0 } written
                    || !written.Any(slot => consumed.Contains((slot.BaseId, slot.Offset))))
                {
                    continue;
                }

                var reached = written.All(slot => consumed.Contains((slot.BaseId, slot.Offset)))
                    ? written.Select(slot => ReachedTouch(blocks, block.Id, index, [(slot.BaseId, slot.Offset)], touches, escapes, assignments, pointerSize)).ToList()
                    : null;
                if (reached is not null && reached.All(use => use is null))
                {
                    removed.Add(store);
                    continue;
                }

                // 成对写的两格里只有一格之后还有用处（clang 把这段栈又借给了后面的调用）：没用处的那一格只为这次调用而写，去掉它；
                // 装着 alloca 缓冲指针的往往就是这一格，留着的话缓冲像是存进了内存。
                if (reached is [null, { }] or [{ }, null]
                    && store is { Name: "store.compound", Arguments: [_, _, var pairBase, var pairOffset, ..] })
                {
                    var kept = reached[0] is null ? written[1] : written[0];
                    narrowed[store] = new SemanticStatement.StoreIntrinsic(
                        "store.unknown",
                        [kept.Value, pairBase, new SemanticExpression.Constant(kept.Offset, pairOffset.Type, pairOffset.Evidence)],
                        store.Evidence)
                    {
                        AccessWidth = (int)pointerSize
                    };
                }

                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1")
                {
                    Console.Error.WriteLine(
                        $"[invoker]   args[] 写{(narrowed.ContainsKey(store) ? "留一格" : "不删")}：{SemanticDump.Statement(store)}，"
                        + string.Join(" ", written.Select(slot => $"({slot.BaseId},{slot.Offset}){(consumed.Contains((slot.BaseId, slot.Offset)) ? "" : "未读进")}"))
                        + (reached?.FirstOrDefault(use => use is not null) is { } use ? $" 到达另一处用处：{SemanticDump.Statement(use)}" : string.Empty));
                }
            }
        }

        if (removed.Count == 0 && narrowed.Count == 0)
        {
            return method;
        }

        var rewritten = method.Blocks
            .Where(block => block.Statements.Any(statement => removed.Contains(statement) || narrowed.ContainsKey(statement)))
            .ToDictionary(block => block.Id, block => block with
            {
                Statements = [.. block.Statements
                    .Where(statement => !removed.Contains(statement))
                    .Select(statement => narrowed.TryGetValue(statement, out var single) ? single : statement)]
            });
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 从 <paramref name="start"/> 处那次写往后，沿控制流（含异常边）走到第一处碰到 <paramref name="slots"/> 里还活着的格的语句；
    /// 整格（指针宽）重写过的格之后就不再是这次写的值。异常边按块入口时还活着的格算（抛出可能在块里的重写之前）。
    /// <paramref name="escapes"/> 里的帧地址交给了还认不出的调用：同一基址上那一格往上的都算碰到。没有返回 null。
    /// </summary>
    private static SemanticStatement? ReachedTouch(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int startBlock,
        int startIndex,
        HashSet<(int Base, long Offset)> slots,
        IReadOnlyDictionary<SemanticStatement, HashSet<(int Base, long Offset)>> touches,
        IReadOnlyDictionary<SemanticStatement, List<(int Base, long Offset)>> escapes,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        var pending = new Stack<(int Block, int Index, HashSet<(int Base, long Offset)> Live)>();
        pending.Push((startBlock, startIndex + 1, slots));
        var explored = new Dictionary<int, HashSet<(int Base, long Offset)>>();
        while (pending.TryPop(out var item))
        {
            if (!blocks.TryGetValue(item.Block, out var block))
            {
                continue;
            }

            var entry = item.Live;
            var live = entry;
            for (var index = item.Index; index < block.Statements.Length && live.Count > 0; index++)
            {
                var statement = block.Statements[index];
                if (touches.TryGetValue(statement, out var touched) && touched.Overlaps(live)
                    || escapes.TryGetValue(statement, out var escaped)
                        && live.Any(slot => escaped.Any(address => address.Base == slot.Base && slot.Offset >= address.Offset)))
                {
                    return statement;
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && (store.Name == "store.compound" || store.AccessWidth >= pointerSize))
                {
                    var killed = EnumerateArgStores(store, assignments, pointerSize).Select(slot => (slot.BaseId, slot.Offset)).Where(live.Contains).ToList();
                    if (killed.Count > 0)
                    {
                        live = [.. live.Except(killed)];
                    }
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                Visit(successor, live);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var successor in block.ExceptionSuccessors)
                {
                    Visit(successor, entry);
                }
            }
        }

        return null;

        void Visit(int successor, HashSet<(int Base, long Offset)> live)
        {
            if (live.Count == 0)
            {
                return;
            }

            if (!explored.TryGetValue(successor, out var had))
            {
                explored[successor] = had = [];
            }

            if (live.IsSubsetOf(had))
            {
                return;
            }

            had.UnionWith(live);
            pending.Push((successor, 0, live));
        }
    }

    /// <summary>
    /// 共享泛型 invoker 的 <c>void**</c> 经常是 <c>sp-N</c>，store 记在
    /// <c>(sp, -N)</c>。args 指针若还只是帧局部本身，偏移 0 没有槽，
    /// 就收该基址上唯一一段连续对齐 store。中间有洞就不猜——可能是别的帧对象。
    /// </summary>
    private static ImmutableArray<SemanticExpression> TryContiguousStoreRun(
        int baseId,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> stores,
        long pointerSize)
    {
        if (stores.ContainsKey((baseId, 0)))
        {
            return [];
        }

        var offsets = stores.Keys
            .Where(key => key.Base == baseId && IsPointerAligned(key.Offset, pointerSize))
            .Select(key => key.Offset)
            .Distinct()
            .OrderBy(offset => offset)
            .ToArray();
        if (offsets.Length == 0)
        {
            return [];
        }

        for (var index = 1; index < offsets.Length; index++)
        {
            if (offsets[index] != offsets[index - 1] + pointerSize)
            {
                return [];
            }
        }

        return TrySequentialSlots(baseId, offsets[0], stores, pointerSize);
    }

    /// <summary>
    /// 同一帧槽会被 get_Item / set_Item 轮流写。只认调用点所在块、
    /// 并且写在这次 call 前面的 store，不能拿方法末尾那次覆盖。
    /// </summary>
    private static IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> StoresVisibleTo(
        SemanticExpression call,
        ArgArrayStores argStores)
    {
        if (argStores.Visible.TryGetValue(call, out var visible))
        {
            return visible;
        }

        return argStores.ByAddress;
    }

    private static ImmutableArray<SemanticExpression> TrySequentialSlots(
        int baseId,
        long start,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> stores,
        long pointerSize)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        // 十几个实参的 args[]（UniTask 的 WhenAll<T1…T13>）：以前读到 8 格就停，实参截掉一半、绑不上。
        for (var slot = 0; slot < 64; slot++)
        {
            if (!stores.TryGetValue((baseId, start + slot * pointerSize), out var value))
            {
                break;
            }

            builder.Add(value);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> UnwrapArgSlots(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> stores,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression>? fallback = null)
    {
        if (values.IsDefaultOrEmpty)
        {
            return values;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(values.Length);
        foreach (var value in values)
        {
            builder.Add(UnwrapStoredFrameArg(value, assignments, stores, fallback));
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 完整共享泛型把值类型 / 开放 T 按指针传入：<c>args[i] = &amp;slot</c>。
    /// 帧地址对得上刚才的 store 就换成用户值。void** 槽里经常还套一层
    /// <c>&amp;index</c>，最多再剥一跳。调用点所在块看不见的跨块 store 走
    /// <paramref name="fallback"/>（整方法 ByAddress）。
    /// </summary>
    private static ImmutableArray<SemanticExpression> UnwrapStoredFrameArgs(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores argStores,
        SemanticExpression? call = null,
        ImmutableArray<TypeConstraint> parameterTypes = default,
        IAbiLayoutClassifier? abi = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var hasVisible = call is { } site && argStores.Visible.ContainsKey(site);
        var visible = hasVisible
            ? argStores.Visible[call!]
            : call is { } seen
                ? StoresVisibleTo(seen, argStores)
                : argStores.ByAddress;
        var fallback = hasVisible ? null : argStores.ByAddress;
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        for (var index = 0; index < arguments.Length; index++)
        {
            var argument = arguments[index];
            // out/ref T 的实参就是槽地址。AAPCS64 的 sp+N 也不能是托管对象：
            // types 表丢掉 byref 位时形参还是 T，仍不能把初始化 0 当成用户实参。
            // get_Item 的下标是整数，继续解成槽里的值。
            // 大于 16 字节的非 HFA 聚合按值传：寄存器里是整颗副本的指针，
            // 槽上最后一次标量写（m00 / 残留 float）不是用户实参。
            if (KeepsFrameAddress(ParameterTypeAt(parameterTypes, index), abi))
            {
                builder.Add(argument);
                continue;
            }

            builder.Add(UnwrapStoredFrameArg(argument, assignments, visible, fallback));
        }

        return builder.ToImmutable();
    }

    private static TypeConstraint? ParameterTypeAt(
        ImmutableArray<TypeConstraint> parameterTypes,
        int index) =>
        !parameterTypes.IsDefaultOrEmpty && (uint)index < (uint)parameterTypes.Length
            ? parameterTypes[index]
            : null;

    private static bool KeepsFrameAddress(TypeConstraint? type, IAbiLayoutClassifier? abi)
    {
        switch (type)
        {
            case TypeConstraint.ManagedByRef:
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
                return true;
            case TypeConstraint.ManagedValue managed:
                if (abi is not null)
                {
                    var layout = abi.Classify(managed);
                    if (layout.IsHomogeneousFloatingAggregate
                        || layout.Kind is Aapcs64TypeKind.Integer
                            or Aapcs64TypeKind.Float32
                            or Aapcs64TypeKind.Float64)
                    {
                        return false;
                    }

                    // 分类器对非 HFA 大结构体常退回 Pointer：AAPCS64 按值传的就是副本指针。
                    return layout.Kind != Aapcs64TypeKind.Aggregate || layout.Size > 16;
                }

                return managed.Type is { Name.Length: > 0 } key
                    && !IsSystemNumericPrimitive(key);
            default:
                return false;
        }
    }

    private static bool IsSystemNumericPrimitive(TypeKey type) =>
        type.Namespace == "System"
        && !type.IsConstructed
        && type.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64"
            or "IntPtr" or "UIntPtr" or "Char" or "Single" or "Double";

    private static bool IsPointerLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? assignments)
    {
        if (assignments is not null && TryAddress(expression, assignments, out _, out _))
        {
            return true;
        }

        return expression is SemanticExpression.Local
            or SemanticExpression.Binary
            or SemanticExpression.RuntimeIntrinsic
            {
                Name: "runtime.shared_return" or "arm64.store_writeback" or "ptr.add" or "arm64.add" or "arm64.sub"
            };
    }

    private static SemanticExpression UnwrapStoredFrameArg(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> stores,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression>? fallback = null)
    {
        var current = argument;
        // 剥局部的定义只是为了找到帧地址去对槽：没对上槽时交回去的还是剥之前的那颗（到上一次对上的槽值为止）。把剥出来的定义式交回去，
        // 等于把它挪到了调用点求值——里面的局部在这之间被改写过就是错码（UniTask WhenAny 续体：元组那块的地址 `x8 = P - 对齐(size)`，
        // P 那颗局部之后又被赋成 `*V`，invoker 实参剥成 `P - 对齐(size)` 之后 P 被当成值，写出 `TrySetResult((ValueTuple<…>)(result - …))`）。
        var settled = argument;
        for (var hop = 0; hop < 4; hop++)
        {
            // TryAddress(Local) 对任意局部都成功（偏移 0）。下标若还是
            // `addr = sp-12` 这枚局部，会在 (addr, 0) 找不到槽就停，不再剥到帧位移。
            // 只剥地址定义：`out view` 的局部定义常是 default(T)/0，剥下去会把
            // 具名调用的 out 实参收成 0L。
            if (current is SemanticExpression.Local local
                && !TryStoredSlot(stores, fallback, local.Id, 0, out _)
                && assignments.TryGetValue(local.Id, out var definition)
                && !(definition is SemanticExpression.Local { Id: var peeled } && peeled == local.Id)
                && IsAddressDefinition(definition, assignments))
            {
                current = definition;
                continue;
            }

            if (!TryAddress(current, assignments, out var baseId, out var offset)
                || !TryStoredSlot(stores, fallback, baseId, offset, out var stored)
                || SameStored(current, stored, assignments))
            {
                break;
            }

            current = stored;
            settled = stored;
        }

        return settled;
    }

    private static bool IsAddressDefinition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Binary { Operator: "+" or "-" }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "arm64.sub" or "arm64.store_writeback"
                        or "runtime.shared_return"
                }:
                    return true;
                case SemanticExpression.Local inner
                    when assignments.TryGetValue(inner.Id, out var nested)
                    && !(nested is SemanticExpression.Local { Id: var id } && id == inner.Id):
                    current = nested;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool TryStoredSlot(
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression> stores,
        IReadOnlyDictionary<(int Base, long Offset), SemanticExpression>? fallback,
        int baseId,
        long offset,
        out SemanticExpression stored)
    {
        if (stores.TryGetValue((baseId, offset), out stored!))
        {
            return true;
        }

        if (fallback is not null && fallback.TryGetValue((baseId, offset), out stored!))
        {
            return true;
        }

        stored = null!;
        return false;
    }

    private static bool SameStored(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var a = Unwrap(left, assignments);
        var b = Unwrap(right, assignments);
        return a.Equals(b);
    }

    private static bool TryAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int baseId,
        out long offset)
    {
        baseId = -1;
        offset = 0;
        var current = Unwrap(expression, assignments);
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "-" } binary
                when TryFrameBase(binary.Left, assignments, out baseId)
                    && SemanticConstants.TryInt64(binary.Right, out var delta):
                offset = binary.Operator == "-" ? -delta : delta;
                return true;
            case SemanticExpression.Binary { Operator: "+" } flipped
                when SemanticConstants.TryInt64(flipped.Left, out var addend)
                    && TryFrameBase(flipped.Right, assignments, out baseId):
                offset = addend;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
                when TryFrameBase(add.Arguments[0], assignments, out baseId)
                    && SemanticConstants.TryInt64(add.Arguments[1], out var plus):
                offset = plus;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.sub",
                Arguments.Length: 2
            } sub
                when TryFrameBase(sub.Arguments[0], assignments, out baseId)
                    && SemanticConstants.TryInt64(sub.Arguments[1], out var minus):
                offset = -minus;
                return true;
            case SemanticExpression.Local local:
                baseId = local.Id;
                offset = 0;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 帧基址要停在 SSA 局部上。再剥一层会走到
    /// <c>arm64.store_writeback</c>，和 <c>store(…, sp#93, -32)</c> 对不上。
    /// </summary>
    private static bool TryFrameBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int baseId) =>
        TryLocalId(expression, out baseId)
        || TryLocalId(Unwrap(expression, assignments), out baseId);

    private static IEnumerable<int> LocalIds(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.Local local)
        {
            yield return local.Id;
        }

        if (Unwrap(expression, assignments) is SemanticExpression.Local unwrapped
            && (expression is not SemanticExpression.Local same || same.Id != unwrapped.Id))
        {
            yield return unwrapped.Id;
        }
    }

    private static bool TryLocalId(SemanticExpression expression, out int id)
    {
        if (expression is SemanticExpression.Local local)
        {
            id = local.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static bool IsFloatLike(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double };

    private static bool TryHelperMethodUsage(
        SemanticExpression.RuntimeIntrinsic helper,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string name,
        out TypeKey? methodTypeArgument)
    {
        name = "";
        methodTypeArgument = null;
        foreach (var argument in helper.Arguments)
        {
            var current = Unwrap(argument, assignments);
            if (current is SemanticExpression.RuntimeIntrinsic usage
                && usage.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal))
            {
                name = usage.Name;
                methodTypeArgument = SharedGenericUseFolding.UsageInstantiationArgument(usage);
                return true;
            }
        }

        return false;
    }

    private HashSet<int> CollectMethodInfoLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver = null,
        IStaticFieldLookup? lookup = null)
    {
        var locals = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(CallExpressions))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic call
                || call.Name is not ("call.unknown" or "call.indirect")
                || !TryFindMethodInfo(
                    call.Arguments,
                    assignments,
                    dispatchResolver,
                    lookup,
                    out var index,
                    out _,
                    out _,
                    out _))
            {
                continue;
            }

            CollectLocals(call.Arguments[index], assignments, locals);
        }

        return locals;
    }

    private static IEnumerable<SemanticExpression> CallExpressions(SemanticStatement statement)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                yield return assign.Value;
                break;
            case SemanticStatement.Expression expression:
                yield return expression.Value;
                break;
            case SemanticStatement.Return { Value: { } value }:
                yield return value;
                break;
            case SemanticStatement.Throw thrown:
                yield return thrown.Value;
                break;
        }
    }

    private static void CollectLocals(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ISet<int> locals)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    locals.Add(local.Id);
                    if (!assignments.TryGetValue(local.Id, out var definition))
                    {
                        return;
                    }

                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load:
                    current = load.Arguments[0];
                    continue;
                default:
                    return;
            }
        }
    }

    private static bool IsGenericInvokePreludeCall(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (IsGenericInvokeHelper(intrinsic.Name) || IsUnboundGenericInvoke(intrinsic));

    /// <summary>
    /// <c>call.unknown(def, metadata.method)</c> 的结果是膨胀后的 MethodInfo。
    /// 第一个实参本身就是 <c>metadata.method:Callee</c> 时，这是一次直接调用。
    /// 第一个实参是托管对象（定了类型的引用 / 值）时也是直接调用：<c>def</c> 是 vtable 槽里读出来的 MethodInfo*，不是对象——
    /// <c>reader.ReadBlittable&lt;uint&gt;()</c> 这种目标没认出来的泛型实例方法，实参正好是（接收者，隐藏的 MethodInfo），结果是它的返回值
    /// （sa Mirror SyncList.OnDeserializeDelta：下标 <c>(int)reader.ReadUInt()</c> 被当成膨胀后的 MethodInfo，后面那次接口调用成了
    /// <c>objects.ReadBlittable&lt;uint&gt;()</c>）。
    /// </summary>
    private static bool IsUnboundGenericInvoke(SemanticExpression.RuntimeIntrinsic helper) =>
        IsUnboundGenericInvoke(helper, assignments: null);

    private static bool IsUnboundGenericInvoke(
        SemanticExpression.RuntimeIntrinsic helper,
        IReadOnlyDictionary<int, SemanticExpression>? assignments)
    {
        if (helper.Name != "call.unknown" || helper.Arguments.Length != 2 || IsManagedObject(helper.Arguments[0]))
        {
            return false;
        }

        var first = assignments is null
            ? helper.Arguments[0]
            : Unwrap(helper.Arguments[0], assignments);
        return first is not SemanticExpression.RuntimeIntrinsic usage
            || !usage.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal);
    }

    /// <summary>定了托管类型的值（<c>System.Reflection.MethodInfo</c> 除外：降层拿它标 MethodInfo*）。</summary>
    private static bool IsManagedObject(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue
        || expression.Type is TypeConstraint.ManagedReference { Type: { } type }
            && !(type.Namespace == "System.Reflection" && type.Name == "MethodInfo");

    private static bool IsGenericInvokeHelper(string name)
    {
        if (name is "il2cpp.virtual" or "il2cpp.interface")
        {
            return true;
        }

        return name.Contains("generic_virtual", StringComparison.Ordinal)
            || name.Contains("generic_interface", StringComparison.Ordinal);
    }

    private static CallDispatch GenericInvokeDispatch(string name) =>
        name.Contains("interface", StringComparison.Ordinal)
            ? CallDispatch.Interface
            : CallDispatch.Virtual;

    /// <summary>
    /// <c>get_generic_virtual_method_internal(def, inflated)</c> 的两个实参都是
    /// MethodInfo*。不能把它折成 <c>def.Foo()</c>。
    /// </summary>
    private bool IsGenericInvokePrelude(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        arguments.Length > 0
        && arguments.All(argument => IsMethodPointerLike(argument, assignments));

    private bool IsMethodPointerLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (TryMetadataMethod(current, assignments, out _, out _))
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (IsGenericInvokeHelper(intrinsic.Name)
                || intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
                    && intrinsic.Arguments.Length >= 1
                    && IsMethodPointerLike(intrinsic.Arguments[0], assignments));
    }

    private static bool IsFreshDelegateAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.NewObject created)
        {
            return DelegateTypes.IsDelegate(created.ObjectType);
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 1
            } call)
        {
            return false;
        }

        var klass = Unwrap(call.Arguments[0], assignments);
        return klass is SemanticExpression.RuntimeIntrinsic typeUsage
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                typeUsage.Name,
                out var assembly,
                out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } allocated
            && DelegateTypes.IsDelegate(allocated);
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

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));

    /// <summary>
    /// 接口快/慢路径钻石会把同一份 <c>VirtualInvokeData</c> / MethodInfo 写进
    /// 同一个局部。多赋值不在 <see cref="SingleAssignments"/> 里，链就断了。
    /// 各臂若定出同一个接口槽，或一边是 lookup、一边是 vtable 上的 invoke data
    /// 位移，取能定名的那条——输出仍用原局部，这里只是给解引用表。
    /// 2020–6000 都是这套 interfaceOffsets + helper 钻石，不是某个脚本的形状。
    /// </summary>
    private Dictionary<int, SemanticExpression> AssignmentsForMethodInfo(
        SemanticMethod method,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup)
    {
        var assignments = SingleAssignments(method);
        var all = AllAssignments(method);
        for (var round = 0; round < 4; round++)
        {
            var changed = false;
            foreach (var (id, values) in all)
            {
                if (values.Length < 2 || assignments.ContainsKey(id))
                {
                    continue;
                }

                if (TryAgreeInterfaceLookup(values, assignments, out var agreed)
                    || TryAgreeMethodInfo(values, assignments, dispatchResolver, lookup, out agreed)
                    || TryAgreeRgctxTable(values, assignments, out agreed)
                    || TryAgreeMetadataEntity(values, assignments, out agreed))
                {
                    assignments[id] = agreed;
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        return assignments;
    }

    /// <summary>
    /// 共享泛型开头的 <c>il2cpp_rgctx_method_init</c>：<c>t = method-&gt;rgctx_data; if (t == null) { InitRgctx(method); t = method-&gt;rgctx_data; }</c>，
    /// 汇合后的 t 有两次赋值，读的是同一格（初始化前后各读一次）。两边都是从 <c>runtime.methodinfo()</c> 沿常量位移读到的同一条链时，
    /// 它就是这张 RGCTX 表：随后 <c>metadata.method:M(t, 8)</c> 是槽里的 MethodInfo，不是在调用 M（g2 Extensions.GetValueAtIndexOrDefault
    /// 把 <c>rgctx_data[1].method</c> 写成了 <c>ValueAtIndexExists(rgctx, 8L)</c>）。
    /// </summary>
    private static bool TryAgreeRgctxTable(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        string? shape = null;
        foreach (var value in values)
        {
            var current = Unwrap(value, assignments);
            if (!IsRgctxSlotLoad([current], assignments) || current is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" })
            {
                return false;
            }

            var printed = SemanticDump.Expression(current);
            if (shape is null)
            {
                shape = printed;
                agreed = current;
                continue;
            }

            if (!string.Equals(shape, printed, StringComparison.Ordinal))
            {
                return false;
            }
        }

        return shape is not null;
    }

    /// <summary>
    /// 每一路都是同一个 metadata 实体（同一枚 usage / RGCTX 项解出的类型、方法、字段……）：那是运行时解好的句柄，与走哪条路无关，
    /// 汇合后就是它。clang 把「类没初始化就先初始化」的两条路尾合并之后，约束调用的类型实参是两次读同一 RGCTX 项的 φ
    /// （UniTask AsyncReactiveProperty&lt;T&gt;.ToString 的 <c>il2cpp_codegen_runtime_constrained_call(T, …)</c>）：
    /// 认不出时接收者不定型，完全共享的值模型整块放弃。同一实体按 <see cref="SemanticDefinitions.StructurallyEqual"/>（同名不同实例不算）。
    /// </summary>
    private static bool TryAgreeMetadataEntity(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        SemanticExpression? first = null;
        foreach (var value in values)
        {
            var current = Unwrap(value, assignments);
            if (current is not SemanticExpression.RuntimeIntrinsic { Name: var name } || !name.StartsWith("metadata.", StringComparison.Ordinal)
                || first is not null && !SemanticDefinitions.StructurallyEqual(first, current))
            {
                return false;
            }

            first ??= current;
        }

        if (first is null)
        {
            return false;
        }

        agreed = first;
        return true;
    }

    private static bool TryAgreeInterfaceLookup(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        string? name = null;
        string? assembly = null;
        int? slot = null;
        SemanticExpression? lookup = null;
        foreach (var value in values)
        {
            if (TryReadInterfaceLookup(value, assignments, out var interfaceName, out var image, out var foundSlot))
            {
                if (name is null)
                {
                    name = interfaceName;
                    assembly = image;
                    slot = foundSlot;
                    lookup = Unwrap(value, assignments);
                    continue;
                }

                if (!string.Equals(name, interfaceName, StringComparison.Ordinal)
                    || slot != foundSlot
                    || !FactDbVirtualDispatchResolver.SameAssemblyName(assembly, image)
                        && !string.IsNullOrEmpty(assembly)
                        && !string.IsNullOrEmpty(image))
                {
                    return false;
                }

                continue;
            }

            if (!IsCompatibleInvokeDataArm(value, assignments))
            {
                return false;
            }
        }

        if (lookup is null)
        {
            return false;
        }

        agreed = lookup;
        return true;
    }

    private bool TryAgreeMethodInfo(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup,
        out SemanticExpression agreed)
    {
        agreed = default!;
        string? usage = null;
        SemanticExpression? chosen = null;
        foreach (var value in values)
        {
            if (TryMetadataMethod(
                value,
                assignments,
                out var name,
                out _,
                out _,
                dispatchResolver,
                lookup))
            {
                if (usage is null)
                {
                    usage = name;
                    chosen = value;
                    continue;
                }

                if (!string.Equals(usage, name, StringComparison.Ordinal))
                {
                    return false;
                }

                continue;
            }

            if (!IsCompatibleInvokeDataArm(value, assignments))
            {
                return false;
            }
        }

        if (chosen is null)
        {
            return false;
        }

        agreed = chosen;
        return true;
    }

    /// <summary>
    /// 快路径臂：<c>klass + vtable + slot×16</c> 上的指针加减 / 再 ldr。
    /// 不是用户值，也不是另一次调用。
    /// </summary>
    private static bool IsCompatibleInvokeDataArm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current switch
        {
            SemanticExpression.Local => false,
            SemanticExpression.Binary { Operator: "+" or "-" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
                    or "ptr.add" or "arm64.add" or "arm64.sub"
            } => true,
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

        return values.ToDictionary(entry => entry.Key, entry => entry.Value.ToImmutable());
    }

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
                            && n1.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)))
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
    /// 被调方不读的形参被跨过程优化成 undef 后，寄存器里残留的调用方入口 <c>runtime.methodinfo</c>
    /// 落到用户形参位置上时写回形参类型默认值，避免被误删成隐藏实参导致后续实参整体错位。
    /// </summary>
    public static SemanticMethod FoldUndefinedArguments(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 无元数据签名的原生函数（<native>::sub_...）把入口 x1 占位绑成 runtime.methodinfo()，
        // 它实际是调用方传入的真实寄存器实参（例如 ReadOnlySpan._length），内联前绝不能折成 default。
        if (method.Method.DeclaringType is { Assembly: "", Name: "<native>" })
        {
            return method;
        }
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!definitions.TryGetValue(target.Id, out var values))
                {
                    definitions[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        bool? Undefined(SemanticExpression value, HashSet<int> visiting)
        {
            switch (value)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.Length: 0 }:
                    return true;
                case SemanticExpression.Unknown:
                    return false;
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var values):
                    if (!visiting.Add(local.Id))
                    {
                        return false;
                    }

                    var seen = false;
                    foreach (var defined in values)
                    {
                        if (Undefined(defined, visiting) is not { } each)
                        {
                            return null;
                        }

                        seen |= each;
                    }

                    return seen;
                default:
                    return null;
            }
        }

        return SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Call { Method: not null, ParameterTypes: { IsDefaultOrEmpty: false } parameters } call
                || parameters.Length != call.Arguments.Length)
            {
                return expression;
            }

            var arguments = call.Arguments;
            for (var index = 0; index < arguments.Length; index++)
            {
                if (Undefined(arguments[index], []) == true
                    && parameters[index] is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                {
                    arguments = arguments.SetItem(index, new SemanticExpression.RuntimeIntrinsic("Default", [], parameters[index], arguments[index].Evidence));
                }
            }

            return arguments == call.Arguments ? expression : call with { Arguments = arguments };
        });
    }
}
