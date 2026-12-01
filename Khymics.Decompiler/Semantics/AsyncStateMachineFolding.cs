using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AsyncStateMachineFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 C# 编译器生成的 async 状态机折回 <c>async</c> 方法体。
///
/// 启动方法只是 <c>new d__N(); builder.Start(); return builder.Task</c>。真正的语句在
/// <c>MoveNext</c> 里，被拆成 state switch、<c>GetAwaiter</c> / <c>IsCompleted</c> /
/// <c>AwaitUnsafeOnCompleted</c> / <c>GetResult</c>。这些都是编译器约定，任意 Unity
/// IL2CPP 游戏都一样。对不上就原样保留，由外壳继续发诚实占位。
/// </summary>
public static class AsyncStateMachineFolding
{
    /// <summary>
    /// 折回成功时记在宿主方法上的诊断码：体是从 async 状态机折回来的，发射时要带 <c>async</c>。
    /// 没有一次 await 的 async 方法（CS1998）体里看不出这一点，可它的 <c>return;</c> 只在 async 里合法，异常也仍交给返回的 Task。
    /// </summary>
    public const string FoldedDiagnostic = "SEM_ASYNC_FOLDED";

    public static AsyncStateMachineFoldingResult Apply(
        SemanticMethod method,
        IClosureMethodResolver? closures,
        IInstanceFieldLookup? fields = null,
        Structuring.ISwitchStructureProvider? switches = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 跳过状态机自身的编译器协议成员（MoveNext / SetStateMachine / Dispose / GetEnumerator 等），
        // 但允许声明在状态机类型内的嵌套异步局部函数或异步方法（其分配的目标状态机不同于自身，见 IsOwnMachine）被正常折叠。
        var attrLookup = fields as IStateMachineAttributeLookup;
        StateMachineAttributeKind attrKind = default;
        TypeKey attrMachine = default;
        var hasAttr = attrLookup is not null && attrLookup.TryGetStateMachine(method.Method, out attrKind, out attrMachine);
        if (hasAttr && attrKind == StateMachineAttributeKind.Iterator)
        {
            return new AsyncStateMachineFoldingResult(method, 0);
        }

        var isAsyncIterator = (hasAttr && attrKind == StateMachineAttributeKind.AsyncIterator)
            || IsAsyncIteratorReturn(method.ReturnType);
        if (closures is null
            || IsStateMachineProtocolMethod(method.Method)
            || !(hasAttr || LooksAsync(method) || StartsAsyncMachine(method, fields) || isAsyncIterator))
        {
            return new AsyncStateMachineFoldingResult(method, 0);
        }

        var foundInKickoff = TryFindStateMachine(method, out var allocated, out var captures, out var kickoffDisplays);
        if (hasAttr)
        {
            // 元数据 [AsyncStateMachine(typeof(T))] 是权威来源：
            // 启动方法体因 FakeBoxBuffer / UniTask 内联认不出分配时直接用元数据目标，同时保留启动方法里收集到的捕获映射。
            if (!foundInKickoff)
            {
                allocated = attrMachine;
            }
            else if (!TypeKey.SameDefinition(allocated, attrMachine))
            {
                // 启动方法里碰巧提到别的内部闭包状态机时，以元数据标注的本方法状态机为准。
                allocated = attrMachine;
            }
        }
        else if (!foundInKickoff)
        {
            return new AsyncStateMachineFoldingResult(method, 0);
        }

        if (IsOwnMachine(method, allocated)
            || closures.ResolveClosure(MoveNextUsage(allocated), method.Method.DeclaringType)
                is not { } moveNext)
        {
            return new AsyncStateMachineFoldingResult(method, 0);
        }

        var enclosingThis = method.Parameters.FirstOrDefault(parameter => parameter.Index == -1);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1")
        {
            Console.Error.WriteLine($"[async-movenext {method.Method}]\n{SemanticDump.Render(moveNext)}");
        }

        // 在 MoveNext 的 CFG 上摘掉状态机簿记、块结构不动：用户自己的 if / 循环 / try 原样保留，直线体也一样适用。
        var graph = AsyncStateMachineGraph.Reconstruct(moveNext, captures, enclosingThis, method.Method, fields, switches, kickoffDisplays, isAsyncIterator, closures);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1")
        {
            Console.Error.WriteLine($"[async-graph {method.Method}] blocks={graph.Length}");
        }

        if (graph.IsDefaultOrEmpty)
        {
            return new AsyncStateMachineFoldingResult(method, 0);
        }

        var structured = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = graph[0].Id
        };
        foreach (var block in graph)
        {
            structured.AddBlock(RetypeZeroReturns(block, method.ReturnType, method.Method.DeclaringType, fields));
        }

        MarkFolded(method, structured);

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ASYNC") == "1")
        {
            Console.Error.WriteLine($"[async-result {method.Method}]\n{SemanticDump.Render(structured)}");
        }

        return new AsyncStateMachineFoldingResult(structured, 1);
    }

    private static void MarkFolded(SemanticMethod kickoff, SemanticMethod folded)
    {
        foreach (var diagnostic in kickoff.Diagnostics.Items)
        {
            folded.Diagnostics.Add(diagnostic);
        }

        folded.Diagnostics.Info(FoldedDiagnostic, "async 状态机已折回宿主方法");
    }

    /// <summary>这个方法的体是从 async 状态机折回来的（见 <see cref="FoldedDiagnostic"/>）。</summary>
    public static bool IsFolded(IEnumerable<DecompilerDiagnostic> diagnostics) =>
        diagnostics.Any(diagnostic => diagnostic.Code == FoldedDiagnostic);

    /// <summary>
    /// 方法体里 <c>return</c> 出去的值的类型（ECMA-334 §15.15）。折回的 async 方法（或含顶层 <c>await</c> 的方法）
    /// 返回的是任务结果（<c>Task&lt;T&gt;</c> / <c>ValueTask&lt;T&gt;</c> / <c>UniTask&lt;T&gt;</c> 的 T），不是声明的任务包装类型；
    /// 非泛型 async 任务（<c>Task</c> / <c>ValueTask</c> / <c>UniTask</c> / <c>void</c>）返回 <c>System.Void</c>；
    /// 非基元 T 且元数据判不出值类型/引用类型时为 null（绝不退回任务包装类型）。其余非 async 方法就是声明的返回类型。
    /// </summary>
    public static TypeConstraint? BodyReturnType(SemanticMethod method, IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!IsFolded(method.Diagnostics.Items) && !ContainsTopLevelAwait(method))
        {
            return method.ReturnType;
        }

        var evidence = method.ReturnType.Evidence;
        if (TaskResult(method.ReturnType) is not { } result)
        {
            return new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), evidence);
        }

        if (PrimitiveTaskResult(result, evidence) is { } primitive)
        {
            return primitive;
        }

        if (fields?.IsValueType(result, method.Method.DeclaringType) is not { } isValue)
        {
            return null;
        }

        if (isValue && TryEnumUnderlying(fields, result, method.Method.DeclaringType, evidence) is { } underlying)
        {
            return new TypeConstraint.Enum(result, underlying, evidence);
        }

        return isValue
            ? new TypeConstraint.ManagedValue(result, evidence)
            : new TypeConstraint.ManagedReference(result, evidence);
    }

    private static TypeConstraint.Integer? TryEnumUnderlying(
        IInstanceFieldLookup fields,
        TypeKey result,
        TypeKey context,
        EvidenceSet evidence) =>
        fields.ValueTypeInstanceFields(result, context) is [var sole]
        && string.Equals(sole.Key.Name, "value__", StringComparison.Ordinal)
            ? sole.Type as TypeConstraint.Integer ?? new TypeConstraint.Integer(32, Signedness.Signed, evidence)
            : null;

    private static bool ContainsTopLevelAwait(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .Any(expression => SemanticExpressionWalk.Evaluated(expression).Any(node => node is SemanticExpression.Await));

    private static TypeConstraint? PrimitiveTaskResult(TypeKey result, EvidenceSet evidence) =>
        result.FullName switch
        {
            "System.Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "System.Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "System.SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "System.Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "System.UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "System.Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "System.UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "System.Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "System.UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "System.Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "System.Single" => new TypeConstraint.Float(32, evidence),
            "System.Double" => new TypeConstraint.Float(64, evidence),
            _ => null
        };

    /// <summary>
    /// <c>SetResult(0)</c> 折成的 <c>return 0</c>：寄存器里的 0 对任务结果类型 T 就是 null / default(T)。按元数据判 T 是值类型还是
    /// 引用类型给常量定型，发射成 <c>null</c> / <c>default(T)</c>，不再是 <c>return 0L</c>。判不出就不动。
    /// </summary>
    private static SemanticBlock RetypeZeroReturns(
        SemanticBlock block,
        TypeConstraint returnType,
        TypeKey context,
        IInstanceFieldLookup? fields)
    {
        if (fields is null
            || TaskResult(returnType) is not { } result
            || fields.IsValueType(result, context) is not { } isValue
            || !block.Statements.Any(IsZeroReturn))
        {
            return block;
        }

        var evidence = returnType.Evidence;
        TypeConstraint typed = isValue
            ? (TryEnumUnderlying(fields, result, context, evidence) is { } enumUnderlying
                ? new TypeConstraint.Enum(result, enumUnderlying, evidence)
                : new TypeConstraint.ManagedValue(result, evidence))
            : new TypeConstraint.ManagedReference(result, evidence);
        // 引用类型上的 0 写成 null 字面量；装着整数 0 的引用类型常量会被写成 (T)0。
        return block with
        {
            Statements = [.. block.Statements.Select(statement => statement is SemanticStatement.Return { Value: SemanticExpression.Constant zero } returned
                && IsZeroReturn(statement)
                    ? returned with { Value = zero with { Value = isValue ? zero.Value : null, Type = typed } }
                    : statement)]
        };
    }

    private static bool IsZeroReturn(SemanticStatement statement) =>
        statement is SemanticStatement.Return { Value: SemanticExpression.Constant constant }
        && constant.Type is TypeConstraint.Integer or TypeConstraint.Unknown
        && SemanticConstants.TryInt64(constant, out var value)
        && value == 0;

    /// <summary>返回类型是否为异步迭代器契约（<c>IAsyncEnumerable&lt;T&gt;</c> / <c>IAsyncEnumerator&lt;T&gt;</c>）。</summary>
    public static bool IsAsyncIteratorReturn(TypeConstraint returnType) =>
        returnType switch
        {
            TypeConstraint.ManagedReference { Type: { Name: var name } }
                => name.StartsWith("IAsyncEnumerable", StringComparison.Ordinal)
                    || name.StartsWith("IAsyncEnumerator", StringComparison.Ordinal),
            _ => false
        };

    /// <summary>任务型返回类型的唯一类型实参（<c>Task&lt;T&gt;</c> / <c>ValueTask&lt;T&gt;</c> / <c>UniTask&lt;T&gt;</c> 及自定义泛型任务类型的 T；排除 <c>IAsyncEnumerable&lt;T&gt;</c>）。</summary>
    private static TypeKey? TaskResult(TypeConstraint returnType) =>
        IsAsyncIteratorReturn(returnType)
            ? null
            : returnType switch
            {
                TypeConstraint.ManagedReference { Type.Arguments: [var result] } => result,
                TypeConstraint.ManagedValue { Type.Arguments: [var result] } => result,
                _ => null
            };

    internal static bool IsBookkeeping(SemanticStatement statement) => IsCompilerBookkeeping(statement);

    internal static bool IsSuspend(SemanticStatement statement) => IsAwaitSuspend(statement);

    internal static bool TryAwaiterSource(SemanticStatement statement, out SemanticExpression expression) => TryGetAwaiter(statement, out expression);

    internal static bool TryCompletion(SemanticStatement statement, out SemanticExpression? value, out EvidenceSet evidence) =>
        TrySetResult(statement, out value, out evidence);

    internal static bool IsSetException(SemanticStatement statement) =>
        CallExpression(statement) is { } call
        && SemanticCallNames.IsMethod(call, "SetException")
        && IsBuilderCall(call);

    internal static SemanticExpression RewriteWrapper(
        SemanticExpression expression,
        MethodKey enclosing,
        SemanticExpression.Parameter? enclosingThis,
        Func<SemanticExpression, MethodKey?>? resolveBaseWrapper = null) =>
        RewriteAsyncWrapper(expression, enclosing, enclosingThis, resolveBaseWrapper);

    private static bool IsStateMachineProtocolMethod(MethodKey method)
    {
        if (!DisplayClassLambdaFolding.IsStateMachineName(method.DeclaringType.Name))
        {
            return false;
        }

        var name = method.Name;
        var dot = name.LastIndexOf('.');
        var simple = dot >= 0 ? name[(dot + 1)..] : name;
        return simple is "MoveNext" or "SetStateMachine" or "Dispose" or "DisposeAsync" or "Reset"
            or "GetEnumerator" or "GetAsyncEnumerator" or "MoveNextAsync" or "get_Current" or ".ctor";
    }

    /// <summary>
    /// 判定调用是否真正作用在状态机编译器构造器（<c>&lt;&gt;t__builder</c> / <c>Async*MethodBuilder</c> /
    /// <c>ManualResetValueTaskSourceCore</c> / <c>AutoResetUniTaskCompletionSource</c>）上；
    /// 严格排除用户的 <c>TaskCompletionSource&lt;T&gt;.SetResult/SetException</c>、<c>UniTaskCompletionSource</c> 与用户自定义 Promise！
    /// </summary>
    internal static bool IsBuilderCall(SemanticExpression? expression)
    {
        if (expression is SemanticExpression.Call call)
        {
            if (call.Method is { DeclaringType: var owner } && IsUserCompletionSourceType(owner))
            {
                return false;
            }

            if (call.Receiver is { } receiver)
            {
                if (IsUserCompletionSourceExpr(receiver))
                {
                    return false;
                }

                if (IsBuilderReceiverExpr(receiver))
                {
                    return true;
                }
            }

            return call.Method is { DeclaringType: var declaring } && IsCompilerAsyncBuilderType(declaring);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            if (intrinsic.Arguments.Length > 0)
            {
                if (IsUserCompletionSourceExpr(intrinsic.Arguments[0]))
                {
                    return false;
                }

                if (IsBuilderReceiverExpr(intrinsic.Arguments[0]))
                {
                    return true;
                }
            }

            foreach (var arg in intrinsic.Arguments)
            {
                if (arg is SemanticExpression.RuntimeIntrinsic { Name: var meta }
                    && meta.StartsWith("metadata.method:", StringComparison.Ordinal))
                {
                    if (meta.Contains("TaskCompletionSource", StringComparison.Ordinal)
                        || (meta.Contains("UniTaskCompletionSource", StringComparison.Ordinal)
                            && !meta.Contains("AutoResetUniTaskCompletionSource", StringComparison.Ordinal)))
                    {
                        return false;
                    }

                    if (meta.Contains("MethodBuilder", StringComparison.Ordinal)
                        || meta.Contains("ManualResetValueTaskSourceCore", StringComparison.Ordinal)
                        || meta.Contains("AutoResetUniTaskCompletionSource", StringComparison.Ordinal)
                        || meta.Contains("AsyncUniTask", StringComparison.Ordinal)
                        || meta.Contains("StateMachineRunnerPromise", StringComparison.Ordinal)
                        || (s_activeBuilderType.Value is { Name.Length: > 0 } activeBuilder
                            && meta.Contains(activeBuilder.Name, StringComparison.Ordinal)))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    /// <summary>当前正在重建的状态机从元数据/IR 解析出的实际 <c>&lt;&gt;t__builder</c> 字段类型（支持任意自定义 <c>[AsyncMethodBuilder]</c>）。</summary>
    private static readonly AsyncLocal<TypeKey?> s_activeBuilderType = new();

    internal static IDisposable PushActiveBuilderType(TypeKey? builderType)
    {
        var previous = s_activeBuilderType.Value;
        s_activeBuilderType.Value = builderType;
        return new ActiveBuilderScope(previous);
    }

    private sealed class ActiveBuilderScope(TypeKey? previous) : IDisposable
    {
        public void Dispose() => s_activeBuilderType.Value = previous;
    }

    internal static TypeKey? ResolveStateMachineBuilderType(SemanticMethod moveNext, IInstanceFieldLookup? fields)
    {
        if (fields is not null)
        {
            foreach (var name in new[] { "<>t__builder", "t__builder", "_t__builder", "__t__builder" })
            {
                if (fields.FindInstanceFieldByName(moveNext.Method.DeclaringType, name) is { } binding
                    && AsyncStateMachineGraph.TypeOf(binding.Type) is { } found)
                {
                    return found;
                }
            }
        }

        foreach (var statement in moveNext.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Field { Key.Name: { } fieldName } field
                    && fieldName.Contains("t__builder", StringComparison.Ordinal)
                    && AsyncStateMachineGraph.TypeOf(field) is { } inferred)
                {
                    return inferred;
                }
            }
        }

        return null;
    }

    internal static bool IsCompilerAsyncBuilderType(TypeKey type)
    {
        if (IsUserCompletionSourceType(type))
        {
            return false;
        }

        if (s_activeBuilderType.Value is { } activeBuilder
            && !string.IsNullOrEmpty(activeBuilder.Name)
            && TypeKey.SameDefinition(type, activeBuilder))
        {
            return true;
        }

        return type.Name.Contains("MethodBuilder", StringComparison.Ordinal)
            || type.Name.StartsWith("ManualResetValueTaskSourceCore", StringComparison.Ordinal)
            || type.Name.StartsWith("AutoResetUniTaskCompletionSource", StringComparison.Ordinal)
            || type.Name.StartsWith("AsyncUniTask", StringComparison.Ordinal)
            || type.Name.StartsWith("IStateMachineRunnerPromise", StringComparison.Ordinal)
            || type.Name.Contains("StateMachineRunnerPromise", StringComparison.Ordinal)
            || (type.Namespace is "System.Runtime.CompilerServices" or "Cysharp.Threading.Tasks.CompilerServices"
                && (type.Name.Contains("Builder", StringComparison.Ordinal)
                    || type.Name.Contains("StateMachineRunner", StringComparison.Ordinal)));
    }

    private static bool IsUserCompletionSourceType(TypeKey type) =>
        type.Name.StartsWith("TaskCompletionSource", StringComparison.Ordinal)
        || (type.Name.Contains("CompletionSource", StringComparison.Ordinal)
            && !type.Name.StartsWith("AutoResetUniTaskCompletionSource", StringComparison.Ordinal));

    private static bool IsUserCompletionSourceExpr(SemanticExpression expr) =>
        expr.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } rt } => IsUserCompletionSourceType(rt),
            TypeConstraint.ManagedValue { Type: { } vt } => IsUserCompletionSourceType(vt),
            TypeConstraint.ManagedByRef { Type: { } bt } => IsUserCompletionSourceType(bt),
            _ => false
        };

    private static bool IsBuilderReceiverExpr(SemanticExpression expr)
    {
        if (expr is SemanticExpression.AddressOf addr)
        {
            expr = addr.Target;
        }

        if (expr is SemanticExpression.Field { Key.Name: { } fieldName } field)
        {
            if (fieldName.Contains("t__builder", StringComparison.Ordinal)
                || fieldName.Contains("v__promiseOfValueOrEnd", StringComparison.Ordinal)
                || (fieldName is "runnerPromise" or "core" or "promise" && field.Receiver is { } parent && IsBuilderReceiverExpr(parent)))
            {
                return true;
            }
        }

        return expr.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } rt } => IsCompilerAsyncBuilderType(rt),
            TypeConstraint.ManagedValue { Type: { } vt } => IsCompilerAsyncBuilderType(vt),
            TypeConstraint.ManagedByRef { Type: { } bt } => IsCompilerAsyncBuilderType(bt),
            _ => false
        };
    }

    internal static SemanticStatement SubstituteCaptures(
        SemanticStatement statement,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        TypeKey stateMachine = default,
        IReadOnlySet<int>? selfAliases = null) =>
        Substitute(statement, captures, enclosingThis, selfAliases);

    internal static SemanticExpression SubstituteCaptures(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        TypeKey stateMachine = default,
        IReadOnlySet<int>? selfAliases = null) =>
        Substitute(expression, captures, enclosingThis, selfAliases);

    internal static SemanticExpression? StatementCall(SemanticStatement statement) => CallExpression(statement);

    internal static bool IsOwnMachineField(SemanticExpression.Field field, TypeKey stateMachine) =>
        field.Key.DeclaringType.Equals(stateMachine)
        || string.Equals(field.Key.DeclaringType.Name, stateMachine.Name, StringComparison.Ordinal)
        // 泛型状态机：字段键记的是定义（`<Run>d__5`1`），状态机类型按实例写（`<Run>d__5<object>`）。
        || TypeKey.SameDefinition(field.Key.DeclaringType, stateMachine)
        // 完全共享实例的状态机类型来自 il2cpp 的类型名：编译器名字里的 <、> 洗成了 _，后面还跟着打印形实参
        // （`_RunOnThreadPool_d__82<__Il2CppFullySharedGenericType>`），字段键仍是 metadata 的定义（`<RunOnThreadPool>d__82`1`）：
        // 两边都收回实参表、去掉元数后缀，再按 C# 编译器名字的规整写法比（UniTask RunOnThreadPool<T> 的 `<>7__wrapN` 因此没落成局部）。
        || field.Key.DeclaringType.Namespace == stateMachine.Namespace
            && CompilerGeneratedNames.Same(
                DefinitionName(field.Key.DeclaringType),
                DefinitionName(stateMachine));

    /// <summary>类型键的定义名：打印形实参（`_X_d__82&lt;__Il2CppFullySharedGenericType&gt;`）收回实参表、去掉元数后缀，只留嵌套类型自己的名字。</summary>
    private static string DefinitionName(TypeKey type) =>
        PrintedGenericTypeKeys.StripArity(CompilerGeneratedNames.NestedSimpleName(PrintedGenericTypeKeys.Normalize(type).Name));

    /// <summary>
    /// Roslyn 的启动方法声明在拥有 async 方法的类型上，新建 / 初始化状态机再 <c>Start</c>；状态机类型自己的方法
    /// （<c>MoveNext</c>、<c>SetStateMachine</c>）里那颗 <c>this</c> 就是状态机，不是启动方法。
    /// </summary>
    private static bool IsOwnMachine(SemanticMethod method, TypeKey machine) =>
        CompilerGeneratedNames.Same(
            CompilerGeneratedNames.NestedSimpleName(method.Method.DeclaringType.Name),
            CompilerGeneratedNames.NestedSimpleName(machine.Name));

    internal static bool LooksAsync(SemanticMethod method)
    {
        var hasMachine = false;
        var hasStart = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (IsAsyncMarker(expression))
                {
                    return true;
                }

                if (TypeNameOf(expression) is { } name
                    && DisplayClassLambdaFolding.IsStateMachineName(name))
                {
                    hasMachine = true;
                }
            }

            var call = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (SemanticCallNames.IsMethod(
                    call,
                    "AwaitUnsafeOnCompleted",
                    "AwaitOnCompleted",
                    "SetResult",
                    "SetException"))
            {
                return true;
            }

            if (SemanticCallNames.IsMethod(call, "Start"))
            {
                hasStart = true;
            }
        }

        return hasMachine && hasStart;
    }

    /// <summary>IL2CPP_NO_DIRECT_ASYNC_START=1：不认「对 async 状态机直接调 MoveNext」的启动方法（对照用）。</summary>
    private static readonly bool s_noDirectStart = Environment.GetEnvironmentVariable("IL2CPP_NO_DIRECT_ASYNC_START") == "1";

    /// <summary>
    /// 启动方法的另一种样子：对一颗 async 状态机直接调 <c>MoveNext()</c>。<c>builder.Start(ref sm)</c> 按 builder 契约只是
    /// <c>sm.MoveNext()</c>（前后存取执行上下文）；这个泛型实例被并入之后（C++ 编译器内联，或按实例特化）启动方法里剩下的就是这一句，
    /// <c>Start</c> 这个名字和 builder 字段的写（整块清零带过）都可以不在了。状态机是不是 async 的由 metadata 答：C# 编译器给 async
    /// 状态机生成 <c>&lt;&gt;t__builder</c> 字段，迭代器的状态机没有——对迭代器直接调 MoveNext 是用户代码，不是启动。
    /// </summary>
    internal static bool StartsAsyncMachine(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        if (fields is null || s_noDirectStart)
        {
            return false;
        }

        var hasMoveNext = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (CallExpression(statement) is SemanticExpression.Call { Receiver: { } receiver, Arguments.Length: 0 } call
                && SemanticCallNames.IsMethod(call, "MoveNext"))
            {
                hasMoveNext = true;
                if (TypeKeyOf(receiver) is { } machine
                    && DisplayClassLambdaFolding.IsStateMachineName(machine.Name)
                    && MachineBelongsToMethod(machine, method.Method)
                    && HasBuilderField(fields, machine, method.Method.DeclaringType))
                {
                    return true;
                }
            }
            else if (SemanticExpressionWalk.All(statement).Any(expr =>
                expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && name.StartsWith("metadata.method:", StringComparison.Ordinal)
                && name.EndsWith("::MoveNext", StringComparison.Ordinal)))
            {
                hasMoveNext = true;
            }
        }

        // Unity 6000.4 `Il2CppFakeBoxBuffer` 内联 `AsyncUniTaskMethodBuilder<T>.Start<d__N>()` 或接口派发 MoveNext 时，
        // MoveNext 的接收者可能是 IAsyncStateMachine / FakeBox，但方法体仍引用 `d__N` 状态机类型且元数据存在 `<>t__builder`。
        if (hasMoveNext
            && FindStateMachineType(method) is { } foundMachine
            && MachineBelongsToMethod(foundMachine, method.Method)
            && HasBuilderField(fields, foundMachine, method.Method.DeclaringType))
        {
            return true;
        }

        return false;
    }

    /// <summary>
    /// 校验候选 async 状态机类型是否属于当前启动方法，防止嵌套显示类里 async lambda 的状态机
    /// （如 `OffersScheduler.__c__DisplayClass24_0.&lt;&lt;ShowOffer&gt;b__0&gt;d`）被误配到外层非 async 方法 `ShowOffer` 上
    /// （引发 CS1983 及完全错误的异步方法体替换）。
    /// </summary>
    private static bool MachineBelongsToMethod(TypeKey machine, MethodKey method)
    {
        var fullName = machine.Name ?? string.Empty;
        var simple = CompilerGeneratedNames.NestedSimpleName(fullName);
        var methodName = method.Name ?? string.Empty;
        var methodDeclaring = method.DeclaringType.Name ?? string.Empty;

        // 显示类内部嵌套的状态机（如 `Outer.__c__DisplayClass24_0.<<M>b__0>d`）只能归属显示类自身的方法，
        // 绝不能归属外层非显示类的方法。
        var machineInDisplayClass = fullName.Contains("DisplayClass", StringComparison.Ordinal);
        var methodInDisplayClass = methodDeclaring.Contains("DisplayClass", StringComparison.Ordinal);
        if (machineInDisplayClass && !methodInDisplayClass)
        {
            return false;
        }

        // Roslyn 为 async lambda / 局部函数生成的状态机名形如 `<<M>b__0>d` / `<<M>g__Local|0_0>d`
        // （清洗后为 `__M_b__0_d` 或含 `>b__` / `>g__`）：只能匹配对应的 lambda / 局部函数，不能匹配外层普通方法 `M`。
        var isLambdaOrLocalMachine = simple.Contains(">b__", StringComparison.Ordinal)
            || simple.Contains(">g__", StringComparison.Ordinal)
            || simple.Contains("_b__", StringComparison.Ordinal)
            || simple.Contains("_g__", StringComparison.Ordinal);
        var isLambdaOrLocalMethod = methodName.Contains(">b__", StringComparison.Ordinal)
            || methodName.Contains(">g__", StringComparison.Ordinal)
            || methodName.Contains("_b__", StringComparison.Ordinal)
            || methodName.Contains("_g__", StringComparison.Ordinal);
        if (isLambdaOrLocalMachine && !isLambdaOrLocalMethod)
        {
            return false;
        }

        return true;
    }

    /// <summary>状态机类型上有没有 <c>&lt;&gt;t__builder</c>（metadata 名可能被洗过，按协议片段认，与 <see cref="IInstanceFieldLookup.FindStateField"/> 同一口径）。</summary>
    private static bool HasBuilderField(IInstanceFieldLookup fields, TypeKey machine, TypeKey context)
    {
        foreach (var name in new[] { "<>t__builder", "t__builder", "_t__builder", "__t__builder" })
        {
            if (fields.FindInstanceFieldByName(machine, name, context) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsAsyncMarker(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Field { Key.Name: { } field }
            && (field.Contains("t__builder", StringComparison.Ordinal)
                || field.Contains("u__", StringComparison.Ordinal)))
        {
            return true;
        }

        var name = expression switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
            SemanticExpression.Call call => call.DisplayName,
            SemanticExpression.NewObject created => created.ObjectType.Name,
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type.Name,
            { Type: TypeConstraint.ManagedValue { Type: { } value } } => value.Name,
            _ => null
        };
        return name is not null
            && (name.Contains("AsyncTaskMethodBuilder", StringComparison.Ordinal)
                || name.Contains("AsyncValueTaskMethodBuilder", StringComparison.Ordinal)
                || name.Contains("AsyncVoidMethodBuilder", StringComparison.Ordinal)
                || name.Contains("AsyncIteratorMethodBuilder", StringComparison.Ordinal)
                || name.Contains("AsyncUniTaskMethodBuilder", StringComparison.Ordinal)
                || name.Contains("AsyncUniTaskVoidMethodBuilder", StringComparison.Ordinal)
                || name.EndsWith("MethodBuilder", StringComparison.Ordinal)
                || name.Contains("MethodBuilder`", StringComparison.Ordinal)
                || name.Contains("t__builder", StringComparison.Ordinal));
    }

    private static string MoveNextUsage(TypeKey type)
    {
        var assembly = string.IsNullOrEmpty(type.Assembly) ? "" : type.Assembly;
        var fullName = string.IsNullOrEmpty(type.Namespace)
            ? type.Name
            : type.Namespace + "." + type.Name;
        var simple = CompilerGeneratedNames.NestedSimpleName(type.Name);
        if (!string.Equals(simple, type.Name, StringComparison.Ordinal))
        {
            fullName = string.IsNullOrEmpty(type.Namespace)
                ? simple
                : type.Namespace + "." + simple;
        }

        return string.IsNullOrEmpty(assembly)
            ? $"metadata.method::{fullName}::MoveNext"
            : $"metadata.method:{assembly}:{fullName}::MoveNext";
    }

    internal sealed record KickoffDisplayInit(
        SemanticExpression Allocation,
        ImmutableArray<(SemanticExpression.Field Field, SemanticExpression Value)> FieldWrites);

    private static bool TryFindStateMachine(
        SemanticMethod method,
        out TypeKey type,
        out Dictionary<string, SemanticExpression> captures,
        out Dictionary<string, KickoffDisplayInit> kickoffDisplays)
    {
        type = default!;
        captures = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        kickoffDisplays = new Dictionary<string, KickoffDisplayInit>(StringComparer.Ordinal);
        int? localId = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewObject created
                }
                && DisplayClassLambdaFolding.IsStateMachineName(created.ObjectType.Name)
                && MachineBelongsToMethod(created.ObjectType, method.Method))
            {
                type = created.ObjectType;
                localId = local.Id;
                break;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local allocated,
                    Value: var value
                }
                && TypeNameOf(value) is { } name
                && DisplayClassLambdaFolding.IsStateMachineName(name))
            {
                var candidate = TypeKeyOf(value)
                    ?? new TypeKey(
                        method.Method.DeclaringType.Assembly,
                        method.Method.DeclaringType.Namespace,
                        CompilerGeneratedNames.NestedSimpleName(name));
                if (MachineBelongsToMethod(candidate, method.Method))
                {
                    type = candidate;
                    localId = allocated.Id;
                    break;
                }
            }
        }

        if (string.IsNullOrEmpty(type.Name))
        {
            var found = FindStateMachineType(method);
            if (found is null || !MachineBelongsToMethod(found.Value, method.Method))
            {
                return false;
            }

            type = found.Value;
        }

        // 收集启动方法里分配的显示类局部（含引用类型 `d = new <>c__DisplayClass38_0(); sm.<>8__1 = d;`
        // 以及值类型结构体显示类 `<>c__DisplayClass38_0 d = default; d.x = arg; sm.<>8__1 = d;`）：
        // MoveNext 本身不再重新初始化这个显示类，必须把启动期的分配/默认初始化及字段写搬进折回后的入口块。
        var displayAllocations = new Dictionary<int, SemanticExpression>();
        var displayFieldWrites = new Dictionary<int, List<(SemanticExpression.Field Field, SemanticExpression Value)>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local displayLocal,
                    Value: SemanticExpression.NewObject allocatedDisplay
                }
                && DisplayClassLambdaFolding.IsDisplayClassName(allocatedDisplay.ObjectType.Name))
            {
                displayAllocations[displayLocal.Id] = allocatedDisplay;
            }
            else if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local structDisplayLocal,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } defaultDisplay
                }
                && structDisplayLocal.Type is TypeConstraint.ManagedValue { Type: var structDisplayType }
                && DisplayClassLambdaFolding.IsDisplayClassName(structDisplayType.Name))
            {
                displayAllocations[structDisplayLocal.Id] = defaultDisplay;
            }
            else if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } writtenField,
                    Value: var writtenValue
                }
                && (displayAllocations.ContainsKey(owner.Id)
                    || (owner.Type is TypeConstraint.ManagedValue { Type: var ownerStruct }
                        && DisplayClassLambdaFolding.IsDisplayClassName(ownerStruct.Name)))
                && (IsKickoffArgument(writtenValue) || writtenValue is SemanticExpression.Constant))
            {
                if (!displayAllocations.ContainsKey(owner.Id) && owner.Type is TypeConstraint.ManagedValue structConstraint)
                {
                    displayAllocations[owner.Id] = new SemanticExpression.RuntimeIntrinsic("Default", [], structConstraint, writtenField.Evidence);
                }

                (displayFieldWrites.TryGetValue(owner.Id, out var list) ? list : displayFieldWrites[owner.Id] = [])
                    .Add((writtenField, writtenValue));
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: var receiver,
                        Key.Name: { } field
                    },
                    Value: { } captured
                }
                && IsStateMachineReceiver(receiver, localId, type))
            {
                if (IsKickoffArgument(captured))
                {
                    captures[field] = captured;
                    captures[CompilerGeneratedNames.Normalize(field)] = captured;
                    var paramMarker = field.IndexOf("3__", StringComparison.Ordinal);
                    if (paramMarker >= 0 && paramMarker + 3 < field.Length)
                    {
                        var bareParam = field[(paramMarker + 3)..];
                        captures.TryAdd(bareParam, captured);
                        captures.TryAdd(CompilerGeneratedNames.Normalize(bareParam), captured);
                    }
                }
                else if (captured is SemanticExpression.Local capturedDisplay
                    && displayAllocations.TryGetValue(capturedDisplay.Id, out var displayAlloc))
                {
                    var writes = displayFieldWrites.TryGetValue(capturedDisplay.Id, out var list)
                        ? list.ToImmutableArray()
                        : [];
                    var init = new KickoffDisplayInit(displayAlloc, writes);
                    kickoffDisplays[field] = init;
                    kickoffDisplays[CompilerGeneratedNames.Normalize(field)] = init;
                }
                else if (captured is SemanticExpression.NewObject directDisplay
                    && DisplayClassLambdaFolding.IsDisplayClassName(directDisplay.ObjectType.Name))
                {
                    var init = new KickoffDisplayInit(directDisplay, []);
                    kickoffDisplays[field] = init;
                    kickoffDisplays[CompilerGeneratedNames.Normalize(field)] = init;
                }
            }
        }

        // Roslyn 把形参抄进同名字段：启动方法里那次写即使认不出（值被拆成逐字段搬运等），按名字也对得上。
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Index >= 0 && !string.IsNullOrEmpty(parameter.Name))
            {
                captures.TryAdd(parameter.Name, parameter);
            }
        }

        return true;
    }

    /// <summary>
    /// 启动方法写进状态机的值里，只有形参（含 this）算「捕获」：Roslyn 的启动方法只把形参与 this 抄进字段；其余的写是
    /// 结构体状态机的零初始化（提升局部 <c>&lt;x&gt;5__N</c>、spill 临时）或协议初值（state、builder）。把零初始化当捕获
    /// 代进 MoveNext，每个提升局部都会变成 <c>default</c>（读不到、out 实参写不进、<c>i++</c> 变成 <c>i = 1</c>）。
    /// </summary>
    private static bool IsKickoffArgument(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsKickoffArgument(receiver),
            SemanticExpression.Unary { Operator: "cast" or "copy" or "sign_extend" or "zero_extend" or "truncate", Operand: var operand } =>
                IsKickoffArgument(operand),
            _ => false
        };

    private static TypeKey? FindStateMachineType(SemanticMethod method)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (TypeKeyOf(expression) is { } key
                    && DisplayClassLambdaFolding.IsStateMachineName(key.Name))
                {
                    return key;
                }

                if (TypeNameOf(expression) is { } name
                    && DisplayClassLambdaFolding.IsStateMachineName(name))
                {
                    return new TypeKey(
                        method.Method.DeclaringType.Assembly,
                        method.Method.DeclaringType.Namespace,
                        CompilerGeneratedNames.NestedSimpleName(name));
                }
            }
        }

        return null;
    }

    private static bool IsStateMachineReceiver(
        SemanticExpression? receiver,
        int? localId,
        TypeKey type)
    {
        if (receiver is SemanticExpression.Local local && localId is { } id && local.Id == id)
        {
            return true;
        }

        return TypeKeyOf(receiver) is { } key
            && CompilerGeneratedNames.Same(
                CompilerGeneratedNames.NestedSimpleName(key.Name),
                CompilerGeneratedNames.NestedSimpleName(type.Name));
    }

    private static TypeKey? TypeKeyOf(SemanticExpression? expression) =>
        expression switch
        {
            SemanticExpression.NewObject created => created.ObjectType,
            SemanticExpression.Field { Key.DeclaringType: var declaring }
                when DisplayClassLambdaFolding.IsStateMachineName(declaring.Name) => declaring,
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type,
            { Type: TypeConstraint.ManagedValue { Type: { } value } } => value,
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out var assembly,
                    out var fullName) =>
                FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName),
            _ => null
        };

    private static string? TypeNameOf(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out _,
                    out var fullName) => CompilerGeneratedNames.NestedSimpleName(fullName),
            SemanticExpression.NewObject created => created.ObjectType.Name,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 1
            } call => TypeNameOf(call.Arguments[0]),
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type.Name,
            { Type: TypeConstraint.ManagedValue { Type: { } value } } => value.Name,
            _ => null
        };

    /// <summary>
    /// 写入的目标落在状态机自己的协议存储之下：<c>this.&lt;&gt;1__state</c>、<c>this.&lt;&gt;u__N</c>（跨挂起点保存的 awaiter）、
    /// <c>this.&lt;&gt;t__builder</c>，或它们的任意子字段（<c>this.&lt;&gt;u__1.m_task = t</c>——单字段 awaiter 被拆成写内层字段）。
    /// 这些存储只有 Roslyn 的状态机协议在用，源码里不存在。被提升的用户局部（<c>&lt;x&gt;5__N</c>）、
    /// 捕获的外层 this（<c>&lt;&gt;4__this</c>）之下的写入是用户代码，不在此列。
    /// </summary>
    internal static bool IsProtocolStorageWrite(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Field target }
        && ProtocolRoot(target) is not null;

    /// <summary>读的是状态机协议存储（或它的子字段）：只有挂起 / resume / 完成区用。</summary>
    internal static bool IsProtocolStorageRead(SemanticExpression.Field field) => ProtocolRoot(field) is not null;

    private static SemanticExpression.Field? ProtocolRoot(SemanticExpression.Field field)
    {
        SemanticExpression? current = field;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Field step; depth++)
        {
            if (step.Receiver is SemanticExpression.Parameter { Index: -1 }
                && !step.IsStatic
                && DisplayClassLambdaFolding.IsStateMachineName(step.Key.DeclaringType.Name))
            {
                var name = step.Key.Name;
                return name.Contains("1__state", StringComparison.Ordinal)
                    || name.Contains("t__builder", StringComparison.Ordinal)
                    || name.Contains("v__promiseOfValueOrEnd", StringComparison.Ordinal)
                    || name.Contains("w__disposeMode", StringComparison.Ordinal)
                    || name.Contains("l__initialThreadId", StringComparison.Ordinal)
                    || name.Contains("x__combinedTokens", StringComparison.Ordinal)
                    || System.Text.RegularExpressions.Regex.IsMatch(name, @"(^|[<>_])u__\d+$")
                        ? step
                        : null;
            }

            current = step.Receiver;
        }

        return null;
    }

    private static bool IsCompilerBookkeeping(SemanticStatement statement)
    {
        if (IsProtocolStorageWrite(statement))
        {
            return true;
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name } target
            })
        {
            // 只有状态机自己的字段才是簿记。显示类也有 `<>4__this`（lambda 捕获的外层 this），
            // `display.<>4__this = this.<>4__this` 是捕获写，删了 lambda 就折不回去。
            var owner = target.Key.DeclaringType.Name;
            var ownedByStateMachine = DisplayClassLambdaFolding.IsStateMachineName(owner)
                || !DisplayClassLambdaFolding.IsDisplayClassName(owner)
                    && target.Receiver is SemanticExpression.Parameter { Index: -1 };
            return ownedByStateMachine && CompilerGeneratedNames.IsStateMachineField(name);
        }

        if (statement is SemanticStatement.Assign
            {
                Value: SemanticExpression.Field { Key.Name: { } source }
            })
        {
            return source.Contains("1__state", StringComparison.Ordinal);
        }

        if (statement is SemanticStatement.Throw thrown
            && IsSynthesizedNoreturnThrow(thrown.Value))
        {
            return true;
        }

        return false;
    }

    private static bool IsSynthesizedNoreturnThrow(SemanticExpression value) =>
        SyntheticNoreturn.IsThrowValue(value);

    private static object? UnwrapConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value } ? value : null;

    private static bool IsAwaitSuspend(SemanticStatement statement) =>
        SemanticCallNames.IsMethod(
            CallExpression(statement),
            "AwaitUnsafeOnCompleted",
            "AwaitOnCompleted",
            "SetStateMachine");

    private static bool TryGetAwaiter(SemanticStatement statement, out SemanticExpression expression)
    {
        expression = default!;
        var call = CallExpression(statement);
        if (!SemanticCallNames.IsMethod(call, "GetAwaiter"))
        {
            return false;
        }

        // 扩展方法形的 `GetAwaiter(this AsyncOperation op)`（UniTask / IEnumeratorAwaitExtensions）：被 await 的是那个实参。
        // InstanceReceiver 对没有接收者的 Call 返回调用本身，所以先看这一形。
        expression = call is SemanticExpression.Call { Receiver: null, Arguments: [var awaitable] }
            ? awaitable
            : SemanticCallNames.InstanceReceiver(call!) ?? call!;
        return true;
    }

    private static bool IsAsyncWrapperStatement(SemanticStatement statement) =>
        DisplayClassLambdaFolding.IsAsyncWrapperMethod(
            SemanticCallNames.MethodName(CallExpression(statement)));

    private static SemanticExpression RewriteAsyncWrapper(
        SemanticExpression expression,
        MethodKey enclosing,
        SemanticExpression.Parameter? enclosingThis,
        Func<SemanticExpression, MethodKey?>? resolveBaseWrapper = null)
    {
        if (enclosing.Name is null
            || !DisplayClassLambdaFolding.IsAsyncWrapperMethod(
                SemanticCallNames.MethodName(expression)))
        {
            return expression;
        }

        var targetMethod = resolveBaseWrapper?.Invoke(expression) ?? enclosing;
        return BaseCall(expression, targetMethod, enclosingThis, expression.Evidence);
    }

    private static SemanticExpression BaseCall(
        SemanticExpression original,
        MethodKey targetMethod,
        SemanticExpression.Parameter? enclosingThis,
        EvidenceSet evidence)
    {
        // 修复 <>n__0 / <>n__1 基类异步包装调用：优先使用从包装方法体解析出的真实基类目标方法名，
        // 保留原始调用的实参、形参类型与真实返回类型（Task<T> / ValueTask<T> / UniTask<T> / 自定义任务），
        // 绝不把所有 <>n__k 盲目硬编码为 enclosing.Name！
        ImmutableArray<SemanticExpression> arguments;
        ImmutableArray<TypeConstraint> parameterTypes = default;
        TypeConstraint returnType;
        if (original is SemanticExpression.Call call)
        {
            arguments = call.Arguments;
            parameterTypes = call.ParameterTypes;
            returnType = call.Type is not TypeConstraint.Unknown
                ? call.Type
                : new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System.Threading.Tasks", "Task"),
                    evidence);
        }
        else if (original is SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            // call.unknown(this, arg0, arg1, ..., MethodInfo*)：跳过第 0 个接收者并滤掉末尾隐藏 MethodInfo。
            var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
            for (var i = 1; i < intrinsic.Arguments.Length; i++)
            {
                var arg = intrinsic.Arguments[i];
                if (arg is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && name.StartsWith("metadata.method:", StringComparison.Ordinal))
                {
                    continue;
                }

                builder.Add(arg);
            }

            arguments = builder.ToImmutable();
            returnType = intrinsic.Type is not TypeConstraint.Unknown
                ? intrinsic.Type
                : new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System.Threading.Tasks", "Task"),
                    evidence);
        }
        else
        {
            arguments = [];
            returnType = original.Type is not TypeConstraint.Unknown
                ? original.Type
                : new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System.Threading.Tasks", "Task"),
                    evidence);
        }

        return new SemanticExpression.Call(
            targetMethod,
            targetMethod.Name,
            enclosingThis,
            arguments,
            CallDispatch.Base,
            returnType,
            evidence,
            parameterTypes);
    }

    private static bool TrySetResult(
        SemanticStatement statement,
        out SemanticExpression? value,
        out EvidenceSet evidence)
    {
        value = null;
        evidence = statement.Evidence;
        var call = CallExpression(statement);
        if (!SemanticCallNames.IsMethod(call, "SetResult") || !IsBuilderCall(call))
        {
            return false;
        }

        value = ResultArgument(call);
        return true;
    }

    private static SemanticExpression? ResultArgument(SemanticExpression? call) =>
        call switch
        {
            SemanticExpression.Call { Arguments.Length: > 0 } named => named.Arguments[0],
            SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 3 } intrinsic =>
                intrinsic.Arguments[1],
            _ => null
        };

    private static SemanticExpression? CallExpression(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign.Value,
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Return { Value: { } value } => value,
            _ => null
        };

    /// <summary>
    /// 把 MoveNext 里对状态机字段的读写换成外层的形参 / 局部 / this。走 <see cref="SemanticExpressionMap"/>，
    /// 所有表达式种类（Unary、ArrayElement、lambda 块图……）与语句种类（分支条件、store）都覆盖——以前手写的递归
    /// 漏了 Unary，`!this.isEnergyGameOver` 里的字段读没被代换，后面被当成没赋值的提升局部。
    /// 自底向上：`this.&lt;&gt;4__this.X` 里内层先换成外层 this，外层字段的接收者就是那个 <paramref name="enclosingThis"/>
    /// 实例——按引用认出它，不再把外层类型上碰巧同名的字段 X 当成提升字段。
    /// </summary>
    private static SemanticStatement Substitute(
        SemanticStatement statement,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        IReadOnlySet<int>? selfAliases = null) =>
        SemanticExpressionMap.Map(statement, expression => SubstituteLeaf(expression, captures, enclosingThis, selfAliases));

    private static SemanticExpression Substitute(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        IReadOnlySet<int>? selfAliases = null) =>
        SemanticExpressionMap.Map(expression, item => SubstituteLeaf(item, captures, enclosingThis, selfAliases));

    private static SemanticExpression SubstituteLeaf(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        IReadOnlySet<int>? selfAliases = null)
    {
        if (expression is not SemanticExpression.Field { Key.Name: { } name, Receiver: { } receiver }
            || !IsThis(receiver, selfAliases)
            || enclosingThis is { } outer && ReferenceEquals(receiver, outer)
            // 接收者已经是代换进来的外层 this（显示类 / 宿主）：它上面的 <>4__this 是那个对象自己捕获的外层实例
            // （显示类里的 async lambda 是两层 `this.<>4__this.<>4__this`），不能再塌一层。只代换状态机自己的 this。
            || !IsStateMachineThis(receiver))
        {
            return expression;
        }

        if (name.Contains("4__this", StringComparison.Ordinal) && enclosingThis is { } self)
        {
            return self;
        }

        if (captures.TryGetValue(name, out var captured)
            || captures.TryGetValue(CompilerGeneratedNames.Normalize(name), out captured))
        {
            return captured;
        }

        return expression;
    }

    private static bool IsThis(SemanticExpression expression, IReadOnlySet<int>? selfAliases = null) =>
        expression is SemanticExpression.Parameter { Index: -1 }
        || (selfAliases is not null && expression is SemanticExpression.Local local && selfAliases.Contains(local.Id));

    /// <summary>MoveNext 自己的 this：类型是编译器生成的状态机；类型说不出来时照旧当它是。</summary>
    private static bool IsStateMachineThis(SemanticExpression receiver) =>
        receiver.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => IsMachineTypeName(type),
            TypeConstraint.ManagedValue { Type: { } type } => IsMachineTypeName(type),
            TypeConstraint.ManagedByRef { Type: { } type } => IsMachineTypeName(type),
            _ => true
        };

    private static bool IsMachineTypeName(TypeKey type) =>
        DisplayClassLambdaFolding.IsStateMachineName(type.Name)
        || DisplayClassLambdaFolding.IsStateMachineName(type.FullName);
}
