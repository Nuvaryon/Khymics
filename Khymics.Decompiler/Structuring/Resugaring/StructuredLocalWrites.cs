using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

[Flags]
internal enum AliasPinOptions
{
    None = 0,

    /// <summary>Pin Pointer operands of Dereference nodes (NestedLoopHeaderMerging &amp; RedundantConstantAssignFolding).</summary>
    PinDereferencePointers = 1 << 0,

    /// <summary>Pin all args of StoreIntrinsic (NestedLoopHeaderMerging); otherwise pin address-part args.</summary>
    PinAllStoreIntrinsicArgs = 1 << 1,

    /// <summary>Pin all args of any call.* RuntimeIntrinsic (FlowEquivalence, NestedLoopHeaderMerging, RCAF, LocalCopyCoalescing).</summary>
    PinAllCallIntrinsicArgs = 1 << 2,

    /// <summary>Pin ManagedValue/ManagedByRef args of pure load.*/ptr.* intrinsics (LocalWebSplitting/LocalCopyCoalescing).</summary>
    PinValueArgsInReadOnlyIntrinsics = 1 << 3,

    /// <summary>Pin Unknown-typed args of non-pure non-call.* intrinsics.</summary>
    PinUnknownArgsInOpaqueIntrinsics = 1 << 4,

    /// <summary>Pin mutating Unary (++/--) targets.</summary>
    PinMutatingUnaryTargets = 1 << 5,

    /// <summary>Pin Assign.Target Field/ArrayElement in-place receivers.</summary>
    PinInPlaceAssignTargets = 1 << 6,

    ForStructuringAliasPinning =
        PinAllCallIntrinsicArgs | PinUnknownArgsInOpaqueIntrinsics | PinMutatingUnaryTargets | PinInPlaceAssignTargets,

    ForLocalWebSplitting =
        PinValueArgsInReadOnlyIntrinsics | PinUnknownArgsInOpaqueIntrinsics | PinMutatingUnaryTargets | PinInPlaceAssignTargets,

    ForLocalCopyCoalescing =
        PinAllCallIntrinsicArgs | PinValueArgsInReadOnlyIntrinsics | PinUnknownArgsInOpaqueIntrinsics | PinMutatingUnaryTargets | PinInPlaceAssignTargets,

    ForFlowAliasing =
        PinAllCallIntrinsicArgs | PinUnknownArgsInOpaqueIntrinsics,

    ForNestedLoopPinning =
        PinDereferencePointers | PinAllStoreIntrinsicArgs | PinAllCallIntrinsicArgs | PinUnknownArgsInOpaqueIntrinsics | PinMutatingUnaryTargets | PinInPlaceAssignTargets,

    ForConstantAssignPinning =
        PinDereferencePointers | PinAllCallIntrinsicArgs | PinUnknownArgsInOpaqueIntrinsics | PinMutatingUnaryTargets,
}

/// <summary>
/// 跨 Structuring 各趟统一的整 IR 别名 / 固定 / 改写分析内核：
/// 覆盖全部 9 种 <see cref="SemanticStatement"/> 与 17 种 <see cref="SemanticExpression"/>。
/// </summary>
internal static class SemanticAliasing
{
    public const HelperEffect MutatingHelperEffects =
        HelperEffect.WritesMemory
        | HelperEffect.Allocates
        | HelperEffect.InitializesRuntime
        | HelperEffect.DispatchesCall
        | HelperEffect.InvokesManagedCode
        | HelperEffect.NoReturn;

    public static bool IsMutatingUnary(SemanticExpression.Unary unary) =>
        IsMutatingUnaryOperator(unary.Operator);

    public static bool IsMutatingUnaryOperator(string op) =>
        op is "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec";

    public static bool IsAddressTakenUnary(SemanticExpression.Unary unary) =>
        IsAddressUnaryOperator(unary.Operator);

    public static bool IsAddressUnaryOperator(string op) =>
        op.Contains("addr", StringComparison.OrdinalIgnoreCase)
        || op is "&" or "ref" or "out" or "byref";

    public static bool IsCallIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);

    public static bool IsNonByRefSemanticHelperOperation(RuntimeOperation op) =>
        op is RuntimeOperation.ArrayNew
            or RuntimeOperation.ObjectNew
            or RuntimeOperation.Box
            or RuntimeOperation.Unbox
            or RuntimeOperation.IsInst
            or RuntimeOperation.IsInstRuntime
            or RuntimeOperation.CastClass
            or RuntimeOperation.IsAssignableFrom
            or RuntimeOperation.ClassInit
            or RuntimeOperation.TypeInit
            or RuntimeOperation.MetadataInit
            or RuntimeOperation.Rgctx
            or RuntimeOperation.FieldData
            or RuntimeOperation.ExceptionNew
            or RuntimeOperation.Throw
            or RuntimeOperation.GetExecutingAssembly
            or RuntimeOperation.ThreadStaticData
            or RuntimeOperation.Virtual
            or RuntimeOperation.Interface
            or RuntimeOperation.Delegate
            or RuntimeOperation.DelegateBeginInvoke
            or RuntimeOperation.DelegateEndInvoke
            or RuntimeOperation.ReadMemoryBarrier
            or RuntimeOperation.MemoryBarrier
            or RuntimeOperation.NullCheck
            or RuntimeOperation.ArrayStoreCheck
            or RuntimeOperation.ArrayElementLoad;

    public static bool IsNonMutatingPureIntrinsic(string name) =>
        name.StartsWith("load.", StringComparison.Ordinal)
        || name.StartsWith("truncateload.", StringComparison.Ordinal)
        || name.StartsWith("ptr.", StringComparison.Ordinal)
        || name.StartsWith("condition.", StringComparison.Ordinal)
        || name.StartsWith("insert.", StringComparison.Ordinal)
        || name.StartsWith("metadata.", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal)
        || name == "typeof"
        || name.StartsWith("abi.", StringComparison.Ordinal)
        || name.StartsWith("ssa.", StringComparison.Ordinal)
        || name.StartsWith("flow.catch.", StringComparison.Ordinal)
        || name is "Default"
            or "default"
            or "cselect"
            or "const.lookup"
            or "sizeof"
            or "Uninitialized"
            or "int_convert"
            or "uint_convert"
            or "float_convert"
            or "bit_cast"
            or "cast"
            or "to.pointer"
            or "from.pointer"
            or "ToPointer"
            or "FromPointer"
            or "runtime.methodinfo"
            or "runtime.shared_return"
            or "runtime.structure_return"
            or "il2cpp.virtual"
            or "il2cpp.interface"
            or "frame.reloaded_pointer"
            or "ReadGlobal"
            or "stack.argument"
            or "analyst.read"
            or "flow.foreach"
            or "flow.try"
            or StructuredCxxPersonality.CaughtExceptionName
            or StructuredCxxPersonality.CaughtWrapperName
        || SemanticValueStability.IsRegisterOnlyArm64Intrinsic(name);

    public static bool IsPureIntrinsicForAliasing(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Operation is { } op
            ? (HelperOperationMap.DefaultEffects(op) & MutatingHelperEffects) == 0
            : IsNonMutatingPureIntrinsic(intrinsic.Name);

    public static SemanticExpression? UnwrapAddressRoot(SemanticExpression? expr)
    {
        var cur = expr;
        while (true)
        {
            switch (cur)
            {
                case SemanticExpression.Dereference { Pointer: SemanticExpression.AddressOf { Target: var inner } }:
                    cur = inner;
                    continue;
                case SemanticExpression.AddressOf { Target: var target }:
                    cur = target;
                    continue;
                case SemanticExpression.Unary unary when IsAddressTakenUnary(unary):
                    cur = unary.Operand;
                    continue;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    if (receiver.Type is TypeConstraint.ManagedReference)
                    {
                        return null;
                    }

                    cur = receiver;
                    continue;
                case SemanticExpression.ArrayElement { Array: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } array }:
                    cur = array;
                    continue;
                case SemanticExpression.ArrayElement:
                    return null;
                case SemanticExpression.Local or SemanticExpression.Parameter:
                    return cur;
                default:
                    return null;
            }
        }
    }

    public static SemanticExpression? UnwrapInPlaceRoot(SemanticExpression? expr)
    {
        var root = UnwrapAddressRoot(expr);
        return root is SemanticExpression.Local { Type: not TypeConstraint.ManagedReference }
            or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedReference }
            ? root
            : null;
    }

    public static bool IsCallArgumentByRef(
        SemanticExpression arg,
        int index,
        ImmutableArray<TypeConstraint> parameterTypes)
    {
        var known = !parameterTypes.IsDefaultOrEmpty
            && index < parameterTypes.Length
            && parameterTypes[index] is not TypeConstraint.Unknown;
        return known
            ? parameterTypes[index] is TypeConstraint.ManagedByRef
            : arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown;
    }

    public static void CollectAliased(
        IEnumerable<SemanticStatement> statements,
        AliasPinOptions options,
        HashSet<int> locals,
        HashSet<int> parameters,
        bool excludeLambdaOwnParams = true)
    {
        foreach (var statement in statements)
        {
            ScanStatement(statement, options, locals, parameters, excludeLambdaOwnParams);
        }
    }

    public static void CollectAliased(
        StructuredStatement root,
        AliasPinOptions options,
        HashSet<int> locals,
        HashSet<int> parameters,
        bool excludeLambdaOwnParams = true)
    {
        ArgumentNullException.ThrowIfNull(root);
        foreach (var statement in StructuredExpressionWalk.Semantics(root))
        {
            ScanStatement(statement, options, locals, parameters, excludeLambdaOwnParams);
        }

        var pending = new Stack<StructuredStatement>();
        pending.Push(root);
        while (pending.Count > 0)
        {
            switch (pending.Pop())
            {
                case StructuredStatement.Block block:
                    for (var i = block.Statements.Length - 1; i >= 0; i--)
                    {
                        pending.Push(block.Statements[i]);
                    }

                    break;

                case StructuredStatement.If branch:
                    ScanExpression(branch.Condition, options, locals, parameters, excludeLambdaOwnParams);
                    if (branch.Else is { } otherwise)
                    {
                        pending.Push(otherwise);
                    }

                    pending.Push(branch.Then);
                    break;

                case StructuredStatement.While loop:
                    ScanExpression(loop.Condition, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(loop.Body);
                    break;

                case StructuredStatement.DoWhile loop:
                    ScanExpression(loop.Condition, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(loop.Body);
                    break;

                case StructuredStatement.For loop:
                    ScanExpression(loop.Condition, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(loop.Body);
                    break;

                case StructuredStatement.ForEach loop:
                    ScanExpression(loop.Item, options, locals, parameters, excludeLambdaOwnParams);
                    ScanExpression(loop.Collection, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(loop.Body);
                    break;

                case StructuredStatement.Using scope:
                    ScanExpression(scope.Resource, options, locals, parameters, excludeLambdaOwnParams);
                    ScanExpression(scope.Initializer, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(scope.Body);
                    break;

                case StructuredStatement.GotoCase gotoCase:
                    ScanExpression(gotoCase.CaseValue, options, locals, parameters, excludeLambdaOwnParams);
                    break;

                case StructuredStatement.Switch selection:
                    ScanExpression(selection.Selector, options, locals, parameters, excludeLambdaOwnParams);
                    pending.Push(selection.Default);
                    for (var i = selection.Cases.Length - 1; i >= 0; i--)
                    {
                        var item = selection.Cases[i];
                        foreach (var match in item.Matches)
                        {
                            ScanExpression(match, options, locals, parameters, excludeLambdaOwnParams);
                        }

                        pending.Push(item.Body);
                    }

                    break;

                case StructuredStatement.Try guarded:
                    ScanExpression(guarded.Exception, options, locals, parameters, excludeLambdaOwnParams);
                    if (guarded.EffectiveFinally is { } fin)
                    {
                        pending.Push(fin);
                    }

                    foreach (var clause in guarded.AllCatches())
                    {
                        ScanExpression(clause.Exception, options, locals, parameters, excludeLambdaOwnParams);
                        ScanExpression(clause.Filter, options, locals, parameters, excludeLambdaOwnParams);
                        pending.Push(clause.Body);
                    }

                    pending.Push(guarded.Body);
                    break;
            }
        }
    }

    public static void ScanStatement(
        SemanticStatement statement,
        AliasPinOptions options,
        HashSet<int> locals,
        HashSet<int> parameters,
        bool excludeLambdaOwnParams = true)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (options.HasFlag(AliasPinOptions.PinInPlaceAssignTargets))
                {
                    if (assign.Target is SemanticExpression.Field { IsStatic: false })
                    {
                        PinInPlaceRoot(assign.Target, locals, parameters);
                    }
                    else if (assign.Target is SemanticExpression.ArrayElement { Array: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } array })
                    {
                        PinInPlaceRoot(array, locals, parameters);
                    }
                }

                ScanExpression(assign.Target, options, locals, parameters, excludeLambdaOwnParams);
                ScanExpression(assign.Value, options, locals, parameters, excludeLambdaOwnParams);
                break;

            case SemanticStatement.StoreIntrinsic store:
                if (options.HasFlag(AliasPinOptions.PinAllStoreIntrinsicArgs))
                {
                    foreach (var arg in store.Arguments)
                    {
                        PinAllIn(arg, locals, parameters);
                    }
                }
                else if (store.KnownAddressStart is { } addrStart)
                {
                    for (var i = addrStart; i < store.Arguments.Length; i++)
                    {
                        PinAddressRoot(store.Arguments[i], locals, parameters);
                    }
                }
                else
                {
                    foreach (var arg in store.Arguments)
                    {
                        if (arg.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Unknown)
                        {
                            PinAddressRoot(arg, locals, parameters);
                        }
                    }
                }

                foreach (var arg in store.Arguments)
                {
                    ScanExpression(arg, options, locals, parameters, excludeLambdaOwnParams);
                }

                break;

            default:
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    ScanExpression(root, options, locals, parameters, excludeLambdaOwnParams);
                }

                break;
        }
    }

    public static void ScanExpression(
        SemanticExpression? expression,
        AliasPinOptions options,
        HashSet<int> locals,
        HashSet<int> parameters,
        bool excludeLambdaOwnParams = true)
    {
        if (expression is null)
        {
            return;
        }

        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var node = stack.Pop();
            if (node is SemanticExpression.Lambda lambda)
            {
                ScanLambda(lambda, locals, parameters, excludeLambdaOwnParams, outerOwnParams: null);
                continue;
            }

            switch (node)
            {
                case SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } byRefLocal:
                    locals.Add(byRefLocal.Id);
                    break;

                case SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } byRefParam:
                    parameters.Add(byRefParam.Index);
                    break;

                case SemanticExpression.AddressOf address:
                    if (address.Target is SemanticExpression.Field
                        or SemanticExpression.Local
                        or SemanticExpression.Parameter
                        or SemanticExpression.ArrayElement
                        or SemanticExpression.Dereference)
                    {
                        PinAddressRoot(address.Target, locals, parameters);
                    }
                    else
                    {
                        PinAllIn(address.Target, locals, parameters);
                    }

                    break;

                case SemanticExpression.Dereference deref:
                    if (options.HasFlag(AliasPinOptions.PinDereferencePointers))
                    {
                        PinAllIn(deref.Pointer, locals, parameters);
                    }

                    break;

                case SemanticExpression.Unary unary
                    when IsAddressTakenUnary(unary)
                         || (options.HasFlag(AliasPinOptions.PinMutatingUnaryTargets) && IsMutatingUnary(unary)):
                    if (unary.Operand is SemanticExpression.Field
                        or SemanticExpression.Local
                        or SemanticExpression.Parameter
                        or SemanticExpression.ArrayElement
                        or SemanticExpression.Dereference)
                    {
                        PinAddressRoot(unary.Operand, locals, parameters);
                    }
                    else
                    {
                        PinAllIn(unary.Operand, locals, parameters);
                    }

                    break;

                case SemanticExpression.Call call:
                    if (call.StructureReturn is { } callSret)
                    {
                        PinAddressRoot(callSret, locals, parameters);
                    }

                    if (call.Receiver is { } receiver && call.InlinedAccessor != InlinedAccessorKind.Getter)
                    {
                        PinInPlaceRoot(receiver, locals, parameters);
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (IsCallArgumentByRef(call.Arguments[i], i, call.ParameterTypes))
                        {
                            PinAddressRoot(call.Arguments[i], locals, parameters);
                        }
                    }

                    break;

                case SemanticExpression.NewObject created:
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        if (IsCallArgumentByRef(created.Arguments[i], i, created.ParameterTypes))
                        {
                            PinAddressRoot(created.Arguments[i], locals, parameters);
                        }
                    }

                    break;

                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (intrinsic.StructureReturn is { } intrinsicSret)
                    {
                        PinAddressRoot(intrinsicSret, locals, parameters);
                    }

                    if (IsCallIntrinsic(intrinsic))
                    {
                        if (options.HasFlag(AliasPinOptions.PinAllCallIntrinsicArgs))
                        {
                            foreach (var arg in intrinsic.Arguments)
                            {
                                PinAddressRoot(arg, locals, parameters);
                            }
                        }
                        else if (intrinsic.Operation is { } helperOp && IsNonByRefSemanticHelperOperation(helperOp))
                        {
                            foreach (var arg in intrinsic.Arguments)
                            {
                                if (arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                                {
                                    PinAddressRoot(arg, locals, parameters);
                                }
                            }
                        }
                        else if (intrinsic.Name == "call.indirect")
                        {
                            foreach (var arg in intrinsic.Arguments)
                            {
                                if (arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                                {
                                    PinAddressRoot(arg, locals, parameters);
                                }
                            }
                        }
                        else
                        {
                            foreach (var arg in intrinsic.Arguments)
                            {
                                PinAddressRoot(arg, locals, parameters);
                            }
                        }
                    }
                    else if (intrinsic.Name == "address_of"
                             || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal))
                    {
                        foreach (var arg in intrinsic.Arguments)
                        {
                            PinAddressRoot(arg, locals, parameters);
                        }
                    }
                    else if (intrinsic.Name.StartsWith("store.", StringComparison.Ordinal))
                    {
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (arg.Type is TypeConstraint.ManagedValue
                                or TypeConstraint.ManagedByRef
                                or TypeConstraint.NativePointer
                                or TypeConstraint.Unknown)
                            {
                                PinAddressRoot(arg, locals, parameters);
                            }
                        }
                    }
                    else if (!IsPureIntrinsicForAliasing(intrinsic))
                    {
                        var pinUnknown = options.HasFlag(AliasPinOptions.PinUnknownArgsInOpaqueIntrinsics);
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                                || (pinUnknown && arg.Type is TypeConstraint.Unknown))
                            {
                                PinAddressRoot(arg, locals, parameters);
                            }
                        }
                    }
                    else if (options.HasFlag(AliasPinOptions.PinValueArgsInReadOnlyIntrinsics))
                    {
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                            {
                                PinAddressRoot(arg, locals, parameters);
                            }
                        }
                    }

                    break;
            }

            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(node));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }
    }

    private static void ScanLambda(
        SemanticExpression.Lambda lambda,
        HashSet<int> locals,
        HashSet<int> parameters,
        bool excludeLambdaOwnParams,
        HashSet<int>? outerOwnParams)
    {
        HashSet<int>? ownParams = null;
        if (excludeLambdaOwnParams)
        {
            ownParams = outerOwnParams is null ? new HashSet<int>() : new HashSet<int>(outerOwnParams);
            foreach (var p in lambda.Parameters)
            {
                ownParams.Add(p.Index);
            }
        }
        else
        {
            foreach (var p in lambda.Parameters)
            {
                parameters.Add(p.Index);
            }
        }

        void HandleNode(SemanticExpression inner)
        {
            switch (inner)
            {
                case SemanticExpression.Local local:
                    locals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter param
                    when !excludeLambdaOwnParams || !ownParams!.Contains(param.Index):
                    parameters.Add(param.Index);
                    break;
                case SemanticExpression.Lambda nested:
                    ScanLambda(nested, locals, parameters, excludeLambdaOwnParams, ownParams);
                    break;
            }
        }

        foreach (var stmt in lambda.BodyStatements)
        {
            foreach (var inner in SemanticExpressionWalk.Evaluated(stmt))
            {
                HandleNode(inner);
            }
        }

        if (lambda.StructuredBody is { } structured)
        {
            foreach (var inner in StructuredExpressionWalk.DirectRoots(structured).SelectMany(SemanticExpressionWalk.Evaluated))
            {
                HandleNode(inner);
            }
        }
    }

    public static void PinAddressRoot(SemanticExpression expr, HashSet<int> locals, HashSet<int> parameters)
    {
        switch (UnwrapAddressRoot(expr))
        {
            case SemanticExpression.Local local:
                locals.Add(local.Id);
                break;
            case SemanticExpression.Parameter param:
                parameters.Add(param.Index);
                break;
        }
    }

    public static void PinInPlaceRoot(SemanticExpression expr, HashSet<int> locals, HashSet<int> parameters)
    {
        switch (UnwrapInPlaceRoot(expr))
        {
            case SemanticExpression.Local local:
                locals.Add(local.Id);
                break;
            case SemanticExpression.Parameter param:
                parameters.Add(param.Index);
                break;
        }
    }

    public static void PinAllIn(SemanticExpression expr, HashSet<int> locals, HashSet<int> parameters)
    {
        foreach (var node in SemanticExpressionWalk.All(expr))
        {
            switch (node)
            {
                case SemanticExpression.Local local:
                    locals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter param:
                    parameters.Add(param.Index);
                    break;
            }
        }
    }
}

/// <summary>
/// 一条语句会不会改写某个局部的值。整体赋值之外还有：
/// <list type="bullet">
/// <item>值类型局部的字段写：<c>t.m00 = x</c> 改的就是 t 这颗值（引用类型局部的字段写改的是对象，不算）；</item>
/// <item>以它为地址的存储；</item>
/// <item>作为实参交给调用：形参是 ref / out / in（按地址传）；形参类型不知道时，值类型局部保守按会写算。</item>
/// </list>
/// 拷贝 <c>t = s</c> 只能在 t、s 都没被这样改写之前把 t 换成 s。
/// </summary>
internal static class StructuredLocalWrites
{
    public readonly record struct WriteAnalysis(
        HashSet<int> Locals,
        HashSet<int> Parameters,
        bool Anything,
        bool TouchesMemory);

    public static WriteAnalysis AnalyzeWrites(IEnumerable<SemanticExpression> roots, SemanticStatement? statement)
    {
        var locals = new HashSet<int>();
        var parameters = new HashSet<int>();
        var anything = false;
        var touchesMemory = false;

        if (statement is SemanticStatement.StoreIntrinsic store)
        {
            anything = true;
            touchesMemory = true;
            var isWriteback = store.Name.Contains("writeback", StringComparison.Ordinal);
            var addrStart = store.KnownAddressStart ?? Math.Clamp(store.ValueCount, 0, store.Arguments.Length);
            for (var i = addrStart; i < store.Arguments.Length; i++)
            {
                var arg = store.Arguments[i];
                if (isWriteback
                    || arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                    || arg is SemanticExpression.AddressOf
                    || (arg is SemanticExpression.Unary u && SemanticAliasing.IsAddressTakenUnary(u)))
                {
                    RecordTargetRoot(arg, locals, parameters);
                }
            }
        }
        else if (statement is SemanticStatement.MemoryFence)
        {
            touchesMemory = true;
        }
        else if (statement is SemanticStatement.Assign assign)
        {
            RecordTargetRoot(assign.Target, locals, parameters);
            if (assign.Target is not (SemanticExpression.Local or SemanticExpression.Parameter)
                || assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                || assign.Target is SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
            {
                touchesMemory = true;
            }
        }

        foreach (var root in roots)
        {
            foreach (var node in SemanticExpressionWalk.Evaluated(root))
            {
                switch (node)
                {
                    case SemanticExpression.Unknown:
                        anything = true;
                        touchesMemory = true;
                        break;

                    case SemanticExpression.Call call:
                        if (call.InlinedAccessor != InlinedAccessorKind.Getter)
                        {
                            touchesMemory = true;
                        }

                        if (call.StructureReturn is { } callSret)
                        {
                            RecordTargetRoot(callSret, locals, parameters);
                            touchesMemory = true;
                        }

                        if (call.Receiver is { } receiver
                            && call.InlinedAccessor != InlinedAccessorKind.Getter
                            && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                            && (receiver.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown
                                || receiver is SemanticExpression.AddressOf
                                || (receiver is SemanticExpression.Unary recvUnary && SemanticAliasing.IsAddressTakenUnary(recvUnary))))
                        {
                            RecordTargetRoot(receiver, locals, parameters);
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            if (SemanticAliasing.IsCallArgumentByRef(call.Arguments[i], i, call.ParameterTypes))
                            {
                                RecordTargetRoot(call.Arguments[i], locals, parameters);
                            }
                        }

                        break;

                    case SemanticExpression.NewObject created:
                        touchesMemory = true;
                        for (var i = 0; i < created.Arguments.Length; i++)
                        {
                            if (SemanticAliasing.IsCallArgumentByRef(created.Arguments[i], i, created.ParameterTypes))
                            {
                                RecordTargetRoot(created.Arguments[i], locals, parameters);
                            }
                        }

                        break;

                    case SemanticExpression.NewArray
                        or SemanticExpression.StackAlloc
                        or SemanticExpression.Await:
                        touchesMemory = true;
                        break;

                    case SemanticExpression.Unary unary when SemanticAliasing.IsMutatingUnary(unary):
                        touchesMemory = true;
                        RecordTargetRoot(unary.Operand, locals, parameters);
                        break;

                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (intrinsic.StructureReturn is { } intrinsicSret)
                        {
                            RecordTargetRoot(intrinsicSret, locals, parameters);
                            touchesMemory = true;
                        }

                        var intrinsicMutates = !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic);
                        if (intrinsicMutates)
                        {
                            touchesMemory = true;
                        }

                        var writesArgs = SemanticAliasing.IsCallIntrinsic(intrinsic)
                            || intrinsic.Name == "address_of"
                            || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                            || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal)
                            || intrinsicMutates;
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (writesArgs || arg.Type is TypeConstraint.ManagedByRef)
                            {
                                RecordTargetRoot(arg, locals, parameters);
                            }
                        }

                        break;
                }
            }
        }

        return new WriteAnalysis(locals, parameters, anything, touchesMemory);
    }

    public static (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) MutatedVariablesOf(SemanticStatement statement)
    {
        var analysis = AnalyzeWrites(SemanticExpressionWalk.Roots(statement), statement);
        return (analysis.Locals, analysis.Parameters, analysis.Anything);
    }

    public static bool TouchesMemory(SemanticStatement statement) =>
        AnalyzeWrites(SemanticExpressionWalk.Roots(statement), statement).TouchesMemory;

    public static bool MutatesVariableInExpression(SemanticStatement statement, HashSet<int> locals, HashSet<int> parameters)
    {
        var analysis = AnalyzeWrites(SemanticExpressionWalk.Roots(statement), statement);
        return analysis.Anything
            || analysis.Locals.Overlaps(locals)
            || analysis.Parameters.Overlaps(parameters);
    }

    public static void RecordTargetRoot(SemanticExpression expression, HashSet<int> locals, HashSet<int> parameters)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                locals.Add(local.Id);
                break;
            case SemanticExpression.Parameter parameter:
                parameters.Add(parameter.Index);
                break;
            case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                if (receiver.Type is TypeConstraint.ManagedReference)
                {
                    return;
                }

                RecordTargetRoot(receiver, locals, parameters);
                break;
            case SemanticExpression.AddressOf { Target: var target }:
                RecordTargetRoot(target, locals, parameters);
                break;
            case SemanticExpression.Dereference { Pointer: var pointer }:
                RecordTargetRoot(pointer, locals, parameters);
                break;
            case SemanticExpression.ArrayElement { Array: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } array }:
                RecordTargetRoot(array, locals, parameters);
                break;
            case SemanticExpression.Unary unary when SemanticAliasing.IsAddressTakenUnary(unary):
                RecordTargetRoot(unary.Operand, locals, parameters);
                break;
        }
    }

    public static bool Writes(StructuredStatement statement, int id) => Writes(statement, LocalNumbered(id));

    /// <summary>同上，对 <paramref name="same"/> 认出的那一个局部或按值形参。</summary>
    public static bool Writes(StructuredStatement statement, Func<SemanticExpression, bool> same) => statement switch
    {
        StructuredStatement.Semantic semantic => Writes(semantic.Statement, same),
        StructuredStatement.Block block => block.Statements.Any(item => Writes(item, same)),
        StructuredStatement.If conditional =>
            Passes(conditional.Condition, same)
            || Writes(conditional.Then, same)
            || conditional.Else is { } otherwise && Writes(otherwise, same),
        StructuredStatement.While loop => Passes(loop.Condition, same) || Writes(loop.Body, same),
        StructuredStatement.DoWhile loop => Passes(loop.Condition, same) || Writes(loop.Body, same),
        StructuredStatement.For loop =>
            Writes(loop.Initializer, same)
            || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => Writes(e, same)))
            || Passes(loop.Condition, same)
            || Writes(loop.Iterator, same)
            || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => Writes(e, same)))
            || Writes(loop.Body, same),
        StructuredStatement.ForEach loop => loop.Item is { } item && same(item) || Passes(loop.Collection, same) || Writes(loop.Body, same),
        StructuredStatement.Using scope => same(scope.Resource) || Passes(scope.Initializer, same) || Writes(scope.Body, same),
        StructuredStatement.GotoCase { CaseValue: { } caseValue } => Passes(caseValue, same),
        StructuredStatement.Switch selection =>
            Passes(selection.Selector, same)
            || selection.Cases.Any(item => item.Matches.Any(match => Passes(match, same)) || Writes(item.Body, same))
            || Writes(selection.Default, same),
        StructuredStatement.Try guarded =>
            guarded.Exception is { } caught && same(caught)
            || Writes(guarded.Body, same)
            || Writes(guarded.Handler, same)
            || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                (c.Exception is { } ce && same(ce))
                || (c.Filter is { } cf && Passes(cf, same))
                || Writes(c.Body, same)))
            || (guarded.Finally is { } fin && Writes(fin, same)),
        _ => false
    };

    public static bool Writes(SemanticStatement statement, int id) => Writes(statement, LocalNumbered(id));

    public static bool Writes(SemanticExpression expression, int id) => Passes(expression, LocalNumbered(id));

    /// <summary>同上，对 <paramref name="same"/> 认出的那一个局部或按值形参。</summary>
    public static bool Writes(SemanticStatement statement, Func<SemanticExpression, bool> same) => statement switch
    {
        SemanticStatement.Assign assign => Rooted(assign.Target, same) || Passes(assign.Target, same) || Passes(assign.Value, same),
        SemanticStatement.StoreIntrinsic store => StoreWrites(store, same),
        _ => SemanticExpressionWalk.All(statement).Any(expression => MutatesOrPassesByAddress(expression, same))
    };

    private static bool StoreWrites(SemanticStatement.StoreIntrinsic store, Func<SemanticExpression, bool> same)
    {
        if (store.Arguments.Any(argument => Passes(argument, same)))
        {
            return true;
        }

        var isWriteback = store.Name.Contains("writeback", StringComparison.Ordinal);
        var addrStart = store.KnownAddressStart ?? Math.Clamp(store.ValueCount, 0, store.Arguments.Length);
        for (var i = addrStart; i < store.Arguments.Length; i++)
        {
            var arg = store.Arguments[i];
            if ((isWriteback
                    || arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                    || arg is SemanticExpression.AddressOf
                    || (arg is SemanticExpression.Unary u && SemanticAliasing.IsAddressTakenUnary(u)))
                && Rooted(arg, same))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>写到这个位置就是改写局部 <paramref name="id"/>：局部本身，或值类型局部里的字段（逐层）。</summary>
    public static bool IsRootedAt(SemanticExpression target, int id) => Rooted(target, LocalNumbered(id));

    private static Func<SemanticExpression, bool> LocalNumbered(int id) =>
        expression => expression is SemanticExpression.Local local && local.Id == id;

    /// <summary>
    /// 表达式所在的栈上值类型：按值存放的值类型局部 / 形参本身，或逐层值类型字段读的那个局部 / 形参（<c>forward.y</c> → forward）。
    /// <c>this</c> 不算——值类型方法里它是调用方存储的地址。不是这样的读时为 null。
    /// </summary>
    public static SemanticExpression? StackRoot(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
            or SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue }
            ? current
            : null;
    }

    /// <summary>
    /// 与 <see cref="StackRoot"/> 类似，但不要求根或接收者具有 <see cref="TypeConstraint.ManagedValue"/>：
    /// 沿字段接收者链（含 <see cref="TypeConstraint.ManagedByRef"/> 或 <see cref="TypeConstraint.Unknown"/>）向上返回根局部（或 null）。
    /// </summary>
    public static SemanticExpression.Local? AnyLocalRoot(SemanticExpression? expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            current = receiver;
        }

        return current as SemanticExpression.Local;
    }

    /// <summary>
    /// 语句把栈上值类型 <paramref name="root"/>（<see cref="StackRoot"/>，或它里面的字段）按地址交出去、被调方借此可能改写它：
    /// 当实例方法的接收者（属性取值与按 .NET 约定不改 this 的方法除外）、按 ref / out / in 传（形参类型不知道时整颗值类型实参保守按会写算）、
    /// 交给未建模的内建或存储。整颗赋值、字段写不在这里（<see cref="Writes(SemanticStatement, int)"/>）。
    /// </summary>
    public static bool HandsOut(SemanticStatement statement, SemanticExpression root)
    {
        bool Same(SemanticExpression? found) =>
            found is SemanticExpression.Local local && root is SemanticExpression.Local rootLocal && local.Id == rootLocal.Id
            || found is SemanticExpression.Parameter parameter && root is SemanticExpression.Parameter rootParameter
                && parameter.Index == rootParameter.Index;

        bool Within(SemanticExpression? expression) => expression is not null && Same(StackRoot(expression));

        bool ByAddress(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameters) =>
            !arguments.IsDefaultOrEmpty
            && arguments.Select((argument, slot) => (argument, slot)).Any(item => Within(item.argument)
                && SemanticAliasing.IsCallArgumentByRef(item.argument, item.slot, parameters));

        bool Mentions(SemanticExpression expression) => SemanticExpressionWalk.All(expression).Any(Same);

        return statement is SemanticStatement.StoreIntrinsic store && store.Arguments.Any(Mentions)
            || SemanticExpressionWalk.All(statement).Any(node => node switch
            {
                SemanticExpression.Call call =>
                    Within(call.StructureReturn)
                    || (Within(call.Receiver) && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call))
                    || ByAddress(call.Arguments, call.ParameterTypes),
                SemanticExpression.NewObject created => ByAddress(created.Arguments, created.ParameterTypes),
                SemanticExpression.AddressOf address => Within(address.Target),
                SemanticExpression.Unary unary
                    when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary) =>
                    Within(unary.Operand),
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    Within(intrinsic.StructureReturn)
                    || ((SemanticAliasing.IsCallIntrinsic(intrinsic) || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
                        && intrinsic.Arguments.Any(Mentions)),
                _ => false
            });
    }

    private static bool Rooted(SemanticExpression target, Func<SemanticExpression, bool> same) => target switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => same(target),
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown } receiver } => Rooted(receiver, same),
        SemanticExpression.ArrayElement { Array: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } array } => Rooted(array, same),
        SemanticExpression.Dereference { Pointer: SemanticExpression.AddressOf { Target: var inner } } => Rooted(inner, same),
        SemanticExpression.Dereference { Pointer: SemanticExpression.Unary pointerUnary }
            when SemanticAliasing.IsAddressTakenUnary(pointerUnary) => Rooted(pointerUnary.Operand, same),
        SemanticExpression.Unary { Operator: "*" or "deref", Operand: SemanticExpression.AddressOf { Target: var inner } } => Rooted(inner, same),
        SemanticExpression.Unary { Operator: "*" or "deref", Operand: SemanticExpression.Unary innerUnary }
            when SemanticAliasing.IsAddressTakenUnary(innerUnary) => Rooted(innerUnary.Operand, same),
        _ => false
    };

    private static bool Passes(SemanticExpression expression, Func<SemanticExpression, bool> same) =>
        SemanticExpressionWalk.All(expression).Any(item => MutatesOrPassesByAddress(item, same));

    /// <summary>
    /// 表达式直接改写或按地址交出目标变量：
    /// 涵盖 <c>++</c>/<c>--</c>、取址 <c>&amp;x</c>/<c>&amp;s.f</c>、值类型变异实例调用 <c>s.Mutate()</c>、
    /// 调用/构造的 <c>ref</c>/<c>out</c> 实参（含 <c>ref s.f</c>）、<c>StructureReturn</c>、以及闭包体内部对捕获变量的写入。
    /// </summary>
    private static bool MutatesOrPassesByAddress(SemanticExpression expression, Func<SemanticExpression, bool> same)
    {
        switch (expression)
        {
            case SemanticExpression.Unary unary
                when (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary))
                    && Rooted(unary.Operand, same):
                return true;
            case SemanticExpression.AddressOf { Target: var target } when Rooted(target, same):
                return true;
            case SemanticExpression.Lambda lambda when lambda.StructuredBody is { } structured
                ? Writes(structured, same)
                : lambda.BodyStatements.Any(stmt => Writes(stmt, same)):
                return true;
            case SemanticExpression.Call { StructureReturn: { } callSret } when Rooted(callSret, same):
                return true;
            case SemanticExpression.RuntimeIntrinsic { StructureReturn: { } intrinsicSret } when Rooted(intrinsicSret, same):
                return true;
            case SemanticExpression.Call { Receiver: { } receiver } call
                when receiver.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown
                    && Rooted(receiver, same)
                    && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call):
                return true;
        }

        return PassedByAddress(expression, same);
    }

    /// <summary>调用把那个局部 / 形参（或其值类型子字段）交出去且可能写它：形参是 ref/out，或它是值类型/byref/未知（按地址传）。</summary>
    private static bool PassedByAddress(SemanticExpression expression, Func<SemanticExpression, bool> same)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            if (intrinsic.Arguments.IsDefaultOrEmpty)
            {
                return false;
            }

            if (intrinsic.Name == "address_of"
                || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal))
            {
                return intrinsic.Arguments.Any(arg => Rooted(arg, same));
            }

            // 注意：按值传入 RuntimeIntrinsic（如 call.__cxa_throw(ex, 0, 0)）的引用类型局部不是按地址传参，不改写该局部。
            if (SemanticAliasing.IsCallIntrinsic(intrinsic))
            {
                return intrinsic.Arguments.Any(arg =>
                    Rooted(arg, same) && arg.Type is not TypeConstraint.ManagedReference);
            }

            if (SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
            {
                return intrinsic.Arguments.Any(arg =>
                    Rooted(arg, same) && arg.Type is TypeConstraint.ManagedByRef);
            }

            return intrinsic.Arguments.Any(arg =>
                Rooted(arg, same)
                && arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown);
        }

        var (arguments, parameters) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            _ => (default, default)
        };
        if (arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        for (var index = 0; index < arguments.Length; index++)
        {
            if (Rooted(arguments[index], same)
                && SemanticAliasing.IsCallArgumentByRef(arguments[index], index, parameters))
            {
                return true;
            }
        }

        return false;
    }
}
