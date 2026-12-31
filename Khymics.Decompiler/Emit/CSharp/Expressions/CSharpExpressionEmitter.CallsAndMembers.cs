using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpExpressionEmitter
{

    private ExpressionSyntax EmitCall(SemanticExpression.Call call)
    {
        call = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call);
        if (call.Receiver is { } rawReceiver)
        {
            var peeledReceiver = UnwrapTypedPointerReceiver(rawReceiver);
            if (!ReferenceEquals(peeledReceiver, rawReceiver))
            {
                call = call with { Receiver = peeledReceiver };
            }
        }

        if (StructuredCxxPersonality.IsBeginCatch(call)
            || StructuredCxxPersonality.IsCaughtWrapper(call)
            || StructuredCxxPersonality.IsCaughtException(call))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        if (TrySplitIncompatibleSelectReceiverCall(call, out var selectCond, out var trueArmCall, out var falseArmCall))
        {
            var condSyntax = Coerced(selectCond, new TypeConstraint.Integer(1, Signedness.Unsigned, selectCond.Evidence));
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.ConditionalExpression(
                    Parenthesized(condSyntax),
                    EmitCall(trueArmCall),
                    EmitCall(falseArmCall)));
        }

        TypeKey? explicitInterface = null;
        if (call.Dispatch is CallDispatch.Direct or CallDispatch.Recovered or CallDispatch.Virtual
            && call.Method is { } implementation && call.Receiver is { } receiver
            && TypeOf(receiver) is TypeConstraint.ManagedReference { Type: { } held }
            && _parameterDefaults is IMethodSignatureLookup lookup
            && lookup.ExplicitInterfaceMethod(implementation, held, call.Arguments.Length) is { } contract
            && IsNameableHere(contract.DeclaringType))
        {
            explicitInterface = contract.DeclaringType;
            call = call with { Method = contract, UsageInstance = null };
        }

        var accessorName = AccessorName(call);
        if (TryEmitEventAccessor(call, accessorName, explicitInterface) is { } subscribed)
        {
            return subscribed;
        }

        if (call.Dispatch == CallDispatch.Base)
        {
            return TryEmitIndexer(call, accessorName) ?? EmitBaseCall(call, accessorName);
        }

        if (TryEmitStringConcat(call) is { } concatenated)
        {
            return concatenated;
        }

        if (TryEmitFloatModulo(call) is { } remainder)
        {
            return remainder;
        }

        if (TryEmitDelegateInvoke(call) is { } delegated)
        {
            return delegated;
        }

        if (TryEmitTypeFromHandle(call) is { } typeOf)
        {
            return typeOf;
        }

        // Mono/IL2CPP 内部辅助方法 GCHandle.GetTarget(IntPtr) 被内联的 GCHandle.Target 访问器调用，
        // 公开 API 为 GCHandle.FromIntPtr((nint)handle).Target（消除 CS0117）。
        if (call is
            {
                Receiver: null,
                Method: { DeclaringType: { Namespace: "System.Runtime.InteropServices", Name: "GCHandle" }, Name: "GetTarget" },
                Arguments: [var gcHandleArg]
            })
        {
            var handleArg = SyntaxFactory.CastExpression(
                SyntaxFactory.IdentifierName("nint"),
                Parenthesized(Emit(gcHandleArg)));
            var fromIntPtr = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.ParseTypeName("System.Runtime.InteropServices.GCHandle"),
                    SyntaxFactory.IdentifierName("FromIntPtr")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(handleArg))));
            return SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                fromIntPtr,
                SyntaxFactory.IdentifierName("Target"));
        }

        // System.Runtime.CompilerServices.Unsafe.Add<T>(void*, int)：首参不可合法取 ref（如 Span._pointer / ByReference._value / 整型地址 / 非左值）时，
        // 显式落到 void* 重载并回转为 nint，避免误绑到 ref T 重载引发 CS1620（兼容元数据 `Add`、`Add`1` 与打印泛型名 `Add<T>`）。
        if (call is { Receiver: null, Method: { Name: var unsafeAddName } unsafeAddMethod }
            && (call.DeclaringInstance ?? unsafeAddMethod.DeclaringType) is { Namespace: "System.Runtime.CompilerServices" or "Internal.Runtime.CompilerServices", Name: "Unsafe" }
            && (unsafeAddName == "Add"
                || unsafeAddName.StartsWith("Add`", StringComparison.Ordinal)
                || unsafeAddName.StartsWith("Add<", StringComparison.Ordinal)))
        {
            var visibleUnsafeArgs = VisibleArguments(call).ToArray();
            if (visibleUnsafeArgs is [var unsafePtrArg, var unsafeOffsetArg])
            {
                TypeKey? explicitKey = call.UsageInstance is { Arguments: [var usageArg] }
                    && usageArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                    ? usageArg
                    : unsafeAddMethod.Arguments is [var methodArg]
                        && methodArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                        ? methodArg
                        : CSharpTypeRenderer.ParsePrintedMethodArguments(unsafeAddName, unsafeAddMethod.DeclaringType.Assembly) is [var printedArg]
                            && printedArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                            ? printedArg
                            : null;
                var unwrappedPtr = UnwrapAddressOf(unsafePtrArg);
                var isEligibleRef = !call.ParameterTypes.IsDefaultOrEmpty
                    && call.ParameterTypes[0] is TypeConstraint.ManagedByRef byRefParam
                    && (byRefParam.Type is not { } refElemKey || !FullySharedGenericAbi.ContainsMarker(refElemKey.Name))
                    && IsEligibleByRefTarget(unwrappedPtr, explicitKey is { } resolvedElem ? byRefParam with { Type = resolvedElem } : byRefParam);
                while (unwrappedPtr is SemanticExpression.Unary { Operator: "address_of" or "byref" or "&" } unaryAddr)
                {
                    unwrappedPtr = UnwrapAddressOf(unaryAddr.Operand);
                }

                if (!isEligibleRef)
                {
                    var typeArg = explicitKey is { } validKey && CanEmitTypeArgument(validKey)
                        ? CSharpTypeRenderer.RenderTypeArgument(new TypeConstraint.ManagedReference(validKey, call.Evidence))
                        : SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword));
                    var voidPtr = SyntaxFactory.PointerType(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
                    var ptrSyntax = SyntaxFactory.CastExpression(
                        voidPtr,
                        Parenthesized(SyntaxFactory.CastExpression(
                            SyntaxFactory.IdentifierName("nint"),
                            Parenthesized(EmitResidueArgument(unwrappedPtr)))));
                    var offsetSyntax = SyntaxFactory.CastExpression(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                        Parenthesized(EmitResidueArgument(unsafeOffsetArg)));
                    var addCall = SyntaxFactory.InvocationExpression(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                            SyntaxFactory.GenericName(
                                SyntaxFactory.Identifier("Add"),
                                SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(typeArg)))),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                        [
                            SyntaxFactory.Argument(ptrSyntax),
                            SyntaxFactory.Argument(offsetSyntax)
                        ])));
                    return SyntaxFactory.CastExpression(SyntaxFactory.IdentifierName("nint"), addCall);
                }
            }
        }

        // System.Runtime.CompilerServices.Unsafe.AsRef<T>(void*)：当首参形参为 NativePointer（或原生整型地址而非可合法取 in/ref 的托管左值）时，
        // 显式发射 `(void*)(nint)ptr` 以绑定 `Unsafe.AsRef<T>(void*)` 重载并自动触发 CSharpUnsafeContexts 标注 unsafe。
        if (call is { Receiver: null, Method: { Name: var unsafeAsRefName } unsafeAsRefMethod }
            && (call.DeclaringInstance ?? unsafeAsRefMethod.DeclaringType) is { Namespace: "System.Runtime.CompilerServices" or "Internal.Runtime.CompilerServices", Name: "Unsafe" }
            && (unsafeAsRefName == "AsRef"
                || unsafeAsRefName.StartsWith("AsRef`", StringComparison.Ordinal)
                || unsafeAsRefName.StartsWith("AsRef<", StringComparison.Ordinal))
            && call.Arguments.Length == 1
            && !call.ParameterTypes.IsDefaultOrEmpty
            && call.ParameterTypes[0] is TypeConstraint.NativePointer)
        {
            TypeKey? asRefKey = call.UsageInstance is { Arguments: [var uArg] }
                && uArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                ? uArg
                : unsafeAsRefMethod.Arguments is [var mArg]
                    && mArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                    ? mArg
                    : CSharpTypeRenderer.ParsePrintedMethodArguments(unsafeAsRefName, unsafeAsRefMethod.DeclaringType.Assembly) is [var pArg]
                        && pArg.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                        ? pArg
                        : null;
            if (asRefKey is { } validAsRefKey && (CanEmitTypeArgument(validAsRefKey) || IsObject(validAsRefKey)))
            {
                var elemArgSyntax = CSharpTypeRenderer.RenderTypeArgument(new TypeConstraint.ManagedReference(validAsRefKey, call.Evidence));
                var voidPtr = SyntaxFactory.PointerType(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
                var ptrArgSyntax = SyntaxFactory.CastExpression(
                    voidPtr,
                    Parenthesized(SyntaxFactory.CastExpression(
                        SyntaxFactory.IdentifierName("nint"),
                        Parenthesized(EmitResidueArgument(UnwrapAddressOf(call.Arguments[0]))))));
                return SyntaxFactory.InvocationExpression(
                    SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.SimpleMemberAccessExpression,
                        SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                        SyntaxFactory.GenericName(
                            SyntaxFactory.Identifier("AsRef"),
                            SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(elemArgSyntax)))),
                    SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(ptrArgSyntax))));
            }
        }

        if (call.Dispatch == CallDispatch.LocalFunction)
        {
            var localName = CSharpNames.MethodIdentifier(call.DisplayName, "LocalFunction");
            SimpleNameSyntax callee = call.UsageInstance is { Arguments.IsDefaultOrEmpty: false } spec
                && spec.Arguments.All(arg =>
                    !string.Equals(arg.Name, "__Il2CppFullySharedGenericType", StringComparison.Ordinal)
                    && !(string.IsNullOrEmpty(arg.Assembly) && string.IsNullOrEmpty(arg.Namespace) && arg.Arguments.IsDefaultOrEmpty && arg.Name.Length <= 2))
                ? SyntaxFactory.GenericName(localName)
                    .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(
                        spec.Arguments.Select(arg => CSharpTypeRenderer.RenderTypeArgument(new TypeConstraint.ManagedReference(arg, call.Evidence))))))
                : SyntaxFactory.IdentifierName(localName);
            return SyntaxFactory.InvocationExpression(
                callee,
                SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                    call.Arguments.Select((argument, index) =>
                        !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                            ? EmitArgument(call, argument, index)
                            : SyntaxFactory.Argument(Emit(argument))))));
        }

        ExpressionSyntax target;
        // Unity 绑定的私有包装（Quaternion.Internal_Slerp）写回公开的那个（Slerp）：公开方法被内联掉了，源码调的是它。
        // 若当前正在反编译的正是该声明类型内部方法，绝不可改写为公开包装名（防止自递归或绕过内部快路径）。
        var publicWrapper = call.Receiver is null && call.Method is { } wrapped
            && !(_declaringType is { } ownerType && TypeKey.SameDefinition(wrapped.DeclaringType, ownerType))
            ? (_parameterDefaults as IMethodSignatureLookup)?.PublicWrapper(wrapped, call.Arguments.Length)
            : null;
        if (publicWrapper is not null && !call.ParameterTypes.IsDefaultOrEmpty)
        {
            // PublicWrapper 保证公开方法按值接收实参，剥掉包装方法上的 [In] ref 标记以避免 CS1615。
            call = call with
            {
                ParameterTypes = [.. call.ParameterTypes.Select(param =>
                    param is TypeConstraint.ManagedByRef { Type: { } inner } byRef
                        ? new TypeConstraint.ManagedValue(inner, byRef.Evidence)
                        : param)]
            };
        }

        var methodName = CSharpNames.MethodIdentifier(
            publicWrapper ?? call.Method?.Name ?? Tail(call.DisplayName),
            "UnknownCall");
        if (TryEmitUnboundNamedCall(call) is { } unbound)
        {
            return unbound;
        }

        if (call.Method is null
            || !CanEmitMethodDirectly(call.Method.Value) && !HasInferableTypeArguments(call)
            || call.Receiver is not null
                && !CanInvokeDirectly(call.Receiver, call.Method)
                && !(NeedsReceiverCast(call.Receiver)
                    && IsNameableHere(call.Method.Value.DeclaringType)))
        {
            // this 上的实例构造：ECMA-335 要求实例构造先调直接基类或本类的构造，C# 里就是 `: base(…)` / `: this(…)`。
            // 构造链上的实参走与普通调用相同的 EmitArgument（支持 in / ref / out 形参，不会把 in string 强转成 (nint)ToPointer(s)）。
            var isCtorChain = call is { Method: { Name: ".ctor" }, Receiver: SemanticExpression.Parameter { Index: -1 } }
                && _declaringType is not null;
            var unknown = EmitGenericIntrinsic(
                call.Type,
                "CallUnknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(call.DisplayName)),
                    .. (call.Receiver is { } chained ? [Emit(chained)] : Array.Empty<ExpressionSyntax>()),
                    .. (isCtorChain
                        ? Array.Empty<ExpressionSyntax>()
                        : call.Arguments.Select((argument, index) => EmitCallUnknownArgument(call.ParameterTypes, argument, index)))
                ]);
            if (isCtorChain && unknown is InvocationExpressionSyntax invocation)
            {
                var ctorArgs = invocation.ArgumentList.Arguments.AddRange(
                    call.Arguments.Select((argument, index) => EmitArgument(call, argument, index)));
                unknown = invocation.WithArgumentList(SyntaxFactory.ArgumentList(ctorArgs));
            }

            return isCtorChain && call.Method is { } constructor && _declaringType is { } current
                ? unknown.WithAdditionalAnnotations(new SyntaxAnnotation(
                    ConstructorChainAnnotation,
                    TypeKey.SameDefinition(constructor.DeclaringType, current) ? "this" : "base"))
                : unknown;
        }

        if (TryEmitOperator(call) is { } sugar)
        {
            return sugar;
        }

        if (TryEmitIndexer(call, accessorName, explicitInterface) is { } indexed)
        {
            return indexed;
        }

        var property = CSharpNames.PropertyOf(accessorName, call.Arguments.Length);
        var member = property ?? methodName;
        var memberName = MemberName(member, call);
        if (property is not null
            && call.Arguments.Length == 0
            && call.Receiver is { } identity
            && IsIdentityProperty(property, identity))
        {
            return CanInvokeDirectly(identity)
                && !NeedsDeclaringTypeCast(identity, call.Method!.Value.DeclaringType)
                    ? MemberReceiver(identity)
                    : ReceiverAs(identity, call.Method!.Value.DeclaringType);
        }

        if (call.Receiver is not null)
        {
            if (explicitInterface is null
                && TypeOf(call.Receiver) is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var ptrStruct } } recvPtr
                && CSharpTypeRenderer.IsPointer(recvPtr))
            {
                if (TypeKey.SameDefinition(ptrStruct, call.Method!.Value.DeclaringType))
                {
                    target = SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.PointerMemberAccessExpression,
                        MemberReceiver(call.Receiver),
                        memberName);
                }
                else
                {
                    var deref = SyntaxFactory.ParenthesizedExpression(
                        SyntaxFactory.PrefixUnaryExpression(
                            SyntaxKind.PointerIndirectionExpression,
                            MemberReceiver(call.Receiver)));
                    target = SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.SimpleMemberAccessExpression,
                        deref,
                        memberName);
                }
            }
            else if (explicitInterface is { } ptrIface
                && TypeOf(call.Receiver) is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue } ifacePtr
                && CSharpTypeRenderer.IsPointer(ifacePtr))
            {
                var derefCast = SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.CastExpression(
                        SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(ptrIface)),
                        SyntaxFactory.ParenthesizedExpression(
                            SyntaxFactory.PrefixUnaryExpression(
                                SyntaxKind.PointerIndirectionExpression,
                                MemberReceiver(call.Receiver)))));
                target = SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    derefCast,
                    memberName);
            }
            else if (explicitInterface is null
                && IsRawAddressValueTypeReceiver(call.Receiver, call.Method!.Value.DeclaringType))
            {
                var structPtrType = SyntaxFactory.PointerType(
                    SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(call.Method!.Value.DeclaringType)));
                var castedPtr = SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.CastExpression(
                        structPtrType,
                        Parenthesized(Emit(call.Receiver))));
                target = SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.PointerMemberAccessExpression,
                    castedPtr,
                    memberName);
            }
            else
            {
                target = SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    PrepareReceiver(call.Receiver, call.Method!.Value, call.Arguments.Length, explicitInterface: explicitInterface),
                    memberName);
            }
        }
        else if (call.Method is { } method)
        {
            var staticOwner = call.DeclaringInstance ?? method.DeclaringType;
            target = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(staticOwner)),
                memberName);
        }
        else
        {
            return EmitGenericIntrinsic(
                call.Type,
                "CallUnknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(call.DisplayName)),
                    .. call.Arguments.Select(Emit)
                ]);
        }

        if (property is null)
        {
            return CSharpTypeArgumentElision.Annotate(
                SyntaxFactory.InvocationExpression(
                    target,
                    SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                        VisibleArguments(call).Select((argument, index) =>
                            EmitArgument(call, argument, index, memberName.Arity))))),
                call,
                _parameterDefaults as IMethodSignatureLookup);
        }

        return EmitPropertyAccess(call, target);
    }

    private ExpressionSyntax EmitPropertyAccess(SemanticExpression.Call call, ExpressionSyntax target) =>
        call.Arguments.Length == 0
            ? target
            : SyntaxFactory.AssignmentExpression(SyntaxKind.SimpleAssignmentExpression,
                target, AsDeclared(call, call.Arguments[0], 0));

    private string? AccessorName(SemanticExpression.Call call)
    {
        if (call.Dispatch == CallDispatch.LocalFunction)
        {
            return null;
        }

        if (call.Method is not { } method || _parameterDefaults is not IMethodSignatureLookup signatures)
        {
            return call.Method?.Name ?? Tail(call.DisplayName);
        }

        if (signatures.DeclaredAccessorName(method, call.Arguments.Length,
            call.Receiver is null && call.Dispatch != CallDispatch.Base) is { } declared)
        {
            return declared;
        }

        var name = method.Name;
        if (!name.StartsWith("get_", StringComparison.Ordinal) && !name.StartsWith("set_", StringComparison.Ordinal)
            && !name.StartsWith("add_", StringComparison.Ordinal) && !name.StartsWith("remove_", StringComparison.Ordinal))
        {
            return null;
        }

        return signatures.IsSpecialNameAccessor(method, call.Arguments.Length) == false ? null : name;
    }

    private ExpressionSyntax? TryEmitEventAccessor(SemanticExpression.Call call, string? name, TypeKey? explicitInterface)
    {
        if (CSharpNames.EventAccessor(name, call.Arguments.Length) is not { } accessor)
        {
            return null;
        }

        ExpressionSyntax left;
        if (call.Dispatch == CallDispatch.Base)
        {
            left = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.BaseExpression(),
                SyntaxFactory.IdentifierName(accessor.Name));
        }
        else if (call.Receiver is { } receiver)
        {
            var receiverExpr = call.Method is { } method
                ? PrepareReceiver(receiver, method, call.Arguments.Length, explicitInterface: explicitInterface)
                : MemberReceiver(receiver);
            left = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                receiverExpr,
                SyntaxFactory.IdentifierName(accessor.Name));
        }
        else if (call.Method is { } method)
        {
            left = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(call.DeclaringInstance ?? method.DeclaringType)),
                SyntaxFactory.IdentifierName(accessor.Name));
        }
        else
        {
            left = SyntaxFactory.IdentifierName(accessor.Name);
        }

        return SyntaxFactory.AssignmentExpression(
            accessor.IsAdd
                ? SyntaxKind.AddAssignmentExpression
                : SyntaxKind.SubtractAssignmentExpression,
            left,
            AsDeclared(call, call.Arguments[0], 0));
    }

    /// <summary>
    /// 索引器访问器写回下标：<c>list.get_Item(i)</c> 是源码里的 <c>list[i]</c>，
    /// <c>text.get_Chars(i)</c> 是 <c>text[i]</c>。BCL 类型上这还关乎能不能编译——C# 不允许
    /// 直接调访问器（CS0571）。
    /// </summary>
    private ExpressionSyntax? TryEmitIndexer(SemanticExpression.Call call, string? name, TypeKey? explicitInterface = null)
    {
        if (CSharpNames.IndexerArity(name, call.Arguments.Length) is not { } arity)
        {
            return null;
        }

        ExpressionSyntax target;
        if (call.Dispatch == CallDispatch.Base)
        {
            target = SyntaxFactory.BaseExpression();
        }
        else if (call.Receiver is { } receiver && call.Method is { } method)
        {
            if (explicitInterface is null
                && TypeOf(receiver) is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var idxStruct } } idxPtr
                && CSharpTypeRenderer.IsPointer(idxPtr)
                && TypeKey.SameDefinition(idxStruct, method.DeclaringType))
            {
                target = SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.PrefixUnaryExpression(
                        SyntaxKind.PointerIndirectionExpression,
                        MemberReceiver(receiver)));
            }
            else
            {
                target = PrepareReceiver(receiver, method, call.Arguments.Length, explicitInterface: explicitInterface);
            }
        }
        else
        {
            return null;
        }

        var indices = SyntaxFactory.BracketedArgumentList(
            SyntaxFactory.SeparatedList(
                Enumerable.Range(0, arity).Select(index =>
                    EmitArgument(call, call.Arguments[index], index))));
        var access = SyntaxFactory.ElementAccessExpression(target, indices);
        return CSharpNames.IsSetter(name)
            ? SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                access,
                AsDeclared(call, call.Arguments[arity], arity))
            : access;
    }

    /// <summary>
    /// 运算符方法写回运算符：<c>Vector3.op_Addition(a, b)</c> 是源码里的 <c>a + b</c>，
    /// <c>Object.op_Inequality(x, null)</c> 是 <c>x != null</c>，<c>ObscuredInt.op_Implicit(v)</c>
    /// 是一次隐式转换。这三种在 Unity 代码里的密度极高，不还原的话满屏都是没人这么写的静态调用。
    /// </summary>
    private ExpressionSyntax? TryEmitOperator(SemanticExpression.Call call)
    {
        var parameterTypes = CSharpOperators.ParameterTypes(call);
        if (call.Method is not { } method
            || CSharpOperators.Classify(
                method,
                call.Arguments.Length,
                call.Receiver is not null,
                parameterTypes,
                call.Type) is not { } sugar)
        {
            return null;
        }

        var isCheckedOperator = CSharpOperators.IsChecked(method.Name);
        ExpressionSyntax MaybeChecked(ExpressionSyntax expr) =>
            isCheckedOperator
                ? SyntaxFactory.CheckedExpression(SyntaxKind.CheckedExpression, expr)
                : expr;

        switch (sugar.Kind)
        {
            case CSharpOperators.Kind.Conversion:
                // UnityEngine.Object 的 op_Implicit→bool 在源码里就是 `if (x)`，但前提是 x 的静态类型确实可赋给运算符声明类型
                // （例如 UnityEngine.Object 或其子类）；若静态类型是 object 或接口，去掉转型会绕过 op_Implicit(bool) 的存活检查！
                if (!isCheckedOperator
                    && IsBoolean(call.Type)
                    && call.Arguments.Length >= 1
                    && IsAssignableToOperatorDeclaringType(call.Arguments[0], method.DeclaringType)
                    && (TypeOf(call.Arguments[0]) is TypeConstraint.ManagedReference
                        || TypeOf(call.Arguments[0]) is TypeConstraint.ManagedValue
                            && parameterTypes.Length > 0
                            && parameterTypes[0] is TypeConstraint.ManagedReference))
                {
                    return Emit(call.Arguments[0]);
                }

                // 定型已经把两端收敛到同一个类型时，这次转换在 C# 里根本不存在，写出来只是噪声。
                // 操作数自己是一次用户定义的隐式转换时不能按形参类型剥掉：实参位置 C# 会替它补上，强转的操作数不会——
                // `(string)(LocalizedString)"shop_sale"` 剥成 `(string)"shop_sale"` 就成了恒等，查表那一步没了。
                var conversionOperand = call.Arguments[0] is SemanticExpression.Call { DisplayName: "op_Implicit", Method.Name: "op_Implicit" }
                    ? Emit(call.Arguments[0])
                    : AsOperatorDeclaredOperand(call, call.Arguments[0], 0, method.DeclaringType, forceDeclaringCast: TypeKeyOf(call.Type) is not { } retKey || !TypeKey.SameDefinition(retKey, method.DeclaringType));
                return !isCheckedOperator
                    && CSharpTypeRenderer.RenderName(TypeOf(call.Arguments[0]))
                        == CSharpTypeRenderer.RenderName(call.Type)
                    ? Emit(call.Arguments[0])
                    : MaybeChecked(SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(call.Type),
                        Parenthesized(conversionOperand)));

            case CSharpOperators.Kind.Unary:
                // 表达式位置上的 op_Increment / op_Decrement 不能直接写成 ++x / --x（否则会就地修改原变量 x，
                // 且在非左值表达式上报 CS1059）；用立即调用的局部拷贝 lambda 保语义且不报 CS0571。
                if (sugar.Token is "++" or "--")
                {
                    var operandExpr = AsDeclared(call, call.Arguments[0], 0);
                    var valueTypeSyntax = CSharpTypeRenderer.RenderStorage(call.Type);
                    var paramIdent = SyntaxFactory.Identifier("v");
                    var funcType = SyntaxFactory.GenericName(SyntaxFactory.Identifier("System.Func"))
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(
                            SyntaxFactory.SeparatedList([valueTypeSyntax, valueTypeSyntax])));
                    ExpressionSyntax incBody = SyntaxFactory.PrefixUnaryExpression(
                        CSharpExpressionPrimitives.UnaryKind(sugar.Token),
                        SyntaxFactory.IdentifierName(paramIdent));
                    if (isCheckedOperator)
                    {
                        incBody = SyntaxFactory.CheckedExpression(SyntaxKind.CheckedExpression, incBody);
                    }

                    var lambda = SyntaxFactory.SimpleLambdaExpression(
                        SyntaxFactory.Parameter(paramIdent),
                        incBody);
                    return SyntaxFactory.InvocationExpression(
                        SyntaxFactory.ParenthesizedExpression(
                            SyntaxFactory.CastExpression(funcType, SyntaxFactory.ParenthesizedExpression(lambda))),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(operandExpr))));
                }

                if (sugar.Token is "true" or "false")
                {
                    return null;
                }

                return MaybeChecked(SyntaxFactory.PrefixUnaryExpression(
                    CSharpExpressionPrimitives.UnaryKind(sugar.Token),
                    Parenthesized(AsDeclared(call, call.Arguments[0], 0))));

            case CSharpOperators.Kind.Binary:
            {
                var kind = CSharpExpressionPrimitives.BinaryKind(sugar.Token);
                if (kind == SyntaxKind.None)
                {
                    return null;
                }

                // 与 null 比较：仅当操作数的静态类型已可赋给声明类型（如 UnityEngine.Object 子类）时才省略强转；
                // 若静态类型是 object/接口，必须保留 `(UnityEngine.Object)other != null`，否则 C# 退化为引用相等绕过 UnityEngine.Object.op_Inequality！
                if (sugar.Token is "==" or "!="
                    && CSharpOperators.NullComparison(call) is { } other)
                {
                    var otherIndex = ReferenceEquals(other, call.Arguments[0]) ? 0 : 1;
                    var leftSyntax = IsAssignableToOperatorDeclaringType(other, method.DeclaringType)
                        ? EmitOperand(other)
                        : OperandOf(AsOperatorDeclaredOperand(call, other, otherIndex, method.DeclaringType, forceDeclaringCast: true), kind, isRight: false);
                    return SyntaxFactory.BinaryExpression(
                        kind,
                        leftSyntax,
                        SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
                }

                // 括号按 C# 优先级加，与内建运算一样：源码写 `position + forward * 0.5f`，不是 `position + (forward * 0.5f)`。
                var written = SyntaxFactory.BinaryExpression(
                    kind,
                    OperandOf(AsDeclared(call, call.Arguments[0], 0), kind, isRight: false),
                    OperandOf(AsDeclared(call, call.Arguments[1], 1), kind, isRight: true));
                // nint / nuint 的判等是内建运算，字面量与内建比较里的一样写（`handle != 0`，不是 `handle != 0L`）：int 常量隐式转到 nint / nuint。
                // 用户定义的运算符不动——字面量的类型参与它的重载决议。
                return MaybeChecked(CSharpOperators.IsNativeIntegerComparison(method)
                    ? CSharpLiteralSuffix.PlainIn(written, _ => null)
                    : written);
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// C# 的字符串 <c>+</c> 就是 <c>String.Concat</c>。2～4 个实参的重载对应源码里的
    /// <c>a + b</c> / <c>a + b + c</c>；数组或 <c>IEnumerable</c> 那几路不是这个写法。
    /// </summary>
    private ExpressionSyntax? TryEmitStringConcat(SemanticExpression.Call call)
    {
        if (!IsStringConcat(call))
        {
            return null;
        }

        // 五个以上操作数的 `a + b + c + d + e` 被 C# 编译器展开成 `string.Concat(new string[] { … })`：
        // 初始化器里的元素就是各操作数。
        var operands = call.Arguments;
        if (operands is [SemanticExpression.NewArray { HasInitializer: true, Rank: 1 } initializer]
            && initializer.Elements.Length >= 2
            && initializer.ElementType is { Namespace: "System", Name: "String" or "Object" })
        {
            operands = initializer.Elements;
        }
        else if (operands.Length is < 2 or > 4)
        {
            return null;
        }

        if (operands.Any(argument =>
                ManagedArrayType.IsArray(argument.Type)
                || argument is SemanticExpression.NewArray))
        {
            return null;
        }

        // C# `+` 左结合：只有第 0 或第 1 个操作数静态上就是非裸 null 字面量的 string 时，首步 `+` 才会绑定到 string.Concat；
        // 裸 `null` 字面量无类型，`null + 123` 会绑定到 lifted `operator +(int?, int?)` 返回 `(int?)null` 而非 `"123"`，
        // `null + null` 更会报 CS0034！
        bool IsConcreteString(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: string }
            || expr is not SemanticExpression.Constant { Value: null }
                && !IsZeroConstant(expr)
                && IsManagedString(TypeOf(expr));
        var firstIsString = IsConcreteString(operands[0]);
        var secondIsString = IsConcreteString(operands[1]);
        if (!firstIsString && !secondIsString)
        {
            return null;
        }

        var expression = EmitOperand(operands[0]);
        var anchored = firstIsString;
        for (var index = 1; index < operands.Length; index++)
        {
            // `+` 左结合：左边已经是一串 `+` 时不用再加括号。
            var left = expression is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AddExpression }
                ? expression
                : Parenthesized(expression);
            var operand = EmitOperand(anchored ? ConstantText(operands[index]) : operands[index]);
            // 字符串拼接里非字符串的操作数按 ToString 取、null 当空串（C# 规范 12.10.5）：`"…" + x` 编出来就是
            // `Concat("…", x?.ToString())`，源码是 x（XmlNodeConverter.ReadJson 的 `"…: " + objectType`）。
            // 但若 x 所在类型自定义了 `op_Addition`，省掉 `?.ToString()` 可能改绑到用户自定义 `+` 运算符，必须保留。
            if (anchored
                && operand is ConditionalAccessExpressionSyntax
                {
                    Expression: var receiver,
                    WhenNotNull: InvocationExpressionSyntax
                    {
                        Expression: MemberBindingExpressionSyntax { Name.Identifier.ValueText: "ToString" },
                        ArgumentList.Arguments.Count: 0
                    }
                }
                && !HasCustomAddition(operands[index]))
            {
                operand = receiver;
            }

            expression = SyntaxFactory.BinaryExpression(
                SyntaxKind.AddExpression,
                left,
                Parenthesized(operand));
            anchored = true;
        }

        return expression;
    }

    private bool HasCustomAddition(SemanticExpression expr)
    {
        if (_parameterDefaults is not IMethodSignatureLookup signatures)
        {
            return false;
        }

        var unwrapped = expr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] }
            ? (IsNullConstant(a) ? b : a)
            : expr;
        if (unwrapped is SemanticExpression.Call { DisplayName: "ToString", Receiver: { } target }
            && TypeKeyOf(TypeOf(target)) is { } receiverKey
            && signatures.TryGetReturnType(new MethodKey(receiverKey, "op_Addition"), 2, out _))
        {
            return true;
        }

        return false;
    }

    internal bool CanPeelImplicitConversion(SemanticExpression.Call call, SemanticExpression converted)
    {
        if (call.Method is not { DeclaringType: var declaring })
        {
            return true;
        }

        // 若是 `Declaring.op_Implicit(Declaring) -> Other`（如 UnityEngine.Object -> bool），
        // 操作数静态类型必须可赋给 Declaring，否则剥掉 op_Implicit 后 C# 无法命中声明类型上的转换运算符（如 object -> bool）。
        if (TypeKeyOf(TypeOf(call)) is { } resultKey && TypeKey.SameDefinition(resultKey, declaring))
        {
            return true;
        }

        return IsAssignableToOperatorDeclaringType(converted, declaring);
    }

    private ExpressionSyntax AsOperatorDeclaredOperand(
        SemanticExpression.Call call,
        SemanticExpression operand,
        int index,
        TypeKey declaringType,
        bool forceDeclaringCast)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length)
        {
            return AsDeclared(call, operand, index);
        }

        if (forceDeclaringCast && !IsAssignableToOperatorDeclaringType(operand, declaringType))
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(declaringType)),
                Parenthesized(Emit(operand)));
        }

        return AsDeclared(call, operand, index);
    }

    private bool IsAssignableToOperatorDeclaringType(SemanticExpression operand, TypeKey declaringType)
    {
        if (TypeKeyOf(TypeOf(operand)) is not { } operandKey)
        {
            return false;
        }

        if (TypeKey.SameDefinition(operandKey, declaringType))
        {
            return true;
        }

        if (operandKey is { Namespace: "System", Name: "Object" or "ValueType" })
        {
            return false;
        }

        if (CSharpCoercion.TypeHierarchy is { } hierarchy)
        {
            return hierarchy(operandKey, declaringType) == true;
        }

        // 无元数据继承表时（孤立单元测试）：排除 System.Object / ValueType 与接口名（I*），其余具体类视作可赋给声明类型。
        return !(operandKey.Name.Length >= 2 && operandKey.Name[0] == 'I' && char.IsUpper(operandKey.Name[1]));
    }

    /// <summary><c>x + a + b</c> 的各操作数：<c>Concat(Concat(x, a), b)</c>、<c>Concat(new[] { x, a, b })</c> 都摊平。不是字符串拼接时 null。</summary>
    internal static ImmutableArray<SemanticExpression>? ConcatOperands(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call || !IsStringConcat(call))
        {
            return null;
        }

        var operands = call.Arguments is [SemanticExpression.NewArray { HasInitializer: true, Rank: 1 } initializer]
            && initializer.ElementType is { Namespace: "System", Name: "String" or "Object" }
                ? initializer.Elements
                : call.Arguments;
        return operands.Length < 2
            ? null
            : ConcatOperands(operands[0]) is { } nested ? nested.AddRange(operands.RemoveAt(0)) : operands;
    }

    /// <summary>
    /// <c>x += a + b</c> 的右侧。两项以上时第一项得已经是字符串：<c>x + 1 + 2</c> 不是 <c>x += 1 + 2</c>。
    /// </summary>
    internal ExpressionSyntax? EmitAppended(ImmutableArray<SemanticExpression> operands)
    {
        if (operands is [var only])
        {
            return EmitOperand(ConstantText(only));
        }

        if (!IsManagedString(operands[0].Type) && operands[0] is not SemanticExpression.Constant { Value: string })
        {
            return null;
        }

        var expression = EmitOperand(operands[0]);
        foreach (var operand in operands.RemoveAt(0))
        {
            expression = SyntaxFactory.BinaryExpression(
                SyntaxKind.AddExpression,
                expression is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AddExpression } ? expression : Parenthesized(expression),
                Parenthesized(EmitOperand(ConstantText(operand))));
        }

        return expression;
    }

    /// <summary>
    /// 字符串 + 基元常量：C# 就按那个值调 <c>ToString()</c>（Roslyn 把 <c>"x" + 0</c> 编成常量存进临时槽、按地址调 <c>Int32.ToString()</c>、
    /// 再 <c>Concat(string, string)</c>），所以 <c>0.ToString()</c> 写回 <c>0</c>。只在首个操作数是字符串时做：左结合的 <c>+</c> 从它起都是拼接。
    /// </summary>
    private static SemanticExpression ConstantText(SemanticExpression operand) =>
        operand is SemanticExpression.Call
        {
            Receiver: SemanticExpression.Constant { Value: not null and not string, Type: TypeConstraint.Integer or TypeConstraint.Float } constant,
            Arguments.IsDefaultOrEmpty: true
        } call
        && (call.Method?.Name ?? call.DisplayName) == "ToString"
            ? constant
            : operand;

    /// <summary>
    /// C 的 <c>fmod</c>/<c>fmodf</c> 与 C# 浮点 <c>%</c> 都是向零取余。
    /// 不能收成 <c>MathF.IEEERemainder</c>——那是 IEEE <c>remainder</c>。
    /// 必须在 <see cref="CanEmitMethodDirectly"/> 早退之前认，否则会写成
    /// <c>math.fmod(x, 360f)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitFloatModulo(SemanticExpression.Call call)
    {
        if (!IsFloatModulo(call) || call.Arguments.Length != 2)
        {
            return null;
        }

        return SyntaxFactory.BinaryExpression(
            SyntaxKind.ModuloExpression,
            Parenthesized(EmitOperand(call.Arguments[0])),
            Parenthesized(EmitOperand(call.Arguments[1])));
    }

    private static bool IsFloatModulo(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            name = name[(separator + 2)..];
        }

        if (Pipeline.ScriptMethodNames.TrySplitTypeAndMethod(name, out _, out var methodPart))
        {
            name = methodPart;
        }

        return name is "fmod" or "fmodf";
    }

    /// <summary>
    /// 共享泛型把 <c>Stack&lt;T&gt;.Pop</c> 标成 <c>object</c>。接收者已经是
    /// 构造后的集合时，返回值就是 T，不必再套一层强制转换。
    /// </summary>
    private TypeConstraint? CollectionElementResult(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call
            || !IsUntyped(call.Type))
        {
            return null;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        var collection = ReceiverCollectionType(call.Receiver) ?? call.Method?.DeclaringType;
        if (collection is not { } type
            || WellKnownBclMembers.ElementType(type, name) is not { } element)
        {
            return null;
        }

        return new TypeConstraint.ManagedReference(element, call.Evidence);
    }

    private TypeKey? ReceiverCollectionType(SemanticExpression? receiver)
    {
        if (receiver is null)
        {
            return null;
        }

        return TypeOf(receiver) is TypeConstraint.ManagedReference { Type: { } type }
            && WellKnownBclMembers.IsBclCollection(type)
                ? type
                : null;
    }

    /// <summary>
    /// ToString / Concat / Format 在源码里就是 string。SSA 常把返回值标成
    /// Conflict，发射再套 <c>(string)((object)…)</c>。按方法名认，不绑游戏类型。
    /// </summary>
    internal static TypeConstraint? StringResultType(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Constant { Value: string } literal)
        {
            return StringReference(literal.Evidence);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            } select
            && (LooksLikeString(whenTrue) || LooksLikeString(whenFalse)))
        {
            return StringReference(select.Evidence);
        }

        if (expression is not SemanticExpression.Call call)
        {
            return null;
        }

        if (!IsStringConcat(call) && !IsStringProducer(call))
        {
            return null;
        }

        return StringReference(call.Evidence);
    }

    private static TypeConstraint StringReference(EvidenceSet evidence) =>
        new TypeConstraint.ManagedReference(
            new TypeKey("mscorlib.dll", "System", "String"),
            evidence);

    private static bool LooksLikeString(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: string }
        || IsManagedString(expression.Type)
        || expression is SemanticExpression.Call call
            && (IsStringConcat(call)
                || IsStringProducer(call));

    /// <summary>
    /// 产出 string 的调用：名字是 ToString / Concat / Format / Join / Intern，且查得到被调方法声明的返回类型时它是 string
    /// （<see cref="CSharpCoercion.ReturnType"/>）——System.Linq.Enumerable.Concat / Join 返回序列（g2 Car.UpdateUpgrades 的
    /// <c>Enumerable.Concat&lt;CarWheel&gt;</c> 曾被当成 string，交给 ToArray 时绕成 <c>(IEnumerable&lt;CarWheel&gt;)((object)…)</c>）。
    /// 查不到声明（没绑到方法、没有元数据）时只能按名字认。
    /// </summary>
    private static bool IsStringProducer(SemanticExpression.Call call) =>
        IsStringProducerName(call.Method?.Name ?? call.DisplayName)
        && (call.Method is not { } method
            || CSharpCoercion.ReturnType?.Invoke(method) is not { } declared
            || IsManagedString(declared));

    private static bool IsStringProducerName(string name)
    {
        var tail = name;
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            tail = name[(separator + 2)..];
        }
        else
        {
            var dot = name.LastIndexOf('.');
            if (dot >= 0)
            {
                tail = name[(dot + 1)..];
            }
        }

        return tail is "ToString" or "Concat" or "Format" or "Join" or "Intern";
    }

    private static bool IsStringConcat(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (name != "Concat")
        {
            return false;
        }

        if (call.Method is { } method)
        {
            return method.DeclaringType.Namespace == "System"
                && method.DeclaringType.Name == "String";
        }

        return call.Arguments.All(argument =>
            IsManagedString(argument.Type)
            || argument is SemanticExpression.Constant { Value: string });
    }

    /// <summary>运算符的操作数按需要加括号：<c>a.b</c>、<c>f()</c>、字面量本来就不需要。</summary>
    private static ExpressionSyntax Parenthesized(ExpressionSyntax expression) =>
        expression is IdentifierNameSyntax
            or ThisExpressionSyntax
            or MemberAccessExpressionSyntax
            or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax
            or ObjectCreationExpressionSyntax
            or LiteralExpressionSyntax
            or ParenthesizedExpressionSyntax
            or CastExpressionSyntax
            or DefaultExpressionSyntax
            ? expression
            : SyntaxFactory.ParenthesizedExpression(expression);

    /// <summary>
    /// C# 只允许从尾部省略与默认值相同的实参。中间某个可选参数被改过，它后面的即使
    /// 等于默认值也必须留下。
    /// </summary>
    private IEnumerable<SemanticExpression> VisibleArguments(SemanticExpression.Call call)
    {
        if (_parameterDefaults is null
            || call.Method is not { } method
            || !_parameterDefaults.TryGetDefaults(
                method,
                call.Arguments.Length,
                out var defaults,
                out var optional))
        {
            return call.Arguments;
        }

        var signatures = _parameterDefaults as IMethodSignatureLookup;
        var count = call.Arguments.Length;
        ImmutableArray<TypeConstraint> prefixTypes = default;
        while (count > 0
               && optional[count - 1]
               && MatchesDefault(call.Arguments[count - 1], defaults[count - 1]))
        {
            if (signatures is not null)
            {
                if (prefixTypes.IsDefault)
                {
                    prefixTypes = EffectiveArgumentTypes(call);
                }

                if (signatures.HasOverloadWithArity(method, count - 1, prefixTypes))
                {
                    break;
                }
            }

            count--;
        }

        return count == call.Arguments.Length
            ? call.Arguments
            : call.Arguments.Take(count);
    }

    internal static bool MatchesDefault(SemanticExpression argument, object? expected)
    {
        // `default(T)`：形参写的 `T? x = null` / `T x = default` 在元数据里都是 null 默认值。
        if (argument is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
        {
            return expected is null;
        }

        if (argument is not SemanticExpression.Constant constant)
        {
            return false;
        }

        if (expected is null)
        {
            // 仅当实参为 null，或引用/Nullable 类型的 0 位模式时才匹配 null 默认值；
            // 避免把传入 `object o = null` 重载里的装箱/整数 0 误当 null 剥掉。
            return constant.Value is null
                || IsNullish(constant.Value)
                    && (constant.Type is TypeConstraint.ManagedReference
                        || constant.Type is TypeConstraint.ManagedValue { Type: var vKey } && CSharpTypeRenderer.IsNullable(vKey)
                        || constant.Type is TypeConstraint.Unknown);
        }

        return ValuesEqual(constant.Value, expected);
    }

    private static bool ValuesEqual(object? actual, object? expected)
    {
        if (expected is null)
        {
            return IsNullish(actual);
        }

        if (actual is null)
        {
            return false;
        }

        if (expected is bool truth)
        {
            return AsBoolean(actual) == truth;
        }

        if (expected is float wanted
            && AsSingle(actual) is { } got)
        {
            return float.IsNaN(wanted) && float.IsNaN(got)
                || BitConverter.SingleToInt32Bits(wanted) == BitConverter.SingleToInt32Bits(got);
        }

        if (expected is double wantedDouble
            && AsDouble(actual) is { } gotDouble)
        {
            return double.IsNaN(wantedDouble) && double.IsNaN(gotDouble)
                || BitConverter.DoubleToInt64Bits(wantedDouble) == BitConverter.DoubleToInt64Bits(gotDouble);
        }

        if (expected is string wantedText && actual is string gotText)
        {
            return wantedText == gotText;
        }

        var left = EnumMemberNamer.Bits(actual);
        var right = EnumMemberNamer.Bits(expected);
        return left is { } && right is { } && left == right;
    }

    private static bool IsNullish(object? value) =>
        value is null or (byte)0 or (ushort)0 or (uint)0 or (ulong)0
            or (sbyte)0 or (short)0 or 0 or 0L;

    private static bool AsBoolean(object value) => value switch
    {
        bool truth => truth,
        _ when EnumMemberNamer.Bits(value) is { } bits => bits != 0,
        _ => false
    };

    private static float? AsSingle(object value) => value switch
    {
        float number => number,
        double number => (float)number,
        _ => null
    };

    private static double? AsDouble(object value) => value switch
    {
        double number => number,
        float number => number,
        _ => null
    };

    /// <summary>
    /// 实参按被调方法声明的形参类型写。寄存器里的值一律是 64 位整数，直接塞给真实签名就是
    /// 一片 CS1503；而写成 <c>true</c>、写成枚举成员、写成具体引用类型，本来也更像源码。
    /// </summary>
    private ExpressionSyntax AsDeclared(
        SemanticExpression.Call call,
        SemanticExpression argument,
        int index,
        int explicitTypeArgumentCount = 0)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length)
        {
            argument = UnwrapRedundantValueCast(argument, call.ParameterTypes[index]);
            argument = AsClosedInstance(argument, call.ParameterTypes[index]) ?? argument;
        }

        return LongLiteralAt(call, argument, index) is { } literal
            ? Emit(literal)
            : ImplicitAt(call, argument, index)
                ? Emit(argument)
                : ContestedAt(call, index) is { } contested
                    && call.Method is { } contestedMethod
                    && ContestedArgument(
                        contestedMethod,
                        index,
                        VisibleArguments(call).Count(),
                        argument,
                        contested,
                        EffectiveArgumentTypes(call),
                        explicitTypeArgumentCount) is { } pinned
                    ? pinned
                    : AsDeclared(call.ParameterTypes, argument, index);
    }

    private ImmutableArray<TypeConstraint> EffectiveArgumentTypes(SemanticExpression.Call call) =>
        [.. call.Arguments.Select((arg, i) =>
            TypeOf(arg) is var actual
            && !call.ParameterTypes.IsDefaultOrEmpty
            && i < call.ParameterTypes.Length
            && call.ParameterTypes[i] is TypeConstraint.Enum or TypeConstraint.ManagedValue
            && actual is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.Integer
                ? call.ParameterTypes[i]
                : actual)];

    /// <summary>
    /// 第 <paramref name="index"/> 位参与重载决议：还有别的同名方法够得到这一位，各候选在这一位上的形参类型又不全相同
    /// （<c>setOnUpdate(Action&lt;Vector2&gt;, object)</c> / <c>setOnUpdate(Action&lt;Vector3&gt;, object)</c>）。给出这一位的形参类型。
    /// </summary>
    private TypeConstraint? ContestedAt(SemanticExpression.Call call, int index) =>
        call.Method is { } method
        && !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && _parameterDefaults is IMethodSignatureLookup signatures
        && signatures.HasOverloadAt(method, index)
        && !signatures.IsUniformParameter(method, index, call.ParameterTypes[index])
            ? call.ParameterTypes[index]
            : null;

    /// <summary>
    /// 相争位上靠自身类型选不出重载或可能错选重载的实参写成源码那样带显式类型：
    /// 无类型 lambda 写出形参类型、<c>null</c> 写成 <c>(T)null</c>、方法组转委托、以及在真实存在同元数竞争重载时的
    /// 数值/object/引用上行/值类型隐式转换均保留显式转型，确保绑定精确命中 IL2CPP 目标重载且不污染非竞争调用。
    /// </summary>
    private ExpressionSyntax? ContestedArgument(
        MethodKey method,
        int index,
        int visibleCount,
        SemanticExpression argument,
        TypeConstraint parameter,
        ImmutableArray<TypeConstraint> allArgumentTypes = default,
        int explicitTypeArgumentCount = 0)
    {
        switch (argument)
        {
            case SemanticExpression.Lambda { Parameters.Length: > 0 } lambda
                when lambda.Parameters.All(item => item.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict):
                return EmitLambda(lambda, typed: true);
            case not null when parameter is TypeConstraint.ManagedReference && IsNullConstant(argument):
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(parameter),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
            // 方法组对几个委托形参都能转（CS0121，`value(go, Action<float, float>, …)` / `value(go, Action<float, object>, …)`）：写明是哪种委托。
            case SemanticExpression.NewObject created when parameter is TypeConstraint.ManagedReference && TryEmitDelegateMethodGroup(created) is { } group:
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(parameter), group);
        }

        if (CSharpTypeRenderer.IsOpenDefinition(parameter) || IsTypeParameter(parameter))
        {
            return null;
        }

        var paramName = CSharpTypeRenderer.RenderName(parameter);
        if (string.IsNullOrEmpty(paramName) || paramName == "void")
        {
            return null;
        }

        if (_parameterDefaults is not IMethodSignatureLookup signatures)
        {
            return null;
        }

        var probeType = argument is SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "float_convert" } probeConv
            ? TypeOf(probeConv.Operand)
            : TypeOf(argument);
        if (!signatures.HasCompetingOverloadForArgument(
                method,
                index,
                visibleCount,
                parameter,
                probeType,
                allArgumentTypes,
                isConstant: argument is SemanticExpression.Constant,
                explicitTypeArgumentCount: explicitTypeArgumentCount))
        {
            return null;
        }

        // 1) 数值重载相争位（如 BinaryWriter.Write(byte)/(short)/(int)/(long)/(float)/(double)、StringBuilder.Append(char)/(int)、Math.Abs(int)/(long)）：
        if (CSharpCoercion.IsNumericName(paramName))
        {
            if (argument is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, parameter, _enums) is { } typedLiteral)
            {
                var literalSyntax = Emit(typedLiteral);
                return paramName is "byte" or "sbyte" or "short" or "ushort"
                    ? SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(parameter), Parenthesized(literalSyntax))
                    : literalSyntax;
            }

            if (argument is SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "float_convert" } conversion
                && CSharpCoercion.IsNumericName(CSharpTypeRenderer.RenderName(TypeOf(conversion.Operand)))
                && CSharpTypeRenderer.RenderName(TypeOf(conversion.Operand)) != paramName)
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(parameter),
                    Parenthesized(Emit(conversion.Operand)));
            }

            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (CSharpCoercion.IsNumericName(argName) && argName != paramName)
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(parameter),
                    Parenthesized(Emit(argument)));
            }

            return null;
        }

        // 2) object 形参相争位（如 JArray(object) vs JArray(params object[])、string.Format(string, object) vs params object[]、Foo(object) vs Foo(string)）：
        // 若实参静态类型不是 object，显式保留 `(object)arg` 避免误绑到 params object[] 或更具体的重载！
        if (paramName == "object"
            && argument is not SemanticExpression.Lambda
            && !IsNullConstant(argument))
        {
            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (argName != "object")
            {
                return SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    Parenthesized(Emit(argument)));
            }

            return null;
        }

        // 3) 引用上行/接口消歧与值类型隐式转换消歧（如 CollectionWrapper(IList) vs (ICollection<object>)、ClosestPointOnSegment(Vector3) vs (Vector2)）：
        if (argument is not SemanticExpression.Lambda && !IsNullConstant(argument))
        {
            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (argName != paramName
                && argType is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                && !IsTypeParameter(argType))
            {
                if (parameter is TypeConstraint.ManagedReference { Type: { } paramRef }
                    && argType is TypeConstraint.ManagedReference { Type: { } argRef }
                    && !IsTypeParameter(argType)
                    && (CSharpCoercion.TypeHierarchy?.Invoke(argRef, paramRef) == true
                        || ManagedArrayType.IsArray(argRef)))
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(parameter),
                        Parenthesized(Emit(argument)));
                }

                if (parameter is TypeConstraint.ManagedValue
                    && argType is TypeConstraint.ManagedValue
                    && ConvertsImplicitly(argument, parameter))
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(parameter),
                        Parenthesized(Emit(argument)));
                }
            }
        }

        return null;
    }

    /// <summary>
    /// long 形参上的整数字面量按 int 写（<c>ValidateArrayOfStrings(20, 32, …)</c>，不写 <c>20L</c>）：int 隐式转到 long，值不变。
    /// 只在这一位不参与区分重载、接收者就是宿主类型时这么写——<c>M(int)</c> / <c>M(long)</c> 并存时去掉 L 会换绑。
    /// </summary>
    private SemanticExpression.Constant? LongLiteralAt(SemanticExpression.Call call, SemanticExpression argument, int index)
    {
        if (argument is not SemanticExpression.Constant constant
            || call.ParameterTypes.IsDefaultOrEmpty
            || index >= call.ParameterTypes.Length
            || CSharpTypeRenderer.RenderName(call.ParameterTypes[index]) is not ("long" or "ulong" or "uint")
            || call.Method is not { } method
            || call.Receiver is not null && TypeKeyOf(TypeOf(call.Receiver)) is null)
        {
            return null;
        }

        // 重载决议从接收者的静态类型往上找，派生类声明的同名方法也算候选。
        var candidates = call.Receiver is { } receiver && TypeKeyOf(TypeOf(receiver)) is { } host
            ? method with { DeclaringType = host }
            : method;
        return LongLiteralIn(candidates, call.ParameterTypes[index], constant, index, call.Arguments.Length);
    }

    private SemanticExpression.Constant? LongLiteralIn(MethodKey candidates, TypeConstraint parameter, SemanticExpression argument, int index, int count)
    {
        if (argument is not SemanticExpression.Constant constant
            || CSharpTypeRenderer.RenderName(parameter) is not ("long" or "ulong" or "uint"))
        {
            return null;
        }

        var typed = CSharpLiteralTyping.Retype(constant, parameter, _enums) ?? constant;
        return CSharpLiteralTyping.InLongContext(typed) is { } narrow
            && SemanticConstants.TryInt64(narrow, out var written)
            && (_parameterDefaults as IMethodSignatureLookup)?.IntLiteralKeepsBinding(candidates, index, count, parameter, written) == true
                ? narrow
                : null;
    }

    /// <summary>
    /// 值类型之间有用户定义的隐式转换（Vector3 → Vector4、Color → Vector4、Vector3 → Vector2）时，赋值、返回、实参位上
    /// C# 自己调 op_Implicit，源码不写强转。il2cpp 把 op_Implicit 内联以后 IR 里只剩类型不同的值，
    /// 补上的 <c>material.SetVector(id, (Vector4)lift)</c> 编得过，但不是源码的写法。
    /// </summary>
    internal bool ConvertsImplicitly(SemanticExpression value, TypeConstraint target) =>
        TypeOf(value) is (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Enum) and var source
        && CSharpTypeRenderer.RenderName(source) != CSharpTypeRenderer.RenderName(target)
        && (_parameterDefaults as IMethodSignatureLookup)?.HasImplicitConversion(source, target) == true;

    /// <summary>
    /// 实参位上的用户隐式转换，只在不改变绑定时省掉强转：这一位不参与区分重载（见
    /// <see cref="IMethodSignatureLookup.IsUniformParameter"/>），接收者的静态类型就是宿主类型
    /// （更派生的类型里同名、这一位类型不同的方法会因为实参变了而胜出）。
    /// </summary>
    private bool ImplicitAt(SemanticExpression.Call call, SemanticExpression argument, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && call.Method is { } method
        && (call.Receiver is null
            || TypeKeyOf(TypeOf(call.Receiver)) is { } receiver && TypeKey.SameDefinition(receiver, method.DeclaringType))
        && ConvertsImplicitly(argument, call.ParameterTypes[index])
        && (_parameterDefaults as IMethodSignatureLookup)?.IsUniformParameter(method, index, call.ParameterTypes[index]) == true;

    /// <summary>
    /// 同上，按一份形参类型表写第 <paramref name="index"/> 个实参。构造调用（<c>new Vector3(0f, 1f, 0f)</c>）和普通调用
    /// 是同一条规则：<c>movi d0, #0</c> 清出来的 0 在寄存器里是 64 位整数，不按形参写就成了 <c>new Vector3(0L, 1f, 0f)</c>。
    /// 没有形参表、下标越界时原样发射。
    /// </summary>
    private ExpressionSyntax AsDeclared(
        ImmutableArray<TypeConstraint> parameterTypes,
        SemanticExpression argument,
        int index)
    {
        if (parameterTypes.IsDefaultOrEmpty || index >= parameterTypes.Length)
        {
            return Emit(argument);
        }

        var declared = parameterTypes[index];
        if (declared is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } inRef)
        {
            argument = UnwrapAddressOf(argument);
            if (inRef.Type is { } inElement)
            {
                declared = TypeOf(argument) is TypeConstraint.ManagedValue { Type: var argVal } && TypeKey.SameDefinition(argVal, inElement)
                    ? TypeOf(argument)
                    : ManagedArrayType.ConstraintOf(inElement, declared.Evidence, CSharpCoercion.IsValueType);
            }
            else
            {
                declared = argument.Type;
            }
        }

        // 无类型 lambda 传给非具体委托类型（如 Delegate.Combine(Delegate, Delegate) / MulticastDelegate / object）：
        // C# 无法推断 lambda 的自然委托类型（CS8917），必须显式强转为具体委托类型（如 `(Action<T>)(x => ...)`）。
        if (argument is SemanticExpression.Lambda delegateLambda
            && declared is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Delegate" or "MulticastDelegate" or "Object" } })
        {
            return EmitTypedDelegateLambda(delegateLambda, delegateLambda.DelegateType);
        }

        if (TryDelegateMethodGroup(argument) is { } methodGroup)
        {
            return EmitMethodGroupForTarget(argument, methodGroup, declared);
        }

        argument = UnwrapRedundantValueCast(argument, declared);
        argument = NarrowModular(argument, declared) ?? argument;
        argument = AsClosedInstance(argument, declared) ?? argument;
        argument = WholeOfSoleField(argument, declared);
        argument = UnwrapRedundantValueCast(argument, declared);

        // 形参已经接得住这次用户 op_Implicit 时，和赋值一样剥掉。
        // object 形参不剥：WriteLine(object) 会把包装类型装箱。
        if (!IsObjectDeclared(declared)
            && TryPeelDeclaredImplicit(argument, declared) is { } peeled)
        {
            return Emit(peeled);
        }

        if (argument is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, declared, _enums) is { } typed)
        {
            return Emit(typed);
        }

        if (RetypeEnumTree(argument, declared) is { } retypedEnum)
        {
            return Emit(retypedEnum);
        }

        // 寄存器里的 0 接到类型形参上是清零（`new HeapNode<K, V, P>(default, default, default)`）；数字字面量转不到 T。
        if (IsZeroConstant(argument)
            && declared is TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } }
                or TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } })
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression);
        }

        // 形参是没代换实参的泛型定义（签名里的 IEnumerable<T> / T? 只剩 IEnumerable`1 / Nullable`1）：真正的形参类型由这次调用的
        // 类型实参定，转到占位的 IEnumerable<object> / Nullable<object> 上反而编不过（string.Join<int>(",", (IEnumerable<object>)array)）。
        if (CSharpTypeRenderer.IsOpenDefinition(declared))
        {
            return Emit(argument);
        }

        return TryEmitBitCastForTarget(argument, declared)
            ?? TryEmitBooleanAs(argument, declared)
            ?? TryNarrowedBinary(argument, declared)
            ?? TryEmitPointerDerefToStruct(argument, declared)
            ?? CSharpCoercion.Apply(Emit(argument), TypeOf(argument), declared);
    }

    private ExpressionSyntax? TryEmitPointerDerefToStruct(SemanticExpression argument, TypeConstraint declared)
    {
        if (argument is not SemanticExpression.Dereference { Pointer: var pointer, Type: TypeConstraint.Integer { Width: <= 64 } }
            || declared is not TypeConstraint.ManagedValue { Type: var structKey }
            || !CSharpTypeRenderer.IsDirectTypeName(structKey)
            || CSharpCoercion.IsUnboundTypeParameter(structKey)
            || !IsNameableHere(structKey)
            || _enums?.IsEnum(structKey) == true
            || CSharpCoercion.IsEnumType?.Invoke(structKey) == true
            || CSharpCoercion.IsEmptyStruct?.Invoke(structKey) == true)
        {
            return null;
        }

        if (CSharpCoercion.SoleField?.Invoke(structKey) is var (soleFieldName, soleFieldType)
            && (CSharpCoercion.IsSoleFieldWritable?.Invoke(structKey, soleFieldName) ?? true))
        {
            var soleRendered = CSharpTypeRenderer.RenderName(soleFieldType);
            if (soleRendered is "bool" or "byte" or "sbyte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint"
                || (TypeKeyOf(soleFieldType) is { } sfKey && (_enums?.IsEnum(sfKey) == true || CSharpCoercion.IsEnumType?.Invoke(sfKey) == true)))
            {
                return null;
            }
        }

        var targetTypeSyntax = CSharpTypeRenderer.RenderStorage(declared);
        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                SyntaxFactory.GenericName(SyntaxFactory.Identifier("ReadUnaligned"))
                    .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(targetTypeSyntax)))))
            .WithArgumentList(SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Argument(SyntaxFactory.CastExpression(
                    SyntaxFactory.ParseTypeName("void*"),
                    Parenthesized(Emit(pointer)))))));
    }

    /// <summary>
    /// ARM64 32/64 位整型载入指令（LDR W / uxtw / sxtw / mask 0xFFFFFFFF）会把单字段值类型（如 <c>InstanceId</c> / <c>UnitId</c>）
    /// 包上一层或多层 ABI 宽度扩展，接到同一值类型形参位时递归剥除冗余的整型宽度转换，避免发射 <c>(uint)instanceId</c>（CS1503）。
    /// </summary>
    private SemanticExpression UnwrapRedundantValueCast(SemanticExpression argument, TypeConstraint declared)
    {
        if (declared is not TypeConstraint.ManagedValue { Type: var declaredValue })
        {
            return argument;
        }

        var current = argument;
        for (var depth = 0; depth < 4; depth++)
        {
            SemanticExpression? next = current switch
            {
                SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "truncate" or "cast" or "int_convert" or "uint_convert" or "bit_cast",
                    Type: TypeConstraint.Integer,
                    Operand: var inner
                } => inner,
                SemanticExpression.Call
                {
                    Method.Name: "op_Explicit" or "op_Implicit",
                    Arguments: [var inner]
                } => inner,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast",
                    Arguments: [var inner]
                } => inner,
                SemanticExpression.Binary
                {
                    Operator: "&",
                    Type: TypeConstraint.Integer,
                    Left: var left,
                    Right: SemanticExpression.Constant { Value: long mask }
                } when mask is 0xFFL or 0xFFFFL or 0xFFFFFFFFL => left,
                SemanticExpression.Binary
                {
                    Operator: "&",
                    Type: TypeConstraint.Integer,
                    Left: var left,
                    Right: SemanticExpression.Constant { Value: ulong umask }
                } when umask is 0xFFUL or 0xFFFFUL or 0xFFFFFFFFUL => left,
                SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { } fieldReceiver,
                    Key: var fieldKey
                } when TypeOf(fieldReceiver) is TypeConstraint.ManagedValue { Type: var recvVt }
                    && TypeKey.SameDefinition(recvVt, declaredValue)
                    && CSharpCoercion.FirstFieldName?.Invoke(recvVt) is { } firstName
                    && string.Equals(firstName, fieldKey.Name, StringComparison.Ordinal) => fieldReceiver,
                _ => null
            };

            if (next is null)
            {
                break;
            }

            current = next;
            var currentType = TypeOf(current);
            if (currentType is TypeConstraint.ManagedValue { Type: var innerType }
                && TypeKey.SameDefinition(innerType, declaredValue))
            {
                return current;
            }

            if (current.Type is TypeConstraint.ManagedValue { Type: var exprInnerType }
                && TypeKey.SameDefinition(exprInnerType, declaredValue))
            {
                return current;
            }
        }

        return argument;
    }

    /// <summary>
    /// bool 接到数值 / 枚举上（cset 出来的 0 / 1）：源码写的是 <c>c ? 1 : 0</c>、<c>c ? 1f : 0f</c>、<c>c ? E.UInt32 : E.UInt16</c>
    /// （枚举按值取成员名；TrackSection：<c>mesh.indexFormat = RequiresUInt32(x) ? IndexFormat.UInt32 : IndexFormat.UInt16</c>），
    /// 不是 <c>(T)(c ? 1 : 0)</c>。int 的两臂隐式转到 long；无符号与窄整数没有从 int 的隐式转换，照旧写转换。
    /// </summary>
    private static bool IsSharedEnumPlaceholder(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key } && Semantics.SharedGenericPlaceholders.EnumUnderlying(key) is not null;

    /// <summary>
    /// 共享实现的值接到闭合实例上：<c>new Nullable&lt;Int32Enum&gt;(1)</c>、<c>default(Nullable&lt;Int32Enum&gt;)</c>（以及在两者之间选的条件式）
    /// 交给 <c>DefaultValueHandling?</c> 形参 / 字段时，构造的就是那个实例——占位实参（Int32Enum 一族、object）只说「这段代码是共用的」。
    /// 按声明的类型改写这几种值的类型，常量才写得出成员名、清零才写得出 <c>default(DefaultValueHandling?)</c>。别的表达式（局部、调用结果）不动。
    /// </summary>
    internal SemanticExpression? AsClosedInstance(SemanticExpression value, TypeConstraint declared)
    {
        if (declared is not TypeConstraint.ManagedValue { Type: var closed }
            || !Semantics.SharedGenericPlaceholders.IsSharedInstanceOf(TypeOf(value), declared))
        {
            return null;
        }

        // 构造的形参表留着：共享形的占位（Int32Enum）由 ClosedParameters 按闭合实参换回（`new KeyValuePair<SystemLanguage, string>(SystemLanguage.English, …)`），
        // 清掉的话实参就没了类型可依，常数只能写成裸数字（CS1503）。
        return value switch
        {
            SemanticExpression.NewObject created when created.Members.IsDefault =>
                created with { ObjectType = closed, Type = declared },
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } zero => zero with { Type = declared },
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select
                when Arm(whenTrue) is { } left && Arm(whenFalse) is { } right =>
                select with { Arguments = [condition, left, right], Type = declared },
            _ => null
        };

        // 条件式的一臂：清零的那臂常常没带类型（定值分析补的初值），它在这颗值里就是这个实例的零值。
        SemanticExpression? Arm(SemanticExpression arm) =>
            arm is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } cleared
                ? cleared with { Type = declared }
                : AsClosedInstance(arm, declared);
    }

    /// <summary>
    /// <c>Nullable&lt;T&gt;</c> 的 T 写成约束：泛型实参在时按它；名字里烤着基元关键字（<c>Nullable&lt;int&gt;</c>）时按关键字。认不出返回 null。
    /// </summary>
    private static TypeConstraint? NullableInner(TypeKey nullable, EvidenceSet evidence)
    {
        if (nullable.Arguments is [var inner])
        {
            return ValueOf(inner, evidence);
        }

        var open = nullable.Name.IndexOf('<', StringComparison.Ordinal);
        return open > 0 && nullable.Name.EndsWith('>')
            ? nullable.Name[(open + 1)..^1] switch
            {
                "sbyte" => ValueOf(new TypeKey(nullable.Assembly, "System", "SByte"), evidence),
                "byte" => ValueOf(new TypeKey(nullable.Assembly, "System", "Byte"), evidence),
                "short" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int16"), evidence),
                "ushort" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt16"), evidence),
                "int" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int32"), evidence),
                "uint" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt32"), evidence),
                "long" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int64"), evidence),
                "ulong" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt64"), evidence),
                "float" => ValueOf(new TypeKey(nullable.Assembly, "System", "Single"), evidence),
                "double" => ValueOf(new TypeKey(nullable.Assembly, "System", "Double"), evidence),
                _ => null
            }
            : null;
    }

    /// <summary>值类型的类型键写成约束：基元数值按宽度、其余（枚举、结构体）按值类型。</summary>
    internal static TypeConstraint ValueOf(TypeKey type, EvidenceSet evidence) =>
        TryByRefCallValueType(type, evidence) ?? new TypeConstraint.ManagedValue(type, evidence);

    /// <summary>按引用返回基元或 <c>Unsafe.*</c> 值类型引用的调用（如 <c>Unsafe.As&lt;T, F&gt;(ref v)</c>、<c>Unsafe.Add&lt;F&gt;(ref …)</c>）作为左值或右值使用时的 C# 表达式类型。</summary>
    internal static TypeConstraint? TryByRefCallValueType(SemanticExpression.Call call)
    {
        if (call.Type is not TypeConstraint.ManagedByRef { Type: { } referent } byRef)
        {
            return null;
        }

        if (call.Method is { Name: var unsafeName } unsafeMethod
            && (call.DeclaringInstance ?? unsafeMethod.DeclaringType) is { Namespace: "System.Runtime.CompilerServices" or "Internal.Runtime.CompilerServices", Name: "Unsafe" })
        {
            var isAddLike = unsafeName == "Add"
                || unsafeName.StartsWith("Add`", StringComparison.Ordinal)
                || unsafeName.StartsWith("Add<", StringComparison.Ordinal);
            if (isAddLike && call.Arguments.Length == 2)
            {
                var firstArg = UnwrapAddressOf(call.Arguments[0]);
                while (firstArg is SemanticExpression.Unary { Operator: "address_of" or "byref" or "&" } unaryAddr)
                {
                    firstArg = UnwrapAddressOf(unaryAddr.Operand);
                }

                var hasByRefFirstParam = !call.ParameterTypes.IsDefaultOrEmpty
                    && call.ParameterTypes[0] is TypeConstraint.ManagedByRef byRefParam
                    && (byRefParam.Type is not { } refElemKey || !FullySharedGenericAbi.ContainsMarker(refElemKey.Name));
                var isRefLvalue = hasByRefFirstParam
                    && firstArg is SemanticExpression.Local
                        or SemanticExpression.Parameter
                        or SemanticExpression.ArrayElement
                        or SemanticExpression.Field
                        or SemanticExpression.Call { Type: TypeConstraint.ManagedByRef };
                if (!isRefLvalue)
                {
                    // 非左值首参在 EmitCall 中统一走 `(nint)Unsafe.Add<T>((void*)(nint)ptr, offset)` 重载，C# 返回类型为 nint 而非解引用后的 T！
                    return new TypeConstraint.Integer(64, Signedness.Signed, byRef.Evidence) { IsNativeInteger = true };
                }
            }

            return ValueOf(referent, byRef.Evidence);
        }

        return TryByRefCallValueType(referent, byRef.Evidence);
    }

    internal static TypeConstraint? TryByRefCallValueType(TypeKey referent, EvidenceSet evidence) =>
        referent is { Namespace: "System", Name: "IntPtr" or "UIntPtr" }
        || !referent.Arguments.IsEmpty && !ByRefPointerStorage.IsPointer(referent)
            ? null
            : ByRefParameterAccessFolding.TryPrimitiveView(referent, evidence);

    /// <summary>
    /// 递归把接到枚举目标位（赋值、返回、实参）上的常量选择树（嵌套 <c>ssa.select</c> / <c>cselect</c>）与稠密查表
    /// （<c>const.lookup</c>）的各常量臂重定型为目标枚举，使之直接发射成枚举成员名而非裸整型（避免 CS1503 / CS0029）。
    /// </summary>
    internal SemanticExpression? RetypeEnumTree(SemanticExpression value, TypeConstraint target)
    {
        if (!CSharpLiteralTyping.IsEnumTarget(target, _enums))
        {
            return null;
        }

        var unwrapped = value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
            ? returned
            : value;
        if (unwrapped is SemanticExpression.Constant)
        {
            return null;
        }

        var targetName = CSharpTypeRenderer.RenderName(target);
        return RetypeNode(unwrapped);

        SemanticExpression? RetypeNode(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Constant constant)
            {
                return CSharpLiteralTyping.Retype(constant, target, _enums);
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                } select)
            {
                var left = RetypeNode(whenTrue);
                var right = RetypeNode(whenFalse);
                if (left is not null && right is not null)
                {
                    return select with { Arguments = [condition, left, right], Type = target };
                }

                if (left is not null && CSharpTypeRenderer.RenderName(TypeOf(whenFalse)) == targetName)
                {
                    return select with { Arguments = [condition, left, whenFalse], Type = target };
                }

                if (right is not null && CSharpTypeRenderer.RenderName(TypeOf(whenTrue)) == targetName)
                {
                    return select with { Arguments = [condition, whenTrue, right], Type = target };
                }

                return null;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "const.lookup",
                    Arguments.Length: >= 3
                } lookup)
            {
                var retypedArgs = lookup.Arguments.ToBuilder();
                for (var i = 1; i < retypedArgs.Count; i++)
                {
                    if (RetypeNode(retypedArgs[i]) is { } enumSlot)
                    {
                        retypedArgs[i] = enumSlot;
                    }
                    else
                    {
                        return null;
                    }
                }

                return lookup with { Arguments = retypedArgs.ToImmutable(), Type = target };
            }

            return null;
        }
    }

    private bool EmitsAsBoolean(SemanticExpression value) =>
        CSharpTypeRenderer.RenderName(TypeOf(value)) == "bool"
        || value is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "&&" or "||" }
        || value is SemanticExpression.Unary { Operator: "!" };

    internal ExpressionSyntax? TryEmitBooleanAs(SemanticExpression value, TypeConstraint target)
    {
        var core = value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
            ? returned
            : value;
        if (!EmitsAsBoolean(core)
            || CSharpTypeRenderer.RenderName(target) == "bool")
        {
            return null;
        }

        // 枚举以 metadata 为准：约束上的 Enum 标记可能是错的（Nullable`1 被标成过枚举，写出来是 c ? (Nullable<object>)1 : …）。
        TypeConstraint? arm = target switch
        {
            TypeConstraint.Enum { Type: var key } when _enums is null || _enums.IsEnum(key) => target,
            TypeConstraint.ManagedValue { Type: { } key } when _enums?.IsEnum(key) == true => target,
            TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false } =>
                new TypeConstraint.Integer(32, Signedness.Signed, target.Evidence),
            TypeConstraint.Float => target,
            _ => null
        };
        if (arm is null)
        {
            return null;
        }

        ExpressionSyntax Arm(int bit)
        {
            var constant = new SemanticExpression.Constant(bit, new TypeConstraint.Integer(32, Signedness.Signed, core.Evidence), core.Evidence);
            return Emit(CSharpLiteralTyping.Retype(constant, arm, _enums) ?? constant);
        }

        var condition = Emit(core);
        return SyntaxFactory.ConditionalExpression(
            condition is BinaryExpressionSyntax or ConditionalExpressionSyntax or AssignmentExpressionSyntax
                ? SyntaxFactory.ParenthesizedExpression(condition)
                : condition,
            Arm(1),
            Arm(0));
    }

    /// <summary>
    /// byref 形参写成 <c>out x</c> / <c>ref x</c>。只在实参已经是可赋值位置时才加关键字，
    /// 否则 <c>out FromPointer&lt;T&gt;(addr)</c> 根本不是可赋值位置。
    /// 数组元素（<c>ref tan1[i]</c>）和字段一样是 C# 左值，2020–6000 的
    /// <c>Vector3.OrthoNormalize(ref n, ref t)</c> 就是这个形状。
    ///
    /// <c>out</c> 局部若还没声明，写成 <c>out float enter</c>：C# 把这次调用当成声明点，
    /// 不必再在方法头抬一行 <c>float enter = default(float)</c>。
    /// </summary>
    private ArgumentSyntax EmitArgument(
        SemanticExpression.Call call,
        SemanticExpression argument,
        int index,
        int explicitTypeArgumentCount = 0)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length)
        {
            return EmitCallOrCtorArgument(
                call.ParameterTypes,
                argument,
                index,
                fallbackEmit: () => SyntaxFactory.Argument(AsDeclared(call, argument, index, explicitTypeArgumentCount)));
        }

        return SyntaxFactory.Argument(AsDeclared(call, argument, index, explicitTypeArgumentCount));
    }

    private ArgumentSyntax EmitCallOrCtorArgument(
        ImmutableArray<TypeConstraint> parameterTypes,
        SemanticExpression argument,
        int index,
        Func<ArgumentSyntax> fallbackEmit)
    {
        // in 形参在调用点可以不写 in：实参是变量时照样按只读引用传，不是变量时编译器建只读临时量，被调方看到的值一样。
        // 写了 in 的实参必须是变量且类型完全相同——IR 里的静态「字段」也可能是属性（Vector3.up），`in Vector3.up` 是 CS8156；
        // 源码的调用点也几乎不写 in。按形参的值类型写，不加关键字。
        if (!parameterTypes.IsDefaultOrEmpty
            && index < parameterTypes.Length
            && parameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } readOnly)
        {
            argument = UnwrapAddressOf(argument);
            TypeConstraint inTarget;
            if (readOnly.Type is not { } key)
            {
                inTarget = argument.Type;
            }
            else if (TypeOf(argument) is (TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
                && TypeKeyOf(TypeOf(argument)) is { } argKey
                && TypeKey.SameDefinition(argKey, key))
            {
                inTarget = TypeOf(argument);
            }
            else
            {
                inTarget = ManagedArrayType.ConstraintOf(key, readOnly.Evidence, CSharpCoercion.IsValueType);
            }

            return SyntaxFactory.Argument(AsDeclared(
                parameterTypes.SetItem(index, inTarget),
                argument,
                index));
        }

        // 枚举局部的 value__ 交给整数形参：交出的是这个变量本身（局部已按形参声明成整数，见 DeclaredMemberCollector.ByRefLocal）。
        if (!parameterTypes.IsDefaultOrEmpty
            && index < parameterTypes.Length
            && parameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } integerReferent }
            && argument is SemanticExpression.Field { Key.Name: "value__" }
            && DeclaredMemberCollector.ByRefLocal(argument, integerReferent) is { } enumStorage
            && TypeOf(enumStorage) is TypeConstraint.Integer)
        {
            argument = enumStorage;
        }

        if (!parameterTypes.IsDefaultOrEmpty
            && index < parameterTypes.Length
            && parameterTypes[index] is TypeConstraint.ManagedByRef byRef)
        {
            var unwrapped = UnwrapAddressOf(argument);
            if (unwrapped is SemanticExpression.Local outLocal
                && byRef.Direction == ByRefDirection.Out
                && Declares(outLocal))
            {
                var outDeclType = byRef.Type is { } outKey
                    ? CSharpTypeRenderer.RenderStorage(ManagedArrayType.ConstraintOf(outKey, byRef.Evidence, CSharpCoercion.IsValueType))
                    : CSharpTypeRenderer.RenderStorage(TypeOf(outLocal));
                return SyntaxFactory.Argument(
                    SyntaxFactory.DeclarationExpression(
                        outDeclType,
                        SyntaxFactory.SingleVariableDesignation(
                            SyntaxFactory.Identifier(_names.Local(outLocal)))))
                    .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.OutKeyword));
            }

            if (IsEligibleByRefTarget(unwrapped, byRef))
            {
                var value = unwrapped is SemanticExpression.Field targetField
                    ? EmitField(targetField, isWrite: true)
                    : Emit(unwrapped);
                return SyntaxFactory.Argument(value)
                    .WithRefKindKeyword(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
            }

            // Unity 6000 `[In] ref T` 绑定（如 `Vector2.Normalize(ref Vector2)` 传入右值表达式）
            // 以及单字段值类型闭包（如 `ref __c__DisplayClass` 传入首字段同类型左值 `string[] b`）：
            // C# 12+ 标准 `Unsafe.As<TActual, TExpected>(ref lvalue)` / `Unsafe.AsRef<TExpected>(rvalue)` 既保持精确按引用传递语义，又零残留通过严格编译。
            if (byRef.Direction == ByRefDirection.Ref
                && byRef.Type is { } expectedKey
                && !CSharpTypeRenderer.IsOpenDefinition(byRef)
                && !CSharpCoercion.IsUnboundTypeParameter(expectedKey)
                && CSharpTypeRenderer.IsDirectTypeName(expectedKey)
                && IsNameableHere(expectedKey))
            {
                var targetConstraint = ManagedArrayType.ConstraintOf(expectedKey, byRef.Evidence, CSharpCoercion.IsValueType);
                var expectedTypeSyntax = CSharpTypeRenderer.RenderStorage(targetConstraint);
                var actualType = TypeOf(unwrapped);
                if (IsDirectWritableByRefStorage(unwrapped)
                    && !CSharpTypeRenderer.IsOpenDefinition(actualType)
                    && !(TypeKeyOf(actualType) is { } unboundActual && CSharpCoercion.IsUnboundTypeParameter(unboundActual))
                    && CSharpCoercion.SoleField?.Invoke(expectedKey) is var (_, soleFieldType)
                    && string.Equals(
                        CSharpTypeRenderer.RenderName(actualType),
                        CSharpTypeRenderer.RenderName(soleFieldType),
                        StringComparison.Ordinal))
                {
                    var actualTypeSyntax = CSharpTypeRenderer.RenderStorage(actualType);
                    var lvalueSyntax = unwrapped is SemanticExpression.Field targetField
                        ? EmitField(targetField, isWrite: true)
                        : Emit(unwrapped);
                    var asCall = SyntaxFactory.InvocationExpression(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                            SyntaxFactory.GenericName(
                                SyntaxFactory.Identifier("As"),
                                SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList([actualTypeSyntax, expectedTypeSyntax])))),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.Argument(lvalueSyntax).WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword)))));
                    return SyntaxFactory.Argument(asCall)
                        .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword));
                }

                var coercedValue = AsDeclared(parameterTypes.SetItem(index, targetConstraint), unwrapped, index);
                var asRefCall = SyntaxFactory.InvocationExpression(
                    SyntaxFactory.MemberAccessExpression(
                        SyntaxKind.SimpleMemberAccessExpression,
                        SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                        SyntaxFactory.GenericName(
                            SyntaxFactory.Identifier("AsRef"),
                            SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(expectedTypeSyntax)))),
                    SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(coercedValue))));
                return SyntaxFactory.Argument(asRefCall)
                    .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword));
            }
        }

        return fallbackEmit();
    }

    private bool IsDirectWritableByRefStorage(SemanticExpression target) => target switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.ArrayElement => true,
        SemanticExpression.Field field => CanEmitFieldDirectly(field)
            && !(CSharpNames.BackingProperty(field.Key.Name) is not null && !OwnAccessorField(field))
            && TryProjectExternalPrivateField(field.Key.DeclaringType, field.Key.Name) is null
            && !(!field.IsStatic && CSharpTypeRenderer.IsNullable(field.Key.DeclaringType) && field.Key.Name is "hasValue" or "has_value" or "value")
            && !(!field.IsStatic && Semantics.ArrayAddressing.IsSpanType(field.Key.DeclaringType) && field.Key.Name is "_pointer" or "_length")
            && !(!field.IsStatic && field.Key.Name == "_value" && Semantics.ArrayAddressing.IsByReferenceType(field.Key.DeclaringType)),
        _ => false
    };

    private static SemanticExpression UnwrapAddressOf(SemanticExpression expression)
    {
        while (expression is SemanticExpression.AddressOf addr)
        {
            expression = addr.Target;
        }

        return expression;
    }

    private bool IsEligibleByRefTarget(SemanticExpression target, TypeConstraint.ManagedByRef byRef)
    {
        var isVariable = target switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.ArrayElement => true,
            SemanticExpression.Field field => CanEmitFieldDirectly(field)
                && !(CSharpNames.BackingProperty(field.Key.Name) is not null && !OwnAccessorField(field))
                && TryProjectExternalPrivateField(field.Key.DeclaringType, field.Key.Name) is null
                && !(!field.IsStatic && CSharpTypeRenderer.IsNullable(field.Key.DeclaringType) && field.Key.Name is "hasValue" or "has_value" or "value")
                && !(!field.IsStatic && Semantics.ArrayAddressing.IsSpanType(field.Key.DeclaringType) && field.Key.Name is "_pointer" or "_length")
                && !(!field.IsStatic && field.Key.Name == "_value" && Semantics.ArrayAddressing.IsByReferenceType(field.Key.DeclaringType))
                && !(field.IsStatic && field.Key.Name == "Instance" && field.Key.DeclaringType is { Namespace: "System.Linq", Name: var lo } && lo.StartsWith("EmptyEnumerable", StringComparison.Ordinal)),
            SemanticExpression.Call { Type: TypeConstraint.ManagedByRef } => true,
            _ => false
        };
        if (!isVariable)
        {
            return false;
        }

        if (byRef.Type is not { } expectedKey)
        {
            return true;
        }

        var actualType = TypeOf(target);
        if (target is SemanticExpression.Parameter { Index: -1 }
            && TypeKeyOf(actualType) is { } thisKey
            && (TypeKey.SameDefinition(thisKey, expectedKey)
                // 元数据保留 <Run>d__1，IL2CPP 给同一个 this 的名字是 _Run_d__1。
                || (TypeKey.SameAssemblyOrCoreLib(thisKey.Assembly, expectedKey.Assembly)
                    && thisKey.Arity == expectedKey.Arity
                    && CompilerGeneratedNames.Same(thisKey.FullName, expectedKey.FullName))))
        {
            return true;
        }

        // nint/nuint 与 IntPtr/UIntPtr 对应同一托管类型，ref/out 允许别名，不能按寄存器位宽替换。
        if (actualType is TypeConstraint.Integer { IsNativeInteger: true }
            && ManagedArrayType.KeyOf(actualType) is { } nativeKey)
        {
            return TypeKey.SameDefinition(nativeKey, expectedKey);
        }

        var expectedName = CSharpTypeRenderer.RenderByRefElementName(byRef);
        var actualName = actualType is TypeConstraint.ManagedByRef actualByRef
            ? CSharpTypeRenderer.RenderByRefElementName(actualByRef)
            : CSharpTypeRenderer.RenderName(actualType);
        if (!string.Equals(actualName, expectedName, StringComparison.Ordinal))
        {
            return false;
        }

        if (TypeKeyOf(actualType) is { } actualKey)
        {
            return TypeKeysMatchExactly(actualKey, expectedKey);
        }

        return true;
    }

    private static bool TypeKeysMatchExactly(TypeKey left, TypeKey right)
    {
        if (!string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
            || !string.Equals(left.Name, right.Name, StringComparison.Ordinal)
            || left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!TypeKeysMatchExactly(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static SyntaxKind ByRefKeyword(ByRefDirection direction) =>
        direction switch
        {
            ByRefDirection.Out => SyntaxKind.OutKeyword,
            ByRefDirection.In => SyntaxKind.InKeyword,
            _ => SyntaxKind.RefKeyword
        };

    /// <summary>
    /// 委托 Invoke 按种类写回源码写法：Action/Func/UnityAction 是 <c>handler(args)</c>，
    /// UnityEvent 没有这个语法，只能 <c>handler.Invoke(args)</c>。折叠时常拿不到
    /// <see cref="MethodKey"/>（接收者类型还停在 Unknown），不能因此退化成
    /// <c>CallUnknown("Invoke", …)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitDelegateInvoke(SemanticExpression.Call call)
    {
        if (call.Receiver is not { } receiver || !LooksLikeDelegateInvoke(call, receiver))
        {
            return null;
        }

        var type = TypeKeyOf(TypeOf(receiver)) ?? call.Method?.DeclaringType;
        var arguments = TrimDelegateArguments(call.Arguments, type);
        var target = EmitDelegateReceiver(receiver, type);
        if (type is { } key && DelegateInvokeFolding.PreferCallableSyntax(key, DelegateFacts))
        {
            return SyntaxFactory.InvocationExpression(
                target,
                SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                    arguments.Select((argument, index) =>
                        EmitArgument(call with { Arguments = arguments }, argument, index)))));
        }

        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                target,
                SyntaxFactory.IdentifierName("Invoke")),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                arguments.Select((argument, index) =>
                    EmitArgument(call with { Arguments = arguments }, argument, index)))));
    }

    private bool LooksLikeDelegateInvoke(
        SemanticExpression.Call call,
        SemanticExpression receiver)
    {
        if (IsReflectionOrComponentInvoke(call, receiver))
        {
            return false;
        }

        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (name != "Invoke")
        {
            return false;
        }

        if (call.Dispatch == CallDispatch.Delegate)
        {
            return true;
        }

        var receiverType = TypeKeyOf(TypeOf(receiver));
        if (call.Method is not { } method)
        {
            return receiverType is null
                || DelegateTypes.IsDelegate(receiverType.Value, DelegateFacts);
        }

        return receiverType is { } typed
                && DelegateTypes.IsDelegate(typed, DelegateFacts)
            || DelegateTypes.IsDelegate(method.DeclaringType, DelegateFacts);
    }

    /// <summary>
    /// <c>MethodInfo.Invoke</c> 和 <c>MonoBehaviour.Invoke(string, float)</c> 也叫 Invoke，
    /// 不是委托调用。
    /// </summary>
    private bool IsReflectionOrComponentInvoke(
        SemanticExpression.Call call,
        SemanticExpression receiver)
    {
        var receiverType = TypeKeyOf(TypeOf(receiver)) ?? TypeKeyOf(receiver.Type);
        if (receiverType is { } typed
            && DelegateTypes.IsDelegate(typed, DelegateFacts))
        {
            return false;
        }

        if (IsMethodInfoName(receiverType?.Name))
        {
            return true;
        }

        var declaring = call.Method?.DeclaringType.Name;
        return IsMethodInfoName(declaring)
            || declaring is "MonoBehaviour" or "UnityEngine.MonoBehaviour";
    }

    private static bool IsMethodInfoName(string? name)
    {
        var simple = DelegateInvokeFolding.SimpleTypeName(name);
        return simple is "MethodInfo" or "RuntimeMethodInfo";
    }

    private ExpressionSyntax EmitDelegateReceiver(
        SemanticExpression receiver,
        TypeKey? type)
    {
        // 立即调用的 lambda（`(() => { ... })()`，CS0149）：C# 禁止直接调用无类型 lambda，必须补具体委托类型强转 `((Action)(() => { ... }))()`。
        if (receiver is SemanticExpression.Lambda lambda)
        {
            return SyntaxFactory.ParenthesizedExpression(EmitTypedDelegateLambda(lambda, lambda.DelegateType ?? type));
        }

        if (CanInvokeDirectly(receiver))
        {
            return MemberReceiver(receiver);
        }

        if (type is { } key
            && CSharpTypeRenderer.IsDirectTypeName(key)
            && IsNameableHere(key)
            && NeedsReceiverCast(receiver))
        {
            return ReceiverAs(receiver, key);
        }

        return MemberReceiver(receiver);
    }

    private ExpressionSyntax EmitTypedDelegateLambda(SemanticExpression.Lambda lambda, TypeKey? delegateKey)
    {
        TypeSyntax delegateTypeSyntax;
        if (delegateKey is { } dk
            && CSharpTypeRenderer.IsDirectTypeName(dk)
            && IsNameableHere(dk)
            && !(dk.Namespace == "System" && dk.Name is "Delegate" or "MulticastDelegate" or "Object"))
        {
            delegateTypeSyntax = CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(dk, lambda.Evidence));
        }
        else
        {
            var hasReturn = !IsVoidLikeLambda(lambda);
            var paramTypes = lambda.Parameters
                .Select(p => CSharpTypeRenderer.RenderStorage(p.Type))
                .ToList();
            if (hasReturn)
            {
                var returnType = TryLambdaReturnType(lambda) is { } rt
                    ? CSharpTypeRenderer.RenderStorage(rt)
                    : SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
                paramTypes.Add(returnType);
                delegateTypeSyntax = SyntaxFactory.QualifiedName(
                    SyntaxFactory.IdentifierName("System"),
                    SyntaxFactory.GenericName(SyntaxFactory.Identifier("Func"))
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(paramTypes))));
            }
            else if (paramTypes.Count == 0)
            {
                delegateTypeSyntax = SyntaxFactory.QualifiedName(
                    SyntaxFactory.IdentifierName("System"),
                    SyntaxFactory.IdentifierName("Action"));
            }
            else
            {
                delegateTypeSyntax = SyntaxFactory.QualifiedName(
                    SyntaxFactory.IdentifierName("System"),
                    SyntaxFactory.GenericName(SyntaxFactory.Identifier("Action"))
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(paramTypes))));
            }
        }

        var typedParams = lambda.Parameters.Length > 0
            && lambda.Parameters.All(p => p.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict);
        return SyntaxFactory.CastExpression(
            delegateTypeSyntax,
            SyntaxFactory.ParenthesizedExpression(EmitLambda(lambda, typed: typedParams)));
    }

    private static bool IsVoidLikeLambda(SemanticExpression.Lambda lambda) =>
        TryLambdaReturnType(lambda) is null;

    private static TypeConstraint? TryLambdaReturnType(SemanticExpression.Lambda lambda)
    {
        if (lambda.StructuredBody is { } structured
            && FindReturnType(structured) is { } structuredReturn)
        {
            return structuredReturn;
        }

        foreach (var stmt in lambda.BodyStatements)
        {
            if (stmt is SemanticStatement.Return { Value: { } val })
            {
                return val.Type;
            }
        }

        return null;

        static TypeConstraint? FindReturnType(StructuredStatement statement) => statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } val } } => val.Type,
            StructuredStatement.Block block => block.Statements.Select(FindReturnType).FirstOrDefault(t => t is not null),
            StructuredStatement.If conditional => FindReturnType(conditional.Then)
                ?? (conditional.Else is { } @else ? FindReturnType(@else) : null),
            StructuredStatement.While loop => FindReturnType(loop.Body),
            StructuredStatement.DoWhile loop => FindReturnType(loop.Body),
            StructuredStatement.For loop => FindReturnType(loop.Body),
            StructuredStatement.ForEach loop => FindReturnType(loop.Body),
            StructuredStatement.Using scoped => FindReturnType(scoped.Body),
            StructuredStatement.Switch selection => selection.Cases.Select(c => FindReturnType(c.Body)).FirstOrDefault(t => t is not null)
                ?? FindReturnType(selection.Default),
            StructuredStatement.Try guarded => FindReturnType(guarded.Body)
                ?? FindReturnType(guarded.Handler)
                ?? (guarded.Catches.IsDefaultOrEmpty ? null : guarded.Catches.Select(c => FindReturnType(c.Body)).FirstOrDefault(t => t is not null))
                ?? (guarded.EffectiveFinally is { } fin ? FindReturnType(fin) : null),
            _ => null
        };
    }

    private System.Collections.Immutable.ImmutableArray<SemanticExpression> TrimDelegateArguments(
        System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
        TypeKey? type)
    {
        if (type is null
            || DelegateInvokeFolding.UserArgumentCount(type.Value, DelegateFacts) is not { } count
            || arguments.Length <= count)
        {
            return arguments;
        }

        return arguments[..count];
    }

    /// <summary>
    /// 非虚基类调用。async 的 <c>n__N</c> 包装、以及 IL2CPP 对 <c>base.M()</c> 的
    /// 直接派发，都是这个形状。
    /// </summary>
    private ExpressionSyntax EmitBaseCall(SemanticExpression.Call call, string? accessorName)
    {
        if (CSharpNames.PropertyOf(accessorName, call.Arguments.Length) is { } property)
        {
            return EmitPropertyAccess(call, SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.BaseExpression(),
                SyntaxFactory.IdentifierName(property)));
        }

        var methodName = CSharpNames.MethodIdentifier(call.Method?.Name ?? Tail(call.DisplayName), "UnknownCall");
        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.BaseExpression(),
                MemberName(methodName, call)),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                VisibleArguments(call).Select((argument, index) =>
                    EmitArgument(call, argument, index)))));
    }

    /// <summary>
    /// 接收者压根没定型——SSA 把无关类型并到一处时会落成 <c>object</c>，类型推断彻底失败时
    /// 会落成 <c>void</c>（发射成员声明时又被换回 <c>object</c>）。这两种都写不出成员访问：
    /// <c>object</c> 上没有那个成员，<c>void</c> 更没有。转成被调方法的声明类型才写得出来，
    /// 方法名本身已经确定了那个类型。
    ///
    /// 字段接收者不在此列：字段的类型由类壳里那条声明给出，可能比这里看到的具体得多
    /// （<c>car</c> 声明成 <c>Car</c> 时 <c>.car.transform</c> 编得过），硬转成声明类型反而把
    /// 它钉死在基类上。局部就不一样——它的声明类型就是这里看到的这个。
    /// </summary>
    /// <summary>
    /// 调的是基类上的方法，接收者的静态类型那一层却自己声明了同名同形参个数、不覆盖它的方法（<c>Task&lt;T&gt;.GetAwaiter</c> 隐藏
    /// <c>Task.GetAwaiter</c>）：直接写会绑到派生类那个（返回 <c>TaskAwaiter&lt;object&gt;</c>），源码写的是 <c>((Task)tcs.Task).GetAwaiter()</c>。
    /// </summary>
    private ExpressionSyntax PrepareReceiver(
        SemanticExpression receiver,
        MethodKey method,
        int parameterCount,
        bool isBaseDispatch = false,
        TypeKey? explicitInterface = null)
    {
        if (explicitInterface is { } iface)
        {
            return ReceiverAs(receiver, iface);
        }

        var castDeclaring = NarrowedDeclaringType(receiver, method.DeclaringType);
        return CanInvokeDirectly(receiver, method)
            && !NeedsDeclaringTypeCast(receiver, castDeclaring)
            && !NeedsEnumIntegerCast(receiver, method)
            && !NeedsPrimitiveCast(receiver, method)
            && !NeedsHidingCast(receiver, method, parameterCount, isBaseDispatch)
                ? MemberReceiver(receiver)
                : ReceiverAs(receiver, castDeclaring);
    }

    private bool NeedsHidingCast(SemanticExpression receiver, SemanticExpression.Call call) =>
        call.Method is { } method && NeedsHidingCast(receiver, method, call.Arguments.Length, call.Dispatch == CallDispatch.Base);

    private bool NeedsHidingCast(
        SemanticExpression receiver,
        MethodKey method,
        int parameterCount,
        bool isBaseDispatch) =>
        !isBaseDispatch
        && TypeKeyOf(TypeOf(receiver)) is { } held
        // 按带元数的名字比：SameDefinition 把 Task`1 与 Task 当成同一个定义。
        && !(held.Namespace == method.DeclaringType.Namespace && held.Name == method.DeclaringType.Name)
        && ((_parameterDefaults as IMethodSignatureLookup)?.HiddenBelow(held, method, parameterCount) == true
            // 接口方法、类只显式实现它：经接口调（`((IStylePropertyAnimations)element).Start(…)`，UIElements ComputedStyle 一百八十多处 CS1501）。
            || (_parameterDefaults as IMethodSignatureLookup)?.OnlyExplicitlyImplemented(held, method, parameterCount) == true);

    private static TypeKey NarrowedDeclaringType(SemanticExpression receiver, TypeKey declaring)
    {
        if (declaring.Name.Contains('`', StringComparison.Ordinal)
            && declaring.Arguments.IsDefaultOrEmpty)
        {
            if (TypeKeyOf(receiver.Type) is { Arguments.IsDefaultOrEmpty: false } narrowed
                && narrowed.Namespace == declaring.Namespace
                && narrowed.Name == declaring.Name)
            {
                return narrowed;
            }

            // 一维数组 `T[]` 上调未构造的泛型集合接口成员（如 `ParameterInfo[].get_Count()` 声明在 `ICollection`1` 上）：
            // 用数组元素类型实例化该接口，以便 `NeedsDeclaringTypeCast` 正确发射 `((ICollection<ParameterInfo>)arr).Count` 而非触发 CS0019。
            if (TypeKeyOf(receiver.Type) is { } arrayKey
                && ManagedArrayType.RankOf(arrayKey.Name) == 1
                && declaring.Namespace == "System.Collections.Generic"
                && declaring.Name is "ICollection`1" or "IList`1" or "IReadOnlyCollection`1" or "IReadOnlyList`1" or "IEnumerable`1")
            {
                var elemKey = arrayKey with { Name = arrayKey.Name[..^2] };
                return declaring with { GenericArguments = [elemKey] };
            }
        }

        return declaring;
    }

    private bool NeedsDeclaringTypeCast(SemanticExpression receiver, TypeKey declaring)
    {
        if (IsSystemObjectType(declaring))
        {
            return false;
        }

        if (receiver is not SemanticExpression.Field && NeedsReceiverCast(receiver))
        {
            return true;
        }

        // 一维/多维数组对集合接口（ICollection.Count、IList.Add、ICollection<T>.CopyTo 等）采用显式接口实现：
        // 直接写 `arr.Count` 会撞上 `Enumerable.Count` 扩展方法组（CS0019）或报 CS1061，必须补出 `((ICollection)arr).Count`！
        if (TypeKeyOf(TypeOf(receiver)) is { } arrayHeld
            && ManagedArrayType.IsArray(arrayHeld)
            && declaring.Namespace is "System.Collections" or "System.Collections.Generic"
            && declaring.Name.Length >= 2
            && declaring.Name[0] == 'I'
            && char.IsUpper(declaring.Name[1])
            && !(declaring.Name.Contains('`', StringComparison.Ordinal) && declaring.Arguments.IsDefaultOrEmpty)
            && IsNameableHere(declaring))
        {
            return true;
        }

        // 接收者静态声明为基类或无关接口（如 Serializer 调用 Serializer<T>.ReadValue，或 IEnumerator 调用 IDisposable.Dispose）：
        // C# 要求显式转型 `((Serializer<T>)serializer).ReadValue(...)` / `((IDisposable)enumerator).Dispose()`，否则产生 CS1061。
        // 目标是类时验证严格派生关系（declaring 可赋给 held）；目标是接口且接收者为托管引用类型时，ECMA-334 §10.2.8 允许显式接口转型。
        var receiverType = TypeOf(receiver);
        return TypeKeyOf(receiverType) is { } held
            && !TypeKey.SameDefinition(held, declaring)
            && !(held.Namespace == declaring.Namespace && held.Name == declaring.Name)
            && !(declaring.Name.Contains('`', StringComparison.Ordinal) && declaring.Arguments.IsDefaultOrEmpty)
            && IsNameableHere(declaring)
            && (_parameterDefaults as IInstanceFieldLookup)?.IsAssignableTo(held, declaring) != true
            && CSharpCoercion.TypeHierarchy?.Invoke(held, declaring) != true
            && ((_parameterDefaults as IInstanceFieldLookup)?.IsAssignableTo(declaring, held) == true
                || CSharpCoercion.TypeHierarchy?.Invoke(declaring, held) == true
                || (receiverType is TypeConstraint.ManagedReference
                    && ((_parameterDefaults as IInstanceFieldLookup)?.IsInterface(declaring, _declaringType) == true
                        || (declaring is { Namespace: "System" or "System.Collections" or "System.Collections.Generic", Name.Length: >= 2 }
                            && declaring.Name[0] == 'I'
                            && char.IsUpper(declaring.Name[1])))));
    }

    /// <summary>
    /// 源码是 <c>((E)i).ToString()</c>。接收者在寄存器里是整数，方法却声明在枚举上。
    /// 直接写 <c>i.ToString()</c> 是整数的十进制，不是成员名。
    /// </summary>
    private bool NeedsEnumIntegerCast(SemanticExpression receiver, MethodKey? method) =>
        method is { } key
        && _enums?.IsEnum(key.DeclaringType) == true
        && TypeOf(receiver) is TypeConstraint.Integer { Width: not 1 };

    /// <summary>
    /// 源码是 <c>((ushort)c).ToString("X4")</c>。转换是个空操作，机器码里只剩一次对 <c>UInt16.ToString</c> 的调用，接收者却是 char 变量：
    /// 方法声明在哪个数值类型上就是对哪个调的，写成 <c>c.ToString("X4")</c> 既编不过，换个类型也可能是另一个方法。
    /// </summary>
    private bool NeedsPrimitiveCast(SemanticExpression receiver, MethodKey? method)
    {
        if (method is not { DeclaringType: { Namespace: "System", Name: var declared } })
        {
            return false;
        }

        var bits = declared switch
        {
            "Byte" or "SByte" => 8,
            "Int16" or "UInt16" or "Char" => 16,
            "Int32" or "UInt32" => 32,
            "Int64" or "UInt64" => 64,
            _ => 0
        };
        if (bits == 0)
        {
            return false;
        }

        // 接收者是枚举：源码是 `((int)e).ToString()`（数值），直接写 `e.ToString()` 绑到 Enum.ToString，出来的是成员名——编得过、结果不同。
        // 与上面 NeedsEnumIntegerCast 正好相反的方向。
        if (TypeOf(receiver) is TypeConstraint.Enum
            || TypeOf(receiver) is TypeConstraint.ManagedValue { Type: var held } && _enums?.IsEnum(held) == true)
        {
            return true;
        }

        return TypeOf(receiver) is TypeConstraint.Integer { Width: > 1 } integer
            && (integer.IsCharacter != (declared == "Char")
                || integer.Width != bits
                || integer.Signedness == Signedness.Unsigned && declared[0] != 'U' && declared is not ("Byte" or "Char")
                || integer.Signedness == Signedness.Signed && (declared[0] == 'U' || declared is "Byte" or "Char"));
    }

    private static bool IsSystemObjectType(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && string.Equals(type.Name, "Object", StringComparison.Ordinal);

    private bool CanInvokeDirectly(SemanticExpression receiver, MethodKey? member = null)
    {
        if (receiver is SemanticExpression.Field field && CanEmitFieldDirectly(field))
        {
            return true;
        }

        var type = TypeOf(receiver);
        if (type is TypeConstraint.Float
            || type is TypeConstraint.Integer { Width: > 1 })
        {
            return true;
        }

        // 1 位整数写出来是 bool：除未解析调用外，所有 bool 表达式（字面量 true/false、比较、逻辑非、变量、字段、已解析调用）
        // 在 C# 里都是合法的实例方法接收者（`true.GetHashCode()`、`(count > 0).ToString()`，括号由 EmitReceiver 保证）。
        if (type is TypeConstraint.Integer { Width: 1 }
            && receiver is not SemanticExpression.Call { Method: null })
        {
            return true;
        }

        // 按引用返回的调用（`ref ComputedStyle computedStyle => ref m_Style`）：C# 里它的结果就是那个变量，直接在上面调实例方法
        // （`elements[i].computedStyle.ApplyPropertyAnimation(…)`，方法收到的 this 正是那个地址，ECMA-334 §9.7 / §12.6.2）。
        // 以前接收者写不出类型，整句退成 CallUnknown("ApplyPropertyAnimation", …)。
        if (type is TypeConstraint.ManagedByRef { Type: { } referent }
            && receiver is SemanticExpression.Call { Method: not null } or SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field
            && CSharpTypeRenderer.IsDirectTypeName(referent))
        {
            return true;
        }

        if (type is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var pointee } }
            && CSharpTypeRenderer.IsPointer(type)
            && CSharpTypeRenderer.IsDirectTypeName(pointee))
        {
            return true;
        }

        if (member is { DeclaringType: var declStruct } && IsRawAddressValueTypeReceiver(receiver, declStruct))
        {
            return true;
        }

        if (type is TypeConstraint.ManagedValue managed)
        {
            return CSharpTypeRenderer.IsDirectTypeName(managed.Type);
        }

        if (type is TypeConstraint.Enum enumeration)
        {
            return CSharpTypeRenderer.IsDirectTypeName(enumeration.Type);
        }

        if (type is TypeConstraint.ManagedReference { Type: { } referenceType })
        {
            if (IsSystemObjectType(referenceType))
            {
                return member is { DeclaringType: var dt } && IsSystemObjectType(dt);
            }

            return CSharpTypeRenderer.IsDirectTypeName(referenceType);
        }

        return false;
    }

    /// <summary>
    /// 接收者只知道是个引用（写出来就是 <c>object</c>）时，能不能靠一次转换把调用写成
    /// <c>((T)x).M()</c>。直接派发到 <c>T::M</c> 就意味着接收者是个 <c>T</c>，而从
    /// <c>object</c> 转到任何类型都是合法 C#——比整句退化成占位调用离源码近得多。
    ///
    /// <c>void</c> 也算：类型推断彻底失败时会落到它上面，发射成员声明时又被换回
    /// <c>object</c>，所以编译器看到的和这里一样是个没有成员的类型。
    /// </summary>
    private SemanticExpression UnwrapTypedPointerReceiver(SemanticExpression receiver)
    {
        var current = receiver;
        for (var depth = 0; depth < 4; depth++)
        {
            if (TypeOf(current) is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue } ptr
                && CSharpTypeRenderer.IsPointer(ptr))
            {
                return current;
            }

            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "copy" or "zero_extend" or "sign_extend" or "pointer_to_int" or "int_to_pointer",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            break;
        }

        return TypeOf(current) is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue } unwrappedPtr
            && CSharpTypeRenderer.IsPointer(unwrappedPtr)
                ? current
                : receiver;
    }

    private bool IsRawAddressValueTypeReceiver(SemanticExpression receiver, TypeKey declaringType)
    {
        var recvType = TypeOf(receiver);
        if (recvType is not TypeConstraint.Integer { Width: 64 }
            && !(recvType is TypeConstraint.NativePointer && !CSharpTypeRenderer.IsPointer(recvType)))
        {
            return false;
        }

        if (CSharpCoercion.IsValueType?.Invoke(declaringType) != true
            || _enums?.IsEnum(declaringType) == true
            || CSharpCoercion.IsEnumType?.Invoke(declaringType) == true
            || !IsNameableHere(declaringType)
            || !CSharpTypeRenderer.IsDirectTypeName(declaringType))
        {
            return false;
        }

        return UnmanagedPointerTyping.IsElement(new TypeConstraint.ManagedValue(declaringType, receiver.Evidence));
    }

    private bool NeedsReceiverCast(SemanticExpression receiver) =>
        CSharpTypeRenderer.RenderName(TypeOf(receiver)) is "object" or "void";

    /// <summary>
    /// 这个类型名在当前文件里写出来指的是不是它自己。编译器生成的嵌套类型在 script.json 里
    /// 把外层类型放在命名空间位，发射出来就成了一个同名命名空间；此时 <c>(CardsObject)x</c>
    /// 指到的是那个命名空间（CS0118），只能退回占位调用。
    /// </summary>
    private bool IsNameableHere(TypeKey type) =>
        _declaringType?.Namespace is not { Length: > 0 } enclosing
        || !enclosing.Equals(type.FullName, StringComparison.Ordinal)
            && !enclosing.StartsWith(type.FullName + ".", StringComparison.Ordinal);

    private ExpressionSyntax ReceiverAs(SemanticExpression receiver, TypeKey type)
    {
        var renderedReceiver = MemberReceiver(receiver);
        ExpressionSyntax unwrapped = renderedReceiver;
        while (unwrapped is ParenthesizedExpressionSyntax paren)
        {
            unwrapped = paren.Expression;
        }

        // C# 9+ 目标定型条件表达式：对 `(TargetType)(cond ? a : b)` 先锚定到接收者静态类型（或 object），防止触发 CS0029。
        if (unwrapped is ConditionalExpressionSyntax)
        {
            var anchorType = TypeOf(receiver) is TypeConstraint.ManagedReference { Type: { } held } && IsNameableHere(held)
                ? CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(held, receiver.Evidence))
                : SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
            renderedReceiver = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(anchorType, renderedReceiver));
        }

        return SyntaxFactory.ParenthesizedExpression(
            SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(
                    new TypeConstraint.ManagedReference(type, receiver.Evidence)),
                renderedReceiver));
    }

    /// <summary>
    /// Clang 将两路互不兼容兄弟子类（如 <c>NavigableElement</c> 与 <c>UINavigationController</c>）上碰巧具有相同 vtable 槽偏移的同名虚方法调用
    /// 经 <c>csel</c> 尾合并为单次虚调用时，拆回两路各自的接收者调用，彻底消除非法兄弟强转与运行时 <c>InvalidCastException</c>。
    /// </summary>
    internal bool TrySplitIncompatibleSelectReceiverCall(
        SemanticExpression.Call call,
        out SemanticExpression condition,
        out SemanticExpression.Call whenTrueCall,
        out SemanticExpression.Call whenFalseCall)
    {
        condition = null!;
        whenTrueCall = null!;
        whenFalseCall = null!;
        if (call.Dispatch == CallDispatch.Base
            || call.Method is not { Name: not ".ctor" } method
            || call.Receiver is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var cond, var armTrue, var armFalse]
            })
        {
            return false;
        }

        var hierarchy = _parameterDefaults as IInstanceFieldLookup;
        if (hierarchy?.IsInterface(method.DeclaringType, _declaringType) == true)
        {
            return false;
        }

        SemanticExpression PeelArmCast(SemanticExpression arm)
        {
            while (arm is SemanticExpression.Unary { Operator: "cast" or "as", Operand: var inner }
                && TypeOf(inner) is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } innerKey }
                && !IsSystemObjectType(innerKey))
            {
                arm = inner;
            }

            return arm;
        }

        armTrue = PeelArmCast(armTrue);
        armFalse = PeelArmCast(armFalse);

        bool IsIncompatibleSibling(SemanticExpression arm, out TypeKey armKey)
        {
            armKey = default;
            if (TypeKeyOf(TypeOf(arm)) is not { Name.Length: > 0 } key || IsSystemObjectType(key))
            {
                return false;
            }

            armKey = key;
            if (TypeKey.SameDefinition(key, method.DeclaringType))
            {
                return false;
            }

            var armToDecl = hierarchy?.IsAssignableTo(key, method.DeclaringType, _declaringType)
                ?? CSharpCoercion.TypeHierarchy?.Invoke(key, method.DeclaringType);
            var declToArm = hierarchy?.IsAssignableTo(method.DeclaringType, key, _declaringType)
                ?? CSharpCoercion.TypeHierarchy?.Invoke(method.DeclaringType, key);
            return armToDecl == false && declToArm == false;
        }

        var trueIncompat = IsIncompatibleSibling(armTrue, out var trueKey);
        var falseIncompat = IsIncompatibleSibling(armFalse, out var falseKey);
        if (!trueIncompat && !falseIncompat)
        {
            return false;
        }

        var trueMethod = trueIncompat ? method with { DeclaringType = trueKey, Token = null } : method;
        var falseMethod = falseIncompat ? method with { DeclaringType = falseKey, Token = null } : method;
        condition = cond;
        whenTrueCall = call with { Receiver = armTrue, Method = trueMethod };
        whenFalseCall = call with { Receiver = armFalse, Method = falseMethod };
        return true;
    }

    /// <summary>
    /// 完全共享的泛型方法调同类的泛型方法，rgctx 里只有 MethodInfo、说不出 T 是谁（<c>ListenButton&lt;T&gt;(button, action, p)</c>）。
    /// 形参里提到了类型形参时源码本来就不用写实参，由 C# 推断。
    /// 调用带着 usage 说的实例、签名已经按它代换过的也一样：推断不出的那些，代换时已经把实参写到方法键上了
    /// （见 GenericReceiverSignatureTyping.WithUsageInstance），留着裸名字的都是推断得出的。
    /// </summary>
    private static bool HasInferableTypeArguments(SemanticExpression.Call call) =>
        call.Method is { GenericArity: > 0, IsConstructed: false, Name: not (".ctor" or ".cctor") } method
        && CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType)
        && !call.ParameterTypes.IsDefaultOrEmpty
        && (call.ParameterTypes.Any(MentionsTypeParameter) || call.UsageInstance is { IsConstructed: true });

    private static bool MentionsTypeParameter(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => MentionsTypeParameter(key),
        TypeConstraint.ManagedValue { Type: var key } => MentionsTypeParameter(key),
        TypeConstraint.ManagedByRef { Type: { } key } => MentionsTypeParameter(key),
        _ => false
    };

    private static bool MentionsTypeParameter(TypeKey key) =>
        SharedGenericUseFolding.IsTypeParameter(key) || key.Arguments.Any(MentionsTypeParameter);

    private static bool CanEmitMethodDirectly(MethodKey method) =>
        (method.GenericArity == 0 || method.IsConstructed)
        // 构造器不是成员调用：il2cpp 把 `new T(x)` 拆成"先分配对象、再拿它调 .ctor"，
        // 写成 `x._ctor()` 既编不过也不像源码。等把这一对认成 NewObject 再说。
        && method.Name is not (".ctor" or ".cctor")
        && CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType);

    /// <summary>
    /// 方法 inst 已落地时写成 <c>GetComponent&lt;T&gt;</c>。哪个实参写不出直接类型名
    /// 就退回裸名字，不编出 <c>GetComponent&lt;object&gt;</c> 这种假实例化。
    /// script.json 直接在方法名末尾写出的泛型实参（如 <c>GetStorageDataType&lt;Color&gt;</c>）在实参无法从参数推断时
    /// 同样补回类型实参列表，避免省掉后产生 CS0411。
    /// </summary>
    private SimpleNameSyntax MemberName(string member, SemanticExpression.Call call)
    {
        if (call.Method is not { } method)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        if (method.IsConstructed)
        {
            var arguments = method.Arguments
                .Select(argument => QueryTypeArgument(member, argument))
                .ToArray();

            // 真实元数据签名索引确认该方法定义（在该形参个数下）泛型元数为 0 时，绝不可把类型泛型实参误发成方法泛型实参（CS0308）。
            // 但若调用已明确证明泛型实参（如同为 1 参的 Unsafe.As<T>(object) 与 Unsafe.As<TFrom, TTo>(ref TFrom)），
            // 不可被同名同形参数但不同泛型元数的另一重载覆写。
            var hasProvenMethodArity = call.GenericArgumentsProven && method.GenericArity > 0 && method.GenericArity == arguments.Length;
            var declaredArity = hasProvenMethodArity
                ? method.GenericArity
                : (_parameterDefaults as IMethodSignatureLookup)?.DeclaredGenericArity(method, call.Arguments.Length);
            if (!hasProvenMethodArity
                && (declaredArity == 0
                    || (declaredArity is null && method.GenericArity == 0 && (method.Token is not null || method.DeclaringType.IsConstructed))))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 泛型方法元数据已知泛型元数时，绝不发射与声明元数不匹配的部分类型实参列表（杜绝 CS0305）。
            var expectedArity = hasProvenMethodArity ? method.GenericArity : (declaredArity ?? method.GenericArity);
            if (expectedArity > 0 && arguments.Length != expectedArity)
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 证明过的实例里 object 就是 object；只有按共享实现反查出来的 object 才可能是擦除。
            // 没有实参的调用（Array.Empty）或含仅出现在返回类型上的泛型形参（无法从调用实参推断，如 LinqExtensions.Convert<T, U>(item)），
            // 裸名字必定触发 CS0411，必须保留类型实参列表！
            var visibleCountForConstructed = VisibleArguments(call).Count();
            var cannotInferFromArgs = call.Arguments.IsDefaultOrEmpty
                || visibleCountForConstructed == 0
                || arguments.Length > visibleCountForConstructed
                || (_parameterDefaults as IMethodSignatureLookup)?.TryGetInferenceSlots(
                    method,
                    call.Arguments.Length,
                    visibleCountForConstructed,
                    out _) == false;
            if (!arguments.All(argument => CanEmitTypeArgument(argument) || (call.GenericArgumentsProven || cannotInferFromArgs) && IsObject(argument)))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            if (arguments.Any(IsObject)
                && _genericConstraints is not null
                && !_genericConstraints.SatisfiesMethodTypeArguments(method, [.. arguments], _declaringType))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 完全共享泛型体中转发自身开放类型形参的静态调用（如 `UniTask.WhenAll(tasks.Item1, ...)` / `ApplyTo(getter, setter, ...)`）：
            // 若所有类型实参均为开放形参且可由非空实参完全推断（含嵌套在构造泛型形参如 DOGetter<T> / ABSTweenPlugin<T, T1, T2> 中的类型形参），保持惯用裸名。
            if (call.Receiver is null
                && visibleCountForConstructed > 0
                && arguments.All(SharedGenericUseFolding.IsTypeParameter)
                && (!cannotInferFromArgs
                    || (_parameterDefaults as IMethodSignatureLookup)?.CanInferOpenTypeArguments(
                        method,
                        call.Arguments.Length,
                        visibleCountForConstructed) == true)
                && !VisibleArguments(call).Any(arg =>
                    arg is SemanticExpression.Constant { Value: null }
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" }))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            return SyntaxFactory.GenericName(member)
                .WithTypeArgumentList(
                    SyntaxFactory.TypeArgumentList(
                        SyntaxFactory.SeparatedList(
                            arguments.Select(argument =>
                                CSharpTypeRenderer.Render(
                                    new TypeConstraint.ManagedReference(
                                        argument,
                                        call.Evidence))))));
        }

        var printed = CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, method.DeclaringType.Assembly);
        if (printed.IsDefaultOrEmpty)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        var printedArgs = printed
            .Select(argument => QueryTypeArgument(member, argument))
            .ToArray();
        if (!printedArgs.All(argument =>
                CanEmitTypeArgument(argument)
                && argument.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)))
        {
            return SyntaxFactory.IdentifierName(member);
        }

        // 所有类型形参都能从调用实参推断出来的静态调用保持惯用裸名；推断不出来的（如 0 参 `GetStorageDataType<Color>()`）必须写出类型实参。
        var constructed = method with { Name = member, GenericArguments = [.. printedArgs] };
        var visibleCount = VisibleArguments(call).Count();
        if (call.Receiver is null
            && visibleCount > 0
            && (_parameterDefaults as IMethodSignatureLookup)?.TryGetInferenceSlots(
                constructed,
                call.Arguments.Length,
                visibleCount,
                out _) == true)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        return SyntaxFactory.GenericName(member)
            .WithTypeArgumentList(
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SeparatedList(
                        printedArgs.Select(argument =>
                            CSharpTypeRenderer.Render(
                                new TypeConstraint.ManagedReference(
                                    argument,
                                    call.Evidence))))));
    }

    /// <summary>
    /// <c>GetComponents&lt;T&gt;</c> 返回 <c>T[]</c>。T 被收成返回类型时不要写成
    /// <c>GetComponents&lt;object[]&gt;</c>。
    /// </summary>
    private static TypeKey QueryTypeArgument(string member, TypeKey argument)
    {
        if (!SharedGenericUseFolding.IsArrayReturningQuery(member)
            || !argument.Name.EndsWith("[]", StringComparison.Ordinal)
            || argument.Name.Length <= 2)
        {
            return argument;
        }

        return argument with { Name = argument.Name[..^2] };
    }

    private static bool IsObject(TypeKey argument) =>
        argument is { Namespace: "System", Name: "Object", GenericArguments.IsDefaultOrEmpty: true };

    private static bool CanEmitTypeArgument(TypeKey argument)
    {
        if (string.Equals(argument.Namespace, "System", StringComparison.Ordinal)
            && string.Equals(argument.Name, "Object", StringComparison.Ordinal))
        {
            return false;
        }

        var rendered = CSharpTypeRenderer.RenderName(
            new TypeConstraint.ManagedReference(argument, EvidenceSet.Empty));
        return rendered != "object"
            || string.Equals(argument.Name, "Object", StringComparison.Ordinal);
    }
}
