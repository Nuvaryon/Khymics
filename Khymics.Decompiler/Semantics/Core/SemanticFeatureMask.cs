using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义方法特征位集（单趟 O(N) 线性扫描）：
/// 供语义分析管线以 O(1) 判定是否跳过目标 IR 构造根本不存在的重型折叠趟
/// （例如不含 Unity 数学类型时跳过 Quaternion/Vector3/Ray 趟、不含异常与落地点时跳过 EH/LandingPad 趟、
/// 不含间接/未知调用时跳过 VirtualDispatchFolding、单基本块方法跳过多块 CFG 趟）。
/// 每个位均为保守上界（绝不漏报）：仅当该构造在整份方法体中完全不可能出现时才置 0。
/// </summary>
[Flags]
public enum SemanticFeatureMask : ulong
{
    None = 0,

    /// <summary>含浮点类型、浮点/SIMD/位切片原语或 Math/MathF/Mathf 数学调用。</summary>
    HasFloatOrSimd = 1UL << 0,

    /// <summary>引用了 UnityEngine / Unity.Mathematics 或 Vector*/Quaternion/Ray/Plane/Color/Matrix/Mathf 类型。</summary>
    HasUnityMathTypes = 1UL << 1,

    /// <summary>含异常落地点、Throw、Rethrow、ExceptionNew 或 C++ EH/Catch 助手调用。</summary>
    HasExceptions = 1UL << 2,

    /// <summary>含 Lambda、DisplayClass/&lt;&gt;c、Delegate/Action/Func/Callback、metadata.method 或间接/未知调用。</summary>
    HasClosuresOrDelegates = 1UL << 3,

    /// <summary>含异步/迭代器状态机（&lt;…&gt;d__/MoveNext/Awaiter/Yield）或 Enumerator/IEnumerator 枚举协议。</summary>
    HasStateMachineOrEnumerator = 1UL << 4,

    /// <summary>含泛型上下文、RGCTX、FGS（__Il2CppFullySharedGeneric）、runtime.methodinfo 或受限/共享泛型协议。</summary>
    HasSharedOrFgsGeneric = 1UL << 5,

    /// <summary>含 call.indirect / call.unknown / il2cpp.* / runtime.* / metadata.* / got.* 或具 RuntimeOperation 原语。</summary>
    HasIndirectOrUnknownCall = 1UL << 6,

    /// <summary>含任意未解 load.*（load.unknown / load.compound / load.compound_part / load.register_lane 等）。</summary>
    HasUnresolvedLoad = 1UL << 7,

    /// <summary>含任意未解 store.* / StoreIntrinsic 或 memcpy/memmove/memset 原语。</summary>
    HasUnresolvedStore = 1UL << 8,

    /// <summary>含栈帧指针（sp/x29/fp）、StackAlloc、AddressOf、Dereference、ManagedByRef、ptr.add 或 writeback。</summary>
    HasFrameAddress = 1UL << 9,

    /// <summary>含复合/通道/位域原语（load/store.compound*、register_lane、arm64.bfi/ubfx/sbfx/ins/dup/ext/zip/uzp 等）。</summary>
    HasCompoundOrLane = 1UL << 10,

    /// <summary>含数组、NewArray、ArrayElement、Span/ReadOnlySpan/NativeArray 或 List/Dictionary/Collection 类型。</summary>
    HasArraysOrCollections = 1UL << 11,

    /// <summary>含装箱/拆箱/类型句柄/类型检查（Box/Unbox/IsInst/CastClass/TypeHandle/metadata.type/as/is）。</summary>
    HasBoxOrTypeHandle = 1UL << 12,

    /// <summary>方法包含多于 1 个基本块（单块方法可直接跳过所有多块 CFG/φ/边拆分趟）。</summary>
    HasMultiBlock = 1UL << 13,
}

/// <summary>
/// 单趟 O(N) 特征位集扫描器。无共享可变状态，完全线程安全。
/// </summary>
public static class SemanticFeatureScanner
{
    public static SemanticFeatureMask Compute(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var mask = SemanticFeatureMask.None;
        if (method.Blocks.Count > 1)
        {
            mask |= SemanticFeatureMask.HasMultiBlock;
        }

        if (FullySharedGenericAbi.IsFullySharedGeneric(method)
            || method.Method.GenericArity > 0
            || !method.Method.GenericArguments.IsDefaultOrEmpty
            || !method.Method.DeclaringType.Arguments.IsDefaultOrEmpty
            || method.Method.DeclaringType.Name.Contains('`', StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
        }

        ScanTypeKey(method.Method.DeclaringType, ref mask);
        ScanMethodName(method.Method.Name, ref mask);
        ScanType(method.ReturnType, ref mask);
        if (!method.Parameters.IsDefaultOrEmpty)
        {
            for (var i = 0; i < method.Parameters.Length; i++)
            {
                ScanType(method.Parameters[i].Type, ref mask);
            }
        }

        var stack = new Stack<SemanticExpression>(32);
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                mask |= SemanticFeatureMask.HasExceptions;
            }

            var statements = block.Statements;
            if (statements.IsDefaultOrEmpty)
            {
                continue;
            }

            for (var s = 0; s < statements.Length; s++)
            {
                PushStatementRoots(statements[s], stack, ref mask);
                while (stack.Count > 0)
                {
                    var expr = stack.Pop();
                    ScanExpression(expr, stack, ref mask);
                }
            }
        }

        return mask;
    }

    private static void PushStatementRoots(
        SemanticStatement statement,
        Stack<SemanticExpression> stack,
        ref SemanticFeatureMask mask)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                stack.Push(assign.Value);
                stack.Push(assign.Target);
                break;
            case SemanticStatement.Expression expression:
                stack.Push(expression.Value);
                break;
            case SemanticStatement.Return { Value: { } value }:
                stack.Push(value);
                break;
            case SemanticStatement.Throw thrown:
                mask |= SemanticFeatureMask.HasExceptions;
                if (!thrown.IsRethrow && thrown.Value is not null)
                {
                    stack.Push(thrown.Value);
                }

                break;
            case SemanticStatement.StoreIntrinsic store:
                mask |= SemanticFeatureMask.HasUnresolvedStore;
                ScanIntrinsicName(store.Name, null, ref mask);
                if (!store.Arguments.IsDefaultOrEmpty)
                {
                    for (var i = store.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(store.Arguments[i]);
                    }
                }

                break;
            case SemanticStatement.ConditionalBranch branch:
                stack.Push(branch.Condition);
                break;
            case SemanticStatement.IndirectBranch indirect:
                stack.Push(indirect.Target);
                break;
        }
    }

    private static void ScanExpression(
        SemanticExpression expression,
        Stack<SemanticExpression> stack,
        ref SemanticFeatureMask mask)
    {
        ScanType(expression.Type, ref mask);

        switch (expression)
        {
            case SemanticExpression.Local local:
                if (local.PreferredName is { Length: > 0 } localName
                    && (TargetAbiDescriptor.Aapcs64.IsStackPointerRegister(localName)
                        || localName.Equals("fp", StringComparison.OrdinalIgnoreCase)
                        || localName.Equals("rsp", StringComparison.OrdinalIgnoreCase)
                        || localName.Equals("rbp", StringComparison.OrdinalIgnoreCase)))
                {
                    mask |= SemanticFeatureMask.HasFrameAddress;
                }

                break;

            case SemanticExpression.Constant constant:
                if (constant.Value is float or double)
                {
                    mask |= SemanticFeatureMask.HasFloatOrSimd;
                }

                break;

            case SemanticExpression.Field field:
                ScanTypeKey(field.Key.DeclaringType, ref mask);
                ScanMemberName(field.Key.Name, ref mask);
                if (field.Receiver is not null)
                {
                    stack.Push(field.Receiver);
                }

                break;

            case SemanticExpression.Binary binary:
                if (IsFloatOperator(binary.Operator))
                {
                    mask |= SemanticFeatureMask.HasFloatOrSimd;
                }
                else if (binary.Operator is "+" or "add" or "-" or "sub"
                    && (IsAddressArithmeticType(binary.Left.Type)
                        || IsAddressArithmeticType(binary.Right.Type)
                        || IsAddressArithmeticType(binary.Type)))
                {
                    // 对象/值类型指针加减常量（如状态机展开后的 `this + 40L`）属于内部字段取址算术，
                    // 必须点亮 HasFrameAddress 以放行 ByRefFieldAddressFolding 与地址折叠趟。
                    mask |= SemanticFeatureMask.HasFrameAddress;
                }

                stack.Push(binary.Right);
                stack.Push(binary.Left);
                break;

            case SemanticExpression.Unary unary:
                if (unary.Operator is "as" or "is")
                {
                    mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
                }
                else if (IsFloatOperator(unary.Operator))
                {
                    mask |= SemanticFeatureMask.HasFloatOrSimd;
                }

                stack.Push(unary.Operand);
                break;

            case SemanticExpression.Call call:
                if (call.IsFullySharedCallee || call.HasSharedGenericPointerParams)
                {
                    mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
                }
                if (call.Method is { } callee)
                {
                    ScanTypeKey(callee.DeclaringType, ref mask);
                    ScanMethodName(callee.Name, ref mask);
                    if (callee.GenericArity > 0 || !callee.GenericArguments.IsDefaultOrEmpty)
                    {
                        mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
                        if (!callee.GenericArguments.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < callee.GenericArguments.Length; i++)
                            {
                                ScanTypeKey(callee.GenericArguments[i], ref mask);
                            }
                        }
                    }
                }

                if (call.DisplayName is { Length: > 0 } display)
                {
                    ScanMethodName(display, ref mask);
                }

                if (!call.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < call.ParameterTypes.Length; i++)
                    {
                        ScanType(call.ParameterTypes[i], ref mask);
                    }
                }

                if (call.HiddenMethodInfo is not null)
                {
                    mask |= SemanticFeatureMask.HasSharedOrFgsGeneric | SemanticFeatureMask.HasIndirectOrUnknownCall;
                    stack.Push(call.HiddenMethodInfo);
                }

                if (call.StructureReturn is not null)
                {
                    mask |= SemanticFeatureMask.HasFrameAddress;
                    stack.Push(call.StructureReturn);
                }

                if (call.Receiver is not null)
                {
                    stack.Push(call.Receiver);
                }

                if (!call.Arguments.IsDefaultOrEmpty)
                {
                    for (var i = call.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(call.Arguments[i]);
                    }
                }

                break;

            case SemanticExpression.RuntimeIntrinsic intrinsic:
                ScanIntrinsicName(intrinsic.Name, intrinsic.Operation, ref mask);
                if (intrinsic.StructureReturn is not null)
                {
                    mask |= SemanticFeatureMask.HasFrameAddress;
                    stack.Push(intrinsic.StructureReturn);
                }

                if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                {
                    mask |= SemanticFeatureMask.HasFloatOrSimd;
                    for (var i = intrinsic.FloatRegisters.Length - 1; i >= 0; i--)
                    {
                        stack.Push(intrinsic.FloatRegisters[i]);
                    }
                }

                if (!intrinsic.Arguments.IsDefaultOrEmpty)
                {
                    for (var i = intrinsic.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(intrinsic.Arguments[i]);
                    }
                }

                break;

            case SemanticExpression.NewObject allocation:
                if (allocation.Arguments.Length is 2 or 3)
                {
                    mask |= SemanticFeatureMask.HasClosuresOrDelegates;
                }

                ScanTypeKey(allocation.ObjectType, ref mask);
                if (!allocation.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < allocation.ParameterTypes.Length; i++)
                    {
                        ScanType(allocation.ParameterTypes[i], ref mask);
                    }
                }

                if (!allocation.Arguments.IsDefaultOrEmpty)
                {
                    for (var i = allocation.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(allocation.Arguments[i]);
                    }
                }

                break;

            case SemanticExpression.NewArray allocation:
                mask |= SemanticFeatureMask.HasArraysOrCollections;
                ScanTypeKey(allocation.ElementType, ref mask);
                foreach (var lengthExpr in allocation.Lengths)
                {
                    stack.Push(lengthExpr);
                }

                if (!allocation.Elements.IsDefaultOrEmpty)
                {
                    for (var i = allocation.Elements.Length - 1; i >= 0; i--)
                    {
                        stack.Push(allocation.Elements[i]);
                    }
                }

                break;

            case SemanticExpression.Lambda lambda:
                mask |= SemanticFeatureMask.HasClosuresOrDelegates;
                if (lambda.StructuredBody is { } structured
                    && StructuredBodyBridge.Adapter is { } adapter)
                {
                    foreach (var root in adapter.DirectRoots(structured))
                    {
                        stack.Push(root);
                    }
                }
                else
                {
                    foreach (var bodyStmt in lambda.BodyStatements)
                    {
                        PushStatementRoots(bodyStmt, stack, ref mask);
                    }
                }

                break;

            case SemanticExpression.Await awaitExpr:
                mask |= SemanticFeatureMask.HasStateMachineOrEnumerator;
                stack.Push(awaitExpr.Expression);
                break;

            case SemanticExpression.ArrayElement element:
                mask |= SemanticFeatureMask.HasArraysOrCollections;
                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    for (var i = element.ExtraIndices.Length - 1; i >= 0; i--)
                    {
                        stack.Push(element.ExtraIndices[i]);
                    }
                }

                if (element.Second is not null)
                {
                    stack.Push(element.Second);
                }

                stack.Push(element.Index);
                stack.Push(element.Array);
                break;

            case SemanticExpression.StackAlloc stackAlloc:
                mask |= SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasSharedOrFgsGeneric;
                ScanType(stackAlloc.ElementType, ref mask);
                stack.Push(stackAlloc.Count);
                break;

            case SemanticExpression.Dereference deref:
                mask |= SemanticFeatureMask.HasFrameAddress;
                stack.Push(deref.Pointer);
                break;

            case SemanticExpression.AddressOf addr:
                mask |= SemanticFeatureMask.HasFrameAddress;
                stack.Push(addr.Target);
                break;
        }
    }

    private static void ScanIntrinsicName(string name, RuntimeOperation? operation, ref SemanticFeatureMask mask)
    {
        if (operation is { } op)
        {
            mask |= SemanticFeatureMask.HasIndirectOrUnknownCall;
            switch (op)
            {
                case RuntimeOperation.Box or RuntimeOperation.Unbox or RuntimeOperation.BoxUnbox
                    or RuntimeOperation.IsInst or RuntimeOperation.IsInstRuntime or RuntimeOperation.CastClass
                    or RuntimeOperation.IsAssignableFrom or RuntimeOperation.TypeInit:
                    mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
                    break;
                case RuntimeOperation.ExceptionNew or RuntimeOperation.Throw
                    or RuntimeOperation.Terminate or RuntimeOperation.UnwindResume:
                    mask |= SemanticFeatureMask.HasExceptions;
                    break;
                case RuntimeOperation.ArrayNew or RuntimeOperation.ArrayStoreCheck or RuntimeOperation.ArrayElementLoad:
                    mask |= SemanticFeatureMask.HasArraysOrCollections;
                    break;
                case RuntimeOperation.ConstrainedCall or RuntimeOperation.ConstrainedCallData
                    or RuntimeOperation.StaticConstrainedCallData or RuntimeOperation.Rgctx
                    or RuntimeOperation.FieldData:
                    mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
                    break;
                case RuntimeOperation.Delegate or RuntimeOperation.DelegateInvoke:
                    mask |= SemanticFeatureMask.HasClosuresOrDelegates;
                    break;
                case RuntimeOperation.FloatAggregateMultiply:
                    mask |= SemanticFeatureMask.HasFloatOrSimd | SemanticFeatureMask.HasUnityMathTypes;
                    break;
            }
        }

        if (string.IsNullOrEmpty(name))
        {
            return;
        }

        if (name.StartsWith("load.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasUnresolvedLoad;
            if (name is "load.compound" or "load.compound_part" or "load.register_lane")
            {
                mask |= SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasFloatOrSimd;
            }

            return;
        }

        if (name.StartsWith("store.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasUnresolvedStore;
            if (name == "store.compound")
            {
                mask |= SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasFloatOrSimd;
            }

            return;
        }

        if (name.StartsWith("call.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasClosuresOrDelegates;
            return;
        }

        if (name.StartsWith("metadata.", StringComparison.Ordinal) || name.StartsWith("got.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasBoxOrTypeHandle;
            if (name.StartsWith("metadata.method:", StringComparison.Ordinal))
            {
                mask |= SemanticFeatureMask.HasClosuresOrDelegates | SemanticFeatureMask.HasSharedOrFgsGeneric;
            }
            else if (name.StartsWith("metadata.rgctx:", StringComparison.Ordinal))
            {
                mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
            }

            if (name.Contains("UnityEngine.", StringComparison.Ordinal)
                || name.Contains("Vector", StringComparison.Ordinal)
                || name.Contains("Quaternion", StringComparison.Ordinal))
            {
                mask |= SemanticFeatureMask.HasUnityMathTypes;
            }

            if (name.Contains("DisplayClass", StringComparison.Ordinal) || name.Contains("<>c", StringComparison.Ordinal))
            {
                mask |= SemanticFeatureMask.HasClosuresOrDelegates;
            }

            if (name.Contains("d__", StringComparison.Ordinal) || name.Contains("Enumerator", StringComparison.Ordinal))
            {
                mask |= SemanticFeatureMask.HasStateMachineOrEnumerator;
            }

            return;
        }

        if (name.StartsWith("il2cpp.", StringComparison.Ordinal) || name.StartsWith("runtime.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasIndirectOrUnknownCall;
            if (name.Contains("rgctx", StringComparison.OrdinalIgnoreCase)
                || name.Contains("methodinfo", StringComparison.OrdinalIgnoreCase)
                || name.Contains("constrained", StringComparison.OrdinalIgnoreCase)
                || name.Contains("generic", StringComparison.OrdinalIgnoreCase))
            {
                mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
            }

            if (name.Contains("box", StringComparison.OrdinalIgnoreCase)
                || name.Contains("isinst", StringComparison.OrdinalIgnoreCase)
                || name.Contains("cast", StringComparison.OrdinalIgnoreCase)
                || name.Contains("type", StringComparison.OrdinalIgnoreCase))
            {
                mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
            }

            if (name.Contains("array", StringComparison.OrdinalIgnoreCase))
            {
                mask |= SemanticFeatureMask.HasArraysOrCollections;
            }

            if (name.Contains("exception", StringComparison.OrdinalIgnoreCase)
                || name.Contains("rethrow", StringComparison.OrdinalIgnoreCase)
                || name.Contains("catch", StringComparison.OrdinalIgnoreCase))
            {
                mask |= SemanticFeatureMask.HasExceptions;
            }

            return;
        }

        if (name is "ptr.add" or "ptr.sub" or "ptr.subtract" or "alloca" or "stack.alloca"
            || name.Contains("writeback", StringComparison.OrdinalIgnoreCase)
            || name.StartsWith("frame.", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasFrameAddress;
            if (name.Contains("alloca", StringComparison.OrdinalIgnoreCase))
            {
                mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
            }

            return;
        }

        if (name is "insert.register_lane" or "ssa.subpiece" or "ssa.piece"
            || name is "addv" or "arm64.addv" or "addp" or "arm64.addp" or "saddlv" or "arm64.saddlv" or "uaddlv" or "arm64.uaddlv"
            || name.Contains("lane", StringComparison.OrdinalIgnoreCase)
            || name.Contains("compound", StringComparison.OrdinalIgnoreCase)
            || name.StartsWith("arm64.bfi", StringComparison.Ordinal)
            || name.StartsWith("arm64.ubfx", StringComparison.Ordinal)
            || name.StartsWith("arm64.sbfx", StringComparison.Ordinal)
            || name.StartsWith("arm64.ins", StringComparison.Ordinal)
            || name.StartsWith("arm64.dup", StringComparison.Ordinal)
            || name.StartsWith("arm64.ext", StringComparison.Ordinal)
            || name.StartsWith("arm64.zip", StringComparison.Ordinal)
            || name.StartsWith("arm64.uzp", StringComparison.Ordinal)
            || name.StartsWith("arm64.trn", StringComparison.Ordinal)
            || name.StartsWith("arm64.rev", StringComparison.Ordinal)
            || name.StartsWith("arm64.tbl", StringComparison.Ordinal)
            || name.StartsWith("arm64.tbx", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasCompoundOrLane | SemanticFeatureMask.HasFloatOrSimd;
            return;
        }

        if (name.StartsWith("arm64.f", StringComparison.Ordinal)
            || name.StartsWith("arm64.v", StringComparison.Ordinal)
            || name.StartsWith("arm64.simd", StringComparison.Ordinal)
            || name.StartsWith("arm64.u", StringComparison.Ordinal)
            || name.StartsWith("arm64.s", StringComparison.Ordinal)
            || name.StartsWith("simd.", StringComparison.Ordinal)
            || name.StartsWith("float.", StringComparison.Ordinal)
            || name.StartsWith("ieee.", StringComparison.Ordinal)
            || name.StartsWith("compare.f", StringComparison.Ordinal)
            || name.StartsWith("math.", StringComparison.Ordinal)
            || name is "sincos" or "modf" or "sincosf" or "modff")
        {
            mask |= SemanticFeatureMask.HasFloatOrSimd;
            return;
        }

        if (name is "memcpy" or "memmove" or "memset" or "il2cpp.memcpy")
        {
            mask |= SemanticFeatureMask.HasUnresolvedStore | SemanticFeatureMask.HasFrameAddress;
            return;
        }

        if (name.Contains("catch", StringComparison.OrdinalIgnoreCase)
            || name.Contains("caught", StringComparison.OrdinalIgnoreCase)
            || name.Contains("landing", StringComparison.OrdinalIgnoreCase)
            || name.Contains("cxx", StringComparison.OrdinalIgnoreCase)
            || name.Contains("eh.", StringComparison.OrdinalIgnoreCase))
        {
            mask |= SemanticFeatureMask.HasExceptions;
            return;
        }

        if (name is "box" or "unbox" or "isinst" or "castclass")
        {
            mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
        }
    }

    private static void ScanType(TypeConstraint? type, ref SemanticFeatureMask mask)
    {
        switch (type)
        {
            case TypeConstraint.Float:
                mask |= SemanticFeatureMask.HasFloatOrSimd;
                break;
            case TypeConstraint.ManagedByRef byRef:
                mask |= SemanticFeatureMask.HasFrameAddress;
                if (byRef.Type is { } refKey)
                {
                    ScanTypeKey(refKey, ref mask);
                }

                break;
            case TypeConstraint.ManagedReference managedRef:
                if (managedRef.Type is { } key)
                {
                    ScanTypeKey(key, ref mask);
                }

                break;
            case TypeConstraint.ManagedValue managedVal:
                ScanTypeKey(managedVal.Type, ref mask);
                break;
            case TypeConstraint.Enum enumType:
                ScanTypeKey(enumType.Type, ref mask);
                break;
            case TypeConstraint.NativePointer nativePtr:
                mask |= SemanticFeatureMask.HasFrameAddress;
                if (nativePtr.Pointee is not null)
                {
                    ScanType(nativePtr.Pointee, ref mask);
                }

                break;
            case TypeConstraint.Conflict conflict:
                ScanType(conflict.Left, ref mask);
                ScanType(conflict.Right, ref mask);
                break;
        }
    }

    private static void ScanTypeKey(TypeKey key, ref SemanticFeatureMask mask)
    {
        if (!key.Arguments.IsDefaultOrEmpty || key.Name.Contains('`', StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
            if (!key.Arguments.IsDefaultOrEmpty)
            {
                for (var i = 0; i < key.Arguments.Length; i++)
                {
                    ScanTypeKey(key.Arguments[i], ref mask);
                }
            }
        }

        var ns = key.Namespace ?? string.Empty;
        var name = key.Name ?? string.Empty;

        if (name.EndsWith("[]", StringComparison.Ordinal) || name.EndsWith(",]", StringComparison.Ordinal) || name == "Array")
        {
            mask |= SemanticFeatureMask.HasArraysOrCollections;
        }

        if (ns.StartsWith("UnityEngine", StringComparison.Ordinal)
            || ns.StartsWith("Unity.Mathematics", StringComparison.Ordinal)
            || name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Ray" or "Plane" or "Bounds" or "Color" or "Color32" or "Matrix4x4" or "Mathf" or "Rect")
        {
            mask |= SemanticFeatureMask.HasUnityMathTypes | SemanticFeatureMask.HasFloatOrSimd;
        }

        if (name is "Math" or "MathF" or "Single" or "Double")
        {
            mask |= SemanticFeatureMask.HasFloatOrSimd;
        }

        if (name.Contains("DisplayClass", StringComparison.Ordinal)
            || name.Contains("<>c", StringComparison.Ordinal)
            || name.Contains("Delegate", StringComparison.Ordinal)
            || name.StartsWith("Action", StringComparison.Ordinal)
            || name.StartsWith("Func", StringComparison.Ordinal)
            || name.Contains("Callback", StringComparison.Ordinal)
            || name.Contains("Predicate", StringComparison.Ordinal)
            || name.Contains("EventHandler", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasClosuresOrDelegates;
        }

        if (name.Contains("d__", StringComparison.Ordinal)
            || name.Contains('<', StringComparison.Ordinal)
            || name.Contains("StateMachine", StringComparison.Ordinal)
            || name.Contains("Enumerator", StringComparison.Ordinal)
            || name.Contains("Awaiter", StringComparison.Ordinal)
            || name.Contains("MethodBuilder", StringComparison.Ordinal)
            || name.Contains("UniTask", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasStateMachineOrEnumerator;
        }

        if (name.StartsWith("List`", StringComparison.Ordinal)
            || name.StartsWith("Dictionary`", StringComparison.Ordinal)
            || name.StartsWith("HashSet`", StringComparison.Ordinal)
            || name.StartsWith("Queue`", StringComparison.Ordinal)
            || name.StartsWith("Stack`", StringComparison.Ordinal)
            || name.StartsWith("Span`", StringComparison.Ordinal)
            || name.StartsWith("ReadOnlySpan`", StringComparison.Ordinal)
            || name.StartsWith("NativeArray`", StringComparison.Ordinal)
            || name.StartsWith("RepeatedField`", StringComparison.Ordinal)
            || name.StartsWith("MapField`", StringComparison.Ordinal)
            || name.Contains("Collection", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasArraysOrCollections;
        }

        if (name is "Type" or "RuntimeTypeHandle" or "Object" or "ValueType"
            || name.StartsWith("Nullable`", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
        }

        if (name.Contains("FullySharedGeneric", StringComparison.Ordinal)
            || name.Contains("__Il2Cpp", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
        }
    }

    private static void ScanMethodName(string name, ref SemanticFeatureMask mask)
    {
        if (string.IsNullOrEmpty(name))
        {
            return;
        }

        if (name is "MoveNext" or "GetEnumerator" or "GetAwaiter" or "SetStateMachine" or "Start" or "AwaitUnsafeOnCompleted" or "AwaitOnCompleted")
        {
            mask |= SemanticFeatureMask.HasStateMachineOrEnumerator;
        }

        if (name is "Invoke" or "BeginInvoke" or "EndInvoke" || name.Contains("b__", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasClosuresOrDelegates;
        }

        if (name is "GetTypeFromHandle" or "GetType" or "Box" or "Unbox")
        {
            mask |= SemanticFeatureMask.HasBoxOrTypeHandle;
        }

        if (name.Contains("cxa_", StringComparison.Ordinal)
            || name.Contains("rethrow", StringComparison.OrdinalIgnoreCase)
            || name.Contains("RaiseException", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasExceptions;
        }

        if (name is "Sin" or "Cos" or "SinCos" or "Sqrt" or "Abs" or "Min" or "Max" or "Clamp" or "Approximately" or "Modf" or "Internal_FromEulerRad" or "Internal_ToEulerRad")
        {
            mask |= SemanticFeatureMask.HasFloatOrSimd;
        }

        if (name.Contains("get_instance_field_data_pointer", StringComparison.Ordinal)
            || name.Contains("stack_slot_size", StringComparison.Ordinal)
            || name.Contains("_object_", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasSharedOrFgsGeneric;
        }
    }

    private static void ScanMemberName(string name, ref SemanticFeatureMask mask)
    {
        if (string.IsNullOrEmpty(name))
        {
            return;
        }

        if (name is "method_ptr" or "invoke_impl" or "method_code" or "__9"
            || name.StartsWith("<>9__", StringComparison.Ordinal))
        {
            mask |= SemanticFeatureMask.HasClosuresOrDelegates;
        }

        if (name is "<>1__state" or "<>2__current" or "<>t__builder" or "_current" or "_index")
        {
            mask |= SemanticFeatureMask.HasStateMachineOrEnumerator;
        }

        if (name is "m_Buffer" or "_items" or "_size" or "_entries")
        {
            mask |= SemanticFeatureMask.HasArraysOrCollections;
        }
    }

    private static bool IsAddressArithmeticType(TypeConstraint? type) =>
        type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedValue
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedByRef;

    private static bool IsFloatOperator(string op) =>
        op is "+f" or "-f" or "*f" or "/f" or "%f" or "negf" or "absf" or "sqrt" or "sqrtf"
            or "float_convert" or "int_to_float" or "uint_to_float" or "float_to_int" or "float_to_uint"
            or "fadd" or "fsub" or "fmul" or "fdiv" or "fcmp" or "fmin" or "fmax";
}

/// <summary>
/// 管线内轻量级特征位集缓存：仅在当前趟实际修改了 <see cref="SemanticMethod"/>（引用变更）时懒刷新位集，
/// 避免未命中趟导致的 O(N) 重复扫描。
/// </summary>
internal struct SemanticFeatureTracker
{
    private SemanticMethod _method;
    private SemanticFeatureMask _mask;
    private bool _dirty;

    public SemanticFeatureTracker(SemanticMethod method)
    {
        _method = method;
        _mask = SemanticFeatureMask.None;
        _dirty = true;
    }

    public SemanticMethod Current => _method;

    public SemanticFeatureMask Mask
    {
        get
        {
            if (_dirty)
            {
                _mask = SemanticFeatureScanner.Compute(_method);
                _dirty = false;
            }

            return _mask;
        }
    }

    public bool HasAny(SemanticFeatureMask bits) => (Mask & bits) != 0;

    public bool HasAll(SemanticFeatureMask bits) => (Mask & bits) == bits;

    public SemanticMethod Update(SemanticMethod next)
    {
        if (!ReferenceEquals(next, _method))
        {
            _method = next;
            _dirty = true;
        }

        return _method;
    }
}
