using System.Collections.Generic;
using System.Globalization;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Semantics;

public sealed partial class MethodInfoCallFolding
{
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
        if (gprCount >= 0)
        {
            var removedGprs = 0;
            for (var idx = 0; idx < Math.Min(gprCount, prefix.Length); idx++)
            {
                if (IsCompilerHiddenMethodInfo(prefix[idx], assignments, candidate.Name))
                {
                    removedGprs++;
                }
            }

            prefix = WithoutCompilerHiddenMethodInfo(prefix, assignments, candidate.Name);
            gprCount = Math.Max(0, Math.Min(prefix.Length, gprCount - removedGprs));
            var beforeArrayDrop = prefix.Length;
            prefix = DropLeadingArrayLeftovers(prefix, candidate, assignments);
            var droppedLeading = beforeArrayDrop - prefix.Length;
            gprCount = Math.Max(0, Math.Min(prefix.Length, gprCount - droppedLeading));
        }
        else
        {
            prefix = WithoutCompilerHiddenMethodInfo(prefix, assignments, candidate.Name);
            prefix = DropLeadingArrayLeftovers(prefix, candidate, assignments);
        }

        var types = !candidate.ParameterTypes.IsDefaultOrEmpty
            && candidate.ParameterTypes.Length == candidate.ParameterCount
                ? candidate.ParameterTypes
                : default;

        // 完整泛型共享（FGS）被调方经隐藏 il2cppRetVal 返回开放 T / 随 T 变值类型时，il2cppRetVal 紧贴在最后一个用户 GPR 之后、
        // MethodInfo* 之前：先剥离它记入 StructureReturn，避免后续误将其算作用户实参或抢走高 +1 元数重载。
        SemanticExpression? sharedReturnBuffer = null;
        var isFgsCallee = false;
        System.Numerics.BigInteger fgsPointerParamMask = 0;
        var openRef = openCandidate ?? candidate;
        var fieldLookup = abi as IInstanceFieldLookup;
        var openReturnsShared = openRef.ReturnType is { } openRet
            && FullySharedGenericAbi.IsOpenSharedReturn(openRet, fieldLookup, openRef.Method.DeclaringType);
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
                        && FullySharedGenericAbi.IsOpenSharedReturn(openParams[i], fieldLookup, openRef.Method.DeclaringType);
                    if (isOpenParam)
                    {
                        fgsAbiTypes[i] = Aapcs64Type.Pointer;
                        fgsPointerParamMask |= System.Numerics.BigInteger.One << i;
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
                    SharedGenericPointerParamBits = fgsPointerParamMask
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
                SharedGenericPointerParamBits = fgsPointerParamMask
            };
        }

        return residueOk;
    }

    private static bool IsLikelyReturnBufferAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }
            || JointSolver.FrameSlotFacts.IsDynamicStackAllocation(expression, assignments))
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
        System.Numerics.BigInteger fgsPointerParamMask,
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
            var isFgsPointerParam = isFgsCallee && (fgsPointerParamMask & (System.Numerics.BigInteger.One << i)) != 0;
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
        out PlannedCall planned,
        INamedMethodResolver? resolver = null)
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
        var resolvedCandidates = resolver?.ResolveNamedMethods(usageName);
        var isDefinitelyStatic = resolvedCandidates is { Count: > 0 }
            && resolvedCandidates.All(c => c.IsStatic == true);
        SemanticExpression? receiver = null;
        var arguments = prefix;
        if (!isDefinitelyStatic && prefix.Length >= 1 && !IsMetadataUsage(prefix[0]))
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
    /// RGCTX 可以从隐含 MethodInfo、已实例化的方法或类型令牌取表。
    /// 沿复制和常量位移读追溯来源，避免把槽读取本身也当成对槽中方法的调用。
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
        HashSet<int>? visited = null;
        string? slot = null;
        var read = false;
        while (true)
        {
            if (current is SemanticExpression.Local local && assignments.TryGetValue(local.Id, out var definition))
            {
                if (!(visited ??= []).Add(local.Id)) return false;
                current = definition;
                continue;
            }

            if (slot is null && current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1 or 2
                } load
                && (load.Arguments.Length == 1 || IsIntegerConstant(load.Arguments[1])))
            {
                read = true;
                current = load.Arguments[0];
                continue;
            }

            if (current is not SemanticExpression.RuntimeIntrinsic root) return false;
            if (slot is null && root.Name == "runtime.methodinfo") return true;
            if (!read || (slot is not null && root.Name != slot)
                || (!root.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                    && !root.Name.StartsWith("metadata.type:", StringComparison.Ordinal))) return false;

            // The same intrinsic name can describe an actual invocation. A load
            // from the result of such a call does not establish RGCTX provenance.
            if (root.IsSlotAddress || root.UsageMethod is not null || root.UsageType is not null
                || IsUsageSlotLoad(root.Arguments)) return true;
            if (root.Arguments is not [var source]) return false;
            slot = root.Name;
            current = source;
        }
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
                    when usageName.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal) && lastReadOffset is { } readOff && readOff > t_methodInfoCodePointerEnd:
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
        else if (load.Arguments.Length == 1
            || (load.Arguments.Length >= 2
                && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                && (offset == 0 || offset == pointer)))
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
        && new MethodInfoCallFolding().TryStripInvokerTarget(ProtocolCall(call, assignments, out _), assignments, lookup, out _, out _);

    // The protocol can be known before virtual dispatch resolves the callee.
    // Retain the table as memory until the argument reader consumes it.
    internal static bool TryInvokerTable(SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions, IStaticFieldLookup? layout,
        out SemanticExpression table, out MethodKey? target)
    {
        table = null!;
        target = null;
        var filtered = ProtocolCall(call, definitions, out var registers);
        if (!new MethodInfoCallFolding().TryStripInvokerTarget(filtered, definitions, layout, out var operands, out int method)
            || method < 0)
            return false;
        target = (Unwrap(operands[method], definitions) as SemanticExpression.RuntimeIntrinsic)?.UsageMethod;
        return TryInvokerOperands(operands, registers.IsDefault ? default : registers[..operands.Length],
            method, layout, true, out _, out table, out _, out _);
    }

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
        return registers.Length == call.Arguments.Length && recorded == call.ArgumentRegisters
            ? call : call with { Arguments = registers, ArgumentRegisters = protocolRegisters };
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
        var strippedTarget = TryStripInvokerTarget(protocolCall, assignments, lookup, out var protocol, out int methodIndex);
        if (strippedTarget)
        {
            arguments = protocol;
        }

        var traceInvoker = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1" && call.Name == "call.indirect";
        if (traceInvoker)
        {
            Console.Error.WriteLine($"[invoker] {SemanticDump.Expression(call)} 协议 {arguments.Length} 格 目标是 invoker：{strippedTarget}");
        }

        var operandRegisters = protocolRegisters.IsDefault ? default : protocolRegisters[..arguments.Length];
        var isConstrainedCall = call.Operation == RuntimeOperation.ConstrainedCall
            || call.Name is "il2cpp_codegen_runtime_constrained_call" or "il2cpp.constrained_call";
        var isDelegateInvokeHelper = call.Operation == RuntimeOperation.DelegateInvoke
            || call.Name.StartsWith("il2cpp_codegen_delegate_invoke_", StringComparison.Ordinal);
        var registeredHelper = !strippedTarget && (isConstrainedCall || isDelegateInvokeHelper)
            && InvokerOperandFacts.HasSlots(operandRegisters);
        string usageName;
        TypeKey? methodTypeArgument;
        CallDispatch dispatch;
        IReadOnlyList<DispatchMethodInfo>? pinned = null;
        if (strippedTarget)
        {
            if (methodIndex < 0)
                return false;
            // An unrelated usage in another live register cannot override the
            // MethodInfo whose invoker field was actually called.
            if (!TryFindMethodInfoAt(arguments, methodIndex, assignments,
                    resolver as IVirtualDispatchResolver, lookup, out usageName,
                    out methodTypeArgument, out dispatch, out var exact))
            {
                if (resolver is not IVirtualDispatchResolver slots
                    || !TryInvokerOperands(arguments, operandRegisters, methodIndex, lookup, true,
                        out var receiver, out _, out _, out _))
                    return false;

                var info = arguments[methodIndex];
                var slot = VirtualDispatchFolding.VtableSlotMethod(info, receiver, t_declaring, assignments, slots)
                    ?? VirtualDispatchFolding.VtableSlotMethodMerged(info, receiver, t_declaring,
                        assignments, argStores.AllDefinitions, slots);
                dispatch = slot is null ? CallDispatch.Interface : CallDispatch.Virtual;
                slot ??= VirtualDispatchFolding.InterfaceSlotMethod(info, receiver, t_declaring, assignments, slots);
                if (slot is null)
                    return false;
                pinned = [slot];
                usageName = $"{dispatch}:{slot.Method}";
                methodTypeArgument = null;
            }
            else if (exact is not null)
            {
                pinned = [exact];
            }
        }
        else if (registeredHelper)
        {
            methodIndex = InvokerOperandFacts.Unique(operandRegisters, "x1");
            if (methodIndex < 0 || !TryFindMethodInfoAt(arguments, methodIndex, assignments,
                    resolver as IVirtualDispatchResolver, lookup, out usageName, out methodTypeArgument,
                    out dispatch, out var exact))
                return false;
            if (exact is not null)
                pinned = [exact];
        }
        else if (arguments.Length < 4 || !TryFindMethodInfo(arguments, assignments,
                     resolver as IVirtualDispatchResolver, lookup, out methodIndex, out usageName,
                     out methodTypeArgument, out dispatch))
        {
            return false;
        }

        isConstrainedCall |= IsConstrainedMethod(arguments[methodIndex], assignments);

        if (usageName.Contains("b__", StringComparison.Ordinal)
            && pinned is null
            && (resolver is null || resolver.ResolveNamedMethods(usageName).Count == 0)
            || !strippedTarget && !registeredHelper && methodIndex > 2
            // 协议的第一格是方法指针。这里是托管对象：x0 是 this、x1 是隐藏 MethodInfo，后面几格是调用前 v 寄存器里的现场（sa DeadBody：`fmov s0, wzr` 之后的 `reader.ReadBlittable<Vector3>()`，被当成了对 v0 的调用）。
            // 方法来自约束调用 RGCTX 项或已绑定 ConstrainedCall 时是约束调用协议，第一格是被约束的类（<c>metadata.type::T</c>），不是 this。
            || !strippedTarget && methodIndex == 1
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
                out var constraint,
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
            // A named instance call omits the type operand. Keep inline effects in place.
            if (constraint is null || EvaluationEffects.AnyObservable(constraint)) return false;
            var constrainedType = ConstrainedReceiverType(constraint, argStores, call.Evidence);
            var receiver = BuildConstrainedReceiver(obj, constrainedType, assignments, call.Evidence, argStores.AllDefinitions);
            if (!TryBind(usageName, raw.Insert(0, receiver), assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: true))
            {
                return false;
            }

            var effectiveRet = ret is not null && !(SemanticConstants.TryInt64(ret, out var retZero) && retZero == 0)
                ? ret
                : null;
            planned = planned with
            {
                Dispatch = CallDispatch.Virtual,
                ConstrainedType = (constrainedType as TypeConstraint.ManagedValue)?.Type,
                StructureReturn = effectiveRet,
                ConsumedArgSlots = argSlots,
                InvokerResult = effectiveRet is not null
            };
            return true;
        }

        var usageInstance = UsageInstanceOf(strippedTarget ? [arguments[methodIndex]] : arguments, usageName, assignments);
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
            Dispatch = !strippedTarget && arguments[0] is SemanticExpression.RuntimeIntrinsic type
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
        register switch
        {
            ['v' or 'q' or 'd' or 's', >= '0' and <= '9', ..] => true,
            ['x' or 'w', >= '0' and <= '9', ..] or "target" => false,
            _ => VirtualDispatchFolding.IsSimdRegister(argument) || IsVectorClobber(argument, assignments)
        };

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
        && !IsVoid(returned);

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
        out ImmutableArray<SemanticExpression> protocol,
        out int methodIndex)
    {
        protocol = call.Arguments;
        methodIndex = -1;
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

        // RGCTX 解开的方法记号已经把「再读一次 methodPointer」剥了进去：第 0 格就是那个记号本身。
        // 调的是 x1 那个 MethodInfo 的 invoker_method，这本身就定了是 Invoker 协议。x0 的方法指针只是旁证：守卫后面 klass 是 φ（类初始化调用的结果 /
        // 原 klass）时，x1 那条 RGCTX 链这一趟还解不开，x0 却已被折成方法记号，两边认不出同根——以前因此不认，按「从末尾倒数」取格，
        // 把 blr 的目标当成了 ret，obj 错成 args 数组（UniTask WhenAny 续延里 `default(Awaiter).GetResult()`）。
        var registers = call.ArgumentRegisters.IsDefault ? default : call.ArgumentRegisters[..^1];
        methodIndex = InvokerOperandFacts.HasSlots(registers) ? InvokerOperandFacts.Unique(registers, "x1") : 1;
        if (methodIndex < 0)
        {
            // A conflicting register map must not send an invoker down the direct ABI path.
            for (int i = 0; i < registers.Length; i++)
                if ((methodIndex == -1 || registers[i] == "x1")
                    && SameMethodInfoRoot(call.Arguments[i], targetBase, assignments))
                    return true;
            return false;
        }
        if (!SameMethodInfoRoot(call.Arguments[methodIndex], targetBase, assignments))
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
        EvidenceSet evidence,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? allDefinitions = null)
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
        // 开放泛型类型形参或 FGS 占位类型（如 T2 / __Il2CppFullySharedGenericType）不是固定布局的具体结构体：
        // 绝不能把溢出在帧上的参数槽（sp - 24）改写为裸 ManagedByRef(T2)，否则 StackSlotForwarding 与
        // FullySharedValueFolding 都看不见对它的解引用，留成 CallUnknown("ToString", (nint)(num - 24))。
        if (constrainedType is TypeConstraint.ManagedValue { Type: var frameStructType }
            && !SharedGenericUseFolding.IsTypeParameter(frameStructType)
            && !FullySharedGenericAbi.ContainsMarker(frameStructType.Name)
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

        // 5. 若被约束类型未解析，或 obj 是方法内无任何定义、未定型的裸入口局部（非栈/帧基址寄存器，例如合成 IR 直接传入接收者局部），
        // 直接保留 obj 作为接收者；而有定义的数据指针局部（含 FGS φ 汇合数据指针）仍发射 load.unknown(obj) 交由值模型消解。
        if (constrainedType is TypeConstraint.Unknown && obj is SemanticExpression.Local or SemanticExpression.Parameter
            || obj is SemanticExpression.Local { Type: TypeConstraint.Unknown } bareLocal
                && !assignments.ContainsKey(bareLocal.Id)
                && (allDefinitions is null || !allDefinitions.ContainsKey(bareLocal.Id))
                && bareLocal.PreferredName is not ("sp" or "fp" or "x29"))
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
        out SemanticExpression? constraint,
        bool isConstrained = false,
        bool isDelegateInvoke = false)
    {
        obj = default!;
        argsPtr = default!;
        ret = null;
        constraint = null;
        var hasReturn = lookup?.MethodInfoInvokerHasReturnPointer
            ?? (lookup?.MethodInfoVirtualMethodPointerDisplacement is not null
                || lookup is null
                || strippedTarget && arguments.Length >= 5);
        if (!JointSolver.InvokerOperandFacts.TryBind(arguments.Length, registers, methodIndex,
                strippedTarget, isConstrained, isDelegateInvoke, hasReturn, lookup is null, out var slots))
            return false;
        obj = arguments[slots.Receiver];
        argsPtr = arguments[slots.Table];
        ret = slots.Result is { } result ? arguments[result] : null;
        constraint = slots.Constraint is { } type ? arguments[type] : null;
        return true;
    }

    private static SemanticMethod SplitSelectedInterfaceSlotCalls(SemanticMethod method, ref int folded)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var maxBlockId = method.Blocks.Count == 0 ? 0 : method.Blocks.Max(b => b.Id);
        var nextLocalId = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var outBlocks = new List<SemanticBlock>(method.Blocks.Count + 4);
        var anySplit = false;

        foreach (var block in method.Blocks)
        {
            var splitDone = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local lookupLoc,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.unknown" or "il2cpp.interface",
                            Arguments: [var a0, var a1, var a2]
                        } lookupIntr
                    } lookupAssign)
                {
                    continue;
                }

                int selectArgIdx = -1;
                SemanticExpression? selCond = null, selTrue = null, selFalse = null;
                if (TryInterfaceTypeName(a1, singleDefs, out _, out _)
                    && Unwrap(a2, singleDefs) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var c1, var t1, var f1] }
                    && TryInterfaceSlot(t1, singleDefs, out _)
                    && TryInterfaceSlot(f1, singleDefs, out _))
                {
                    selectArgIdx = 2;
                    (selCond, selTrue, selFalse) = (c1, t1, f1);
                }
                else if (TryInterfaceTypeName(a2, singleDefs, out _, out _)
                    && Unwrap(a0, singleDefs) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var c0, var t0, var f0] }
                    && TryInterfaceSlot(t0, singleDefs, out _)
                    && TryInterfaceSlot(f0, singleDefs, out _))
                {
                    selectArgIdx = 0;
                    (selCond, selTrue, selFalse) = (c0, t0, f0);
                }

                if (selectArgIdx < 0 || selCond is null || selTrue is null || selFalse is null)
                {
                    continue;
                }

                // Locate the consuming `call.indirect` within the next 4 statements of the same block.
                var callIdx = -1;
                for (var j = i + 1; j < Math.Min(block.Statements.Length, i + 5); j++)
                {
                    if (SemanticExpressionWalk.All(block.Statements[j]).Any(e =>
                        e is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" }
                        && SemanticExpressionWalk.All(e).Any(sub =>
                            sub is SemanticExpression.Local l
                            && (l.Id == lookupLoc.Id
                                || (singleDefs.TryGetValue(l.Id, out var ld)
                                    && SemanticExpressionWalk.All(ld).Any(sub2 => sub2 is SemanticExpression.Local l2 && l2.Id == lookupLoc.Id))))))
                    {
                        callIdx = j;
                        break;
                    }
                }

                if (callIdx < 0)
                {
                    continue;
                }

                var trueBlkId = ++maxBlockId;
                var falseBlkId = ++maxBlockId;
                var contBlkId = ++maxBlockId;
                var ev = lookupAssign.Evidence;

                var prefix = block.Statements.Take(i).Append(new SemanticStatement.ConditionalBranch(selCond, trueBlkId, falseBlkId, ev)).ToImmutableArray();
                var middle = block.Statements.Skip(i + 1).Take(callIdx - i).ToArray();
                var suffix = block.Statements.Skip(callIdx + 1).ToImmutableArray();

                var trueArgs = lookupIntr.Arguments.SetItem(selectArgIdx, selTrue);
                var falseArgs = lookupIntr.Arguments.SetItem(selectArgIdx, selFalse);

                var falseRename = new Dictionary<int, int> { [lookupLoc.Id] = nextLocalId++ };
                for (var m = 0; m < middle.Length - 1; m++)
                {
                    if (middle[m] is SemanticStatement.Assign { Target: SemanticExpression.Local midTarget })
                    {
                        falseRename[midTarget.Id] = nextLocalId++;
                    }
                }

                SemanticStatement RenameFalseStmt(SemanticStatement st)
                {
                    var mappedReads = SemanticExpressionRewrite.StatementReads(st, e =>
                        e is SemanticExpression.Local l && falseRename.TryGetValue(l.Id, out var nl) ? l with { Id = nl } : e);
                    return mappedReads is SemanticStatement.Assign { Target: SemanticExpression.Local tl } a && falseRename.TryGetValue(tl.Id, out var ntl)
                        ? a with { Target = tl with { Id = ntl } }
                        : mappedReads;
                }

                var trueStmts = ImmutableArray.CreateBuilder<SemanticStatement>(middle.Length + 2);
                trueStmts.Add(lookupAssign with { Value = lookupIntr with { Arguments = trueArgs } });
                trueStmts.AddRange(middle);
                trueStmts.Add(new SemanticStatement.Branch(contBlkId, ev));

                var falseStmts = ImmutableArray.CreateBuilder<SemanticStatement>(middle.Length + 2);
                falseStmts.Add(RenameFalseStmt(lookupAssign with { Value = lookupIntr with { Arguments = falseArgs } }));
                foreach (var midSt in middle)
                {
                    falseStmts.Add(RenameFalseStmt(midSt));
                }

                falseStmts.Add(new SemanticStatement.Branch(contBlkId, ev));

                outBlocks.Add(block with { Statements = prefix });
                outBlocks.Add(new SemanticBlock(trueBlkId, trueStmts.ToImmutable(), block.ExceptionSuccessors));
                outBlocks.Add(new SemanticBlock(falseBlkId, falseStmts.ToImmutable(), block.ExceptionSuccessors));
                outBlocks.Add(new SemanticBlock(contBlkId, suffix, block.ExceptionSuccessors));
                anySplit = true;
                splitDone = true;
                folded++;
                break;
            }

            if (!splitDone)
            {
                outBlocks.Add(block);
            }
        }

        return anySplit ? SemanticReachability.WithBlocks(method, outBlocks) : method;
    }
}
