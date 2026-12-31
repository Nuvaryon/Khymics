using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Globalization;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;
using NativeMetadataUsageKind = Khymics.Decompiler.Metadata.MetadataUsageKind;
using SemanticUsageKind = Khymics.Decompiler.Semantics.MetadataUsageKind;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters
{
    public const string SymbolicMetadataSlotNamespace = "__SymbolicMetadataSlot";

    /// <summary>Optional multi-hop veneer / trampoline target canonicalizer (<c>VeneerResolver.ResolveTarget</c>).</summary>
    public Func<ulong, ulong>? TargetCanonicalizer { get; set; }

    /// <summary>Optional executable segment target validator (<c>VeneerResolver.IsValidExecutableTarget</c>).</summary>
    public Func<ulong, bool>? ExecutableTargetValidator { get; set; }

    public static TypeKey CreateSymbolicMetadataSlotType(ulong slotVa) =>
        new("", SymbolicMetadataSlotNamespace, $"Slot_0x{slotVa:X}");

    public static bool TryExtractSymbolicMetadataSlot(TypeKey type, out ulong slotVa)
    {
        slotVa = 0;
        if (!string.Equals(type.Namespace, SymbolicMetadataSlotNamespace, StringComparison.Ordinal)
            || !type.Name.StartsWith("Slot_0x", StringComparison.Ordinal))
        {
            return false;
        }

        return ulong.TryParse(
            type.Name.AsSpan("Slot_0x".Length),
            NumberStyles.HexNumber,
            CultureInfo.InvariantCulture,
            out slotVa);
    }

    public static bool TryExtractSymbolicMetadataSlot(SemanticExpression? expression, out ulong slotVa)
    {
        slotVa = 0;
        if (expression is SemanticExpression.RuntimeIntrinsic { UsageType: { } usageType }
            && TryExtractSymbolicMetadataSlot(usageType, out slotVa))
        {
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && name.StartsWith("metadata.type:SymbolicMetadataSlot(0x", StringComparison.Ordinal)
            && name.EndsWith(')'))
        {
            var hex = name.AsSpan("metadata.type:SymbolicMetadataSlot(0x".Length, name.Length - "metadata.type:SymbolicMetadataSlot(0x".Length - 1);
            return ulong.TryParse(hex, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out slotVa);
        }

        return false;
    }

    public ProvenFact<CallTargetBinding>? ResolveCall(
        SsaMethod method,
        SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("managed-call") is { } invoked)
        {
            return InvokedCallBinding(invoked, operation);
        }

        if (!TryAttributeAddress(operation, "target", out var target))
        {
            return null;
        }

        if (ExecutableTargetValidator?.Invoke(target) == false)
        {
            return null;
        }

        var candidates = MethodsAtAddress(target);
        var registered = candidates.Length > 0;
        if (!registered && TargetCanonicalizer?.Invoke(target) is { } canonical && canonical != target)
        {
            if (ExecutableTargetValidator?.Invoke(canonical) == false)
            {
                return null;
            }

            target = canonical;
            candidates = MethodsAtAddress(target);
            registered = candidates.Length > 0;
        }
        if (!registered)
        {
            candidates = MethodsWithIdenticalCode(target);
            if (candidates.Length == 0)
            {
                // 没登记的入口（泛型共享实例在调用方编译单元里的本地副本）：协议位置上的隐藏 MethodInfo* 说明调的是谁，
                // 比初始化块指纹（只是猜的）可靠；两者都有时听它的。
                candidates = MethodsWithSameInitialization(target);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITIDENTITY") == "1")
                {
                    var traced = HiddenMethodInfoCandidates(method, operation, out var tracedInput, out var tracedMerged, out _);
                    Console.Error.WriteLine($"[initidentity] 0x{target:X} 隐藏 MethodInfo：{string.Join(" ", traced.Select(item => item.Value.Name))} 输入 {tracedInput} 汇合 {tracedMerged} 位置对 {traced.Any(item => PassesRuntimeMethodAt(item, tracedInput))} 输入数 {operation.Inputs.Length}");
                }

                // 没有指纹候选时只在隐藏实参是几份不同实例汇合来的时候认：几条臂调同一份代码，那是共享代码，按定义的签名绑。
                // 单独一个非基元值类型 / 完全共享实例（如 WriteBlittable<Color32> / WriteBlittable<Ray> / WriteBlittable<Matrix4x4>、
                // UniTask FromResult<AsyncGPUReadbackRequest>）的 ABI 由闭合实例定，即使初始化块指纹撞上了无关方法（如 EnsureCapacity），
                // 也绝不能改绑成开放定义（开放定义把 T 当引用/指针，导致 (T)(object)value 或 ref value）；直接清空指纹误匹配，留给 MethodInfoCallFolding 按闭合实例绑。
                if (HiddenMethodInfoCandidates(method, operation, out var hiddenInput, out var hiddenMerged, out var singleInstance) is { Length: > 0 } hidden)
                {
                    if (!hiddenMerged
                        && singleInstance is { } only
                        && IsSingleNonPrimitiveValueInstance(only))
                    {
                        candidates = [];
                    }
                    else if (candidates.Length > 0 || hiddenMerged && hidden.Any(candidate => PassesRuntimeMethodAt(candidate, hiddenInput)))
                    {
                        candidates = hidden;
                    }
                }
            }
        }

        // A stripped image can list the same metadata definition more than
        // once at a shared native entry (for example an inflated generic row
        // copied into two registration tables).  This is not semantic
        // ambiguity: all rows carry the same declaring type/name/token/arity.
        // Collapse that duplicate identity before consulting ABI witnesses;
        // otherwise a completely typed call would be needlessly downgraded to
        // call.unknown and sent through the broad signature index.
        var equivalent = candidates
            .GroupBy(candidate => (
                candidate.Value.DeclaringTypeIndex,
                candidate.Value.Name,
                candidate.Value.Token,
                candidate.Value.GenericArity))
            .ToArray();
        var selected = equivalent.Length == 1 && equivalent[0].Any()
            ? equivalent[0].First()
            : candidates.Length == 1
                ? candidates[0]
                : SelectCallCandidate(method, operation, candidates);
        if (selected is null
            || TypeKeyFor(selected.Value.DeclaringTypeIndex) is not { } owner)
        {
            return null;
        }

        // codegen 给 Class::Init 一类运行时入口留的是 `b helper` 跳板。
        // 这个地址如果被绑成某个用户方法，每次类初始化都会变成那次调用。
        // 2020–6000 的跳板都是这一条无条件 B，不跟用户方法混。
        // 只防按代码同一性推测出来的候选：方法指针表里登记的入口就是那个方法，哪怕它整个就是一条尾调用
        // （String.op_Equality 是 `b String.Equals`，GameObject.CompareTag 是 `b CompareTag_Internal`）。
        // 以前一律放弃，script.json 没有 C++ 签名时（只有方法表的转储）这些调用全成了 call.unknown。
        if (!registered
            && _readCode?.Invoke(target) is { } first
            && (first >> 26) == 0b000101)
        {
            return null;
        }

        var candidate = selected;
        var isStatic = candidate.Value.IsStatic ?? _defaultIsStatic;
        var parameterTypes = candidate.Value.ParameterTypeIndices.IsDefault
            ? ImmutableArray<int>.Empty
            : candidate.Value.ParameterTypeIndices;
        var exactSignature = candidate.Value.IsStatic is not null
            && parameterTypes.Length == Math.Max(0, candidate.Value.Parameters.Count);
        var declaredTypes = parameterTypes
            .Select((typeIndex, slotIndex) => RefineParameterByRefDirection(candidate.Value, slotIndex, typeIndex, ResolveType(typeIndex, candidate.Evidence)))
            .ToArray();
        var arguments = ImmutableArray.CreateBuilder<int>();
        var declared = ImmutableArray.CreateBuilder<TypeConstraint>();
        var instance = registered ? _instanceArguments?.Invoke(target) : null;
        var abiTypes = new Aapcs64Type[parameterTypes.Length];
        for (var index = 0; index < parameterTypes.Length; index++)
        {
            var typeIndex = parameterTypes[index];
            var declaredType = declaredTypes[index];
            if (instance is { } actual
                && InstanceValue(typeIndex, declaredType, actual.Class, actual.Method) is { } closed)
            {
                abiTypes[index] = ClassifyParameter(closed);
                // 值特化的槽（包括直接 VAR/MVAR 及实参中不含 System.Object 引用共享占位的构造值类型，如 AddIfNotNull<double> 的 Nullable<double>）
                // 直接采用闭合类型，确保降层按闭合 16B 双寄存器聚合打包，不丢失第二格寄存器。
                if (_facts.TypeModels[typeIndex].Value.Kind is 0x13 or 0x1E
                    || (closed is TypeConstraint.ManagedValue { Type: var closedKey }
                        && AbiTypeKeys.IsFullyBound(closedKey)
                        && !MentionsObjectPlaceholder(closedKey)))
                {
                    declaredTypes[index] = closed;
                }
            }
            else
            {
                abiTypes[index] = AbiTypeForModel(typeIndex, declaredType,
                    classArguments: instance?.Class ?? default, methodArguments: instance?.Method ?? default);
            }
        }
        var returnType = candidate.Value.ReturnTypeIndex is { } returnIndex
            ? ResolveType(returnIndex, candidate.Evidence)
            : Unknown(candidate.Evidence);
        var callee = new MethodKey(
            owner,
            candidate.Value.Name,
            candidate.Value.Token,
            candidate.Value.GenericArity);
        var returnsThroughShared = exactSignature
            && ReturnsThroughSharedBuffer(callee, returnType, candidate.Value.ReturnTypeIndex, target);
        int? receiverInputIndex = isStatic ? null : 0;
        var mappedByAbi = false;
        long? runtimeMethodStack = null;
        int? sharedGenericReturnInput = null;
        long? sharedGenericReturnStack = null;
        if (_abiClassifier.TryMapCallArguments(
                isStatic,
                abiTypes,
                returnsThroughShared,
                out var abiReceiverInput,
                out var mappedArguments,
                out _,
                out var abiRuntimeMethodStack,
                out var abiSharedReturnInput,
                out var abiSharedReturnStack))
        {
            receiverInputIndex = abiReceiverInput;
            // 落在栈上的形参是负的输入下标：降层放出参区占位，语义层按调用前写进出参区的值填上。
            foreach (var mappedArg in mappedArguments)
            {
                if (mappedArg.EncodedStackIndex is { } stackIndex)
                {
                    arguments.Add(stackIndex);
                }
                else if (!mappedArg.InputIndices.IsDefaultOrEmpty)
                {
                    arguments.Add(mappedArg.InputIndices[0]);
                }
            }

            if (arguments.Count == declaredTypes.Length)
            {
                declared.AddRange(declaredTypes);
                mappedByAbi = true;
                if (exactSignature)
                {
                    runtimeMethodStack = abiRuntimeMethodStack;
                    if (returnsThroughShared)
                    {
                        sharedGenericReturnInput = abiSharedReturnInput;
                        sharedGenericReturnStack = abiSharedReturnStack;
                    }
                }
            }
            else
            {
                arguments.Clear();
            }
        }

        if (!mappedByAbi)
        {
            exactSignature = false;
            var generalRegister = isStatic ? 0 : 1;
            var vectorRegister = 8;
            for (var index = 0; index < parameterTypes.Length; index++)
            {
                var type = declaredTypes[index];
                var inputIndex = type is TypeConstraint.Float
                    ? vectorRegister++
                    : generalRegister++;
                if (inputIndex >= 16)
                {
                    break;
                }

                arguments.Add(inputIndex);
                declared.Add(type);
            }
        }

        // 隐藏的 MethodInfo* 排在用户实参（返回值体积随 T 变、走 il2cppRetVal 时还有它）之后：寄存器用完时落在出参区，位移按同一份签名算。
        // 返回约定的判据与 DescribeMethod 给方法自己排入参时相同。签名不确切、实参不是按 ABI 排出来的不算。
        var isFullySharedCallee = FullySharedGenericAbi.IsFullySharedGenericMethod(callee) || IsFullySharedEntry(target);
        System.Numerics.BigInteger sharedGenericPointerParamMask = 0;
        if (isFullySharedCallee && !parameterTypes.IsDefaultOrEmpty)
        {
            var (calleeClassArgs, calleeMethodArgs) = _instanceArguments?.Invoke(target) is { } calleeInst
                ? calleeInst
                : (default(ImmutableArray<int>), default(ImmutableArray<int>));
            var maskCount = parameterTypes.Length;
            for (var pIdx = 0; pIdx < maskCount; pIdx++)
            {
                if (IsFullySharedPointerParameterModel(parameterTypes[pIdx], calleeClassArgs, calleeMethodArgs, callee))
                {
                    sharedGenericPointerParamMask |= System.Numerics.BigInteger.One << pIdx;
                }
            }
        }

        return new ProvenFact<CallTargetBinding>(
            new CallTargetBinding(
                callee,
                candidate.Value.Name,
                CallDispatch.Direct,
                receiverInputIndex,
                arguments.ToImmutable(),
                returnType,
                declared.ToImmutable())
            {
                RuntimeMethodStackOffset = runtimeMethodStack,
                SharedGenericReturnInputIndex = sharedGenericReturnInput,
                SharedGenericReturnStackOffset = sharedGenericReturnStack,
                IsFullySharedCallee = isFullySharedCallee,
                SharedGenericPointerParamBits = sharedGenericPointerParamMask
            },
            exactSignature ? candidate.Confidence : EvidenceConfidence.Candidate,
            candidate.Evidence.Union(operation.Evidence));
    }

    /// <summary>
    /// 判断开放方法定义中的某个形参在完全泛型共享（FGS）原生 ABI 下是否按 <c>void*</c> 数据指针传值：
    /// 开放 <c>VAR</c>/<c>MVAR</c>（排除 <c>ref</c>/<c>out</c>、<c>T*</c> 指针、引用约束与绑定到 <c>object</c>/具体类的混合共享位），
    /// 或布局随完全共享占位变化的值类型（如 <c>Nullable&lt;T&gt;</c>/<c>ValueTuple&lt;T1,T2&gt;</c>）。
    /// </summary>
    private bool IsFullySharedPointerParameterModel(
        int typeModelIndex,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default,
        MethodKey? calleeFallback = null)
    {
        if (!_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return false;
        }

        var current = model.Value;
        for (var depth = 0; depth < 4 && current.Kind is 0x1F or 0x20 && current.ElementTypeIndex is { } nextElem; depth++)
        {
            if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
            {
                break;
            }

            current = nextModel.Value;
        }

        if (current.ByRef || current.Kind is 0x0F or 0x10)
        {
            return false;
        }

        return LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, calleeFallback);
    }

    /// <summary>
    /// 收集直接调用实参寄存器（x0–x7）里经由 MetadataUsage 证出的 <c>MethodInfo*</c> 方法键。
    /// 用于在多条记录共享同一地址（LLD ICF 合并 <c>SqlInt32..ctor</c> 与 <c>Nullable&lt;int&gt;..ctor</c>、
    /// 或多个泛型实例共用同一入口指针）时按调用点传入的隐藏 <c>MethodInfo*</c> 精确消歧。
    /// </summary>
    internal ImmutableArray<MethodKey> CallSiteMethodUsages(SsaMethod method, SsaOperation operation)
    {
        if (operation.Inputs.IsDefaultOrEmpty)
        {
            return [];
        }

        var limit = Math.Min(8, operation.Inputs.Length);
        var builder = ImmutableArray.CreateBuilder<MethodKey>();
        for (var index = 0; index < limit; index++)
        {
            var input = operation.Inputs[index];
            if (!PhiWeb.TryAgree<MethodKey>(
                    input,
                    id => Producer(method, id),
                    (_, producer) =>
                    {
                        if (producer is null)
                        {
                            return PhiWebStep<MethodKey>.Unknown;
                        }

                        if (ResolveUsage(method, producer) is { CanRewrite: true, Value: { Kind: MetadataUsageKind.Method, IsSlotAddress: false, Method: { } found } })
                        {
                            return PhiWebStep<MethodKey>.Known(found);
                        }

                        if (producer.Inputs.Length == 1)
                        {
                            return PhiWebStep<MethodKey>.SameAs(producer.Inputs[0]);
                        }

                        if (producer.Opcode == MachineOpcode.Call && PassedFirstArgument(method, producer) is { } passed)
                        {
                            return PhiWebStep<MethodKey>.SameAs(passed);
                        }

                        return PhiWebStep<MethodKey>.Unknown;
                    },
                    static (left, right) =>
                        left == right
                        || string.Equals(left.Name, right.Name, StringComparison.Ordinal)
                            && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType)
                            && left.DeclaringType.Arguments.SequenceEqual(right.DeclaringType.Arguments)
                            && left.Arguments.SequenceEqual(right.Arguments),
                    out var agreed))
            {
                continue;
            }

            if (!builder.Contains(agreed))
            {
                builder.Add(agreed);
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// A stripped image can contain several metadata rows at one native entry
    /// (shared generic bodies).  Do not pass that entire set to the semantic
    /// layer when the SSA call itself already proves a unique ABI shape.  The
    /// score uses only operation inputs/outputs that are concrete; unknown
    /// registers add no weight, and ties stay unresolved for the later bounded
    /// analyst rather than guessing a managed identity.
    /// </summary>
    private ProvenFact<MethodDefinition>? SelectCallCandidate(
        SsaMethod method,
        SsaOperation operation,
        IReadOnlyList<ProvenFact<MethodDefinition>> candidates)
    {
        var inputsByRegister = new Dictionary<string, SsaValue>(StringComparer.Ordinal);
        var positionalInputs = new List<SsaValue>(operation.Inputs.Length);
        foreach (var id in operation.Inputs)
        {
            if (!method.Values.TryGetValue(id, out var value))
            {
                continue;
            }

            positionalInputs.Add(value);
            if (!string.IsNullOrEmpty(value.Variable))
            {
                inputsByRegister.TryAdd(value.Variable, value);
            }
        }

        var hasRegisterNames = inputsByRegister.Count > 0;
        var output = operation.Outputs.Length == 0
            ? null
            : method.Values.TryGetValue(operation.Outputs[0], out var outVal) ? outVal : null;
        var scored = new List<(ProvenFact<MethodDefinition> Candidate, int Score)>();
        foreach (var candidate in candidates)
        {
            var definition = candidate.Value;
            var parameterCount = definition.Parameters.Count;
            var score = 0;
            var mismatch = false;
            var isStatic = definition.IsStatic ?? _defaultIsStatic;

            // 1) 实例方法优先校验 x0（this）与声明类型的一致性：ICF 共址的不同类同名/空体方法靠此立即可分。
            if (!isStatic && _facts.Types.TryGetValue(definition.DeclaringTypeIndex, out var ownerFact))
            {
                var thisVal = hasRegisterNames
                    ? inputsByRegister.GetValueOrDefault("x0")
                    : positionalInputs.Count > 0 ? positionalInputs[0] : null;
                if (thisVal is not null && thisVal.Type is not TypeConstraint.Unknown)
                {
                    var ownerKey = DeclaringTypeKey(ownerFact.Value);
                    var ownerConstraint = IsValueType(ownerFact.Value.Index)
                        ? (TypeConstraint)new TypeConstraint.ManagedByRef(ownerKey, candidate.Evidence)
                        : new TypeConstraint.ManagedReference(ownerKey, candidate.Evidence);
                    if (TypeConstraintShape.Same(ownerConstraint, thisVal.Type)
                        || (thisVal.Type is TypeConstraint.ManagedReference { Type: { } actualRef }
                            && string.Equals(actualRef.Name, ownerKey.Name, StringComparison.Ordinal)
                            && string.Equals(actualRef.Namespace, ownerKey.Namespace, StringComparison.Ordinal)))
                    {
                        score += 16;
                    }
                    else if (thisVal.Type is TypeConstraint.ManagedReference { Type: { Namespace: var aNs, Name: var aName } }
                        && !(aNs == "System" && aName == "Object"))
                    {
                        score -= 12;
                        mismatch = true;
                    }
                }
            }

            // 2) 返回值类型一致性校验
            if (output is not null && definition.ReturnTypeIndex is { } returnIndex)
            {
                var returnType = ResolveType(returnIndex, candidate.Evidence);
                if (output.Type is not TypeConstraint.Unknown)
                {
                    if (TypeConstraintShape.Same(returnType, output.Type))
                    {
                        score += 8;
                    }
                    else if (returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
                        && output.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedReference)
                    {
                        score -= 4;
                    }
                }
            }

            // 3) 按 AAPCS64 寄存器映射（而非全寄存器 inputs.Length == paramCount！）逐形参核对已知类型
            if (!definition.ParameterTypeIndices.IsDefaultOrEmpty
                && definition.ParameterTypeIndices.Length == parameterCount)
            {
                var gpr = isStatic ? 0 : 1;
                var simd = 0;
                for (var index = 0; index < parameterCount; index++)
                {
                    var declared = ResolveType(definition.ParameterTypeIndices[index], candidate.Evidence);
                    SsaValue? actualVal = null;
                    if (hasRegisterNames)
                    {
                        if (declared is TypeConstraint.Float)
                        {
                            if (simd < 8)
                            {
                                actualVal = inputsByRegister.GetValueOrDefault($"v{simd}")
                                    ?? inputsByRegister.GetValueOrDefault($"s{simd}")
                                    ?? inputsByRegister.GetValueOrDefault($"d{simd}");
                                simd++;
                            }
                        }
                        else if (gpr < 8)
                        {
                            actualVal = inputsByRegister.GetValueOrDefault($"x{gpr}")
                                ?? inputsByRegister.GetValueOrDefault($"w{gpr}");
                            gpr++;
                        }
                    }
                    else
                    {
                        var offset = !isStatic && positionalInputs.Count == parameterCount + 1 ? 1 : 0;
                        if (index + offset < positionalInputs.Count)
                        {
                            actualVal = positionalInputs[index + offset];
                        }
                    }

                    if (actualVal is null || actualVal.Type is TypeConstraint.Unknown)
                    {
                        continue;
                    }

                    if (TypeConstraintShape.Same(declared, actualVal.Type))
                    {
                        score += 4;
                    }
                }
            }

            if (!mismatch || score > 0)
            {
                scored.Add((candidate, score));
            }
        }

        if (scored.Count == 0)
        {
            return null;
        }

        var best = scored.Max(item => item.Score);
        var winners = scored.Where(item => item.Score == best).ToArray();
        return best > 0 && winners.Length == 1 ? winners[0].Candidate : null;
    }

    private ProvenFact<MethodDefinition>? FindMethod(MethodKey key)
    {
        var index = MethodIdentityIndex();
        if (key.Token is { } token)
        {
            var byToken = (index.ByToken.TryGetValue(token, out var withToken) ? withToken : [])
                .Select(method => _facts.Methods[method])
                .Where(method => method.CanRewrite)
                .ToArray();
            if (TryPickUniqueMethod(byToken, key) is { } matched)
            {
                return matched;
            }
        }

        // 方法定义挂在泛型定义上：按实例化（Task<T>）来问时先剥掉类型实参再比，实参只用于之后的返回类型代换。
        var candidates = (index.ByName.TryGetValue(key.Name, out var named) ? named : [])
            .Select(method => _facts.Methods[method])
            .Where(method => method.CanRewrite)
            .Where(method => TypeKeyFor(method.Value.DeclaringTypeIndex) is { } owner
                && (owner == key.DeclaringType
                    || owner == key.DeclaringType.Definition
                    || SameTypeLoosely(owner, key.DeclaringType)
                    || CompilerGeneratedNames.ScriptMentionsType(
                        key.DeclaringType.Name,
                        owner.Name)))
            .ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    /// <summary>
    /// <see cref="FindMethod"/> 的索引：token / 方法名 → 方法下标，按 FactDb 的遍历顺序。以前每次都把全库方法（g1 二十多万条）
    /// 整表扫一遍，每个方法、每次被调签名 / 返回类型查询都付一遍，占导出四分之一的采样。只存下标，事实本身（绑定地址后会换成新的
    /// 一条）和 CanRewrite 照旧现取；方法数变了（开会话时还在往里加）就重建。
    /// </summary>
    private sealed record MethodIdentitySnapshot(
        IReadOnlyDictionary<uint, ImmutableArray<int>> ByToken,
        IReadOnlyDictionary<string, ImmutableArray<int>> ByName,
        int Count);

    private MethodIdentitySnapshot MethodIdentityIndex()
    {
        var shared = SharedIndexes();
        var count = _facts.Methods.Count;
        if (Volatile.Read(ref shared.MethodIdentity) is { } built && built.Count == count)
        {
            return built;
        }

        var byToken = new Dictionary<uint, ImmutableArray<int>.Builder>();
        var byName = new Dictionary<string, ImmutableArray<int>.Builder>(StringComparer.Ordinal);
        foreach (var (index, method) in _facts.Methods)
        {
            if (method.Value.Token is { } token)
            {
                if (!byToken.TryGetValue(token, out var withToken))
                {
                    byToken[token] = withToken = ImmutableArray.CreateBuilder<int>();
                }

                withToken.Add(index);
            }

            if (!byName.TryGetValue(method.Value.Name, out var named))
            {
                byName[method.Value.Name] = named = ImmutableArray.CreateBuilder<int>();
            }

            named.Add(index);
        }

        var snapshot = new MethodIdentitySnapshot(
            byToken.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutable()),
            byName.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutable(), StringComparer.Ordinal),
            count);
        Volatile.Write(ref shared.MethodIdentity, snapshot);
        return snapshot;
    }

    /// <summary>
    /// 嵌套类型的键带外层全名作命名空间（<c>TagHolder.&lt;&gt;c__2`1</c>）；调用方按短名（命名空间为空）
    /// 或只带外层名来问时，同名即视为同一类型——候选唯一性由调用方另行保证。
    /// </summary>
    private static bool SameTypeLoosely(TypeKey owner, TypeKey requested)
    {
        if (!string.Equals(owner.Name, requested.Name, StringComparison.Ordinal))
        {
            return false;
        }

        if (string.IsNullOrEmpty(requested.Namespace) || string.IsNullOrEmpty(owner.Namespace))
        {
            return true;
        }

        return owner.Namespace.EndsWith("." + requested.Namespace, StringComparison.Ordinal)
            || requested.Namespace.EndsWith("." + owner.Namespace, StringComparison.Ordinal);
    }

    /// <summary>
    /// token 只在单个 image 里唯一。全库同一 token 有几十个方法；按声明类型所在
    /// 程序集（嵌套编译器类型沿 <c>DeclaringTypeIndex</c> 走到外层）收窄。
    /// 泛型共享方法没有 NativeAddress，只能靠这条，才能把隐藏 MethodInfo* 放到
    /// 真正的最后一个寄存器，而不是把第一个用户形参标成 MethodInfo。
    /// </summary>
    private ProvenFact<MethodDefinition>? TryPickUniqueMethod(
        ProvenFact<MethodDefinition>[] byToken,
        MethodKey key)
    {
        if (byToken.Length == 1)
        {
            return byToken[0];
        }

        if (byToken.Length == 0)
        {
            return null;
        }

        var byAssembly = byToken
            .Where(method => SameAssembly(
                AssemblyNameOf(method.Value.DeclaringTypeIndex),
                key.DeclaringType.Assembly))
            .ToArray();
        if (byAssembly.Length == 1)
        {
            return byAssembly[0];
        }

        var pool = byAssembly.Length > 0 ? byAssembly : byToken;
        var byType = pool
            .Where(method => TypeKeyFor(method.Value.DeclaringTypeIndex) is { } owner
                && (CompilerGeneratedNames.SameTypeName(owner.Name, key.DeclaringType.Name)
                    || CompilerGeneratedNames.ScriptMentionsType(
                        key.DeclaringType.Name,
                        owner.Name)))
            .ToArray();
        if (byType.Length == 1)
        {
            return byType[0];
        }

        // token 在每个 image 里都会从 0x06000001 起跳。多个程序集里的 `<>c`1`
        // 闭包会撞号；再用 script 名里的外层类型（`TMP_ListPool.<>c<object>`）收窄。
        var byEnclosing = (byType.Length > 0 ? byType : pool)
            .Where(method => EnclosingTypeMatches(key.DeclaringType, method.Value.DeclaringTypeIndex))
            .ToArray();
        return byEnclosing.Length == 1 ? byEnclosing[0] : null;
    }

    /// <summary>
    /// script 把嵌套编译器类型写成 <c>Outer.Inner</c>（命名空间末段是外层类型），
    /// metadata 的 <c>DeclaringTypeIndex</c> 才是真正的宿主。
    /// </summary>
    private bool EnclosingTypeMatches(TypeKey scriptType, int declaringTypeIndex)
    {
        var scriptOuter = CompilerGeneratedNames.NestedSimpleName(scriptType.Namespace);
        if (string.IsNullOrEmpty(scriptOuter)
            || !_facts.Types.TryGetValue(declaringTypeIndex, out var nested)
            || nested.Value.DeclaringTypeIndex is not { } outerIndex
            || TypeKeyFor(outerIndex) is not { } outer)
        {
            return false;
        }

        return CompilerGeneratedNames.SameTypeName(scriptOuter, outer.Name)
            || CompilerGeneratedNames.ScriptMentionsEnclosing(
                $"{scriptType.Namespace}.{scriptType.Name}",
                outer.Name);
    }

    private string AssemblyNameOf(int typeIndex)
    {
        var seen = new HashSet<int>();
        for (var current = (int?)typeIndex;
            current is { } index && seen.Add(index);
            current = _facts.Types.TryGetValue(index, out var type)
                ? type.Value.DeclaringTypeIndex
                : null)
        {
            if (_facts.Types.TryGetValue(index, out var definition)
                && !string.IsNullOrEmpty(definition.Value.AssemblyName))
            {
                return definition.Value.AssemblyName;
            }
        }

        return "";
    }

    private static bool SameAssembly(string left, string right)
    {
        if (string.IsNullOrEmpty(left) || string.IsNullOrEmpty(right))
        {
            return false;
        }

        return string.Equals(left, right, StringComparison.Ordinal)
            || string.Equals(TrimDll(left), TrimDll(right), StringComparison.OrdinalIgnoreCase);
    }

    private static string TrimDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;

    private TypeConstraint ResolveType(int typeIndex, EvidenceSet? evidence = null) =>
        ResolveType(typeIndex, evidence, 0);

    /// <summary>
    /// 泛型实例方法里某个形参 / 返回值的类型：顶层的 VAR 换成类实参、MVAR 换成方法实参（各按容器内槽位），
    /// 嵌在泛型实例 / 数组里的 VAR 按类实参代换。实参都是 Il2CppType 下标（GenericInst.type_argv）。
    /// </summary>
    public TypeConstraint ResolveInstantiatedType(
        int typeIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments,
        EvidenceSet evidence)
    {
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model) || !model.CanRewrite)
        {
            return new TypeConstraint.Unknown(evidence);
        }

        var arguments = model.Value.Kind switch
        {
            0x13 => classArguments,
            0x1E => methodArguments,
            _ => default
        };
        if (!arguments.IsDefault)
        {
            if (TypeParameterPosition(model.Value) is not { } slot || slot >= arguments.Length)
            {
                return new TypeConstraint.Unknown(evidence);
            }

            var closed = ResolveType(arguments[slot], evidence);
            // genericMethodTable 只列共享后的规范实例：实参 object 是「所有引用类型共用的这份代码」（Singleton<object>.get_Instance
            // 供 Singleton<ConfMgr> 等一切引用类型实参用），具体是哪一个由调用点的 MethodInfo / RGCTX 定。写成 System.Object
            // 就把它钉死了，之后按 MethodInfo 收窄不了，接收者的字段只剩「全程序同偏移唯一」可查（g4 降级输入里
            // ConfMgr.h5Config.Urls 成了 LightCookieManager）。与 Il2CppDumper 签名里的 Il2CppObject* 一样，只说「是个引用」。
            if (closed is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
            {
                closed = new TypeConstraint.ManagedReference(null, evidence);
            }

            return model.Value.ByRef ? WrapByRef(closed, model.Value.Attributes, evidence) : closed;
        }

        // 嵌在泛型实例 / 数组里的形参在 Il2CppType 上代换：键上分不出 VAR 与 MVAR（都按位置写成 T / T1），按键只能拿类实参去换，
        // 方法实参换不进去（`AddIfNotNull<int>(…, T? value)` 的形参留成 `Nullable<T>`，按 16 字节排了两格寄存器）。
        if (InstantiatedModelType(typeIndex, classArguments, methodArguments, evidence, 0) is { } instantiated)
        {
            return instantiated;
        }

        var type = ResolveType(typeIndex, evidence);
        if (classArguments.IsDefaultOrEmpty)
        {
            return type;
        }

        var keys = classArguments
            .Select(argument => ManagedTypeOf(ResolveType(argument, evidence)) ?? ManagedArrayType.KeyOf(ResolveType(argument, evidence)))
            .ToArray();
        var substituted = keys.All(key => key is not null)
            ? SubstituteTypeParameters(type, [.. keys.Select(key => key!.Value)])
            : type;
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEARGS") == "1")
        {
            Console.Error.WriteLine($"[instantiated] {ManagedTypeOf(type)?.FullName ?? type.GetType().Name}<{string.Join(",", (ManagedTypeOf(type)?.Arguments ?? []).Select(argument => argument.Name))}> 实参 [{string.Join(",", keys.Select(key => key?.Name ?? "?"))}] → {ManagedTypeOf(substituted)?.FullName}<{string.Join(",", (ManagedTypeOf(substituted)?.Arguments ?? []).Select(argument => argument.Name))}>");
        }

        return substituted;
    }

    /// <summary>
    /// 泛型实例（GENERICINST）、数组、byref 里的 VAR 换成类实参、MVAR 换成方法实参，任何深度
    /// （<c>Nullable&lt;!!0&gt;</c>、<c>!0[]</c>、<c>Dictionary&lt;!0, List&lt;!!0&gt;&gt;</c>）。这一层没绑定的形参留成原来的占位。
    /// 里面没有形参、或者有一处解不出来时是 null（调用方照旧）。
    /// </summary>
    private TypeConstraint? InstantiatedModelType(
        int typeIndex,
        ImmutableArray<int> classArguments,
        ImmutableArray<int> methodArguments,
        EvidenceSet evidence,
        int depth)
    {
        if (depth >= 8
            || classArguments.IsDefaultOrEmpty && methodArguments.IsDefaultOrEmpty
            || !_facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite
            || !MentionsTypeParameter(model.Value, 0))
        {
            return null;
        }

        // 一个实参：形参按它所在那一层的实参表换；嵌套的泛型实例 / 数组递归；其余照 ResolveType。
        TypeConstraint? Part(int index, bool sharedForm)
        {
            if (!_facts.TypeModels.TryGetValue(index, out var part) || !part.CanRewrite)
            {
                return null;
            }

            if (part.Value.Kind is 0x13 or 0x1E)
            {
                var arguments = part.Value.Kind == 0x13 ? classArguments : methodArguments;
                // 实参 object 是「所有引用类型共用的这份代码」的占位（见 ResolveInstantiatedType 顶层那条）：代进去就把 Job<T> 钉成了
                // Job<object>，调用点按 MethodSpec 说得出的实例（RegisterJob<PathResult>）再也收不回来。布局不随实参变的实例这一位留着形参
                // （引用类型都是；值类型里字段不直接装着 T 的也是：Job<T> 的字段全是委托，`WorldSystem<T>.AreaIndexes` 全是 short）。
                // 布局随它变的值类型实例（<paramref name="sharedForm"/>：`List<T>.Enumerator` 里有一个 `T current`）留着形参就量不出体积，
                // 返回值走不走 sret、帧上占几格都说不清，降层按接收者闭合出来的类型还和共用的循环格对不上：这一位写共享形
                // （object：一格引用），与共享代码的实例同一个写法，之后按接收者 / MethodInfo 收窄照旧。
                return !arguments.IsDefaultOrEmpty && TypeParameterPosition(part.Value) is { } slot && slot < arguments.Length
                    && ResolveType(arguments[slot], evidence) is var closed
                    && (sharedForm || closed is not TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
                        ? closed
                        : ResolveType(index, evidence);
            }

            return InstantiatedModelType(index, classArguments, methodArguments, evidence, depth + 1) ?? ResolveType(index, evidence);
        }

        TypeConstraint? resolved;
        switch (model.Value.Kind)
        {
            case 0x15 when TypeKeyFor(model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex) is { } definition
                && !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty:
            {
                var isValueType = (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } owner && IsValueType(owner);
                var layoutBound = isValueType && LayoutDependsOnGenericParameter(typeIndex, 0);
                var arguments = ImmutableArray.CreateBuilder<TypeKey>(model.Value.GenericArgumentTypeIndices.Length);
                foreach (var index in model.Value.GenericArgumentTypeIndices)
                {
                    if (Part(index, layoutBound) is not { } part || (ManagedTypeOf(part) ?? ManagedArrayType.KeyOf(part)) is not { } key)
                    {
                        return null;
                    }

                    arguments.Add(key);
                }

                var closed = definition with { GenericArguments = arguments.ToImmutable() };
                resolved = isValueType
                    ? new TypeConstraint.ManagedValue(closed, evidence)
                    : new TypeConstraint.ManagedReference(closed, evidence);
                break;
            }

            case 0x1D or 0x14 when model.Value.ElementTypeIndex is { } element:
                resolved = Part(element, false) is { } elementType
                    && ManagedArrayType.TryCreate(elementType, model.Value.Kind == 0x1D ? 1 : Math.Max(model.Value.ArrayRank, 2), out var array)
                        ? new TypeConstraint.ManagedReference(array, evidence)
                        : null;
                break;
            case 0x10 when model.Value.ElementTypeIndex is { } referent:
                return Part(referent, false) is { } pointee ? WrapByRef(pointee, model.Value.Attributes, evidence) : null;
            default:
                return null;
        }

        return resolved is not null && model.Value.ByRef ? WrapByRef(resolved, model.Value.Attributes, evidence) : resolved;
    }

    /// <summary>这个 Il2CppType 里（泛型实参、数组元素、byref 所指）有没有 VAR / MVAR。</summary>
    private bool MentionsTypeParameter(TypeModel model, int depth) =>
        model.Kind is 0x13 or 0x1E
        || depth < 8
            && (model.GenericArgumentTypeIndices.IsDefaultOrEmpty ? [] : model.GenericArgumentTypeIndices)
                .Concat(model.ElementTypeIndex is { } element ? [element] : [])
                .Any(index => _facts.TypeModels.TryGetValue(index, out var part) && MentionsTypeParameter(part.Value, depth + 1));

    /// <summary>某个 Il2CppType 下标解出来的托管类型键（<see cref="ResolveInstantiatedType"/> 的实参判别用）。</summary>
    public TypeKey? ManagedTypeAt(int typeIndex) => ManagedTypeOf(ResolveType(typeIndex));

    private TypeConstraint ResolveType(int typeIndex, EvidenceSet? evidence, int depth)
    {
        var proof = evidence ?? EvidenceSet.Empty;
        if (depth >= 64)
        {
            return new TypeConstraint.Unknown(proof);
        }
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite)
        {
            return new TypeConstraint.Unknown(proof);
        }

        proof = proof.Union(model.Evidence);
        var coreLib = CoreLibAssemblyName();
        var resolved = model.Value.Kind switch
        {
            0x01 => new TypeConstraint.ManagedValue(
                new TypeKey(coreLib, "System", "Void"), proof),
            0x02 => Integer(1, Signedness.Unsigned, proof),
            0x03 => Integer(16, Signedness.Unsigned, proof, isCharacter: true),
            0x04 => Integer(8, Signedness.Signed, proof),
            0x05 => Integer(8, Signedness.Unsigned, proof),
            0x06 => Integer(16, Signedness.Signed, proof),
            0x07 => Integer(16, Signedness.Unsigned, proof),
            0x08 => Integer(32, Signedness.Signed, proof),
            0x09 => Integer(32, Signedness.Unsigned, proof),
            0x0A => Integer(64, Signedness.Signed, proof),
            0x0B => Integer(64, Signedness.Unsigned, proof),
            0x0C => new TypeConstraint.Float(32, proof),
            0x0D => new TypeConstraint.Float(64, proof),
            0x0E => new TypeConstraint.ManagedReference(
                new TypeKey(coreLib, "System", "String"), proof),
            // ELEMENT_TYPE_PTR：元素类型就在 Il2CppType.data.type 上（ECMA-335 II.23.2.12）。`char* p` 的 `load(p, i << 1)` 是 `p[i]`，
            // 没有元素类型就只能写成按字节的整数运算。
            0x0F => new TypeConstraint.NativePointer(
                model.Value.ElementTypeIndex is { } pointee ? ResolveType(pointee, proof, depth + 1) : null,
                MemoryRegion.UnknownHeap,
                proof),
            0x10 => model.Value.ElementTypeIndex is { } element
                ? WrapByRef(ResolveType(element, proof, depth + 1), model.Value.Attributes, proof)
                : new TypeConstraint.ManagedByRef(
                    TypeKeyFor(model.Value.TypeDefinitionIndex),
                    proof,
                    DirectionFrom(model.Value.Attributes)),
            0x11 => ValueType(model.Value.TypeDefinitionIndex, proof),
            0x12 => new TypeConstraint.ManagedReference(
                TypeKeyFor(model.Value.TypeDefinitionIndex),
                proof),
            0x13 or 0x1E => new TypeConstraint.ManagedReference(
                TypeParameterKey(model.Value),
                proof),
            // GENERICINST 是值类型还是引用类型由泛型定义决定：Nullable<T> / KeyValuePair<K,V> /
            // List<T>.Enumerator 这类实例化出来仍是结构体，按引用去型会让"取字段地址再读"被当成对象。
            0x15 => GenericInstanceType(model.Value, proof, depth),
            0x16 => new TypeConstraint.ManagedValue(
                new TypeKey(coreLib, "System", "TypedReference"), proof),
            0x18 => Integer(TargetPointerBits, Signedness.Signed, proof) with { IsNativeInteger = true },
            0x19 => Integer(TargetPointerBits, Signedness.Unsigned, proof) with { IsNativeInteger = true },
            0x1B => new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, proof),
            0x1C => new TypeConstraint.ManagedReference(
                new TypeKey(coreLib, "System", "Object"), proof),
            0x1D => ArrayType(model.Value.ElementTypeIndex, 1, proof),
            0x14 => ArrayType(
                model.Value.ElementTypeIndex,
                Math.Max(model.Value.ArrayRank, 2),
                proof),
            0x1F or 0x20 => model.Value.ElementTypeIndex is { } modified
                ? ResolveType(modified, proof, depth + 1)
                : new TypeConstraint.Unknown(proof),
            _ => new TypeConstraint.Unknown(proof)
        };
        // KIND_BYREF 已经包过一层。现代 il2cpp 更多是在底层类型上置 byref 位。
        return model.Value.Kind != 0x10 && model.Value.ByRef
            ? WrapByRef(resolved, model.Value.Attributes, proof)
            : resolved;
    }

    private static TypeConstraint WrapByRef(
        TypeConstraint inner,
        int attributes,
        EvidenceSet proof)
    {
        if (inner is TypeConstraint.ManagedByRef)
        {
            return inner;
        }

        // `out int` / `ref float`：被引用的是基元时也要带上类型键（System.Int32），否则栈槽定型、
        // 发射层的 out/ref 都对不上。
        return new TypeConstraint.ManagedByRef(
            ManagedTypeOf(inner) ?? ManagedArrayType.KeyOf(inner) ?? ByRefPointerStorage.KeyOf(inner),
            proof,
            DirectionFrom(attributes))
        {
            ErasedReference = inner is TypeConstraint.ManagedReference { Type: null }
        };
    }

    internal TypeConstraint RefineParameterByRefDirection(
        MethodDefinition method,
        int parameterSlot,
        int typeIndex,
        TypeConstraint resolved)
    {
        if (resolved is not TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } byRef
            || CustomAttributes is null
            || method.ParameterTokens.IsDefaultOrEmpty
            || (uint)parameterSlot >= (uint)method.ParameterTokens.Length)
        {
            return resolved;
        }

        var paramToken = method.ParameterTokens[parameterSlot];
        if (paramToken == 0)
        {
            return resolved;
        }

        // 与 CSharpTypeShellEmitter 完全对齐：仅带 [IsReadOnlyAttribute] 或 modreq(InAttribute) 的形参才是 C# 只读 `in T`；
        // 仅带 ParameterIn (0x0001) 而无只读证明的是互操作/内部绑定可变 `[In] ref T`（声明侧发射为 `ref T`），调用侧必须按 `ByRefDirection.Ref` 处理以避免 CS1620。
        if (HasRequiredInModifier(typeIndex)
            || CustomAttributes.HasParameterAttribute(method.DeclaringTypeIndex, paramToken, "System.Runtime.CompilerServices", "IsReadOnlyAttribute"))
        {
            return resolved;
        }

        return byRef with { Direction = ByRefDirection.Ref };
    }

    private bool HasRequiredInModifier(int typeIndex)
    {
        for (var depth = 0; depth < 8 && _facts.TypeModels.TryGetValue(typeIndex, out var model) && model.CanRewrite; depth++)
        {
            if (model.Value.Kind == 0x20
                && TypeKeyFor(model.Value.TypeDefinitionIndex) is { Namespace: "System.Runtime.InteropServices", Name: "InAttribute" })
            {
                return true;
            }
            if (model.Value.ElementTypeIndex is not { } next)
            {
                break;
            }
            typeIndex = next;
        }
        return false;
    }

    private static ByRefDirection DirectionFrom(int attributes)
    {
        const int parameterIn = 0x0001;
        const int parameterOut = 0x0002;
        var incoming = (attributes & parameterIn) != 0;
        var outgoing = (attributes & parameterOut) != 0;
        if (outgoing && !incoming)
        {
            return ByRefDirection.Out;
        }

        if (incoming && !outgoing)
        {
            return ByRefDirection.In;
        }

        return ByRefDirection.Ref;
    }

    /// <summary>
    /// 单维数组。il2cpp 为每个 <c>T[]</c> 都生成独立的 <c>Il2CppClass</c>，元素类型只在
    /// <c>Il2CppType.data.type</c> 里；把它落成名字带 <c>[]</c> 的 <see cref="TypeKey"/>，
    /// 下游才能认出"这是数组"，进而把 <c>+24</c> 读成 <c>Length</c>、下标读成元素访问。
    /// 元素类型解不出来时不假装是数组，仍退回"某个引用"。
    /// </summary>
    private TypeConstraint ArrayType(int? elementTypeIndex, int rank, EvidenceSet evidence)
    {
        if (elementTypeIndex is not { } index)
        {
            return new TypeConstraint.ManagedReference(null, evidence);
        }

        var element = ResolveType(index, evidence, 0);
        if (ManagedArrayType.TryCreate(element, rank, out var array))
        {
            return new TypeConstraint.ManagedReference(array, evidence);
        }

        if (CompoundTypeKeyOf(element) is { } compoundElement && rank >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return new TypeConstraint.ManagedReference(
                compoundElement with { Name = compoundElement.Name + suffix },
                evidence);
        }

        return new TypeConstraint.ManagedReference(null, evidence);
    }

    /// <summary>
    /// Recursively materializes a <see cref="TypeKey"/> for any <see cref="TypeConstraint"/>, including
    /// unmanaged pointers (<c>T*</c>, <c>void*</c>, <c>T**</c>), managed by-ref (<c>T</c>), single/multi-dimensional
    /// arrays (<c>T[]</c>, <c>T[,]</c>), and arrays of pointers (<c>T*[]</c>, <c>T*[,]</c>).
    /// </summary>
    private TypeKey? CompoundTypeKeyOf(TypeConstraint constraint)
    {
        if (ManagedArrayType.KeyOf(constraint) is { } direct)
        {
            return direct;
        }

        if (ByRefPointerStorage.KeyOf(constraint) is { } pointerKey)
        {
            return pointerKey;
        }

        return constraint switch
        {
            TypeConstraint.ManagedByRef { Type: { } byRefKey } => byRefKey,
            TypeConstraint.NativePointer pointer => MaterializePointerTypeKey(pointer),
            _ => null
        };
    }

    private TypeKey? MaterializePointerTypeKey(TypeConstraint.NativePointer pointer)
    {
        var stars = 0;
        TypeConstraint? current = pointer;
        while (current is TypeConstraint.NativePointer level)
        {
            stars++;
            current = level.Pointee;
        }

        var suffix = new string('*', stars);
        if (current is null or TypeConstraint.Unknown)
        {
            return new TypeKey(CoreLibAssemblyName(), "System", "Void" + suffix);
        }

        var innerKey = ManagedArrayType.KeyOf(current)
            ?? (current is TypeConstraint.ManagedByRef { Type: { } b } ? b : null);
        return innerKey is { } baseKey
            ? baseKey with { Name = baseKey.Name + suffix }
            : new TypeKey(CoreLibAssemblyName(), "System", "Void" + suffix);
    }

    private TypeConstraint GenericInstanceType(TypeModel model, EvidenceSet proof, int depth)
    {
        var key = InstantiatedTypeKey(model, proof, depth);
        var definition = model.GenericDefinitionIndex ?? model.TypeDefinitionIndex;
        return key is { } instantiated && definition is { } index && IsValueType(index)
            ? new TypeConstraint.ManagedValue(instantiated, proof)
            : new TypeConstraint.ManagedReference(key, proof);
    }

    private TypeConstraint ValueType(int? definitionIndex, EvidenceSet evidence) =>
        TypeKeyFor(definitionIndex) is { } type
            ? new TypeConstraint.ManagedValue(type, evidence)
            : new TypeConstraint.Unknown(evidence);

    private static TypeConstraint.Integer Integer(
        int width,
        Signedness signedness,
        EvidenceSet evidence,
        bool isCharacter = false) =>
        new(width, signedness, evidence, isCharacter);

    private readonly ConcurrentDictionary<TypeKey, Aapcs64Type?> _genericHfaCache = new();

    public Aapcs64Type Classify(TypeConstraint type)
    {
        if (type is TypeConstraint.ManagedValue { Type: { } key }
            && ClassifyHomogeneousFloatAggregate(key) is { } aggregate)
        {
            return aggregate;
        }

        return AbiType(type);
    }

    /// <summary>
    /// AAPCS64 §4.3.5 同构浮点聚合（HFA）分类：除普通结构体外，闭合泛型结构体（如
    /// <c>ValueTuple&lt;float, float&gt;</c>、<c>KeyValuePair&lt;float, float&gt;</c>、
    /// <c>ValueTuple&lt;Vector2, float&gt;</c>）在 libil2cpp 生成的 C++ 结构体里同样是连续
    /// 1..4 个同宽 float/double 字段，按 ABI 走 <c>v0..v3</c> 而非 <c>x0</c>/<c>x0+x1</c>/sret。
    /// </summary>
    private Aapcs64Type? ClassifyHomogeneousFloatAggregate(TypeKey key)
    {
        if (!LooksGeneric(key))
        {
            return TypeDefinitionFor(key) is { } definition
                ? _abiValueLayout.ClassifyHomogeneousFloatAggregate(_facts, definition, attributes: CustomAttributes)
                : null;
        }

        var cacheable = !ContainsTypeParameter(key);
        if (cacheable && _genericHfaCache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        Aapcs64Type? computed = null;
        var components = new List<int>(4);
        if (CollectGenericFloatComponents(key, components, 0, out var totalSize)
            && components.Count is >= 1 and <= 4)
        {
            var elementBits = components[0];
            if (components.All(bits => bits == elementBits)
                && totalSize == (long)components.Count * (elementBits / 8))
            {
                computed = Aapcs64Type.Hfa(
                    elementBits == 64 ? Aapcs64TypeKind.Float64 : Aapcs64TypeKind.Float32,
                    components.Count);
            }
        }

        if (cacheable)
        {
            _genericHfaCache[key] = computed;
        }

        return computed;
    }

    private bool CollectGenericFloatComponents(
        TypeKey key,
        List<int> components,
        int depth,
        out long totalSize)
    {
        totalSize = 0;
        if (depth > 8 || components.Count > 4)
        {
            return false;
        }

        if (!LooksGeneric(key))
        {
            if (TypeDefinitionFor(key) is not { } definition
                || _abiValueLayout.ClassifyHomogeneousFloatAggregate(_facts, definition, attributes: CustomAttributes) is not { } hfa)
            {
                return false;
            }

            var bits = hfa.HomogeneousElementKind == Aapcs64TypeKind.Float64 ? 64 : 32;
            for (var index = 0; index < hfa.HomogeneousElementCount; index++)
            {
                components.Add(bits);
            }

            totalSize = hfa.Size;
            return components.Count <= 4;
        }

        if (GenericValueLayout(key) is not { Fields.Length: > 0 } layout)
        {
            return false;
        }

        long expectedOffset = 0;
        foreach (var field in layout.Fields)
        {
            if (field.Offset != expectedOffset || field.Size <= 0)
            {
                return false;
            }

            switch (field.Type)
            {
                case TypeConstraint.Float { Width: var width } when width is 32 or 64 && field.Size == width / 8:
                    components.Add(width);
                    break;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } when field.Size == 4:
                    components.Add(32);
                    break;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } when field.Size == 8:
                    components.Add(64);
                    break;
                case TypeConstraint.ManagedValue { Type: var nested }:
                    if (!CollectGenericFloatComponents(nested, components, depth + 1, out var nestedSize)
                        || nestedSize != field.Size)
                    {
                        return false;
                    }

                    break;
                default:
                    return false;
            }

            if (components.Count > 4)
            {
                return false;
            }

            expectedOffset += field.Size;
        }

        totalSize = layout.Size;
        return expectedOffset == layout.Size;
    }

    /// <summary>
    /// 按值传的实参的形状（见接口）。类型实参里还有没绑定的类型形参时不一概按指针：布局与那些形参无关的值类型体积是定的
    /// （泛型类里的嵌套结构体都带着外层的 T，<c>WorldSystem&lt;T&gt;.AreaIndexes</c> 的字段全是 short，12 字节、两个通用寄存器），照按值的规则排。
    /// 判据是实例布局算得出：<see cref="GenericValueLayout"/> 碰到落在没绑定形参上的字段就放弃，算得出就是与它们无关。
    /// 完整共享的占位（体积运行时才知道）照旧按指针。
    /// </summary>
    public Aapcs64Type ClassifyParameter(TypeConstraint type)
    {
        if (type is TypeConstraint.ManagedValue { Type: var key }
            && (AbiTypeKeys.IsFullyBound(key) || IsLayoutBound(key))
            && TryClassifyValueTypeReturn(type) is { } byValue
            && (_abiValueLayout.IsTwoRegisterAggregate(byValue)
                || _abiValueLayout.IsIndirectStructureReturn(byValue)))
        {
            return byValue;
        }

        return Classify(type);
    }

    private static TypeKey SanitizeSharedMarkersToBareParams(TypeKey key, ref int counter)
    {
        if (!key.IsConstructed && FullySharedGenericAbi.ContainsMarker(key.Name))
        {
            return new TypeKey(string.Empty, string.Empty, $"__fgs_open_{counter++}");
        }

        if (!key.IsConstructed)
        {
            return key;
        }

        var changed = false;
        var args = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
        foreach (var arg in key.Arguments)
        {
            var next = SanitizeSharedMarkersToBareParams(arg, ref counter);
            changed |= next != arg;
            args.Add(next);
        }

        return changed ? new TypeKey(key.Assembly, key.Namespace, key.Name, args.MoveToImmutable()) : key;
    }

    /// <summary>类型实参没全绑定（留着共享代码自己的 T 或 FGS 占位）、但实例布局与它们无关的泛型值类型（如 ArraySegment&lt;T&gt;、Span&lt;T&gt;、NativeArray&lt;T&gt;）。</summary>
    private bool IsLayoutBound(TypeKey key)
    {
        if (!key.IsConstructed)
        {
            return false;
        }

        var counter = 0;
        var sanitized = SanitizeSharedMarkersToBareParams(key, ref counter);
        return GenericValueLayout(sanitized, allowOpenTypeParameterAsReference: false) is not null;
    }

    public Aapcs64Type? TryClassifyValueTypeReturn(TypeConstraint type)
    {
        // script 把 ≤8 字节 struct 的 C++ 签名写成 int32_t/int64_t 时，
        // Preferred 会先收成 Enum。那仍是同一颗值类型，按字段体积走 AAPCS64。
        if (type is TypeConstraint.Enum { Type: { } enumType } enumeration)
        {
            return TryClassifyValueTypeReturn(
                new TypeConstraint.ManagedValue(enumType, enumeration.Evidence));
        }

        if (type is not TypeConstraint.ManagedValue managed || IsSystemVoid(managed))
        {
            return null;
        }

        if (Classify(managed) is { IsHomogeneousAggregate: true } homogeneous)
        {
            return homogeneous;
        }

        if (IsSystemNumericPrimitive(managed))
        {
            return AbiType(managed);
        }

        // 泛型实例必须先按实参重算体积与对齐。定义表字段还是 VAR，量出来的是
        // 「两个指针」的开定义布局，会把 KVP<int,int> 错收成 16 字节。
        if (LooksGeneric(managed.Type)
            && GenericValueLayout(managed.Type, allowOpenTypeParameterAsReference: true) is { Size: > 0 } genericLayout)
        {
            return _abiValueLayout.FromUnboxedSize((int)genericLayout.Size, (int)genericLayout.Alignment);
        }

        if (TypeDefinitionFor(managed.Type) is { } definition
            && _abiValueLayout.TryClassifyManagedValueReturn(_facts, definition, CustomAttributes) is { } classified)
        {
            if (_runtimeLayout is null
                && _facts.Types.TryGetValue(definition, out var defFact)
                && defFact.Value.InstanceSize is { } rawSize
                && rawSize == TargetPointerSize * 2
                && _abiValueLayout.TryMeasureSequentialLayout(_facts, definition, 0, attributes: CustomAttributes) is { } measured
                && measured.Size > classified.Size)
            {
                return _abiValueLayout.FromUnboxedSize(measured.Size, measured.Alignment);
            }

            return classified;
        }

        return UnboxedInstanceSize(managed.Type) is { } size
            ? _abiValueLayout.FromUnboxedSize(size)
            : null;
    }

    private static bool IsSystemVoid(TypeConstraint.ManagedValue type) =>
        type.Type.Namespace == "System" && type.Type.Name == "Void";

    private static bool IsSystemNumericPrimitive(TypeConstraint.ManagedValue type) =>
        type.Type.Namespace == "System"
        && type.Type.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
            or "Single" or "Double" or "Char";

    /// <summary>入口和直接调用按每个签名位置的实例布局排寄存器。其余槽的共享占位不改变这一位。</summary>
    private TypeConstraint? InstanceValue(
        int typeIndex, TypeConstraint declared, ImmutableArray<int> classArguments, ImmutableArray<int> methodArguments)
    {
        if (classArguments.IsDefaultOrEmpty && methodArguments.IsDefaultOrEmpty
            || !_facts.TypeModels.TryGetValue(typeIndex, out var model)
            || !model.CanRewrite || model.Value.ByRef || model.Value.Kind == 0x10
            || !MentionsTypeParameter(model.Value, 0)
            || LayoutDependsOnGenericParameter(typeIndex, 0, classArguments, methodArguments))
            return null;

        var closed = ResolveInstantiatedType(typeIndex, classArguments, methodArguments, declared.Evidence);
        return closed is TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float
            && !TypeConstraintShape.Same(closed, declared) ? closed : null;
    }

    private static bool MentionsObjectPlaceholder(TypeKey key) =>
        (key.Namespace == "System" && key.Name == "Object" && key.Arguments.IsEmpty)
        || key.Arguments.Any(MentionsObjectPlaceholder);

    private Aapcs64Type AbiTypeForModel(
        int typeModelIndex,
        TypeConstraint fallback,
        bool genericParametersAreReferences = false,
        ImmutableArray<int> classArguments = default,
        ImmutableArray<int> methodArguments = default,
        MethodKey? methodFallback = null)
    {
        if (_facts.TypeModels.TryGetValue(typeModelIndex, out var model)
            && model.CanRewrite)
        {
            // byref / IL2CPP_TYPE_BYREF 在 ABI 上就是一枚指针。不能再按底层值类型去认 HFA，
            // 否则 `ref Vector3` 会被摊到 v 寄存器。
            if (model.Value.ByRef || model.Value.Kind == 0x10)
            {
                return Aapcs64Type.Pointer;
            }

            if (model.Value.Kind == 0x11
                && model.Value.TypeDefinitionIndex is { } typeDefinition
                && _abiValueLayout.ClassifyHomogeneousFloatAggregate(_facts, typeDefinition, attributes: CustomAttributes)
                    is { } aggregate)
            {
                return aggregate;
            }

            // 非 HFA 值类型（含泛型实例 ValueTuple<,> / KeyValuePair<,>）按体积走 AAPCS64 B.3/C.10：
            // ≤8 字节一个通用寄存器，9–16 字节两个，>16 字节传副本地址。当成指针会把 9–16 字节的
            // 第二个寄存器让给后面的形参，整排（连同隐藏的 MethodInfo*）错一位。量不出体积才退回旧路。
            // 类型里还有没定的泛型参数时：完全共享代码（__Il2CppFullySharedGenericType）按指针传；
            // 引用共享代码（<object, …>）或混合共享中仅引用位置开放的泛型结构体，每个引用 T 都是指针（如 KeyValuePair<TKey, TValue> = 16B = 2 GPR）。
            if (model.Value.Kind is 0x11 or 0x15
                && fallback is TypeConstraint.ManagedValue)
            {
                if (!LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, methodFallback))
                {
                    if (TryClassifyValueTypeReturn(fallback) is { } measured)
                    {
                        return measured;
                    }

                    if ((model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } fixedOwner
                        && _abiValueLayout.TryClassifyReferenceSharedValue(_facts, fixedOwner, model.Value.GenericArgumentTypeIndices) is { } fixedShared)
                    {
                        return fixedShared;
                    }
                }
                else if (genericParametersAreReferences
                    && (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } genericOwner
                    && _abiValueLayout.TryClassifyReferenceSharedValue(_facts, genericOwner, model.Value.GenericArgumentTypeIndices) is { } sharedMeasured)
                {
                    return sharedMeasured;
                }
            }
        }

        // AAPCS64：不是 HFA 的值类型 ≤16 字节按值占 ceil(体积/8) 个通用寄存器，>16 字节才传地址（一枚指针）。
        // 9–16 字节的（ValueTuple<引用, 枚举>、Decimal……）占两格；按一枚指针算，其后的实参与隐藏 MethodInfo* 全错一格。
        // 类型里还有没定的泛型参数（共享实现里的 Nullable<T>）时体积编译期不知道，完整泛型共享按指针传，不套这条。
        var maxDirectAggregateBytes = _abiDescriptor.Abi.ToSpec().MaxDirectAggregateReturnBytes;
        if (fallback is TypeConstraint.ManagedValue { Type: var valueType }
            && !LayoutDependsOnGenericParameter(typeModelIndex, 0, classArguments, methodArguments, methodFallback)
            && UnboxedInstanceSize(valueType) is { } size
            && size > TargetPointerSize
            && size <= maxDirectAggregateBytes
            && _abiValueLayout.FromUnboxedSize(size) is { } aggregateType)
        {
            return aggregateType;
        }

        return AbiType(fallback);
    }

    /// <summary>
    /// 类型的布局是否随完全共享（FGS）类型参数变：
    /// <ul>
    ///   <li>byref / 指针 / 引用类型（类、数组、string、object、非值泛型类）恒为 8 字节指针，返回 <c>false</c>；</li>
    ///   <li><c>__Il2CppFullySharedGenericType</c> / <c>__Il2CppFullySharedGenericStructType</c> 占位体积未知，返回 <c>true</c>；</li>
    ///   <li><c>VAR</c> / <c>MVAR</c> 若元数据声明了引用类型约束（<c>where T : class</c> 或非接口类约束）或实例实参表（<paramref name="bound"/>/<paramref name="methodBound"/>/方法键实参）
    ///       已将其绑定到非 FGS 类型（如 <c>System.Object</c> 或具体类型），则体积固定、返回 <c>false</c>；否则返回 <c>true</c>；</li>
    ///   <li>值类型（含嵌套结构体与泛型值类型实例）递归按全部非静态实例字段图判定，不依赖任何硬编码类型白名单。</li>
    /// </ul>
    /// </summary>
    private bool LayoutDependsOnGenericParameter(
        int typeModelIndex,
        int depth,
        ImmutableArray<int> bound = default,
        ImmutableArray<int> methodBound = default,
        MethodKey? methodFallback = null)
    {
        if (!MentionsGenericOrFgsPlaceholder(typeModelIndex, 0))
        {
            return false;
        }

        if (depth > 6 || !_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return true;
        }

        // byref（ref T）与指针（T*）永远占 8 字节，不随 T 变布局；CMOD_REQD/CMOD_OPT 透传底层元素。
        if (model.Value.ByRef || model.Value.Kind is 0x0F or 0x10)
        {
            return false;
        }

        if (model.Value.Kind is 0x1F or 0x20 && model.Value.ElementTypeIndex is { } unwrapped)
        {
            return LayoutDependsOnGenericParameter(unwrapped, depth + 1, bound, methodBound, methodFallback);
        }

        // 完全共享占位本身体积未知。
        if (IsFgsPlaceholderTypeIndex(typeModelIndex))
        {
            return true;
        }

        // VAR / MVAR：优先看元数据引用约束，再看实例化实参表（混合共享如 <object, __Il2CppFullySharedGenericType>）。
        if (model.Value.Kind is 0x13 or 0x1E)
        {
            return TypeParameterLayoutDepends(typeModelIndex, model.Value, depth, bound, methodBound, methodFallback);
        }

        // string / 非占位 class / array / object / szarray 恒为 8 字节托管引用指针；基元与 Void 体积固定。
        if (model.Value.Kind is 0x0E or 0x12 or 0x14 or 0x1C or 0x1D
            || model.Value.Kind is (>= 0x01 and <= 0x0D) or 0x18 or 0x19)
        {
            return false;
        }

        if ((model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is not { } definition
            || !_facts.Types.TryGetValue(definition, out var type))
        {
            return true;
        }

        // 泛型类（如 Dictionary<TKey, TValue>、ObservablePref<TValue>）恒为 8 字节堆引用指针。
        if (!IsValueType(definition))
        {
            return false;
        }

        // 这一层实例的实参：里面提到外层的 VAR / MVAR 时先换成外层的实参。
        var arguments = model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
            ? bound
            : [.. model.Value.GenericArgumentTypeIndices.Select(argument => Bound(argument, bound, methodBound))];
        // 嵌套值类型（未自带 GenericArgumentTypeIndices）的 VAR 仍沿用外层类的实参表与方法回退。
        var fieldMethodFallback = model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty ? methodFallback : null;
        for (var index = type.Value.Fields.Start; index < type.Value.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.TypeIndex is not { } fieldType
                || !_facts.TypeModels.TryGetValue(fieldType, out var fieldModel))
            {
                return true;
            }

            if (IsStaticField(field.Value))
            {
                continue;
            }

            // 解包 volatile 等 CMOD_REQD/CMOD_OPT 修饰，再优先排除 ref 字段（Span<T>._reference / ByReference<T>._value）与 T* 指针字段：
            // 它们即使 Kind == 0x13 (VAR) 也是固定 8 字节指针，布局绝不随 T 变化！
            var effectiveFieldType = fieldType;
            var effectiveFieldModel = fieldModel.Value;
            for (var modDepth = 0; modDepth < 4 && effectiveFieldModel.Kind is 0x1F or 0x20 && effectiveFieldModel.ElementTypeIndex is { } nextElem; modDepth++)
            {
                if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
                {
                    break;
                }

                effectiveFieldType = nextElem;
                effectiveFieldModel = nextModel.Value;
            }

            if (effectiveFieldModel.ByRef || effectiveFieldModel.Kind is 0x0F or 0x10)
            {
                continue;
            }

            if (effectiveFieldModel.Kind is 0x13 or 0x1E)
            {
                if (TypeParameterLayoutDepends(effectiveFieldType, effectiveFieldModel, depth + 1, arguments, methodBound, fieldMethodFallback))
                {
                    return true;
                }

                continue;
            }

            if (IsFgsPlaceholderTypeIndex(effectiveFieldType))
            {
                return true;
            }

            if ((effectiveFieldModel.GenericDefinitionIndex ?? effectiveFieldModel.TypeDefinitionIndex) is { } fieldDefinition
                && IsValueType(fieldDefinition)
                && LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1, arguments, methodBound, fieldMethodFallback))
            {
                return true;
            }
        }

        return false;
    }

    private bool TypeParameterLayoutDepends(
        int typeModelIndex,
        TypeModel model,
        int depth,
        ImmutableArray<int> classBound,
        ImmutableArray<int> methodBound,
        MethodKey? methodFallback)
    {
        // 运行时实例表若已将该类型形参显式绑定为 FGS 占位类型（如 __Il2CppFullySharedGenericStructType），
        // 必须直接信任编译出的 FGS ABI，绝不能被元数据约束推断反向覆盖（如 where TEnum : struct, TClass）。
        if (TypeParameterPosition(model) is { } boundPosition && boundPosition >= 0)
        {
            if (model.Kind == 0x13 && !classBound.IsDefault && boundPosition < classBound.Length
                && IsFgsPlaceholderTypeIndex(classBound[boundPosition]))
            {
                return true;
            }

            if (model.Kind == 0x1E && !methodBound.IsDefault && boundPosition < methodBound.Length
                && IsFgsPlaceholderTypeIndex(methodBound[boundPosition]))
            {
                return true;
            }
        }

        if (IsReferenceConstrainedTypeParameter(model))
        {
            return false;
        }

        if (TypeParameterPosition(model) is { } position && position >= 0)
        {
            if (model.Kind == 0x13)
            {
                if (!classBound.IsDefault && position < classBound.Length)
                {
                    var boundArg = classBound[position];
                    return boundArg == typeModelIndex
                        || ArgumentLayoutDepends(boundArg, depth + 1, classBound, methodBound);
                }

                if (methodFallback is { DeclaringType.Arguments: { IsDefaultOrEmpty: false } ownerArgs }
                    && position < ownerArgs.Length)
                {
                    return TypeKeyArgumentLayoutDepends(ownerArgs[position]);
                }
            }
            else if (model.Kind == 0x1E)
            {
                if (!methodBound.IsDefault && position < methodBound.Length)
                {
                    var boundArg = methodBound[position];
                    return boundArg == typeModelIndex
                        || ArgumentLayoutDepends(boundArg, depth + 1, classBound, methodBound);
                }

                if (methodFallback is { Arguments: { IsDefaultOrEmpty: false } mArgs }
                    && position < mArgs.Length)
                {
                    return TypeKeyArgumentLayoutDepends(mArgs[position]);
                }
            }
        }

        return true;
    }

    private bool TypeKeyArgumentLayoutDepends(TypeKey argument)
    {
        if (ManagedArrayType.IsArray(argument))
        {
            return false;
        }

        if (FullySharedGenericAbi.ContainsMarker(argument.Name)
            || FullySharedGenericAbi.ContainsMarker(argument.Namespace)
            || IsBareTypeParameter(argument))
        {
            return true;
        }

        if (argument.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        return LayoutVariesWithGenericParameter(argument) ?? FullySharedGenericAbi.LayoutVariesWithShared(argument);
    }

    /// <summary>实参表里的 VAR / MVAR 换成外层实例的实参；外层没给时原样。</summary>
    private int Bound(int argument, ImmutableArray<int> bound, ImmutableArray<int> methodBound)
    {
        if (!_facts.TypeModels.TryGetValue(argument, out var model)
            || TypeParameterPosition(model.Value) is not { } position
            || position < 0)
        {
            return argument;
        }

        if (model.Value.Kind == 0x13 && !bound.IsDefault && position < bound.Length)
        {
            return bound[position];
        }

        if (model.Value.Kind == 0x1E && !methodBound.IsDefault && position < methodBound.Length)
        {
            return methodBound[position];
        }

        return argument;
    }

    /// <summary>放进字段/返回位置的实参是否让布局随 FGS 变：FGS 占位、未约束的开放类型参数、或布局随 FGS 变的值类型。数组、类、string、object、指针、byref 只是一格引用。</summary>
    private bool ArgumentLayoutDepends(
        int argument,
        int depth,
        ImmutableArray<int> classBound = default,
        ImmutableArray<int> methodBound = default)
    {
        if (depth > 6 || !_facts.TypeModels.TryGetValue(argument, out var model))
        {
            return true;
        }

        if (model.Value.ByRef || model.Value.Kind is 0x0F or 0x10)
        {
            return false;
        }

        if (model.Value.Kind is 0x1F or 0x20 && model.Value.ElementTypeIndex is { } modElem)
        {
            return ArgumentLayoutDepends(modElem, depth + 1, classBound, methodBound);
        }

        if (IsFgsPlaceholderTypeIndex(argument))
        {
            return true;
        }

        return model.Value.Kind switch
        {
            0x13 or 0x1E => !IsReferenceConstrainedTypeParameter(model.Value),
            0x0E or 0x12 or 0x14 or 0x1C or 0x1D => false,
            0x11 or 0x15 => (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } definition
                && IsValueType(definition)
                && LayoutDependsOnGenericParameter(argument, depth + 1, classBound, methodBound),
            _ => false
        };
    }

    private bool IsFgsPlaceholderTypeIndex(int typeModelIndex) =>
        _facts.TypeModels.TryGetValue(typeModelIndex, out var model)
        && (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } definition
        && _facts.Types.TryGetValue(definition, out var type)
        && FullySharedGenericAbi.ContainsMarker(type.Value.Name);

    /// <summary>
    /// 元数据中该类型形参是否具备引用类型保证（<c>where T : class</c> 标志位 <c>0x0004</c>，或非接口/非 ValueType 的具体类约束如 <c>where T : ObservablePref&lt;TValue&gt;</c>）。
    /// 在 IL2CPP 中，满足引用约束的类型形参恒以 8 字节 <c>RuntimeObject*</c> 共享，绝不走 FGS <c>void*</c> 或 <c>il2cppRetVal</c>。
    /// </summary>
    private bool IsReferenceConstrainedTypeParameter(TypeModel model, HashSet<int>? visited = null)
    {
        if (model.Kind is not (0x13 or 0x1E)
            || model.GenericParameterIndex is not { } gpIndex
            || !_facts.GenericParameters.TryGetValue(gpIndex, out var gpInfo))
        {
            return false;
        }

        visited ??= [];
        if (!visited.Add(gpIndex))
        {
            return false;
        }

        if (_facts.TryGetGenericParameterFlags(gpInfo.IsMethod, gpInfo.OwnerIndex, gpInfo.Position, out var flags))
        {
            // where T : struct（NotNullableValueTypeConstraint）恒为值类型，即便同时声明了类类型形参约束
            // （如 EnumClassUtils<TClass>.Parse<TEnum> where TEnum : struct, TClass）也绝不能误判为引用类型。
            if ((flags & (int)GenericParameterConstraintFlags.NotNullableValueTypeConstraint) != 0)
            {
                return false;
            }

            if ((flags & (int)GenericParameterConstraintFlags.ReferenceTypeConstraint) != 0)
            {
                return true;
            }
        }

        var ownerConstraints = _facts.GenericConstraints(gpInfo.IsMethod, gpInfo.OwnerIndex);
        if (ownerConstraints is null)
        {
            return false;
        }

        ImmutableArray<int> constraintIndices = default;
        if (!ownerConstraints.TryGetValue(FactDb.PositionalParameterKey(gpInfo.Position), out constraintIndices)
            && !ownerConstraints.TryGetValue(gpInfo.Name, out constraintIndices))
        {
            return false;
        }

        foreach (var constraintIndex in constraintIndices)
        {
            if (!_facts.TypeModels.TryGetValue(constraintIndex, out var cModel))
            {
                continue;
            }

            var current = cModel.Value;
            for (var mod = 0; mod < 4 && current.Kind is 0x1F or 0x20 && current.ElementTypeIndex is { } next; mod++)
            {
                if (!_facts.TypeModels.TryGetValue(next, out var nextModel))
                {
                    break;
                }

                current = nextModel.Value;
            }

            if (current.Kind is 0x13 or 0x1E && IsReferenceConstrainedTypeParameter(current, visited))
            {
                return true;
            }

            if (current.Kind is (0x12 or 0x15)
                && (current.GenericDefinitionIndex ?? current.TypeDefinitionIndex) is { } defIdx
                && _facts.Types.TryGetValue(defIdx, out var defType)
                && defType.Value.IsInterfaceFlag != true
                && !IsValueType(defIdx)
                && !(defType.Value.Namespace == "System" && defType.Value.Name is "Object" or "ValueType" or "Enum"))
            {
                return true;
            }
        }

        return false;
    }

    private bool IsReferenceConstrainedInMethod(MethodKey method, string parameterName)
    {
        if (ResolveScopedParameter(new TypeKey(string.Empty, string.Empty, parameterName), method) is { HasReferenceTypeConstraint: true })
        {
            return true;
        }

        return ConstraintClassUncached(method, parameterName) is { } constraint
            && !(constraint.Namespace == "System" && constraint.Name is "Object" or "ValueType" or "Enum" && constraint.Arguments.IsDefaultOrEmpty);
    }

    /// <summary>types 表里这个类型（含泛型实参、元素类型，逐层）用到了类型参数 VAR / MVAR 或完全共享占位。</summary>
    private bool MentionsGenericOrFgsPlaceholder(int typeModelIndex, int depth)
    {
        if (depth > 8 || !_facts.TypeModels.TryGetValue(typeModelIndex, out var model))
        {
            return false;
        }

        return model.Value.Kind is 0x13 or 0x1E
            || IsFgsPlaceholderTypeIndex(typeModelIndex)
            || model.Value.ElementTypeIndex is { } element && MentionsGenericOrFgsPlaceholder(element, depth + 1)
            || !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
               && model.Value.GenericArgumentTypeIndices.Any(argument => MentionsGenericOrFgsPlaceholder(argument, depth + 1));
    }

    /// <inheritdoc cref="IInstanceFieldLookup.LayoutVariesWithGenericParameter"/>
    public bool? LayoutVariesWithGenericParameter(TypeKey type, TypeKey? contextDeclaringType = null) =>
        LayoutVariesWithGenericParameterCore(type, contextDeclaringType, depth: 0);

    private bool? LayoutVariesWithGenericParameterCore(TypeKey type, TypeKey? contextDeclaringType, int depth)
    {
        if (depth > 6)
        {
            return true;
        }

        if (ManagedArrayType.IsArray(type))
        {
            return false;
        }

        if (FullySharedGenericAbi.ContainsMarker(type.Name) || FullySharedGenericAbi.ContainsMarker(type.Namespace))
        {
            return true;
        }

        if (IsBareTypeParameter(type))
        {
            return SemanticMethodContext.Current is { } currentMethod
                && IsReferenceConstrainedInMethod(currentMethod, type.Name)
                    ? false
                    : true;
        }

        var definition = MatchUniqueType(type);
        if (definition is null
            && TypeDefinitionFor(type) is { } defIdx
            && _facts.Types.TryGetValue(defIdx, out var defFact))
        {
            definition = defFact.Value;
        }

        if (definition is null)
        {
            return null;
        }

        if (!IsValueType(definition.Index))
        {
            return false;
        }

        // 若结构体所有类型实参均为非开放具体类型，且自身不是嵌套在泛型外层内的开放类型，则布局确定。
        var hasOpenArg = !type.Arguments.IsDefaultOrEmpty
            && type.Arguments.Any(arg =>
                IsBareTypeParameter(arg)
                || FullySharedGenericAbi.IsFullySharedGenericType(arg)
                || arg.Arguments.Length > 0);
        if (!hasOpenArg && !TypeHasGenericParameters(definition.Index) && definition.DeclaringTypeIndex is null)
        {
            return false;
        }

        for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
        {
            if (!_facts.Fields.TryGetValue(index, out var field)
                || field.Value.TypeIndex is not { } fieldType
                || !_facts.TypeModels.TryGetValue(fieldType, out var fieldModel))
            {
                return null;
            }

            if (IsStaticField(field.Value))
            {
                continue;
            }

            var effectiveFieldType = fieldType;
            var effectiveFieldModel = fieldModel.Value;
            for (var modDepth = 0; modDepth < 4 && effectiveFieldModel.Kind is 0x1F or 0x20 && effectiveFieldModel.ElementTypeIndex is { } nextElem; modDepth++)
            {
                if (!_facts.TypeModels.TryGetValue(nextElem, out var nextModel))
                {
                    break;
                }

                effectiveFieldType = nextElem;
                effectiveFieldModel = nextModel.Value;
            }

            if (effectiveFieldModel.ByRef || effectiveFieldModel.Kind is 0x0F or 0x10)
            {
                continue;
            }

            if (effectiveFieldModel.Kind is 0x13 or 0x1E)
            {
                if (IsReferenceConstrainedTypeParameter(effectiveFieldModel))
                {
                    continue;
                }

                if (effectiveFieldModel.Kind == 0x13
                    && !type.Arguments.IsDefaultOrEmpty
                    && TypeParameterPosition(effectiveFieldModel) is { } pos
                    && pos >= 0
                    && pos < type.Arguments.Length)
                {
                    var arg = type.Arguments[pos];
                    var argVaries = LayoutVariesWithGenericParameterCore(arg, contextDeclaringType, depth + 1)
                        ?? FullySharedGenericAbi.LayoutVariesWithShared(arg);
                    if (argVaries)
                    {
                        return true;
                    }

                    continue;
                }

                return true;
            }

            if (IsFgsPlaceholderTypeIndex(effectiveFieldType))
            {
                return true;
            }

            if ((effectiveFieldModel.GenericDefinitionIndex ?? effectiveFieldModel.TypeDefinitionIndex) is { } fieldDefIdx
                && IsValueType(fieldDefIdx))
            {
                if (ResolveType(effectiveFieldType) is TypeConstraint.ManagedValue { Type: var nestedVal })
                {
                    // 用外层的 type.Arguments 代换嵌套值类型实参里的开放位置形参。
                    var substituted = SubstituteTypeKeyArguments(nestedVal, type.Arguments);
                    var nestedVaries = LayoutVariesWithGenericParameterCore(substituted, contextDeclaringType, depth + 1)
                        ?? LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1);
                    if (nestedVaries)
                    {
                        return true;
                    }
                }
                else if (LayoutDependsOnGenericParameter(effectiveFieldType, depth + 1))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private TypeKey SubstituteTypeKeyArguments(TypeKey target, ImmutableArray<TypeKey> outerArguments)
    {
        if (outerArguments.IsDefaultOrEmpty)
        {
            return target;
        }

        if (IsBareTypeParameter(target)
            && TypeParameterSlot(target) is { } slot
            && slot >= 0
            && slot < outerArguments.Length)
        {
            return outerArguments[slot];
        }

        if (target.Arguments.IsDefaultOrEmpty)
        {
            return target;
        }

        var changed = false;
        var builder = ImmutableArray.CreateBuilder<TypeKey>(target.Arguments.Length);
        foreach (var arg in target.Arguments)
        {
            var next = SubstituteTypeKeyArguments(arg, outerArguments);
            if (next != arg)
            {
                changed = true;
            }

            builder.Add(next);
        }

        return changed ? target with { GenericArguments = builder.MoveToImmutable() } : target;
    }

    private static Aapcs64Type AbiType(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: 32 } => Aapcs64Type.Float32,
        TypeConstraint.Float => Aapcs64Type.Float64,
        TypeConstraint.Integer integer when integer.Width <= 32 => Aapcs64Type.Int32,
        TypeConstraint.Integer => Aapcs64Type.Int64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Single"
        } => Aapcs64Type.Float32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Double"
        } => Aapcs64Type.Float64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16"
                or "Int32" or "UInt32"
        } => Aapcs64Type.Int32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
        } => Aapcs64Type.Int64,
        _ => Aapcs64Type.Pointer
    };

    private readonly ConcurrentDictionary<int, TypeKey?> _typeKeyForCache = new();

    /// <summary>
    /// 类型定义的键。嵌套类型（<c>List&lt;T&gt;.Enumerator</c>）的 metadata 命名空间是空的、短名又和
    /// <c>Dictionary&lt;K,V&gt;.Enumerator</c> / <c>HashSet&lt;T&gt;.Enumerator</c> 撞车，所以命名空间位写外层的全名
    /// （<c>System.Collections.Generic.List`1</c>）——与 script.json 把 <c>Inputs.PlayerActions</c> 拆成
    /// Namespace=Inputs 的写法一致，<see cref="MatchesOwner"/> 按 DeclaringTypeIndex 对得上。
    /// </summary>
    private TypeKey? TypeKeyFor(int? definitionIndex, HashSet<int>? visiting = null)
    {
        if (definitionIndex is not { } index)
        {
            return null;
        }

        if (_typeKeyForCache.TryGetValue(index, out var cached))
        {
            return cached;
        }

        visiting ??= [];
        if (!visiting.Add(index))
        {
            return null;
        }

        TypeKey? result = null;
        try
        {
            if (_facts.Types.TryGetValue(index, out var definition) && definition.CanRewrite)
            {
                var ns = definition.Value.Namespace;
                if (definition.Value.DeclaringTypeIndex is { } outer
                    && outer != index
                    && TypeKeyFor(outer, visiting) is { } parent)
                {
                    ns = parent.FullName;
                }

                result = new TypeKey(definition.Value.AssemblyName, ns, definition.Value.Name);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
                {
                    Console.Error.WriteLine(
                        $"[typekey] idx={index} ns='{definition.Value.Namespace}' name='{definition.Value.Name}'"
                        + $" outer={definition.Value.DeclaringTypeIndex?.ToString() ?? "-"}"
                        + $" inst={definition.Value.InstanceSize?.ToString() ?? "-"}"
                        + $" -> {result}");
                }
            }
        }
        finally
        {
            visiting.Remove(index);
        }

        _typeKeyForCache[index] = result;
        return result;
    }

    /// <summary>
    /// 诊断：一个 <see cref="TypeKey"/> 在这张事实表里到底对应哪些类型定义、解析器各自
    /// 挑中了谁。只在 <c>IL2CPP_TRACE_TYPEKEY=1</c> 时被调用，用来判断「键撞车」是不是
    /// 字段/ABI 解析失败的根因，不参与正常路径。
    /// </summary>
    internal string DescribeKey(TypeKey key)
    {
        var types = TypesMatching(key, null);
        var builder = new System.Text.StringBuilder();
        builder.Append($"key={key} matches={types.Length} def={TypeDefinitionFor(key)?.ToString() ?? "-"}");
        foreach (var type in types.Take(4))
        {
            builder.Append(Describe(type));
        }

        var named = TypesNamedLike(key);
        builder.Append($" named={named.Length}");
        foreach (var type in named.Take(6))
        {
            builder.Append(Describe(type));
        }

        return builder.ToString();
    }

    private static string Describe(TypeDefinition type) =>
        $" | idx={type.Index} ns='{type.Namespace}' name='{type.Name}'"
        + $" outer={type.DeclaringTypeIndex?.ToString() ?? "-"}"
        + $" inst={type.InstanceSize?.ToString() ?? "-"}"
        + $" fields={type.Fields.Start}..{type.Fields.End}";

    private static TypeKey? ManagedTypeOf(TypeConstraint? type) => type switch
    {
        TypeConstraint.ManagedReference managed => managed.Type,
        TypeConstraint.ManagedByRef managed => managed.Type,
        TypeConstraint.ManagedValue managed => managed.Type,
        _ => null
    };

    private SsaValueId? FindInput(SsaMethod method, string variable)
    {
        if (!_inputValues.TryGetValue(method, out var inputs))
        {
            inputs = new Dictionary<string, SsaValueId?>(StringComparer.Ordinal);
            foreach (var value in method.Values.Values)
            {
                if (value.Version != 0)
                {
                    continue;
                }

                inputs[value.Variable] = inputs.ContainsKey(value.Variable)
                    ? null
                    : value.Id;
            }

            _inputValues[method] = inputs;
        }

        return inputs.TryGetValue(variable, out var found) ? found : null;
    }

    /// <summary>
    /// <c>fieldRefs[index]</c> 的 RVA 初值。长度必须正好是 <paramref name="byteCount"/>。
    /// </summary>
    public bool TryGet(int fieldRefIndex, int byteCount, out ReadOnlyMemory<byte> bytes)
    {
        bytes = default;
        return _fieldRva is not null
            && _fieldRva.TryRef(fieldRefIndex, out var typeIndex, out var fieldIndex)
            && GlobalFieldIndex(typeIndex, fieldIndex) is { } global
            && _fieldRva.TrySlice(global, byteCount, out bytes);
    }

    public FieldKey? ResolveFieldRef(int fieldRefIndex) => FieldKeyFor(fieldRefIndex);

    private MetadataUsageBinding FieldRefUsage(uint index, string kind)
    {
        var name = $"{kind}[{index}]";
        if (index > int.MaxValue
            || FieldKeyFor(checked((int)index)) is not { } field)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Field, name);
        }

        var display = string.Equals(kind, "fieldRef", StringComparison.Ordinal)
            ? $"{field.DeclaringType.FullName}::{field.Name}@fieldRef[{index}]"
            : name;
        return new MetadataUsageBinding(SemanticUsageKind.Field, display, Field: field);
    }

    private FieldKey? FieldKeyFor(int fieldRefIndex)
    {
        if (_fieldRva is null
            || !_fieldRva.TryRef(fieldRefIndex, out var typeIndex, out var fieldIndex)
            || GlobalFieldIndex(typeIndex, fieldIndex) is not { } global
            || !_facts.Fields.TryGetValue(global, out var field)
            || !field.CanRewrite)
        {
            return null;
        }

        var owner = TypeKeyForTypeIndex(typeIndex)
            ?? CompoundTypeKeyOf(ResolveType(typeIndex))
            ?? TypeKeyFor(field.Value.DeclaringTypeIndex);
        if (owner is null)
        {
            return null;
        }

        return new FieldKey(owner.Value, field.Value.Name, field.Value.Token);
    }

    private int? GlobalFieldIndex(int typeIndex, int fieldIndex)
    {
        if (!_facts.TypeModels.TryGetValue(typeIndex, out var model) || !model.CanRewrite)
        {
            return null;
        }

        var definition = model.Value.TypeDefinitionIndex ?? model.Value.GenericDefinitionIndex;
        if (definition is null
            || !_facts.Types.TryGetValue(definition.Value, out var type)
            || !type.CanRewrite
            || fieldIndex < 0
            || fieldIndex >= type.Value.Fields.Count)
        {
            return null;
        }

        return type.Value.Fields.Start + fieldIndex;
    }

    // 每种 usage kind 的 index 属于各自的表，互相不能混用：TypeInfo/Type 是 Il2CppType 表
    // 下标，GenericMethod 是 methodSpec 下标。Field 与 FieldRva（2021.2 起）的 index
    // 都是 fieldRefs 下标。解不出类型和字段时仍留 fieldRef[n]，不拿别的表去凑。
    private MetadataUsageBinding CreateUsageBinding(MetadataUsage usage) =>
        usage.Kind switch
        {
            NativeMetadataUsageKind.TypeInfo or NativeMetadataUsageKind.Type =>
                TypeUsage(usage.Index, handle: usage.Kind == NativeMetadataUsageKind.Type),
            NativeMetadataUsageKind.Method => MethodUsage(usage.Index),
            NativeMetadataUsageKind.GenericMethod => GenericMethodUsage(usage.Index),
            NativeMetadataUsageKind.Field => FieldRefUsage(usage.Index, "fieldRef"),
            NativeMetadataUsageKind.FieldData => FieldRefUsage(usage.Index, "fieldData"),
            NativeMetadataUsageKind.String =>
                new MetadataUsageBinding(
                    SemanticUsageKind.StringLiteral,
                    $"string[{usage.Index}]"),
            NativeMetadataUsageKind.SymbolicSlot =>
                new MetadataUsageBinding(
                    SemanticUsageKind.Type,
                    $"SymbolicMetadataSlot(0x{usage.SlotAddress:X})",
                    Type: CreateSymbolicMetadataSlotType(usage.SlotAddress)),
            _ => new MetadataUsageBinding(SemanticUsageKind.Unknown, $"usage[{usage.Index}]")
        };

    /// <param name="handle">Il2CppType* 槽（ldtoken 的类型句柄），不是 klass 槽。</param>
    private MetadataUsageBinding TypeUsage(uint index, bool handle)
    {
        if (index > int.MaxValue)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Type, $"il2cppType[{index}]");
        }

        var signedIndex = (int)index;
        // 先按定义类型认；认不出就走完整的递归复合类型解析（含 T*、void*、T[]、T*[]、T[,] 等）。
        var key = TypeKeyForTypeIndex(signedIndex)
            ?? CompoundTypeKeyOf(ResolveType(signedIndex));
        if (key is not { } found)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Type, $"il2cppType[{index}]");
        }

        // 句柄指向泛型定义本身（CLASS / VALUETYPE 种类；封闭的 List<int> 是 GENERICINST，实参解不出来时也退成同一个裸定义）：
        // 那是 typeof(List<>)。名字接上空实参表（TypeofName），发射成 typeof(List<>)，不按 arity 补 object 写成另一个（封闭的）
        // 类型 List<object>——g3 TinyJson 的 type.GetGenericTypeDefinition() == typeof(List<object>) 恒假。
        var name = found.ToString();
        if (handle
            && !found.IsConstructed
            && !found.Namespace.Contains('`', StringComparison.Ordinal)
            && GenericArity(found.Name) is > 0 and var arity
            && _facts.TypeModels.TryGetValue(signedIndex, out var model)
            && model.Value.Kind is 0x11 or 0x12)
        {
            name = TypeofName.Open(name, arity);
        }

        return new MetadataUsageBinding(SemanticUsageKind.Type, name, Type: found);
    }

    /// <summary>
    /// kind 6 的 index 是 methodSpec 下标；经 <c>Il2CppMethodSpec.methodDefinitionIndex</c>
    /// 才能落到 methodDef。class_inst 解得出来就把声明类型写成膨胀后的
    /// <c>StaticInstance&lt;GameManager&gt;</c>；method_inst 解得出来就把
    /// <c>GetComponent&lt;T&gt;</c> 的 T 挂到 <see cref="MethodKey.GenericArguments"/>。
    /// </summary>
    /// <param name="context">
    /// 这枚 MethodSpec 是从哪个实例的 RGCTX 表里读出来的。表按泛型定义记，实参里是定义自己的 T；运行时按实例的泛型上下文膨胀
    /// （<c>GenericMetadata::InflateRGCTX</c>），这里同样按位置代换。没有上下文（metadata usage 槽）时实参都是闭合的，照原样解析。
    /// </param>
    private MetadataUsageBinding GenericMethodUsage(uint index, MethodKey? context = null)
    {
        if (index > int.MaxValue
            || !_facts.MethodSpecs.TryGetValue((int)index, out var spec)
            || spec.Value.MethodDefinitionIndex < 0)
        {
            return new MetadataUsageBinding(
                SemanticUsageKind.Method,
                $"methodSpec[{index}]");
        }

        var definition = MethodUsage((uint)spec.Value.MethodDefinitionIndex);
        if (definition.Method is null)
        {
            return definition with { DisplayName = $"methodSpec[{index}]" };
        }

        var method = definition.Method.Value;
        TypeKey? inflatedDeclaring = null;
        if (spec.Value.ClassInstIndex >= 0
            && _facts.GenericInsts.TryGetValue(spec.Value.ClassInstIndex, out var classInst)
            && TryInstArguments(classInst.Value, spec.Evidence, context, out var classArguments))
        {
            inflatedDeclaring = method.DeclaringType with
            {
                GenericArguments = classArguments
            };
            method = method with { DeclaringType = inflatedDeclaring.Value };
        }

        if (spec.Value.MethodInstIndex >= 0
            && _facts.GenericInsts.TryGetValue(spec.Value.MethodInstIndex, out var methodInst)
            && TryInstArguments(methodInst.Value, spec.Evidence, context, out var methodArguments))
        {
            method = method with { GenericArguments = methodArguments };
        }

        if (TraceRgctx && context is { } traced)
        {
            string Show(int instIndex) => instIndex < 0
                ? "无"
                : _facts.GenericInsts.TryGetValue(instIndex, out var shown)
                    ? string.Join(" | ", shown.Value.TypeIndices.Select(typeIndex =>
                        $"#{typeIndex}:{(_facts.TypeModels.TryGetValue(typeIndex, out var shownModel) ? $"kind=0x{shownModel.Value.Kind:X}" : "?")}→{SubstitutedKey(typeIndex, traced.DeclaringType.Arguments, spec.Evidence, 0, traced.Arguments)?.ToString() ?? "换不出"}"))
                    : "表里没有";
            Console.Error.WriteLine($"[runtime] methodSpec[{index}] {method.DeclaringType}::{method.Name} 上下文 {traced} 类实参 [{Show(spec.Value.ClassInstIndex)}] 方法实参 [{Show(spec.Value.MethodInstIndex)}]");
        }

        if (inflatedDeclaring is null && !method.IsConstructed)
        {
            return definition;
        }

        return definition with
        {
            Method = method,
            Type = inflatedDeclaring
        };
    }

    private MetadataUsageBinding MethodUsage(uint index)
    {
        if (index > int.MaxValue
            || !_facts.Methods.TryGetValue((int)index, out var method)
            || TypeKeyFor(method.Value.DeclaringTypeIndex) is not { } owner)
        {
            return new MetadataUsageBinding(SemanticUsageKind.Method, $"method[{index}]");
        }

        // arity 要带上：usage 名里那个 `N 是下游判断「这是不是泛型方法」的唯一依据，
        // 缺了它泛型方法会被当成非泛型发射，方法组和调用两头都编不过。
        var key = new MethodKey(
            owner,
            method.Value.Name,
            GenericArity: method.Value.GenericArity);
        // usage 指的就是这一个方法定义：token 挂在键上，按键查签名（返回 / 形参类型）时才能在同名重载里
        // （GetComponentsInChildren<T>() / (bool) / (List<T>)…）定到它。显示名照旧不带 token，下游按名字解析 usage。
        return new MetadataUsageBinding(
            SemanticUsageKind.Method,
            key.ToString(),
            Method: key with { Token = method.Value.Token });
    }

    private TypeKey? TypeKeyForTypeIndex(int typeIndex) =>
        _facts.TypeModels.TryGetValue(typeIndex, out var model)
            ? InstantiatedTypeKey(model.Value, model.Evidence)
            : null;

    /// <summary>
    /// GENERICINST 要带上 types 表里已经对上的实参。对不齐就退回裸定义
    /// （<c>List`1</c>），不半套实例化。
    /// </summary>
    private TypeKey? InstantiatedTypeKey(
        TypeModel model,
        EvidenceSet evidence,
        int depth = 0)
    {
        if (model.Kind is 0x13 or 0x1E)
        {
            return TypeParameterKey(model);
        }

        var definition = TypeKeyFor(model.TypeDefinitionIndex ?? model.GenericDefinitionIndex);
        if (definition is null
            || model.Kind != 0x15
            || model.GenericArgumentTypeIndices.IsDefaultOrEmpty
            || depth >= 8)
        {
            if (model.Kind == 0x15 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
            {
                Console.Error.WriteLine(
                    $"[typekey] GENERICINST {definition?.ToString() ?? "-"} 没有实参：args={(model.GenericArgumentTypeIndices.IsDefault ? "default" : model.GenericArgumentTypeIndices.Length.ToString())} depth={depth}");
            }

            return definition;
        }

        var arguments = ImmutableArray.CreateBuilder<TypeKey>(
            model.GenericArgumentTypeIndices.Length);
        foreach (var index in model.GenericArgumentTypeIndices)
        {
            if (ManagedArrayType.KeyOf(ResolveType(index, evidence, depth + 1)) is not { } argument)
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEKEY") == "1")
                {
                    var argumentModel = _facts.TypeModels.TryGetValue(index, out var fact) ? fact.Value : null;
                    Console.Error.WriteLine(
                        $"[typekey] {definition} 实参 {index} 解不出：kind=0x{argumentModel?.Kind:X2} def={argumentModel?.TypeDefinitionIndex?.ToString() ?? "-"}"
                        + $" resolved={ResolveType(index, evidence, depth + 1).GetType().Name}");
                }

                return definition;
            }

            arguments.Add(argument);
        }

        return definition.Value with { GenericArguments = arguments.ToImmutable() };
    }

    /// <summary>
    /// VAR/MVAR 在 types 表里没有 typeDef。
    /// 单层泛型（仅类泛型 <c>C&lt;T&gt;</c> 或非泛型类上的泛型方法 <c>M&lt;T&gt;</c>）写成 <c>T</c>/<c>T1</c>… 与源码习惯一致；
    /// 双重泛型 <c>C&lt;T&gt;.M&lt;U&gt;</c> 中方法级 <c>MVAR</c>（<c>0x1E</c>）使用独立的 <c>TM</c>/<c>TM1</c>… 命名空间，
    /// 彻底避免类形参 <c>VAR 0</c> 与方法形参 <c>MVAR 0</c> 撞名为同一个 <c>"T"</c>。
    /// </summary>
    private TypeKey TypeParameterKey(TypeModel model)
    {
        var isDoubleGenericMVar = model.Kind == 0x1E && IsDoubleGenericMethodParameter(model);
        var prefix = isDoubleGenericMVar ? "TM" : "T";
        if (TypeParameterPosition(model) is { } position)
        {
            return new(string.Empty, string.Empty, position == 0 ? prefix : $"{prefix}{position}");
        }

        var global = model.GenericParameterIndex ?? 0;
        return new(string.Empty, string.Empty, $"{prefix}{global}");
    }

    private bool IsDoubleGenericMethodParameter(TypeModel model)
    {
        if (model.GenericParameterIndex is { } global
            && _facts.GenericParameters.TryGetValue(global, out var info)
            && info.IsMethod
            && _facts.Methods.TryGetValue(info.OwnerIndex, out var ownerMethod))
        {
            return TypeHasGenericParameters(ownerMethod.Value.DeclaringTypeIndex);
        }

        if (SemanticMethodContext.Current is { } current)
        {
            if (current.DeclaringType.Arity > 0
                || current.DeclaringType.IsConstructed
                || PrintedGenericTypeKeys.TryParse(current.DeclaringType, out _))
            {
                return true;
            }

            if ((MatchUniqueType(current.DeclaringType with { GenericArguments = [] }) ?? MatchUniqueType(current.DeclaringType)) is { } owner
                && TypeHasGenericParameters(owner.Index))
            {
                return true;
            }
        }

        return false;
    }

    private bool TypeHasGenericParameters(int typeIndex)
    {
        if (_facts.HasTypeGenericParameters(typeIndex))
        {
            return true;
        }

        for (int? cur = typeIndex, depth = 0; cur is { } idx && depth < 8; depth++)
        {
            if (_facts.HasTypeGenericParameters(idx))
            {
                return true;
            }

            if (!_facts.Types.TryGetValue(idx, out var fact))
            {
                break;
            }

            if (fact.Value.Name.Contains('`', StringComparison.Ordinal))
            {
                return true;
            }

            cur = fact.Value.DeclaringTypeIndex;
        }

        return false;
    }

    /// <summary>
    /// VAR 的 <c>genericParameterIndex</c> 是 genericParameters 表全局下标。
    /// 落到 GENERICINST 实参要用 <c>Il2CppGenericParameter.num</c>（容器内第几个 T）。
    /// 单测里直接写 0/1/2 这种小槽位，没有 positions 表也对得上。
    /// </summary>
    private int? TypeParameterPosition(TypeModel model)
    {
        if (model.GenericParameterIndex is not { } global)
        {
            return 0;
        }

        if (_facts.GenericParameterPositions.TryGetValue(global, out var position))
        {
            return position;
        }

        return global < 16 ? global : null;
    }

    private Dictionary<(int Type, string Field), MethodKey> BuildInlinedGetters()
    {
        var map = new Dictionary<(int Type, string Field), MethodKey>();
        foreach (var type in _facts.Types.Values.Where(fact => fact.CanRewrite).Select(fact => fact.Value))
        {
            var fields = new List<FieldDefinition>();
            for (var index = type.Fields.Start; index < type.Fields.End; index++)
            {
                if (_facts.Fields.TryGetValue(index, out var field)
                    && !IsStaticField(field.Value)
                    && !field.Value.Name.Contains("k__BackingField", StringComparison.Ordinal))
                {
                    fields.Add(field.Value);
                }
            }

            if (fields.Count == 0)
            {
                continue;
            }

            var claimed = new Dictionary<string, MethodKey>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var method)
                    || method.Value.IsStatic == true
                    || method.Value.Parameters.Count != 0
                    || GetterStem(method.Value.Name) is not { } stem)
                {
                    continue;
                }

                var typed = fields
                    .Where(field => SameFieldReturnType(field, method.Value))
                    .ToArray();
                var named = typed
                    .Where(field => GetterNameMatches(stem, field.Name))
                    .ToArray();
                var chosen = named.Length == 1
                    ? named[0]
                    : typed.Length == 1
                        ? typed[0]
                        : null;
                if (chosen is null || IsPublicField(chosen))
                {
                    continue;
                }

                var key = new MethodKey(
                    DeclaringTypeKey(type),
                    method.Value.Name,
                    method.Value.Token);
                if (claimed.TryGetValue(chosen.Name, out var existing)
                    && !existing.Equals(key))
                {
                    ambiguous.Add(chosen.Name);
                    continue;
                }

                claimed[chosen.Name] = key;
            }

            foreach (var (field, getter) in claimed)
            {
                if (!ambiguous.Contains(field))
                {
                    map[(type.Index, field)] = getter;
                }
            }
        }

        return map;
    }

    private Dictionary<(int Type, string Field), MethodKey> BuildInlinedSetters()
    {
        var map = new Dictionary<(int Type, string Field), MethodKey>();
        foreach (var type in _facts.Types.Values.Where(fact => fact.CanRewrite).Select(fact => fact.Value))
        {
            var fields = new List<FieldDefinition>();
            for (var index = type.Fields.Start; index < type.Fields.End; index++)
            {
                if (_facts.Fields.TryGetValue(index, out var field)
                    && !IsStaticField(field.Value)
                    && !field.Value.Name.Contains("k__BackingField", StringComparison.Ordinal))
                {
                    fields.Add(field.Value);
                }
            }

            if (fields.Count == 0)
            {
                continue;
            }

            var claimed = new Dictionary<string, MethodKey>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            for (var index = type.Methods.Start; index < type.Methods.End; index++)
            {
                if (!_facts.Methods.TryGetValue(index, out var method)
                    || method.Value.IsStatic == true
                    || method.Value.Parameters.Count != 1
                    || !IsVoidMethod(method.Value)
                    || SetterStem(method.Value.Name) is not { } stem)
                {
                    continue;
                }

                var typed = fields
                    .Where(field => SameFieldParameterType(field, method.Value))
                    .ToArray();
                var named = typed
                    .Where(field => GetterNameMatches(stem, field.Name))
                    .ToArray();
                var chosen = named.Length == 1
                    ? named[0]
                    : typed.Length == 1
                        ? typed[0]
                        : null;
                if (chosen is null || IsPublicField(chosen))
                {
                    continue;
                }

                var key = new MethodKey(
                    DeclaringTypeKey(type),
                    method.Value.Name,
                    method.Value.Token);
                if (claimed.TryGetValue(chosen.Name, out var existing)
                    && !existing.Equals(key))
                {
                    ambiguous.Add(chosen.Name);
                    continue;
                }

                claimed[chosen.Name] = key;
            }

            foreach (var (field, setter) in claimed)
            {
                if (!ambiguous.Contains(field))
                {
                    map[(type.Index, field)] = setter;
                }
            }
        }

        return map;
    }

    private bool SameFieldReturnType(FieldDefinition field, MethodDefinition method) =>
        SameTypeIndex(field.TypeIndex, method.ReturnTypeIndex);

    private bool SameFieldParameterType(FieldDefinition field, MethodDefinition method) =>
        method.ParameterTypeIndices is { Length: 1 } types
        && SameTypeIndex(field.TypeIndex, types[0]);

    private bool SameTypeIndex(int? left, int? right)
    {
        if (left is { } fieldType && right is { } other && fieldType == other)
        {
            return true;
        }

        if (left is not { } first || right is not { } second)
        {
            return false;
        }

        var leftType = ResolveType(first);
        var rightType = ResolveType(second);
        if (TypeConstraintShape.Same(leftType, rightType)
            && leftType is not TypeConstraint.Unknown)
        {
            return true;
        }

        // CLI：System.Boolean 和 ELEMENT_TYPE_BOOLEAN（宽 1 的无符号整数）是同一种。
        return IsBooleanLike(leftType) && IsBooleanLike(rightType);
    }

    private static bool IsBooleanLike(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Boolean", Type.Namespace: "System" }
        || type is TypeConstraint.Enum { Type.Name: "Boolean", Type.Namespace: "System" };

    private bool IsVoidMethod(MethodDefinition method) =>
        method.ReturnTypeIndex is { } index
        && ResolveType(index) is TypeConstraint.ManagedValue { Type.Name: "Void" };

    private static string? GetterStem(string name)
    {
        if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        if (name.Length > 3
            && name.StartsWith("Get", StringComparison.Ordinal)
            && char.IsUpper(name[3]))
        {
            return name[3..];
        }

        // IsEnabled / IsActive：C# 里常见的布尔查询，il2cpp 会内联成读 _isEnabled。
        return name.Length > 2
            && name.StartsWith("Is", StringComparison.Ordinal)
            && char.IsUpper(name[2])
                ? name
                : null;
    }

    private static string? SetterStem(string name)
    {
        if (name.StartsWith("set_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        return name.Length > 3
            && name.StartsWith("Set", StringComparison.Ordinal)
            && char.IsUpper(name[3])
                ? name[3..]
                : null;
    }

    private static bool GetterNameMatches(string stem, string field)
    {
        if (field.Equals(stem, StringComparison.OrdinalIgnoreCase)
            || field.Equals("_" + stem, StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        // BCL 集合：get_Count 内联成读 _size / _count，不是 _Count。
        if (stem.Equals("Count", StringComparison.Ordinal)
            && field is "_size" or "_count")
        {
            return true;
        }

        if (field.Length > stem.Length
            && field.EndsWith(stem, StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        var camel = char.ToLowerInvariant(stem[0]) + stem[1..];
        return field.Equals("_" + camel, StringComparison.Ordinal)
            || field.EndsWith(camel, StringComparison.Ordinal);
    }

    private static TypeConstraint.Unknown Unknown(EvidenceSet? evidence) =>
        new(evidence ?? EvidenceSet.Empty);

    private static ProvenFact<ulong> Fact(ulong value, EvidenceSet evidence) =>
        new(value, evidence.Confidence, evidence);

    private static bool TryAttributeInt(
        SsaOperation operation,
        string key,
        out int value)
    {
        value = 0;
        return operation.Attributes?.TryGetValue(key, out var text) == true
            && int.TryParse(
                text,
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out value);
    }

    private static bool TryAttributeAddress(
        SsaOperation operation,
        string key,
        out ulong value)
    {
        value = 0;
        if (operation.Attributes?.TryGetValue(key, out var text) != true || string.IsNullOrEmpty(text))
        {
            return false;
        }

        var normalized = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? text[2..]
            : text;
        return ulong.TryParse(
            normalized,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out value);
    }

    public bool IsPInvokeMethod(MethodKey method) =>
        FindMethod(method) is { Value: var def }
        && (((def.Flags ?? 0) & 0x2000) != 0
            || ((def.ImplementationFlags ?? 0) & 0x1000) != 0
            || (method.Name is ".ctor" or "Invoke"
                && ((def.ImplementationFlags ?? 0) & 0x0003) == 0x0003
                && ((IRuntimeDelegateLookup)this).IsRuntimeDelegateMethod(method)));

    internal bool HasProvenVoidReturn(ulong entryAddress, MethodKey method)
    {
        if (method.Name is ".ctor" or ".cctor")
        {
            return true;
        }

        var definition = FindMethodAt(entryAddress) ?? FindMethod(method);
        if (definition is not { CanRewrite: true, Value.ReturnTypeIndex: { } returnIndex })
        {
            return false;
        }

        var returnType = ResolveType(returnIndex, definition.Evidence);
        return returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            && !ReturnsThroughSharedBuffer(method, returnType, returnIndex, entryAddress);
    }

    private static EvidenceConfidence Min(
        EvidenceConfidence left,
        EvidenceConfidence right) =>
        left <= right ? left : right;
}
