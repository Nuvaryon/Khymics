using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 托管方法入口在 AAPCS64 下可能读取的传参寄存器上界（<c>x0–x8</c>、<c>v0–v7</c>）与入栈实参区大小，
/// 以及尾调用内联委托（<c>ldr xT, [xDel, #invoke_impl]; br xT</c>）时的精确委托签名寄存器掩码。
///
/// 当被调托管方法内部含间接虚调用（如 <c>Debug.Log(object)</c> 调用 <c>ILogger.Log</c> 的 vtable 槽）或指令数超限时，
/// 纯机器码扫描（<see cref="ElfEntryRegisterUse"/>）在 <c>blr</c> 处只能把尚未被覆盖的全部入口寄存器保守记为"已读"
/// （<c>x=FD v=FF</c>），导致经由尾调用（<c>b Debug.Log</c>）向调用链上游污染——明明不读 <c>v0</c> 的包装方法被误判为读 <c>v0</c>，
/// 使调用点失去死实参消除证据并残留 <c>调用破坏了 caller-saved 寄存器 v0</c>。
///
/// 按 AAPCS64 与 IL2CPP 调用约定（Unity 2020–6000 一致）：托管方法只能读取其签名分配的传参寄存器
/// （<c>this</c>、用户形参、间接返回槽 <c>x8</c> 以及末尾隐藏的 <c>const RuntimeMethod*</c>）。
/// 为保证 ICF（相同代码折叠）安全，若同一入口地址挂了多条托管记录，取全部记录传参寄存器掩码的并集；
/// 若地址属于原生运行时 helper，或任一记录签名不可解析、含开放/完全共享泛型、或值类型体积未知，则返回 <see langword="null"/>（保持完全保守）。
/// </summary>
internal sealed class ManagedEntryRegisterBound(
    IEnumerable<ScriptMethodRecord> records,
    ScriptSignatureTypeModel signatures,
    IAbiLayoutClassifier abi,
    IInstanceFieldLookup fields,
    HelperAddressBindingTable? helperBindings = null,
    IBinaryImage? image = null,
    IDelegateSignatureLookup? delegateSignatures = null,
    long? delegateInvokeImplOffset = null,
    TargetAbiSpec? targetAbi = null,
    IAbiClassifier? abiClassifier = null,
    IVirtualDispatchResolver? virtualDispatch = null)
{
    private readonly TargetAbiSpec _abiSpec = targetAbi
        ?? abi.AbiClassifier?.AbiSpec
        ?? abi.AbiDescriptor.Abi.ToSpec();

    private readonly TargetAbiDescriptor _abiDescriptor = targetAbi is not null
        ? TargetAbiDescriptor.For(targetAbi.Abi)
        : abi.AbiDescriptor;

    private readonly IAbiClassifier _abiClassifier = abiClassifier
        ?? abi.AbiClassifier
        ?? MachineAnalysisBackendRegistry.TryCreate(
            (targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi.Architecture,
            (targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi)?.GetAbiClassifier((targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi)
        ?? Aapcs64Abi.Instance;

    private readonly Dictionary<ulong, ScriptMethodRecord[]> _records = records
        .Where(record => record.Address != 0)
        .GroupBy(record => record.Address)
        .ToDictionary(group => group.Key, group => group.ToArray());

    private readonly ConcurrentDictionary<ulong, (uint General, uint Vector)?> _cache = new();
    private readonly ConcurrentDictionary<ulong, int?> _stackSizeCache = new();
    private readonly ConcurrentDictionary<(ulong Entry, ulong Branch), (uint General, uint Vector)?> _delegateCache = new();

    public (uint General, uint Vector)? TryBound(ulong entry) =>
        _cache.GetOrAdd(entry, Compute);

    /// <summary>
    /// 入口在 AAPCS64 下入栈实参区（NSAA）字节长度上界；0 表示全部实参均走寄存器（不可能读入口栈上的任何栈传实参）。
    /// ICF 多记录取最大值；任一记录签名不可分类或分派型 helper 返回 <see langword="null"/>（保持保守）。
    /// </summary>
    public int? TryIncomingStackSize(ulong entry) =>
        _stackSizeCache.GetOrAdd(entry, ComputeIncomingStackSize);

    /// <summary>
    /// 识别被调托管方法内的内联委托间接调用/尾调用（<c>ldr xT, [xDel, #invoke_impl]; br/blr xT</c>）
    /// 与直接 vtable 虚调用/尾调用（<c>ldr xK, [xObj, #0]; ldr/ldp xT, [xK, #(vtable + slot*16)]; blr/br xT</c>）：
    /// 沿唯一支配定值链将目标指针回溯至入口形参寄存器的字段路径并查出目标方法签名，
    /// 返回目标在 AAPCS64 下的精确寄存器掩码（如无浮点参的虚属性/委托不读任何 <c>v0–v7</c>）。
    /// 无法 100% 证明支配/类型唯一时返回 <see langword="null"/>。
    /// </summary>
    public (uint General, uint Vector)? TryDelegateIndirectBound(ulong entry, ulong branchAddress) =>
        _delegateCache.GetOrAdd((entry, branchAddress), key => ComputeDelegateIndirectBound(key.Entry, key.Branch));

    private int? ComputeIncomingStackSize(ulong entry)
    {
        if (helperBindings is not null && helperBindings.TryGetFact(entry, out var helper, out _))
        {
            return helper.Operation is RuntimeOperation.Virtual or RuntimeOperation.Interface or RuntimeOperation.Delegate
                ? null
                : 0;
        }

        if (!_records.TryGetValue(entry, out var candidates) || candidates.Length == 0)
        {
            return null;
        }

        var maxBytes = 0;
        foreach (var record in candidates)
        {
            if (ClassifyRecordLayout(record) is not { } layout)
            {
                return null;
            }

            foreach (var parameter in layout.Parameters)
            {
                if (parameter.Location.Kind is Aapcs64LocationKind.Stack or Aapcs64LocationKind.IndirectStack
                    && parameter.Location.StackOffset is { } stackOffset)
                {
                    var slotBytes = parameter.Location.Kind == Aapcs64LocationKind.IndirectStack
                        ? _abiSpec.PointerSize
                        : parameter.Location.Size;
                    var end = checked(stackOffset + slotBytes);
                    if (end > maxBytes)
                    {
                        maxBytes = end;
                    }
                }
            }
        }

        return maxBytes;
    }

    private (uint General, uint Vector)? ComputeDelegateIndirectBound(ulong entry, ulong branchAddress)
    {
        var canDelegate = delegateSignatures is not null && delegateInvokeImplOffset is not null;
        var canVirtual = virtualDispatch?.DispatchLayout is { Vtable: > 0 };
        if (_abiSpec.Abi.Architecture != TargetArchitecture.Arm64
            || image is null
            || (!canDelegate && !canVirtual)
            || branchAddress <= entry
            || branchAddress - entry > 512
            || (branchAddress - entry) % 4 != 0
            || !_records.TryGetValue(entry, out var candidates)
            || candidates.Length == 0
            || !image.TryReadUInt32(branchAddress, out var brWord)
            || ((brWord & 0xFFFFFC1F) != 0xD61F0000 && (brWord & 0xFFFFFC1F) != 0xD63F0000))
        {
            return null;
        }

        var targetReg = (int)((brWord >> 5) & 0x1F);
        if (targetReg >= 31)
        {
            return null;
        }

        var insnCount = (int)((branchAddress - entry) / 4);
        var words = new uint[insnCount];
        var accesses = new Arm64RegisterAccess[insnCount];
        var branches = new List<(ulong Src, ulong Dst)>();
        for (var i = 0; i < insnCount; i++)
        {
            var pc = entry + (ulong)i * 4;
            if (!image.TryReadUInt32(pc, out var w)
                || Arm64RegisterAccess.Classify(w, pc) is not { Flow: not Arm64RegisterFlow.Unknown } acc)
            {
                return null;
            }

            words[i] = w;
            accesses[i] = acc;
            if (acc.Flow is Arm64RegisterFlow.Jump or Arm64RegisterFlow.ConditionalJump)
            {
                branches.Add((pc, acc.Target));
            }
        }

        bool DominatesAndUntouched(int defIndex, int useIndex, int reg)
        {
            var regBit = 1u << reg;
            for (var i = defIndex + 1; i < useIndex; i++)
            {
                if ((accesses[i].GeneralWrites & regBit) != 0)
                {
                    return false;
                }

                if (reg <= 18 && accesses[i].Flow is Arm64RegisterFlow.Call or Arm64RegisterFlow.IndirectCall)
                {
                    return false;
                }
            }

            var defPc = defIndex < 0 ? entry : entry + (ulong)defIndex * 4;
            var usePc = entry + (ulong)useIndex * 4;
            foreach (var (src, dst) in branches)
            {
                if (dst > defPc && dst <= usePc && !(src > defPc && src < usePc))
                {
                    // clang 共享尾声岛（如 `cbz x9, epilogue; ...` 往回跳到紧邻的 `ldr x30; ret`）：
                    // 若目标 `dst` 位于 (defPc, usePc) 且从 `dst` 沿直线走向 `usePc` 之前必然撞上无条件终止指令
                    // （ret / b / br / trap），该分支永远不会落到 `usePc`，不破坏 defPc 对 usePc 的支配关系。
                    if (src >= usePc && HitsUnconditionalTerminatorBefore(dst, usePc))
                    {
                        continue;
                    }

                    return false;
                }
            }

            return true;
        }

        bool HitsUnconditionalTerminatorBefore(ulong fromPc, ulong beforePc)
        {
            if (fromPc < entry || fromPc >= beforePc)
            {
                return false;
            }

            var startIdx = (int)((fromPc - entry) / 4);
            var endIdx = (int)((beforePc - entry) / 4);
            for (var i = startIdx; i < endIdx; i++)
            {
                if (accesses[i].Flow is Arm64RegisterFlow.Return
                    or Arm64RegisterFlow.Jump
                    or Arm64RegisterFlow.IndirectJump
                    or Arm64RegisterFlow.Trap)
                {
                    return true;
                }
            }

            return false;
        }

        // 从 br/blr xTarget 沿着严格支配的 64 位寄存器加载链（ldr / ldp / add #imm / mov）回溯至入口形参寄存器。
        var offsetsReversed = new List<long>();
        var curReg = targetReg;
        var useIndex = insnCount;
        var entryParamReg = -1;
        var pendingAddOffset = 0L;
        for (var hop = 0; hop < 10; hop++)
        {
            var defIndex = -1;
            var regBit = 1u << curReg;
            for (var i = useIndex - 1; i >= 0; i--)
            {
                if ((accesses[i].GeneralWrites & regBit) != 0)
                {
                    defIndex = i;
                    break;
                }
            }

            if (defIndex < 0)
            {
                if (curReg > 7 || pendingAddOffset != 0 || !DominatesAndUntouched(-1, useIndex, curReg))
                {
                    return null;
                }

                entryParamReg = curReg;
                break;
            }

            if (!DominatesAndUntouched(defIndex, useIndex, curReg))
            {
                return null;
            }

            var defWord = words[defIndex];
            // LDR Xt, [Xn, #uimm12*8]
            if ((defWord & 0xFFC00000) == 0xF9400000 && (int)(defWord & 0x1F) == curReg)
            {
                var rn = (int)((defWord >> 5) & 0x1F);
                if (rn >= 31)
                {
                    return null;
                }

                var off = (long)((defWord >> 10) & 0xFFF) * 8L + pendingAddOffset;
                pendingAddOffset = 0;
                offsetsReversed.Add(off);
                curReg = rn;
                useIndex = defIndex;
                continue;
            }

            // LDP Xt1, Xt2, [Xn, #simm7*8]（有符号偏移，非写回；常用于一次读取 VirtualInvokeData {methodPtr, method}）
            if ((defWord & 0xFFC00000) == 0xA9400000)
            {
                var rt1 = (int)(defWord & 0x1F);
                var rt2 = (int)((defWord >> 10) & 0x1F);
                var rn = (int)((defWord >> 5) & 0x1F);
                if (rn < 31 && (rt1 == curReg || rt2 == curReg))
                {
                    var imm7 = (int)((defWord >> 15) & 0x7F);
                    if (imm7 >= 64)
                    {
                        imm7 -= 128;
                    }

                    var off = imm7 * 8L + (rt2 == curReg ? 8L : 0L) + pendingAddOffset;
                    pendingAddOffset = 0;
                    offsetsReversed.Add(off);
                    curReg = rn;
                    useIndex = defIndex;
                    continue;
                }
            }

            // ADD Xd, Xn, #uimm12{, lsl #12}（大 vtable 槽号先加偏移再 ldr）
            if ((defWord & 0xFF800000) == 0x91000000 && (int)(defWord & 0x1F) == curReg)
            {
                var rn = (int)((defWord >> 5) & 0x1F);
                if (rn >= 31)
                {
                    return null;
                }

                var imm12 = (long)((defWord >> 10) & 0xFFF);
                var shift = ((defWord >> 22) & 1) != 0 ? 12 : 0;
                pendingAddOffset += imm12 << shift;
                curReg = rn;
                useIndex = defIndex;
                continue;
            }

            // MOV Xd, Xm（ORR Xd, XZR, Xm）
            if ((defWord & 0xFFE0FFE0) == 0xAA0003E0 && (int)(defWord & 0x1F) == curReg)
            {
                var rm = (int)((defWord >> 16) & 0x1F);
                if (rm >= 31)
                {
                    return null;
                }

                curReg = rm;
                useIndex = defIndex;
                continue;
            }

            return null;
        }

        if (entryParamReg < 0 || offsetsReversed.Count == 0)
        {
            return null;
        }

        var isDelegateChain = canDelegate
            && delegateInvokeImplOffset is { } invokeImplOffset
            && offsetsReversed[0] == invokeImplOffset;
        var vtableSlot = -1;
        if (!isDelegateChain
            && virtualDispatch?.DispatchLayout is { Vtable: > 0 } dispatchLayout
            && offsetsReversed.Count >= 2
            && offsetsReversed[1] == 0)
        {
            var entryStride = _abiSpec.PointerSize * 2L;
            var delta = offsetsReversed[0] - dispatchLayout.Vtable;
            if (delta >= 0 && entryStride > 0 && delta % entryStride == 0)
            {
                vtableSlot = (int)(delta / entryStride);
            }
        }

        if (!isDelegateChain && vtableSlot < 0)
        {
            return null;
        }

        uint totalGeneral = 0;
        uint totalVector = 0;
        var fieldStopIndex = isDelegateChain ? 1 : 2;
        foreach (var record in candidates)
        {
            if (IsFullyShared(record)
                || !signatures.TryGetCallSignature(record, out var signature, out _))
            {
                return null;
            }

            TypeKey? startType = null;
            if (!signature.IsStatic && entryParamReg == 0)
            {
                startType = record.Method.DeclaringType;
            }
            else if (ClassifyRecordLayout(record) is { } entryLayout)
            {
                var wanted = $"x{entryParamReg}";
                var userIndex = 0;
                foreach (var param in entryLayout.Parameters)
                {
                    if (param.Parameter.HiddenKind != Aapcs64HiddenArgumentKind.None)
                    {
                        continue;
                    }

                    if (userIndex >= signature.Parameters.Length)
                    {
                        break;
                    }

                    var declared = signature.Parameters[userIndex++].Type;
                    if (param.Location.Kind == Aapcs64LocationKind.GeneralRegisters
                        && param.Location.Registers is [var reg]
                        && reg == wanted
                        && declared is TypeConstraint.ManagedReference { Type: { } refType })
                    {
                        startType = refType;
                        break;
                    }
                }
            }

            if (startType is not { } currentType)
            {
                return null;
            }

            var context = record.Method.DeclaringType;
            for (var i = offsetsReversed.Count - 1; i >= fieldStopIndex; i--)
            {
                if (fields.FindInstanceField(currentType, offsetsReversed[i], context) is not { Type: TypeConstraint.ManagedReference { Type: { } nextType } })
                {
                    return null;
                }

                currentType = nextType;
            }

            ImmutableArray<TypeConstraint> invokeParamList;
            TypeConstraint invokeReturn;
            if (isDelegateChain)
            {
                if (delegateSignatures!.InvokeArity(currentType) is not { } arity)
                {
                    return null;
                }

                var invokeParams = delegateSignatures.InvokeParameterTypes(currentType);
                if (arity > 0 && (invokeParams.IsDefault || invokeParams.Length != arity))
                {
                    return null;
                }

                invokeParamList = arity == 0 ? ImmutableArray<TypeConstraint>.Empty : invokeParams;
                invokeReturn = delegateSignatures.InvokeReturnType(currentType)
                    ?? new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), Evidence.EvidenceSet.Empty);
            }
            else
            {
                if (virtualDispatch!.ResolveVirtualMethodOnOwnChain(currentType, vtableSlot) is not { } virtualInfo
                    || virtualInfo.IsStatic == true
                    || virtualInfo.Method.GenericArity > 0
                    || (virtualInfo.ParameterCount > 0
                        && (virtualInfo.ParameterTypes.IsDefault || virtualInfo.ParameterTypes.Length != virtualInfo.ParameterCount)))
                {
                    return null;
                }

                invokeParamList = virtualInfo.ParameterCount == 0
                    ? ImmutableArray<TypeConstraint>.Empty
                    : virtualInfo.ParameterTypes;
                if (virtualInfo.ReturnsVoid)
                {
                    invokeReturn = new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), Evidence.EvidenceSet.Empty);
                }
                else if (virtualInfo.ReturnType is { } ret)
                {
                    invokeReturn = ret;
                }
                else
                {
                    return null;
                }
            }

            if (!IsClassifiableType(invokeReturn, allowVoid: true)
                || invokeParamList.Any(p => !IsClassifiableType(p, allowVoid: false)))
            {
                return null;
            }

            var returnAbi = ClassifyReturnAbi(invokeReturn);
            if (returnAbi is null)
            {
                return null;
            }

            var layout = _abiClassifier.Classify(new Aapcs64MethodSignature(
                returnAbi,
                invokeParamList.Select((p, idx) => new Aapcs64Parameter($"p{idx}", abi.ClassifyParameter(p))),
                hasThis: true,
                hasRuntimeMethod: true));
            foreach (var parameter in layout.Parameters)
            {
                AccumulateRegisters(parameter.Location.Registers, ref totalGeneral, ref totalVector);
            }

            if (layout.StructureReturn is { } sret)
            {
                AccumulateRegisters(sret.Location.Registers, ref totalGeneral, ref totalVector);
            }
        }

        return (totalGeneral, totalVector);
    }

    private Aapcs64CallLayout? ClassifyRecordLayout(ScriptMethodRecord record)
    {
        if (IsFullyShared(record)
            || signatures.ReturnsThroughSharedBuffer(record)
            || !signatures.TryGetCallSignature(record, out var signature, out _))
        {
            return null;
        }

        if (!IsClassifiableType(signature.ReturnType, allowVoid: true)
            || signature.Parameters.Any(parameter => !IsClassifiableType(parameter.Type, allowVoid: false)))
        {
            return null;
        }

        var returnAbi = ClassifyReturnAbi(signature.ReturnType);
        if (returnAbi is null)
        {
            return null;
        }

        return _abiClassifier.Classify(new Aapcs64MethodSignature(
            returnAbi,
            signature.Parameters.Select(parameter => new Aapcs64Parameter(parameter.Name, abi.ClassifyParameter(parameter.Type))),
            hasThis: !signature.IsStatic,
            hasRuntimeMethod: true));
    }

    private Aapcs64Type? ClassifyReturnAbi(TypeConstraint returnType)
    {
        if (returnType is TypeConstraint.ManagedValue managedReturn
            && !(managedReturn.Type.Namespace == "System" && managedReturn.Type.Name == "Void"))
        {
            // 值类型返回值必须经 TryClassifyValueTypeReturn 按 AAPCS64 体积分类（>16B 非 HFA 走 x8 间接返回）；
            // abi.Classify 对所有非 HFA 值类型都答 8 字节 Pointer，会漏掉 x8 并在调用点把 sret 实参误判为死写。
            return abi.TryClassifyValueTypeReturn(managedReturn);
        }

        return abi.Classify(returnType);
    }

    private (uint General, uint Vector)? Compute(ulong entry)
    {
        if (helperBindings is not null && helperBindings.TryGetFact(entry, out var helper, out _))
        {
            return HelperBound(helper);
        }

        if (!_records.TryGetValue(entry, out var candidates)
            || candidates.Length == 0)
        {
            return null;
        }

        uint generalMask = 0;
        uint vectorMask = 0;
        foreach (var record in candidates)
        {
            if (ClassifyRecordLayout(record) is not { } layout)
            {
                return null;
            }

            foreach (var parameter in layout.Parameters)
            {
                AccumulateRegisters(parameter.Location.Registers, ref generalMask, ref vectorMask);
            }

            if (layout.StructureReturn is { } sret)
            {
                AccumulateRegisters(sret.Location.Registers, ref generalMask, ref vectorMask);
            }
        }

        return (generalMask, vectorMask);
    }

    /// <summary>
    /// IL2CPP 原生运行时 C API helper（非分派调用）在 libil2cpp 中全部仅接收通用寄存器指针/整数实参，
    /// 绝不读取 <c>v0–v7</c>。给这些入口定出准确上界，防止 <c>il2cpp_codegen_initialize_runtime_metadata</c> /
    /// <c>il2cpp_object_new</c> / <c>raise_NullReferenceException</c> 等高频 helper 内部的 libc/C++ 调用
    /// 向上游污染所有托管方法的入口寄存器集合。
    /// </summary>
    private (uint General, uint Vector)? HelperBound(HelperIdentity helper)
    {
        // 虚调用 / 接口 / 委托分派会转发任意托管实参（含浮点传参寄存器），保持完全保守。
        if (helper.Operation is RuntimeOperation.Virtual or RuntimeOperation.Interface or RuntimeOperation.Delegate)
        {
            return null;
        }

        if (helper.Operation == RuntimeOperation.FloatAggregateMultiply)
        {
            if (_abiSpec.Abi.Architecture == TargetArchitecture.Arm64)
            {
                return (0x103u, 0u); // x0, x1, x8 (sret)
            }

            return _abiSpec.IntArgumentRegisters.Count >= 3
                ? (0x7u, 0u)
                : null;
        }

        var gprCount = helper.Operation switch
        {
            RuntimeOperation.MemoryBarrier or RuntimeOperation.ReadMemoryBarrier => 0,
            RuntimeOperation.MetadataInit or RuntimeOperation.ClassInit or RuntimeOperation.TypeInit
                or RuntimeOperation.ObjectNew or RuntimeOperation.Unbox or RuntimeOperation.FieldData
                or RuntimeOperation.Terminate or RuntimeOperation.UnwindResume or RuntimeOperation.NullCheck => 1,
            RuntimeOperation.Box or RuntimeOperation.IsInst or RuntimeOperation.CastClass
                or RuntimeOperation.IsAssignableFrom or RuntimeOperation.ArrayStoreCheck
                or RuntimeOperation.Exchange or RuntimeOperation.Rgctx or RuntimeOperation.InitializeArray
                or RuntimeOperation.DelegateEndInvoke => 2,
            RuntimeOperation.ArrayNew or RuntimeOperation.CompareExchange or RuntimeOperation.WriteBarrier
                or RuntimeOperation.StaticConstrainedCallData or RuntimeOperation.IsInstRuntime => 3,
            RuntimeOperation.Throw => helper.ArgumentMap.IsDefaultOrEmpty && helper.ArgumentCount is null or 0 ? 1 : 2,
            RuntimeOperation.ExceptionNew or RuntimeOperation.DelegateBeginInvoke => 4,
            RuntimeOperation.ConstrainedCallData or RuntimeOperation.BoxUnbox
                or RuntimeOperation.DelegateInvoke => 5,
            RuntimeOperation.ConstrainedCall => 6,
            _ => -1
        };
        if (gprCount < 0)
        {
            return null;
        }

        if (helper.ArgumentCount is { } declared && declared > gprCount)
        {
            gprCount = declared;
        }

        if (!helper.ArgumentMap.IsDefaultOrEmpty)
        {
            var next = helper.ArgumentMap.Where(index => index >= 0).DefaultIfEmpty(-1).Max() + 1;
            foreach (var slot in helper.ArgumentMap)
            {
                var used = slot < 0 ? next++ : slot;
                if (used + 1 > gprCount)
                {
                    gprCount = used + 1;
                }
            }
        }

        var maxGpr = Math.Min(31, _abiSpec.IntArgumentRegisters.Count);
        var clamped = Math.Clamp(gprCount, 0, maxGpr);
        return (clamped == 0 ? 0u : (1u << clamped) - 1u, 0u);
    }

    private static bool IsFullyShared(ScriptMethodRecord record) =>
        (!string.IsNullOrEmpty(record.Signature)
            && record.Signature.Contains("Il2CppFullySharedGeneric", StringComparison.Ordinal))
        || record.Name.Contains("Il2CppFullySharedGeneric", StringComparison.Ordinal)
        || record.Method.DeclaringType.Name.Contains("Il2CppFullySharedGeneric", StringComparison.Ordinal)
        || record.Method.Name.Contains("Il2CppFullySharedGeneric", StringComparison.Ordinal)
        || (!record.Method.Arguments.IsDefaultOrEmpty
            && record.Method.Arguments.Any(arg => arg.Name.Contains("Il2CppFullySharedGeneric", StringComparison.Ordinal)));

    private bool IsClassifiableType(TypeConstraint type, bool allowVoid)
    {
        switch (type)
        {
            case TypeConstraint.Unknown:
                return false;
            case TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                return true;
            case TypeConstraint.ManagedValue { Type: var key }:
                if (allowVoid && key.Namespace == "System" && key.Name == "Void")
                {
                    return true;
                }

                if (key.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName
                    || !AbiTypeKeys.IsFullyBound(key))
                {
                    return false;
                }

                // 结构体布局必须已知，才能确定它走 HFA（v0–v3）、GPR 对（x）、还是 >16B 间接指针，绝不靠默认指针猜测。
                return fields.IsValueType(key) == true && fields.UnboxedInstanceSize(key) is > 0;
            default:
                return false;
        }
    }

    private void AccumulateRegisters(
        IEnumerable<string> registers,
        ref uint generalMask,
        ref uint vectorMask)
    {
        foreach (var register in registers)
        {
            var canonical = _abiDescriptor.CanonicalArgumentRegister(register) ?? register;
            var matched = false;
            for (var index = 0; index < _abiSpec.IntArgumentRegisters.Count && index < 31; index++)
            {
                if (string.Equals(_abiSpec.IntArgumentRegisters[index], canonical, StringComparison.OrdinalIgnoreCase))
                {
                    generalMask |= 1u << index;
                    matched = true;
                    break;
                }
            }

            if (matched)
            {
                continue;
            }

            if (!string.IsNullOrEmpty(_abiSpec.IndirectReturnRegister)
                && string.Equals(_abiSpec.IndirectReturnRegister, canonical, StringComparison.OrdinalIgnoreCase))
            {
                var indirectBit = _abiSpec.IntArgumentRegisters.Count;
                if (indirectBit is >= 0 and < 31)
                {
                    generalMask |= 1u << indirectBit;
                }

                continue;
            }

            for (var index = 0; index < _abiSpec.FloatArgumentRegisters.Count && index < 31; index++)
            {
                if (string.Equals(_abiSpec.FloatArgumentRegisters[index], canonical, StringComparison.OrdinalIgnoreCase))
                {
                    vectorMask |= 1u << index;
                    break;
                }
            }
        }
    }
}
