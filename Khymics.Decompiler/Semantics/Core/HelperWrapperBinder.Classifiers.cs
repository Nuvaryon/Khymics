using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class HelperWrapperBinder
{
    private sealed partial class Context
    {
        private Classified? ClassifySetFieldValueHelper(ulong rawEntry)
        {
            var entry = UnwrapUnconditionalTrampolines(CanonicalizeVeneerTarget(rawEntry));
            if (!IsExecutable(entry)
                || boundaries.TryGetMethod(entry, out _)
                || BodyHasIndirectBranch(entry))
            {
                return null;
            }

            var isFourArg = BodyReadsEntryArguments(entry, 4) && !BodyReadsEntryArguments(entry, 5);
            var isThreeArg = !isFourArg && BodyReadsEntryArguments(entry, 3) && !BodyReadsEntryArguments(entry, 4);
            if (!isFourArg && !isThreeArg)
            {
                return null;
            }

            var callsFieldData = false;
            var callsMemcpy = false;
            var callsBarrier = false;
            foreach (var callee in BodyCallTargets(entry).Concat(BodyExternalTailBranches(entry)).Distinct())
            {
                if (boundaries.TryGetMethod(callee, out _))
                {
                    return null;
                }

                if (_plt.TryGetValue(callee, out var pltName)
                    && (pltName.Contains("memcpy", StringComparison.Ordinal) || pltName.Contains("memmove", StringComparison.Ordinal)))
                {
                    callsMemcpy = true;
                    continue;
                }

                var op = ResolveKnownOperation(callee);
                if (op == RuntimeOperation.FieldData)
                {
                    callsFieldData = true;
                }
                else if (op == RuntimeOperation.WriteBarrier)
                {
                    callsBarrier = true;
                }
                else
                {
                    return null;
                }
            }

            if (!callsMemcpy)
            {
                return null;
            }

            if (isFourArg && callsFieldData)
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.FieldData,
                        "il2cpp_codegen_set_field_value",
                        HelperEffect.WritesMemory,
                        ArgumentCount: 4,
                        ArgumentMap: [0, 1, 2, 3]),
                    "helper.set-field-value",
                    $"0x{rawEntry:X}：get_field_data(obj, field) + memcpy + {(callsBarrier ? "WriteBarrier" : "ret")}");
            }

            if (isThreeArg && callsBarrier)
            {
                // Static SetFieldValue(field, valuePtr, size): either calls get_static_field_data or inlines field->parent->static_fields + field->offset.
                var sawFieldOffset = callsFieldData;
                if (!sawFieldOffset)
                {
                    var fieldOffsetOff = options.RuntimeLayout?.Structures?.Find("FieldInfo")?.Member("offset")?.Offset ?? 24L;
                    var end = _functionEnds.TryGetValue(entry, out var fnEnd) ? Math.Min(fnEnd, entry + 20 * 4) : entry + 20 * 4;
                    for (var pc = entry; pc + 4 <= end; pc += 4)
                    {
                        if (!image.TryReadUInt32(pc, out var word)) break;
                        if (((word & 0xFFC00000u) is 0xB9800000u or 0xB9400000u)
                            && ((word >> 5) & 0x1Fu) == 0u
                            && (long)(((word >> 10) & 0xFFFu) * 4u) == fieldOffsetOff)
                        {
                            sawFieldOffset = true;
                            break;
                        }
                    }
                }

                if (sawFieldOffset)
                {
                    return new Classified(
                        new HelperIdentity(
                            RuntimeOperation.FieldData,
                            "il2cpp_codegen_set_static_field_value",
                            HelperEffect.WritesMemory,
                            ArgumentCount: 3,
                            ArgumentMap: [0, 1, 2]),
                        "helper.set-static-field-value",
                        $"0x{rawEntry:X}：field->parent->static_fields + field->offset + memcpy + WriteBarrier");
                }
            }

            return null;
        }

        private Classified? ClassifyVirtualInvokeDataLookup(ulong rawEntry)
        {
            var entry = UnwrapUnconditionalTrampolines(CanonicalizeVeneerTarget(rawEntry));
            if (!IsExecutable(entry)
                || boundaries.TryGetMethod(entry, out _)
                || BodyHasIndirectBranch(entry)
                || !BodyReadsEntryArguments(entry, 2)
                || BodyReadsEntryArguments(entry, 3))
            {
                return null;
            }

            var callees = BodyCallTargets(entry).Distinct().ToArray();
            if (callees.Length != 1
                || boundaries.TryGetMethod(callees[0], out _)
                || (Known.TryGetValue(callees[0], out var knownCallee)
                    && knownCallee.Operation is RuntimeOperation.Throw or RuntimeOperation.Terminate))
            {
                return null;
            }

            var expectedVtable = options.RuntimeLayout?.InterfaceDispatch?.Vtable
                ?? options.RuntimeLayout?.Structures?.Find("Il2CppClass")?.Member("vtable")?.Offset;
            var end = _functionEnds.TryGetValue(entry, out var fnEnd)
                ? Math.Min(fnEnd, entry + 28 * 4)
                : entry + 28 * 4;

            var objReg = -1;
            var klassReg = -1;
            var sawVtableCountHword = false;
            var sawSlotScale16 = false;
            var sawVtableBaseAddToX0 = false;
            for (var pc = entry; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return null;
                }

                // ldr xKlass, [x0/x1, #0]
                if (objReg < 0 && (word & 0xFFFFFC00u) == 0xF9400000u)
                {
                    var rn = (int)((word >> 5) & 0x1Fu);
                    if (rn is 0 or 1)
                    {
                        objReg = rn;
                        klassReg = (int)(word & 0x1Fu);
                        continue;
                    }
                }

                if (klassReg >= 0 && (word & 0xFFC00000u) == 0x79400000u && (int)((word >> 5) & 0x1Fu) == klassReg)
                {
                    sawVtableCountHword = true;
                    continue;
                }

                // Shift by #4 (sizeof(VirtualInvokeData) == 16):
                // - add xRd, xRn, wRm, uxth/uxtw/sxtw #4: (word & 0xFFE01C00) == 0x8B201000
                // - add xRd, xRn, xRm, lsl #4: (word & 0xFFE0FC00) == 0x8B001000
                // - lsl xRd, xRn, #4 (ubfm xRd, xRn, #60, #59): (word & 0xFFFFFC00) == 0xD37CEC00
                if ((word & 0xFFE01C00u) == 0x8B201000u
                    || (word & 0xFFE0FC00u) == 0x8B001000u
                    || (word & 0xFFFFFC00u) == 0xD37CEC00u)
                {
                    sawSlotScale16 = true;
                    continue;
                }

                // add x0, xN, #vtableOffset (no shift)
                if ((word & 0xFFC0001Fu) == 0x91000000u)
                {
                    var imm12 = (long)((word >> 10) & 0xFFFu);
                    if (expectedVtable is { } knownVtable
                        ? imm12 == knownVtable
                        : imm12 is >= 0x100 and <= 0x220 && (imm12 & 7) == 0)
                    {
                        sawVtableBaseAddToX0 = true;
                    }
                }

                if (word == 0xD65F03C0u)
                {
                    break;
                }
            }

            if (objReg is not (0 or 1) || !sawVtableCountHword || !sawSlotScale16 || !sawVtableBaseAddToX0)
            {
                return null;
            }

            var slotReg = 1 - objReg;
            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.Virtual,
                    "il2cpp_codegen_get_virtual_invoke_data",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.Virtual),
                    ArgumentCount: 2,
                    ArgumentMap: [objReg, slotReg]),
                "helper.virtual-invoke-data",
                $"0x{rawEntry:X}：读 [x{objReg}]->vtable[x{slotReg}]（未就绪时调 0x{callees[0]:X}），返回 VirtualInvokeData*");
        }

        private RuntimeOperation? ResolveKnownOperation(ulong callee)
        {
            if (TryGetKnownCallee(callee, out var direct))
            {
                return direct.Operation;
            }

            // 允许一层短蹦床（如内部 inline/wrapper 跳到 Object::GetVirtualMethod 或 Object::Box）。
            if (IsExecutable(callee) && !boundaries.TryGetMethod(callee, out _))
            {
                var trace = Trace(callee);
                if (trace.Calls.Length == 1 && TryGetKnownCallee(trace.Calls[0].Target, out var inner))
                {
                    return inner.Operation;
                }
            }

            return null;
        }

        /// <summary>
        /// 基于 ARM64 控制流图的入口实参寄存器存活读取分析：证明函数体在覆写或被子调用破坏前，
        /// 确实在可达路径上读取了 <c>x0..x_{arity-1}</c> 中的全部 <paramref name="arity"/> 个入口寄存器。
        /// 彻底排除单参 C++ 析构包装（如 <c>FinallyHelper::~FinallyHelper(this)</c>）因同样含 Box+Throw+blr 被误绑为 6 参受限调用助手。
        /// </summary>
        private readonly Dictionary<ulong, uint> _entryArgReadMasks = [];

        private bool BodyReadsEntryArguments(ulong entry, int arity)
        {
            if (arity <= 0 || arity > 8)
            {
                return false;
            }

            var required = (1u << arity) - 1u;
            return (ComputeEntryArgumentReadMask(entry, depth: 0, active: null) & required) == required;
        }

        private uint ComputeEntryArgumentReadMask(ulong entry, int depth, HashSet<ulong>? active)
        {
            if (!IsExecutable(entry))
            {
                return 0;
            }

            if (_entryArgReadMasks.TryGetValue(entry, out var cached))
            {
                return cached;
            }

            var end = _functionEnds.TryGetValue(entry, out var knownEnd)
                ? Math.Min(knownEnd, entry + 256 * 4)
                : entry + 96 * 4;
            if (end <= entry)
            {
                return 0;
            }

            active ??= [];
            if (!active.Add(entry))
            {
                return 0;
            }

            const uint AllArgsMask = 0xFFu;
            var liveInAt = new Dictionary<ulong, uint> { [entry] = AllArgsMask };
            var queue = new Queue<ulong>();
            queue.Enqueue(entry);
            var readEntryArgs = 0u;

            void Propagate(ulong target, uint mask)
            {
                if (mask == 0 || target < entry || target + 4 > end || ((target - entry) & 3) != 0)
                {
                    return;
                }

                var prev = liveInAt.GetValueOrDefault(target);
                var merged = prev | mask;
                if (!liveInAt.ContainsKey(target) || merged != prev)
                {
                    liveInAt[target] = merged;
                    queue.Enqueue(target);
                }
            }

            uint CalleeMask(ulong callee)
            {
                if (Known.TryGetValue(callee, out var helper))
                {
                    if (helper.ArgumentCount is { } count and >= 0 and <= 8)
                    {
                        return count == 0 ? 0u : (1u << count) - 1u;
                    }

                    if (!helper.ArgumentMap.IsDefaultOrEmpty)
                    {
                        var m = 0u;
                        foreach (var idx in helper.ArgumentMap)
                        {
                            if (idx is >= 0 and < 8) m |= 1u << idx;
                        }

                        return m;
                    }
                }

                return depth < 4 && !boundaries.TryGetMethod(callee, out _)
                    ? ComputeEntryArgumentReadMask(callee, depth + 1, active)
                    : 0u;
            }

            while (queue.TryDequeue(out var pc))
            {
                var live = liveInAt[pc];
                if (live == 0 || !image.TryReadUInt32(pc, out var word))
                {
                    continue;
                }

                void ReadReg(int reg)
                {
                    if ((uint)reg < 8u)
                    {
                        readEntryArgs |= live & (1u << reg);
                    }
                }

                void WriteReg(int reg)
                {
                    if ((uint)reg < 8u)
                    {
                        live &= ~(1u << reg);
                    }
                }

                // B / BL imm26
                if ((word & 0x7C000000u) == 0x14000000u)
                {
                    var isLink = (word & 0x80000000u) != 0;
                    var imm26 = (int)(word & 0x03FFFFFFu);
                    if ((imm26 & (1 << 25)) != 0) imm26 |= unchecked((int)0xFC000000u);
                    var rawTarget = unchecked(pc + (ulong)((long)imm26 * 4));
                    var target = CanonicalizeVeneerTarget(rawTarget);
                    if (!isLink)
                    {
                        if (rawTarget >= entry && rawTarget + 4 <= end)
                        {
                            Propagate(rawTarget, live);
                        }
                        else
                        {
                            readEntryArgs |= live & CalleeMask(target);
                        }
                    }
                    else
                    {
                        readEntryArgs |= live & CalleeMask(target);
                    }

                    continue;
                }

                // B.cond imm19
                if ((word & 0xFF000010u) == 0x54000000u)
                {
                    var imm19 = (int)((word >> 5) & 0x7FFFFu) << 13 >> 13;
                    Propagate(unchecked(pc + (ulong)((long)imm19 * 4)), live);
                    Propagate(pc + 4, live);
                    continue;
                }

                // CBZ / CBNZ Rt, imm19
                if ((word & 0x7E000000u) == 0x34000000u)
                {
                    ReadReg((int)(word & 31));
                    var imm19 = (int)((word >> 5) & 0x7FFFFu) << 13 >> 13;
                    Propagate(unchecked(pc + (ulong)((long)imm19 * 4)), live);
                    Propagate(pc + 4, live);
                    continue;
                }

                // TBZ / TBNZ Rt, #bit, imm14
                if ((word & 0x7E000000u) == 0x36000000u)
                {
                    ReadReg((int)(word & 31));
                    var imm14 = (int)((word >> 5) & 0x3FFFu) << 18 >> 18;
                    Propagate(unchecked(pc + (ulong)((long)imm14 * 4)), live);
                    Propagate(pc + 4, live);
                    continue;
                }

                // RET / BR / BLR
                if ((word & 0xFFFFFC1Fu) == 0xD65F0000u)
                {
                    continue;
                }

                if ((word & 0xFFFFFC1Fu) is 0xD61F0000u or 0xD63F0000u)
                {
                    ReadReg((int)((word >> 5) & 31));
                    continue;
                }

                // ADR / ADRP
                if ((word & 0x1F000000u) == 0x10000000u)
                {
                    WriteReg((int)(word & 31));
                    Propagate(pc + 4, live);
                    continue;
                }

                // MOVN / MOVZ / MOVK
                if ((word & 0x1F800000u) == 0x12800000u)
                {
                    var rd = (int)(word & 31);
                    if (((word >> 29) & 3u) == 3u)
                    {
                        ReadReg(rd);
                    }

                    WriteReg(rd);
                    Propagate(pc + 4, live);
                    continue;
                }

                // Load / Store Pair (STP / LDP / STNP / LDNP)
                if ((word & 0x3A000000u) == 0x28000000u)
                {
                    var isVector = ((word >> 26) & 1u) != 0;
                    var isLoad = ((word >> 22) & 1u) != 0;
                    var rt = (int)(word & 31);
                    var rn = (int)((word >> 5) & 31);
                    var rt2 = (int)((word >> 10) & 31);
                    ReadReg(rn);
                    if (!isVector)
                    {
                        if (!isLoad)
                        {
                            ReadReg(rt);
                            ReadReg(rt2);
                        }
                        else
                        {
                            WriteReg(rt);
                            WriteReg(rt2);
                        }
                    }

                    Propagate(pc + 4, live);
                    continue;
                }

                // Literal load LDR Rt, label
                if ((word & 0x3B000000u) == 0x18000000u)
                {
                    if (((word >> 26) & 1u) == 0)
                    {
                        WriteReg((int)(word & 31));
                    }

                    Propagate(pc + 4, live);
                    continue;
                }

                // Single / Exclusive / Atomic Load & Store
                if ((word & 0x0A000000u) == 0x08000000u)
                {
                    var isVector = ((word >> 26) & 1u) != 0;
                    var rt = (int)(word & 31);
                    var rn = (int)((word >> 5) & 31);
                    ReadReg(rn);
                    if ((word & 0x3B200C00u) == 0x38200800u)
                    {
                        ReadReg((int)((word >> 16) & 31));
                    }

                    if (!isVector)
                    {
                        var opc = (word >> 22) & 3u;
                        var isPrfm = (word & 0xFFC00000u) == 0xF9800000u || (word & 0x3FE00C00u) == 0x38800000u;
                        if (!isPrfm)
                        {
                            if (opc == 0u)
                            {
                                ReadReg(rt);
                            }
                            else
                            {
                                WriteReg(rt);
                            }
                        }
                    }

                    Propagate(pc + 4, live);
                    continue;
                }

                // Data Processing — Immediate (ADD/SUB/AND/ORR/EOR/BFM/EXTR)
                if ((word & 0x1C000000u) == 0x10000000u)
                {
                    ReadReg((int)((word >> 5) & 31));
                    if ((word & 0x1F800000u) == 0x13800000u)
                    {
                        ReadReg((int)((word >> 16) & 31));
                    }

                    WriteReg((int)(word & 31));
                    Propagate(pc + 4, live);
                    continue;
                }

                // Data Processing — Register / CSEL / MADD (excluding pure FP/SIMD)
                if ((word & 0x0E000000u) == 0x0A000000u && (word & 0x1E000000u) != 0x1E000000u && (word & 0x1E000000u) != 0x0E000000u)
                {
                    ReadReg((int)((word >> 5) & 31));
                    if ((word & 0x5FE00000u) != 0x5AC00000u)
                    {
                        ReadReg((int)((word >> 16) & 31));
                    }

                    if ((word & 0x1F000000u) == 0x1B000000u)
                    {
                        ReadReg((int)((word >> 10) & 31));
                    }

                    WriteReg((int)(word & 31));
                    Propagate(pc + 4, live);
                    continue;
                }

                Propagate(pc + 4, live);
            }

            active.Remove(entry);
            _entryArgReadMasks[entry] = readEntryArgs;
            return readEntryArgs;
        }

        public void ClassifyByCallProtocol(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            if (options.DescribeUsageSlot is null)
            {
                return;
            }

            foreach (var (target, statistics) in sites.OrderByDescending(pair => pair.Value.Sites))
            {
                if (Known.ContainsKey(target) || statistics.Sites < 4 || statistics.ResultRead * 2 < statistics.Sites)
                {
                    continue;
                }

                // 不返回的抛出 helper（RaiseInvalidCastException(obj, klass)）也传 (对象, klass)：它已按抛出链绑过，
                // 没绑上的也绝不能当 IsInst——看体是否以调用收尾。
                var body = Trace(target);
                if (body.EndsAfterCall)
                {
                    continue;
                }

                var exactThreeArgs = BodyReadsEntryArguments(target, 3) && !BodyReadsEntryArguments(target, 4);
                if (TryInterfaceInvokeProtocol(statistics, exactThreeArgs, out var objectRegister, out var classRegister, out var slotRegister))
                {
                    // 同一调用协议的两种 helper：查到 VirtualInvokeData 就 `ret` 交回去的查询，和查完经方法指针 `br` / `blr` 过去的 invoker
                    // （查找没内联进体里、TryInterfaceSearchBody 认不出的那种）。看体里有没有经寄存器的跳转 / 调用。
                    var invokes = BodyHasIndirectBranch(target);
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.Interface,
                            invokes ? InterfaceInvokerName : "Class::GetInterfaceInvokeDataFromVTable",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Interface),
                            ArgumentCount: 3,
                            ArgumentMap: invokes
                                ? [objectRegister, classRegister, slotRegister, -1, -1, -1, -1, -1]
                                : [objectRegister, classRegister, slotRegister]),
                        "helper.call-protocol",
                        $"0x{target:X}：{statistics.Sites} 个调用点传 (对象 x{objectRegister}, 接口 klass x{classRegister}, 槽号 x{slotRegister})，返回值被读"
                        + (invokes ? "；体里经寄存器跳到方法，是 invoker" : "；体里没有经寄存器的跳转，是查询"));
                    continue;
                }

                // klass 常经 `array->klass->element_class` 一类字段读或早早提进 callee-saved 寄存器（Unity 2020 中 IsInst/IsInstClass/IsInstSealed 分工后，
                // 通用 IsInst 绝大多数调用点来自 ArrayElementTypeCheck 的 `array->klass->element_class`，直接读 TypeInfo 槽的比例可能低于 20%）。
                // 结合机器码级精确 2 参读取证明（读取 x0, x1 且不读 x2），彻底消除调用方 x2 残渣立即数误否决。
                var classInX1 = statistics.Count(1, ArgumentKind.ClassValue);
                var foreignInX1 = statistics.Count(1, ArgumentKind.SlotAddress) + statistics.Count(1, ArgumentKind.Immediate)
                    + statistics.Count(1, ArgumentKind.MethodValue) + statistics.Count(1, ArgumentKind.OtherUsageValue);
                var foreignInX0 = statistics.Count(0, ArgumentKind.SlotAddress) + statistics.Count(0, ArgumentKind.Immediate)
                    + statistics.Count(0, ArgumentKind.MethodValue) + statistics.Count(0, ArgumentKind.ClassValue);
                var deterministicIsInst = IsDeterministicIsInstBody(target);
                if ((((statistics.Sites >= 20 && classInX1 * 5 >= statistics.Sites)
                        || (statistics.Sites >= 6 && classInX1 >= 2 && classInX1 * 20 >= statistics.Sites)
                        || deterministicIsInst)
                    && foreignInX1 * 100 < statistics.Sites
                    && foreignInX0 * 50 < statistics.Sites
                    && !BodyReadsEntryArguments(target, 3)))
                {
                    // 同一协议的两种 helper：IsInst 失败返回 null；Castclass（含 CastclassClass / CastclassSealed）失败调
                    // 已绑好的抛出 helper（RaiseInvalidCastException）。看整段体里有没有调到已知的 Throw。
                    var throws = !deterministicIsInst
                        && BodyCallTargets(target).Any(callee => Known.TryGetValue(callee, out var known) && known.Operation == RuntimeOperation.Throw);
                    var operation = throws ? RuntimeOperation.CastClass : RuntimeOperation.IsInst;
                    Bind(
                        target,
                        new HelperIdentity(operation, throws ? "Castclass" : "Object::IsInst", HelperOperationMap.DefaultEffects(operation), ArgumentCount: 2, ArgumentMap: [0, 1]),
                        "helper.call-protocol",
                        $"0x{target:X}：{statistics.Count(1, ArgumentKind.ClassValue)}/{statistics.Sites} 个调用点 x1 传 klass、x0 传对象，返回值被判读"
                        + (deterministicIsInst ? "；机器码体确定性匹配 Object::IsInst" : string.Empty)
                        + (throws ? "；体里调抛出 helper，失败即抛" : string.Empty));
                    continue;
                }

                // GenericMethod::GetGenericVirtualMethod(vtableSlotMethod, genericVirtualMethod) 协议：
                // 严格 2 参纯查询（x0 = 虚表读出的 MethodInfo*，x1 = usage/RGCTX 读出的泛型 MethodInfo*，绝不读 x2），返回值被读、无间接跳转。
                // 必须排除 3 参 helper（例如 il2cpp_codegen_get_type(funcPtr, strOrMethod, assemblyName) 在 x2 传槽值或字符串）。
                var methodInX1 = statistics.Count(1, ArgumentKind.MethodValue);
                var foreignGvmX1 = statistics.Count(1, ArgumentKind.SlotAddress) + statistics.Count(1, ArgumentKind.Immediate)
                    + statistics.Count(1, ArgumentKind.ClassValue) + statistics.Count(1, ArgumentKind.OtherUsageValue);
                var foreignGvmX0 = statistics.Count(0, ArgumentKind.SlotAddress) + statistics.Count(0, ArgumentKind.Immediate)
                    + statistics.Count(0, ArgumentKind.MethodValue) + statistics.Count(0, ArgumentKind.ClassValue);
                var foreignGvmX2 = statistics.Count(2, ArgumentKind.SlotAddress) + statistics.Count(2, ArgumentKind.Immediate)
                    + statistics.Count(2, ArgumentKind.ClassValue) + statistics.Count(2, ArgumentKind.MethodValue)
                    + statistics.Count(2, ArgumentKind.OtherUsageValue);
                if (statistics.Sites >= 4
                    && methodInX1 * 5 >= statistics.Sites
                    && foreignGvmX1 * 100 < statistics.Sites
                    && foreignGvmX0 * 50 < statistics.Sites
                    && foreignGvmX2 * 10 < statistics.Sites
                    && !BodyReadsEntryArguments(target, 3)
                    && !BodyHasIndirectBranch(target))
                {
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.GenericVirtualMethodLookup,
                            "GenericMethod::GetGenericVirtualMethod",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.GenericVirtualMethodLookup),
                            ArgumentCount: 2,
                            ArgumentMap: [0, 1]),
                        "helper.call-protocol",
                        $"0x{target:X}：{methodInX1}/{statistics.Sites} 个调用点 x1 传 MethodInfo 槽值、严格 2 参且无间接跳转，是泛型虚方法查询");
                }
            }

            Propagate(Known.Keys.ToArray());
        }

        /// <summary>
        /// 机器码级确定性识别 <c>Object::IsInst(obj, klass)</c>（当全部调用点均传入 <c>array-&gt;klass-&gt;element_class</c> 而非静态 TypeInfo 槽时）：
        /// 严格读取 (x0, x1) 2 参、无间接分支、入口含 <c>cbz x0</c> 空指针短路与 <c>ldr xN, [x0]</c> 对象头 klass 解引用，
        /// 且体内所有外部调用目标均已收敛为 <see cref="RuntimeOperation.IsAssignableFrom"/> 或 <see cref="RuntimeOperation.IsInst"/>。
        /// </summary>
        private ulong UnwrapUnconditionalTrampolines(ulong entry)
        {
            var current = entry;
            for (var hop = 0; hop < 3; hop++)
            {
                if (!IsExecutable(current)
                    || boundaries.TryGetMethod(current, out _)
                    || !image.TryReadUInt32(current, out var word)
                    || (word & 0xFC000000u) != 0x14000000u)
                {
                    break;
                }

                var imm26 = (int)(word & 0x03FFFFFFu) << 6 >> 6;
                var next = unchecked(current + (ulong)((long)imm26 * 4));
                if (next == current || !IsExecutable(next) || boundaries.TryGetMethod(next, out _))
                {
                    break;
                }

                current = next;
            }

            return current;
        }

        private bool IsDeterministicIsInstBody(ulong rawEntry)
        {
            var entry = UnwrapUnconditionalTrampolines(rawEntry);
            if (BodyReadsEntryArguments(entry, 3)
                || !BodyReadsEntryArguments(entry, 2))
            {
                return false;
            }

            var callees = BodyCallTargets(entry).Distinct().ToArray();
            var hasAssignableOrIsInstCallee = false;
            foreach (var callee in callees)
            {
                if (Known.TryGetValue(callee, out var known))
                {
                    if (known.Operation is RuntimeOperation.Throw or RuntimeOperation.Terminate)
                    {
                        return false;
                    }

                    if (known.Operation is RuntimeOperation.IsAssignableFrom or RuntimeOperation.IsInst)
                    {
                        hasAssignableOrIsInstCallee = true;
                    }
                }
            }

            var sawX0NullGuard = false;
            var sawX0ClassLoad = false;
            var sawCompareWithX1 = false;
            var sawSelectX0OrZero = false;
            var hasKnownEnd = _functionEnds.TryGetValue(entry, out var knownEnd);
            var limit = hasKnownEnd ? Math.Min(knownEnd, entry + 24 * 4) : entry + 24 * 4;
            for (var address = entry; address + 4 <= limit; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    break;
                }

                // 入口前导快路径绝不得直接尾跳（br xN）：排除接口 invoker；COM/RCW 慢路径（在 IsAssignableFrom 之后）允许 blr QueryInterface。
                if ((word & 0xFFFFFC1Fu) == 0xD61F0000u)
                {
                    return false;
                }

                // CBZ/CBNZ X0, #imm19: sf=1, op=0/1, Rt=0 -> (word & 0xFE00001F) == 0xB4000000
                if ((word & 0xFE00001F) == 0xB4000000)
                {
                    sawX0NullGuard = true;
                }

                // LDR Xd, [X0, #0]（或先 `mov xA, x0; ldr xB, [xA, #0]`）：
                if ((word & 0xFFFFFC00u) == 0xF9400000u)
                {
                    var rn = (int)((word >> 5) & 0x1F);
                    if (rn == 0 || sawX0NullGuard)
                    {
                        sawX0ClassLoad = true;
                    }
                }

                // CMP Xn, X1 or CMP X1, Xm (SUBS XZR, Xn, Xm): (word & 0xFFE0FC1F) == 0xEB00001F
                if ((word & 0xFFE0FC1F) == 0xEB00001F)
                {
                    var rn = (word >> 5) & 0x1F;
                    var rm = (word >> 16) & 0x1F;
                    if (rn == 1 || rm == 1)
                    {
                        sawCompareWithX1 = true;
                    }
                }

                // CSEL X0, X0, XZR, cond or CSEL X0, XZR, X0, cond: (word & 0xFFE00C1F) == 0x9A800000
                if ((word & 0xFFE00C1F) == 0x9A800000)
                {
                    var rn = (word >> 5) & 0x1F;
                    var rm = (word >> 16) & 0x1F;
                    if ((rn == 0 && rm == 31) || (rn == 31 && rm == 0))
                    {
                        sawSelectX0OrZero = true;
                    }
                }

                if (!hasKnownEnd && IsUnconditionalNonLinkTerminator(word))
                {
                    break;
                }
            }

            if (hasAssignableOrIsInstCallee)
            {
                return sawX0NullGuard && sawX0ClassLoad;
            }

            // 内联叶子或仅含类元数据懒初始化的 IsInstSealed / IsInstClass（无抛出路径）：
            // 必须同时具备 x0 判空、对象头 klass 读取、与目标 klass (x1) 比较、以及 csel x0, x0, xzr 返回原引用或 null。
            return sawX0NullGuard && sawX0ClassLoad && sawCompareWithX1 && sawSelectX0OrZero;
        }

        /// <summary>
        /// clang 描出的 16×float 矩阵乘法：调用点在托管方法里，目标本身常被 .eh_frame
        /// 收成独立函数，所以既看外部 <c>bl</c> 目标，也看函数入口。第一条不是 SIMD
        /// <c>ldp</c> 就立刻停，扫全镜像也只是读一个字。
        /// </summary>
        public void ClassifyOutlinedValueOperators(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            foreach (var target in sites.Keys
                .Concat(boundaries.Boundaries.Select(boundary => boundary.StartAddress))
                .Distinct())
            {
                if (Known.ContainsKey(target) || !IsExecutable(target))
                {
                    continue;
                }

                var end = _functionEnds.TryGetValue(target, out var bound) ? bound : (ulong?)null;
                if (image is not ElfImage elfImage || !OutlinedFloatAggregateMultiply.TryMatch(elfImage, target, end))
                {
                    continue;
                }

                Bind(
                    target,
                    new HelperIdentity(
                        RuntimeOperation.FloatAggregateMultiply,
                        "outlined.float4x4_multiply",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.FloatAggregateMultiply),
                        ArgumentCount: 2,
                        ArgumentMap: [0, 1],
                        ManagedType: new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Matrix4x4")),
                    "helper.outlined-float4x4",
                    $"0x{target:X}：从 x0/x1 各读 64 字节、向 x8 写 64 字节的 4s 乘加叶子");
            }
        }

        /// <summary>整段函数体（按 .eh_frame 边界；无 FDE 边界时按内部分支上界在首个无条件终结指令处精确停机，杜绝 4 字节短蹦床越界扫入相邻函数）里有没有经寄存器的跳转或调用（<c>br xN</c> / <c>blr xN</c>）。</summary>
        private bool BodyHasIndirectBranch(ulong entry)
        {
            var hasKnownEnd = _functionEnds.TryGetValue(entry, out var known);
            var end = hasKnownEnd ? known : entry + 64 * 4;
            var maxInternalTarget = entry;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                if (!hasKnownEnd && TryDecodeLocalForwardBranchTarget(address, word, entry, end, maxInternalTarget, out var forwardTarget) && forwardTarget > maxInternalTarget)
                {
                    maxInternalTarget = forwardTarget;
                }

                if (TryDecodeVeneerAt(address, out var veneerTarget, out var veneerCount))
                {
                    var resolved = CanonicalizeVeneerTarget(veneerTarget);
                    if (resolved >= entry && resolved < end)
                    {
                        return true;
                    }

                    address += (ulong)((veneerCount - 1) * 4);
                    if (!hasKnownEnd && address >= maxInternalTarget)
                    {
                        return false;
                    }

                    continue;
                }

                // BR Xn：1101 0110 0001 1111 0000 00nn nnn0 0000；BLR Xn：1101 0110 0011 1111 0000 00nn nnn0 0000。
                if ((word & 0xFFFFFC1F) is 0xD61F0000 or 0xD63F0000)
                {
                    return true;
                }

                if (!hasKnownEnd && address >= maxInternalTarget && IsUnconditionalTerminator(address, word, entry, end, maxInternalTarget))
                {
                    return false;
                }
            }

            return false;
        }

        /// <summary>
        /// 整段函数体（按 .eh_frame 边界；无 FDE 边界时按内部分支上界在无条件终结指令处精确停机）里所有外部 <c>bl</c> / 尾跳 <c>b</c> 的目标。
        /// </summary>
        private IEnumerable<ulong> BodyCallTargets(ulong entry)
        {
            var hasKnownEnd = _functionEnds.TryGetValue(entry, out var known);
            var end = hasKnownEnd ? known : entry + 64 * 4;
            var maxInternalTarget = entry;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    yield break;
                }

                if (!hasKnownEnd && TryDecodeLocalForwardBranchTarget(address, word, entry, end, maxInternalTarget, out var forwardTarget) && forwardTarget > maxInternalTarget)
                {
                    maxInternalTarget = forwardTarget;
                }

                if ((word & 0x7C000000) == 0x14000000)
                {
                    var isLink = (word & 0x80000000) != 0;
                    var imm26 = (int)(word & 0x3FFFFFF);
                    if ((imm26 & (1 << 25)) != 0)
                    {
                        imm26 |= unchecked((int)0xFC000000);
                    }

                    var rawTarget = unchecked(address + (ulong)((long)imm26 * 4));
                    var isExternal = isLink
                        ? rawTarget != address + 4
                        : rawTarget < entry || (hasKnownEnd ? rawTarget >= end : rawTarget >= end || address >= maxInternalTarget);
                    if (isExternal)
                    {
                        yield return CanonicalizeVeneerTarget(rawTarget);
                        if (!hasKnownEnd && !isLink && address >= maxInternalTarget)
                        {
                            yield break;
                        }
                    }
                }
                else if (TryDecodeVeneerAt(address, out var veneerTarget, out var veneerCount))
                {
                    var resolved = CanonicalizeVeneerTarget(veneerTarget);
                    if (resolved < entry || resolved >= end)
                    {
                        yield return resolved;
                    }

                    address += (ulong)((veneerCount - 1) * 4);
                    if (!hasKnownEnd && address >= maxInternalTarget)
                    {
                        yield break;
                    }
                }
                else if (!hasKnownEnd && IsUnconditionalNonLinkTerminator(word) && address >= maxInternalTarget)
                {
                    yield break;
                }
            }
        }

        private static bool IsUnconditionalNonLinkTerminator(uint word) =>
            // RET Xn (0xD65F0000) 或 BR Xn (0xD61F0000)
            (word & 0xFFFFFC1F) is 0xD65F0000 or 0xD61F0000;

        private static bool IsUnconditionalTerminator(ulong address, uint word, ulong entry, ulong maxScanEnd, ulong maxInternalTarget)
        {
            if (IsUnconditionalNonLinkTerminator(word))
            {
                return true;
            }

            if ((word & 0xFC000000) == 0x14000000)
            {
                var imm26 = (int)(word & 0x3FFFFFF);
                if ((imm26 & (1 << 25)) != 0)
                {
                    imm26 |= unchecked((int)0xFC000000);
                }

                var target = unchecked(address + (ulong)((long)imm26 * 4));
                return target < entry || target >= maxScanEnd || target <= address || address >= maxInternalTarget && target > maxInternalTarget;
            }

            return false;
        }

        private bool TryDecodeLocalForwardBranchTarget(ulong address, uint word, ulong entry, ulong maxScanEnd, ulong maxInternalTarget, out ulong target)
        {
            target = 0;
            // B.cond (#imm19 << 2) 或 CBZ/CBNZ (#imm19 << 2)
            if ((word & 0xFF000010) == 0x54000000 || (word & 0x7E000000) == 0x34000000)
            {
                var imm19 = (int)((word >> 5) & 0x7FFFF);
                if ((imm19 & (1 << 18)) != 0)
                {
                    imm19 |= unchecked((int)0xFFF80000);
                }

                var candidate = unchecked(address + (ulong)((long)imm19 * 4));
                if (candidate > address && candidate >= entry && candidate < maxScanEnd)
                {
                    target = candidate;
                    return true;
                }
            }
            // TBZ/TBNZ (#imm14 << 2)
            else if ((word & 0x7E000000) == 0x36000000)
            {
                var imm14 = (int)((word >> 5) & 0x3FFF);
                if ((imm14 & (1 << 13)) != 0)
                {
                    imm14 |= unchecked((int)0xFFFFC000);
                }

                var candidate = unchecked(address + (ulong)((long)imm14 * 4));
                if (candidate > address && candidate >= entry && candidate < maxScanEnd)
                {
                    target = candidate;
                    return true;
                }
            }
            // 已进入局部条件分支区间（address < maxInternalTarget）内的短前向无条件跳 `B done`（跨过慢路径臂汇合到尾声）：
            else if (address < maxInternalTarget && (word & 0xFC000000) == 0x14000000)
            {
                var imm26 = (int)(word & 0x3FFFFFF);
                if ((imm26 & (1 << 25)) != 0)
                {
                    imm26 |= unchecked((int)0xFC000000);
                }

                var candidate = unchecked(address + (ulong)((long)imm26 * 4));
                if (candidate > maxInternalTarget
                    && candidate < maxScanEnd
                    && candidate - maxInternalTarget <= 16 * 4
                    && !Known.ContainsKey(CanonicalizeVeneerTarget(candidate))
                    && !boundaries.TryGetMethod(candidate, out _))
                {
                    target = candidate;
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 整段函数体里经 <c>adrp xN, page</c> + <c>add xN, xN, #off</c> 取到的常量串（≤ 64 字节的可打印 C 串）。
        /// 只认这一对最常见的编码；中间夹别的指令不影响（按寄存器记页）。
        /// </summary>
        private IEnumerable<string> BodyStringReferences(ulong entry)
        {
            var end = _functionEnds.TryGetValue(entry, out var known) ? known : entry + 64 * 4;
            var pages = new ulong?[32];
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    yield break;
                }

                if ((word & 0x9F000000) == 0x90000000)
                {
                    var immlo = (long)((word >> 29) & 3);
                    var immhi = (long)((word >> 5) & 0x7FFFF);
                    var imm = (immhi << 2) | immlo;
                    if ((imm & (1L << 20)) != 0)
                    {
                        imm |= -1L << 21;
                    }

                    pages[word & 0x1F] = unchecked((address & ~0xFFFUL) + (ulong)(imm << 12));
                    continue;
                }

                if ((word & 0xFF800000) == 0x91000000)
                {
                    var rd = (int)(word & 0x1F);
                    var rn = (int)((word >> 5) & 0x1F);
                    var imm12 = (ulong)((word >> 10) & 0xFFF);
                    if (((word >> 22) & 1) != 0)
                    {
                        imm12 <<= 12;
                    }

                    if (pages[rn] is { } page)
                    {
                        var candidate = page + imm12;
                        pages[rd] = rd == rn ? null : pages[rd];
                        if (image.TryReadCString(candidate, out var text, 64)
                            && text is { Length: > 0 }
                            && text.All(character => character is >= ' ' and <= '~'))
                        {
                            yield return text;
                        }
                    }

                    continue;
                }

                // 别的写目标寄存器的指令不追踪；写了 adrp 目标的寄存器在下一次 adrp 前不会再被当页用到——
                // 保守起见不清，误取的地址读不出可打印串就被丢掉。
            }
        }

        /// <summary>
        /// libunwind 的 <c>_Unwind_Resume</c>：体里 <c>_LIBUNWIND_ABORT("_Unwind_Resume() can't return")</c> 把
        /// <c>__func__</c> 当常量串传给 fprintf。LLVM libunwind（NDK r16 起，覆盖 Unity 2018–6000）都是这句。
        /// 它静态链进 libil2cpp，没有 PLT 名字；clang 给每个 C++ cleanup 落地点的收尾都是 <c>bl _Unwind_Resume</c>。
        /// </summary>
        private bool IsLibunwindResume(ulong entry) =>
            BodyStringReferences(entry).Any(text => text == "_Unwind_Resume");

        /// <summary>
        /// 识别 <c>il2cpp_codegen_get_executing_assembly(const RuntimeMethod* method)</c>（libil2cpp 2020–6000）：
        /// <c>ldr xA, [x0, #0x18|#0x20]</c>（<c>MethodInfo::klass</c>，2020 为 0x18、2021.2–6000 为 0x20）→
        /// <c>ldr xB, [xA, #0]</c>（<c>Il2CppClass::image</c>）→
        /// <c>ldr x0, [xB, #0x10]</c>（<c>Il2CppImage::assembly</c>）→ 尾调 <c>b GetAssemblyObject</c>。
        /// </summary>
        private bool TryGetExecutingAssemblyBody(ulong entry)
        {
            // 仅匹配 4 条指令的尾调包装，且不在 script.json 托管方法里（HelperWrapperBinder 只扫描未绑定目标）。
            Span<uint> words = stackalloc uint[4];
            for (var i = 0; i < 4; i++)
            {
                if (!image.TryReadUInt32(entry + (ulong)(i * 4), out words[i]))
                {
                    return false;
                }
            }

            var methodInfoKlass = options.RuntimeLayout?.MethodInfoKlass
                ?? options.RuntimeLayout?.Structures?.Find("MethodInfo")?.Member("klass")?.Offset;
            var classImage = options.RuntimeLayout?.Structures?.Find("Il2CppClass")?.Member("image")?.Offset ?? 0L;
            var imageAssembly = options.RuntimeLayout?.Structures?.Find("Il2CppImage")?.Member("assembly")?.Offset ?? 0x10L;

            // 1) ldr xA, [x0, #MethodInfo::klass]（未给画像时允许 2020 的 0x18 与 2021.2–6000 的 0x20）
            if ((words[0] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn0 = (int)((words[0] >> 5) & 31);
            var rt0 = (int)(words[0] & 31);
            var off0 = (long)(((words[0] >> 10) & 0xFFFu) << 3);
            var validKlassOffset = methodInfoKlass is { } expectedKlass
                ? off0 == expectedKlass
                : off0 is 0x18 or 0x20;
            if (rn0 != 0 || rt0 == 31 || !validKlassOffset)
            {
                return false;
            }

            // 2) ldr xB, [xA, #Il2CppClass::image]
            if ((words[1] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn1 = (int)((words[1] >> 5) & 31);
            var rt1 = (int)(words[1] & 31);
            var off1 = (long)(((words[1] >> 10) & 0xFFFu) << 3);
            if (rn1 != rt0 || rt1 == 31 || off1 != classImage)
            {
                return false;
            }

            // 3) ldr x0, [xB, #Il2CppImage::assembly]
            if ((words[2] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn2 = (int)((words[2] >> 5) & 31);
            var rt2 = (int)(words[2] & 31);
            var off2 = (long)(((words[2] >> 10) & 0xFFFu) << 3);
            if (rn2 != rt1 || rt2 != 0 || off2 != imageAssembly)
            {
                return false;
            }

            // 4) b target（不能是已识别的 Throw / ClassInit / ObjectNew 等别类助手）
            if ((words[3] & 0xFC000000u) != 0x14000000u)
            {
                return false;
            }

            var imm26 = (long)(words[3] & 0x03FFFFFFu);
            if ((imm26 & (1L << 25)) != 0)
            {
                imm26 |= ~((1L << 26) - 1);
            }

            var target = unchecked((ulong)((long)(entry + 12) + (imm26 << 2)));
            return target != entry
                && (!Known.TryGetValue(target, out var known) || known.Operation == RuntimeOperation.GetExecutingAssembly);
        }

        /// <summary>
        /// 识别 <c>il2cpp_codegen_get_thread_static_data(Il2CppClass* klass)</c>（libil2cpp 2020–6000）：
        /// <c>ldr w0, [x0, #thread_static_fields_offset]</c>（或 <c>ldrsw x0, [x0, #thread_static_fields_offset]</c>）后，
        /// 尾调 <c>b Thread::GetThreadStaticData</c>（或 <c>bl Thread::GetThreadStaticData; ret</c>），
        /// 且目标函数入口对 32 位打包槽位 <c>w0</c> 做高 16 位移位与低 16 位掩码提取。
        /// </summary>
        /// <summary>
        /// 识别无导出符号锚点的 <c>Object::Unbox(Il2CppObject* obj)</c> 2 指令纯叶子体（libil2cpp 2018–6000）：
        /// <c>[可选 bti c]; add x0, x0, #sizeof(Il2CppObject); ret</c>（64 位下 <c>sizeof(Il2CppObject) == 0x10</c>）。
        /// 当 <c>il2cpp_object_unbox</c> 直接将 <c>add x0, x0, #0x10; ret</c> 内联进自身时，导出锚点无法经调用边传播到内部 <c>Object::Unbox</c>，
        /// 进而导致尾跳它的 <c>il2cpp_codegen_object_unbox</c> 退化为未绑定 <c>call.unknown</c>。
        /// </summary>
        private bool TryObjectUnboxLeafBody(ulong entry, out long headerSize)
        {
            headerSize = options.RuntimeLayout?.Structures?.Find("Il2CppObject")?.Size
                ?? (long)(image.PointerSize * 2);
            if (headerSize <= 0 || headerSize > 0xFFFL)
            {
                return false;
            }

            var pc = entry;
            if (!image.TryReadUInt32(pc, out var w0))
            {
                return false;
            }

            if (w0 == 0xD503245Fu) // bti c
            {
                pc += 4;
                if (!image.TryReadUInt32(pc, out w0))
                {
                    return false;
                }
            }

            // add x0, x0, #headerSize (sf=1, op=0, S=0, sh=0, Rn=0, Rd=0)
            if ((w0 & 0xFFC003FFu) != 0x91000000u
                || (long)((w0 >> 10) & 0xFFFu) != headerSize)
            {
                return false;
            }

            return image.TryReadUInt32(pc + 4, out var w1) && w1 == 0xD65F03C0u;
        }

        private bool TryGetThreadStaticDataBody(ulong entry)
        {
            if (!image.TryReadUInt32(entry, out var w0)
                || !image.TryReadUInt32(entry + 4, out var w1))
            {
                return false;
            }

            var op0 = w0 & 0xFFC00000u;
            if (op0 is not (0xB9400000u or 0xB9800000u)
                || ((w0 >> 5) & 0x1Fu) != 0
                || (w0 & 0x1Fu) != 0)
            {
                return false;
            }

            var byteOffset = (long)((w0 >> 10) & 0xFFFu) * 4L;
            var expectedOffset = options.RuntimeLayout?.Structures?.Find("Il2CppClass")?.Member("thread_static_fields_offset")?.Offset;
            if (expectedOffset is { } knownOffset and > 0)
            {
                if (byteOffset != knownOffset)
                {
                    return false;
                }
            }
            else if (byteOffset is < 0x80 or > 0x240)
            {
                return false;
            }

            var branchOp = w1 & 0xFC000000u;
            if (branchOp == 0x94000000u)
            {
                if (!image.TryReadUInt32(entry + 8, out var w2) || w2 != 0xD65F03C0u)
                {
                    return false;
                }
            }
            else if (branchOp != 0x14000000u)
            {
                return false;
            }

            var imm26 = (long)(w1 & 0x03FFFFFFu);
            if ((imm26 & (1L << 25)) != 0)
            {
                imm26 |= ~((1L << 26) - 1);
            }

            var target = unchecked((ulong)((long)(entry + 4) + (imm26 << 2)));
            if (target == entry)
            {
                return false;
            }

            if (Known.TryGetValue(target, out var known))
            {
                return known.Operation == RuntimeOperation.ThreadStaticData;
            }

            var sawHigh16Shift = false;
            var sawLow16Mask = false;
            for (var i = 0; i < 24; i++)
            {
                if (!image.TryReadUInt32(target + (ulong)(i * 4), out var insn))
                {
                    break;
                }

                if ((insn & 0xFFFFFC00u) is 0x53107C00u or 0x13107C00u)
                {
                    sawHigh16Shift = true;
                }

                if ((insn & 0xFFFFFC00u) is 0x12003C00u or 0x53003C00u)
                {
                    sawLow16Mask = true;
                }

                if (sawHigh16Shift && sawLow16Mask)
                {
                    return true;
                }

                if (insn == 0xD65F03C0u)
                {
                    break;
                }
            }

            return false;
        }

        private Arm64AtomicSummary? _atomics;
        private readonly Dictionary<ulong, int> _gcMarks = [];

        /// <summary>
        /// <c>InterfaceFuncInvokerN&lt;…&gt;::Invoke(slot, itf, obj, …)</c>（clang 在冷路径上不内联，留成一个函数）查接口槽的那段（libil2cpp 2019–6000）：
        /// 读对象的 klass（<c>ldr x8, [obj]</c>）、读接口个数（<c>ldrh</c> klass 上的一格）、循环里拿表项和接口 klass 比（<c>cmp</c>）、
        /// 命中后把槽号按 16 位加到偏移上（<c>add w9, w9, wSlot, uxth</c>）。三个来源都追到入口实参寄存器才算。
        /// </summary>
        private bool TryInterfaceSearchBody(ulong entry, out int objectRegister, out int classRegister, out int slotRegister)
        {
            objectRegister = classRegister = slotRegister = -1;
            const int NotArgument = -1;
            var origin = new int[32];
            Array.Fill(origin, NotArgument);
            for (var register = 0; register < 8; register++)
            {
                origin[register] = register;
            }

            var klass = -1;
            var sawCount = false;
            var sawIndirectCall = false;
            // 多实参的 InterfaceActionInvokerN / InterfaceFuncInvokerN 序言与尾声要保存/恢复多对 callee-saved 寄存器，体长超过 32 条。
            var end = _functionEnds.TryGetValue(entry, out var known) ? Math.Min(known, entry + 64 * 4) : entry + 64 * 4;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                var first = (int)(word & 31);
                var second = (int)((word >> 5) & 31);
                var third = (int)((word >> 16) & 31);
                if ((word & 0xFFE0FFE0) is 0xAA0003E0 or 0x2A0003E0)
                {
                    origin[first] = origin[third];
                }
                else if ((word & 0xFFFFFC00) == 0xF9400000 && klass < 0 && origin[second] != NotArgument)
                {
                    objectRegister = origin[second];
                    klass = first;
                    origin[first] = NotArgument;
                }
                else if ((word & 0xFFC00000) == 0x79400000 && second == klass)
                {
                    sawCount = true;
                    origin[first] = NotArgument;
                }
                else if ((word & 0xFFE0FC1F) == 0xEB00001F && sawCount && classRegister < 0)
                {
                    classRegister = origin[third] != NotArgument ? origin[third] : origin[second];
                }
                else if ((word & 0xFFE0FC00) == 0x0B202000 && classRegister >= 0 && origin[third] != NotArgument)
                {
                    slotRegister = origin[third];
                }
                // 查到之后尾跳到方法上（`br xN`）或经寄存器调完返回（`blr xN; …; ret`）的才是 invoker；
                // 直接 `ret` 的是把 invoke data 交回去的查询（Class::GetInterfaceInvokeDataFromVTable）。
                else if ((word & 0xFFFFFC1F) == 0xD61F0000 && slotRegister >= 0)
                {
                    return objectRegister != classRegister && objectRegister != slotRegister && classRegister != slotRegister;
                }
                else if ((word & 0xFFFFFC1F) == 0xD63F0000 && slotRegister >= 0)
                {
                    sawIndirectCall = true;
                    for (var register = 0; register <= 18; register++)
                    {
                        origin[register] = NotArgument;
                    }
                }
                else if (word == 0xD65F03C0)
                {
                    return sawIndirectCall && objectRegister != classRegister && objectRegister != slotRegister && classRegister != slotRegister;
                }
            }

            return false;
        }

        /// <summary>
        /// x0..x2 里正好一个对象（≥ 90% 看不出来源）、一个小立即数槽号（≥ 90%，槽号 0 编成 <c>mov w2, wzr</c>）、
        /// 一个接口 klass（≥ 50% 直接读自 TypeInfo 槽，其余多是提进 callee-saved 后线性扫描丢了来源）。
        /// </summary>
        private static bool TryInterfaceInvokeProtocol(
            SiteStatistics statistics,
            bool exactThreeArgs,
            out int objectRegister,
            out int classRegister,
            out int slotRegister)
        {
            objectRegister = classRegister = slotRegister = -1;
            var minSites = exactThreeArgs ? 4 : 20;
            if (statistics.Sites < minSites)
            {
                return false;
            }

            for (var register = 0; register < 3; register++)
            {
                var immOrZero = statistics.Count(register, ArgumentKind.Immediate) + statistics.Count(register, ArgumentKind.Zero);
                var classCount = statistics.Count(register, ArgumentKind.ClassValue);
                var foreignClass = statistics.Count(register, ArgumentKind.SlotAddress)
                    + statistics.Count(register, ArgumentKind.MethodValue)
                    + statistics.Count(register, ArgumentKind.Immediate);
                var slotThreshold = exactThreeArgs ? 8 : 9;
                var hasClassEvidence = exactThreeArgs
                    ? ((statistics.Sites >= 20 && classCount * 10 >= statistics.Sites)
                        || (statistics.Sites >= 4 && classCount >= 1 && classCount * 20 >= statistics.Sites))
                    : classCount * 2 >= statistics.Sites;
                if (immOrZero * 10 >= statistics.Sites * slotThreshold)
                {
                    slotRegister = register;
                }
                else if (hasClassEvidence && foreignClass * 100 < statistics.Sites)
                {
                    classRegister = register;
                }
                else if (statistics.Mostly(register, ArgumentKind.Other)
                    || (exactThreeArgs
                        && statistics.Count(register, ArgumentKind.Other) * 4 >= statistics.Sites * 3
                        && (foreignClass + classCount) * 20 < statistics.Sites))
                {
                    objectRegister = register;
                }
            }

            return objectRegister >= 0 && classRegister >= 0 && slotRegister >= 0;
        }

        // ------------------------------------------------------------------ 3. 收敛

        public void Close(IEnumerable<ulong> candidates)
        {
            var pending = new HashSet<ulong>(candidates.Where(IsBindable));
            for (var round = 0; round < MaximumRounds && pending.Count > 0; round++)
            {
                var progressed = false;
                var exceptionFactoryVotes = new Dictionary<ulong, int>();
                var exceptionRaiserVotes = new Dictionary<ulong, int>();
                foreach (var candidate in pending.ToArray())
                {
                    if ((ClassifyNullCheck(candidate)
                        ?? ClassifyOutlinedClassInit(candidate)
                        ?? ClassifyOutlinedUnbox(candidate)
                        ?? ClassifyOutlinedExceptionWithParam(candidate)) is { } guarded)
                    {
                        Bind(candidate, guarded.Identity, guarded.Rule, guarded.Detail);
                        pending.Remove(candidate);
                        progressed = true;
                        continue;
                    }

                    var trace = ThrowAwareTrace(candidate);
                    if (Classify(trace) is not { } classified)
                    {
                        VoteExceptionFactory(trace, exceptionFactoryVotes);
                        VoteExceptionRaiser(trace, exceptionRaiserVotes);
                        // 体里调到的目标本身还没名字：也放进待办，下一轮可能就有了。
                        foreach (var call in trace.Calls)
                        {
                            var callTarget = CanonicalizeVeneerTarget(call.Target);
                            if (IsBindable(callTarget) && pending.Add(callTarget))
                            {
                                progressed = true;
                            }
                        }

                        continue;
                    }

                    Bind(candidate, classified.Identity, classified.Rule, classified.Detail);
                    pending.Remove(candidate);
                    progressed = true;
                }

                // 导出的 il2cpp_exception_from_name_msg 走的是 `const char*` 重载；GetXxxException 一族调的是内部的
                // StringView 重载，没有 C API 直达。但只有异常构造会传 ("System", "…Exception") 这对常量串：
                // 至少两个小函数这样调同一个目标，它就是 Exception::FromNameMsg。
                foreach (var (factory, votes) in exceptionFactoryVotes)
                {
                    if (votes >= 2 && IsBindable(factory))
                    {
                        Bind(
                            factory,
                            new HelperIdentity(RuntimeOperation.ExceptionNew, "Exception::FromNameMsg", HelperOperationMap.DefaultEffects(RuntimeOperation.ExceptionNew), ArgumentMap: [0, 1, 2, 3]),
                            "helper.exception-factory",
                            $"0x{factory:X}：{votes} 个小函数传 (\"System\", \"…Exception\") 常量串对调它");
                        progressed = true;
                    }
                }

                // 符号表或 PLT 被抹去时，Exception::Raise(ex, methodInfo) 仍被一族 RaiseXxxException 统一收尾调用：
                // 前面调用已认出的具体异常构造（ExceptionNew），紧接以调用同一目标收尾（EndsAfterCall 或尾跳），
                // 且该目标自身满足 `[可选 Prepare]; __cxa_allocate_exception; str ex, [x0]; __cxa_throw`（不少于 2 次调用、写 [x0]、调用后结束）。
                foreach (var (raiser, votes) in exceptionRaiserVotes)
                {
                    if (votes < 2 || !IsBindable(raiser))
                    {
                        continue;
                    }

                    var raiserTrace = Trace(raiser);
                    if (raiserTrace.Calls.Length < 2
                        || !raiserTrace.StoresThroughFirstArgument
                        || !raiserTrace.EndsAfterCall)
                    {
                        continue;
                    }

                    Bind(
                        raiser,
                        new HelperIdentity(
                            RuntimeOperation.Throw,
                            "Exception::Raise",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Throw),
                            ArgumentCount: 1,
                            ArgumentMap: [0]),
                        "helper.exception-raiser",
                        $"0x{raiser:X}：{votes} 个 RaiseXxxException 收尾调它，体写 [x0] 后抛 C++ 异常");
                    pending.Remove(raiser);
                    if (_anchoredCxaAllocateException == 0 && _anchoredCxaThrow == 0)
                    {
                        var allocTarget = CanonicalizeVeneerTarget(raiserTrace.Calls[^2].Target);
                        var throwTarget = CanonicalizeVeneerTarget(raiserTrace.Calls[^1].Target);
                        if (allocTarget != 0 && throwTarget != 0 && allocTarget != throwTarget)
                        {
                            _anchoredCxaAllocateException = allocTarget;
                            _anchoredCxaThrow = throwTarget;
                        }
                    }

                    progressed = true;
                }

                if (!progressed)
                {
                    break;
                }
            }
        }

        private void VoteExceptionFactory(HelperBodyTrace trace, Dictionary<ulong, int> votes)
        {
            if (trace.Calls.Length == 0 || trace.TailTarget is null && !trace.Returns)
            {
                return;
            }

            var last = trace.Calls[^1];
            if (Known.ContainsKey(last.Target)
                || last.Arguments.Length < 3
                || last.Arguments[1] is not HelperBodyTrace.Source.Address { Value: var nsAddress }
                || last.Arguments[2] is not HelperBodyTrace.Source.Address { Value: var nameAddress }
                || !image.TryReadCString(nsAddress, out var ns, 64)
                || !image.TryReadCString(nameAddress, out var name, 128)
                || string.IsNullOrEmpty(ns)
                || string.IsNullOrEmpty(name)
                || !ns.StartsWith("System", StringComparison.Ordinal)
                || !name.EndsWith("Exception", StringComparison.Ordinal))
            {
                return;
            }

            votes[last.Target] = votes.GetValueOrDefault(last.Target) + 1;
        }

        private void VoteExceptionRaiser(HelperBodyTrace trace, Dictionary<ulong, int> votes)
        {
            if (trace.Calls.Length < 2 || (!trace.EndsAfterCall && trace.TailTarget is null))
            {
                return;
            }

            var raiser = CanonicalizeVeneerTarget(trace.Calls[^1].Target);
            if (!IsBindable(raiser))
            {
                return;
            }

            var constructsException = trace.Calls
                .Take(trace.Calls.Length - 1)
                .Any(call => TryGetKnownCallee(call.Target, out var callee)
                    && callee is { Operation: RuntimeOperation.ExceptionNew, ManagedType: not null });
            if (constructsException)
            {
                votes[raiser] = votes.GetValueOrDefault(raiser) + 1;
            }
        }

        /// <summary>
        /// <c>Exception::GetArgumentException(arg, msg)</c> 与 <c>Exception::GetArgumentNullException(arg)</c>：
        /// 前半段直线调 <c>Exception::FromNameMsg(corlib, "System", "…Exception", msg)</c>，随后因可选写入 <c>param_name</c>
        /// 出现 <c>cbz xParam, retLabel</c>（若参数名非空则 <c>String::New</c> + <c>WriteBarrier</c>，再合流返回新建的异常对象）。
        /// </summary>
        private Classified? ClassifyOutlinedExceptionWithParam(ulong entry)
        {
            var prefix = Trace(entry);
            if (!prefix.Opaque || prefix.Calls.Length == 0)
            {
                return null;
            }

            var factorySite = prefix.Calls[^1];
            if (!TryGetKnownCallee(factorySite.Target, out var factory)
                || factory.Operation != RuntimeOperation.ExceptionNew
                || factory.ManagedType is not null)
            {
                return null;
            }

            var factoryMap = factory.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(factory.Operation)) : factory.ArgumentMap;
            if (ReadString(factorySite, factoryMap, 1, identifierOnly: true) is not { } ns
                || ReadString(factorySite, factoryMap, 2, identifierOnly: true) is not { } name)
            {
                return null;
            }

            var messageRegister = factoryMap.Length > 3 ? factoryMap[3] : 3;
            var messageSource = messageRegister >= 0 && messageRegister < factorySite.Arguments.Length
                ? factorySite.Arguments[messageRegister]
                : null;

            var end = _functionEnds.TryGetValue(entry, out var fnEnd)
                ? Math.Min(fnEnd, entry + 36 * 4)
                : entry + 36 * 4;
            const int ExceptionToken = -2;
            const int UnknownOrigin = -1;
            var origins = new int[32];
            Array.Fill(origins, UnknownOrigin);
            for (var i = 0; i < 8; i++)
            {
                origins[i] = i;
            }

            var factoryTarget = CanonicalizeVeneerTarget(factorySite.Target);
            var sawFactoryCall = false;
            var paramIndex = -1;
            ulong? retLabel = null;
            ulong cbzPc = 0;
            for (var pc = entry; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return null;
                }

                // mov xd, xm / mov wd, wm
                if ((word & 0x7FE0FFE0u) == 0x2A0003E0u)
                {
                    var rd = (int)(word & 0x1Fu);
                    var rm = (int)((word >> 16) & 0x1Fu);
                    if (rd < 31)
                    {
                        origins[rd] = rm < 31 ? origins[rm] : UnknownOrigin;
                    }

                    continue;
                }

                if (HelperBodyTrace.TryBranch(word, pc, out var callTarget, out var link))
                {
                    if (!link)
                    {
                        return null;
                    }

                    var canonicalCall = CanonicalizeVeneerTarget(callTarget);
                    for (var r = 0; r < 18; r++)
                    {
                        origins[r] = UnknownOrigin;
                    }

                    if (canonicalCall == factoryTarget)
                    {
                        sawFactoryCall = true;
                        origins[0] = ExceptionToken;
                    }

                    continue;
                }

                // cbz xParam, retLabel right after FromNameMsg (+ optional mov xSaved, x0)
                if (sawFactoryCall && (word & 0xFF000000u) == 0xB4000000u)
                {
                    var reg = (int)(word & 0x1Fu);
                    if (reg >= 31 || origins[reg] < 0)
                    {
                        return null;
                    }

                    var imm19 = ((int)((word >> 5) & 0x7FFFFu) << 13) >> 13;
                    var target = unchecked(pc + (ulong)((long)imm19 * 4));
                    if (target <= pc + 4 || target >= end)
                    {
                        return null;
                    }

                    paramIndex = origins[reg];
                    retLabel = target;
                    cbzPc = pc;
                    break;
                }

                // Clobber non-stack/non-nop destination registers before FromNameMsg
                if ((word & 0xFFC003E0u) is 0xA98003E0u or 0xA90003E0u || (word & 0xFFE00FFFu) == 0xF8000FFEu || word == 0xD503233Fu)
                {
                    continue;
                }

                var dest = (int)(word & 0x1Fu);
                if (dest < 31)
                {
                    origins[dest] = UnknownOrigin;
                }
            }

            if (retLabel is not { } epilogue || paramIndex < 0)
            {
                return null;
            }

            // Between cbz and epilogue: only param_name string materialization + WriteBarrier, no backward/indirect branches or managed calls.
            var midCalls = 0;
            for (var pc = cbzPc + 4; pc < epilogue; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return null;
                }

                if ((word & 0xFE1FFC1Fu) == 0xD61F0000u || (word & 0xFF000010u) == 0x54000000u || (word & 0x7E000000u) is 0x34000000u or 0x36000000u)
                {
                    return null;
                }

                if (HelperBodyTrace.TryBranch(word, pc, out var midTarget, out var midLink))
                {
                    if (!midLink)
                    {
                        return null;
                    }

                    var canonicalMid = CanonicalizeVeneerTarget(midTarget);
                    if (boundaries.TryGetMethod(canonicalMid, out _)
                        || (TryGetKnownCallee(canonicalMid, out var midCallee)
                            && midCallee.Operation is RuntimeOperation.Throw or RuntimeOperation.Terminate))
                    {
                        return null;
                    }

                    if (++midCalls > 3)
                    {
                        return null;
                    }
                }
            }

            // Epilogue at retLabel must move saved ExceptionToken into x0 (if not already there), restore stack, and ret.
            var retOrigin = midCalls > 0 ? UnknownOrigin : origins[0];
            var returnedException = false;
            for (var pc = epilogue; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return null;
                }

                if ((word & 0x7FE0FFE0u) == 0x2A0003E0u && (word & 0x1Fu) == 0)
                {
                    var rm = (int)((word >> 16) & 0x1Fu);
                    retOrigin = rm >= 19 && rm < 31 ? origins[rm] : UnknownOrigin;
                    continue;
                }

                if ((word & 0xFFC003E0u) is 0xA8C003E0u or 0xA94003E0u
                    || (word & 0xFFE00FFFu) == 0xF84007FEu
                    || ((word & 0xFF8003FFu) == 0x910003FFu)
                    || word == 0xD50323BFu)
                {
                    continue;
                }

                if (word == 0xD65F03C0u)
                {
                    returnedException = retOrigin == ExceptionToken;
                    break;
                }

                return null;
            }

            if (!returnedException)
            {
                return null;
            }

            var managedType = new TypeKey(CoreLibAssemblyName(), ns, name);
            if (messageSource is HelperBodyTrace.Source.Argument { Index: var msgIndex } && msgIndex != paramIndex)
            {
                // BCL ArgumentException(message, paramName) vs ArgumentOutOfRangeException(paramName, message).
                var map = name == "ArgumentException"
                    ? ImmutableArray.Create(msgIndex, paramIndex)
                    : ImmutableArray.Create(paramIndex, msgIndex);
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.ExceptionNew,
                        $"get_{name}",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.ExceptionNew),
                        ArgumentCount: 2,
                        ArgumentMap: map,
                        ManagedType: managedType),
                    "helper.exception-new-param",
                    $"0x{entry:X}：FromNameMsg(\"{ns}\", \"{name}\", x{msgIndex}) + 可选 param_name x{paramIndex}");
            }

            if (messageSource is HelperBodyTrace.Source.Zero)
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.ExceptionNew,
                        $"get_{name}",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.ExceptionNew),
                        ArgumentCount: 1,
                        ArgumentMap: [paramIndex],
                        ManagedType: managedType),
                    "helper.exception-new-param",
                    $"0x{entry:X}：FromNameMsg(\"{ns}\", \"{name}\", null) + 可选 param_name x{paramIndex}");
            }

            return null;
        }

        private readonly record struct Classified(HelperIdentity Identity, string Rule, string Detail);

        /// <summary>
        /// il2cpp 的 <c>NullCheck(p)</c> 被 clang 描成了函数（sanandreas 那份构建，托管代码里一处成员访问前一次 <c>bl</c>）：
        /// <c>cbz x0, L; ret; L: … bl 抛 NullReferenceException</c>。快路径原样返回 x0；慢路径第一次调用必须是已经认出、
        /// 抛的正是 NullReferenceException 的 helper（它不返回，之后的指令已是别的函数）。直线轨迹在 cbz 处就停了，这里单独认。
        /// </summary>
        private Classified? ClassifyNullCheck(ulong entry)
        {
            const uint CompareAndBranchZeroX0 = 0xB4000000;
            if (!image.TryReadUInt32(entry, out var first)
                || (first & 0xFF00001F) != CompareAndBranchZeroX0
                || !image.TryReadUInt32(entry + 4, out var second)
                || second != 0xD65F03C0)
            {
                return null;
            }

            var displacement = (int)((first >> 5) & 0x7FFFF) << 13 >> 11;
            var slow = (ulong)((long)entry + displacement);
            var trace = HelperBodyTrace.Read(image, slow, _functionEnds.TryGetValue(entry, out var end) ? end : null);
            if (trace.Calls.Length == 0
                || !Known.TryGetValue(trace.Calls[0].Target, out var thrower)
                || thrower.Operation != RuntimeOperation.Throw
                || thrower.ManagedType is not { Namespace: "System", Name: "NullReferenceException" })
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.NullCheck,
                    "NullCheck",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.NullCheck),
                    ArgumentCount: 1,
                    ArgumentMap: [0]),
                "helper.null-check",
                $"0x{entry:X}：cbz x0 → ret，否则 {thrower.DisplayName}");
        }

        /// <summary>
        /// il2cpp 的类初始化守卫（<c>if (!klass-&gt;cctor_finished) il2cpp_runtime_class_init(klass)</c>）多数内联在调用方，有时被 clang 描成函数（blockdefenders 的冷路径上）：
        /// <c>ldr wA, [x0, #K]; cbz wA, S; ret; S: b 慢路径</c>（或 <c>cbnz</c> 跳到 <c>ret</c>）。慢路径已认出是 ClassInit，它就是带守卫的 ClassInit。
        /// 这种函数只在冷路径上出现，调用点统计永远不够。没认出来时留成 <c>call.unknown(klass)</c>，又被当成在分配：<c>new Type();</c>。
        /// </summary>
        private Classified? ClassifyOutlinedClassInit(ulong entry)
        {
            const uint Return = 0xD65F03C0;
            if (!image.TryReadUInt32(entry, out var load)
                || (load & 0xFFC003E0) != 0xB9400000
                || !image.TryReadUInt32(entry + 4, out var test)
                || (test & 0x7F000000) != 0x34000000
                || (test >> 31) != 0
                || (test & 0x1F) != (load & 0x1F))
            {
                return null;
            }

            var branch = unchecked(entry + 4 + (ulong)((long)((int)((test >> 5) & 0x7FFFF) << 13 >> 13) * 4));
            var (returnAt, slowAt) = (test & 0x01000000) != 0
                ? (branch, entry + 8) // cbnz wA, R; b 慢路径
                : (entry + 8, branch); // cbz wA, S; ret; S: b 慢路径
            if (!image.TryReadUInt32(returnAt, out var returned)
                || returned != Return
                || !image.TryReadUInt32(slowAt, out var jump)
                || (jump & 0xFC000000) != 0x14000000)
            {
                return null;
            }

            var slow = unchecked(slowAt + (ulong)((long)((int)(jump & 0x3FFFFFF) << 6 >> 6) * 4));
            if (!Known.TryGetValue(slow, out var init) || init.Operation != RuntimeOperation.ClassInit)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ClassInit,
                    init.DisplayName,
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ClassInit),
                    ArgumentCount: 1,
                    ArgumentMap: [0]),
                "helper.outlined-class-init",
                $"0x{entry:X}：[x0 + {(load >> 10 & 0xFFF) * 4}] 非零即返回，否则尾调 0x{slow:X}（{init.DisplayName}）");
        }

        /// <summary>
        /// il2cpp 的 <c>UnBox(obj, klass)</c> 被 clang 描成了函数（game_1 那份 Unity 6 构建，第三方程序集里拆箱多数 <c>bl</c> 它）：
        /// <c>cbz x0, N</c>；<c>obj-&gt;klass-&gt;[E]</c> 与 <c>klass-&gt;[E]</c>（同一位移，libil2cpp 里是 element_class）比较，<c>b.ne F</c>；
        /// 相等就尾跳已认出的 <c>Object::Unbox(obj)</c>。N 处第一次调用抛 NullReferenceException，F 处第一次调用抛 InvalidCastException
        /// （都已认出）。结果是载荷地址，规范实参 (obj, klass)：拆箱的折叠按 klass 或支配它的类型测试定 T。
        /// </summary>
        private Classified? ClassifyOutlinedUnbox(ulong entry)
        {
            const string Instance = "obj", Klass = "klass", InstanceKlass = "obj.klass", Opaque = "?";
            var end = _functionEnds.TryGetValue(entry, out var functionEnd) ? functionEnd : entry + 0x60;
            var registers = new string[32];
            Array.Fill(registers, Opaque);
            registers[0] = Instance;
            registers[1] = Klass;
            ulong? nullPath = null;
            ulong? failPath = null;
            string? compared = null;
            for (var address = entry; address < end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var instruction))
                {
                    return null;
                }

                switch (instruction)
                {
                    // str x30, [sp, #-16]! / stp x29, x30, [sp, #-16]! / mov x29, sp / paciasp；ldr x30, [sp], #16 / ldp x29, x30, [sp], #16 / autiasp
                    case 0xF81F0FFE or 0xA9BF7BFD or 0x910003FD or 0xD503233F or 0xF84107FE or 0xA8C17BFD or 0xD50323BF:
                        continue;
                }

                if ((instruction & 0xFF000000) == 0xB4000000)
                {
                    // cbz xt, N：对象为空就去抛空引用。
                    if (nullPath is not null || compared is not null || registers[instruction & 0x1F] != Instance)
                    {
                        return null;
                    }

                    nullPath = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    continue;
                }

                if ((instruction & 0xFFC00000) == 0xF9400000)
                {
                    // ldr xt, [xn, #imm]：对象头第一格是 klass，两个 klass 里各取同一格。
                    var source = registers[(instruction >> 5) & 0x1F];
                    var offset = ((instruction >> 10) & 0xFFF) * 8;
                    registers[instruction & 0x1F] = source == Instance && offset == 0
                        ? InstanceKlass
                        : source is InstanceKlass or Klass && offset > 0 ? $"{source}@{offset}" : Opaque;
                    continue;
                }

                if ((instruction & 0xFFE0FC1F) == 0xEB00001F)
                {
                    // cmp xn, xm（subs xzr, xn, xm）：一边是对象的 klass 那一格，另一边是 klass 的同一格。
                    var left = registers[(instruction >> 5) & 0x1F];
                    var right = registers[(instruction >> 16) & 0x1F];
                    if (nullPath is null || compared is not null || SameSlotOfBothClasses(left, right) is not { } slot)
                    {
                        return null;
                    }

                    compared = slot;
                    continue;
                }

                if ((instruction & 0xFF00001F) == 0x54000001)
                {
                    // b.ne F：不等去抛无效转换，相等顺下去。
                    if (compared is null || failPath is not null)
                    {
                        return null;
                    }

                    failPath = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    continue;
                }

                if ((instruction & 0xFC000000) == 0x14000000 && failPath is not null && registers[0] == Instance)
                {
                    // b Object::Unbox：x0 还是对象。
                    var target = (ulong)((long)address + ((int)(instruction & 0x3FFFFFF) << 6 >> 4));
                    if (!Known.TryGetValue(target, out var unbox) || unbox.Operation != RuntimeOperation.Unbox
                        || !Throws(nullPath!.Value, "NullReferenceException") || !Throws(failPath.Value, "InvalidCastException"))
                    {
                        return null;
                    }

                    return new Classified(
                        new HelperIdentity(
                            RuntimeOperation.Unbox,
                            "UnBox",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Unbox),
                            ArgumentCount: 2,
                            ArgumentMap: [0, 1]),
                        "helper.outlined-unbox",
                        $"0x{entry:X}：cbz x0 → 抛空引用；obj->klass 与 klass 的 [{compared}] 不等 → 抛无效转换；否则尾跳 {unbox.DisplayName}");
                }

                return null;
            }

            return null;

            static string? SameSlotOfBothClasses(string left, string right) =>
                left.StartsWith(InstanceKlass + "@", StringComparison.Ordinal) && right == Klass + left[InstanceKlass.Length..] ? left[(InstanceKlass.Length + 1)..]
                : right.StartsWith(InstanceKlass + "@", StringComparison.Ordinal) && left == Klass + right[InstanceKlass.Length..] ? right[(InstanceKlass.Length + 1)..]
                : null;

            bool Throws(ulong path, string exception)
            {
                var thrown = HelperBodyTrace.Read(image, path, end);
                return thrown.Calls.Length > 0
                    && Known.TryGetValue(thrown.Calls[0].Target, out var thrower)
                    && thrower is { Operation: RuntimeOperation.Throw, ManagedType: { Namespace: "System", Name: var name } }
                    && name == exception;
            }
        }

        /// <summary>
        /// il2cpp 的 <c>ArrayElementTypeCheck(array, value)</c> 被 clang 描成了函数（colordots 那份构建，引用数组每次写元素前一次 <c>bl</c>）：
        /// <c>cbz x1, 返回</c>（值为空不查）；<c>IsInst(value, array-&gt;klass-&gt;element_class)</c>；<c>cbz x0, L</c>；返回。
        /// L 处第一个调用造的是 ArrayTypeMismatchException。认法：入口（可先存 x30 / 帧指针）跟踪 x0..x30 里装的是什么——
        /// 第 1 个实参、第 0 个实参指向的对象头（klass）、klass 里的一格；调已认出的 IsInst 时 x0 必须是第 1 个实参、x1 必须是
        /// 「klass 里的一格」，两条不失败的路都直接返回（不调别的、不写内存）。只看指令与已认出的 helper，不看是哪个版本。
        /// </summary>
        private Classified? ClassifyArrayStoreCheck(ulong entry)
        {
            const string Value = "value", Klass = "klass", Element = "element", Opaque = "?";
            var traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HELPER_SITES") == $"0x{entry:X}";
            var end = _functionEnds.TryGetValue(entry, out var functionEnd) ? functionEnd : entry + 0x80;
            var registers = new string[32];
            Array.Fill(registers, Opaque);
            registers[0] = "array";
            registers[1] = Value;
            ulong? skip = null;
            ulong? fail = null;
            var checkedInstance = false;
            for (var address = entry; address < end && fail is null; address += 4)
            {
                if (!image.TryReadUInt32(address, out var instruction))
                {
                    return Reject("1");
                }

                switch (instruction)
                {
                    // str x30, [sp, #-16]! / stp x29, x30, [sp, #-16]! / mov x29, sp / paciasp
                    case 0xF81F0FFE or 0xA9BF7BFD or 0x910003FD or 0xD503233F:
                        continue;
                }

                if ((instruction & 0xFF000000) == 0xB4000000)
                {
                    // cbz xt, label：先是「值为空就跳过」，查过 IsInst 之后是「结果为空就失败」。
                    var register = (int)(instruction & 0x1F);
                    var target = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    if (!checkedInstance && skip is null && registers[register] == Value)
                    {
                        skip = target;
                        continue;
                    }

                    if (checkedInstance && register == 0)
                    {
                        fail = target;
                        if (!ReturnsQuietly(address + 4))
                        {
                            return Reject("2");
                        }

                        continue;
                    }

                    return Reject("3");
                }

                if ((instruction & 0xFFC00000) == 0xF9400000)
                {
                    // ldr xt, [xn, #imm]：对象头第一格是 klass，klass 里再取一格。
                    var target = (int)(instruction & 0x1F);
                    var source = registers[(int)((instruction >> 5) & 0x1F)];
                    var offset = ((instruction >> 10) & 0xFFF) * 8;
                    registers[target] = source == "array" && offset == 0 ? Klass : source == Klass ? Element : Opaque;
                    continue;
                }

                if ((instruction & 0xFFE0FFE0) == 0xAA0003E0)
                {
                    // mov xd, xm
                    registers[instruction & 0x1F] = registers[(instruction >> 16) & 0x1F];
                    continue;
                }

                if ((instruction & 0xFC000000) == 0x94000000 && skip is not null && !checkedInstance)
                {
                    var target = (ulong)((long)address + ((int)(instruction & 0x3FFFFFF) << 6 >> 4));
                    if (!Known.TryGetValue(target, out var callee) || callee.Operation != RuntimeOperation.IsInst
                        || registers[0] != Value || registers[1] != Element)
                    {
                        return Reject("4");
                    }

                    checkedInstance = true;
                    Array.Fill(registers, Opaque, 0, 19);
                    continue;
                }

                return Reject("5");
            }

            if (fail is not { } failure || skip is not { } nullValue || !ReturnsQuietly(nullValue))
            {
                return Reject("6");
            }

            var thrown = HelperBodyTrace.Read(image, failure, _functionEnds.TryGetValue(entry, out var bound) ? bound : null);
            if (thrown.Calls.Length == 0
                || !Known.TryGetValue(thrown.Calls[0].Target, out var thrower)
                || thrower.Operation is not (RuntimeOperation.ExceptionNew or RuntimeOperation.Throw)
                || thrower.ManagedType is not { Namespace: "System", Name: "ArrayTypeMismatchException" })
            {
                return Reject("7");
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ArrayStoreCheck,
                    "ArrayElementTypeCheck",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ArrayStoreCheck),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.array-store-check",
                $"0x{entry:X}：cbz x1 → ret；IsInst(x1, [[x0] + k])，失败 {thrower.DisplayName}");

            Classified? Reject(string step)
            {
                if (traced)
                {
                    Console.Error.WriteLine($"[helper-check] 0x{entry:X} array-store-check 不认（第 {step} 处）");
                }

                return null;
            }

            // 从这里起直线走到 ret：不调别的、不写内存（恢复寄存器的读不算）。
            bool ReturnsQuietly(ulong from)
            {
                var path = HelperBodyTrace.Read(image, from, _functionEnds.TryGetValue(entry, out var limit) ? limit : null);
                return path.Returns && path.Calls.Length == 0 && !path.Opaque && !path.StoresThroughFirstArgument;
            }
        }

        /// <summary>
        /// clang <c>-moutline</c> 描出的数组带越界检查元素读取 helper（Unity 2020–6000 64 位 IL2CPP 通用）：
        /// <c>[可选保存 x30]; ldr wT, [x0, #0x18]; cmp w1, wT; b.hs fail; add xA, x0, x1, lsl/uxtw/sxtw #S; ldr {w0|x0|s0|d0}, [xA, #0x20]; [恢复 x30]; ret</c>，
        /// 失败路径抛出 <c>System.IndexOutOfRangeException</c>。
        /// </summary>
        private Classified? ClassifyArrayElementLoad(ulong entry)
        {
            const uint RetInstruction = 0xD65F03C0;
            var limit = _functionEnds.TryGetValue(entry, out var bound) ? bound : entry + 64;
            var maxEnd = Math.Min(limit, entry + 64);

            var pointerSize = (int)(options.RuntimeLayout?.PointerSize ?? image.PointerSize);
            var fallbackArrayLayout = Ir.ManagedArrayType.LayoutFor(pointerSize);
            var arrayMaxLength = options.RuntimeLayout?.Structures?.Find("Il2CppArray")?.Member("max_length")?.Offset
                ?? fallbackArrayLayout.LengthOffset;
            var arrayVector = options.RuntimeLayout?.Structures?.Find("Il2CppArraySize")?.Member("vector")?.Offset
                ?? options.RuntimeLayout?.Structures?.Find("Il2CppArray")?.Size
                ?? fallbackArrayLayout.VectorOffset;
            var lengthImm12W = arrayMaxLength >= 0 && (arrayMaxLength & 3) == 0 && arrayMaxLength < 0x4000
                ? (uint?)(arrayMaxLength >> 2)
                : null;
            var lengthImm12X = arrayMaxLength >= 0 && (arrayMaxLength & 7) == 0 && arrayMaxLength < 0x8000
                ? (uint?)(arrayMaxLength >> 3)
                : null;

            int lengthReg = -1;
            var compared = false;
            ulong? failTarget = null;
            int addrReg = -1;
            var loadedElement = false;
            var returned = false;

            for (var address = entry; address + 4 <= maxEnd; address += 4)
            {
                if (!image.TryReadUInt32(address, out var insn))
                {
                    return null;
                }

                // 序言 / 尾声栈操作（str x30, [sp, #-0x10]! / ldr x30, [sp], #0x10 / stp/ldp x29, x30 / mov x29, sp）。
                if (insn == 0xF81F0FFE || insn == 0xF84107FE
                    || (insn & 0xFFC07FFF) == 0xA9807BFD || (insn & 0xFFC07FFF) == 0xA8C07BFD
                    || insn == 0x910003FD)
                {
                    continue;
                }

                // 1) ldr wT/xT, [x0, #Il2CppArray::max_length]（允许 32/64 位加载）。
                if (lengthReg < 0
                    && ((insn >> 5) & 0x1F) == 0
                    && (((insn & 0xFFC00000) == 0xB9400000 && lengthImm12W is { } wImm && ((insn >> 10) & 0xFFF) == wImm)
                        || ((insn & 0xFFC00000) == 0xF9400000 && lengthImm12X is { } xImm && ((insn >> 10) & 0xFFF) == xImm)))
                {
                    lengthReg = (int)(insn & 0x1F);
                    continue;
                }

                // 2) cmp w1, wT / cmp x1, xT（subs wzr/xzr, w1/x1, wT/xT；或互换两操作数但仅接 b.hs/b.ls）。
                if (lengthReg >= 0 && !compared
                    && ((insn & 0x7FE0FC1F) == 0x6B00001F)
                    && ((insn >> 5) & 0x1F) == 1
                    && ((insn >> 16) & 0x1F) == (uint)lengthReg)
                {
                    compared = true;
                    continue;
                }

                // 3) b.hs fail（cond == 0b0010 = 2）。
                if (compared && failTarget is null && (insn & 0xFF00001F) == 0x54000002)
                {
                    var imm19 = ((int)(insn >> 5) << 13) >> 13;
                    failTarget = (ulong)((long)address + (long)imm19 * 4);
                    continue;
                }

                // 4) add xA, x0, x1, lsl #S（shifted register: 0x8B000000 + Rm=1 + imm6<=3）或 add xA, x0, w1, uxtw/sxtw #S（extended: 0x8B204000 / 0x8B20C000）。
                if (failTarget is not null && addrReg < 0
                    && ((insn >> 5) & 0x1F) == 0
                    && ((insn >> 16) & 0x1F) == 1
                    && ((insn & 0xFFE00000) == 0x8B000000 && (((insn >> 10) & 0x3F) <= 3)
                        || (insn & 0xFFE0E000) == 0x8B204000 && (((insn >> 10) & 0x7) <= 3)
                        || (insn & 0xFFE0E000) == 0x8B20C000 && (((insn >> 10) & 0x7) <= 3)))
                {
                    addrReg = (int)(insn & 0x1F);
                    continue;
                }

                // 5) ldr{b|h|sb|sh|sw|} {w0|x0|s0|d0}, [xA, #kIl2CppSizeOfArray]。
                if (addrReg >= 0 && !loadedElement
                    && ((insn >> 5) & 0x1F) == (uint)addrReg
                    && (insn & 0x1F) == 0
                    && IsArrayDataOffsetLoad(insn, arrayVector))
                {
                    loadedElement = true;
                    continue;
                }

                // 6) ret
                if (loadedElement && insn == RetInstruction)
                {
                    returned = true;
                    break;
                }

                return null;
            }

            if (!returned || failTarget is not { } failure)
            {
                return null;
            }

            var thrown = HelperBodyTrace.Read(image, failure, limit);
            var throwsOutOfRange = thrown.Calls.Any(call =>
                TryGetKnownCallee(call.Target, out var callee)
                && callee.Operation is RuntimeOperation.ExceptionNew or RuntimeOperation.Throw
                && callee.ManagedType is { Namespace: "System", Name: "IndexOutOfRangeException" });
            if (!throwsOutOfRange)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ArrayElementLoad,
                    "ArrayElementLoad",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ArrayElementLoad),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.array-element-load",
                $"0x{entry:X}：bounds-checked arr[idx]（[x0+#0x{arrayMaxLength:X}] 越界抛 IndexOutOfRangeException，取 [x0+x1<<S+#0x{arrayVector:X}]）");
        }

        private static bool IsArrayDataOffsetLoad(uint insn, long arrayVector)
        {
            if (arrayVector < 0)
            {
                return false;
            }

            var opc = insn & 0xFFC00000;
            var imm12 = (insn >> 10) & 0xFFF;
            return (opc is 0x39400000 or 0x39800000 or 0x39C00000 && arrayVector < 0x1000 && imm12 == (uint)arrayVector)
                || (opc is 0x79400000 or 0x79800000 or 0x79C00000 && (arrayVector & 1) == 0 && arrayVector < 0x2000 && imm12 == (uint)(arrayVector >> 1))
                || (opc is 0xB9400000 or 0xB9800000 or 0xBD400000 && (arrayVector & 3) == 0 && arrayVector < 0x4000 && imm12 == (uint)(arrayVector >> 2))
                || (opc is 0xF9400000 or 0xFD400000 && (arrayVector & 7) == 0 && arrayVector < 0x8000 && imm12 == (uint)(arrayVector >> 3));
        }

        // 只接受标准序言和两条连续的 PLT 调用。宽松轨迹可能跨过用户写入或读进相邻函数。
        private bool IsClangCallTerminate(ulong entry)
        {
            var end = _functionEnds.GetValueOrDefault(entry, ulong.MaxValue);
            var pc = entry;
            bool Read(uint instruction)
            {
                if (pc >= end || !image.TryReadUInt32(pc, out var word) || word != instruction)
                {
                    return false;
                }

                pc += 4;
                return true;
            }

            bool CallsImport(string name)
            {
                if (pc >= end || !image.TryReadUInt32(pc, out var word) || (word & 0xFC000000) != 0x94000000)
                {
                    return false;
                }

                var target = (ulong)((long)pc + ((int)(word & 0x3FFFFFF) << 6 >> 4));
                pc += 4;
                return TryGetPltSymbol(target, out var symbol) && symbol == name;
            }

            Read(0xD503245F); // bti c
            Read(0xD503233F); // paciasp
            if (!Read(0xF81F0FFE) && !(Read(0xA9BF7BFD) && Read(0x910003FD)))
            {
                return false;
            }

            return CallsImport("__cxa_begin_catch") && CallsImport("_ZSt9terminatev");
        }

        private Classified? Classify(HelperBodyTrace trace)
        {
            if (_plt.Count != 0 && IsClangCallTerminate(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.Terminate, "__clang_call_terminate", HelperEffect.NoReturn, ArgumentCount: 0),
                    "helper.terminate",
                    $"0x{trace.Entry:X}：__cxa_begin_catch 后 std::terminate");
            }

            // `dmb ish; ret`：il2cpp_codegen_memory_barrier()，volatile 字段访问两侧的全屏障。没有实参、没有结果，
            // 语句本身不对应任何源码。调用点常经 `b X` 蹦床到它（相同代码折叠），蹦床由下面的单跳规则继承。
            if (trace.IsBarrierOnly)
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.MemoryBarrier, "il2cpp_codegen_memory_barrier", HelperOperationMap.DefaultEffects(RuntimeOperation.MemoryBarrier), ArgumentCount: 0),
                    "helper.memory-barrier",
                    $"0x{trace.Entry:X}：体只有 dmb 与 ret");
            }

            // cleanup 落地点的收尾 `bl _Unwind_Resume(exc)`：继续向外层展开，不返回。体带分支，直线轨迹认不了，按常量串认。
            if (trace.Opaque && IsLibunwindResume(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.UnwindResume, "_Unwind_Resume", HelperOperationMap.DefaultEffects(RuntimeOperation.UnwindResume), ArgumentCount: 1, ArgumentMap: [0]),
                    "helper.unwind-resume",
                    $"0x{trace.Entry:X}：体里引用常量串 \"_Unwind_Resume\"（libunwind 的 _LIBUNWIND_ABORT）");
            }

            if ((_atomics ??= new Arm64AtomicSummary(image, _functionEnds, _gcMarks)).Analyze(trace.Entry) is { } atomic)
            {
                var atomicOp = atomic.Operation;
                var arguments = atomic.Arguments;
                var name = atomicOp == RuntimeOperation.CompareExchange
                    ? "il2cpp_codegen_atomic_compare_exchange_pointer"
                    : "Interlocked::ExchangePointer";
                return new Classified(
                    new HelperIdentity(
                        atomicOp,
                        name,
                        HelperOperationMap.DefaultEffects(atomicOp),
                        ArgumentCount: arguments.Max() + 1,
                        ArgumentMap: arguments) { AtomicWidth = atomic.Width, MarksReference = atomic.MarksReference },
                    atomicOp == RuntimeOperation.CompareExchange ? "helper.atomic-cmpxchg" : "helper.atomic-xchg",
                    $"0x{trace.Entry:X}：ARM64 原子读改写 [x{atomic.Location}]，{atomic.Width} 字节，返回旧值"
                    + (atomic.MarksReference ? "，对同址执行 GC 写屏障" : ""));
            }

            // `il2cpp_codegen_get_executing_assembly(const RuntimeMethod* method)`（Unity 2020–6000）：
            // 精确 3 次偏移链解引用 `method->klass (+0x18/+0x20) -> image (+0x0) -> assembly (+0x10)` 装入 x0 后尾调 GetAssemblyObject。
            if (TryGetExecutingAssemblyBody(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.GetExecutingAssembly,
                        "il2cpp_codegen_get_executing_assembly",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.GetExecutingAssembly),
                        ArgumentCount: 1,
                        ArgumentMap: [0]),
                    "helper.get-executing-assembly",
                    $"0x{trace.Entry:X}：method->klass->image->assembly 尾调 GetAssemblyObject");
            }

            if (TryGetThreadStaticDataBody(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.ThreadStaticData,
                        "il2cpp_codegen_get_thread_static_data",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.ThreadStaticData),
                        ArgumentCount: 1,
                        ArgumentMap: [0]),
                    "helper.thread-static-data",
                    $"0x{trace.Entry:X}：klass->thread_static_fields_offset 转调 Thread::GetThreadStaticData");
            }

            if (trace.Calls.Length == 0)
            {
                if (TryObjectUnboxLeafBody(trace.Entry, out var objectHeaderBytes))
                {
                    return new Classified(
                        new HelperIdentity(
                            RuntimeOperation.Unbox,
                            "Object::Unbox",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Unbox),
                            ArgumentCount: 1,
                            ArgumentMap: [0]),
                        "helper.object-unbox-leaf",
                        $"0x{trace.Entry:X}：add x0, x0, #0x{objectHeaderBytes:X}; ret（跳过 Il2CppObject 头返回拆箱载荷地址）");
                }

                return null;
            }

            // `__cxa_allocate_exception; str ex, [x0]; __cxa_throw`：把托管异常裹进 C++ 异常抛出去（Exception::Raise 的内核），
            // 托管异常对象是第 0 个实参。
            if (trace.Calls.Length >= 2
                && IsCxaAllocateException(trace.Calls[0].Target)
                && IsCxaThrow(trace.Calls[^1].Target)
                && trace.StoresThroughFirstArgument)
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.Throw, "Exception::RaiseInternal", HelperOperationMap.DefaultEffects(RuntimeOperation.Throw), ArgumentCount: 1, ArgumentMap: [0]),
                    "helper.cxa-throw",
                    $"0x{trace.Entry:X}：__cxa_allocate_exception 后 __cxa_throw");
            }

            // 蹦床 / 单调用包装：`b X`、`str x30; bl X; ldr x30; ret`。
            if (trace.Calls.Length == 1 && (trace.TailTarget is not null || trace.Returns))
            {
                var site = trace.Calls[0];
                // 通用包装推断不能证明返回的是旧值，也不检查额外写入。
                return TryGetKnownCallee(site.Target, out var target)
                    && target.Operation is not (RuntimeOperation.CompareExchange or RuntimeOperation.Exchange)
                    ? Forward(trace, site, target) : null;
            }

            var last = trace.Calls[^1];
            if (!TryGetKnownCallee(last.Target, out var terminal))
            {
                return null;
            }

            // 先 GetCorlib 再尾跳（或调用后返回）FromNameMsg：造异常的小函数。
            if ((trace.TailTarget is not null || trace.Returns) && terminal.Operation == RuntimeOperation.ExceptionNew)
            {
                return Forward(trace, last, terminal);
            }

            if (!trace.EndsAfterCall && trace.TailTarget is null)
            {
                return null;
            }

            if (terminal.Operation == RuntimeOperation.Terminate)
            {
                return new Classified(terminal with { Name = $"{terminal.Name}+wrap" }, "helper.wrapper", $"0x{trace.Entry:X} 收尾于 {terminal.DisplayName}");
            }

            if (terminal.Operation != RuntimeOperation.Throw)
            {
                return null;
            }

            // 收尾于一个已经知道抛什么的抛出 helper：一样。
            if (terminal is { ManagedType: not null, ArgumentCount: 0 })
            {
                return new Classified(terminal with { Name = $"{terminal.Name}+wrap" }, "helper.wrapper", $"0x{trace.Entry:X} 收尾于 {terminal.DisplayName}");
            }

            // 前面造了异常（类型已知）→ `throw new T()`。
            var constructed = trace.Calls
                .Take(trace.Calls.Length - 1)
                .Select(call => TryGetKnownCallee(call.Target, out var callee) ? callee : null)
                .LastOrDefault(callee => callee is { Operation: RuntimeOperation.ExceptionNew, ManagedType: not null });
            if (constructed?.ManagedType is { } exceptionType)
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.Throw,
                        $"raise_{exceptionType.Name}",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.Throw),
                        ArgumentCount: 0,
                        ManagedType: exceptionType,
                        Message: constructed.Message),
                    "helper.throw-new",
                    $"0x{trace.Entry:X}：造 {exceptionType.FullName} 后 Raise");
            }

            // Raise 的异常对象来自本函数的某个实参 → `throw ex`。
            var exceptionRegister = terminal.ArgumentMap.IsDefaultOrEmpty || terminal.ArgumentMap[0] < 0 ? 0 : terminal.ArgumentMap[0];
            if (exceptionRegister < last.Arguments.Length
                && last.Arguments[exceptionRegister] is HelperBodyTrace.Source.Argument { Index: var original })
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.Throw,
                        "raise_exception",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.Throw),
                        ArgumentCount: 1,
                        ArgumentMap: [original]),
                    "helper.throw-arg",
                    $"0x{trace.Entry:X}：把第 {original} 个实参交给 Raise");
            }

            return null;
        }

        /// <summary>蹦床 / 包装继承目标的操作，实参映射按搬运折算；目标是 FromNameMsg 时从常量串读出异常类型。</summary>
        private Classified Forward(HelperBodyTrace trace, HelperBodyTrace.CallSite site, HelperIdentity target)
        {
            var identity = target with
            {
                Name = $"{target.Name}+{(site.IsTail ? "b" : "bl")}",
                ArgumentMap = ComposeMapFromCallee(target, site)
            };

            // Exception::FromNameMsg(image, ns, name, msg)：ns / name 是常量串 → 具体异常类型；msg 是本函数实参就带上，
            // 是常量串就记下字面量。
            var targetMap = target.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(target.Operation)) : target.ArgumentMap;
            if (target.Operation == RuntimeOperation.ExceptionNew
                && target.ManagedType is null
                && ReadString(site, targetMap, 1, identifierOnly: true) is { } ns
                && ReadString(site, targetMap, 2, identifierOnly: true) is { } name)
            {
                var messageRegister = targetMap.Length > 3 ? targetMap[3] : 3;
                var messageSource = messageRegister >= 0 && messageRegister < site.Arguments.Length ? site.Arguments[messageRegister] : null;
                identity = identity with
                {
                    Name = $"get_{name}",
                    ManagedType = new TypeKey(CoreLibAssemblyName(), ns, name),
                    ArgumentMap = messageSource is HelperBodyTrace.Source.Argument { Index: var messageIndex } ? [messageIndex] : [],
                    ArgumentCount = messageSource is HelperBodyTrace.Source.Argument ? 1 : 0,
                    Message = messageSource is HelperBodyTrace.Source.Address { Value: var literal }
                        && image.TryReadCString(literal, out var text, 1024)
                        && !string.IsNullOrEmpty(text)
                        ? text
                        : null
                };
                return new Classified(identity, "helper.exception-new", $"0x{trace.Entry:X}：FromNameMsg(\"{ns}\", \"{name}\")");
            }

            // 已经知道类型的造异常 helper 再包一层，消息由这一层写死（`b get_OverflowException` 前 adrp/add 常量串）。
            if (target.Operation == RuntimeOperation.ExceptionNew
                && target.ManagedType is not null
                && target.Message is null
                && identity.ArgumentMap.All(idx => idx < 0)
                && !target.ArgumentMap.IsDefaultOrEmpty
                && target.ArgumentMap[0] >= 0
                && target.ArgumentMap[0] < site.Arguments.Length
                && site.Arguments[target.ArgumentMap[0]] is HelperBodyTrace.Source.Address { Value: var messageAddress }
                && image.TryReadCString(messageAddress, out var fixedMessage, 1024))
            {
                identity = identity with
                {
                    ArgumentMap = [],
                    ArgumentCount = 0,
                    Message = string.IsNullOrEmpty(fixedMessage) ? null : fixedMessage
                };
            }

            return new Classified(identity, "helper.wrapper", $"0x{trace.Entry:X} → 0x{site.Target:X} {target.DisplayName}");
        }

        /// <summary>被调方规范实参 k 在它第 j 个寄存器里；本函数调用时该寄存器装的是本函数第 i 个实参 → k 来自 i。</summary>
        private static ImmutableArray<int> ComposeMapFromCallee(HelperIdentity callee, HelperBodyTrace.CallSite site)
        {
            var calleeMap = callee.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(callee.Operation)) : callee.ArgumentMap;
            var map = ImmutableArray.CreateBuilder<int>(calleeMap.Length);
            foreach (var register in calleeMap)
            {
                map.Add(register >= 0 && register < site.Arguments.Length
                    && site.Arguments[register] is HelperBodyTrace.Source.Argument { Index: var original }
                    ? original
                    : -1);
            }

            return map.ToImmutable();
        }

        private string? ReadString(HelperBodyTrace.CallSite site, ImmutableArray<int> targetMap, int parameter, bool identifierOnly)
        {
            var register = parameter < targetMap.Length && targetMap[parameter] >= 0 ? targetMap[parameter] : parameter;
            if (register >= site.Arguments.Length || site.Arguments[register] is not HelperBodyTrace.Source.Address { Value: var address })
            {
                return null;
            }

            return image.TryReadCString(address, out var text, 256) && !string.IsNullOrEmpty(text)
                && (!identifierOnly || text.All(character => char.IsLetterOrDigit(character) || character is '.' or '_' or '`'))
                ? text
                : null;
        }
    }

    private static ImmutableArray<int> IdentityMap(int arity) =>
        Enumerable.Range(0, arity).ToImmutableArray();

    /// <summary>各操作的规范实参个数。</summary>
    internal static int CanonicalArity(RuntimeOperation operation) => operation switch
    {
        RuntimeOperation.ObjectNew => 1,
        RuntimeOperation.ArrayNew => 2,
        RuntimeOperation.ClassInit => 1,
        RuntimeOperation.TypeInit => 1,
        RuntimeOperation.MetadataInit => 1,
        RuntimeOperation.Box => 2,
        RuntimeOperation.Unbox => 1,
        RuntimeOperation.IsInst => 2,
        RuntimeOperation.CastClass => 2,
        RuntimeOperation.WriteBarrier => 2,
        RuntimeOperation.Throw => 1,
        RuntimeOperation.ExceptionNew => 4,
        RuntimeOperation.IsAssignableFrom => 2,
        RuntimeOperation.CompareExchange => 3,
        RuntimeOperation.Exchange => 2,
        RuntimeOperation.UnwindResume => 1,
        RuntimeOperation.FloatAggregateMultiply => 2,
        RuntimeOperation.NullCheck => 1,
        RuntimeOperation.ArrayStoreCheck => 2,
        RuntimeOperation.GetExecutingAssembly => 1,
        RuntimeOperation.ThreadStaticData => 1,
        RuntimeOperation.GenericVirtualMethodLookup => 2,
        RuntimeOperation.DelegateBeginInvoke => 4,
        RuntimeOperation.DelegateEndInvoke => 2,
        _ => 0
    };
}
