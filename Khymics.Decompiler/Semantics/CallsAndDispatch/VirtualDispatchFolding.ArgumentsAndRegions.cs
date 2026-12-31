using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{

    private ImmutableArray<SemanticExpression>? TryExtractByRegisters(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IAbiLayoutClassifier? abi,
        bool hasThis = true,
        bool hasRuntimeMethod = true,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        bool emitStackPlaceholders = false,
        bool isTailCall = false)
    {
        if (s_traceAbiBound && (abi is null || call.ArgumentRegisters.IsDefaultOrEmpty || call.ArgumentRegisters.Length != call.Arguments.Length))
        {
            return AbiGiveUp(info, $"abi={(abi is null ? "无" : "有")} 寄存器标注={(call.ArgumentRegisters.IsDefault ? "无" : call.ArgumentRegisters.Length.ToString())} 实参={call.Arguments.Length}");
        }

        if (abi is null
            || call.ArgumentRegisters.IsDefaultOrEmpty
            || call.ArgumentRegisters.Length != call.Arguments.Length
            || info.ParameterTypes.IsDefault
            || info.ParameterTypes.Length != info.ParameterCount
            || info.ParameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }))
        {
            return null;
        }

        var byRegister = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            byRegister.TryAdd(call.ArgumentRegisters[index], call.Arguments[index]);
        }

        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            for (var index = 0; index < call.FloatRegisters.Length; index++)
            {
                if (!SemanticExpression.Unknown.IsFloatRegisterHole(call.FloatRegisters[index]))
                {
                    byRegister.TryAdd($"v{index}", call.FloatRegisters[index]);
                }
            }
        }

        Disassembly.Aapcs64CallLayout layout;
        try
        {
            layout = Disassembly.Aapcs64Abi.Instance.Classify(
                new Disassembly.Aapcs64MethodSignature(
                    Disassembly.Aapcs64Type.Void,
                    info.ParameterTypes.Select((type, index) => new Disassembly.Aapcs64Parameter($"p{index}", ParameterAbiType(type, abi))),
                    hasThis: hasThis,
                    hasRuntimeMethod: hasRuntimeMethod));
        }
        catch (ArgumentException)
        {
            return null;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(info.ParameterCount);
        var user = 0;
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind != Disassembly.Aapcs64HiddenArgumentKind.None)
            {
                continue;
            }

            var declared = info.ParameterTypes[user++];
            var location = parameter.Location;
            if (location.Kind is Disassembly.Aapcs64LocationKind.Stack or Disassembly.Aapcs64LocationKind.IndirectStack
                && location.StackOffset is { } stackOffset)
            {
                var slotSize = location.Kind == Disassembly.Aapcs64LocationKind.IndirectStack ? 8 : location.Size;
                var stacked = StackArgument(declared, stackOffset, slotSize, abi, call.Evidence);
                if (stacked is null)
                {
                    if (!emitStackPlaceholders)
                    {
                        return AbiGiveUp(
                            info,
                            $"形参 {user - 1} 在栈上 +{stackOffset}，调用前没找到写进出参区的值"
                            + $"（出参区：{(t_stackArguments is { } seen ? string.Join(",", seen.Keys.Order()) : "无")}；{t_stackTrace}）",
                            "stack");
                    }

                    stacked = StackArgumentBinding.Placeholder(stackOffset, slotSize, declared, call.Evidence, tailCall: isTailCall);
                }

                builder.Add(stacked);
                continue;
            }

            if (location.Kind is not (Disassembly.Aapcs64LocationKind.GeneralRegisters
                    or Disassembly.Aapcs64LocationKind.VectorRegisters
                    or Disassembly.Aapcs64LocationKind.IndirectGeneralRegister)
                || location.Registers.IsDefaultOrEmpty)
            {
                return AbiGiveUp(info, $"形参 {user - 1} 在 {location.Kind}", "location");
            }

            var values = new List<SemanticExpression>(location.Registers.Length);
            foreach (var register in location.Registers)
            {
                if (!byRegister.TryGetValue(register, out var value))
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 {register} 不在实参里（有 {string.Join(",", call.ArgumentRegisters)}）", "missing");
                }

                // VirtualInvokeData.method（与 methodPtr 成对取出的隐藏 MethodInfo*）绝不能充当用户形参：
                // 常见于 SSA φ 合并污染了接收者类型后，零参虚调用撞上错类同槽号的单参方法（如 DescriptionAttribute.get_Description 撞上 Enum.ToBoolean(IFormatProvider)）。
                if (assignments is not null
                    && call.Arguments.Length >= 2
                    && IsHiddenMethodInfo(value, call.Arguments[^1], assignments))
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 {register} 实为隐藏 MethodInfo*，与目标方法形参个数冲突", "hidden-methodinfo");
                }

                values.Add(value);
            }

            if (values.Count == 1)
            {
                builder.Add(values[0]);
                continue;
            }

            // 已经是这颗值类型（前面的趟收好了）：第一格就是整颗。单赋值或多处赋值中装的只是一条标量 lane 的 v 寄存器不是
            // （AnimatorDriver 的 fcsel s8 标成 Vector3、NameplateController 一臂装 1f）：当整颗收会把 v(k+1).. 两条 lane 整条丢掉。
            if (declared is TypeConstraint.ManagedValue { Type: var valueType }
                && values[0].Type is TypeConstraint.ManagedValue { Type: var carried }
                && TypeKey.SameDefinition(carried, valueType)
                && !(location.Kind == Disassembly.Aapcs64LocationKind.VectorRegisters
                    && (assignments is not null
                        ? IsSingleLaneRegister(values[0], assignments)
                        : HoldsOnlyALaneSomewhere(values[0]))))
            {
                builder.Add(values[0]);
                continue;
            }

            // 两格通用寄存器正好是同一颗 T 值的第 0、1 个 8 字节（`ldp x1, x2, [V]` 读出来、前面的趟把两格分别收成
            // `compound_part(V, 0)` / 偏移 8 的字段读，或同一托管基址上连续两个偏移 [off, off+8) 对应 T 型字段）：实参就是 V。
            // 传入 assignments 看穿局部定义，使按寄存器读入的两个局部也能认出整颗值类型字段。
            if (values.Count == 2
                && location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters
                && declared is TypeConstraint.ManagedValue { Type: var pairType }
                && t_instanceFields is { } pairFields
                && (assignments is not null
                    ? RegisterValueConstructionFolding.WholeOfLanePair(values[0], values[1], pairType, pairFields, t_contextType ?? info.Method.DeclaringType, assignments)
                    : RegisterValueConstructionFolding.WholeOfLanePair(values[0], values[1], pairType, pairFields, t_contextType ?? info.Method.DeclaringType)) is { } whole)
            {
                builder.Add(whole);
                continue;
            }

            if (location.Kind == Disassembly.Aapcs64LocationKind.VectorRegisters)
            {
                // 这几格正是前面一次调用原样留在 v0..v(n-1) 里的返回值（AAPCS64：HFA 的第 k 个元素在 v_k 返回、也在 v_k 传入）：
                // 实参就是那颗返回值——前提是那次调用解出来返回的正是这个类型。还没解出时这一趟不绑，后面的派发趟再来。
                if (location.Registers[0] == "v0" && ReturnedInPlace(values) is { } returned)
                {
                    if (declared is TypeConstraint.ManagedValue { Type: var wanted }
                        && t_registerDefinitions?.TryGetValue(returned.Id, out var producers) == true
                        && producers is [SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var produced } }]
                        && TypeKey.SameDefinition(produced, wanted))
                    {
                        builder.Add(returned with { Type = declared });
                        continue;
                    }

                    return AbiGiveUp(info, $"形参 {user - 1} 是调用 #{returned.Id} 留在 v0.. 里的返回值，那次调用还没解出返回 {SemanticDump.Type(declared)}", "producer");
                }

                if (HfaValuePacking.TryPackRegisterLanes([.. values], declared, abi, call.Evidence, zeroIsValue: true) is not { } hfa)
                {
                    return AbiGiveUp(info, $"形参 {user - 1} 的 HFA 拼不出：{string.Join(" | ", values.Select(SemanticDump.Expression))}", "hfa");
                }

                builder.Add(hfa);
                continue;
            }

            if (values.Count == 2 && declared is TypeConstraint.ManagedValue managed)
            {
                if (t_instanceFields is { } fields
                    && IntegerAggregateArgumentPacking.TryPack(managed, location.Size, values[0], values[1], fields, call.Evidence) is { } packed)
                {
                    builder.Add(packed);
                    continue;
                }

                if (location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters)
                {
                    var laneIndexType = new TypeConstraint.Integer(32, Signedness.Signed, call.Evidence);
                    var seed = new SemanticExpression.RuntimeIntrinsic("Default", [], managed, call.Evidence);
                    var withLow = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [seed, new SemanticExpression.Constant(0L, laneIndexType, call.Evidence), values[0]],
                        managed,
                        call.Evidence);
                    var withBoth = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [withLow, new SemanticExpression.Constant(1L, laneIndexType, call.Evidence), values[1]],
                        managed,
                        call.Evidence);
                    builder.Add(withBoth);
                    continue;
                }
            }

            return AbiGiveUp(info, $"形参 {user - 1} 的两格拼不出：{string.Join(" | ", values.Select(SemanticDump.Expression))}", "pair");
        }

        if (builder.Count != info.ParameterCount)
        {
            return AbiGiveUp(info, $"只绑到 {builder.Count}/{info.ParameterCount} 个形参", "count");
        }

        if (s_traceAbiBound)
        {
            Console.Error.WriteLine(
                $"[abibind] {info.Method.DeclaringType.FullName}::{info.Name}({string.Join(", ", info.ParameterTypes.Select(SemanticDump.Type))}) 按寄存器："
                + string.Join(" | ", builder.Select(SemanticDump.Expression)));
        }

        return builder.MoveToImmutable();
    }

    /// <summary>
    /// 几格 v 寄存器的现场值是同一次调用的返回值原样留下的：第一格是那次调用的结果局部（v0），其余各格是降层记下的
    /// 「它的第 k 个元素」（<see cref="LateHfaReturnElementFolding.Marker"/>），k 正是格号。给出那颗结果局部。
    /// </summary>
    private SemanticExpression.Local? ReturnedInPlace(IReadOnlyList<SemanticExpression> lanes)
    {
        if (lanes.Count < 2 || lanes[0] is not SemanticExpression.Local result)
        {
            return null;
        }

        for (var index = 1; index < lanes.Count; index++)
        {
            if (lanes[index] is not SemanticExpression.Unknown { Reason: var reason }
                || LateHfaReturnElementFolding.ProducerElement(reason) != (result.Id, index))
            {
                return null;
            }
        }

        return result;
    }

    /// <summary>正在绑定的那次间接调用旁路上记着的 v0、v1… 现场值（RuntimeIntrinsic.FloatRegisters）。</summary>
    private ImmutableArray<SemanticExpression> t_floatRegisters;

    private ImmutableArray<SemanticExpression>? TryExtractByInvokeData(
        ImmutableArray<SemanticExpression> arguments,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras)
    {
        if (arguments.Length < 2)
        {
            return null;
        }

        var methodPtr = arguments[^1];
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = 1; index < arguments.Length - 1; index++)
        {
            var argument = arguments[index];
            if (IsHiddenMethodInfo(argument, methodPtr, assignments)
                || IsMatchingMethodInfoUsage(argument, info, assignments))
            {
                continue;
            }

            if (IsMetadataUsage(argument))
            {
                return null;
            }

            builder.Add(argument);
        }

        var remaining = builder.ToImmutable();
        // AAPCS64 没用到的寄存器会把现场值带进 blr。签名说零参时那些都是残渣；
        // 多出来的按声明类型把 GPR / SIMD 对回去，对不上的丢掉。
        //
        // 形参表没读出来时 ParameterCount 也是 0。真正的用户实参（当前方法的
        // 形参、托管引用）还在 x1，不能当 SIMD 残渣丢掉——2022 的虚 setter
        // 经常是这个形状。float / 常量 0 仍按残渣收。
        if (info.ParameterCount == 0)
        {
            return KeepDeclaredUserArguments(remaining, assignments);
        }

        return BindPackedUserArguments(remaining, info, assignments, abi, extras);
    }

    /// <summary>
    /// AAPCS64：HFA 走连续 SIMD 寄存器；v0–v7 装不下时整颗进栈，
    /// blr 现场看不到那颗值，只剩同块里的 <c>store.compound(HFA, …, sp)</c>。
    /// 已经打包的 <c>ManagedValue</c> 按形参收，lane 残渣丢掉；小整数走 GPR
    /// （默认 <c>bool</c> 常被编成 0）。只靠 ABI 同构计数，不钉类型名。
    /// </summary>
    private ImmutableArray<SemanticExpression>? BindPackedUserArguments(
        ImmutableArray<SemanticExpression> remaining,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi,
        ImmutableArray<SemanticExpression> extras)
    {
        if (info.ParameterTypes.IsDefaultOrEmpty
            || info.ParameterTypes.Length != info.ParameterCount)
        {
            return remaining.Length == info.ParameterCount ? remaining : null;
        }

        var cleaned = DropPackedLanes(remaining, assignments);
        var withStores = AppendUnique(cleaned, extras);
        var evidence = remaining.Length > 0
            ? remaining[0].Evidence
            : withStores.Length > 0
                ? withStores[0].Evidence
                : EvidenceSet.Empty;

        if (abi is not null)
        {
            if (BindByAapcs64(cleaned, info, assignments, abi, extras, evidence) is { } abiBound)
            {
                return abiBound;
            }

            if (HfaValuePacking.TryPackArguments(
                    withStores, info.ParameterTypes, abi, evidence, argument => IsSingleLaneRegister(argument, assignments)) is { } packed)
            {
                return packed;
            }

            if (HfaValuePacking.TryPackArguments(
                    cleaned, info.ParameterTypes, abi, evidence, argument => IsSingleLaneRegister(argument, assignments)) is { } packedClean)
            {
                return packedClean;
            }
        }

        if (remaining.Length == info.ParameterCount)
        {
            return BindDeclaredArguments(remaining, info.ParameterTypes, assignments, abi) ?? remaining;
        }

        if (remaining.Length < info.ParameterCount)
        {
            return null;
        }

        return BindDeclaredArguments(remaining, info.ParameterTypes, assignments, abi);
    }

    private ImmutableArray<SemanticExpression> DropPackedLanes(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var packed = arguments
            .Where(argument => argument.Type is TypeConstraint.ManagedValue && !IsSingleLaneRegister(argument, assignments))
            .ToArray();
        if (packed.Length == 0)
        {
            return arguments;
        }

        return [.. arguments.Where(argument => !IsLaneOfPacked(argument, packed, assignments))];
    }

    private static bool IsLaneOfPacked(
        SemanticExpression argument,
        IReadOnlyList<SemanticExpression> packed,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var candidate in packed)
        {
            if (SameExpression(argument, candidate)
                || SameExpression(Unwrap(argument, assignments), Unwrap(candidate, assignments)))
            {
                return false;
            }
        }

        var current = Unwrap(argument, assignments);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.compound",
                    Arguments.Length: >= 1
                } part)
            {
                return false;
            }

            var parent = part.Arguments[0];
            var parentValue = Unwrap(parent, assignments);
            foreach (var candidate in packed)
            {
                var unpacked = Unwrap(candidate, assignments);
                if (SameExpression(parent, candidate)
                    || SameExpression(parentValue, candidate)
                    || SameExpression(parent, unpacked)
                    || SameExpression(parentValue, unpacked))
                {
                    return true;
                }
            }

            current = parentValue;
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> AppendUnique(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<SemanticExpression> extras)
    {
        if (extras.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.IsDefault
            ? ImmutableArray.CreateBuilder<SemanticExpression>()
            : arguments.ToBuilder();
        foreach (var extra in extras)
        {
            if (builder.Any(existing => SameExpression(existing, extra)))
            {
                continue;
            }

            builder.Add(extra);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// AAPCS64 实例调用：this 占 x0，用户 GPR 从 x1 起；HFA 占连续 v 寄存器，
    /// <c>NSRN + n &gt; 8</c> 时整颗进栈。实参列表是寄存器现场（GPR 默认值、SIMD
    /// lane、已打包的 HFA 混在一起），按形参的同构计数收，不按出现顺序硬绑。
    /// </summary>
    private ImmutableArray<SemanticExpression>? BindByAapcs64(
        ImmutableArray<SemanticExpression> remaining,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        ImmutableArray<SemanticExpression> extras,
        EvidenceSet evidence)
    {
        var used = new bool[remaining.Length];
        var extraUsed = extras.IsDefaultOrEmpty ? [] : new bool[extras.Length];
        var simd = 0;
        var gpr = 1; // x0 = this，用户 GPR 从 x1 (NGRN=1) 起
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(info.ParameterTypes.Length);
        foreach (var type in info.ParameterTypes)
        {
            var count = HfaValuePacking.HomogeneousCount(type, abi);
            if (count > 1)
            {
                if (simd + count > 8)
                {
                    // AAPCS64 C.3：HFA 放不下剩余 v 寄存器而溢出到栈时，必须将 NSRN 置满为 8，
                    // 后续任何标量浮点形参不得再回头使用剩余的 v6/v7！
                    simd = 8;
                    if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stacked)
                    {
                        return null;
                    }

                    builder.Add(stacked);
                    continue;
                }

                SemanticExpression? fitted = TakeNextPacked(remaining, used, type, assignments, abi)
                    ?? TryTakeFloatLanes(remaining, used, count, type, assignments, evidence)
                    ?? TakeUnusedPacked(remaining, used, type, assignments, abi)
                    ?? TakeUnusedExtra(extras, extraUsed, type, abi);
                if (fitted is null)
                {
                    return null;
                }

                builder.Add(fitted);
                simd += count;
                continue;
            }

            if (IsFloatParameter(type))
            {
                if (simd >= 8)
                {
                    if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedFloat)
                    {
                        return null;
                    }

                    builder.Add(CoerceFloat(stackedFloat, type));
                    continue;
                }

                // 实参表里没有可用的 SIMD lane 时，按 NSRN 取调用现场 v[NSRN] 里的值（上一次调用的浮点返回原样留在那里）。
                if ((TakeNextSimdLane(remaining, used, assignments)
                        ?? (!t_floatRegisters.IsDefault && simd < t_floatRegisters.Length && !SemanticExpression.Unknown.IsFloatRegisterHole(t_floatRegisters[simd]) ? t_floatRegisters[simd] : null)) is not { } scalar)
                {
                    return null;
                }

                builder.Add(CoerceFloat(scalar, type));
                simd++;
                continue;
            }

            // 9–16 字节非 HFA 结构体：若剩余 GPR 不足 2 格（gpr + 2 > 8，即 NGRN==7），AAPCS64 C.13 溢出到栈并置 NGRN=8。
            var isTwoReg = type is TypeConstraint.ManagedValue twoRegCheck
                && abi.TryClassifyValueTypeReturn(type) is { } aggCheck
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggCheck);
            if (isTwoReg && gpr + 2 > 8)
            {
                gpr = 8;
                if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedTwoReg)
                {
                    return null;
                }

                builder.Add(stackedTwoReg);
                continue;
            }

            if (gpr >= 8)
            {
                if (TakeUnusedExtra(extras, extraUsed, type, abi) is not { } stackedGpr)
                {
                    return null;
                }

                builder.Add(stackedGpr);
                continue;
            }

            if (TakeNextGeneral(remaining, used, assignments, abi) is not { } general)
            {
                return null;
            }

            // 9–16 字节、不是 HFA 的值类型：AAPCS64 连续占两个 GPR（DataScreenInfo{string, string}）。
            // 第一格已经是打包好的同一个值类型就是整颗；否则再取一格，按字段布局拼回去。
            if (type is TypeConstraint.ManagedValue twoRegister
                && abi.TryClassifyValueTypeReturn(type) is { } aggregate
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggregate))
            {
                gpr += 2;
                if (general.Type is TypeConstraint.ManagedValue { Type: var carried }
                    && TypeKey.SameDefinition(carried, twoRegister.Type))
                {
                    builder.Add(general);
                    continue;
                }

                if (TakeNextGeneral(remaining, used, assignments, abi) is not { } high
                    || t_instanceFields is not { } fields)
                {
                    return null;
                }

                var packedValue = RegisterValueConstructionFolding.WholeOfLanePair(
                        general, high, twoRegister.Type, fields, t_contextType ?? info.Method.DeclaringType, assignments)
                    ?? IntegerAggregateArgumentPacking.TryPack(twoRegister, aggregate.Size, general, high, fields, evidence);
                if (packedValue is null)
                {
                    var laneIndexType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                    var seed = new SemanticExpression.RuntimeIntrinsic("Default", [], twoRegister, evidence);
                    var withLow = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [seed, new SemanticExpression.Constant(0L, laneIndexType, evidence), general],
                        twoRegister,
                        evidence);
                    packedValue = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [withLow, new SemanticExpression.Constant(1L, laneIndexType, evidence), high],
                        twoRegister,
                        evidence);
                }

                builder.Add(packedValue);
                continue;
            }

            gpr++;
            builder.Add(general);
        }

        for (var index = 0; index < remaining.Length; index++)
        {
            // 浮点值只经 v 寄存器传（非变参）：签名用到 v[NSRN-1] 为止，之后 v[NSRN..7] 里的现场值被调方不读，不是实参。
            if (used[index]
                || HfaValuePacking.IsPlaceholderComponent(remaining[index])
                || remaining[index] is SemanticExpression.Unknown
                || IsSimdLane(remaining[index], assignments))
            {
                continue;
            }

            return null;
        }

        return builder.Count == info.ParameterTypes.Length
            ? builder.MoveToImmutable()
            : null;
    }

    private SemanticExpression? TakeNextPacked(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        var next = NextUnusedIndex(used);
        if (next < 0 || !IsPacked(arguments[next], type, assignments, abi))
        {
            return null;
        }

        used[next] = true;
        return arguments[next];
    }

    private SemanticExpression? TakeUnusedPacked(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index] || !IsPacked(arguments[index], type, assignments, abi))
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TryTakeFloatLanes(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        int count,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence)
    {
        var parts = new SemanticExpression[count];
        var chosen = new int[count];
        var found = 0;
        for (var index = 0; index < arguments.Length && found < count; index++)
        {
            if (used[index] || !IsSimdLane(arguments[index], assignments))
            {
                continue;
            }

            chosen[found] = index;
            parts[found] = arguments[index];
            found++;
        }

        if (found < count || HfaValuePacking.Create(type, parts, evidence) is not { } packed)
        {
            return null;
        }

        for (var index = 0; index < count; index++)
        {
            used[chosen[index]] = true;
        }

        return packed;
    }

    private static SemanticExpression? TakeNextSimdLane(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index] || !IsSimdLane(arguments[index], assignments))
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TakeNextGeneral(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index]
                || IsSimdLane(arguments[index], assignments)
                || HfaValuePacking.HomogeneousCount(arguments[index].Type, abi) > 1)
            {
                continue;
            }

            used[index] = true;
            return arguments[index];
        }

        return null;
    }

    private static SemanticExpression? TakeUnusedExtra(
        ImmutableArray<SemanticExpression> extras,
        bool[] used,
        TypeConstraint type,
        IAbiLayoutClassifier abi)
    {
        if (extras.IsDefaultOrEmpty)
        {
            return null;
        }

        for (var index = 0; index < extras.Length; index++)
        {
            if (used[index] || !HfaValuePacking.IsPackedValue(extras[index], type, abi))
            {
                continue;
            }

            used[index] = true;
            return extras[index];
        }

        return null;
    }

    private static int NextUnusedIndex(bool[] used)
    {
        for (var index = 0; index < used.Length; index++)
        {
            if (!used[index])
            {
                return index;
            }
        }

        return -1;
    }

    /// <summary>
    /// 降层按寄存器给名的 SIMD 寄存器（<c>vN</c>）。AAPCS64 的浮点实参和 HFA 的每个成员各占一个，
    /// 一个寄存器装不下多成员的 HFA（s0 只是 Color 的一条 lane）。
    /// </summary>
    internal static bool IsSimdRegister(SemanticExpression argument) =>
        argument is SemanticExpression.Local { PreferredName: ['v', _, ..] name } && name[1..].All(char.IsAsciiDigit);

    /// <summary>
    /// 调用处标成 HFA 的 SIMD 寄存器，定义却只是一条 lane（<c>ldp s0, s1</c> 读出的 s0）：它是那颗值的一个成员，
    /// 不是已经打包好的整颗。标注来自别处按签名的推断，以定义为准；定义查不到（多处赋值）时照旧信标注。
    /// </summary>
    private bool IsSingleLaneRegister(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        IsSingleLaneRegister(argument, assignments, t_registerDefinitions);

    /// <summary>
    /// 同上，寄存器局部的全部赋值由调用方给（<see cref="CollectRegisterDefinitions"/>）：按 MethodInfo 绑定的调用（MethodInfoCallFolding）
    /// 打包 HFA 实参时同样要问——sa Mirror 的 `WriteBlittable&lt;Vector3&gt;(v8)` 里 v8 是汇合的 s8，两臂各读 `m_net_angularVelocity.x`，
    /// 当整颗收就只剩 `FromPointer&lt;Vector3&gt;(x)`，v9 / v10 两条 lane 丢掉。
    /// </summary>
    internal static bool IsSingleLaneRegister(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>>? registers) =>
        IsSimdRegister(argument)
        && (Unwrap(argument, assignments) is var definition
                && !ReferenceEquals(definition, argument)
                && definition.Type is not TypeConstraint.ManagedValue
                && definition is not SemanticExpression.NewObject
            // 多处赋值的寄存器：有一处装的只是一条 lane（汇合前一臂是 GetFactionColor() 整颗、另一臂只给 s0 装了 1f），
            // 它就不是打包好的整颗；只信标注的话 v1..v3 那三条 lane 整个丢掉。
            || HoldsOnlyALaneSomewhere(argument, registers));

    private bool HoldsOnlyALaneSomewhere(SemanticExpression argument) =>
        HoldsOnlyALaneSomewhere(argument, t_registerDefinitions);

    private static bool HoldsOnlyALaneSomewhere(SemanticExpression argument, IReadOnlyDictionary<int, List<SemanticExpression>>? registers) =>
        IsSimdRegister(argument)
        && argument is SemanticExpression.Local { Id: var id }
        && registers?.TryGetValue(id, out var values) == true
        && values.Count > 1
        && values.Exists(value => value.Type is not TypeConstraint.ManagedValue && value is not SemanticExpression.NewObject);

    /// <summary>当前这趟派发折叠里 SIMD 寄存器局部的全部赋值（多处赋值时看每一处是不是整颗）。</summary>
    private Dictionary<int, List<SemanticExpression>>? t_registerDefinitions;

    internal static Dictionary<int, List<SemanticExpression>> CollectRegisterDefinitions(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && IsSimdRegister(target))
            {
                if (!definitions.TryGetValue(target.Id, out var values))
                {
                    definitions[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        return definitions;
    }

    private bool IsPacked(
        SemanticExpression argument,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi) =>
        HfaValuePacking.IsPackedValue(argument, type, abi) && !IsSingleLaneRegister(argument, assignments);

    private static bool IsSimdLane(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(argument, assignments);
        return IsSimdRegister(argument)
            || current.Type is TypeConstraint.Float
            || argument.Type is TypeConstraint.Float
            || current is SemanticExpression.Field { Type: TypeConstraint.Float }
            || current is SemanticExpression.Call { Type: TypeConstraint.Float }
            || (current is SemanticExpression.Binary binary
                && (binary.Type is TypeConstraint.Float
                    || binary.Operator is "+f" or "-f" or "*f" or "/f"));
    }

    private ImmutableArray<SemanticExpression> CollectFramePassedAggregates(
        SemanticMethod method,
        SemanticBlock? block,
        int beforeIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi)
    {
        // 这次调用的栈传实参表跟着同一个现场一起备好：每个绑定点都在绑实参之前问一次这里。
        t_stackArguments = block is null ? null : CollectOutgoingStackArguments(method, block, beforeIndex);
        if (block is null || abi is null)
        {
            return [];
        }

        // 同一个方法上反复问（每个调用点一次）：前驱表与块表按方法弱引用缓存，随方法自然回收。
        var entry = s_methodGraphCache.GetOrCreateValue(method);
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors;
        Dictionary<int, SemanticBlock> blocks;
        lock (entry.Gate)
        {
            if (entry.Blocks is null || entry.Predecessors is null || entry.BlocksCount != method.Blocks.Count)
            {
                entry.Predecessors = BuildPredecessors(method);
                entry.Blocks = method.Blocks.ToDictionary(item => item.Id);
                entry.BlocksCount = method.Blocks.Count;
            }

            predecessors = entry.Predecessors;
            blocks = entry.Blocks;
        }
        var found = ImmutableArray.CreateBuilder<SemanticExpression>();
        var seen = new HashSet<int>();
        var pending = new Queue<(SemanticBlock Block, int Before)>();
        pending.Enqueue((block, beforeIndex));
        while (pending.Count > 0)
        {
            var (current, before) = pending.Dequeue();
            if (!seen.Add(current.Id))
            {
                continue;
            }

            var limit = current.Id == block.Id
                ? Math.Min(before, current.Statements.Length)
                : current.Statements.Length;
            for (var index = limit - 1; index >= 0; index--)
            {
                if (TrySpilledHfaValue(current.Statements[index], assignments, abi) is { } value
                    && found.All(existing => !SameExpression(existing, value)))
                {
                    found.Add(value);
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming))
            {
                continue;
            }

            foreach (var id in incoming)
            {
                if (blocks.TryGetValue(id, out var previous))
                {
                    pending.Enqueue((previous, previous.Statements.Length));
                }
            }
        }

        return found.ToImmutable();
    }

    private static SemanticExpression? TrySpilledHfaValue(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        if (TryFrameAggregateStore(statement, assignments, abi) is { } stored)
        {
            return stored;
        }

        var produced = statement switch
        {
            SemanticStatement.Expression { Value: { } value } => value,
            _ => null
        };
        return produced is not null
            && produced is not SemanticExpression.RuntimeIntrinsic { Name: "store.compound" or "store.unknown" }
            && HfaValuePacking.HomogeneousCount(produced.Type, abi) > 1
                ? produced
                : null;
    }

    private static SemanticExpression? TryFrameAggregateStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        ImmutableArray<SemanticExpression> arguments = default;
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound" or "store.unknown",
                Arguments.Length: >= 2
            } store:
                arguments = store.Arguments;
                break;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments.Length: >= 2
                } expressed
            }:
                arguments = expressed.Arguments;
                break;
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments.Length: >= 2
                } assigned
            }:
                arguments = assigned.Arguments;
                break;
            default:
                return null;
        }

        var value = arguments[0];
        if (HfaValuePacking.HomogeneousCount(value.Type, abi) <= 1)
        {
            return null;
        }

        for (var index = 1; index < arguments.Length; index++)
        {
            if (IsFrameStoreAddress(arguments[index], assignments))
            {
                return value;
            }
        }

        return null;
    }

    private static bool IsFrameStoreAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(address, assignments);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local
                {
                    PreferredName: "sp" or "wsp" or "fp" or "x29"
                })
            {
                return true;
            }

            if (FramePointerAddressFolding.IsFrameAddress(current)
                || FramePointerAddressFolding.IsLostStackAllocation(current))
            {
                return true;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "-" } binary
                && binary.Right is SemanticExpression.Constant)
            {
                current = Unwrap(binary.Left, assignments);
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.add" or "arm64.sub" or "ptr.add" or "ptr.subtract",
                    Arguments.Length: >= 1
                } arithmetic)
            {
                current = Unwrap(arithmetic.Arguments[0], assignments);
                continue;
            }

            return false;
        }

        return false;
    }

    private static ImmutableArray<SemanticExpression> KeepDeclaredUserArguments(
        ImmutableArray<SemanticExpression> remaining,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        foreach (var argument in remaining)
        {
            if (IsDeclaredUserArgument(argument, assignments))
            {
                builder.Add(argument);
            }
        }

        return builder.ToImmutable();
    }

    private static bool IsDeclaredUserArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (IsFloatLike(argument, assignments))
        {
            return false;
        }

        var current = Unwrap(argument, assignments);
        if (current is SemanticExpression.Parameter { Index: >= 0 })
        {
            return true;
        }

        return current.Type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef;
    }

    private static ImmutableArray<SemanticExpression>? SliceTrailingHidden(
        ImmutableArray<SemanticExpression> arguments,
        int parameterCount)
    {
        var available = arguments.Length - 3;
        if (available != parameterCount || available < 0)
        {
            return null;
        }

        if (available == 0)
        {
            return ImmutableArray<SemanticExpression>.Empty;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(available);
        for (var index = 0; index < available; index++)
        {
            var argument = arguments[index + 1];
            if (IsMetadataUsage(argument))
            {
                return null;
            }

            builder.Add(argument);
        }

        return builder.MoveToImmutable();
    }

    private static ImmutableArray<SemanticExpression>? BindDeclaredArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> types,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi = null)
    {
        var general = new Queue<SemanticExpression>();
        var floating = new Queue<SemanticExpression>();
        foreach (var argument in arguments)
        {
            if (IsFloatLike(argument, assignments))
            {
                floating.Enqueue(argument);
            }
            else
            {
                general.Enqueue(argument);
            }
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(types.Length);
        foreach (var type in types)
        {
            if (IsFloatParameter(type))
            {
                if (floating.Count == 0)
                {
                    return null;
                }

                builder.Add(CoerceFloat(floating.Dequeue(), type));
                continue;
            }

            if (general.Count == 0)
            {
                return null;
            }

            // 9–16 字节、非 HFA 的值类型占两个通用寄存器（AAPCS64）：一格一参会让它只拿到低寄存器，后面的形参全错一位。
            // 这一格已经是打包好的那个值类型才收；否则这条按顺序的退路不成立（ABI 那条路没拼出来，就留着不收）。
            if (type is TypeConstraint.ManagedValue twoRegister
                && abi?.TryClassifyValueTypeReturn(type) is { } aggregate
                && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggregate)
                && !(general.Peek().Type is TypeConstraint.ManagedValue { Type: var carried } && TypeKey.SameDefinition(carried, twoRegister.Type)))
            {
                return null;
            }

            builder.Add(general.Dequeue());
        }

        return builder.Count == types.Length
            ? builder.MoveToImmutable()
            : null;
    }

    private static bool IsHiddenMethodInfo(
        SemanticExpression argument,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (IsVtableMethodInfoPair(argument, methodPtr, assignments))
        {
            return true;
        }

        var current = Unwrap(argument, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var index)
            || index != 1)
        {
            return false;
        }

        return SameInvokeData(part.Arguments[0], methodPtr, assignments);
    }

    private static bool SameInvokeData(
        SemanticExpression box,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var data = Unwrap(box, assignments);
        var pointer = Unwrap(methodPtr, assignments);
        if (SameExpression(data, pointer) || SameExpression(box, methodPtr))
        {
            return true;
        }

        if (pointer is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SemanticConstants.TryInt64(part.Arguments[1], out var index)
            && index == 0)
        {
            return SameExpression(data, Unwrap(part.Arguments[0], assignments))
                || SameExpression(box, part.Arguments[0]);
        }

        return pointer is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" }
            && (SameExpression(data, pointer) || SameExpression(box, pointer));
    }

    /// <summary>
    /// 类 vtable 上的 <c>VirtualInvokeData</c> 是相邻的 methodPtr / MethodInfo* 两槽
    /// （宽 16，method 在 +8）。有的 codegen 写成两次 <c>load.unknown(klass, off)</c>，
    /// 有的一次 <c>ldp</c> 再拆 <c>load.compound_part</c>。
    /// </summary>
    private static bool IsVtableMethodInfoPair(
        SemanticExpression methodInfo,
        SemanticExpression methodPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        // 直接 1 参/2 参同基址配对（例如 load.compound(p) 与 load.unknown(p, 8)，p 本身非 +const）：偏移差精确为 8。
        var unwrappedInfo = Unwrap(methodInfo, assignments);
        var unwrappedPtr = Unwrap(methodPtr, assignments);
        if (unwrappedInfo is SemanticExpression.RuntimeIntrinsic { Arguments: [var infoPtr, var infoOffExpr] } infoLoad
            && IsMemoryLoad(infoLoad.Name)
            && SemanticConstants.TryInt64(infoOffExpr, out var directInfoOff)
            && directInfoOff == 8
            && unwrappedPtr is SemanticExpression.RuntimeIntrinsic { Arguments: [var ptrBase] } ptrLoad
            && IsMemoryLoad(ptrLoad.Name)
            && (SameExpression(infoPtr, ptrBase) || SameExpression(Unwrap(infoPtr, assignments), Unwrap(ptrBase, assignments))))
        {
            return true;
        }

        if (!TryMemoryOffset(methodInfo, assignments, out var infoBasis, out var infoOffset)
            || !TryMemoryOffset(methodPtr, assignments, out var ptrBasis, out var ptrOffset)
            || Math.Abs(infoOffset - ptrOffset) != 8)
        {
            return false;
        }

        return SameExpression(Unwrap(infoBasis, assignments), Unwrap(ptrBasis, assignments))
            || SameExpression(infoBasis, ptrBasis);
    }

    private static bool IsFloatParameter(TypeConstraint type) =>
        type is TypeConstraint.Float
        || type is TypeConstraint.ManagedValue { Type.FullName: "System.Single" or "System.Double" };

    private static bool IsFloatLike(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(argument, assignments);
        if (IsFloatParameter(current.Type) || IsFloatParameter(argument.Type))
        {
            return true;
        }

        return current is SemanticExpression.Constant
            && SemanticConstants.TryInt64(current, out var bits)
            && bits >= 0
            && (ulong)bits <= uint.MaxValue
            && ConstantPoolFolding.TryNiceFloat((uint)bits) is not null;
    }

    private static SemanticExpression CoerceFloat(SemanticExpression argument, TypeConstraint type)
    {
        if (!SemanticConstants.TryInt64(argument, out var bits)
            || bits < 0
            || (ulong)bits > uint.MaxValue
            || ConstantPoolFolding.TryNiceFloat((uint)bits) is not { } decoded)
        {
            return argument;
        }

        return new SemanticExpression.Constant(
            decoded,
            type is TypeConstraint.Float ? type : new TypeConstraint.Float(32, argument.Evidence),
            argument.Evidence);
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 64; depth++)
        {
            if (current is SemanticExpression.Local local
                && seen.Add(local.Id)
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static bool SameExpression(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && a.IsStatic == b.IsStatic
                && SameMaybe(a.Receiver, b.Receiver),
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                string.Equals(a.Name, b.Name, StringComparison.Ordinal)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments, SameExpression).All(same => same),
            // 寄存器里那颗接收者后来被代成了它的定义（`kv.get_Value()`，纯取值器）：klass 那次读和 this 实参各是一份结点，
            // 记录相等按 ImmutableArray 的引用比对不上。纯取值器求两次是同一个值，结构相同就是同一个接收者
            // （AnyRPG PlayerController：完全共享的 `First<KeyValuePair<int, object>>()` 之后 `.Value` 上第 488 槽的虚调用，末尾那次派发才看得到类型）。
            (SemanticExpression.Call a, SemanticExpression.Call b) =>
                a.Equals(b)
                || (KnownPureCalls.IsPure(a) || KnownPureCalls.IsPureValueGetter(a) || InlinedAccessorPurity.IsPureLoad(a))
                && a.Method is { } leftMethod
                && b.Method is { } rightMethod
                && leftMethod.Equals(rightMethod)
                && SameMaybe(a.Receiver, b.Receiver)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments, SameExpression).All(same => same),
            _ => left.Equals(right)
        };

    private static bool SameMaybe(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (not null, not null) => SameExpression(left, right),
            _ => false
        };

    private static bool IsMatchingMethodInfoUsage(
        SemanticExpression argument,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(argument, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic { Name: var name }
            || !name.StartsWith("metadata.method:", StringComparison.Ordinal))
        {
            return false;
        }

        var descriptor = name["metadata.method:".Length..];
        var sep = descriptor.IndexOf("::", StringComparison.Ordinal);
        if (sep < 0)
        {
            return false;
        }

        var methodPart = descriptor[(sep + 2)..];
        var end = methodPart.IndexOfAny(['`', '[', '<', '(']);
        var methodName = end >= 0 ? methodPart[..end] : methodPart;
        return string.Equals(methodName, info.Method.Name, StringComparison.Ordinal);
    }

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));

    private static IReadOnlyList<SemanticBlock> ScopedBlocks(
        IReadOnlySet<int> region,
        int callBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var scoped = new List<SemanticBlock>(region.Count + 1);
        foreach (var id in region)
        {
            if (blocks.TryGetValue(id, out var block))
            {
                scoped.Add(block);
            }
        }

        if (blocks.TryGetValue(callBlockId, out var call))
        {
            scoped.Add(call);
        }

        return scoped;
    }

    /// <summary>
    /// 从 call 块沿前驱找最近的一次 <c>receiver-&gt;klass</c>。同一接收者上的后一次
    /// 接口调用必须用它自己那次 klass load，不能复用方法里更早的那一段。
    /// </summary>
    private static SemanticBlock? FindClosestKlassLoad(
        int callBlockId,
        int receiverId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        var seen = new HashSet<int> { callBlockId };
        var pending = new Queue<int>();
        EnqueuePredecessors(callBlockId, predecessors, seen, pending);
        while (pending.TryDequeue(out var id))
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (FindKlassLoadIndex(block, receiverId) is not null)
            {
                return block;
            }

            EnqueuePredecessors(id, predecessors, seen, pending);
        }

        return null;
    }

    private static void EnqueuePredecessors(
        int id,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        HashSet<int> seen,
        Queue<int> pending)
    {
        if (!predecessors.TryGetValue(id, out var preds))
        {
            return;
        }

        foreach (var pred in preds)
        {
            if (seen.Add(pred))
            {
                pending.Enqueue(pred);
            }
        }
    }

    /// <summary>
    /// 当 <c>klass = obj-&gt;klass</c> 被 LLVM GVN-PRE 提升到前置类型测试分支之前时，
    /// 从 call 块沿前驱找最近一次 <c>klass-&gt;interface_offsets_count</c> 读取块作为派发子图入口。
    /// </summary>
    private static (SemanticBlock Block, int StatementIndex)? FindClosestInterfaceCountLoad(
        int callBlockId,
        int receiverId,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var seen = new HashSet<int> { callBlockId };
        var pending = new Queue<int>();
        EnqueuePredecessors(callBlockId, predecessors, seen, pending);
        while (pending.TryDequeue(out var id))
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Value: var value }
                    && ContainsLayoutLoad(value, receiverId, 0, layout.InterfaceOffsetsCount, singleAssignments, 0))
                {
                    return (block, index);
                }
            }

            EnqueuePredecessors(id, predecessors, seen, pending);
        }

        return null;
    }

    private static HashSet<int>? CollectRegion(
        int entryBlockId,
        int callBlockId,
        int receiverId,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments) =>
        blocks.TryGetValue(entryBlockId, out var entryBlock)
        && FindKlassLoadIndex(entryBlock, receiverId) is { } entryLoadIndex
            ? CollectRegion(entryBlockId, entryLoadIndex, callBlockId, receiverId, receiver, blocks, singleAssignments, assignments)
            : null;

    /// <summary>
    /// 从派发入口块（klass load 或被提升后的 interface_offsets_count load）正向收集分发子图：除入口块的前缀外，
    /// 所有块只做 slot 计算、且出口不会逃出「区域 ∪ call 块」。期间只要出现对象状态写入（字段赋值 /
    /// store intrinsic）、返回、抛出或另一个 call.indirect，就说明这不是一段纯粹的
    /// slot 计算，返回 null（不折叠）。
    /// </summary>
    private static HashSet<int>? CollectRegion(
        int entryBlockId,
        int entryLoadIndex,
        int callBlockId,
        int receiverId,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        var region = new HashSet<int>();
        var receiverAliases = new HashSet<int> { receiverId };
        if (ReceiverKey(Unwrap(receiver, singleAssignments)) is { } resolvedKey)
        {
            receiverAliases.Add(resolvedKey);
        }

        var pending = new Stack<int>();
        pending.Push(entryBlockId);
        while (pending.TryPop(out var current))
        {
            if (current == callBlockId || !region.Add(current))
            {
                continue;
            }

            if (!blocks.TryGetValue(current, out var block)
                || !IsRegionBlock(block, current == entryBlockId, entryLoadIndex))
            {
                return null;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var assignedValue
                    }
                    && MatchesSiblingReceiver(assignedValue, receiver, receiverAliases, singleAssignments, assignments))
                {
                    receiverAliases.Add(target.Id);
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                // 快慢两条路径各自一份 call.indirect。另一条不是 slot 计算，
                // 但它是这次派发的兄弟出口，不是「区域被污染」；共享慢路径尾巴前会先拷实参，也要识别。
                if (successor == callBlockId
                    || HasIndirectCall(blocks, successor, receiver, receiverAliases, singleAssignments, assignments)
                    || IsSiblingSlowPathExit(blocks, successor, callBlockId, region, receiver, receiverAliases, singleAssignments, assignments))
                {
                    continue;
                }

                pending.Push(successor);
            }
        }

        return region.Count == 0 ? null : region;
    }

    private static bool IsSiblingSlowPathExit(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int startBlockId,
        int callBlockId,
        IReadOnlySet<int> region,
        SemanticExpression receiver,
        IReadOnlySet<int> receiverAliases,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        var aliases = new HashSet<int>(receiverAliases);
        var seen = new HashSet<int>();
        var pending = new Queue<(int Id, int Depth)>();
        var foundSiblingCall = false;
        pending.Enqueue((startBlockId, 0));
        while (pending.TryDequeue(out var item))
        {
            if (item.Id == callBlockId || region.Contains(item.Id))
            {
                // 可回到派发区域内部或通向本次 callBlock：属于接口查找循环/快路径本身，绝非兄弟慢路径出口。
                return false;
            }

            if (!seen.Add(item.Id) || !blocks.TryGetValue(item.Id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var assignedValue
                    }
                    && MatchesSiblingReceiver(assignedValue, receiver, aliases, singleAssignments, assignments))
                {
                    aliases.Add(target.Id);
                }
            }

            var blockHasSiblingCall = false;
            foreach (var statement in block.Statements)
            {
                if (FindNestedIndirectCall(statement) is { Arguments: { Length: > 0 } args }
                    && MatchesSiblingReceiver(args[0], receiver, aliases, singleAssignments, assignments))
                {
                    blockHasSiblingCall = true;
                    break;
                }

                if (NamedInterfaceCall(statement) is { Receiver: { } rec }
                    && MatchesSiblingReceiver(rec, receiver, aliases, singleAssignments, assignments))
                {
                    blockHasSiblingCall = true;
                    break;
                }
            }

            if (blockHasSiblingCall)
            {
                foundSiblingCall = true;
                continue;
            }

            if (item.Depth < 8 && IsPureSlotComputation(block))
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(block))
                {
                    if (successor == callBlockId || region.Contains(successor))
                    {
                        return false;
                    }

                    pending.Enqueue((successor, item.Depth + 1));
                }
            }
        }

        return foundSiblingCall;
    }

    private static bool MatchesSiblingReceiver(
        SemanticExpression candidate,
        SemanticExpression receiver,
        IReadOnlySet<int> aliases,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        if (ReceiverKey(candidate) is { } directKey && aliases.Contains(directKey))
        {
            return true;
        }

        var peeled = ReceiverObject(candidate, singleAssignments);
        if (ReceiverKey(peeled) is { } peeledKey && aliases.Contains(peeledKey))
        {
            return true;
        }

        if (SameResolved(peeled, receiver, singleAssignments, 0))
        {
            return true;
        }

        if (peeled is SemanticExpression.Local phiLocal
            && assignments.TryGetValue(phiLocal.Id, out var defs)
            && !defs.IsDefaultOrEmpty)
        {
            foreach (var def in defs)
            {
                if (ReceiverKey(def) is { } defKey && aliases.Contains(defKey))
                {
                    return true;
                }

                if (SameResolved(def, receiver, singleAssignments, 0))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool HasIndirectCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int blockId,
        SemanticExpression receiver,
        IReadOnlySet<int> receiverAliases,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments) =>
        blocks.TryGetValue(blockId, out var block)
        && block.Statements.Any(statement =>
            FindNestedIndirectCall(statement) is { Arguments: { Length: > 0 } arguments }
            && MatchesSiblingReceiver(arguments[0], receiver, receiverAliases, singleAssignments, assignments));

    private static bool IsRegionBlock(SemanticBlock block, bool isEntry, int entryLoadIndex)
    {
        if (!isEntry)
        {
            return IsPureSlotComputation(block);
        }

        return entryLoadIndex >= 0
            && entryLoadIndex < block.Statements.Length
            && IsPureSlotComputation(block, entryLoadIndex, allowUserCalls: true);
    }

    private static int? FindKlassLoadIndex(SemanticBlock block, int receiverId)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: { Length: > 0 } loadArguments
                    }
                })
            {
                continue;
            }

            if (ReceiverKey(loadArguments[0]) != receiverId)
            {
                continue;
            }

            // obj->klass：load.unknown(obj) 或 load.unknown(obj, 0)。
            if (loadArguments.Length == 1
                || SmallConstant(loadArguments[^1]) is 0)
            {
                return index;
            }
        }

        return null;
    }

    private static bool IsPureSlotComputation(
        SemanticBlock block,
        int start = 0,
        bool allowUserCalls = false)
    {
        // try 里的 resolve / blr 会挂 LSDA 落地点。异常边不是用户控制流，
        // 不能据此把这段 slot 计算打成「不纯」——2020–6000 的 foreach 都这样。
        for (var index = start; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" }
                    }:
                    return false;
                case SemanticStatement.Assign { Target: SemanticExpression.Local }:
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch:
                    break;
                case SemanticStatement.Expression { Value: var value }
                    when IsInterfaceResolveCall(value):
                    // 方法组折完之后，慢路径 helper 的返回值没人读，死局部会把它收成
                    // 一条表达式语句。仍是 slot 计算，不是用户副作用。
                    break;
                case SemanticStatement.Expression { Value: SemanticExpression.Call }:
                    // klass 读和 interfaceOffsets 循环之间，clang 常把同臂的用户调用
                    // （GetHiddenToolTransform 一类）排进来。入口块里留给前缀，不算污染。
                    if (allowUserCalls)
                    {
                        break;
                    }

                    return false;
                default:
                    // 字段写、store intrinsic、Expression 副作用、Return、Throw、IndirectBranch
                    // 都不属于 slot 计算，一律拒绝。
                    return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 区域的唯一外部入口块：它有一条边进入 klass load 块，自己却不在区域内。把那条边改指到
    /// call 块，klass load 块及其后的整段就不可达、由 KeepReachable 删掉。多于一个外部入口
    /// 说明这段分发被别处共享，保守起见不折叠。
    /// </summary>
    private static int? FindExternalEntry(
        int klassBlockId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        if (!predecessors.TryGetValue(klassBlockId, out var preds))
        {
            return null;
        }

        var external = preds.Where(pred => !region.Contains(pred)).Distinct().ToArray();
        return external.Length == 1 ? external[0] : null;
    }

    /// <summary>
    /// 除 klass 块外，区域中间不能再有外部前驱——否则跳过前缀、直达 call 会丢掉那些入口。
    /// </summary>
    private static bool HasSideEntry(
        int klassBlockId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors)
    {
        foreach (var id in region)
        {
            if (id == klassBlockId || !predecessors.TryGetValue(id, out var preds))
            {
                continue;
            }

            if (preds.Any(pred => !region.Contains(pred)))
            {
                return true;
            }
        }

        return false;
    }

    private static IReadOnlyDictionary<int, IReadOnlyList<int>> BuildPredecessors(
        SemanticMethod method)
    {
        var result = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                (result.TryGetValue(successor, out var list)
                    ? list
                    : result[successor] = []).Add(block.Id);
            }
        }

        return result.ToDictionary(
            entry => entry.Key,
            entry => (IReadOnlyList<int>)entry.Value);
    }
}
