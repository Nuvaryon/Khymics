using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class TypeConstraintPropagationPass : ISsaPass
{
    public string Name => "type-constraints";

    public bool Run(SsaPassContext context)
    {
        var proposed = context.Method.Values.Values
            .ToDictionary(value => value.Id, value => value.Type);
        var abi = TargetAbiDescriptor.For(context.Method.Abi);
        foreach (var (constant, constValue) in context.Constants)
        {
            // 浮点立即数的位串已经在 SSA 构造时定过型，别再按整数覆盖它。
            if (proposed.GetValueOrDefault(constant) is TypeConstraint.Float)
            {
                continue;
            }

            if (context.Method.Values.TryGetValue(constant, out var value))
            {
                Propose(
                    constant,
                    new TypeConstraint.Integer(
                        value.Width,
                        Signedness.Unknown,
                        value.Evidence,
                        IsZeroLiteral: constValue == 0),
                    proposed,
                    abi,
                    context.Method.Values);
            }
        }

        DecompilerCancellation.ThrowIfCancellationRequested();
        // 只被推测性地当专用间接结果寄存器（如 AAPCS64 x8）读的 φ / 拷贝没有真正的读者，不约束它的各个成员彼此同型，只给无类型的成员补类型（见 SpeculativeResultRegisterWebs）。
        var speculative = SpeculativeResultRegisterWebs(context.Method);
        var flagSignedness = BuildFlagConsumerSignedness(context);
        var pointerBits = Math.Max(32, context.Method.Abi.PointerSize * 8);
        var wideMemoryValues = CollectWideMemoryValues(context.Method);
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode is MachineOpcode.Phi or MachineOpcode.Copy
                && operation.Outputs.Length > 0
                && operation.Outputs.All(speculative.Contains))
            {
                FillUnknownMembers(operation, proposed, abi, context.Method.Values, pointerBits, wideMemoryValues);
                continue;
            }

            PropagateOperation(context, abi, operation, proposed, flagSignedness, wideMemoryValues);
        }

        KeepWideMemoryData(context.Method, proposed);

        foreach (var (id, type) in proposed)
        {
            if (type is TypeConstraint.Conflict
                && context.Method.Values[id].Type is not TypeConstraint.Conflict)
            {
                context.Method.Diagnostics.Warn(
                    "TYPE001",
                    $"{id} 收到不相容的类型约束；保留 Conflict 而不降级为 object。");
            }
        }

        return context.UpdateTypes(proposed);
    }

    /// <summary>
    /// 只被调用 / 返回当 x8 读的 φ 与拷贝（经别的这类 φ / 拷贝也算）。SSA 时还不知道被调方 / 本方法返不返回大结构体，
    /// 每次调用、每个返回都把间接结果寄存器 x8 算作输入；clang 拿 x8 当普通临时寄存器，各臂里装的是不相干的值
    /// （switch 的 uvMode 枚举和 Clip 臂里读出的 evalResult 引用、Vector3 静态字段块的基址和另一臂的 catPoints 数组），
    /// 汇合处 x8 的 φ 只因这个推测的读活着。没有指令真读它，它的各个成员之间就没有「同一个变量」的关系：SSA 定型时它不把并出来的类型
    /// 强加给已有类型的成员，只给还没有类型的成员补上宽度装得下的那个（见 FillUnknownMembers）；降层时不经它铺托管类型。
    /// 不然一臂的类型染给另一臂的值（g3 TubeGenerator.GenerateRoundCaps 里越界检查跳去抛异常的调用读 x8，w8 里的计数器和别处 x8 装的引用
    /// 并成冲突，<c>int i = -1</c> 成了 <c>long num7 = 4294967295</c>、<c>i == -1</c> 恒假；同一方法的 <c>(float)this.evalResult</c>、
    /// Spline.LinearGetTangent 的 <c>((Vector3[])Vector3.zero)[4].x</c>）。整块不经它定型又会丢掉无害的补充类型（方法初始化标志的窄读、
    /// 经 x8 搬运的结构体字：bdg 的 async 折回、sa Vehicle 的 Nullable、g2 SurfaceReactionFX 的初始化器都靠它）。
    /// 推测性的读只认调用 / 返回的 x8 那一格；同一颗值也出现在别的格（实参、间接调用目标）就是真读。
    /// 真按 x8 传结构体返回地址时，那个地址是调用前现算的，不靠 φ 定型。
    /// </summary>
    internal static HashSet<SsaValueId> SpeculativeResultRegisterWebs(SsaMethod method)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        if (abi.DedicatedIndirectReturnRegister is not { } resultRegister
            || abi.IndirectReturnInputIndex < 0)
        {
            return [];
        }

        var uses = new Dictionary<SsaValueId, List<SsaOperation>>();
        var candidates = new HashSet<SsaValueId>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var input in operation.Inputs.Concat(operation.PhiInputs.Select(phi => phi.Value)))
            {
                if (!uses.TryGetValue(input, out var list))
                {
                    uses[input] = list = [];
                }

                list.Add(operation);
            }

            if (operation.Opcode is MachineOpcode.Phi or MachineOpcode.Copy)
            {
                candidates.UnionWith(operation.Outputs.Where(output => IsResultRegister(method, resultRegister, output)));
            }
        }

        bool Weak(SsaValueId value, SsaOperation use) =>
            use.Opcode is MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return
                && IsResultRegister(method, resultRegister, value)
                && ReadOnlyAsResultRegister(use, value, abi.IndirectReturnInputIndex)
            || use.Opcode is MachineOpcode.Phi or MachineOpcode.Copy
                && use.Outputs.Length > 0
                && use.Outputs.All(candidates.Contains);

        bool changed;
        do
        {
            changed = candidates.RemoveWhere(value =>
                !uses.TryGetValue(value, out var readers) || readers.Any(reader => !Weak(value, reader))) > 0;
        }
        while (changed);

        return candidates;
    }

    private static bool IsResultRegister(SsaMethod method, string resultRegister, SsaValueId value) =>
        method.Values.TryGetValue(value, out var described)
        && string.Equals(described.Variable, resultRegister, StringComparison.OrdinalIgnoreCase);

    /// <summary>
    /// 调用 / 返回只在专用间接结果寄存器那一格读这颗值。同一颗值经拷贝传播也出现在别的格里就是真读，不是 ABI 的推测。
    /// </summary>
    private static bool ReadOnlyAsResultRegister(SsaOperation use, SsaValueId value, int callSlotIndex)
    {
        var slot = use.Opcode == MachineOpcode.Return ? 2 : callSlotIndex;
        if (use.Inputs.Length <= slot || use.Inputs[slot] != value)
        {
            return false;
        }

        for (var index = 0; index < use.Inputs.Length; index++)
        {
            if (index != slot && use.Inputs[index] == value)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 访存指令写回或用作基址的寄存器值具有硬件确定的位宽：
    /// <list type="bullet">
    /// <item>128 位访存（<c>ldr/ldur q</c> 读出、<c>str q</c> 写入）是 16 字节数据，不接受比自身窄的浮点定型；</item>
    /// <item>64 位读（<c>ldr x</c> / <c>ldp x, x</c>）以及任意访存的基址寄存器是 64 位值（指针或 64 位整数），
    /// 即使经 φ 与 32 位常量 / 布尔标志汇合（如 Clang 将指针非空判断与 <c>mov w, #1</c> 合并后 <c>cbz</c>），
    /// 也绝不能被收窄成 32 位整数，否则下游的托管字段/引用路径会因位宽不匹配（<c>i32</c> 装不下引用）拒绝折叠。</item>
    /// </list>
    /// </summary>
    private static void KeepWideMemoryData(SsaMethod method, IDictionary<SsaValueId, TypeConstraint> proposed)
    {
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Load)
            {
                foreach (var id in operation.Outputs)
                {
                    RestoreIfNarrowed(method, proposed, id, protectIntegerWidth: true);
                }

                if (operation.Inputs.Length > 0)
                {
                    RestoreIfNarrowed(method, proposed, operation.Inputs[0], protectIntegerWidth: true);
                }
            }
            else if (operation.Opcode == MachineOpcode.Store)
            {
                foreach (var id in operation.Inputs)
                {
                    RestoreIfNarrowed(method, proposed, id, protectIntegerWidth: true);
                }
            }
        }
    }

    private static void RestoreIfNarrowed(
        SsaMethod method,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        SsaValueId id,
        bool protectIntegerWidth)
    {
        if (!method.Values.TryGetValue(id, out var value)
            || !proposed.TryGetValue(id, out var type))
        {
            return;
        }

        if (value.Width >= 128
            && type is TypeConstraint.Float { Width: var floatWidth }
            && floatWidth < value.Width)
        {
            proposed[id] = value.Type;
            return;
        }

        if (protectIntegerWidth
            && value.Width >= 64
            && type is TypeConstraint.Integer { Width: var intWidth }
            && intWidth < value.Width)
        {
            proposed[id] = value.Type;
        }
    }

    private static HashSet<SsaValueId> CollectWideMemoryValues(SsaMethod method)
    {
        var result = new HashSet<SsaValueId>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Load)
            {
                foreach (var id in operation.Outputs)
                {
                    result.Add(id);
                }

                if (operation.Inputs.Length > 0)
                {
                    result.Add(operation.Inputs[0]);
                }
            }
            else if (operation.Opcode == MachineOpcode.Store)
            {
                foreach (var id in operation.Inputs)
                {
                    result.Add(id);
                }
            }
        }

        return result;
    }

    private static void PropagateOperation(
        SsaPassContext context,
        TargetAbiDescriptor abi,
        SsaOperation operation,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        IReadOnlyDictionary<SsaValueId, Signedness> flagSignedness,
        HashSet<SsaValueId> wideMemoryValues)
    {
        var evidence = operation.Evidence;
        switch (operation.Opcode)
        {
            // `fmov s0, #1.0` 搬的位串是浮点编码。当成整数常量传下去，它汇流的那个 φ 就会
            // 和真正的浮点运算撞成 Conflict，最后声明成 object、字面量写成 1065353216。
            // 立即数的浮点宽度记在属性上（fmov s / d，movi v.2s 的通道宽）：`movi v0.2s, #0x42, lsl #24` 写的是 64 位的
            // 两条 lane，标量读的是第 0 条 32 位的 32f，不能按目的寄存器宽定成 double。
            case MachineOpcode.Copy when IsFloatImmediate(operation):
                var immediate = FloatImmediateWidth(operation);
                foreach (var id in AllValues(operation))
                {
                    var width = context.Method.Values[id].Width;
                    Propose(
                        id,
                        new TypeConstraint.Float(immediate is int lane && width > lane ? lane : width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
            case MachineOpcode.Subpiece when operation.Attributes?.GetValueOrDefault("clobbers-high64-preserve") == "true":
                if (operation.Inputs.Length == 1 && operation.Outputs.Length == 1)
                {
                    proposed.TryGetValue(operation.Inputs[0], out var srcType);
                    if (srcType is TypeConstraint.Float { Width: <= 64 } preservedFloat)
                    {
                        Propose(
                            operation.Outputs[0],
                            new TypeConstraint.Float(preservedFloat.Width, evidence),
                            proposed,
                            abi,
                            context.Method.Values);
                    }
                    else if (srcType is TypeConstraint.Integer preservedInt)
                    {
                        var narrowedWidth = Math.Min(64, preservedInt.Width);
                        Propose(
                            operation.Outputs[0],
                            new TypeConstraint.Integer(
                                narrowedWidth,
                                preservedInt.Signedness,
                                evidence,
                                IsCharacter: preservedInt.IsCharacter && narrowedWidth == 16,
                                IsZeroLiteral: preservedInt.IsZeroLiteral),
                            proposed,
                            abi,
                            context.Method.Values);
                    }
                }

                break;
            case MachineOpcode.Subpiece when IsVectorLane(operation):
                var extractMnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
                var extractDomain = operation.Attributes?.GetValueOrDefault("domain");
                var extractSignedAttr = operation.Attributes?.GetValueOrDefault("signedness");
                var isGpExtractMnemonic = extractMnemonic is "umov" or "smov"
                    or "pextrb" or "pextrw" or "pextrd" or "pextrq";
                var sourceIsInteger = operation.Inputs.Length > 0
                    && proposed.TryGetValue(operation.Inputs[0], out var srcVectorType)
                    && srcVectorType is TypeConstraint.Integer;
                foreach (var output in operation.Outputs)
                {
                    var outputValue = context.Method.Values[output];
                    var isGpTarget = isGpExtractMnemonic
                        || string.Equals(extractDomain, "integer", StringComparison.OrdinalIgnoreCase)
                        || outputValue.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address
                        || abi.IsGeneralPurposeRegister(outputValue.Variable);
                    var useInteger = isGpTarget
                        || outputValue.Width is > 0 and < 32
                        || (sourceIsInteger && extractMnemonic is not ("fmov" or "movss" or "movsd"));
                    var laneSignedness = string.Equals(extractSignedAttr, "signed", StringComparison.OrdinalIgnoreCase)
                        ? Signedness.Signed
                        : string.Equals(extractSignedAttr, "unsigned", StringComparison.OrdinalIgnoreCase)
                            ? Signedness.Unsigned
                            : extractMnemonic == "smov" ? Signedness.Signed : Signedness.Unknown;
                    Propose(
                        output,
                        useInteger
                            ? new TypeConstraint.Integer(
                                outputValue.Width,
                                laneSignedness,
                                evidence)
                            : new TypeConstraint.Float(outputValue.Width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
            // lane 插入的目的是整颗 SIMD 寄存器，不能按整数定型，也不能收成 128 位 float。
            case MachineOpcode.Piece when IsVectorLane(operation):
                break;
            // fmaxnm / fabs 一族的各操作数与目的同宽（ISA 规定）：标量形式读的是 s / d 视图，比目的宽的输入按目的的宽度定。
            case MachineOpcode.Opaque when IsIeeeScalar(operation):
                var view = operation.Outputs.Length == 1 ? context.Method.Values[operation.Outputs[0]].Width : (int?)null;
                foreach (var id in AllValues(operation))
                {
                    var width = context.Method.Values[id].Width;
                    Propose(
                        id,
                        new TypeConstraint.Float(view is int scalar && width > scalar ? scalar : width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
            case MachineOpcode.Copy:
            case MachineOpcode.Phi:
                MergeConnected(operation, proposed, abi, context.Method.Values, wideMemoryValues);
                break;
            case MachineOpcode.BitCast:
                if (operation.Inputs.Length == 1 && operation.Outputs.Length == 1)
                {
                    var inId = operation.Inputs[0];
                    var outId = operation.Outputs[0];
                    var inVal = context.Method.Values[inId];
                    var outVal = context.Method.Values[outId];
                    var bitcastKind = operation.Attributes?.GetValueOrDefault("bitcast-kind");
                    if (bitcastKind is "int-to-float" or "float-to-int"
                        || IsGeneralPurposeValue(abi, inVal) != IsGeneralPurposeValue(abi, outVal))
                    {
                        if (IsGeneralPurposeValue(abi, inVal))
                        {
                            Propose(inId, Integer(context, inId, Signedness.Unknown, evidence), proposed, abi, context.Method.Values);
                        }

                        if (IsGeneralPurposeValue(abi, outVal))
                        {
                            Propose(outId, Integer(context, outId, Signedness.Unknown, evidence), proposed, abi, context.Method.Values);
                        }
                    }
                    else
                    {
                        MergeConnected(operation, proposed, abi, context.Method.Values, wideMemoryValues);
                    }
                }

                break;
            case MachineOpcode.Select when IsFloatSelect(operation, context.Method.Values) && operation.Outputs.Length == 1:
                // 输入只在与结果同宽时一起定：入口活入的整颗向量寄存器只是被读了标量视图，不能因此定成 128 位 float。
                foreach (var id in operation.Inputs.Skip(1)
                             .Where(input => context.Method.Values[input].Width == context.Method.Values[operation.Outputs[0]].Width)
                             .Concat(operation.Outputs))
                {
                    Propose(
                        id,
                        new TypeConstraint.Float(context.Method.Values[id].Width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                if (operation.Inputs.Length != 0)
                {
                    Propose(
                        operation.Inputs[0],
                        Integer(context, operation.Inputs[0], Signedness.Unsigned, evidence),
                        proposed);
                }

                break;
            case MachineOpcode.Select:
                MergeConnected(
                    operation with { Inputs = operation.Inputs.Skip(1).ToImmutableArray() },
                    proposed,
                    abi,
                    context.Method.Values,
                    wideMemoryValues);
                if (operation.Inputs.Length != 0)
                {
                    Propose(
                        operation.Inputs[0],
                        Integer(context, operation.Inputs[0], Signedness.Unsigned, evidence),
                        proposed);
                }

                break;
            case MachineOpcode.Add:
            case MachineOpcode.Subtract:
            case MachineOpcode.And:
            case MachineOpcode.Or:
            case MachineOpcode.Xor:
            case MachineOpcode.ShiftLeft:
            case MachineOpcode.RotateRight:
            case MachineOpcode.Truncate:
                ConstrainIntegers(context, operation, Signedness.Unknown, evidence, proposed);
                break;
            case MachineOpcode.Piece:
            case MachineOpcode.Subpiece:
                foreach (var id in AllValues(operation))
                {
                    if (!context.Method.Values.TryGetValue(id, out var pieceVal))
                    {
                        continue;
                    }

                    if (pieceVal.Constant is not null || IsGeneralPurposeValue(abi, pieceVal))
                    {
                        Propose(id, Integer(context, id, Signedness.Unknown, evidence), proposed, abi, context.Method.Values);
                    }
                    else if (operation.Opcode == MachineOpcode.Subpiece
                        && operation.Outputs.Contains(id)
                        && pieceVal.Shape.Domain == MachineValueDomain.Float
                        && pieceVal.Width is 16 or 32 or 64
                        && operation.Inputs.Length > 0
                        && proposed.TryGetValue(operation.Inputs[0], out var subInputType)
                        && subInputType is TypeConstraint.Float
                        && proposed[id] is TypeConstraint.Unknown)
                    {
                        Propose(id, new TypeConstraint.Float(pieceVal.Width, evidence), proposed, abi, context.Method.Values);
                    }
                }

                break;
            case MachineOpcode.Multiply:
            case MachineOpcode.MultiplySubtract:
            {
                var mulSignAttr = operation.Attributes?.GetValueOrDefault("signedness");
                Signedness mulSign;
                if (string.Equals(mulSignAttr, "signed", StringComparison.OrdinalIgnoreCase))
                {
                    mulSign = Signedness.Signed;
                }
                else if (string.Equals(mulSignAttr, "unsigned", StringComparison.OrdinalIgnoreCase))
                {
                    mulSign = Signedness.Unsigned;
                }
                else
                {
                    var mulMnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
                    mulSign = mulMnemonic is "smull" or "smulh" or "smaddl" or "smsubl" or "smnegl" or "smull2" or "imul"
                        ? Signedness.Signed
                        : mulMnemonic is "umull" or "umulh" or "umaddl" or "umsubl" or "umnegl" or "umull2"
                            ? Signedness.Unsigned
                            : Signedness.Unknown;
                }

                ConstrainIntegers(context, operation, mulSign, evidence, proposed);
                break;
            }
            case MachineOpcode.SignExtend:
                ConstrainIntegers(context, operation, Signedness.Signed, evidence, proposed);
                break;
            case MachineOpcode.ZeroExtend:
                // ARM64 写入任意 32 位 w 寄存器都会隐式零扩展到 64 位 x 寄存器（含已知非负的 signed int 循环上界）；
                // 且 C# 里对 byte/ushort 做零扩展提升后的结果类型是 signed int 而非 uint：
                // 仅当显式窄源（<32 位，如 uxtb/uxth）零扩展时才把输入标为 Unsigned，输出一律保持 Signedness.Unknown。
                foreach (var input in operation.Inputs)
                {
                    var inSign = context.Method.Values[input].Width is > 0 and < 32
                        ? Signedness.Unsigned
                        : Signedness.Unknown;
                    Propose(input, Integer(context, input, inSign, evidence), proposed);
                }

                foreach (var output in operation.Outputs)
                {
                    Propose(output, Integer(context, output, Signedness.Unknown, evidence), proposed);
                }

                break;
            case MachineOpcode.SignedDivide:
                ConstrainIntegers(context, operation, Signedness.Signed, evidence, proposed);
                break;
            case MachineOpcode.UnsignedDivide:
                ConstrainIntegers(context, operation, Signedness.Unsigned, evidence, proposed);
                break;
            case MachineOpcode.ArithmeticShiftRight:
            case MachineOpcode.LogicalShiftRight:
            {
                var shiftSign = operation.Opcode == MachineOpcode.ArithmeticShiftRight
                    ? Signedness.Signed
                    : Signedness.Unsigned;
                if (operation.Inputs.Length > 0)
                {
                    Propose(operation.Inputs[0], Integer(context, operation.Inputs[0], shiftSign, evidence), proposed);
                }

                // 移位量 Inputs[1] 的符号性与移位方向无关，绝不强行约束为 Signed/Unsigned，避免复用移位量产生伪 TYPE001 冲突。
                for (var i = 1; i < operation.Inputs.Length; i++)
                {
                    Propose(operation.Inputs[i], Integer(context, operation.Inputs[i], Signedness.Unknown, evidence), proposed);
                }

                foreach (var output in operation.Outputs)
                {
                    Propose(output, Integer(context, output, shiftSign, evidence), proposed);
                }

                break;
            }
            // 浮点 ↔ 整数的转换只有一侧是浮点（见 FloatConversionDirection）。
            case MachineOpcode.FloatConvert
                when FloatConversionDirection.ProducesInteger(operation.Attributes)
                    || FloatConversionDirection.ConsumesInteger(operation.Attributes):
            {
                var toInteger = FloatConversionDirection.ProducesInteger(operation.Attributes);
                var signedness = FloatConversionDirection.IntegerSignedness(operation.Attributes);
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    Propose(
                        operation.Inputs[index],
                        toInteger
                            ? new TypeConstraint.Float(InputFloatWidth(context, operation, index), evidence)
                            : Integer(context, operation.Inputs[index], signedness, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                foreach (var output in operation.Outputs)
                {
                    Propose(
                        output,
                        toInteger
                            ? Integer(context, output, signedness, evidence)
                            : new TypeConstraint.Float(context.Method.Values[output].Width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
            }
            case MachineOpcode.FloatAdd:
            case MachineOpcode.FloatSubtract:
            case MachineOpcode.FloatNegate:
            case MachineOpcode.FloatMultiply:
            case MachineOpcode.FloatDivide:
            case MachineOpcode.FloatConvert:
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    Propose(
                        operation.Inputs[index],
                        new TypeConstraint.Float(InputFloatWidth(context, operation, index), evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                foreach (var output in operation.Outputs)
                {
                    Propose(
                        output,
                        new TypeConstraint.Float(context.Method.Values[output].Width, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
            case MachineOpcode.Compare:
            case MachineOpcode.FloatCompare:
                foreach (var output in operation.Outputs)
                {
                    Propose(output, Integer(context, output, Signedness.Unsigned, evidence), proposed, abi, context.Method.Values);
                }

                ConstrainComparisonInputs(context, abi, operation, proposed, flagSignedness);
                break;
            case MachineOpcode.Address:
                foreach (var output in operation.Outputs)
                {
                    var region = context.SourceOf(operation)?.MemoryRegion ?? MemoryRegion.UnknownHeap;
                    Propose(
                        output,
                        new TypeConstraint.NativePointer(null, region, evidence),
                        proposed,
                        abi,
                        context.Method.Values);
                }

                break;
        }
    }

    private static void ConstrainComparisonInputs(
        SsaPassContext context,
        TargetAbiDescriptor abi,
        SsaOperation operation,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        IReadOnlyDictionary<SsaValueId, Signedness> flagSignedness)
    {
        var signedness = operation.Opcode == MachineOpcode.FloatCompare
            ? Signedness.Unknown
            : CompareSignedness(context, operation, flagSignedness);
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            var input = operation.Inputs[index];
            TypeConstraint constraint = operation.Opcode == MachineOpcode.FloatCompare
                ? new TypeConstraint.Float(InputFloatWidth(context, operation, index), operation.Evidence)
                : Integer(
                    context,
                    input,
                    signedness,
                    operation.Evidence);
            Propose(input, constraint, proposed, abi, context.Method.Values);
        }
    }

    /// <summary>
    /// 标量浮点指令的输入按指令读的视图（升层记在 <c>fp-source-width</c>：s = 32、d = 64）定宽。值比视图宽时只取视图：
    /// `fmul s7, s3, s7` 读的是 s3，汇进来的 v3 即便是整颗 128 位（别处 <c>ldr q3</c> 过、或 <c>movi d3, #0</c> 起头的 φ），
    /// 这里也是 float，不能定成 128 位再渲染成 double。比视图窄的（标志位）、带 lane 下标的向量操作数、没有这条属性的，
    /// 仍按值本身的位宽。
    /// </summary>
    private static int InputFloatWidth(SsaPassContext context, SsaOperation operation, int index)
    {
        var width = context.Method.Values[operation.Inputs[index]].Width;
        return operation.Attributes is { } attributes
            && !attributes.ContainsKey($"input-lane-{index}")
            && attributes.TryGetValue("fp-source-width", out var text)
            && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var view)
            && width > view
                ? view
                : width;
    }

    /// <summary>
    /// 死 φ / 拷贝（只被推测性地当 x8 读）：已有类型的成员不受它影响——并出冲突再铺回去，g3 TubeGenerator 的 w8 计数器和别处 x8 里的引用
    /// 并成 Conflict，常数 -1 成了 long 4294967295；还没有任何类型的成员按其余成员一致的类型补上（方法初始化标志的窄读、经 x8 搬运的
    /// 结构体字，sa Vehicle 的 Nullable 高字），并不起来就不补。
    /// </summary>
    private static void FillUnknownMembers(
        SsaOperation operation,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        TargetAbiDescriptor abi,
        IReadOnlyDictionary<SsaValueId, SsaValue> values,
        int pointerBits,
        HashSet<SsaValueId> wideMemoryValues)
    {
        var ids = AllValues(operation).Distinct().ToArray();
        var known = ids.Select(id => proposed[id]).Where(type => type is not TypeConstraint.Unknown).ToArray();
        if (known.Length == 0 || known.Aggregate(MergeStable) is not { } merged || merged is TypeConstraint.Conflict)
        {
            return;
        }

        // 只补宽度装得下的：64 位写出来的值（`ldr x8`）不会因为别的成员是 W 写的 int 就成了 int（g3 MaxNativeAdsSdkUtils 的 out long
        // 被补成 int，返回处成了 `(int)result`）；32 位的值装不下引用。
        foreach (var id in ids.Where(id => proposed[id] is TypeConstraint.Unknown && FitsOwnWidth(merged, values[id], pointerBits, wideMemoryValues)))
        {
            if (AtOwnWidth(merged, values[id], wideMemoryValues) is { } adjusted)
            {
                Propose(id, adjusted, proposed, abi, values);
            }
        }
    }

    private static bool FitsOwnWidth(
        TypeConstraint type,
        SsaValue value,
        int pointerBits,
        HashSet<SsaValueId> wideMemoryValues) =>
        type switch
        {
            TypeConstraint.Integer integer when wideMemoryValues.Contains(value.Id) && value.Width >= pointerBits && integer.Width < value.Width => false,
            TypeConstraint.Integer integer => value.Width <= 0 || integer.Width >= value.Width,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => value.Width <= 0 || value.Width >= pointerBits,
            TypeConstraint.Float floating when wideMemoryValues.Contains(value.Id)
                && value.Width >= 128 && floating.Width < value.Width => false,
            _ => true
        };

    private static void MergeConnected(
        SsaOperation operation,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        IReadOnlyDictionary<SsaValueId, SsaValue> values,
        HashSet<SsaValueId> wideMemoryValues) =>
        MergeConnected(operation, proposed, TargetAbiDescriptor.Aapcs64, values, wideMemoryValues);

    private static void MergeConnected(
        SsaOperation operation,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        TargetAbiDescriptor abi,
        IReadOnlyDictionary<SsaValueId, SsaValue> values,
        HashSet<SsaValueId> wideMemoryValues)
    {
        var ids = AllValues(operation).ToArray();
        if (ids.Length == 0)
        {
            return;
        }

        var merged = ids.Select(id => proposed[id]).Aggregate(MergeStable);
        foreach (var id in ids)
        {
            if (AtOwnWidth(merged, values[id], wideMemoryValues) is { } adjusted)
            {
                Propose(id, adjusted, proposed, abi, values);
            }
        }
    }

    /// <summary>
    /// 两个整数并成较宽的那个（<see cref="TypeConstraintMerger"/>），可并出来的宽度只属于 φ / 拷贝那一侧更宽的值：
    /// <c>add w8, w8, #1</c> 写的是 w 视图，值本身就是 32 位（写 w 把高半清零，ARM ARM C1.2.5），和另一条路上
    /// 64 位的 x8 汇进同一个 φ 时 φ 是 64 位，这个值不跟着变宽，否则 <c>(a + 1).ToString()</c> 会写成 <c>((long)(a + 1))</c>。
    /// 每个值按自己的位宽接受整数定型。
    /// </summary>
    private static TypeConstraint? AtOwnWidth(
        TypeConstraint merged,
        SsaValue value,
        HashSet<SsaValueId> wideMemoryValues) =>
        merged switch
        {
            TypeConstraint.Integer integer when value.Width > 0 && value.Width < integer.Width =>
                integer with { Width = value.Width, IsCharacter = integer.IsCharacter && value.Width == 16 },
            TypeConstraint.Integer integer when value.Width > integer.Width && integer.Width > 1 =>
                integer with { Width = value.Width, IsCharacter = integer.IsCharacter && value.Width == 16 },
            // 浮点同理：`ldp s0, s13, [sp, #0x8c]` 写的是 s 视图（32 位），和调用之后被毁掉的 v0（按 d 视图定成 64 位）汇进同一个 φ 时，
            // 这颗值仍是 float。但对 128 位 SimdVector 或宽内存 Load/Store 值绝不能套上标量窄 float（避免与 KeepWideMemoryData 震荡）。
            TypeConstraint.Float floating when wideMemoryValues.Contains(value.Id)
                && value.Width >= 128 && floating.Width < value.Width => null,
            TypeConstraint.Float floating when value.Width is 16 or 32 or 64 && value.Width < floating.Width => floating with { Width = value.Width },
            _ => merged
        };

    private static void ConstrainIntegers(
        SsaPassContext context,
        SsaOperation operation,
        Signedness signedness,
        EvidenceSet evidence,
        IDictionary<SsaValueId, TypeConstraint> proposed)
    {
        foreach (var id in AllValues(operation))
        {
            Propose(id, Integer(context, id, signedness, evidence), proposed);
        }
    }

    private static bool IsFloatImmediate(SsaOperation operation) =>
        operation.Attributes?.ContainsKey("float-immediate") == true;

    private static int? FloatImmediateWidth(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("float-immediate") is { } text
        && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var width)
        && width is 16 or 32 or 64
            ? width
            : null;

    private static bool IsVectorLane(SsaOperation operation) =>
        operation.Attributes?.ContainsKey("vector-lane") == true;

    private static bool IsIeeeScalar(SsaOperation operation)
    {
        if (string.Equals(operation.Attributes?.GetValueOrDefault("ieee-scalar"), "true", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
        return mnemonic is "fmaxnm" or "fmax" or "fminnm" or "fmin" or "fabs" or "fabd"
            or "vmaxnm" or "vminnm" or "vabs"
            or "maxss" or "maxsd" or "minss" or "minsd";
    }

    private static bool IsFloatSelect(SsaOperation operation, IReadOnlyDictionary<SsaValueId, SsaValue> values)
    {
        if (string.Equals(operation.Attributes?.GetValueOrDefault("float-select"), "true", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
        if (mnemonic is "fcsel" or "vsel" or "fcmov")
        {
            return true;
        }

        return operation.Outputs.Length == 1
            && values.TryGetValue(operation.Outputs[0], out var outVal)
            && outVal.Shape.Domain == MachineValueDomain.Float;
    }

    private static IEnumerable<SsaValueId> AllValues(SsaOperation operation) =>
        operation.Inputs
            .Concat(operation.PhiInputs.Select(input => input.Value))
            .Concat(operation.Outputs);

    private static TypeConstraint.Integer Integer(
        SsaPassContext context,
        SsaValueId id,
        Signedness signedness,
        EvidenceSet evidence) =>
        new(context.Method.Values[id].Width, signedness, evidence);

    private static void Propose(
        SsaValueId id,
        TypeConstraint incoming,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        IReadOnlyDictionary<SsaValueId, SsaValue>? values = null) =>
        Propose(id, incoming, proposed, TargetAbiDescriptor.Aapcs64, values);

    private static void Propose(
        SsaValueId id,
        TypeConstraint incoming,
        IDictionary<SsaValueId, TypeConstraint> proposed,
        TargetAbiDescriptor abi,
        IReadOnlyDictionary<SsaValueId, SsaValue>? values)
    {
        if (incoming is TypeConstraint.Float
            && values is not null
            && values.TryGetValue(id, out var value)
            && IsGeneralPurposeValue(abi, value))
        {
            return;
        }

        proposed[id] = MergeStable(proposed[id], incoming);
    }

    private static bool IsGeneralPurposeValue(TargetAbiDescriptor abi, SsaValue value) =>
        value.Shape.Domain switch
        {
            MachineValueDomain.Integer or MachineValueDomain.Address => true,
            MachineValueDomain.Float or MachineValueDomain.SimdVector or MachineValueDomain.Flags => false,
            _ => abi.IsGeneralPurposeRegister(value.Variable)
        };

    /// <summary>
    /// 合并两个约束。判定一律走结构比较、忽略证据：只要结果与原值同型就原样返回，
    /// 不新建对象。否则每轮都会因为证据并集产生"新"类型，传播趟永不收敛，
    /// Conflict 树和证据集还会逐轮堆高，耗时成倍增长。
    /// </summary>
    private static TypeConstraint MergeStable(TypeConstraint left, TypeConstraint right)
    {
        if (TypeConstraintShape.Same(left, right) || Contains(left, right))
        {
            return left;
        }

        if (Contains(right, left))
        {
            return right;
        }

        var merged = TypeConstraintMerger.Merge(left, right);
        return TypeConstraintShape.Same(merged, left) ? left : merged;
    }

    private static bool Contains(TypeConstraint tree, TypeConstraint value) =>
        TypeConstraintShape.Same(tree, value)
        || tree is TypeConstraint.Conflict conflict
        && (Contains(conflict.Left, value) || Contains(conflict.Right, value));

    /// <summary>单趟 O(N) 预聚合每个标志 SSA 值被下游条件消费者赋予的符号性（冲突记为 Unknown），消除 CompareSignedness 的 O(N^2) 全方法扫描。</summary>
    private static Dictionary<SsaValueId, Signedness> BuildFlagConsumerSignedness(SsaPassContext context)
    {
        var map = new Dictionary<SsaValueId, Signedness>();
        foreach (var block in context.Method.Blocks.Values)
        {
            foreach (var user in block.Operations)
            {
                if (user.Inputs.IsDefaultOrEmpty)
                {
                    continue;
                }

                var userSign = ConditionSignedness(user.Attributes) ?? ConditionSignedness(context.SourceOf(user)?.Attributes);
                if (userSign is not { } s || s == Signedness.Unknown)
                {
                    continue;
                }

                foreach (var input in user.Inputs)
                {
                    if (!map.TryGetValue(input, out var existing))
                    {
                        map[input] = s;
                    }
                    else if (existing != s)
                    {
                        map[input] = Signedness.Unknown;
                    }
                }
            }
        }

        return map;
    }

    private static Signedness CompareSignedness(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyDictionary<SsaValueId, Signedness> flagSignedness)
    {
        var direct = ConditionSignedness(operation.Attributes) ?? ConditionSignedness(context.SourceOf(operation)?.Attributes);
        if (direct is { } known)
        {
            return known;
        }

        // ARM64 的 cmp/cmn 本身不带条件码，符号性体现在下游消费标志位的条件分支 / cset / csel 上。
        if (operation.Outputs.IsDefaultOrEmpty)
        {
            return Signedness.Unknown;
        }

        Signedness? agreed = null;
        foreach (var output in operation.Outputs)
        {
            if (!flagSignedness.TryGetValue(output, out var s))
            {
                continue;
            }

            if (s == Signedness.Unknown)
            {
                return Signedness.Unknown;
            }

            if (agreed is null)
            {
                agreed = s;
            }
            else if (agreed != s)
            {
                return Signedness.Unknown;
            }
        }

        return agreed ?? Signedness.Unknown;
    }

    private static Signedness? ConditionSignedness(IReadOnlyDictionary<string, string>? attributes)
    {
        if (attributes is null)
        {
            return null;
        }

        var explicitSign = attributes.FirstOrDefault(pair =>
            pair.Key.Equals("condition-signedness", StringComparison.OrdinalIgnoreCase)).Value;
        if (!string.IsNullOrEmpty(explicitSign))
        {
            if (string.Equals(explicitSign, "signed", StringComparison.OrdinalIgnoreCase))
            {
                return Signedness.Signed;
            }

            if (string.Equals(explicitSign, "unsigned", StringComparison.OrdinalIgnoreCase))
            {
                return Signedness.Unsigned;
            }

            return Signedness.Unknown;
        }

        var predicate = attributes.FirstOrDefault(pair =>
            pair.Key.Equals("predicate", StringComparison.OrdinalIgnoreCase)
            || pair.Key.Equals("condition", StringComparison.OrdinalIgnoreCase)).Value;
        if (string.IsNullOrEmpty(predicate))
        {
            return null;
        }

        var lower = predicate.ToLowerInvariant();
        return lower switch
        {
            // ARM 与 x64 的有符号大小比较条件码：lt/ge/gt/le 及 x64 l/nl/g/ng/nle/nge。
            // 而无符号区间比较（ARM lo/hs/hi/ls/cc/cs；x64 b/ae/a/be/nae/nb/na/nbe/c/nc）广泛用于有符号 int 越界/switch 检查，
            // 不反推变量声明为 uint。
            "lt" or "ge" or "gt" or "le"
                or "l" or "nl" or "nge" or "g" or "ng" or "nle" => Signedness.Signed,
            "lo" or "hs" or "hi" or "ls" or "cc" or "cs"
                or "b" or "ae" or "a" or "be" or "nae" or "nb" or "na" or "nbe" or "c" or "nc"
                or "eq" or "ne" or "e" or "z" or "nz"
                or "mi" or "pl" or "vs" or "vc" or "al" or "nv" => Signedness.Unknown,
            _ when lower.StartsWith('s') => Signedness.Signed,
            _ when lower.StartsWith('u') => Signedness.Unsigned,
            _ => Signedness.Unknown
        };
    }
}
