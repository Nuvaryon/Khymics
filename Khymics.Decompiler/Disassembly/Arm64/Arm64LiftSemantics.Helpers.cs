using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm64LiftSemantics
{
    private static MachineOperation CreateCompare(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string family,
        bool isAdd = false)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, family);
        attributes["compare-kind"] = isAdd
            ? "cmn"
            : instruction.NormalizedMnemonic == "tst" ? "tst" : "cmp";
        if (isAdd)
        {
            attributes["comparison-operation"] = "add";
        }
        else if (instruction.NormalizedMnemonic == "tst")
        {
            attributes["comparison-operation"] = "and";
        }

        if (Arm64LiftContext.HasImmediateShift(instruction.Operands))
        {
            attributes["immediate-shift"] = "true";
        }

        var immediateWidth = instruction.Operands.Length > 0 && instruction.Operands[0].Register is { Width: var regWidth and > 0 }
            ? regWidth
            : 64;
        // W 与 X 共用同一个 SSA 名字。比较的位宽由读视图决定，不能从最近一次写入推断。
        attributes["compare-width"] = immediateWidth.ToString(CultureInfo.InvariantCulture);

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Compare,
            context.ReadOperands(instruction.Operands, evidence, immediateWidth: immediateWidth),
            [context.WriteFlags(operation, evidence)],
            attributes: attributes,
            evidence: evidence,
            inputModifier: Arm64LiftContext.ExtractRegisterModifier(instruction.Operands));
    }

    private static MachineOperation CreateFloatCompare(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "float-compare");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "float-compare");
        AnnotateFloatSourceWidth(instruction.Operands, attributes);
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.FloatCompare,
            context.ReadOperands(instruction.Operands, evidence),
            [context.WriteFlags(operation, evidence)],
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// 标量浮点指令读的是源寄存器的 s / d / h 视图（32 / 64 / 16 位）；同一条标量 FP 指令的各个浮点源操作数同宽（ISA 规定），
    /// 取第一颗即可。寄存器里的值本身可能是整颗 128 位的（循环头的 φ、<c>ldr q</c> 读进来的），类型传播要按这个视图定
    /// float / double，不能按值的位宽。带 lane 下标、打包的向量操作数不算标量视图。
    /// </summary>
    private static void AnnotateFloatSourceWidth(IEnumerable<Operand> sources, Dictionary<string, string> attributes)
    {
        var view = sources
            .Select(operand => operand.Register)
            .FirstOrDefault(register => register is
            {
                Class: RegisterClass.Vector,
                ElementIndex: null,
                ElementCount: <= 1,
                Width: 16 or 32 or 64
            });
        if (view is not null)
        {
            attributes["fp-source-width"] = view.Width.ToString(CultureInfo.InvariantCulture);
        }
    }

    /// <summary>
    /// <c>ccmp Wn, Wm/#imm, #nzcv, cond</c>：条件成立则像 <c>cmp</c> 一样写 NZCV，
    /// 否则把 4 位立即数写进 NZCV。不写通用寄存器。最后一颗立即数是 NZCV，
    /// 前面那颗（如果有）才是比较立即数。
    /// </summary>
    private static MachineOperation CreateIntegerConditionalCompare(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var lastImmediate = -1;
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            if (instruction.Operands[index].Kind == OperandKind.Immediate)
            {
                lastImmediate = index;
            }
        }

        var compare = ImmutableArray.CreateBuilder<Operand>();
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            var operand = instruction.Operands[index];
            if (index == lastImmediate || operand.Kind == OperandKind.Condition)
            {
                continue;
            }

            if (operand.Kind is OperandKind.Register or OperandKind.Immediate)
            {
                compare.Add(operand);
            }
        }

        if (compare.Count != 2)
        {
            return CreateOpaque(context, instruction, "未实现的 ARM64 指令族");
        }

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "integer-conditional-compare");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "integer-conditional-compare");
        if (instruction.NormalizedMnemonic is "ccmn" or "ccmne")
        {
            attributes["comparison-operation"] = "add";
        }

        if (lastImmediate >= 0 && instruction.Operands[lastImmediate].Immediate is { } nzcv)
        {
            attributes["nzcv-immediate"] = nzcv.ToString(CultureInfo.InvariantCulture);
        }

        var immediateWidth = compare.Count > 0 && compare[0].Register is { Width: var regWidth and > 0 }
            ? regWidth
            : 64;
        attributes["compare-width"] = immediateWidth.ToString(CultureInfo.InvariantCulture);

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Compare,
            [context.ReadFlags(evidence), .. context.ReadOperands(compare.ToImmutable(), evidence, immediateWidth: immediateWidth)],
            [context.WriteFlags(operation, evidence)],
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>fccmp Sn, Sm, #nzcv, cond</c>：条件成立则像 <c>fcmp</c> 一样写 NZCV，
    /// 否则把立即数写进 NZCV。不写浮点寄存器——把 <c>Sn</c> 当目的会毁掉后几个 HFA lane。
    /// </summary>
    private static MachineOperation CreateFloatConditionalCompare(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "float-conditional-compare");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "float-conditional-compare");
        var nzcv = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Immediate)
            ?.Immediate;
        if (nzcv is { } encoded)
        {
            attributes["nzcv-immediate"] = encoded.ToString(CultureInfo.InvariantCulture);
        }

        var floats = instruction.Operands
            .Where(operand => operand.Register is not null)
            .Take(2)
            .ToArray();
        AnnotateFloatSourceWidth(floats, attributes);
        ImmutableArray<ValueId> inputs =
        [
            context.ReadFlags(evidence),
            .. context.ReadOperands(floats, evidence)
        ];
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.FloatCompare,
            inputs,
            [context.WriteFlags(operation, evidence)],
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>fmov s0, #1.0</c> 的源操作数是十进制小数，整数立即数解析不了它，于是这条指令原本
    /// 一个输入都没有，只剩下 `Invoke&lt;float&gt;("copy")`。寄存器里放的本来就是编码后的位串，
    /// 按目的寄存器宽度算出 float/double 的位，就还原成常量。
    /// <c>fmov d0, x8</c> 是同一件事：100.0 不在 FMOV 立即数集合里，先 <c>mov xn, #位型</c>。
    /// </summary>
    private static MachineOperation CreateFloatMove(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var destination = instruction.Operands.FirstOrDefault()?.Register;
        if (destination is null || instruction.Operands.Length < 2)
        {
            return CreateData(context, instruction, MachineOpcode.Copy, "move");
        }

        // 向量形式 `fmov v2.2s, #1.0` / `fmov v2.4s, #1.0`：立即数按 32 位通道编码、铺满每一条 lane（与 movi 的通道广播同一约定）。
        // 按寄存器总宽编码会写成 double 的位型 0x3FF0000000000000：lane 0 成了 0f、lane 1 成了 1.875f
        // （ScreenSpaceOutline.ComputeComposeRect 返回的 `new Vector4(0f, 0f, 1f, 1f)` 后两个分量）。
        // `fmov v0.2d, #1.0` 同理是两条 64 位 lane 各一个 1.0（g3 LevelInfo 构造的 `stur q0, [x19, #0x58]` 一次给两个相邻的 double 字段赋 1.0），
        // 只按 double 编码就丢了第二条 lane。
        var splat = destination is { Class: RegisterClass.Vector, ElementWidth: 16, ElementCount: 4 or 8 }
            or { Class: RegisterClass.Vector, ElementWidth: 32, ElementCount: 2 or 4 }
            or { Class: RegisterClass.Vector, ElementWidth: 64, ElementCount: 2 };
        var laneWidth = splat ? destination.ElementWidth : destination.Width;
        if (FloatImmediateBits(instruction.Operands[1], laneWidth) is { } bits)
        {
            var evidence = Arm64LiftContext.EvidenceFor(instruction, "float-move");
            var operation = context.NextOperation();
            var attributes = Attributes(instruction, "float-move");
            attributes["float-immediate"] = laneWidth.ToString(CultureInfo.InvariantCulture);
            if (splat)
            {
                attributes["vector-splat"] = "true";
                attributes["simd-lanes"] = destination.ElementCount.ToString(CultureInfo.InvariantCulture);
                attributes["element-width"] = destination.ElementWidth.ToString(CultureInfo.InvariantCulture);
                attributes["vector-width"] = destination.Width.ToString(CultureInfo.InvariantCulture);
            }

            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Copy,
                [context.Constant(bits, laneWidth, evidence)],
                context.WriteRegisters([destination], operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        // `mov x8, #0x4059000000000000` + `fmov d0, x8`：100.0 这类不在 FMOV
        // 立即数集合里，编译器走 GPR 位串再搬进 SIMD。目的是浮点寄存器，位串就是编码。
        // 注意 `fmov v0.d[1], x8` / `fmov v0.d[1], xzr` 只写高 64 位 lane，绝不能发整寄存器 Copy 覆盖 v0.d[0]！
        var source = instruction.Operands[1].Register;
        if (destination is { Class: RegisterClass.Vector, ElementIndex: int dstLane, ElementWidth: > 0 }
            && source is { Class: RegisterClass.GeneralPurpose or RegisterClass.Zero })
        {
            var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-insert");
            var operation = context.NextOperation();
            var attributes = Attributes(instruction, "vector-insert");
            attributes["vector-lane"] = dstLane.ToString(CultureInfo.InvariantCulture);
            attributes["vector-insert"] = "true";
            attributes["element-width"] = destination.ElementWidth.ToString(CultureInfo.InvariantCulture);
            var whole = destination with { ElementIndex = null };
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Piece,
                [context.ReadRegister(whole, evidence), context.ReadRegister(source, evidence)],
                context.WriteRegisters([whole], operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        // `fmov x0, v0.d[1]`：抽取高 64 位 lane，不能当整寄存器 Copy 返回 lane 0。
        if (destination.Class == RegisterClass.GeneralPurpose
            && source is { Class: RegisterClass.Vector, ElementIndex: int srcLane, ElementWidth: > 0 }
            && srcLane > 0)
        {
            var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-lane");
            var operation = context.NextOperation();
            var attributes = Attributes(instruction, "vector-lane");
            var byteOffset = (ulong)(srcLane * (source.ElementWidth / 8));
            attributes["vector-lane"] = srcLane.ToString(CultureInfo.InvariantCulture);
            attributes["offset"] = byteOffset.ToString(CultureInfo.InvariantCulture);
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Subpiece,
                [context.ReadRegister(source with { ElementIndex = null }, evidence), context.Constant(byteOffset, 32, evidence)],
                context.WriteRegisters([destination], operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        if (destination.Class == RegisterClass.Vector
            && source is { Class: RegisterClass.GeneralPurpose or RegisterClass.Zero })
        {
            var evidence = Arm64LiftContext.EvidenceFor(instruction, "float-move");
            var operation = context.NextOperation();
            var attributes = Attributes(instruction, "float-move");
            var fpBits = destination.Width is 16 or 32 or 64
                ? destination.Width
                : destination.Width <= 32 ? 32 : 64;
            attributes["float-immediate"] = fpBits.ToString(CultureInfo.InvariantCulture);
            attributes["bitcast-kind"] = "int-to-float";
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.BitCast,
                [context.ReadRegister(source, evidence)],
                context.WriteRegisters([destination], operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        if (destination.Class == RegisterClass.GeneralPurpose
            && source is { Class: RegisterClass.Vector })
        {
            var evidence = Arm64LiftContext.EvidenceFor(instruction, "float-move");
            var operation = context.NextOperation();
            var attributes = Attributes(instruction, "float-move");
            attributes["bitcast-kind"] = "float-to-int";
            var sourceRegister = source.ElementIndex is 0
                ? source with { ElementIndex = null, Width = destination.Width }
                : source;
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.BitCast,
                [context.ReadRegister(sourceRegister, evidence)],
                context.WriteRegisters([destination], operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        return CreateData(context, instruction, MachineOpcode.Copy, "move");
    }

    /// <summary>
    /// ARM64 Advanced SIMD modified immediate：<c>movi v0.2s, #0x3f, lsl #24</c>
    /// 是把 8 位立即数移到 32 位通道里再 splat。移位不应用的话，<c>0.5f</c>
    /// （<c>0x3F000000</c>）会变成整数 <c>0x3F</c>，按 double 发射就是 <c>3.1E-322</c>。
    /// 通道位型像正规 float32 时标成浮点立即数，后面才能写成 <c>0.5f</c>。
    /// </summary>
    private static MachineOperation CreateVectorImmediate(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var destination = instruction.Operands.FirstOrDefault()?.Register;
        if (destination is null
            || instruction.Operands.Length < 2
            || instruction.Operands[1].Kind != OperandKind.Immediate
            || instruction.Operands[1].Immediate is not { } immediate)
        {
            return CreateOpaque(context, instruction, "vector-immediate 立即数无法解析");
        }

        // 64 位形式（`movi v0.2d, #0xffffffffffffffff` / `movi d0, #imm`）的立即数是逐位展开的字节掩码，解码器给的已是整个 64 位值；
        // 只有 8 / 16 / 32 位通道的形式才是 imm8 加移位。按 imm8 截成 255，`str d0` 写两个 int 字段就成了 255 和 0
        // （RopeVisual 的 `_idxMid = _midStartIdx = -1`）。
        var bits = destination.ElementWidth == 64 || destination is { ElementWidth: 0, Width: 64 }
            ? unchecked((ulong)immediate)
            : ExpandSimdModifiedImmediate(
                unchecked((ulong)immediate),
                instruction.Operands);
        // mvni 是同一套 modified immediate，再按通道宽度取反。
        // `mvni v.2s, #0x7f, msl #16` 的通道是 0xFF800000，也就是 -Inf。
        if (instruction.NormalizedMnemonic == "mvni")
        {
            var lane = destination.ElementWidth is 8 or 16 or 32 or 64
                ? destination.ElementWidth
                : 32;
            var mask = lane >= 64 ? ulong.MaxValue : (1UL << lane) - 1;
            bits = (~bits) & mask;
        }
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-immediate");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-immediate");
        if (destination.ElementWidth > 0)
        {
            attributes["element-width"] = destination.ElementWidth.ToString(CultureInfo.InvariantCulture);
        }
        else if (destination.Width == 64)
        {
            attributes["element-width"] = "64";
        }

        if (destination.Width is 64 or 128)
        {
            attributes["vector-width"] = destination.Width.ToString(CultureInfo.InvariantCulture);
        }

        // 仅 32 位元素排列（.2s/.4s，或未带排列的合成 128 位测试寄存器）可能是 float32 modified immediate；
        // .2d / .8b / .4h / d0 绝不按 float32 解释。
        var floatLane = (destination.ElementWidth == 32 || (destination.ElementWidth == 0 && destination.Width == 128))
            && IsFloat32Lane(bits);
        if (floatLane)
        {
            attributes["float-immediate"] = "32";
        }

        // `.2s` / `.4s` 把同一通道复制到每一条 lane。标量读取仍是这一条，
        // `str d` / `str q` 则要保住全部通道。
        // 8 / 16 位通道（`movi v0.8b, #1`、`movi v0.4h, #1`、`movi v0.16b, #1`）一样是复制到每一条 lane（ARM ARM：AdvSIMDExpandImm 之后 Replicate）：
        // 只记第 0 条，逐字节 / 逐半字的按位运算（SLP 把相邻几个 bool 的取反并成一次 `eor v0.8b`）其余 lane 的常数就没了。0 在每条 lane 上都是 0，不用记。
        if (destination.ElementWidth == 32 && destination.ElementCount is 2 or 4
            || destination.ElementWidth == 64 && destination.ElementCount == 2 && bits != 0
            || destination.ElementWidth is 8 or 16 && destination.ElementCount > 1 && bits != 0)
        {
            attributes["vector-splat"] = "true";
            attributes["simd-lanes"] = destination.ElementCount.ToString(CultureInfo.InvariantCulture);
        }

        var width = floatLane ? 32 : 64;
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Copy,
            [context.Constant(bits, width, evidence)],
            context.WriteRegisters([destination], operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>imm8</c> 经 <c>lsl #N</c> / <c>msl #N</c> 展开成 32 位通道。这是 AArch64
    /// 的 modified immediate，不是某个脚本的特例。
    /// </summary>
    private static bool IsVectorLogicImmediate(DecodedInstruction instruction) =>
        instruction.Operands is [{ Kind: OperandKind.Register, Register: { Class: RegisterClass.Vector } }, { Kind: OperandKind.Immediate }, ..];

    /// <summary>
    /// <c>bic / orr vd.T, #imm8 {, lsl #s}</c>：每条 lane 和同一个移位后的立即数做与非 / 或，vd 既是源也是目的。
    /// 掩码按 lane 宽铺满 64 位（<c>.4h</c> 的 <c>0xff00</c> 取反后是 <c>0x00ff00ff00ff00ff</c>），下游按 lane 取得到每一条。
    /// </summary>
    private static MachineOperation CreateVectorLogicImmediate(Arm64LiftContext context, DecodedInstruction instruction, bool clear)
    {
        var destination = instruction.Operands[0].Register!;
        var lane = destination.ElementWidth is 16 ? 16 : 32;
        var laneCount = destination.ElementCount > 0
            ? destination.ElementCount
            : Math.Max(1, (destination.Width is 64 or 128 ? destination.Width : 64) / lane);
        var value = ExpandSimdModifiedImmediate(unchecked((ulong)instruction.Operands[1].Immediate!.Value), instruction.Operands);
        var laneMask = (1UL << lane) - 1;
        var lanePattern = (clear ? ~value : value) & laneMask;
        var pattern = 0UL;
        for (var shift = 0; shift < 64; shift += lane)
        {
            pattern |= lanePattern << shift;
        }

        var family = clear ? "logical-and" : "logical-or";
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var targets = DestinationRegisters(instruction, 1);
        // 移位已经算进掩码，操作数文本不再带给下游（它会按标量移位再算一遍）；
        // 必须同步保留完整结构化 SIMD 属性（element-width / simd-lanes / vector-width / vector-mask-lane），
        // 避免 128 位 `.4s` / `.8h` 的按位运算丢失高 64 位掩码信息而被截断清零 [127:64]。
        var attributes = Attributes(instruction, family);
        attributes.Remove("operand-text");
        attributes["element-width"] = lane.ToString(CultureInfo.InvariantCulture);
        attributes["simd-lanes"] = laneCount.ToString(CultureInfo.InvariantCulture);
        attributes["vector-width"] = (lane * laneCount).ToString(CultureInfo.InvariantCulture);
        attributes["vector-mask-lane"] = $"0x{lanePattern:X}";
        attributes["vector-mask-replicated"] = "true";
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            clear ? MachineOpcode.And : MachineOpcode.Or,
            [context.ReadRegister(targets[0], evidence), context.Constant(pattern, 64, evidence)],
            context.WriteRegisters(targets, operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static ulong ExpandSimdModifiedImmediate(
        ulong imm8,
        ImmutableArray<Operand> operands)
    {
        var value = imm8 & 0xFF;
        foreach (var operand in operands)
        {
            if (operand.Modifier is { Kind: OperandShiftKind.Msl, Amount: int mslAmount and >= 0 and < 64 })
            {
                var ones = mslAmount == 0 ? 0UL : (1UL << mslAmount) - 1;
                return (value << mslAmount) | ones;
            }

            if (operand.Modifier is { Kind: OperandShiftKind.Lsl, Amount: int lslAmount and >= 0 and < 64 })
            {
                return value << lslAmount;
            }

            if (operand.Kind != OperandKind.Other || string.IsNullOrEmpty(operand.Text))
            {
                continue;
            }

            var text = operand.Text;
            var amount = ParseShift(text);
            if (amount is null or < 0 or >= 64)
            {
                continue;
            }

            if (text.Contains("msl", StringComparison.OrdinalIgnoreCase))
            {
                var ones = amount.Value == 0 ? 0UL : (1UL << amount.Value) - 1;
                return (value << amount.Value) | ones;
            }

            if (text.Contains("lsl", StringComparison.OrdinalIgnoreCase))
            {
                return value << amount.Value;
            }
        }

        return value;
    }

    private static bool IsFloat32Lane(ulong bits)
    {
        if (bits > uint.MaxValue)
        {
            return false;
        }

        var raw = unchecked((uint)bits);
        // 尾数为 0 的全 1 指数就是 ±Inf。源码写成 float.PositiveInfinity /
        // float.NegativeInfinity，不是整数哨兵。NaN 仍然留下。
        if (raw is 0x7F800000 or 0xFF800000)
        {
            return true;
        }

        var exponent = (raw >> 23) & 0xFF;
        if (exponent is 0 or 255)
        {
            return false;
        }

        var value = BitConverter.UInt32BitsToSingle(unchecked((uint)bits));
        if (!float.IsFinite(value))
        {
            return false;
        }

        var magnitude = MathF.Abs(value);
        return magnitude is >= 1e-6f and <= 1e7f;
    }

    private static ulong? FloatImmediateBits(Operand source, int width)
    {
        if (source.Kind == OperandKind.Immediate && source.Immediate is { } intImm)
        {
            var number = (double)intImm;
            return width switch
            {
                <= 16 => BitConverter.HalfToUInt16Bits((Half)number),
                <= 32 => unchecked((uint)BitConverter.SingleToInt32Bits((float)number)),
                _ => unchecked((ulong)BitConverter.DoubleToInt64Bits(number))
            };
        }

        var text = source.Text?.Trim().TrimStart('#');
        if (source.Kind != OperandKind.Other
            || string.IsNullOrEmpty(text)
            || !double.TryParse(text, NumberStyles.Float, CultureInfo.InvariantCulture, out var parsed))
        {
            return null;
        }

        return width switch
        {
            <= 16 => BitConverter.HalfToUInt16Bits((Half)parsed),
            <= 32 => unchecked((uint)BitConverter.SingleToInt32Bits((float)parsed)),
            _ => unchecked((ulong)BitConverter.DoubleToInt64Bits(parsed))
        };
    }

    /// <summary>
    /// <c>csinc/csinv/csneg</c> 在不成立的那一侧多做一步变换，<c>cinc/cinv/cneg</c> 在成立的
    /// 那一侧做。变换本身记在属性上，语义层再拆成 <c>+1</c>、<c>~</c>、<c>-</c>。
    /// </summary>
    private static string Transform(string mnemonic) => mnemonic switch
    {
        "csinc" or "cinc" => "increment",
        "csinv" or "cinv" => "invert",
        _ => "negate"
    };

    private static MachineOperation CreateSelect(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string family,
        string? falseTransform = null)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var destination = DestinationRegisters(instruction, 1);
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        inputs.Add(context.ReadFlags(evidence));
        inputs.AddRange(context.ReadOperands(
            instruction.Operands
                .Skip(1)
                .Where(operand => operand.Kind != OperandKind.Condition),
            evidence));
        var attributes = Attributes(instruction, family);
        if (falseTransform is not null)
        {
            attributes["false-transform"] = falseTransform;
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Select,
            inputs,
            context.WriteRegisters(destination, operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>cinc Rd, Rn, cond</c> 就是 <c>Rd = cond ? Rn + 1 : Rn</c>——源码里的
    /// <c>if (cond) n++;</c>。两侧读的是同一个寄存器，成立那侧多一步变换。
    /// </summary>
    private static MachineOperation CreateConditionalTransform(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string transform)
    {
        const string family = "conditional-transform";
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operands = instruction.Operands
            .Skip(1)
            .Where(operand => operand.Kind != OperandKind.Condition)
            .ToArray();
        if (operands.Length != 1)
        {
            return CreateOpaque(context, instruction, "条件变换的源操作数不唯一");
        }

        var sources = context.ReadOperands(operands, evidence);
        var operation = context.NextOperation();
        var destination = DestinationRegisters(instruction, 1);
        var attributes = Attributes(instruction, family);
        attributes["true-transform"] = transform;
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Select,
            [context.ReadFlags(evidence), .. sources, .. sources],
            context.WriteRegisters(destination, operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateConditionSet(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "condition-set");
        var operation = context.NextOperation();
        var destination = DestinationRegisters(instruction, 1);
        var width = destination.FirstOrDefault()?.Width ?? 64;
        var whenTrue = instruction.NormalizedMnemonic == "csetm"
            ? width >= 64 ? ulong.MaxValue : (1UL << width) - 1
            : 1UL;
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        inputs.Add(context.ReadFlags(evidence));
        inputs.Add(context.Constant(whenTrue, width, evidence));
        inputs.Add(context.Constant(0, width, evidence));
        var attributes = Attributes(instruction, "condition-set");
        attributes["true-value"] = $"0x{whenTrue:X}";
        attributes["false-value"] = "0x0";
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Select,
            inputs,
            context.WriteRegisters(destination, operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static ImmutableArray<Register> DestinationRegisters(
        DecodedInstruction instruction,
        int count) =>
        instruction.Operands
            .Take(count)
            .Where(operand => operand.Register is not null)
            .Select(operand => operand.Register!)
            .ToImmutableArray();

    private static Dictionary<string, string> Attributes(
        DecodedInstruction instruction,
        string family)
    {
        var attributes = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["family"] = family,
            ["mnemonic"] = instruction.NormalizedMnemonic
        };
        var condition = instruction.Condition != ConditionCode.None
            ? instruction.Condition
            : instruction.Operands
                .FirstOrDefault(operand => operand.Kind == OperandKind.Condition)
                ?.Condition ?? ConditionCode.None;
        if (condition != ConditionCode.None)
        {
            attributes["condition"] = condition.ToString().ToLowerInvariant();
        }

        if (instruction.BranchTarget is not null)
        {
            attributes["target"] = $"0x{instruction.BranchTarget:X}";
        }

        if (!string.IsNullOrWhiteSpace(instruction.OperandText))
        {
            attributes["operand-text"] = instruction.OperandText;
        }

        if (instruction.RawWord is { } word)
        {
            attributes["raw-word"] = $"0x{word:X8}";
        }

        return attributes;
    }

    /// <summary>
    /// <c>fmul s1, s12, v6.s[1]</c> 的索引 lane、<c>fmul v1.2s, v6.2s, v0.s[0]</c>
    /// 的打包个数都在操作数上。升成一条数据运算时把它们写进属性，降层才能
    /// 收成 <c>load.compound_part</c> / 按 lane 的插入，不必再拆 Machine IR。
    /// </summary>
    private static void AnnotateSimd(
        DecodedInstruction instruction,
        ImmutableArray<Register> destination,
        int sourceInputBase,
        Dictionary<string, string> attributes)
    {
        if (destination.FirstOrDefault() is { Class: RegisterClass.Vector } packed)
        {
            if (packed.ElementCount > 1)
            {
                attributes["simd-lanes"] = packed.ElementCount.ToString(CultureInfo.InvariantCulture);
            }

            if (packed.ElementWidth > 0)
            {
                attributes["element-width"] = packed.ElementWidth.ToString(CultureInfo.InvariantCulture);
            }

            if (packed.ElementCount > 0 && packed.Width is 64 or 128)
            {
                attributes["vector-width"] = packed.Width.ToString(CultureInfo.InvariantCulture);
            }
        }

        var input = sourceInputBase;
        foreach (var operand in instruction.Operands.Skip(1))
        {
            switch (operand.Kind)
            {
                case OperandKind.Register:
                    if (operand.Register?.ElementIndex is int lane)
                    {
                        attributes[$"input-lane-{input}"] = lane.ToString();
                    }

                    input++;
                    break;
                case OperandKind.Immediate:
                case OperandKind.Condition:
                    input++;
                    break;
                case OperandKind.Memory:
                    return;
            }
        }
    }
}
