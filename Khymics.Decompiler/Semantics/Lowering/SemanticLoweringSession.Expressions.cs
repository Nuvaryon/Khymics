using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using static Khymics.Decompiler.Semantics.JointSolver.UnifiedMemoryFacts;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SemanticLoweringSession
{
    private SemanticExpression LowerExpression(SsaOperation operation)
    {
        if (HasUnmodeledModifier(operation))
        {
            // 带移位的寻址里藏着数组下标访问，先认它。
            // 数据运算上的移位寄存器操作数（add xd, xn, xm, lsl #k）不是未建模：
            // ARM64 就是 xn + (xm << k)，丢掉移位会把 q*5 收成 q+q。
            if (TryLowerArrayElement(operation, out var element))
            {
                return element;
            }

            if (TryLowerShiftedRegister(operation) is { } shifted)
            {
                return shifted;
            }

            if (TryLowerModifiedCompare(operation) is { } compared)
            {
                return compared;
            }

            // 带 sxtw/lsl 的 ldr 不是未建模：基址 + (下标 << 比例) 就是表项/数组元素。
            // 丢掉移位会把 4 字节表收成「按下标字节去读」。
            if (TryLowerIndexedLoad(operation) is { } indexed)
            {
                return indexed;
            }

            var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic", "unknown") ?? "unknown";
            return Intrinsic(
                operation,
                "arm64." + mnemonic + ModifierSuffix(mnemonic, operation));
        }

        if (operation.Opcode is MachineOpcode.Add or MachineOpcode.Subtract && CanonicalPointer(operation) is { } canonical)
        {
            return canonical;
        }

        return operation.Opcode switch
        {
        MachineOpcode.Copy => LowerCopy(operation),
        MachineOpcode.Add => Binary(operation, "+"),
        MachineOpcode.Subtract => LowerSubtract(operation),
        MachineOpcode.MultiplySubtract => LowerSubtract(operation),
        MachineOpcode.Multiply => LowerMultiply(operation),
        MachineOpcode.SignedDivide => Binary(operation, "/"),
        MachineOpcode.UnsignedDivide => Binary(operation, "/u"),
        MachineOpcode.And => Logical(operation, "&"),
        MachineOpcode.Or => Logical(operation, "|"),
        MachineOpcode.Xor => Logical(operation, "^"),
        MachineOpcode.ShiftLeft => Binary(operation, "<<"),
        MachineOpcode.LogicalShiftRight => Binary(operation, ">>u"),
        MachineOpcode.ArithmeticShiftRight => Binary(operation, ">>"),
        MachineOpcode.RotateRight => LowerRotateRight(operation),
        MachineOpcode.FloatAdd => Binary(operation, "+f"),
        MachineOpcode.FloatSubtract => Binary(operation, "-f"),
        MachineOpcode.FloatNegate => LowerFloatNegate(operation),
        MachineOpcode.FloatMultiply => LowerFloatMultiply(operation),
        MachineOpcode.FloatDivide => Binary(operation, "/f"),
        MachineOpcode.Compare => LowerIntegerCompare(operation),
        MachineOpcode.FloatCompare => LowerFloatCompare(operation),
        MachineOpcode.SignExtend => LowerExtend(operation, "sign_extend"),
        MachineOpcode.ZeroExtend => LowerExtend(operation, "zero_extend"),
        MachineOpcode.Truncate => Unary(operation, "truncate"),
        MachineOpcode.BitCast => LowerBitCast(operation),
        MachineOpcode.FloatConvert => LowerFloatConvert(operation),
        MachineOpcode.Piece => LowerPiece(operation),
        MachineOpcode.Subpiece => LowerSubpiece(operation),
        MachineOpcode.Select => LowerSelect(operation),
        MachineOpcode.Phi => LowerPhi(operation),
        MachineOpcode.Address => LowerAddress(operation),
        MachineOpcode.Load => WrapVectorSplat(operation, WithLoadExtension(operation, LowerLoad(operation))),
        MachineOpcode.Opaque => LowerOpaque(operation),
        _ => Unknown(operation, $"未支持的 SSA 操作 {operation.Opcode}")
        };
    }

    /// <summary>
    /// <c>ccmp</c> 与 <c>fccmp</c> 同一形状：条件成立则比较，否则把 NZCV 立即数写进标志。
    /// 写成 <c>select(cond, compare, nzcv)</c>，后面的 <c>cset</c> 收成 <c>&amp;&amp;</c> / <c>||</c>。
    /// </summary>
    private SemanticExpression LowerIntegerCompare(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("nzcv-immediate") is { } encoded
            && long.TryParse(encoded, out var nzcv)
            && operation.Inputs.Length >= 3)
        {
            var evidence = operation.Evidence;
            var flags = Value(operation.Inputs[0]);
            var (left, right) = CompareOperands(
                operation,
                Value(operation.Inputs[1]),
                Value(operation.Inputs[2]));
            var code = operation.Attributes.GetValueOrDefault("condition");
            var compare = new SemanticExpression.Binary(
                "compare",
                left,
                right,
                OutputType(operation),
                evidence);
            var condition = string.IsNullOrEmpty(code)
                ? flags
                : new SemanticExpression.RuntimeIntrinsic(
                    $"arm64.condition.{code}",
                    [flags],
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence);
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    condition,
                    compare,
                    new SemanticExpression.Constant(
                        nzcv,
                        new TypeConstraint.Integer(4, Signedness.Unsigned, evidence),
                        evidence)
                ],
                OutputType(operation),
                evidence);
        }

        return Binary(operation, "compare");
    }

    /// <summary>
    /// <c>fccmp</c> 是带条件的 <c>fcmp</c>：成立则比较两个浮点，否则把 4 位 NZCV
    /// 立即数写进标志。写成 <c>select(cond, compare.f, nzcv)</c>，后面的
    /// <c>cset</c> 才能折成 <c>&amp;&amp;</c> / <c>||</c>。
    /// </summary>
    private SemanticExpression LowerFloatCompare(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("nzcv-immediate") is { } encoded
            && long.TryParse(encoded, out var nzcv)
            && operation.Inputs.Length >= 3)
        {
            var evidence = operation.Evidence;
            var floatWidth = FloatSourceWidth(operation) is 64 ? 64 : 32;
            var floatType = new TypeConstraint.Float(floatWidth, evidence);
            var flags = Value(operation.Inputs[0]);
            var left = ValueCore(operation.Inputs[1], floatType);
            var right = ValueCore(operation.Inputs[2], floatType);
            var code = operation.Attributes.GetValueOrDefault("condition");
            var compare = new SemanticExpression.Binary(
                "compare.f",
                left,
                right,
                OutputType(operation),
                evidence);
            var condition = string.IsNullOrEmpty(code)
                ? flags
                : new SemanticExpression.RuntimeIntrinsic(
                    $"arm64.condition.{code}",
                    [flags],
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence);
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    condition,
                    compare,
                    new SemanticExpression.Constant(
                        nzcv,
                        new TypeConstraint.Integer(4, Signedness.Unsigned, evidence),
                        evidence)
                ],
                OutputType(operation),
                evidence);
        }

        return Binary(operation, "compare.f");
    }

    /// <summary>
    /// 条件选择。条件码在属性里，标志值在输入 0——只把标志当条件是错的：<c>cset w0, eq</c>
    /// 会被读成"标志非零"，正好与 <c>eq</c> 相反。按分支那套写成 <c>arm64.condition.eq(flags)</c>，
    /// <see cref="ConditionCodeFolding"/> 随后会把它折回 <c>a == b</c>。
    /// </summary>
    private SemanticExpression LowerSelect(SsaOperation operation)
    {
        if (operation.Inputs.Length < 3)
        {
            return Intrinsic(operation, "ssa.select");
        }

        var evidence = operation.Evidence;
        var flags = Value(operation.Inputs[0]);
        var code = operation.Attributes?.GetValueOrDefault("condition");
        var trueBranch = Value(operation.Inputs[1]);
        var falseBranch = Value(operation.Inputs[2]);
        if (_abi.ImplicitZeroExtend32To64 && OperationBits(operation) == 64 && WritesGeneralPurposeRegister(operation))
        {
            trueBranch = ZeroExtend32BitRegisterWrite(operation.Inputs[1], trueBranch, evidence);
            falseBranch = ZeroExtend32BitRegisterWrite(operation.Inputs[2], falseBranch, evidence);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [
                string.IsNullOrEmpty(code)
                    ? flags
                    : new SemanticExpression.RuntimeIntrinsic(
                        $"arm64.condition.{code}",
                        [flags],
                        new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                        evidence),
                Transformed(operation, "true-transform", trueBranch),
                Transformed(operation, "false-transform", falseBranch)
            ],
            OutputType(operation),
            evidence);
    }

    /// <summary>
    /// <c>csinc</c> 一族在某一侧多做的那一步：加一、按位取反、取负。
    /// </summary>
    private static SemanticExpression Transformed(
        SsaOperation operation,
        string attribute,
        SemanticExpression value)
    {
        var kind = operation.Attributes?.GetValueOrDefault(attribute);
        if (string.IsNullOrEmpty(kind))
        {
            return value;
        }

        var type = value.Type is TypeConstraint.Integer
            ? value.Type
            : new TypeConstraint.Integer(64, Signedness.Signed, value.Evidence);
        return kind switch
        {
            "increment" => new SemanticExpression.Binary(
                "+",
                value,
                new SemanticExpression.Constant(1L, type, value.Evidence),
                type,
                value.Evidence),
            // csinv 的 wzr 臂：常数直接算出来，`c ? x : ~0` 就是 `c ? x : -1`。
            "invert" when SemanticConstants.TryInt64(value, out var bits) && value is SemanticExpression.Constant =>
                new SemanticExpression.Constant(type is TypeConstraint.Integer { Width: 32 } ? (int)~bits : ~bits, type, value.Evidence),
            "invert" => new SemanticExpression.Unary("~", value, type, value.Evidence),
            "negate" => new SemanticExpression.Unary("-", value, type, value.Evidence),
            _ => value
        };
    }

    /// <summary>
    /// <c>dup</c> / <c>movi</c> / <c>mvni</c> / <c>ld1r</c> 的多通道结果。标量上下文后来还能剥回这一条，
    /// 整寄存器存储则是每一条 lane 都是同一个数。
    /// </summary>
    private SemanticExpression WrapVectorSplat(SsaOperation operation, SemanticExpression scalar)
    {
        if (operation.Attributes?.GetValueOrDefault("vector-splat") == "true"
            && int.TryParse(
                operation.Attributes.GetValueOrDefault("simd-lanes"),
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out var lanes)
            && lanes is 2 or 4 or 8 or 16)
        {
            // 元素宽优先取提升期写明的 element-width（ld1r），否则按排列记（`movi v0.2s, #5` 是 4、`movi v0.4h, #1` 是 2、`movi v0.8b, #1` 是 1、`fmov v0.2d, #1.0` 是 8）。
            var elementBytes =
                int.TryParse(
                    operation.Attributes.GetValueOrDefault("element-width"),
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out var elementBits)
                && elementBits is 8 or 16 or 32 or 64
                    ? elementBits / 8
                    : VectorFormatEvidence.Parse(operation.Attributes.GetValueOrDefault("operand-text")) is var (bytes, _)
                      && bytes is 1 or 2 or 4 or 8
                        ? bytes
                        : 0;
            // 8 / 16 条 lane 只有 8、16 位元素：没有排列就说不清总宽。
            if (elementBytes > 0 || lanes is 2 or 4)
            {
                // 寄存器总宽 = lane 数 × 元素宽；没有排列时按 32 位元素（2 条是 d、4 条是 q）。
                var totalBits = elementBytes > 0 ? lanes * elementBytes * 8 : lanes == 2 ? 64 : 128;
                // 8 / 16 / 64 位整数元素的广播（`movi v0.8b, #1` / `dup v0.2d, x10`），以及来自通用寄存器且带整数类型的
                // 非零常量/变量 32 位广播（`dup v0.4s, w9`）不是浮点向量：定成整数；保留浮点向量与全零初始化为浮点。
                var isIntegerSplat = scalar.Type is not TypeConstraint.Float
                    && (elementBytes is 1 or 2 or 8
                        || (elementBytes is 0 or 4
                            && scalar is not SemanticExpression.Constant
                            && scalar.Type is TypeConstraint.Integer
                            && !InVectorRegister(operation.Inputs)
                            && operation.Attributes?.GetValueOrDefault("float-immediate") is null));
                return new SemanticExpression.RuntimeIntrinsic(
                    "arm64.lane_splat",
                    [scalar],
                    isIntegerSplat
                        ? new TypeConstraint.Integer(totalBits, Signedness.Unknown, operation.Evidence)
                        : new TypeConstraint.Float(totalBits, operation.Evidence),
                    operation.Evidence)
                {
                    AccessWidth = elementBytes
                };
            }
        }

        return scalar;
    }

    private SemanticExpression LowerCopy(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("vector-splat") == "true"
            && operation.Inputs.Length >= 1)
        {
            var scalar = ValueCore(operation.Inputs[0], FloatImmediateType(operation));
            var wrapped = WrapVectorSplat(operation, scalar);
            if (!ReferenceEquals(wrapped, scalar))
            {
                return wrapped;
            }
        }

        // ARM64（ARM ARM C1.2.4）：`mov wD, wN` 写 32 位通用寄存器会截断 64 位源值并把高 32 位清零；
        // 当 CopyPropagationPass 为下游 64 位消费者（如 `lsr x0, x0, #1`）保留这条 `mov w` 时，
        // 降层必须显式保留 `(ulong)(uint)v`，绝不能退化成无操作拷贝丢掉高 32 位清零语义。
        if (_abi.ImplicitZeroExtend32To64
            && _abi.PointerBits == 64
            && operation.Inputs.Length == 1
            && operation.Outputs.Length == 1
            && _abi.TryGetOperandRegisterWidth(operation.Attributes?.GetValueOrDefault("operand-text")) == 32
            && _source.Values.TryGetValue(operation.Inputs[0], out var srcSsa)
            && !_abi.IsVectorOrFloatRegister(srcSsa.Variable)
            && !srcSsa.Variable.StartsWith('v')
            && srcSsa.Constant is null
            && (Definition(operation.Inputs[0]) is not { } srcDef || OperationBits(srcDef) != 32))
        {
            var raw = UnaryInput(operation, "copy");
            if (raw.Type is TypeConstraint.Integer { Width: 64 }
                && Has64BitRegisterConsumer(operation.Outputs[0]))
            {
                var evidence = operation.Evidence;
                var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
                var u64 = new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
                return new SemanticExpression.Unary(
                    "zero_extend",
                    new SemanticExpression.Unary("cast", raw, u32, evidence),
                    u64,
                    evidence);
            }

            return raw;
        }

        return UnaryInput(operation, "copy");
    }

    private Dictionary<SsaValueId, List<SsaOperation>>? _ssaUses;
    private readonly Dictionary<SsaValueId, bool> _has64BitConsumer = [];

    private IReadOnlyList<SsaOperation> OperationsUsing(SsaValueId value)
    {
        if (_ssaUses is null)
        {
            var map = new Dictionary<SsaValueId, List<SsaOperation>>();
            foreach (var block in _source.Blocks.Values)
            {
                foreach (var op in block.Operations)
                {
                    if (op.Opcode == MachineOpcode.Phi)
                    {
                        foreach (var phi in op.PhiInputs)
                        {
                            if (!map.TryGetValue(phi.Value, out var list))
                            {
                                map[phi.Value] = list = [];
                            }

                            if (!list.Contains(op))
                            {
                                list.Add(op);
                            }
                        }

                        continue;
                    }

                    foreach (var input in op.Inputs)
                    {
                        if (!map.TryGetValue(input, out var list))
                        {
                            map[input] = list = [];
                        }

                        if (!list.Contains(op))
                        {
                            list.Add(op);
                        }
                    }
                }
            }

            _ssaUses = map;
        }

        return _ssaUses.TryGetValue(value, out var ops) ? ops : [];
    }

    private bool Has64BitRegisterConsumer(SsaValueId value)
    {
        if (_has64BitConsumer.TryGetValue(value, out var cached))
        {
            return cached;
        }

        var visited = new HashSet<SsaValueId> { value };
        var worklist = new Queue<SsaValueId>();
        worklist.Enqueue(value);
        while (worklist.Count > 0)
        {
            var current = worklist.Dequeue();
            foreach (var op in OperationsUsing(current))
            {
                if (op.Opcode == MachineOpcode.Phi)
                {
                    if (op.PhiInputs.Any(phi => phi.Value == current)
                        && op.Outputs.Length == 1
                        && visited.Add(op.Outputs[0]))
                    {
                        if (_has64BitConsumer.TryGetValue(op.Outputs[0], out var knownOut) && knownOut)
                        {
                            _has64BitConsumer[value] = true;
                            return true;
                        }

                        worklist.Enqueue(op.Outputs[0]);
                    }

                    continue;
                }

                if (!op.Inputs.Contains(current))
                {
                    continue;
                }

                if (OperationBits(op) == 64)
                {
                    _has64BitConsumer[value] = true;
                    return true;
                }

                // `str w9, [x8]` / `ldr w9, [x8]` 的地址/64 位下标基址消费 64 位寄存器。
                if (op.Opcode is MachineOpcode.Load or MachineOpcode.Store)
                {
                    if (TryAttributeInt(op, "addressInput", out var addrIdx)
                        && addrIdx >= 0
                        && addrIdx < op.Inputs.Length
                        && op.Inputs[addrIdx] == current)
                    {
                        _has64BitConsumer[value] = true;
                        return true;
                    }

                    if (TryAttributeInt(op, "indexInput", out var idxPos)
                        && idxPos >= 0
                        && idxPos < op.Inputs.Length
                        && op.Inputs[idxPos] == current)
                    {
                        var opText = op.Attributes?.GetValueOrDefault("operand-text") ?? string.Empty;
                        if (!opText.Contains("sxtw", StringComparison.OrdinalIgnoreCase)
                            && !opText.Contains("uxtw", StringComparison.OrdinalIgnoreCase))
                        {
                            _has64BitConsumer[value] = true;
                            return true;
                        }
                    }
                }

                // `fmov d0, x8` 消费 64 位 GPR。
                if (op.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast
                    && op.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } moveText)
                {
                    var comma = moveText.IndexOf(',');
                    if (comma > 0
                        && moveText[..comma].TrimStart() is { Length: > 0 } dst && dst[0] is 'd' or 'D'
                        && moveText[(comma + 1)..].TrimStart() is { Length: > 0 } src && src[0] is 'x' or 'X')
                    {
                        _has64BitConsumer[value] = true;
                        return true;
                    }
                }

                if (op.Opcode == MachineOpcode.Return
                    && _methodModel.ReturnType is TypeConstraint.Integer { Width: 64 })
                {
                    _has64BitConsumer[value] = true;
                    return true;
                }

                if (op.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    if (_resolvers.Calls?.ResolveCall(_source, op) is { CanRewrite: true, Value: var callTarget })
                    {
                        var argIdx = op.Inputs.IndexOf(current);
                        var paramPos = callTarget.ArgumentInputIndices.IsDefault ? -1 : callTarget.ArgumentInputIndices.IndexOf(argIdx);
                        if (paramPos >= 0
                            && !callTarget.ParameterTypes.IsDefault
                            && paramPos < callTarget.ParameterTypes.Length
                            && callTarget.ParameterTypes[paramPos] is TypeConstraint.Integer { Width: 64 })
                        {
                            _has64BitConsumer[value] = true;
                            return true;
                        }
                    }
                    else if (_source.Values.TryGetValue(current, out var callArgVal)
                        && (_abi.CanonicalArgumentRegister(callArgVal.Variable) is not null
                            || (callArgVal.Variable.Length >= 2
                                && callArgVal.Variable[0] is 'x' or 'w'
                                && int.TryParse(callArgVal.Variable.AsSpan(1), out var gpr)
                                && gpr is >= 0 and <= 7)))
                    {
                        _has64BitConsumer[value] = true;
                        return true;
                    }
                }
            }
        }

        foreach (var node in visited)
        {
            _has64BitConsumer[node] = false;
        }

        return false;
    }

    private SemanticExpression UnaryInput(SsaOperation operation, string fallback)
    {
        if (operation.Inputs.Length != 1)
        {
            return Intrinsic(operation, fallback);
        }

        var preferred = FloatImmediateType(operation);
        var value = ValueCore(operation.Inputs[0], preferred);
        // `fmov w8, s0` 从逐 lane 的整数向量（`fcvtzs v0.2s`、`add v0.2s`）或整条重读的溅出值里取低位 lane 进整数寄存器：
        // 那条 lane 是 int，不按 float 定型——否则后面的 `scvtf s8, w8` 成了 float 到 float，`(float)(int)x` 被当成恒等并掉。
        if (IsLaneVectorScalarView(operation, 0))
        {
            var lane = CompoundLane(value, 0, operation.Evidence);
            return OutputType(operation) is TypeConstraint.Integer { Width: 32 } integer
                   && lane is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } read
                   && (value.Type is TypeConstraint.Integer
                       || IsIntegerLaneVector(operation.Inputs[0])
                       || Definition(operation.Inputs[0]) is { Opcode: MachineOpcode.Load })
                ? read with { Type = integer }
                : lane;
        }

        // `fmov s0, w1` 只搬 w1——低 32 位。x1 里若是更宽的值（按两枚寄存器传的结构体的前 8 字节、
        // 一次 8 字节读），搬进来的是它的第 0 条 32 位 lane，不是整颗值。
        if (preferred is TypeConstraint.Float { Width: 32 }
            && value is not SemanticExpression.Constant
            && WiderThanFourBytes(value.Type)
            && !NarrowAtEveryDefinition(operation.Inputs[0]))
        {
            return CompoundLane(value, 0, operation.Evidence);
        }

        // `mov w8, w21` 截断 64 位整数并清零高 32 位：保留显式 32 位截断，供后续 64 位消费或零扩展识别。
        if (preferred is null
            && OperationBits(operation) == 32
            && value is not SemanticExpression.Constant
            && value.Type is TypeConstraint.Integer { Width: > 32 })
        {
            var narrow = OutputType(operation) is TypeConstraint.Integer { Width: <= 32 } outInt
                ? outInt
                : new TypeConstraint.Integer(32, Signedness.Unsigned, operation.Evidence);
            return new SemanticExpression.Unary("truncate", value, narrow, operation.Evidence);
        }

        return value;
    }

    private static bool WiderThanFourBytes(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 32 } or TypeConstraint.Float { Width: > 32 } or TypeConstraint.ManagedValue;

    /// <summary>
    /// 到达这一读的每个机器定义写的都不超过 4 字节（<c>fmin s0, …</c>、<c>fcsel s0, …</c>、<c>ldr w8</c>、返回 float 的调用）：
    /// 低 32 位就是这颗值本身。φ 把同一寄存器上别处更宽的定义并进来时，合并出来的类型会被拉宽，那不是这一读的宽度。
    /// </summary>
    private bool NarrowAtEveryDefinition(SsaValueId id) =>
        PhiWeb.All(
            id,
            Definition,
            (source, definition) =>
                // 0 在任何宽度、任何一条 lane 上都是 0（movi d0, #0 写满 64 位也一样）。
                _source.Values.TryGetValue(source, out var value)
                && (value.Constant is 0UL
                    || definition is not null
                        && (value.Width is > 0 and <= 32 || Analyst.ProposalVerifier.WidthOf(Value(source).Type) is > 0 and <= 4)));

    /// <summary>
    /// <c>fmov</c> 搬进寄存器的位串是浮点编码，只有提升那一层知道；不在这里说清楚，
    /// <c>1f</c> 就会写成 <c>1065353216</c>。
    /// </summary>
    private static TypeConstraint? FloatImmediateType(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("float-immediate") is { } width
        && int.TryParse(width, out var bits)
            ? new TypeConstraint.Float(bits <= 16 ? 16 : bits <= 32 ? 32 : 64, operation.Evidence)
            : null;

    /// <summary>
    /// IEEE 754 <c>fneg</c> 精确符号位翻转：标量发成一元 <c>-x</c>，向量（.2s/.4s/.2d）按真实元素宽逐 lane 发成一元 <c>-lane</c>。
    /// </summary>
    private SemanticExpression LowerFloatNegate(SsaOperation operation)
    {
        if (operation.Inputs.Length != 1)
        {
            return Intrinsic(operation, "ssa.floatnegate");
        }

        if (TrySimdLaneCount(operation) is { } lanes && lanes > 1)
        {
            var evidence = operation.Evidence;
            var elementBytes = TryElementBytes(operation) is 8 ? 8 : 4;
            var elementBits = elementBytes * 8;
            var scalar = new TypeConstraint.Float(elementBits, evidence);
            var source = Value(operation.Inputs[0]);
            var packed = CoversLanes(source, lanes, elementBytes)
                ? source
                : new SemanticExpression.Constant(0UL, new TypeConstraint.Float(lanes * elementBits, evidence), evidence);
            for (var lane = 0; lane < lanes; lane++)
            {
                var laneExpr = TypedLane(CompoundLane(source, lane, evidence, elementBytes), elementBytes);
                var negated = new SemanticExpression.Unary("-", laneExpr, scalar, evidence);
                packed = InsertLane(packed, lane, negated, evidence, elementBytes == 8 ? 8 : 0);
            }

            return packed;
        }

        var operandType = OutputType(operation) is TypeConstraint.Float fp ? fp : null;
        var operand = LaneInput(operation, 0, operandType);
        return new SemanticExpression.Unary("-", operand, OutputType(operation), operation.Evidence);
    }

    private static int? TryElementBytes(SsaOperation operation)
    {
        if (int.TryParse(
                operation.Attributes?.GetValueOrDefault("element-width"),
                NumberStyles.Integer,
                CultureInfo.InvariantCulture,
                out var bits)
            && bits is 8 or 16 or 32 or 64)
        {
            return bits / 8;
        }

        return VectorFormatEvidence.Parse(operation.Attributes?.GetValueOrDefault("operand-text")) is var (bytes, _)
            ? bytes
            : null;
    }

    /// <summary>
    /// <c>fnmul Sd, Sn, Sm</c> 计算 <c>-(Sn * Sm)</c>（ARM ARM C7.2.155），不能直接落成 <c>Sn * Sm</c> 丢弃负号。
    /// </summary>
    private SemanticExpression LowerFloatMultiply(SsaOperation operation)
    {
        var product = Binary(operation, "*f");
        if (operation.Attributes?.GetValueOrDefault("mnemonic") == "fnmul")
        {
            return new SemanticExpression.Unary("-", product, product.Type, operation.Evidence);
        }

        return product;
    }

    /// <summary>
    /// 带舍入模式的标量浮点转整数（<c>fcvtms/u</c>、<c>fcvtps/u</c>、<c>fcvtns/u</c>、<c>fcvtas/u</c>）
    /// 不能压成截断向零的 <c>float_convert</c>；按 <c>arm64.&lt;mnemonic&gt;</c> 保留完整舍入与符号语义，
    /// 供 <see cref="FloatToIntSentinel"/>、<see cref="Structuring.StructuredUnityRoundingPass"/> 与发射器精确还原。
    /// </summary>
    private SemanticExpression LowerFloatConvert(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        if (operation.Inputs.Length == 1
            && operation.Attributes?.ContainsKey("simd-lanes") != true
            && mnemonic is "fcvtms" or "fcvtmu" or "fcvtps" or "fcvtpu" or "fcvtns" or "fcvtnu" or "fcvtas" or "fcvtau")
        {
            return new SemanticExpression.RuntimeIntrinsic(
                $"arm64.{mnemonic}",
                [Value(operation.Inputs[0])],
                OutputType(operation),
                operation.Evidence);
        }

        return Unary(operation, "float_convert");
    }

    private SemanticExpression LowerBitCast(SsaOperation operation)
    {
        if (operation.Inputs.Length == 1
            && operation.Outputs.Length == 1
            && operation.Attributes?.GetValueOrDefault("bitcast-kind") == "float-to-int"
            && InVectorRegister([operation.Inputs[0]]))
        {
            var outType = OutputType(operation);
            var outBits = outType is TypeConstraint.Integer intOut
                ? intOut.Width
                : _source.Values.TryGetValue(operation.Outputs[0], out var outVal)
                    ? outVal.Width
                    : 0;
            if (outBits is 32 or 64
                && IsIntegerLaneVector(operation.Inputs[0])
                && SimdElement(operation.Inputs[0], outBits, 0, 0) is { } laneZero)
            {
                return outType is TypeConstraint.Integer
                    && laneZero.Type is TypeConstraint.Integer laneInt
                    && laneInt.Width == outBits
                    && laneInt.Signedness != ((TypeConstraint.Integer)outType).Signedness
                    && ((TypeConstraint.Integer)outType).Signedness != Signedness.Unknown
                        ? new SemanticExpression.Unary("cast", laneZero, outType, operation.Evidence)
                        : laneZero;
            }
        }

        return Unary(operation, "bit_cast");
    }

    private SemanticExpression Unary(SsaOperation operation, string name)
    {
        // ARM64 的 fcvt / scvtf / ucvtf 常带着舍入模式、目的宽度这类立即数。
        // 那不是 C# 值，多出来的操作数若留成 ssa.float_convert leftover，
        // 源码里一次 `(float)i` 就会变成 Invoke。2020–6000 都是这个形状。
        if (operation.Inputs.Length >= 1 && IsNumericConvert(name))
        {
            if (LaneWiseConvert(operation, name) is { } converted)
            {
                return converted;
            }

            var convertMnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
            var convertInput = Value(operation.Inputs[0]);
            if (name == "float_convert" && convertMnemonic is "scvtf" or "ucvtf")
            {
                if (Definition(operation.Inputs[0]) is { Opcode: MachineOpcode.BitCast, Inputs.Length: 1 } bitCastDef
                    && bitCastDef.Attributes?.GetValueOrDefault("bitcast-kind") == "int-to-float")
                {
                    convertInput = Value(bitCastDef.Inputs[0]);
                }
                else
                {
                    convertInput = UnwrapIntBitCast(convertInput);
                }

                if (convertMnemonic == "ucvtf"
                    && convertInput.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: var uintBits })
                {
                    convertInput = new SemanticExpression.Unary(
                        "cast",
                        convertInput,
                        new TypeConstraint.Integer(uintBits, Signedness.Unsigned, operation.Evidence),
                        operation.Evidence);
                }
            }

            var conversion = new SemanticExpression.Unary(
                name,
                convertInput,
                OutputType(operation),
                operation.Evidence);
            return FixedPointBits(operation) is { } fbits
                ? FixedPoint(
                    conversion,
                    fbits,
                    FloatSourceWidth(operation) ?? (OutputType(operation) as TypeConstraint.Float)?.Width ?? 32,
                    convertMnemonic is "scvtf" or "ucvtf")
                : conversion;
        }

        return operation.Inputs.Length == 1
            ? new SemanticExpression.Unary(
                name,
                Value(operation.Inputs[0]),
                OutputType(operation),
                operation.Evidence)
            : Intrinsic(operation, $"ssa.{name}");
    }

    /// <summary>
    /// <c>sxtb / sxth / sxtw</c>（<c>uxtb / uxth</c>）只看源寄存器的低 8 / 16 / 32 位。只写成 <c>sign_extend(x)</c> 不记源宽度时，
    /// C# 里是 <c>(int)x</c>：<c>int a = (short)b</c> 的 sxth 成了 <c>(int)b</c>（错码），寄存器里打包的小结构体
    /// （sanandreas 的 <c>Range { short lower, higher }</c>）取低半字也认不出是 <c>lower</c>。操作数比源宽（或宽度说不清）时先截到源宽度。
    /// </summary>
    private SemanticExpression LowerExtend(SsaOperation operation, string name)
    {
        var extended = Unary(operation, name);
        var source = operation.Attributes?.GetValueOrDefault("mnemonic") switch
        {
            "sxtb" or "uxtb" => 8,
            "sxth" or "uxth" => 16,
            "sxtw" or "uxtw" => 32,
            _ => 0
        };
        if (source == 0 || extended is not SemanticExpression.Unary { Operand: var operand } unary)
        {
            return extended;
        }

        if (operand.Type is TypeConstraint.Integer { Width: var width } && width <= source)
        {
            if (name == "zero_extend"
                && operand is not SemanticExpression.Constant
                && operand.Type is TypeConstraint.Integer { Width: <= 32, Signedness: not Signedness.Unsigned } intOp
                && unary.Type is TypeConstraint.Integer { Width: > 32, Signedness: Signedness.Unsigned })
            {
                return unary with
                {
                    Operand = new SemanticExpression.Unary(
                        "cast",
                        operand,
                        new TypeConstraint.Integer(intOp.Width, Signedness.Unsigned, operation.Evidence),
                        operation.Evidence)
                };
            }

            return extended;
        }

        var narrow = new TypeConstraint.Integer(
            source,
            name == "sign_extend" ? Signedness.Signed : Signedness.Unsigned,
            operation.Evidence);
        return unary with { Operand = new SemanticExpression.Unary("truncate", operand, narrow, operation.Evidence) };
    }

    /// <summary>
    /// <c>.2s</c> / <c>.4s</c> 的整数 / 浮点互转（<c>fcvtzs</c>、<c>fcvtzu</c>、<c>scvtf</c>、<c>ucvtf</c>）逐元素作用（ARM ARM）：拆成每条 lane
    /// 一个标量转换再插回，与逐 lane 的比较 / 位选择同一套。clang 把两次 <c>(int)(scale * 20f)</c> 并成一条 <c>fcvtzs v0.2s</c> 时，
    /// 整颗写成一次转换的话，后面 il2cpp 的 <c>x == +Inf ? INT_MIN : (int)x</c> 守卫逐 lane 拆开后就对不上转换了哪个值。
    /// 定点形式（带 <c>#fbits</c>）每条 lane 同样按小数位还原（<see cref="FixedPoint"/>）；64 位元素不拆。
    /// </summary>
    private SemanticExpression? LaneWiseConvert(SsaOperation operation, string name)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        var (lanes, elementBytes) = text.Contains(".4s", StringComparison.Ordinal) ? (4, 4)
            : text.Contains(".2s", StringComparison.Ordinal) ? (2, 4)
            : text.Contains(".2d", StringComparison.Ordinal) ? (2, 8)
            : (0, 0);
        var fbits = FixedPointBits(operation);
        if (lanes == 0 || operation.Inputs.Length != (fbits is null ? 1 : 2) || mnemonic is not ("fcvtzs" or "fcvtzu" or "scvtf" or "ucvtf"))
        {
            return null;
        }

        var bits = elementBytes * 8;
        var evidence = operation.Evidence;
        TypeConstraint laneType = mnemonic switch
        {
            "fcvtzs" => new TypeConstraint.Integer(bits, Signedness.Signed, evidence),
            "fcvtzu" => new TypeConstraint.Integer(bits, Signedness.Unsigned, evidence),
            _ => new TypeConstraint.Float(bits, evidence)
        };
        var input = Value(operation.Inputs[0]);
        SemanticExpression packed = new SemanticExpression.Constant(
            0UL,
            PackedVectorType(
                lanes * bits,
                laneType is TypeConstraint.Integer,
                laneType is TypeConstraint.Integer i ? i.Signedness : Signedness.Unknown,
                evidence),
            evidence);
        var isIntToFloat = mnemonic is "scvtf" or "ucvtf";
        for (var lane = 0; lane < lanes; lane++)
        {
            SemanticExpression sourceLane;
            if (isIntToFloat && SimdElement(operation.Inputs[0], bits, lane, 0) is { } simdElem)
            {
                sourceLane = UnwrapIntBitCast(simdElem);
                if (mnemonic == "ucvtf"
                    && sourceLane.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: var uintBits })
                {
                    sourceLane = new SemanticExpression.Unary(
                        "cast",
                        sourceLane,
                        new TypeConstraint.Integer(uintBits, Signedness.Unsigned, evidence),
                        evidence);
                }
                else if (mnemonic == "scvtf")
                {
                    if (sourceLane is SemanticExpression.Unary { Operator: "truncate", Operand: var truncInner }
                        && truncInner.Type is TypeConstraint.Integer { Signedness: Signedness.Signed, Width: var innerBits }
                        && innerBits == bits)
                    {
                        sourceLane = truncInner;
                    }
                    else if (sourceLane.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var signedBits })
                    {
                        sourceLane = new SemanticExpression.Unary(
                            "cast",
                            sourceLane,
                            new TypeConstraint.Integer(signedBits, Signedness.Signed, evidence),
                            evidence);
                    }
                }
            }
            else
            {
                sourceLane = elementBytes == 8
                    ? InputLane(input, lane, evidence, 8)
                    : WordLane(CompoundLane(input, lane, evidence));
                if (isIntToFloat)
                {
                    sourceLane = UnwrapIntBitCast(sourceLane);
                }
            }

            var converted = new SemanticExpression.Unary(name, sourceLane, laneType, evidence);
            packed = InsertLane(
                packed,
                lane,
                fbits is { } fixedBits ? FixedPoint(converted, fixedBits, bits, isIntToFloat) : converted,
                evidence,
                elementBytes == 8 ? 8 : 0);
        }

        return packed;
    }

    private static SemanticExpression UnwrapIntBitCast(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "bit_cast", Operand: var inner }
            && inner.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedValue
            ? inner
            : expression;

    /// <summary>
    /// 定点形式的整数 / 浮点互转（ARM ARM：SCVTF / UCVTF / FCVTZS / FCVTZU 的 fixed-point 编码，标量与向量）多一个 <c>#fbits</c>：
    /// 整数一侧是带 fbits 位二进制小数的定点数。它不是舍入模式之类的附加信息，是值的一部分。
    /// </summary>
    private int? FixedPointBits(SsaOperation operation) =>
        operation.Inputs.Length == 2
        && operation.Attributes?.GetValueOrDefault("mnemonic") is "scvtf" or "ucvtf" or "fcvtzs" or "fcvtzu"
        && ConstantOf(operation.Inputs[1]) is { } fbits and >= 1 and <= 64
            ? (int)fbits
            : null;

    /// <summary>
    /// 把一次转换按定点小数位写全：转成浮点的再除以 2^fbits（<c>scvtf s3, w10, #1</c> 是 <c>(float)w10 / 2f</c>），转成整数的先乘 2^fbits
    /// （<c>fcvtzs w0, s0, #4</c> 是 <c>(int)(s0 * 16f)</c>）。clang 把源码里除以 / 乘以 2 的幂并进了转换（trench LTBezier.map 二分查找的
    /// <c>low + (int)((high - low) / 2.0f)</c>），丢掉这一除就是 <c>low + (high - low)</c>。2 的幂的乘除在浮点里是精确的（整数转来的值
    /// 除下去不会落进次正规，乘上去溢出时两边一样饱和），结果与指令那一次舍入相同。<paramref name="floatWidth"/> 是浮点一侧的宽度，
    /// 方向（<paramref name="toFloat"/>）取自助记符，不看定出来的类型。
    /// </summary>
    private static SemanticExpression FixedPoint(SemanticExpression.Unary conversion, int fbits, int floatWidth, bool toFloat)
    {
        var evidence = conversion.Evidence;
        var floating = new TypeConstraint.Float(floatWidth == 64 ? 64 : 32, evidence);
        var scale = new SemanticExpression.Constant(
            floating.Width == 64 ? Math.ScaleB(1.0, fbits) : MathF.ScaleB(1f, fbits),
            floating,
            evidence);
        return toFloat
            ? new SemanticExpression.Binary("/f", conversion, scale, floating, evidence)
            : conversion with { Operand = new SemanticExpression.Binary("*f", conversion.Operand, scale, floating, evidence) };
    }

    /// <summary>指令读的浮点源寄存器视图的宽度（升层记的 <c>fp-source-width</c>：s 是 32、d 是 64）；源是整数时没有。</summary>
    private static int? FloatSourceWidth(SsaOperation operation) =>
        int.TryParse(operation.Attributes?.GetValueOrDefault("fp-source-width"), out var width) ? width : null;

    /// <summary>
    /// 第 <paramref name="index"/> 个输入在指令里写成标量视图 <c>sN</c>（<c>fmov w8, s2</c>），而它的值是按 lane 拼出来的向量：
    /// 标量视图读的是低位那条 32 位 lane（ARM ARM 的 SIMD&amp;FP 寄存器视图），不是整颗。只写过 lane 0 的寄存器本身就是那个标量。
    /// </summary>
    private bool IsLaneVectorScalarView(SsaOperation operation, int index)
    {
        var registers = (operation.Attributes?.GetValueOrDefault("operand-text") ?? "")
            .Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
        return index < operation.Inputs.Length
            && registers.Length > index + 1
            && registers[index + 1] is { Length: >= 2 } view
            && view[0] == 's'
            && view[1..].All(char.IsAsciiDigit)
            && Definition(operation.Inputs[index]) is { } definition
            && (IsLaneTuple(definition) && !NarrowAtEveryDefinition(operation.Inputs[index])
                // 读进来超过 4 字节（`ldr q0, [sp]` 重读一整条溅出去的向量）：s 视图仍只是低 32 位。读点定出来的类型不算宽度。
                || definition.Opcode == MachineOpcode.Load && AccessSize(definition) > 4
                // 汇合处的 φ（`cbnz` 之后一路是 `ldp q3, q0, [sp]` 重读的 Vector2）：有一路是上面两种、又不是每一路都窄，s 视图同样是 lane 0。
                || definition.Opcode == MachineOpcode.Phi
                    && !NarrowAtEveryDefinition(operation.Inputs[index])
                    && WideAtSomeDefinition(operation.Inputs[index]));
    }

    /// <summary>值的相等网（<see cref="PhiWeb"/>）里有没有一个来源是按 lane 拼出来的向量、或宽于 4 字节的读。</summary>
    private bool WideAtSomeDefinition(SsaValueId id) =>
        PhiWeb.Sources(id, Definition) is { IsDefault: false } sources
        && sources.Any(source => Definition(source) is { } definition
            && (IsLaneTuple(definition) || definition.Opcode == MachineOpcode.Load && AccessSize(definition) > 4));

    /// <summary>
    /// 没有单独建模的标量浮点指令（<c>fabs s8, s0</c>、<c>fmaxnm s0, s1, s2</c>、<c>frintm s0, s1</c>）只读源寄存器的 s 视图——整颗向量值的低 32 位 lane
    /// （ARM ARM 的 SIMD&amp;FP 寄存器视图，与 <see cref="IsLaneVectorScalarView"/> 同一判据）：源是按 lane 拼出来的向量、或比 4 字节宽的重读
    /// （<c>ldp q3, q0, [sp]</c> 把溅出去的 Vector2 读回来）时，实参写成那条 lane。以前整颗交进去，后面按 64 位定型认成 <c>Math.Abs(double)</c>
    /// 再取 <c>.x</c>（spine ScaleTimeline.Apply 的 <c>Math.Abs((double)vector2).x</c>）。只认操作数按书写次序就是输入次序的单 / 双源运算。
    /// </summary>
    private SemanticExpression.RuntimeIntrinsic WithScalarViews(SemanticExpression.RuntimeIntrinsic intrinsic, SsaOperation operation, string mnemonic)
    {
        // 视图按书写的源寄存器认（`s0` 是标量视图，`v0.2s` 是向量）；这几条在升层没有记 fp-source-width。
        if (mnemonic is not ("fabs" or "fneg" or "fsqrt" or "fmax" or "fmin" or "fmaxnm" or "fminnm" or "fabd"
                or "frinta" or "frinti" or "frintm" or "frintn" or "frintp" or "frintx" or "frintz"))
        {
            return intrinsic;
        }

        var arguments = intrinsic.Arguments;
        for (var index = 0; index < operation.Inputs.Length && index < arguments.Length; index++)
        {
            if (IsLaneVectorScalarView(operation, index))
            {
                // s 视图是 4 字节：记进读宽，按 lane 解的那一层才知道这是一颗更宽的值的低 4 字节，不是它本身（广播 / 整颗聚合）。
                var lane = CompoundLane(arguments[index], 0, operation.Evidence);
                arguments = arguments.SetItem(
                    index,
                    lane is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", AccessWidth: 0 } part ? part with { AccessWidth = 4 } : lane);
            }
        }

        return arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
    }

    /// <summary>这条定义的结果是按 32/64 位 lane 拼出来的向量：逐 lane 的 SIMD 比较 / 位选择、带 lane 数的 SIMD 算术、lane 插入。</summary>
    private bool IsLaneTuple(SsaOperation definition) =>
        LaneWiseSimdShape(definition).Lanes > 0
        || TrySimdLaneCount(definition) is not null
        || definition.Attributes?.GetValueOrDefault("vector-insert") == "true"
        || ShiftedLanes(definition) is not null;

    private static bool IsNumericConvert(string name) =>
        name is "float_convert"
            or "int_convert"
            or "uint_convert"
            or "cast"
            or "sign_extend"
            or "zero_extend"
            or "truncate"
            or "bit_cast";

    private SemanticExpression Binary(SsaOperation operation, string name)
    {
        // fcmp s0, #0.0 常常只抬出寄存器一侧，#0 被当成隐式操作数。
        // 落成 ssa.floatcompare(x) 之后条件码折叠看不见右操作数，源码里的
        // `x <= 0f` 就变成 arm64.condition.le(ssa.floatcompare(x))。
        if (operation.Inputs.Length == 1 && name is "compare" or "compare.f")
        {
            var floatWidth = name == "compare.f" && FloatSourceWidth(operation) is 64 ? 64 : 32;
            var compared = ValueCore(
                operation.Inputs[0],
                name == "compare.f"
                    ? new TypeConstraint.Float(floatWidth, operation.Evidence)
                    : null);
            return new SemanticExpression.Binary(
                name,
                compared,
                new SemanticExpression.Constant(
                    name == "compare.f" ? (floatWidth == 64 ? (object)0.0 : 0f) : 0L,
                    name == "compare.f"
                        ? new TypeConstraint.Float(floatWidth, operation.Evidence)
                        : new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
                    operation.Evidence),
                OutputType(operation),
                operation.Evidence);
        }

        if (operation.Inputs.Length != 2)
        {
            return Intrinsic(
                operation,
                $"ssa.{operation.Opcode.ToString().ToLowerInvariant()}");
        }

        // 浮点运算的两侧就是浮点：立即数在寄存器里只是一串位，不按结果类型解读就会写成
        // `1123024896UL` 这种读不出含义的东西，而它其实是 `119f`。
        var operand = name is "+f" or "-f" or "*f" or "/f"
                      && OutputType(operation) is TypeConstraint.Float float32
            ? float32
            : null;
        if (name is "+f" or "-f" or "*f" or "/f"
            && TrySimdLaneCount(operation) is { } lanes
            && lanes > 1)
        {
            return PackedFloatBinary(operation, name, lanes);
        }

        if (name is "+" or "-" or "*" && PackedIntegerBinary(operation, name) is { } packedIntegers)
        {
            return packedIntegers;
        }

        var left = LaneInput(operation, 0, operand);
        var right = LaneInput(operation, 1, operand);
        // 寄存器里放的是对象引用或 byref 时，机器层的加减是指针算术（基址 + 字段偏移），
        // C# 里没有 `object + long`。发成显式的地址计算，别造出编译不过的表达式；
        // 真正该做的是把它认成字段访问，那要等 ResolveField 覆盖到这条路径。
        //
        // 值类型（含按值传递的枚举）的加减是整数运算。C# 编译器会把连续枚举
        // switch 收成 `(uint)(e - first) > span`，那必须写成减法，不能当成指针。
        // 写 W 寄存器的加减（`subs w26, w8, #1`）结果只有 32 位，装不下地址：操作数的类型说它是引用，那是类型被别处串过来了
        // （汇合局部同时收了元素地址与 `ldr w8` 读出的长度），仍是整数运算。
        if (name is "+" or "-"
            && OperationBits(operation) == _abi.PointerBits
            && (IsAddressOperand(left.Type) || IsAddressOperand(right.Type)))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name == "+" ? "ptr.add" : "ptr.subtract",
                [left, right],
                PointerArithmeticType(name, left, right, OutputType(operation)),
                operation.Evidence);
        }

        // ARM64（ARM ARM C1.2.4）：64 位通用寄存器算术/移位读由 32 位 W 指令写的寄存器时，高 32 位已硬件清零；
        // 若不显式零扩展，C# 按有符号 int→long 符号扩展会污染高 32 位（仅标量整数运算，不触碰地址/浮点/比较）。
        if (_abi.ImplicitZeroExtend32To64
            && OperationBits(operation) == 64
            && WritesGeneralPurposeRegister(operation)
            && name is "+" or "-" or "*" or "/" or "/u" or "<<" or ">>" or ">>u")
        {
            left = ZeroExtend32BitRegisterWrite(operation.Inputs[0], left, operation.Evidence);
            if (name is not ("<<" or ">>" or ">>u"))
            {
                right = ZeroExtend32BitRegisterWrite(operation.Inputs[1], right, operation.Evidence);
            }
        }

        if (name == "compare")
        {
            (left, right) = CompareOperands(operation, left, right);
        }

        if (name == "-f" && operation.Attributes?.GetValueOrDefault("mnemonic") == "fneg")
        {
            return new SemanticExpression.Unary(
                "-",
                right,
                OutputType(operation),
                operation.Evidence);
        }

        return new SemanticExpression.Binary(
            name,
            left,
            right,
            OutputType(operation),
            operation.Evidence);
    }

    /// <summary>
    /// 标量浮点把 SIMD 寄存器的指定 lane 当操作数：<c>fmul s1, s12, v6.s[1]</c>
    /// 是 <c>s12 * v6[1]</c>，不是整颗 v6。
    /// </summary>
    private SemanticExpression LaneInput(
        SsaOperation operation,
        int index,
        TypeConstraint? preferred)
    {
        var value = ValueCore(operation.Inputs[index], preferred);
        if (operation.Attributes?.GetValueOrDefault($"input-lane-{index}") is { } text
            && int.TryParse(text, out var lane)
            && lane >= 0)
        {
            var laneBytes = preferred is TypeConstraint.Float { Width: 64 } ? 8 : 4;
            // fmul v4.2s, v6.2s, v18.s[0]：v18 由只写 32 位的指令（fcsel s18）定义时，第 0 条 lane 就是它。
            return lane == 0 && laneBytes == 4 && NarrowAtEveryDefinition(operation.Inputs[index])
                ? value
                : TypedLane(CompoundLane(value, lane, operation.Evidence, laneBytes), laneBytes);
        }

        // 标量 fadd/fsub/fmul/fdiv 的操作数是 sN：只读 vN 的第 0 条 32 位 lane。
        // ldp q 把整颗 128 位定义成同一个 vN，不切开就会把整颗向量拿去减；fmov d1, x2 搬进来的两条 lane
        // 被 SSA 定成 i64 也一样——看的是宽度，不是类型。
        if (preferred is TypeConstraint.Float { Width: 32 }
            && (value.Type is TypeConstraint.Float { Width: > 32 } || value.Type is TypeConstraint.Integer { Width: > 32 })
            && TrySimdLaneCount(operation) is null
            && !NarrowAtEveryDefinition(operation.Inputs[index]))
        {
            return CompoundLane(value, 0, operation.Evidence);
        }

        return value;
    }

    /// <summary>
    /// <c>fmul v1.2s, v6.2s, v0.s[0]</c> / <c>fadd v1.2d, v1.2d, v0.2d</c> 是按元素宽（32 位 .2s/.4s 或 64 位 .2d）逐 lane 运算，
    /// 右操作数按索引广播时同理。结果按真实元素宽插回对应 lane，后面按宽度拆成 .x/.y 或双精度字段。
    /// </summary>
    private SemanticExpression PackedFloatBinary(
        SsaOperation operation,
        string name,
        int lanes)
    {
        var evidence = operation.Evidence;
        var elementBytes = TryElementBytes(operation) is 8 ? 8 : 4;
        var elementBits = elementBytes * 8;
        var scalar = new TypeConstraint.Float(elementBits, evidence);
        var isNegate = name == "-f" && operation.Attributes?.GetValueOrDefault("mnemonic") == "fneg";
        var left = Value(operation.Inputs[0]);
        var right = Value(operation.Inputs[1]);
        var broadcast = operation.Attributes?.ContainsKey("input-lane-1") == true
            ? LaneInput(operation, 1, scalar)
            : null;
        // 第一个操作数当底，结果才跟着定成它的类型（Vector2 / Vector4 / Color / 双 double 值类型），打包才认得出是整颗运算。但只算了它的前几条 lane 时不能这样：
        // `ldur d3, [x0, #4]` 读 Vector3 的 x、y，`.2s` 的差只有两条 lane、高位清零（ARM ARM），定成 Vector3 后面按字段拼 lane 全错位。
        // `fneg v.2s, vn.2s` 升层带隐式零操作数，真正的操作数在 right，且 IEEE 754 语义是一元取负 `-x`（±0 符号位翻转，不同于 `0f - x`）。
        var basis = isNegate ? right : left;
        var packed = CoversLanes(basis, lanes, elementBytes)
            ? basis
            : new SemanticExpression.Constant(0UL, new TypeConstraint.Float(lanes * elementBits, evidence), evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            var rightLane = broadcast ?? TypedLane(CompoundLane(right, lane, evidence, elementBytes), elementBytes);
            SemanticExpression product;
            if (isNegate)
            {
                product = new SemanticExpression.Unary("-", rightLane, scalar, evidence);
            }
            else
            {
                var leftLane = TypedLane(CompoundLane(left, lane, evidence, elementBytes), elementBytes);
                product = new SemanticExpression.Binary(
                    name,
                    leftLane,
                    rightLane,
                    scalar,
                    evidence);
            }

            packed = InsertLane(packed, lane, product, evidence, elementBytes == 8 ? 8 : 0);
        }

        return packed;
    }

    /// <summary><c>.2s</c> / <c>.4s</c> / <c>.2d</c> 运算读的 lane 宽度明确（4 或 8 字节一条）：记在读上，后面不用再从下标猜 lane 宽。</summary>
    private static SemanticExpression WordLane(SemanticExpression lane) => TypedLane(lane, 4);

    private static SemanticExpression TypedLane(SemanticExpression lane, int elementBytes) =>
        lane is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } read ? read with { AccessWidth = elementBytes } : lane;

    /// <summary>值类型的操作数放得进这几条 lane（<c>.2s</c> 的 Vector2，<c>.4s</c> 的 Vector3 / Vector4 / Color，<c>.2d</c> 的双 double 结构体）：这次运算算的是它的每个分量。</summary>
    private bool CoversLanes(SemanticExpression operand, int lanes, int elementBytes = 4) =>
        operand.Type is TypeConstraint.ManagedValue { Type: var type }
        && _resolvers.Fields is IInstanceFieldLookup fields
        && fields.UnboxedInstanceSize(type, _source.Method.DeclaringType) is { } size
        && size <= lanes * elementBytes;

    /// <summary>
    /// <c>add v0.2s, v1.2s, v0.2s</c> / <c>add v0.2d, v0.2d, v1.2d</c> 这类 32/64 位元素的整数向量算术逐元素作用（ARM ARM），
    /// 与逐 lane 浮点算术同一套：按排列的元素宽拆成每条 lane 一个 32/64 位整数运算再插回。
    /// clang 把两个相邻 int 或 long 字段的自增/运算并进一条 <c>.2s</c>/<c>.2d</c> 时，整颗写成一次 <c>+</c> 后面就取不出 lane。
    /// </summary>
    private SemanticExpression? PackedIntegerBinary(SsaOperation operation, string name)
    {
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        var elementBytes = TryElementBytes(operation) is (4 or 8) and var eb ? eb : 0;
        var lanes = TrySimdLaneCount(operation) is (2 or 4) and var sl ? sl : 0;
        if ((elementBytes == 0 || lanes == 0)
            && VectorFormatEvidence.Parse(text) is (4 or 8, 2 or 4) parsed)
        {
            (elementBytes, lanes) = parsed;
        }

        if (lanes == 0
            || elementBytes == 0
            || operation.Inputs.Length != 2
            || TrySimdLaneCount(operation) is null
            || operation.Attributes?.ContainsKey("input-lane-1") == true)
        {
            return null;
        }

        var evidence = operation.Evidence;
        var elementBits = elementBytes * 8;
        var element = new TypeConstraint.Integer(elementBits, Signedness.Unknown, evidence);
        var left = Value(operation.Inputs[0]);
        var right = Value(operation.Inputs[1]);
        SemanticExpression packed = new SemanticExpression.Constant(
            0UL,
            new TypeConstraint.Integer(lanes * elementBits, Signedness.Unknown, evidence),
            evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            packed = InsertLane(
                packed,
                lane,
                new SemanticExpression.Binary(
                    name,
                    IntegerLane(left, lane, evidence, elementBytes),
                    IntegerLane(right, lane, evidence, elementBytes),
                    element,
                    evidence),
                evidence,
                elementBytes == 8 ? 8 : 0);
        }

        return packed;
    }

    /// <summary>整数向量的第 <paramref name="lane"/> 条 32/64 位 lane：取 lane 的读按整数定型（<see cref="CompoundLane"/> 默认按 float）。</summary>
    private SemanticExpression IntegerLane(SemanticExpression value, int lane, EvidenceSet evidence, int elementBytes = 4)
    {
        var part = InputLane(value, lane, evidence, elementBytes);
        var element = new TypeConstraint.Integer(elementBytes * 8, Signedness.Unknown, evidence);
        return part switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } read =>
                read with { Type = element, AccessWidth = elementBytes },
            SemanticExpression.Constant { Value: 0f or 0d } => new SemanticExpression.Constant(0L, element, evidence),
            _ => part
        };
    }

    private static int? TrySimdLaneCount(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("simd-lanes") is { } text
        && int.TryParse(text, out var lanes)
        && lanes > 1
            ? lanes
            : null;

    private SemanticExpression CompoundLane(
        SemanticExpression value,
        int lane,
        EvidenceSet evidence,
        int elementBytes = 4)
    {
        var elementBits = elementBytes * 8;
        // 寄存器比标量宽的值（`fmul v1.2s` 的积定成了 f32）第 0 条 lane 只是低 4/8 字节，不是整颗值。
        if (lane == 0
            && value.Type is TypeConstraint.Float { Width: var scalarBits }
            && scalarBits == elementBits
            && !(value is SemanticExpression.Local local && RegisterWiderThanScalar(new SsaValueId(local.Id), value.Type)))
        {
            return value;
        }

        if (WideFieldLane(value, lane, evidence, elementBytes) is { } adjacent)
        {
            return adjacent;
        }

        // 诊断（默认关，IL2CPP_TRACE_LANE=1）：lane 兜底分支上"基址真身"是什么。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1")
        {
            var described = value.ToString() ?? "";
            if (described.Length > 90)
            {
                described = described[..90];
            }

            Console.Error.WriteLine(
                $"[lane] {_source.Method} lane={lane} baseType={value.Type}"
                + $" exprClass={value.GetType().Name} base={described}");
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEMEMBER") == "1")
        {
            _ = LaneMember(value, lane, evidence);   // 只为打印，结果丢弃（不改语义）
        }

        // 取 lane 之前先问一句：这个值是不是**每条 lane 都等于同一个标量**（splat 链）？
        // 是的话第 k 条 lane 就是那个标量，而且元素类型是标量自己的（int / long 向量的 lane 不是 float）。
        // 广播出来的标量和 lane 一样宽：8 字节的值（ldr d 读进来的两个 float）不会是 4 字节 lane 的广播，它的 lane k 是第 k 段位。
        if (FoldLaneRead(value) is { } foldedLane
            && Analyst.ProposalVerifier.WidthOf(foldedLane.Type) is > 0 and var foldedBytes
            && foldedBytes <= elementBytes)
        {
            return foldedLane;
        }

        var index = new SemanticExpression.Constant(
            (long)lane,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            LoadUnknownTrace.Name("LoadSubpiece", "load.compound_part"),
            [value, index],
            new TypeConstraint.Float(elementBits, evidence),
            evidence)
        {
            AccessWidth = elementBytes == 8 ? 8 : 0
        };
    }

    /// <summary>
    /// <c>ldr d1, [x19, #0x30]</c> / <c>ldr q0, [x19, #0x20]</c> 一次读进两个相邻 32 位（float/int）或 64 位（double/long）字段：
    /// 降层按起点解成第一个字段，宽度记在证据里。第 k 条 lane 是起点 + elementBytes * k 处的同宽字段，不是第一个字段的广播。
    /// 落在别的类型或空隙上就不认，留给通用的 lane 读。
    /// </summary>
    private SemanticExpression? WideFieldLane(SemanticExpression value, int lane, EvidenceSet evidence, int elementBytes = 4)
    {
        var field = value as SemanticExpression.Field;
        if (field is null
            && value is SemanticExpression.Local local
            && !_wideFieldReads.TryGetValue(local.Id, out field))
        {
            _wideFieldReads.TryGetValue(Representative(new SsaValueId(local.Id)).Id, out field);
        }

        if (lane < 0
            || field is null
            || WideAccessEvidence.Read(field.Evidence) is not { } read
            || (long)elementBytes * lane >= read.Width)
        {
            return null;
        }

        var elementBits = elementBytes * 8;
        bool MatchesLaneType(TypeConstraint memberType) =>
            memberType is TypeConstraint.Float { Width: var fw } && fw == elementBits
            || memberType is TypeConstraint.Integer { Width: var iw } && iw == elementBits
            || memberType is TypeConstraint.Enum { Underlying.Width: var ew } && ew == elementBits;

        // 静态字段同理：klass->static_fields 里相邻的两个同宽标量字段。
        if (field.IsStatic)
        {
            return _resolvers.Fields is IStaticFieldLookup statics
                && statics.FindStaticField(field.Key.DeclaringType, read.Offset + (long)elementBytes * lane) is { } staticMember
                && MatchesLaneType(staticMember.Type)
                    ? new SemanticExpression.Field(staticMember.Key, null, true, staticMember.Type, evidence)
                    : null;
        }

        if (field.Receiver is not { } receiver)
        {
            return null;
        }

        var owner = receiver.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: { } valueType } => valueType,
            _ => field.Key.DeclaringType
        };
        return _resolvers.Fields?.FindInstanceField(owner, read.Offset + (long)elementBytes * lane, _source.Method.DeclaringType) is { } member
            && MatchesLaneType(member.Type)
            ? new SemanticExpression.Field(member.Key, receiver, false, member.Type, evidence)
            : null;
    }

    /// <summary>
    /// lane 级运算（逐 lane 作用，lane 一致时等价于标量运算）。比较类不在内：
    /// 结果是掩码，折成标量会把语义换掉。
    /// </summary>
    private SemanticExpression? LaneMember(
        SemanticExpression aggregate,
        int lane,
        EvidenceSet evidence)
    {
        var owner = aggregate.Type switch
        {
            TypeConstraint.ManagedReference managed => managed.Type,
            TypeConstraint.ManagedValue managed => managed.Type,
            TypeConstraint.ManagedByRef managed => managed.Type,
            _ => null
        };
        // 诊断（默认关，IL2CPP_TRACE_LANEMEMBER=1）：看清 lane→成员为什么没命中。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEMEMBER") == "1")
        {
            var probeHit = owner is null || lane < 0
                ? null
                : _resolvers.Fields?.FindInstanceField(
                    owner.Value,
                    4L * lane,
                    _source.Method.DeclaringType);
            Console.Error.WriteLine(
                $"[lanemember] {_source.Method} lane={lane}"
                + $" owner={owner?.ToString() ?? "-"}"
                + $" offset={4L * lane} hit={probeHit?.ToString() ?? "null"}");
        }

        if (owner is null
            || lane < 0
            || _resolvers.Fields?.FindInstanceField(
                owner.Value,
                4L * lane,
                _source.Method.DeclaringType) is not { } member)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
            {
                Console.Error.WriteLine(
                    $"[lane] type={aggregate.Type} lane={lane}"
                    + $" owner={(owner is { } key ? key.ToString() : "-")} -> miss");
            }

            return null;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
        {
            Console.Error.WriteLine($"[lane] owner={owner.Value} lane={lane} -> {member.Key}");
        }

        return new SemanticExpression.Field(
            member.Key,
            aggregate,
            false,
            new TypeConstraint.Float(32, evidence),
            evidence);
    }

    /// <summary><c>mov v0.s[0], v3.s[0]</c> 取的也只是一条 lane：源寄存器是整颗向量时和取别的 lane 一样写出来；写 sN 的标量本身就是那一条。</summary>
    private static bool WiderThanElement(TypeConstraint source, SsaOperation operation) =>
        int.TryParse(operation.Attributes?.GetValueOrDefault("element-width"), out var bits)
        && bits is 32 or 64
        && (source is TypeConstraint.ManagedValue || source is TypeConstraint.Float { Width: var width } && width > bits);

    private static TypeConstraint PackedVectorType(int totalBits, bool isInteger, Signedness signedness, EvidenceSet evidence) =>
        isInteger
            ? new TypeConstraint.Integer(totalBits, signedness, evidence)
            : new TypeConstraint.Float(totalBits, evidence);

    private static SemanticExpression InsertLane(
        SemanticExpression aggregate,
        int lane,
        SemanticExpression value,
        EvidenceSet evidence,
        int elementBytes = 0)
    {
        var index = new SemanticExpression.Constant(
            (long)lane,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            "insert.compound_part",
            [aggregate, index, value],
            aggregate.Type,
            evidence)
        {
            AccessWidth = elementBytes
        };
    }

    /// <summary>
    /// <c>msub xd, xn, xm, xa</c> 是 <c>xa - xn * xm</c>；<c>mneg xd, xn, xm</c> 是 <c>-(xn * xm)</c>。
    /// </summary>
    private SemanticExpression LowerSubtract(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        if (mnemonic is "mneg" or "smnegl" or "umnegl"
            && operation.Inputs.Length == 2)
        {
            var type = OutputType(operation);
            var negatedProduct = mnemonic switch
            {
                "smnegl" => SignedLongMultiply(operation),
                "umnegl" => UnsignedLongMultiply(operation),
                _ => new SemanticExpression.Binary(
                    "*",
                    Value(operation.Inputs[0]),
                    Value(operation.Inputs[1]),
                    type,
                    operation.Evidence)
            };
            return new SemanticExpression.Unary(
                "-",
                negatedProduct,
                type,
                operation.Evidence);
        }

        if (operation.Inputs.Length < 3)
        {
            return Binary(operation, "-");
        }

        var product = mnemonic switch
        {
            "smsubl" => SignedLongMultiply(operation),
            "umsubl" => UnsignedLongMultiply(operation),
            _ => new SemanticExpression.Binary(
                "*",
                Value(operation.Inputs[0]),
                Value(operation.Inputs[1]),
                OutputType(operation),
                operation.Evidence)
        };
        return new SemanticExpression.Binary(
            "-",
            Value(operation.Inputs[2]),
            product,
            OutputType(operation),
            operation.Evidence);
    }

    private SemanticExpression LowerRotateRight(SsaOperation operation) =>
        GeneralRegisterWidth(Intrinsic(operation, "arm64.ror"), operation, "ror");

    /// <summary>
    /// <c>madd xd, xn, xm, xa</c> 是 <c>xa + xn * xm</c>。三条输入时按乘加展开，
    /// 两条仍是普通乘法。
    /// </summary>
    private SemanticExpression LowerMultiply(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        if (operation.Inputs.Length == 2 && mnemonic == "umull")
        {
            return UnsignedLongMultiply(operation);
        }

        // 仅当结果明确用于指针寻址（基址是托管引用/指针，或所有消费者都是地址加减/内存访问）且步长是小常量时，
        // 才省略 64 位宽乘的显式强转以便下游数组步长识别；普通整数运算（如 `(long)seconds * 1000`）绝不能截断成 32 位乘。
        var hasSmallConstant = operation.Inputs.Take(2).Any(input => ConstantThroughCopies(input) is >= 1 and <= 0xFFFF);
        var isAddressStride = (operation.Inputs.Length >= 3 && IsAddressOperand(Value(operation.Inputs[2]).Type))
            || (hasSmallConstant && operation.Outputs.Length > 0 && IsUsedOnlyAsAddressOffset(operation.Outputs[0]));
        if (operation.Inputs.Length == 2 && mnemonic == "smull" && !isAddressStride)
        {
            return SignedLongMultiply(operation);
        }

        if (operation.Inputs.Length < 3)
        {
            return Binary(operation, "*");
        }

        var product = mnemonic switch
        {
            "smaddl" when !isAddressStride => SignedLongMultiply(operation),
            "umaddl" when !isAddressStride => UnsignedLongMultiply(operation),
            _ => new SemanticExpression.Binary(
                "*",
                Value(operation.Inputs[0]),
                Value(operation.Inputs[1]),
                OutputType(operation),
                operation.Evidence)
        };
        return new SemanticExpression.Binary(
            "+",
            Value(operation.Inputs[2]),
            product,
            OutputType(operation),
            operation.Evidence);
    }

    private bool IsUsedOnlyAsAddressOffset(SsaValueId value)
    {
        var anyUse = false;
        foreach (var block in _source.Blocks.Values)
        {
            foreach (var op in block.Operations)
            {
                if (!op.Inputs.Contains(value))
                {
                    continue;
                }

                anyUse = true;
                if (op.Opcode is MachineOpcode.Load or MachineOpcode.Store or MachineOpcode.Address)
                {
                    continue;
                }

                if (op.Opcode is MachineOpcode.Add or MachineOpcode.Subtract
                    && op.Inputs.Length == 2
                    && op.Inputs.Any(other => other != value && IsAddressOperand(Value(other).Type)))
                {
                    continue;
                }

                return false;
            }
        }

        return anyUse;
    }

    /// <summary>立即数（<c>mov w21, #0x178</c> 提前放进 callee-saved 寄存器，循环里反复用，φ 各路都是它）。</summary>
    private ulong? ConstantThroughCopies(SsaValueId id)
    {
        var seen = new HashSet<SsaValueId>();
        return Resolve(id);

        ulong? Resolve(SsaValueId current)
        {
            if (ConstantOf(current) is { } constant)
            {
                return constant;
            }

            if (!seen.Add(current) || seen.Count > 16 || Definition(current) is not { } definition)
            {
                return null;
            }

            if (definition is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 })
            {
                return Resolve(definition.Inputs[0]);
            }

            if (definition.PhiInputs.IsDefaultOrEmpty)
            {
                return null;
            }

            ulong? agreed = null;
            foreach (var input in definition.PhiInputs)
            {
                // 回边上是自己（已经在 seen 里）的那一路不算。
                if (seen.Contains(input.Value))
                {
                    continue;
                }

                if (Resolve(input.Value) is not { } value || (agreed is { } other && other != value))
                {
                    return null;
                }

                agreed = value;
            }

            return agreed;
        }
    }

    /// <summary>
    /// <c>umull xd, wn, wm</c>：两个 w 寄存器按无符号读、零扩展成 64 位再乘，积是完整的 64 位（ARM ARM）。
    /// 按普通 <c>*</c> 落下时两侧还是 32 位，C# 里成了 32 位乘法回绕再扩宽：无符号常数除法
    /// <c>(hours + 1) % 24</c> 写成了 <c>num - (int)((long)((ulong)(long)(num * -1431655765) &gt;&gt; 36) * 24)</c>（错码），
    /// 常数除法的反演也认不出这是无符号积。两侧写成 <c>(ulong)(uint)x</c>，积按 ulong 定型。
    /// </summary>
    private SemanticExpression UnsignedLongMultiply(SsaOperation operation)
    {
        var evidence = operation.Evidence;
        var wide = new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
        var word = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        return new SemanticExpression.Binary("*", Widen(operation.Inputs[0]), Widen(operation.Inputs[1]), wide, evidence);

        SemanticExpression Widen(SsaValueId input)
        {
            var value = Value(input);
            var viewed = value is SemanticExpression.Constant ? value : new SemanticExpression.Unary("cast", value, word, evidence);
            return new SemanticExpression.Unary("zero_extend", viewed, wide, evidence);
        }
    }

    /// <summary>
    /// <c>smull xd, wn, wm</c>：两个 w 寄存器按有符号读、符号扩展成 64 位再乘。按普通 <c>*</c> 落下时两侧还是 32 位，C# 里成了 32 位乘法回绕再扩宽
    /// （<c>(long)(a * b)</c>，错码）；w 寄存器里的立即数也按有符号读：<c>0xD5555555</c> 是 -715827883，不是 3579139413。
    /// </summary>
    private SemanticExpression SignedLongMultiply(SsaOperation operation)
    {
        var evidence = operation.Evidence;
        var wide = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        var word = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        return new SemanticExpression.Binary("*", Widen(operation.Inputs[0]), Widen(operation.Inputs[1]), wide, evidence);

        SemanticExpression Widen(SsaValueId input)
        {
            var value = Value(input);
            return SemanticConstants.TryInt64(value, out var bits)
                ? new SemanticExpression.Constant(unchecked((long)(int)bits), wide, evidence)
                : new SemanticExpression.Unary("sign_extend", new SemanticExpression.Unary("cast", value, word, evidence), wide, evidence);
        }
    }

    /// <summary>向量指令的排布记在证据上（搬字节的那几条要按它算每个字节去了哪）。</summary>
    private static SemanticExpression VectorFormat(SemanticExpression lowered, SsaOperation operation) =>
        VectorFormatEvidence.Parse(operation.Attributes?.GetValueOrDefault("operand-text")) is var (element, count)
        && lowered is SemanticExpression.RuntimeIntrinsic intrinsic
            ? intrinsic with { Evidence = VectorFormatEvidence.Tag(intrinsic.Evidence, element, count) }
            : lowered;

    /// <summary>
    /// 尚未单独建模的指令不再写成 Unknown，而是保留助记符。后续折叠至少看得见
    /// <c>arm64.fmin</c> 而不是「不透明 SSA」。
    /// </summary>
    private SemanticExpression LowerOpaque(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")
            ?? operation.Attributes?.GetValueOrDefault("family")
            ?? "opaque";
        return PackedMultiplyAccumulate(operation, mnemonic)
            ?? ScalarFma(operation, mnemonic)
            ?? LowerExtractBitfield(operation, mnemonic)
            ?? ConvertedFloatLanes(operation, mnemonic)
            ?? LaneWiseSimd(operation, mnemonic)
            ?? LanePermutation(operation, mnemonic)
            ?? WidenedLanes(operation, mnemonic)
            ?? ShiftedLanes(operation)
            ?? GeneralRegisterWidth(VectorFormat(WithScalarViews(Intrinsic(operation, $"arm64.{mnemonic}"), operation, mnemonic), operation), operation, mnemonic);
    }

    /// <summary>
    /// ARM64 标量融合乘加/乘减（ARM ARM C6.2.104–111）：
    /// <list type="bullet">
    /// <item><c>fmadd  Sd, Sn, Sm, Sa</c> = <c>Sa + Sn * Sm</c></item>
    /// <item><c>fmsub  Sd, Sn, Sm, Sa</c> = <c>Sa - Sn * Sm</c></item>
    /// <item><c>fnmadd Sd, Sn, Sm, Sa</c> = <c>-(Sa + Sn * Sm)</c></item>
    /// <item><c>fnmsub Sd, Sn, Sm, Sa</c> = <c>Sn * Sm - Sa</c></item>
    /// </list>
    /// </summary>
    private SemanticExpression? ScalarFma(SsaOperation operation, string mnemonic)
    {
        if (mnemonic is not ("fmadd" or "fmsub" or "fnmadd" or "fnmsub")
            || operation.Inputs.Length != 3)
        {
            return null;
        }

        var evidence = operation.Evidence;
        var width = (operation.Attributes?.GetValueOrDefault("fp-source-width")
            ?? operation.Attributes?.GetValueOrDefault("float-src-width")) switch
        {
            "32" => 32,
            "64" => 64,
            _ => OutputType(operation) is TypeConstraint.Float { Width: (32 or 64) and var w } ? w : 32
        };
        var floatType = new TypeConstraint.Float(width, evidence);
        var sn = ScalarFloatOperand(Value(operation.Inputs[0]), width, evidence);
        var sm = ScalarFloatOperand(Value(operation.Inputs[1]), width, evidence);
        var sa = ScalarFloatOperand(Value(operation.Inputs[2]), width, evidence);
        var product = new SemanticExpression.Binary("*f", sn, sm, floatType, evidence);
        return mnemonic switch
        {
            "fmadd" => new SemanticExpression.Binary("+f", sa, product, floatType, evidence),
            "fmsub" => new SemanticExpression.Binary("-f", sa, product, floatType, evidence),
            "fnmadd" => new SemanticExpression.Unary(
                "-",
                new SemanticExpression.Binary("+f", sa, product, floatType, evidence),
                floatType,
                evidence),
            "fnmsub" => new SemanticExpression.Binary("-f", product, sa, floatType, evidence),
            _ => null
        };
    }

    private SemanticExpression ScalarFloatOperand(SemanticExpression operand, int widthBits, EvidenceSet evidence)
    {
        if (widthBits == 32 && operand.Type is TypeConstraint.Float { Width: > 32 })
        {
            return WordLane(operand);
        }

        if (widthBits == 64 && operand.Type is TypeConstraint.Float { Width: > 64 })
        {
            return TypedLane(CompoundLane(operand, 0, evidence, 8), 8);
        }

        return operand;
    }

    /// <summary>
    /// <c>extr Rd, Rn, Rm, #lsb</c>（双寄存器拼接右移；<c>Rn == Rm</c> 即循环右移 <c>ror</c>）：
    /// 对常位移 <c>0 &lt; lsb &lt; W</c> 正规降层为按位逻辑拼接，避免残留 <c>arm64.extr</c>。
    /// </summary>
    private SemanticExpression? LowerExtractBitfield(SsaOperation operation, string mnemonic)
    {
        if (mnemonic != "extr"
            || operation.Inputs.Length != 3
            || !_source.Values.TryGetValue(operation.Inputs[2], out var lsbValue)
            || lsbValue.Constant is not { } lsbRaw)
        {
            return null;
        }

        var lsb = unchecked((long)lsbRaw);

        var width = operation.Outputs.Length > 0
            && _source.Values.TryGetValue(operation.Outputs[0], out var outputValue)
            && outputValue.Width is 32 or 64
                ? outputValue.Width
                : OutputType(operation) is TypeConstraint.Integer { Width: var bits } && bits is 32 or 64
                    ? bits
                    : 64;
        if (lsb <= 0 || lsb >= width)
        {
            return null;
        }

        var evidence = operation.Evidence;
        var unsignedType = new TypeConstraint.Integer(width, Signedness.Unsigned, evidence);
        var high = Value(operation.Inputs[0]);
        var low = Value(operation.Inputs[1]);
        if (width == 64)
        {
            high = ZeroExtend32BitRegisterWrite(operation.Inputs[0], high, evidence);
            low = ZeroExtend32BitRegisterWrite(operation.Inputs[1], low, evidence);
        }

        var shiftRight = new SemanticExpression.Constant((long)lsb, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
        var shiftLeft = new SemanticExpression.Constant((long)(width - lsb), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
        var leftPart = new SemanticExpression.Binary("<<", high, shiftLeft, unsignedType, evidence);
        var rightPart = new SemanticExpression.Binary(">>u", low, shiftRight, unsignedType, evidence);
        return new SemanticExpression.Binary("|", leftPart, rightPart, unsignedType, evidence);
    }

    /// <summary>
    /// ARM64 NEON 逐 lane 浮点精度窄化 / 宽化（ARM ARM C7.2.72–73）：
    /// <list type="bullet">
    /// <item><c>fcvtn Vd.2s, Vn.2d</c>：2×f64 窄化为低 2×f32（高 64 位清零）；</item>
    /// <item><c>fcvtn2 Vd.4s, Vn.2d</c>：保留 Vd 低 2×f32，将 2×f64 窄化写入高 2×f32；</item>
    /// <item><c>fcvtl Vd.2d, Vn.2s</c> / <c>fcvtl2 Vd.2d, Vn.4s</c>：低 / 高 2×f32 宽化为 2×f64。</item>
    /// </list>
    /// 逐 lane 降层为标准 <c>insert.compound_part</c> + <c>float_convert</c>，供标量化、宽写切片与寄存器切片引擎直接消费。
    /// </summary>
    private SemanticExpression? ConvertedFloatLanes(SsaOperation operation, string mnemonic)
    {
        if (mnemonic is not ("fcvtn" or "fcvtn2" or "fcvtl" or "fcvtl2"))
        {
            return null;
        }

        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        if (VectorFormatEvidence.Parse(text) is not var (dstElementBytes, dstLanes))
        {
            return null;
        }

        var evidence = operation.Evidence;
        switch (mnemonic)
        {
            case "fcvtn" when dstElementBytes == 4 && dstLanes == 2 && operation.Inputs.Length >= 1:
            {
                var source = Value(operation.Inputs[0]);
                var f32 = new TypeConstraint.Float(32, evidence);
                SemanticExpression packed = new SemanticExpression.Constant(0UL, new TypeConstraint.Float(64, evidence), evidence);
                for (var lane = 0; lane < 2; lane++)
                {
                    var srcLane = TypedLane(CompoundLane(source, lane, evidence, 8), 8);
                    var converted = new SemanticExpression.Unary("float_convert", srcLane, f32, evidence);
                    packed = InsertLane(packed, lane, converted, evidence, 0);
                }

                return packed;
            }
            case "fcvtn2" when dstElementBytes == 4 && dstLanes == 4 && operation.Inputs.Length >= 2:
            {
                var packed = Value(operation.Inputs[0]);
                var source = Value(operation.Inputs[1]);
                var f32 = new TypeConstraint.Float(32, evidence);
                for (var lane = 0; lane < 2; lane++)
                {
                    var srcLane = TypedLane(CompoundLane(source, lane, evidence, 8), 8);
                    var converted = new SemanticExpression.Unary("float_convert", srcLane, f32, evidence);
                    packed = InsertLane(packed, lane + 2, converted, evidence, 0);
                }

                return packed;
            }
            case "fcvtl" or "fcvtl2" when dstElementBytes == 8 && dstLanes == 2 && operation.Inputs.Length >= 1:
            {
                var source = Value(operation.Inputs[0]);
                var baseLane = mnemonic == "fcvtl2" ? 2 : 0;
                var f64 = new TypeConstraint.Float(64, evidence);
                SemanticExpression packed = new SemanticExpression.Constant(0UL, new TypeConstraint.Float(128, evidence), evidence);
                for (var lane = 0; lane < 2; lane++)
                {
                    var srcLane = TypedLane(CompoundLane(source, baseLane + lane, evidence, 4), 4);
                    var converted = new SemanticExpression.Unary("float_convert", srcLane, f64, evidence);
                    packed = InsertLane(packed, lane, converted, evidence, 8);
                }

                return packed;
            }
            default:
                return null;
        }
    }

    /// <summary>
    /// 向量乘加 / 乘减（<c>mla</c> / <c>mls</c> / <c>fmla</c> / <c>fmls</c>）：
    /// <c>Vd[i] = Vd[i] ± Vn[i] * Vm[i]</c>（支持向量或按元素索引广播的第三操作数 <c>Vm.s[k]</c>），
    /// 逐 lane 拆成普通乘加再插回，供后续标量化与字段折叠消费。
    /// </summary>
    private SemanticExpression? PackedMultiplyAccumulate(SsaOperation operation, string mnemonic)
    {
        if (mnemonic is not ("mla" or "mls" or "fmla" or "fmls")
            || operation.Inputs.Length != 3)
        {
            return null;
        }

        var isFloat = mnemonic[0] == 'f';
        var isSub = mnemonic[^1] == 's';
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        var (elementBytes, lanes) = VectorFormatEvidence.Parse(text) is { } parsed ? parsed : (0, 0);
        if (isFloat)
        {
            if (!(elementBytes == 4 && lanes is 2 or 4 || elementBytes == 8 && lanes == 2))
            {
                return null;
            }
        }
        else if (elementBytes != 4 || lanes is not (2 or 4))
        {
            return null;
        }

        var evidence = operation.Evidence;
        var elementBits = elementBytes * 8;
        var acc = Value(operation.Inputs[0]);
        var left = Value(operation.Inputs[1]);
        var right = Value(operation.Inputs[2]);
        var hasIndexedRight = operation.Attributes?.ContainsKey("input-lane-2") == true;
        if (isFloat)
        {
            var scalar = new TypeConstraint.Float(elementBits, evidence);
            var broadcast = hasIndexedRight ? LaneInput(operation, 2, scalar) : null;
            var packed = CoversLanes(acc, lanes, elementBytes)
                ? acc
                : new SemanticExpression.Constant(0UL, new TypeConstraint.Float(lanes * elementBits, evidence), evidence);
            for (var lane = 0; lane < lanes; lane++)
            {
                var accLane = TypedLane(CompoundLane(acc, lane, evidence, elementBytes), elementBytes);
                var leftLane = TypedLane(CompoundLane(left, lane, evidence, elementBytes), elementBytes);
                var rightLane = broadcast ?? TypedLane(CompoundLane(right, lane, evidence, elementBytes), elementBytes);
                var product = new SemanticExpression.Binary("*f", leftLane, rightLane, scalar, evidence);
                var combined = new SemanticExpression.Binary(isSub ? "-f" : "+f", accLane, product, scalar, evidence);
                packed = InsertLane(packed, lane, combined, evidence, elementBytes == 8 ? 8 : 0);
            }

            return packed;
        }

        var intElement = new TypeConstraint.Integer(32, Signedness.Unknown, evidence);
        SemanticExpression? intBroadcast = null;
        if (hasIndexedRight)
        {
            var rawRight = LaneInput(operation, 2, intElement);
            intBroadcast = rawRight is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } read
                ? read with { Type = intElement, AccessWidth = 4 }
                : rawRight;
        }

        SemanticExpression intPacked = new SemanticExpression.Constant(0UL, new TypeConstraint.Integer(lanes * 32, Signedness.Unknown, evidence), evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            var accLane = IntegerLane(acc, lane, evidence, 4);
            var leftLane = IntegerLane(left, lane, evidence, 4);
            var rightLane = intBroadcast ?? IntegerLane(right, lane, evidence, 4);
            var product = new SemanticExpression.Binary("*", leftLane, rightLane, intElement, evidence);
            var combined = new SemanticExpression.Binary(isSub ? "-" : "+", accLane, product, intElement, evidence);
            intPacked = InsertLane(intPacked, lane, combined, evidence);
        }

        return intPacked;
    }

    /// <summary>
    /// 只作用于通用寄存器的整数运算（<c>ror</c>）：结果宽度就是目的寄存器的宽度（w 是 32 位、x 是 64 位）。SSA 没给它定型时按这个定，
    /// 后面按位宽写回 C# 运算（BitRotationFolding）。
    /// </summary>
    private SemanticExpression GeneralRegisterWidth(SemanticExpression lowered, SsaOperation operation, string mnemonic)
    {
        // SSA 的变量名按寄存器家族规范过（w0 也记成 x0），宽度按指令自己的操作数文本取。
        if (mnemonic is not ("ror" or "adc" or "adcs" or "sbc" or "sbcs" or "ngc" or "ngcs")
            || lowered is not SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.Unknown } intrinsic
            || operation.Outputs.Length != 1
            || operation.Attributes?.GetValueOrDefault("operand-text") is not { } operands)
        {
            return lowered;
        }

        var regBits = _abi.TryGetOperandRegisterWidth(operands);
        if (regBits is not (32 or 64))
        {
            if (operands.Split(',')[0].Trim() is { Length: >= 2 } register
                && register[0] is 'w' or 'W' or 'x' or 'X'
                && char.IsAsciiDigit(register[1]))
            {
                regBits = register[0] is 'w' or 'W' ? 32 : 64;
            }
            else
            {
                return lowered;
            }
        }

        return intrinsic with { Type = new TypeConstraint.Integer(regBits.Value, Signedness.Unknown, intrinsic.Evidence) };
    }

    private readonly Dictionary<SsaOperation, SemanticExpression?> _shiftedLanes = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<(SsaValueId Value, int Bits, int Lane)> _activeSimdElements = [];
    private readonly Dictionary<SsaValueId, bool> _integerLaneVectors = [];
    private readonly HashSet<SsaValueId> _activeIntegerLaneVectors = [];

    /// <summary>
    /// 按向量逐元素移位（<c>ushl</c> / <c>sshl</c>，32 位元素）：每条结果 lane 是被移的那颗向量同一条 lane 按移位量向量同一条 lane 的低字节移位，
    /// 移位量按有符号数，负数是右移（ARM ARM）。每条 lane 的移位量都是常量、被移的 lane 算得出标量式时逐 lane 降层成普通的移位
    /// （Spine / MoreMountains 里把一个 int 颜色拆成分量：<c>dup v4.2s, w21; ldr d2, [常量池]; neg v2.2s, v2.2s; ushl v2.2s, v4.2s, v2.2s</c>
    /// 一次取出 <c>c &gt;&gt; 16</c>、<c>c &gt;&gt; 8</c>），后面的掩码、转换、除法才按 lane 接得上。以前整颗留成 <c>arm64.ushl</c>。
    /// </summary>
    private SemanticExpression? ShiftedLanes(SsaOperation operation, int depth = 0)
    {
        if (depth > 16)
        {
            return null;
        }

        if (_shiftedLanes.TryGetValue(operation, out var known))
        {
            return known;
        }

        // 先占位为 null 打破 ShiftedLanes ↔ SimdElement ↔ IsIntegerLaneVector 之间的环递归（如无常量移位量的循环 ushl/sshl）。
        _shiftedLanes[operation] = null;
        SemanticExpression? packed = null;
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        if (mnemonic is "ushl" or "sshl"
            && operation.Inputs.Length == 2
            && operation.Outputs.Length == 1
            && VectorFormatEvidence.Parse(operation.Attributes.GetValueOrDefault("operand-text")) is (4, var lanes and (2 or 4)))
        {
            var evidence = operation.Evidence;
            packed = new SemanticExpression.Constant(
                0UL,
                new TypeConstraint.Integer(lanes * 32, mnemonic == "sshl" ? Signedness.Signed : Signedness.Unsigned, evidence),
                evidence);
            for (var lane = 0; lane < lanes && packed is not null; lane++)
            {
                packed = SimdElement(operation.Outputs[0], 32, lane, depth + 1) is { } element ? InsertLane(packed, lane, element, evidence) : null;
            }
        }
        else if (mnemonic is "shl" or "sshr" or "ushr"
            && operation.Inputs.Length == 2
            && operation.Outputs.Length == 1
            && ConstantOf(operation.Inputs[1]) is { } shiftImm
            && TryElementBytes(operation) is (4 or 8) and var elemBytes
            && (TrySimdLaneCount(operation) ?? VectorFormatEvidence.Parse(operation.Attributes.GetValueOrDefault("operand-text"))?.Count) is (2 or 4) and var immLanes)
        {
            // NEON 立即数移位（shl / sshr / ushr，32/64 位 lane）：逐 lane 展开成 << / >> / >>u。
            var evidence = operation.Evidence;
            var elemBits = elemBytes * 8;
            var signed = mnemonic == "sshr";
            var shiftAmount = (int)shiftImm;
            var shiftOp = mnemonic == "shl" ? "<<" : signed ? ">>" : ">>u";
            var laneType = new TypeConstraint.Integer(elemBits, signed ? Signedness.Signed : Signedness.Unsigned, evidence);
            var countType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            var sourceExpr = Value(operation.Inputs[0]);
            packed = new SemanticExpression.Constant(
                0UL,
                new TypeConstraint.Integer(immLanes * elemBits, signed ? Signedness.Signed : Signedness.Unsigned, evidence),
                evidence);
            for (var lane = 0; lane < immLanes; lane++)
            {
                var laneSource = SimdElement(operation.Inputs[0], elemBits, lane, depth + 1)
                    ?? IntegerLane(sourceExpr, lane, evidence, elemBytes);
                SemanticExpression shiftedLane = shiftAmount switch
                {
                    <= 0 => laneSource,
                    _ when shiftAmount >= elemBits && !signed => new SemanticExpression.Constant(0L, laneType, evidence),
                    _ when shiftAmount >= elemBits => new SemanticExpression.Binary(
                        ">>",
                        laneSource,
                        new SemanticExpression.Constant((long)(elemBits - 1), countType, evidence),
                        laneType,
                        evidence),
                    _ => new SemanticExpression.Binary(
                        shiftOp,
                        laneSource,
                        new SemanticExpression.Constant((long)shiftAmount, countType, evidence),
                        laneType,
                        evidence)
                };
                packed = InsertLane(packed, lane, shiftedLane, evidence, elemBytes == 8 ? 8 : 0);
            }
        }

        _shiftedLanes[operation] = packed;
        return packed;
    }

    /// <summary>
    /// 无符号扩宽（<c>ushll</c> / <c>uxtl</c>，结果是 32 位元素）逐元素作用（ARM ARM）：第 k 条结果 lane 是源向量第 k 个 16 位元素零扩展。
    /// 源元素沿 SSA 按每条指令自己的排列逐个算出来（<see cref="SimdElement"/>）。带符号的扩宽（sshll / sxtl）没有见到实例，不在这里。
    /// Color32 → Color 的内联（<c>fmov s0, w0; mov v0.h[1], w10; …; bic v0.4h, #0xff, lsl #8; ushll; ucvtf; fdiv</c>）和 clang 把四个
    /// <c>(byte)(x * 255f)</c> 并成一条向量的写法（<c>fcvtzs v0.4s; xtn v0.4h; bit; bic; ushll</c>，AnyRPG WeatherManagerClient.FogFade）都是这样。
    /// 以前整颗留成 <c>arm64.ushll</c>，只有源头正好是半字插入链时才在语义层按半字拆得开。
    /// </summary>
    private SemanticExpression? WidenedLanes(SsaOperation operation, string mnemonic, int depth = 0)
    {
        if (depth > 16
            || mnemonic is not ("ushll" or "uxtl" or "ushll2" or "uxtl2" or "sshll" or "sxtl" or "sshll2" or "sxtl2")
            || operation.Inputs.Length == 0
            || VectorFormatEvidence.Parse(operation.Attributes?.GetValueOrDefault("operand-text")) is not var (outBytes, lanes)
            || !((outBytes == 2 && lanes == 8) || (outBytes == 4 && lanes is 2 or 4) || (outBytes == 8 && lanes == 2)))
        {
            return null;
        }

        var outBits = outBytes * 8;
        var narrowBits = outBits / 2;
        ulong widenShift = 0;
        if (operation.Inputs.Length > 1)
        {
            if (ConstantOf(operation.Inputs[1]) is not { } parsedShift || parsedShift >= (ulong)narrowBits)
            {
                return null;
            }

            widenShift = parsedShift;
        }

        var signedWiden = mnemonic[0] == 's';
        var highHalfOffset = mnemonic.EndsWith('2') ? 64 / narrowBits : 0;
        var evidence = operation.Evidence;
        var element = new TypeConstraint.Integer(outBits, signedWiden ? Signedness.Signed : Signedness.Unsigned, evidence);
        var shiftCountType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        SemanticExpression packed = new SemanticExpression.Constant(
            0UL,
            new TypeConstraint.Integer(lanes * outBits, signedWiden ? Signedness.Signed : Signedness.Unsigned, evidence),
            evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            var srcLane = lane + highHalfOffset;
            SemanticExpression? widened = null;
            if (signedWiden && widenShift == 0)
            {
                widened = MaskLane(operation.Inputs[0], narrowBits, srcLane, depth + 1);
            }

            if (widened is null && SimdElement(operation.Inputs[0], narrowBits, srcLane, depth + 1) is { } narrow)
            {
                widened = new SemanticExpression.Unary(
                    signedWiden ? "sign_extend" : "zero_extend",
                    narrow,
                    element,
                    evidence);
                if (widenShift > 0)
                {
                    widened = new SemanticExpression.Binary(
                        "<<",
                        widened,
                        new SemanticExpression.Constant((long)widenShift, shiftCountType, evidence),
                        element,
                        evidence);
                }
            }
            else
            {
                return null;
            }

            if (widened is null)
            {
                return null;
            }

            packed = InsertLane(packed, lane, widened, evidence, outBytes == 4 ? 0 : outBytes);
        }

        return packed;
    }

    /// <summary>
    /// SIMD 值第 <paramref name="lane"/> 个 <paramref name="bits"/> 位元素是某条 32 位比较掩码 lane（fcmgt 一族的结果，全 0 或全 1——ARM ARM）
    /// 截下来的一段：给出那条掩码 lane。截宽（<c>xtn</c>，第 k 个元素是源第 k 个元素的低半）、从别的向量搬一个元素进来
    /// （<c>mov v4.h[3], v5.h[3]</c>，没盖到的元素穿过去）之后，每个元素仍是原来某条掩码 lane 的一段，全 0 或全 1 不变。
    /// </summary>
    private SemanticExpression? MaskLane(SsaValueId value, int bits, int lane, int depth)
    {
        if (depth > 16 || Definition(value) is not { } definition)
        {
            return null;
        }

        var attributes = definition.Attributes;
        var format = VectorFormatEvidence.Parse(attributes?.GetValueOrDefault("operand-text"));
        switch (definition.Opcode)
        {
            case MachineOpcode.Opaque when attributes?.GetValueOrDefault("family") == "simd-compare":
                return bits == 32 && format is (4, var count) && lane < count
                    ? IntegerLane(Value(value), lane, definition.Evidence)
                    : null;
            case MachineOpcode.Opaque
                when attributes?.GetValueOrDefault("mnemonic") == "xtn"
                && definition.Inputs.Length == 1
                && format is var (narrowBytes, _)
                && narrowBytes * 8 == bits:
                return MaskLane(definition.Inputs[0], 2 * bits, lane, depth + 1);
            case MachineOpcode.Piece
                when attributes?.GetValueOrDefault("vector-insert") == "true"
                && definition.Inputs.Length == 2
                && int.TryParse(attributes.GetValueOrDefault("element-width"), out var insertedBits)
                && insertedBits >= bits
                && insertedBits % bits == 0
                && int.TryParse(attributes.GetValueOrDefault("vector-lane"), out var insertedLane):
            {
                var ratio = insertedBits / bits;
                var startLane = insertedLane * ratio;
                var endLane = startLane + ratio;
                if (lane < startLane || lane >= endLane)
                {
                    return MaskLane(definition.Inputs[0], bits, lane, depth + 1);
                }

                return int.TryParse(attributes.GetValueOrDefault("source-lane"), out var sourceLane)
                    ? MaskLane(definition.Inputs[1], bits, sourceLane * ratio + (lane - startLane), depth + 1)
                    : null;
            }
            default:
                return null;
        }
    }

    /// <summary>
    /// SIMD 值第 <paramref name="lane"/> 个 <paramref name="bits"/> 位元素的标量式，沿 SSA 按每条指令自己的排列逐个算：截宽（<c>xtn</c>，第 k 个元素是源第 k 个元素的低半），
    /// 与常量按 lane 的位运算（向量立即数的 <c>bic</c> / <c>orr</c> 提升成 64 位一循环的掩码），恒等的位选择（<c>bit</c> / <c>bif</c> 的 Vd 与 Vn 是同一个值：
    /// 选来选去都是它），通用寄存器按 lane 插入（<c>mov v.h[i], w</c>，不重叠的 lane 穿过去），通用寄存器进向量（<c>dup</c> / <c>fmov s, w</c>）。
    /// 32 位元素到了已经逐 lane 降层的整数向量（<see cref="IsIntegerLaneVector"/>）就读它那条 lane。浮点 lane 不当整数读（按位重解释，不是数值转换），
    /// 读内存的 lane、跨 lane 的运算、宽度对不上的都算不出（null）。
    /// </summary>
    /// <summary>IL2CPP_TRACE_SIMDELEMENT=1：逐元素算不出时打出卡在哪条定义上（操作码、助记符、属性）。</summary>
    private static readonly bool s_traceSimdElement = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SIMDELEMENT") == "1";

    private SemanticExpression? SimdElement(SsaValueId value, int bits, int lane, int depth)
    {
        if (depth > 16 || Definition(value) is not { } definition)
        {
            return null;
        }

        var activeKey = (value, bits, lane);
        if (!_activeSimdElements.Add(activeKey))
        {
            return null;
        }

        try
        {
            return SimdElementCore(value, definition, bits, lane, depth);
        }
        finally
        {
            _activeSimdElements.Remove(activeKey);
        }
    }

    private SemanticExpression? SimdElementCore(SsaValueId value, SsaOperation definition, int bits, int lane, int depth)
    {

        var evidence = definition.Evidence;
        var attributes = definition.Attributes;
        var mnemonic = attributes?.GetValueOrDefault("mnemonic");
        var unsigned = new TypeConstraint.Integer(bits, Signedness.Unsigned, evidence);
        var laneMask = bits >= 64 ? ulong.MaxValue : (1UL << bits) - 1;
        // 操作数的这条 lane：寄存器里的立即数 / 只读段上读来的常量，否则沿定义接着算。
        SemanticExpression? StoredOrComputed(SsaValueId input) =>
            StoredSimdElement(input, bits, lane) is { } stored
                ? new SemanticExpression.Constant(unchecked((long)stored), new TypeConstraint.Integer(bits, Signedness.Unknown, evidence), evidence)
                : SimdElement(input, bits, lane, depth + 1);
        // 向量的旧值就是一颗通用寄存器（SSA 把 `fmov s2, w9` 这次拷贝省了，插 lane 的底座直接是 w9）：落在寄存器宽度以内的元素
        // 就是它那几位；更高的位说不清（fmov 清零、dup 复制），不认。
        if (!InVectorRegister([value])
            && _source.Values.TryGetValue(value, out var scalar)
            && scalar.Constant is null
            && scalar.Variable is ['x' or 'w', >= '0' and <= '9', ..]
            && scalar.Width is 32 or 64)
        {
            if ((lane + 1) * bits > scalar.Width)
            {
                return null;
            }

            var bitsOf = Value(value);
            if (lane > 0)
            {
                bitsOf = new SemanticExpression.Binary(
                    ">>",
                    bitsOf,
                    new SemanticExpression.Constant((long)(lane * bits), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                    new TypeConstraint.Integer(scalar.Width, Signedness.Unsigned, evidence),
                    evidence);
            }

            return bits == scalar.Width ? bitsOf : new SemanticExpression.Unary("truncate", bitsOf, unsigned, evidence);
        }

        switch (definition.Opcode)
        {
            case MachineOpcode.Opaque
                when mnemonic == "xtn"
                && definition.Inputs.Length == 1
                && VectorFormatEvidence.Parse(attributes?.GetValueOrDefault("operand-text")) is var (narrowBytes, _)
                && narrowBytes * 8 == bits:
                return SimdElement(definition.Inputs[0], 2 * bits, lane, depth + 1) is { } wide
                    ? new SemanticExpression.Unary("truncate", wide, unsigned, evidence)
                    : null;
            case MachineOpcode.Opaque when mnemonic is "bit" or "bif" && definition.Inputs.Length == 3 && definition.Inputs[0] == definition.Inputs[1]:
                return SimdElement(definition.Inputs[0], bits, lane, depth + 1);
            // 32 位元素的整数向量算术（`add v0.2s, v0.2s, v1.2s`，按元素索引广播的形不在此列）逐元素作用：两边各取这个元素再算，
            // 与 PackedIntegerBinary 逐 lane 降层同一种写法，但不经那颗打包局部（下游按元素取的人拿到的是自足的标量式）。
            case MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Multiply
                when bits == 32
                && definition.Inputs.Length == 2
                && TrySimdLaneCount(definition) is not null
                && attributes?.ContainsKey("input-lane-1") != true
                && WordLanes(attributes?.GetValueOrDefault("operand-text") ?? "") > lane
                && StoredOrComputed(definition.Inputs[0]) is { } leftElement
                && StoredOrComputed(definition.Inputs[1]) is { } rightElement:
            {
                // 两边这条 lane 都是常量（`ldr d2, [常量池]; neg v2.2s, v2.2s`：0 减去池里的移位量）就算出来。
                if (leftElement is SemanticExpression.Constant && rightElement is SemanticExpression.Constant
                    && SemanticConstants.TryInt64(leftElement, out var leftBits)
                    && SemanticConstants.TryInt64(rightElement, out var rightBits))
                {
                    var folded = definition.Opcode switch
                    {
                        MachineOpcode.Add => unchecked((uint)leftBits + (uint)rightBits),
                        MachineOpcode.Subtract => unchecked((uint)leftBits - (uint)rightBits),
                        _ => unchecked((uint)leftBits * (uint)rightBits)
                    };
                    return new SemanticExpression.Constant((long)folded, new TypeConstraint.Integer(32, Signedness.Unknown, evidence), evidence);
                }

                return new SemanticExpression.Binary(
                    definition.Opcode switch { MachineOpcode.Add => "+", MachineOpcode.Subtract => "-", _ => "*" },
                    leftElement,
                    rightElement,
                    new TypeConstraint.Integer(32, Signedness.Unknown, evidence),
                    evidence);
            }
            // 逐元素浮点转整数（`fcvtzs v0.2s, v0.2s`，不带定点小数位）：那条浮点 lane 的转换，与 LaneWiseConvert 同一种写法。
            case var _
                when mnemonic is "fcvtzs" or "fcvtzu"
                && bits == 32
                && definition.Inputs.Length == 1
                && WordLanes(attributes?.GetValueOrDefault("operand-text") ?? "") > lane:
                return new SemanticExpression.Unary(
                    "float_convert",
                    WordLane(CompoundLane(Value(definition.Inputs[0]), lane, evidence)),
                    new TypeConstraint.Integer(32, mnemonic == "fcvtzs" ? Signedness.Signed : Signedness.Unsigned, evidence),
                    evidence);
            // 扩宽（`sshll`/`ushll`/`sxtl`/`uxtl` 及高半 `*2`，含 8→16→32→64 位与非零左移 `#k`）：
            // 第 k 个宽元素是源向量第 k（或高半 k + 64/narrowBits）个窄元素按符号/零扩展后再左移 k 位（ARM ARM）。
            case MachineOpcode.Opaque
                when mnemonic is "sshll" or "ushll" or "sxtl" or "uxtl" or "sshll2" or "ushll2" or "sxtl2" or "uxtl2"
                && definition.Inputs.Length >= 1
                && VectorFormatEvidence.Parse(attributes?.GetValueOrDefault("operand-text")) is var (wideBytes, _)
                && wideBytes * 8 == bits
                && bits is 16 or 32 or 64:
            {
                ulong widenShift = 0;
                if (definition.Inputs.Length > 1)
                {
                    if (ConstantOf(definition.Inputs[1]) is not { } parsedShift || parsedShift >= (ulong)(bits / 2))
                    {
                        return null;
                    }

                    widenShift = parsedShift;
                }

                var signedWiden = mnemonic[0] == 's';
                var narrowBits = bits / 2;
                var srcLane = mnemonic.EndsWith('2') ? lane + 64 / narrowBits : lane;
                if (signedWiden && widenShift == 0 && bits == 64 && CompareLane(definition.Inputs[0], srcLane) is { } maskLane)
                {
                    return maskLane with { Type = new TypeConstraint.Integer(bits, Signedness.Unknown, evidence) };
                }

                if (SimdElement(definition.Inputs[0], narrowBits, srcLane, depth + 1) is not { } narrow)
                {
                    return null;
                }

                var wideType = new TypeConstraint.Integer(bits, signedWiden ? Signedness.Signed : Signedness.Unsigned, evidence);
                SemanticExpression extended = new SemanticExpression.Unary(
                    signedWiden ? "sign_extend" : "zero_extend",
                    narrow,
                    wideType,
                    evidence);
                if (widenShift > 0)
                {
                    extended = new SemanticExpression.Binary(
                        "<<",
                        extended,
                        new SemanticExpression.Constant((long)widenShift, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                        wideType,
                        evidence);
                }

                return extended;
            }

            // 按位选择（`bit v0.16b, v1.16b, v2.16b`）本来就是逐位的，按任何元素宽切开都一字不差：第 k 个元素是三颗输入各自第 k 个元素的
            // `arm64.bit(Vd, Vn, Vm)`，与逐 lane 降层同一种写法；掩码是比较时后面的选择折叠把它写成条件式。
            case MachineOpcode.Opaque
                when mnemonic is "bit" or "bif" or "bsl"
                && definition.Inputs.Length == 3
                && bits is 32 or 64:
            {
                var parts = new SemanticExpression[3];
                for (var index = 0; index < 3; index++)
                {
                    if (SimdElement(definition.Inputs[index], bits, lane, depth + 1) is not { } part)
                    {
                        return null;
                    }

                    parts[index] = part;
                }

                return new SemanticExpression.RuntimeIntrinsic(
                    $"arm64.{mnemonic}",
                    [.. parts],
                    new TypeConstraint.Integer(bits, Signedness.Unknown, evidence),
                    evidence);
            }

            // 通用寄存器广播进各元素（`dup v1.2d, x8`，降层没单独建模、留成不透明的 dup）：每个元素都是那颗寄存器的低位（ARM ARM：DUP (general)）。
            case MachineOpcode.Opaque
                when mnemonic == "dup"
                && definition.Inputs.Length >= 1
                && !InVectorRegister([definition.Inputs[0]])
                && VectorFormatEvidence.Parse(attributes?.GetValueOrDefault("operand-text")) is var (dupBytes, _)
                && dupBytes * 8 == bits:
                if (ConstantOf(definition.Inputs[0]) is { } duplicated)
                {
                    return new SemanticExpression.Constant(
                        unchecked((long)(duplicated & laneMask)),
                        new TypeConstraint.Integer(bits, Signedness.Unknown, evidence),
                        evidence);
                }

                return _source.Values.TryGetValue(definition.Inputs[0], out var dupSource) && dupSource.Width is 32 or 64
                    ? bits == dupSource.Width
                        ? Value(definition.Inputs[0])
                        : bits < dupSource.Width ? new SemanticExpression.Unary("truncate", Value(definition.Inputs[0]), unsigned, evidence) : null
                    : null;

            // 按向量逐元素移位（`ushl v0.2s, v0.2s, v1.2s`）：移位量是第二颗向量同一元素的低字节、按有符号数，负数是右移（ARM ARM：USHL / SSHL）。
            // 移位量那颗是只读段上的常量（`ldr d1, [页, #k]`）或逐元素算得出常量时逐元素算；Color32 → Color 的内联里 clang 用它一次取出 c >> 16、c >> 24。
            case MachineOpcode.Opaque
                when mnemonic is "ushl" or "sshl"
                && definition.Inputs.Length == 2
                && VectorFormatEvidence.Parse(attributes?.GetValueOrDefault("operand-text")) is var (shiftedBytes, _)
                && shiftedBytes * 8 == bits
                && ConstantSimdElement(definition.Inputs[1], bits, lane, depth + 1) is { } shiftElement:
            {
                var amount = (int)(sbyte)(byte)shiftElement;
                if (SimdElement(definition.Inputs[0], bits, lane, depth + 1) is not { } shifted)
                {
                    return null;
                }

                var signed = mnemonic[0] == 's';
                var count = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                var laneType = new TypeConstraint.Integer(bits, signed ? Signedness.Signed : Signedness.Unsigned, evidence);
                return amount switch
                {
                    0 => shifted,
                    // 移出整个元素：左移、无符号右移得 0；有符号右移得符号位填满。
                    >= 0 when amount >= bits => new SemanticExpression.Constant(0L, unsigned, evidence),
                    < 0 when -amount >= bits && !signed => new SemanticExpression.Constant(0L, unsigned, evidence),
                    < 0 when -amount >= bits => new SemanticExpression.Binary(">>", shifted, new SemanticExpression.Constant((long)(bits - 1), count, evidence), laneType, evidence),
                    > 0 => new SemanticExpression.Binary("<<", shifted, new SemanticExpression.Constant((long)amount, count, evidence), laneType, evidence),
                    // 右移：USHL 是逻辑右移，SSHL 是算术右移。
                    _ => new SemanticExpression.Binary(signed ? ">>" : ">>u", shifted, new SemanticExpression.Constant((long)-amount, count, evidence), laneType, evidence)
                };
            }
            case MachineOpcode.Opaque
                when mnemonic is "shl" or "sshr" or "ushr"
                && definition.Inputs.Length == 2
                && ConstantOf(definition.Inputs[1]) is { } immAmount
                && TryElementBytes(definition) is { } shiftElemBytes
                && shiftElemBytes * 8 == bits:
            {
                if (SimdElement(definition.Inputs[0], bits, lane, depth + 1) is not { } sourceLane)
                {
                    return null;
                }

                var amount = (int)immAmount;
                var signed = mnemonic == "sshr";
                var count = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                var laneType = new TypeConstraint.Integer(bits, signed ? Signedness.Signed : Signedness.Unsigned, evidence);
                if (amount <= 0)
                {
                    return sourceLane;
                }

                if (mnemonic == "shl")
                {
                    return amount >= bits
                        ? new SemanticExpression.Constant(0L, unsigned, evidence)
                        : new SemanticExpression.Binary("<<", sourceLane, new SemanticExpression.Constant((long)amount, count, evidence), laneType, evidence);
                }

                return amount >= bits
                    ? (signed
                        ? new SemanticExpression.Binary(">>", sourceLane, new SemanticExpression.Constant((long)(bits - 1), count, evidence), laneType, evidence)
                        : new SemanticExpression.Constant(0L, unsigned, evidence))
                    : new SemanticExpression.Binary(signed ? ">>" : ">>u", sourceLane, new SemanticExpression.Constant((long)amount, count, evidence), laneType, evidence);
            }
            case MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor
                when definition.Inputs.Length == 2 && InVectorRegister(definition.Outputs) && 64 % bits == 0:
            {
                var name = definition.Opcode switch { MachineOpcode.And => "&", MachineOpcode.Or => "|", _ => "^" };
                SemanticExpression? Operand(SsaValueId input, out ulong? constant)
                {
                    constant = ConstantOf(input) is { } pattern ? (pattern >> (lane * bits % 64)) & laneMask : null;
                    return constant is null ? SimdElement(input, bits, lane, depth + 1) : null;
                }

                var left = Operand(definition.Inputs[0], out var leftConstant);
                var right = Operand(definition.Inputs[1], out var rightConstant);
                // 两边都是非常量向量元素时直接逐 lane 组合。
                if (left is not null && right is not null && leftConstant is null && rightConstant is null)
                {
                    return new SemanticExpression.Binary(name, left, right, unsigned, evidence);
                }

                // 一边是常量、另一边算得出。
                if ((left ?? right) is not { } operand || (leftConstant ?? rightConstant) is null || left is null == leftConstant is null || right is null == rightConstant is null)
                {
                    return null;
                }

                var mask = (leftConstant ?? rightConstant)!.Value;
                return (name, mask) switch
                {
                    ("&", 0) => new SemanticExpression.Constant(0L, unsigned, evidence),
                    ("&", _) when mask == laneMask => operand,
                    ("|" or "^", 0) => operand,
                    // 截宽之后再掩：掩码在 lane 宽以内，截不截一样，直接掩原值，少一层转换。
                    ("&", _) when operand is SemanticExpression.Unary { Operator: "truncate", Operand: var whole } =>
                        new SemanticExpression.Binary("&", whole, new SemanticExpression.Constant(unchecked((long)mask), unsigned, evidence), unsigned, evidence),
                    _ => new SemanticExpression.Binary(name, operand, new SemanticExpression.Constant(unchecked((long)mask), unsigned, evidence), unsigned, evidence)
                };
            }

            case MachineOpcode.Piece
                when attributes?.GetValueOrDefault("vector-insert") == "true"
                && definition.Inputs.Length == 2
                && int.TryParse(attributes.GetValueOrDefault("element-width"), out var insertedBits)
                && int.TryParse(attributes.GetValueOrDefault("vector-lane"), out var insertedLane):
                // 插进来的元素盖不到要的这一段：照旧是插入之前的值。
                if ((insertedLane + 1) * insertedBits <= lane * bits || (lane + 1) * bits <= insertedLane * insertedBits)
                {
                    return SimdElement(definition.Inputs[0], bits, lane, depth + 1);
                }

                if (attributes.ContainsKey("memory-element"))
                {
                    return null;
                }

                // 从另一颗向量的某个元素搬进来（`mov v2.d[1], v0.d[0]`、`mov v0.h[2], v1.h[0]`）：插进来的那个元素整个盖住要的这一段时，
                // 就是源向量同一位偏移上的那一段，与两边元素宽不同无关（ARM ARM：INS (element) 按位拷贝）。
                if (int.TryParse(attributes.GetValueOrDefault("source-lane"), out var sourceElement))
                {
                    var within = lane * bits - insertedLane * insertedBits;
                    return within >= 0 && within + bits <= insertedBits && (sourceElement * insertedBits + within) % bits == 0
                        ? SimdElement(definition.Inputs[1], bits, (sourceElement * insertedBits + within) / bits, depth + 1)
                        : null;
                }

                if (InVectorRegister([definition.Inputs[1]]))
                {
                    return null;
                }

                if (insertedBits == bits)
                {
                    return _source.Values.TryGetValue(definition.Inputs[1], out var pieceGpr) && pieceGpr.Width == bits
                        ? Value(definition.Inputs[1])
                        : new SemanticExpression.Unary("truncate", Value(definition.Inputs[1]), unsigned, evidence);
                }

                // 从更宽的通用寄存器插入中取窄子通道（例如 `mov v0.s[1], w8` 后按 `v0.4h` 取 h[2]/h[3]）。
                var gprWithin = lane * bits - insertedLane * insertedBits;
                if (insertedBits > bits && gprWithin >= 0 && gprWithin + bits <= insertedBits)
                {
                    var gprValue = Value(definition.Inputs[1]);
                    if (gprWithin > 0)
                    {
                        gprValue = new SemanticExpression.Binary(
                            ">>u",
                            gprValue,
                            new SemanticExpression.Constant((long)gprWithin, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                            new TypeConstraint.Integer(insertedBits, Signedness.Unsigned, evidence),
                            evidence);
                    }

                    return new SemanticExpression.Unary("truncate", gprValue, unsigned, evidence);
                }

                return null;
            case MachineOpcode.Subpiece
                when attributes?.GetValueOrDefault("clobbers-high64-preserve") == "true"
                && definition.Inputs.Length == 1:
                return (lane + 1) * bits <= 64
                    ? SimdElement(definition.Inputs[0], bits, lane, depth + 1)
                    : null;
            // `dup v.4s, w` / `fmov s, w`：通用寄存器的位进向量。dup 每条 lane 都是它；fmov 写最低的那一段、上面清零。
            // 常量广播（`mov x8, #-0x7fffffff; dup v1.2d, x8`）：元素宽就是排列说的宽，每个元素都是那颗常量的低位。
            case MachineOpcode.Copy
                when definition.Inputs.Length == 1
                && attributes?.GetValueOrDefault("vector-splat") == "true"
                && ConstantOf(definition.Inputs[0]) is { } splatted
                && VectorFormatEvidence.Parse(attributes.GetValueOrDefault("operand-text")) is var (splatBytes, _)
                && splatBytes * 8 == bits:
                return new SemanticExpression.Constant(
                    unchecked((long)(splatted & laneMask)),
                    new TypeConstraint.Integer(bits, Signedness.Unknown, evidence),
                    evidence);
            case MachineOpcode.Copy or MachineOpcode.BitCast
                when definition.Inputs.Length == 1
                && !InVectorRegister(definition.Inputs)
                && _source.Values.TryGetValue(definition.Inputs[0], out var general)
                && general.Width is 32 or 64:
            {
                var splat = definition.Opcode == MachineOpcode.Copy
                    && attributes?.GetValueOrDefault("vector-splat") == "true";
                if (splat ? bits != 32 && bits != general.Width : (lane + 1) * bits > general.Width && lane * bits < general.Width)
                {
                    return null;
                }

                if (!splat && lane * bits >= general.Width)
                {
                    return new SemanticExpression.Constant(0L, unsigned, evidence);
                }

                var offset = splat ? 0 : lane * bits;
                if (ConstantOf(definition.Inputs[0]) is { } constGpr)
                {
                    return new SemanticExpression.Constant(
                        unchecked((long)((constGpr >> offset) & laneMask)),
                        unsigned,
                        evidence);
                }

                var source = Value(definition.Inputs[0]);
                if (offset > 0)
                {
                    source = new SemanticExpression.Binary(
                        ">>u",
                        source,
                        new SemanticExpression.Constant((long)offset, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                        new TypeConstraint.Integer(general.Width, Signedness.Unsigned, evidence),
                        evidence);
                }

                return bits == general.Width ? source : new SemanticExpression.Unary("truncate", source, unsigned, evidence);
            }
        }

        if (s_traceSimdElement)
        {
            Console.Error.WriteLine($"[simd-element] {definition.Opcode} {mnemonic} bits={bits} lane={lane} attrs={string.Join(",", attributes?.Select(pair => pair.Key + "=" + pair.Value) ?? [])}");
        }

        return bits == 32 && IsIntegerLaneVector(value) ? IntegerLane(Value(value), lane, evidence) : null;
    }

    /// <summary>
    /// 比较指令（fcmgt 一族，32 位元素）的第 <paramref name="lane"/> 条：两颗输入各取那条 lane 再比，与 <see cref="LaneWiseSimd"/> 逐 lane 降层同一种写法。
    /// </summary>
    private SemanticExpression? CompareLane(SsaValueId value, int lane)
    {
        if (Definition(value) is not { } compare
            || compare.Attributes?.GetValueOrDefault("family") != "simd-compare"
            || compare.Attributes.GetValueOrDefault("mnemonic") is not { } name
            || lane >= WordLanes(compare.Attributes.GetValueOrDefault("operand-text") ?? ""))
        {
            return null;
        }

        var evidence = compare.Evidence;
        return new SemanticExpression.RuntimeIntrinsic(
            $"arm64.{name}",
            [.. compare.Inputs.Select(input => InputLane(Value(input), lane, evidence))],
            new TypeConstraint.Integer(32, Signedness.Unknown, evidence),
            evidence);
    }

    /// <summary>
    /// SIMD 值第 <paramref name="lane"/> 个 <paramref name="bits"/> 位元素是常量时给出它的位：寄存器里的立即数（<c>movi</c>）、只读段上的一次读
    /// （<c>ldr d1, [页, #k]</c>），或逐元素算出来就是常量（常量插进各 lane）。
    /// </summary>
    private ulong? ConstantSimdElement(SsaValueId value, int bits, int lane, int depth)
    {
        if (bits is not (8 or 16 or 32 or 64) || lane < 0)
        {
            return null;
        }

        var mask = bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
        if (StoredSimdElement(value, bits, lane) is { } stored)
        {
            return stored;
        }

        if (ConstantOf(value) is not null)
        {
            return null;
        }

        var computed = SimdElement(value, bits, lane, depth);
        while (computed is SemanticExpression.Unary { Operator: "truncate" or "zero_extend", Operand: var inner })
        {
            computed = inner;
        }

        return computed is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bitsValue)
            ? unchecked((ulong)bitsValue) & mask
            : null;
    }

    /// <summary>不用算的常量元素：寄存器里的立即数（<c>movi</c>）的那一段，或只读段上的一次读（<c>ldr d1, [页, #k]</c>）里的那几个字节。</summary>
    private ulong? StoredSimdElement(SsaValueId value, int bits, int lane)
    {
        if (bits is not (8 or 16 or 32 or 64) || lane < 0)
        {
            return null;
        }

        var mask = bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
        if (Definition(value) is { } splatDef
            && splatDef.Attributes?.GetValueOrDefault("vector-splat") == "true"
            && splatDef.Inputs.Length >= 1
            && ConstantOf(splatDef.Inputs[0]) is { } splatImm)
        {
            var elemBits = int.TryParse(
                    splatDef.Attributes.GetValueOrDefault("element-width"),
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out var parsedElem)
                && parsedElem is 8 or 16 or 32 or 64
                    ? parsedElem
                    : VectorFormatEvidence.Parse(splatDef.Attributes.GetValueOrDefault("operand-text")) is var (b, _)
                      && b is 1 or 2 or 4 or 8
                        ? b * 8
                        : 0;
            var vecBits = int.TryParse(
                    splatDef.Attributes.GetValueOrDefault("vector-width"),
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out var parsedVec)
                && parsedVec is 64 or 128
                    ? parsedVec
                    : VectorFormatEvidence.Parse(splatDef.Attributes.GetValueOrDefault("operand-text")) is var (vb, vc)
                      && vb > 0 && vc > 0
                        ? vb * vc * 8
                        : 128;
            if (elemBits > 0 && (lane + 1) * bits <= vecBits)
            {
                var elemMask = elemBits == 64 ? ulong.MaxValue : (1UL << elemBits) - 1;
                var unit = splatImm & elemMask;
                if (elemBits == bits)
                {
                    return unit & mask;
                }

                if (elemBits < bits && bits % elemBits == 0)
                {
                    var packed = 0UL;
                    for (var shift = 0; shift < bits; shift += elemBits)
                    {
                        packed |= unit << shift;
                    }

                    return packed & mask;
                }

                if (elemBits > bits && elemBits % bits == 0)
                {
                    var subLane = (lane * bits) % elemBits;
                    return (unit >> subLane) & mask;
                }
            }
        }

        if (ConstantOf(value) is { } immediate)
        {
            if (immediate == 0UL)
            {
                var totalBits = _source.Values.TryGetValue(value, out var meta) && meta.Width is > 0 and <= 128
                    ? meta.Width
                    : 128;
                return (lane + 1) * bits <= totalBits ? 0UL : null;
            }

            return lane * bits < 64 ? (immediate >> (lane * bits)) & mask : null;
        }

        if (TryRodataAddress(value) is { } address
            && _resolvers.Constants is { } constants
            && constants.IsReadOnly(address + (ulong)(lane * bits / 8), bits / 8)
            && constants.TryRead(address + (ulong)(lane * bits / 8), bits / 8, out var data)
            && data.Length == bits / 8)
        {
            var read = 0UL;
            for (var index = data.Length - 1; index >= 0; index--)
            {
                read = (read << 8) | data[index];
            }

            return read;
        }

        return null;
    }

    /// <summary>这几个值都在 SIMD 寄存器里（v / q / d / s / h / b）。</summary>
    private bool InVectorRegister(ImmutableArray<SsaValueId> values) =>
        values.Length > 0
        && values.All(value => _source.Values.TryGetValue(value, out var described)
            && described.Constant is null
            && described.Variable is [ 'v' or 'q' or 'd' or 's' or 'h' or 'b', >= '0' and <= '9', ..]);

    /// <summary>
    /// <c>.2s</c> / <c>.4s</c> 的浮点比较（fcmgt / fcmge / fcmeq / fcmlt / fcmle）与按掩码择一（bit / bif / bsl）各条 32 位 lane 互不相干
    /// （ARM ARM 的逐元素语义；位选择本来就是逐位的，按 32 位一段切开也一字不差）。拆成每条 lane 一个标量的 <c>arm64.&lt;op&gt;</c>、
    /// 再按 lane 插回，与逐 lane 浮点算术同一套：后面按标量认 Min / Max / Clamp / Inf 冲洗 / 选择的折叠就逐 lane 生效。
    /// <c>minX -= padding; … minX = Mathf.Clamp01(minX)</c> 被 clang 并成双 lane 之后，以前整颗留成 <c>arm64.fcmgt(v0, 1f)</c> / <c>arm64.bit(…)</c>。
    /// 64 位 lane（<c>.2d</c>）、整数比较与别的排列照旧整颗留着。
    /// </summary>
    /// <summary>
    /// 32 位元素的两路置换（<c>zip1 v4.2s, v1.2s, v0.2s</c>）只搬 lane，结果每条 lane 是谁在指令里写死了（ARM ARM）：直接写成逐 lane 的插入，
    /// 和按 lane 算的向量运算同一种表示，后面按 lane 拆的趟不用另外认它。
    /// </summary>
    private SemanticExpression? LanePermutation(SsaOperation operation, string mnemonic)
    {
        if (mnemonic == "ext")
        {
            return LaneRotation(operation);
        }

        var operandText = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        // 64 位双字两路置换（`zip1/zip2/uzp1/uzp2/trn1/trn2 v.2d, a.2d, b.2d`）：与 32 位置换同源，按 8 字节 lane 精确展开。
        if (operandText.Contains(".2d", StringComparison.OrdinalIgnoreCase)
            && operation.Inputs.Length == 2
            && mnemonic is "zip1" or "zip2" or "uzp1" or "uzp2" or "trn1" or "trn2")
        {
            var srcLane = mnemonic is "zip1" or "uzp1" or "trn1" ? 0 : 1;
            var ev = operation.Evidence;
            var a = Value(operation.Inputs[0]);
            var b = Value(operation.Inputs[1]);
            var isInt2d = operation.Inputs.Take(2).Any(IsIntegerLaneVector);
            var laneType = isInt2d
                ? (TypeConstraint)new TypeConstraint.Integer(64, Signedness.Unknown, ev)
                : new TypeConstraint.Float(64, ev);
            SemanticExpression Extract64(SemanticExpression src, int idx) =>
                new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [src, new SemanticExpression.Constant((long)idx, new TypeConstraint.Integer(32, Signedness.Signed, ev), ev)],
                    laneType,
                    ev) with { AccessWidth = 8 };
            SemanticExpression Insert64(SemanticExpression host, int idx, SemanticExpression part) =>
                new SemanticExpression.RuntimeIntrinsic(
                    "insert.compound_part",
                    [host, new SemanticExpression.Constant((long)idx, new TypeConstraint.Integer(32, Signedness.Signed, ev), ev), part],
                    PackedVectorType(128, isInt2d, Signedness.Unknown, ev),
                    ev) with { AccessWidth = 8 };
            SemanticExpression packed2d = new SemanticExpression.Constant(0UL, PackedVectorType(128, isInt2d, Signedness.Unknown, ev), ev);
            packed2d = Insert64(packed2d, 0, Extract64(a, srcLane));
            packed2d = Insert64(packed2d, 1, Extract64(b, srcLane));
            return packed2d;
        }

        var lanes = WordLanes(operandText);
        // `rev64 v0.2s, v1.2s`：每个 64 位双字里的 32 位元素倒序（ARM ARM），即相邻两条 lane 对调（Cinemachine FindIntersection 的
        // 叉积 `a.y * b.x - a.x * b.y` 先把 a 的 x、y 对调）。单源，以前整颗留成 `arm64.rev64`。
        if (mnemonic == "rev64" && lanes > 0 && operation.Inputs.Length == 1)
        {
            var source = Value(operation.Inputs[0]);
            var isInt = IsIntegerLaneVector(operation.Inputs[0]);
            SemanticExpression swapped = new SemanticExpression.Constant(0UL, PackedVectorType(lanes * 32, isInt, Signedness.Unknown, operation.Evidence), operation.Evidence);
            for (var lane = 0; lane < lanes; lane++)
            {
                swapped = InsertLane(swapped, lane, InputLane(source, lane ^ 1, operation.Evidence), operation.Evidence);
            }

            return swapped;
        }

        if (lanes == 0 || operation.Inputs.Length != 2)
        {
            return null;
        }

        // 每条结果 lane 的来源：(第几个操作数, 第几条 lane)。
        (int Input, int Lane)[]? order = (mnemonic, lanes) switch
        {
            ("zip1" or "uzp1" or "trn1", 2) => [(0, 0), (1, 0)],
            ("zip2" or "uzp2" or "trn2", 2) => [(0, 1), (1, 1)],
            ("zip1", 4) => [(0, 0), (1, 0), (0, 1), (1, 1)],
            ("zip2", 4) => [(0, 2), (1, 2), (0, 3), (1, 3)],
            ("uzp1", 4) => [(0, 0), (0, 2), (1, 0), (1, 2)],
            ("uzp2", 4) => [(0, 1), (0, 3), (1, 1), (1, 3)],
            ("trn1", 4) => [(0, 0), (1, 0), (0, 2), (1, 2)],
            ("trn2", 4) => [(0, 1), (1, 1), (0, 3), (1, 3)],
            _ => null
        };
        if (order is null)
        {
            return null;
        }

        var evidence = operation.Evidence;
        var inputs = operation.Inputs.Select(input => Value(input)).ToArray();
        var isIntPerm = operation.Inputs.Take(2).Any(IsIntegerLaneVector);
        SemanticExpression packed = new SemanticExpression.Constant(0UL, PackedVectorType(lanes * 32, isIntPerm, Signedness.Unknown, evidence), evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            packed = InsertLane(packed, lane, InputLane(inputs[order[lane].Input], order[lane].Lane, evidence), evidence);
        }

        return packed;
    }

    /// <summary>
    /// <c>ext v2.16b, v0.16b, v4.16b, #12</c> 按 4 字节对齐错位两颗 q：结果是 <c>[a3, b0, b1, b2]</c>。对调两半（<c>#8</c>，也可能搬的是两个 8 字节值，<see cref="SimdExtLaneFolding"/> 认）和字节级的重排不在这里。
    ///
    /// 8 字节的排列（<c>ext v4.8b, v1.8b, v0.8b, #4</c>）错位的是两颗 d：结果只有两条 lane <c>[a1, b0]</c>（ARM ARM：Vm:Vn 拼起来从第 imm 个字节起取一颗
    /// 寄存器宽）。留成 <c>arm64.ext</c> 的话后面看不出排列，一律按 16 字节数——第 1 条成了 a 的第 2 条（g2 TerrainGLBExporter.BuildExportArea
    /// 的 <c>str d4, [x19, #8]</c> 写 center.z 和 extents.x）。
    /// </summary>
    private SemanticExpression? LaneRotation(SsaOperation operation)
    {
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        if (text.Contains(".8b", StringComparison.Ordinal))
        {
            return operation.Inputs.Length >= 3 && ConstantOf(operation.Inputs[2]) == 4UL ? Rotated(lanes: 2, shift: 1) : null;
        }

        var hash = text.LastIndexOf('#');
        if (!text.Contains(".16b", StringComparison.Ordinal)
            || hash < 0
            || operation.Inputs.Length < 2)
        {
            return null;
        }

        var immText = text[(hash + 1)..].Trim();
        var parsedBytes = immText.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? int.TryParse(immText[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var hexBytes) ? hexBytes : -1
            : int.TryParse(immText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var decBytes) ? decBytes : -1;
        if (parsedBytes is not (4 or 12))
        {
            return null;
        }

        return Rotated(lanes: 4, shift: parsedBytes / 4);

        SemanticExpression Rotated(int lanes, int shift)
        {
            var evidence = operation.Evidence;
            var low = Value(operation.Inputs[0]);
            var high = Value(operation.Inputs[1]);
            var isIntRot = operation.Inputs.Take(2).Any(IsIntegerLaneVector);
            SemanticExpression packed = new SemanticExpression.Constant(0UL, PackedVectorType(lanes * 32, isIntRot, Signedness.Unknown, evidence), evidence);
            for (var lane = 0; lane < lanes; lane++)
            {
                var source = lane + shift;
                packed = InsertLane(packed, lane, InputLane(source < lanes ? low : high, source % lanes, evidence), evidence);
            }

            return packed;
        }
    }

    private SemanticExpression? LaneWiseSimd(SsaOperation operation, string mnemonic)
    {
        var family = operation.Attributes?.GetValueOrDefault("family");
        var (lanes, elementBytes) = LaneWiseSimdShape(operation);
        if (lanes == 0 || operation.Inputs.Length == 0)
        {
            return null;
        }

        var bits = elementBytes * 8;
        var evidence = operation.Evidence;
        var inputs = operation.Inputs.Select(input => Value(input)).ToArray();
        var integerMinMax = mnemonic is "smax" or "smin" or "umax" or "umin";
        var integerCompare = family == "simd-compare" && mnemonic.StartsWith("cm", StringComparison.Ordinal);
        var isIntegerVector = integerMinMax || family == "simd-compare" || operation.Inputs.Take(2).Any(IsIntegerLaneVector);
        SemanticExpression packed = new SemanticExpression.Constant(
            0UL,
            PackedVectorType(
                lanes * bits,
                isIntegerVector,
                integerMinMax ? (mnemonic[0] == 'u' ? Signedness.Unsigned : Signedness.Signed) : Signedness.Unknown,
                evidence),
            evidence);
        for (var lane = 0; lane < lanes; lane++)
        {
            // 比较的结果是掩码（整数）；位选择选出来的是被选的那两路之一，跟着它们走：`fcvtzs v0.2s` / `fcvtzs v0.2d` 之后选的是 int / long。
            // 整数 min / max 的元素（输入与结果）是 s / u 前缀说的有 / 无符号整数：lane 读也按它定型，广播的整数立即数
            // （`movi v2.2s, #1`）才读得回那个整数。
            var laneType = integerMinMax
                ? new TypeConstraint.Integer(bits, mnemonic[0] == 'u' ? Signedness.Unsigned : Signedness.Signed, evidence)
                : family == "simd-compare" || operation.Inputs.Take(2).Any(IsIntegerLaneVector)
                    ? (TypeConstraint)new TypeConstraint.Integer(bits, Signedness.Unknown, evidence)
                    : new TypeConstraint.Float(bits, evidence);
            var arguments = inputs
                .Select(input => integerCompare
                    ? IntegerLane(input, lane, evidence, elementBytes)
                    : InputLane(input, lane, evidence, elementBytes))
                .Select(argument => integerMinMax && argument is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } read
                    ? read with { Type = laneType }
                    : argument)
                .ToImmutableArray();
            packed = InsertLane(
                packed,
                lane,
                new SemanticExpression.RuntimeIntrinsic($"arm64.{mnemonic}", arguments, laneType, evidence),
                evidence,
                elementBytes == 8 ? 8 : 0);
        }

        return packed;
    }

    /// <summary>
    /// 这颗向量的各条 lane 是整数：逐元素转成整数（<c>fcvtzs</c> / <c>fcvtzu</c>）、32/64 位元素的整数向量算术，
    /// 或掩码（比较结果）——按位选择 / 按位运算原样传下去。
    /// </summary>
    private bool IsIntegerLaneVector(SsaValueId value)
    {
        if (_integerLaneVectors.TryGetValue(value, out var cached))
        {
            return cached;
        }

        if (Definition(value) is not { } definition)
        {
            return false;
        }

        if (!_activeIntegerLaneVectors.Add(value))
        {
            return false;
        }

        bool result;
        try
        {
            var mnemonic = definition.Attributes?.GetValueOrDefault("mnemonic");
            var text = definition.Attributes?.GetValueOrDefault("operand-text") ?? "";
            var wordLanes = text.Contains(".2s", StringComparison.Ordinal) || text.Contains(".4s", StringComparison.Ordinal);
            var wideIntegerLanes = wordLanes || text.Contains(".2d", StringComparison.Ordinal);
            result = mnemonic is "fcvtzs" or "fcvtzu" && wideIntegerLanes
                || mnemonic is "smax" or "smin" or "umax" or "umin" or "mla" or "mls" && wordLanes
                || mnemonic is "ushl" or "sshl" or "sshr" or "ushr" && (wideIntegerLanes || ShiftedLanes(definition) is not null)
                || definition.Opcode is MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Multiply
                    && wideIntegerLanes
                    && TrySimdLaneCount(definition) is not null
                || definition.Opcode == MachineOpcode.Copy
                    && definition.Attributes?.GetValueOrDefault("vector-splat") == "true"
                    && definition.Inputs.Length >= 1
                    && !InVectorRegister(definition.Inputs)
                    && ConstantOf(definition.Inputs[0]) is null
                || definition.Opcode is MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor
                    && (text.Contains(".8b", StringComparison.Ordinal) || text.Contains(".16b", StringComparison.Ordinal))
                    && definition.Inputs.Any(IsIntegerLaneVector)
                || definition.Attributes?.GetValueOrDefault("family") == "simd-compare";
        }
        finally
        {
            _activeIntegerLaneVectors.Remove(value);
        }

        if (_activeIntegerLaneVectors.Count == 0)
        {
            _integerLaneVectors[value] = result;
        }

        return result;
    }

    /// <summary>
    /// 按 32/64 位 lane 拆的 SIMD 运算的形状（通道数，单通道字节宽）；不拆的指令为 (0, 0)。只看指令本身（族、助记符、排列）以及位选择输入的通道排列。
    /// 比较、位选择之外，取整（<c>frintp</c> 等，<c>Mathf.CeilToInt</c> 的向量内联）与整数、浮点 min / max（<c>Mathf.Clamp(int)</c>、<c>fmax v2.2s</c>）
    /// 也是逐元素的（ARM ARM）；跨 lane 的归约（<c>smaxv</c>）、两两相邻（<c>smaxp</c>）是别的助记符，不在此列。
    /// </summary>
    private (int Lanes, int ElementBytes) LaneWiseSimdShape(SsaOperation operation)
    {
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        return operation.Attributes?.GetValueOrDefault("family") switch
        {
            "simd-compare" when mnemonic is "fcmgt" or "fcmge" or "fcmeq" or "fcmlt" or "fcmle"
                or "cmeq" or "cmgt" or "cmge" or "cmlt" or "cmle" or "cmhi" or "cmhs" or "cmtst" => WordOrDoubleLanes(text),
            "simd-select" when mnemonic is "bit" or "bif" or "bsl" =>
                text.Contains(".16b", StringComparison.Ordinal)
                    ? (operation.Inputs.Any(IsDoubleLaneVector) ? (2, 8) : (4, 4))
                    : text.Contains(".8b", StringComparison.Ordinal) ? (2, 4) : (0, 0),
            // 取绝对值、取负、绝对差的向量形式同样逐元素（spine ScaleTimeline.Apply：`ldur d1, [bone, #0x3c]; fabs v1.2s, v1.2s` 是
            // scaleX、scaleY 各取绝对值；以前整颗 8 字节当一个 double 写成 `Math.Abs(item.scaleX)`）。
            _ when mnemonic is "frintp" or "frintm" or "frintn" or "frinta" or "frintz" or "frintx" or "frinti"
                or "fmax" or "fmin" or "fmaxnm" or "fminnm"
                or "fabs" or "fneg" or "fabd" => WordOrDoubleLanes(text),
            _ when mnemonic is "smax" or "smin" or "umax" or "umin" => (WordLanes(text), 4),
            _ => (0, 0)
        };
    }

    private bool IsDoubleLaneVector(SsaValueId value)
    {
        if (Definition(value) is not { } definition)
        {
            return false;
        }

        var text = definition.Attributes?.GetValueOrDefault("operand-text") ?? "";
        return text.Contains(".2d", StringComparison.Ordinal)
            || definition.Opcode == MachineOpcode.Piece && text.Contains(".d[", StringComparison.Ordinal);
    }

    private static (int Lanes, int ElementBytes) WordOrDoubleLanes(string operands) =>
        operands.Contains(".4s", StringComparison.Ordinal) ? (4, 4)
        : operands.Contains(".2s", StringComparison.Ordinal) ? (2, 4)
        : operands.Contains(".2d", StringComparison.Ordinal) ? (2, 8)
        : (0, 0);

    private static int WordLanes(string operands) =>
        operands.Contains(".4s", StringComparison.Ordinal) ? 4 : operands.Contains(".2s", StringComparison.Ordinal) ? 2 : 0;

    /// <summary>一个 SIMD 输入的第 <paramref name="lane"/> 条 32/64 位 lane；立即数 0（<c>fcmlt v, v, #0.0</c>）每条 lane 都是 0。</summary>
    private SemanticExpression InputLane(SemanticExpression input, int lane, EvidenceSet evidence, int elementBytes = 4) =>
        input is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0
            ? elementBytes == 8
                ? new SemanticExpression.Constant(0d, new TypeConstraint.Float(64, evidence), evidence)
                : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence)
            : TypedLane(CompoundLane(input, lane, evidence, elementBytes), elementBytes);

    /// <summary>
    /// ARM64 里三条指令都置同一组标志，比较的却不是同一件事：<c>cmp a, b</c> 看 <c>a - b</c>，
    /// <c>cmn a, b</c> 看 <c>a + b</c>（也就是 <c>a</c> 和 <c>-b</c> 比），<c>tst a, b</c> 看
    /// <c>a &amp; b</c> 是否为零。不区分就会把 <c>cmn w0, #1</c> 写成 <c>== 1</c>——源码里
    /// 是 <c>== -1</c>，正负都反了。
    /// </summary>
    private (SemanticExpression Left, SemanticExpression Right) CompareOperands(
        SsaOperation operation,
        SemanticExpression left,
        SemanticExpression right)
    {
        // `cmp wN, wM` 只比低 32 位。SSA 里 w 和 x 共用一颗寄存器，定义若是
        // `ldr x`，值仍是 64 位；不截断就会把高半也算进相等。
        var operandText = operation.Attributes?.GetValueOrDefault("operand-text");
        if (IsThirtyTwoBitCompare(operandText))
        {
            left = NarrowCompareOperand(left, operation);
            right = NarrowCompareOperand(right, operation);
            // 两颗在 x 寄存器里的结构体比 w：比的是开头那 4 个字节（第一个成员，不是整颗；`cmp w1, w2`，a.AreaID != b.AreaID）。
            if (left.Type is TypeConstraint.ManagedValue && right.Type is TypeConstraint.ManagedValue)
            {
                var word = new TypeConstraint.Integer(32, Signedness.Unknown, operation.Evidence);
                left = new SemanticExpression.Unary("truncate", left, word, operation.Evidence);
                right = new SemanticExpression.Unary("truncate", right, word, operation.Evidence);
            }
        }
        else if (_abi.ImplicitZeroExtend32To64 && operation.Inputs.Length >= 2 && HasSixtyFourBitRegister(operandText))
        {
            // ARM64（ARM ARM C1.2.4）：明确 64 位寄存器比较（`cmp xN, xM` / `cmp xN, #imm` / `ccmp xN, ...`）中，
            // 当一侧是 32 位 W 指令写入的有符号 32 位整数、另一侧是真正的 64 位伙伴（64 位变量或超出 [0, int.MaxValue] 的常量）时，
            // 硬件已将 W 写的高 32 位清零；显式零扩展可阻止 C# 符号扩展污染高 32 位，同时避免把 32 位等值比较与 `cmp x8, #bound; b.hi` 跳转表守卫误包成 `(ulong)(uint)`。
            var isConditional = operation.Attributes?.GetValueOrDefault("nzcv-immediate") is not null && operation.Inputs.Length >= 3;
            var leftIdx = isConditional ? 1 : 0;
            var rightIdx = isConditional ? 2 : 1;
            var rightIs64 = IsGenuine64BitComparePartner(right, operation.Inputs[rightIdx]);
            var leftIs64 = IsGenuine64BitComparePartner(left, operation.Inputs[leftIdx]);
            if (rightIs64)
            {
                left = ZeroExtend32BitRegisterWrite(operation.Inputs[leftIdx], left, operation.Evidence);
            }

            if (leftIs64)
            {
                right = ZeroExtend32BitRegisterWrite(operation.Inputs[rightIdx], right, operation.Evidence);
            }
        }

        return operation.Attributes?.GetValueOrDefault("comparison-operation") switch
        {
            "add" => (left, Negate(right, operation)),
            "and" => (
                new SemanticExpression.Binary("&", left, right, left.Type, operation.Evidence),
                new SemanticExpression.Constant(0L, left.Type, operation.Evidence)),
            _ => (left, right)
        };
    }

    /// <summary>
    /// 操作数文本里出现 <c>w</c> 寄存器、且没有 <c>x</c> 寄存器，就是 32 位比较。
    /// <c>cmp w8, #1</c> 和 <c>cmp w10, w1</c> 都算；<c>cmp x10, x1</c> 不算。
    /// </summary>
    private static bool IsThirtyTwoBitCompare(string? text)
    {
        if (string.IsNullOrWhiteSpace(text))
        {
            return false;
        }

        var sawWord = false;
        for (var index = 0; index < text.Length; index++)
        {
            var kind = text[index];
            if (kind is not ('w' or 'x'))
            {
                continue;
            }

            if (index > 0 && char.IsLetterOrDigit(text[index - 1]))
            {
                continue;
            }

            var next = index + 1;
            var zero = next + 1 < text.Length
                && text[next] == 'z'
                && text[next + 1] == 'r'
                && (next + 2 >= text.Length || !char.IsLetterOrDigit(text[next + 2]));
            var numbered = next < text.Length && char.IsDigit(text[next]);
            if (!zero && !numbered)
            {
                continue;
            }

            sawWord = true;
            if (kind == 'x')
            {
                return false;
            }
        }

        return sawWord;
    }

    private static bool HasSixtyFourBitRegister(string? text)
    {
        if (string.IsNullOrWhiteSpace(text))
        {
            return false;
        }

        for (var index = 0; index < text.Length; index++)
        {
            if (text[index] != 'x')
            {
                continue;
            }

            if (index > 0 && char.IsLetterOrDigit(text[index - 1]))
            {
                continue;
            }

            var next = index + 1;
            var zero = next + 1 < text.Length
                && text[next] == 'z'
                && text[next + 1] == 'r'
                && (next + 2 >= text.Length || !char.IsLetterOrDigit(text[next + 2]));
            var numbered = next < text.Length && char.IsDigit(text[next]);
            if (zero || numbered)
            {
                return true;
            }
        }

        return false;
    }

    private bool IsGenuine64BitComparePartner(SemanticExpression partner, SsaValueId partnerSsa)
    {
        if (partner is SemanticExpression.Constant)
        {
            return SemanticConstants.TryInt64(partner, out var value)
                && (value < 0 || value > int.MaxValue);
        }

        if (partner.Type is TypeConstraint.Integer { Width: <= 32 })
        {
            return false;
        }

        if (IsKnownZeroUpper32(partnerSsa))
        {
            return false;
        }

        return partner.Type is TypeConstraint.Integer { Width: 64 }
            or TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef;
    }

    /// <summary>
    /// 硬件级高 32 位恒零判定：32 位 W 寄存器写、右移 ≥32 位（<c>lsr x, x, #32</c>，如 <c>Nullable&lt;int&gt;.Value</c> 提取）、
    /// 宽度 ≤32 的无符号位域提取（<c>ubfx</c>）、≤32 位零扩展，或与 ≤0xFFFFFFFF 掩码按位与。
    /// </summary>
    private bool IsKnownZeroUpper32(SsaValueId value)
    {
        if (Definition(value) is not { } def)
        {
            return false;
        }

        if (OperationBits(def) == 32)
        {
            return true;
        }

        var mnemonic = def.Attributes?.GetValueOrDefault("mnemonic", string.Empty) ?? string.Empty;
        if ((def.Opcode == MachineOpcode.LogicalShiftRight || mnemonic == "lsr")
            && def.Inputs.Length >= 2
            && ConstantOf(def.Inputs[1]) is { } shiftAmount
            && shiftAmount >= 32)
        {
            return true;
        }

        if (mnemonic is "ubfx" or "uxtw" or "uxth" or "uxtb")
        {
            if (mnemonic != "ubfx")
            {
                return true;
            }

            if (def.Inputs.Length >= 3 && ConstantOf(def.Inputs[2]) is { } width && width <= 32)
            {
                return true;
            }
        }

        if (def.Opcode == MachineOpcode.ZeroExtend
            && def.Inputs.Length >= 1
            && _source.Values.TryGetValue(def.Inputs[0], out var srcVal)
            && srcVal.Width is > 0 and <= 32)
        {
            return true;
        }

        if ((def.Opcode == MachineOpcode.And || mnemonic == "and")
            && def.Inputs.Length >= 2
            && ((ConstantOf(def.Inputs[1]) is { } rMask && (rMask & ~0xFFFFFFFFUL) == 0)
                || (ConstantOf(def.Inputs[0]) is { } lMask && (lMask & ~0xFFFFFFFFUL) == 0)))
        {
            return true;
        }

        return false;
    }

    private static SemanticExpression NarrowCompareOperand(
        SemanticExpression value,
        SsaOperation operation)
    {
        if (value.Type is not TypeConstraint.Integer { Width: > 32 } wide)
        {
            return value;
        }

        // 32 位比较只取低 32 位：`truncate_32(zero_extend_64(cast_u32(inner)))` 与原 32 位值位级恒等，
        // 直接还原 inner 可保留原托管有符号类型，避免把 `int == int` 劣化为 `(uint)a == (uint)b`。
        if (value is SemanticExpression.Unary
            {
                Operator: "zero_extend",
                Operand: SemanticExpression.Unary
                {
                    Operator: "cast",
                    Operand: { Type: TypeConstraint.Integer { Width: <= 32 } } inner
                }
            })
        {
            return inner;
        }

        if (value is SemanticExpression.Constant
            && SemanticConstants.TryInt64(value, out var number))
        {
            if (number is >= int.MinValue and <= int.MaxValue)
            {
                var signed32 = new TypeConstraint.Integer(32, wide.Signedness, value.Evidence);
                return new SemanticExpression.Constant(unchecked((int)number), signed32, value.Evidence);
            }

            if (number is > int.MaxValue and <= uint.MaxValue)
            {
                var unsigned32 = new TypeConstraint.Integer(32, Signedness.Unsigned, value.Evidence);
                return new SemanticExpression.Constant(unchecked((uint)number), unsigned32, value.Evidence);
            }
        }

        var narrowed = new TypeConstraint.Integer(32, wide.Signedness, value.Evidence);
        return new SemanticExpression.Unary("truncate", value, narrowed, operation.Evidence);
    }

    private static SemanticExpression Negate(SemanticExpression value, SsaOperation operation) =>
        value is SemanticExpression.Constant { Value: { } constant }
        && TryNegate(constant) is { } negated
            ? new SemanticExpression.Constant(negated, value.Type, value.Evidence)
            : new SemanticExpression.Unary("-", value, value.Type, operation.Evidence);

    // 尽量留在原来的宽度里：`cmn w0, #1` 写成 `== -1` 就够了，不必是 `== (long)-1L`。
    private static object? TryNegate(object value) => unchecked(value switch
    {
        sbyte number => (object)(sbyte)-number,
        short number => (short)-number,
        int number => -number,
        long number => -number,
        byte number => -(int)number,
        ushort number => -(int)number,
        uint number => -(long)number,
        ulong number when number <= long.MaxValue => -(long)number,
        // 无符号里放不下负号的，交给一元负号自己去表达。
        _ => null
    });

    private static bool IsAddressOperand(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef;

    /// <summary>
    /// 基址加位移的结果还是那块内存的地址。SSA 先按寄存器宽度把它定成 64 位整数，
    /// 后面的字段、数组元素、整块 memcpy 就只看见 <c>long</c>。
    /// 两侧都是地址时（指针相减）结果是整数距离，保持机器类型。
    /// </summary>
    private static TypeConstraint PointerArithmeticType(
        string name,
        SemanticExpression left,
        SemanticExpression right,
        TypeConstraint machine)
    {
        var leftAddress = IsAddressOperand(left.Type) ? left.Type : null;
        var rightAddress = IsAddressOperand(right.Type) ? right.Type : null;
        if (name == "+" && leftAddress is not null && rightAddress is null)
        {
            return leftAddress;
        }

        if (name == "+" && rightAddress is not null && leftAddress is null)
        {
            return rightAddress;
        }

        if (name == "-" && leftAddress is not null && rightAddress is null)
        {
            return leftAddress;
        }

        return machine;
    }

    /// <summary>
    /// 统一降层全部 <see cref="MachineOpcode.Subpiece"/> 形态：
    /// <list type="bullet">
    /// <item>显式 SIMD lane 提取（<c>mov sd, vn.s[i]</c>、<c>umov</c>、<c>smov</c>、<c>dup</c>）：映射为 <c>load.compound_part</c>；</item>
    /// <item>AAPCS64 <c>clobbers-high64-preserve</c>（<c>v8..v15</c> 跨调用保留低 64 位、抹掉高 64 位）：区分 HFA 多寄存器首元素（<c>v0</c> 仅装第 0 分量）、位宽不超过 64 位的标量/聚合恒等保留，以及真实 128 位多通道向量保留低 64 位通道；</item>
    /// <item>通用字节偏移 <c>Subpiece</c>（ARM32 <c>vfp.subpiece</c> / <c>vmov</c> / <c>umull</c>、x64 高字节寄存器 <c>ah..dh</c> 等）：浮点域映射为对应宽度的 <c>load.compound_part</c>，整数域映射为无符号右移与截断。</item>
    /// </list>
    /// </summary>
    private SemanticExpression LowerSubpiece(SsaOperation operation)
    {
        if (operation.Inputs.Length >= 1
            && operation.Attributes?.GetValueOrDefault("vector-lane") is { } laneText
            && int.TryParse(laneText, out var lane)
            && lane >= 0)
        {
            var evidence = operation.Evidence;
            var splat = operation.Attributes?.GetValueOrDefault("vector-splat") == "true";
            // 广播（`dup vd.2s, vn.s[i]` / `dup vd.2d, vn.d[i]`）的输出是整颗向量寄存器，取出来的那一条是元素宽的标量分量：
            // 按输出寄存器定成 f128 会让按 lane 拆的那趟误判为非标量读；按 element-width 定 32/64 位，同时把元素宽记在 arm64.lane_splat 上。
            var elementBytes = int.TryParse(operation.Attributes?.GetValueOrDefault("element-width"), NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsedElementWidth)
                && parsedElementWidth is 8 or 16 or 32 or 64
                    ? parsedElementWidth / 8
                    : 0;
            var splatBits = elementBytes is 1 or 2 or 4 or 8 ? elementBytes * 8 : 32;
            var isSignedExtract = operation.Attributes?.GetValueOrDefault("sign-extend") == "true";
            // `umov w10, v4.h[i]` / `smov w10, v4.h[i]`：从向量取 1/2/4 字节 lane 零扩展或符号扩展进 32/64 位通用寄存器。
            var partType = splat
                ? OutputType(operation) switch
                {
                    TypeConstraint.Float => new TypeConstraint.Float(splatBits, evidence),
                    TypeConstraint.Integer => new TypeConstraint.Integer(splatBits, Signedness.Unknown, evidence),
                    var other => other
                }
                : isSignedExtract && elementBytes is 1 or 2 or 4
                    ? new TypeConstraint.Integer(elementBytes * 8, Signedness.Signed, evidence)
                    : elementBytes is 1 or 2 && OutputType(operation) is TypeConstraint.Integer
                        ? new TypeConstraint.Integer(elementBytes * 8, Signedness.Unsigned, evidence)
                        : OutputType(operation);
            var part = new SemanticExpression.RuntimeIntrinsic(
                LoadUnknownTrace.Name("LowFloatLane", "load.compound_part"),
                [
                    Value(operation.Inputs[0]),
                    new SemanticExpression.Constant(
                        (long)lane,
                        new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                        evidence)
                ],
                partType,
                evidence)
            {
                AccessWidth = elementBytes
            };
            if (isSignedExtract && !splat)
            {
                return new SemanticExpression.Unary("sign_extend", part, OutputType(operation), evidence);
            }
            // `dup vd.4s, vn.s[i]` / `dup vd.2d, vn.d[i]`：所有 lane 都是这一分量。标量上下文仍读这一条，
            // EXT 这类换位要看到广播，不能在这里收成单个 load.compound_part。
            return splat
                ? new SemanticExpression.RuntimeIntrinsic(
                    "arm64.lane_splat",
                    [partType is TypeConstraint.Float { Width: 32 } && elementBytes is 0 or 4 ? WordLane(part) : part],
                    OutputType(operation),
                    evidence)
                {
                    AccessWidth = elementBytes
                }
                : part;
        }

        if (operation.Inputs.Length == 1
            && operation.Attributes?.GetValueOrDefault("clobbers-high64-preserve") == "true")
        {
            return LowerHigh64PreservedSubpiece(operation);
        }

        if (TryLowerByteOffsetSubpiece(operation) is { } sliced)
        {
            return sliced;
        }

        return Intrinsic(operation, "ssa.subpiece");
    }

    private SemanticExpression LowerHigh64PreservedSubpiece(SsaOperation operation)
    {
        var evidence = operation.Evidence;
        var sourceId = operation.Inputs[0];
        var source = Value(sourceId);

        // 1) AAPCS64 HFA 参数或调用返回值：语义层将首寄存器 v0 绑定为整颗 ManagedValue（如 Vector3/Quaternion/Color），
        //    但硬件层面 v0 仅承载第 0 个浮点元素（s0 = 4B 或 d0 = 8B），后续元素位于 v1..v3。
        //    当源并非来自 >1 个元素的宽内存读（ldr d/q）或多通道 SIMD 拼装时，v8 备份 v0 跨调用保留的就是第 0 分量。
        if (source.Type is TypeConstraint.ManagedValue { Type: var hfaOwner } hfaManaged
            && HfaValuePacking.HomogeneousCount(hfaManaged, _resolvers.Abi) is > 1)
        {
            var elemType = HfaValuePacking.ElementType(hfaManaged, _resolvers.Abi, evidence);
            var elemBytes = elemType is TypeConstraint.Float { Width: 64 } ? 8 : 4;
            if (!HasMultiLaneContentWiderThan(sourceId, elemBytes * 8, checkUntypedLiveInShape: false))
            {
                if (_resolvers.Fields is IInstanceFieldLookup fieldLookup
                    && InstanceOffsetFields.Resolve(hfaOwner, 0, source, fieldLookup, _source.Method.DeclaringType, evidence) is { } firstField)
                {
                    return firstField;
                }

                return TypedLane(CompoundLane(source, 0, evidence, elemBytes), elemBytes);
            }
        }

        // 2) 不超过 64 位的值（标量 float/double、64 位以内整数/引用、Vector2 等 <=8B 值类型、
        //    未决间接调用 v0 或不含 >64 位多通道数据的 SSA 值）：低 64 位完整保留原值。
        if (ConstantOf(sourceId) is { } constBits)
        {
            var outType = OutputType(operation);
            if (outType is TypeConstraint.Unknown)
            {
                outType = new TypeConstraint.Integer(64, Signedness.Unknown, evidence, IsZeroLiteral: constBits == 0);
            }

            return new SemanticExpression.Constant(unchecked((long)constBits), outType, evidence);
        }

        if (source.Type is TypeConstraint.ManagedValue { Type: var valKey }
            && _resolvers.Fields is IInstanceFieldLookup sizeLookup
            && sizeLookup.UnboxedInstanceSize(valKey, _source.Method.DeclaringType) is > 0 and <= 8)
        {
            return source;
        }

        var isKnownScalar64OrLess = source.Type is TypeConstraint.Float { Width: <= 64 }
            or TypeConstraint.Integer { Width: <= 64 }
            or TypeConstraint.Enum
            or TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef
            or TypeConstraint.NativePointer;
        if (!HasMultiLaneContentWiderThan(sourceId, 64, checkUntypedLiveInShape: !isKnownScalar64OrLess))
        {
            return source;
        }

        // 3) 真实 >64 位多通道向量（如 ldr q8 读入 16B 或 .4s/.2d 128 位运算）：调用破坏高 64 位，保留低 64 位通道。
        var doubleLane = IsDoubleLaneVector(sourceId)
            || (_source.Values.TryGetValue(sourceId, out var srcVal)
                && srcVal.Shape.Domain == MachineValueDomain.SimdVector
                && srcVal.Shape.ElementWidth == 64);
        if (doubleLane)
        {
            return IsIntegerLaneVector(sourceId)
                ? IntegerLane(source, 0, evidence, 8)
                : TypedLane(CompoundLane(source, 0, evidence, 8), 8);
        }

        if (OutputType(operation) is TypeConstraint.Float { Width: 32 })
        {
            return TypedLane(CompoundLane(source, 0, evidence, 4), 4);
        }

        if (IsIntegerLaneVector(sourceId))
        {
            SemanticExpression seedInt = new SemanticExpression.Constant(
                0UL,
                new TypeConstraint.Integer(64, Signedness.Unknown, evidence),
                evidence);
            seedInt = InsertLane(seedInt, 0, IntegerLane(source, 0, evidence, 4), evidence, 4);
            return InsertLane(seedInt, 1, IntegerLane(source, 1, evidence, 4), evidence, 4);
        }

        SemanticExpression seedFloat = new SemanticExpression.Constant(
            0d,
            new TypeConstraint.Float(64, evidence),
            evidence);
        seedFloat = InsertLane(seedFloat, 0, TypedLane(CompoundLane(source, 0, evidence, 4), 4), evidence, 4);
        return InsertLane(seedFloat, 1, TypedLane(CompoundLane(source, 1, evidence, 4), 4), evidence, 4);
    }

    private bool HasMultiLaneContentWiderThan(SsaValueId root, int maxBits, bool checkUntypedLiveInShape)
    {
        var visited = new HashSet<SsaValueId>();
        var work = new Queue<SsaValueId>();
        work.Enqueue(root);
        while (work.Count > 0)
        {
            var current = work.Dequeue();
            if (!visited.Add(current) || ConstantOf(current) is not null)
            {
                continue;
            }

            if (Definition(current) is not { } def)
            {
                // `mov v8.16b, v0.16b` 整寄存器搬运会在 SSA 种子合并时给入口 v0 标上 `.16b`（ElementWidth=8, ElementCount=16），
                // 若入口 v0 已按签名绑定为标量或 HFA 形参，它并非 128 位多通道向量；仅对未绑定形参的未知入口向量检查显式多元素形状。
                if (checkUntypedLiveInShape
                    && !_knownValues.ContainsKey(Representative(current))
                    && _source.Values.TryGetValue(current, out var val)
                    && val.Shape.Domain == MachineValueDomain.SimdVector
                    && val.Shape.ElementWidth >= 16
                    && val.Shape.ElementCount > 1
                    && val.Shape.ElementWidth * val.Shape.ElementCount > maxBits)
                {
                    return true;
                }

                continue;
            }

            if (def.Opcode == MachineOpcode.Phi)
            {
                foreach (var phiInput in def.PhiInputs)
                {
                    work.Enqueue(phiInput.Value);
                }

                continue;
            }

            if (def.Opcode == MachineOpcode.Copy
                && def.Inputs.Length == 1
                && def.Attributes?.GetValueOrDefault("vector-splat") != "true")
            {
                work.Enqueue(def.Inputs[0]);
                continue;
            }

            if (def.Opcode == MachineOpcode.Subpiece
                && def.Attributes?.GetValueOrDefault("clobbers-high64-preserve") == "true"
                && def.Inputs.Length == 1)
            {
                if (maxBits < 64)
                {
                    work.Enqueue(def.Inputs[0]);
                }

                continue;
            }

            if (def.Opcode == MachineOpcode.Load && AccessSize(def) * 8 > maxBits)
            {
                return true;
            }

            if (def.Attributes?.GetValueOrDefault("vector-splat") == "true")
            {
                var splatWidth = _source.Values.TryGetValue(current, out var splatOut) ? splatOut.Width : 0;
                if (splatWidth > maxBits)
                {
                    return true;
                }
            }

            if (IsLaneTuple(def))
            {
                if (def.Opcode == MachineOpcode.Piece
                    && def.Attributes?.GetValueOrDefault("vector-insert") == "true"
                    && int.TryParse(def.Attributes.GetValueOrDefault("element-width"), out var insBits)
                    && int.TryParse(def.Attributes.GetValueOrDefault("vector-lane"), out var insLane))
                {
                    if ((insLane + 1) * insBits > maxBits)
                    {
                        return true;
                    }

                    if (def.Inputs.Length > 0)
                    {
                        work.Enqueue(def.Inputs[0]);
                    }

                    continue;
                }

                var tupleBits = VectorFormatEvidence.Parse(def.Attributes?.GetValueOrDefault("operand-text")) is var (eb, lc) && eb > 0 && lc > 0
                    ? eb * lc * 8
                    : (_source.Values.TryGetValue(current, out var defOut) ? defOut.Width : 128);
                if (tupleBits > maxBits)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private SemanticExpression? TryLowerByteOffsetSubpiece(SsaOperation operation)
    {
        if (operation.Inputs.Length == 0
            || operation.Outputs.Length != 1
            || !_source.Values.TryGetValue(operation.Outputs[0], out var outVal)
            || outVal.Width <= 0)
        {
            return null;
        }

        int? byteOffset = operation.Inputs.Length >= 2
            && ConstantOf(operation.Inputs[1]) is { } constOffset
            && constOffset <= int.MaxValue
                ? (int)constOffset
                : TryParseSubpieceOffsetAttribute(operation);
        if (byteOffset is not (>= 0 and var offset))
        {
            return null;
        }

        var evidence = operation.Evidence;
        var outBits = outVal.Width;
        var sourceId = operation.Inputs[0];
        var source = Value(sourceId);
        var inBits = _source.Values.TryGetValue(sourceId, out var inVal) ? inVal.Width : 0;
        var writesGpr = outVal.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address
            || _abi.IsGeneralPurposeRegister(outVal.Variable)
            || WritesGeneralPurposeRegister(operation);

        if (!writesGpr
            && outBits is 32 or 64
            && (offset * 8) % outBits == 0)
        {
            var elemBytes = outBits / 8;
            var laneIndex = offset / elemBytes;
            return TypedLane(CompoundLane(source, laneIndex, evidence, elemBytes), elemBytes);
        }

        if (outBits is not (8 or 16 or 32 or 64))
        {
            return null;
        }

        var bitOffset = offset * 8;
        var carrierBits = Math.Max(inBits, bitOffset + outBits) <= 32 ? 32 : 64;
        var expr = source;
        if (expr.Type is TypeConstraint.Float { Width: var fpBits })
        {
            var rawBits = fpBits is 32 or 64 ? fpBits : carrierBits;
            expr = new SemanticExpression.Unary(
                "bit_cast",
                expr,
                new TypeConstraint.Integer(rawBits, Signedness.Unsigned, evidence),
                evidence);
            carrierBits = Math.Max(carrierBits, rawBits);
        }

        if (bitOffset > 0)
        {
            expr = new SemanticExpression.Binary(
                ">>u",
                expr,
                new SemanticExpression.Constant(
                    (long)bitOffset,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence),
                new TypeConstraint.Integer(carrierBits, Signedness.Unsigned, evidence),
                evidence);
        }

        var targetIntType = OutputType(operation) is TypeConstraint.Integer explicitInt && explicitInt.Width == outBits
            ? explicitInt
            : new TypeConstraint.Integer(outBits, Signedness.Unsigned, evidence);
        var currentBits = expr.Type is TypeConstraint.Integer { Width: var curW } && curW > 0 ? curW : carrierBits;
        return currentBits == outBits
            ? expr
            : new SemanticExpression.Unary("truncate", expr, targetIntType, evidence);
    }

    private static int? TryParseSubpieceOffsetAttribute(SsaOperation operation)
    {
        if (operation.Attributes is null)
        {
            return null;
        }

        foreach (var pair in operation.Attributes)
        {
            if ((pair.Key.Equals("offset", StringComparison.OrdinalIgnoreCase)
                    || pair.Key.Equals("subpiece.offset", StringComparison.OrdinalIgnoreCase))
                && int.TryParse(pair.Value, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed))
            {
                return parsed;
            }
        }

        return null;
    }

    /// <summary>
    /// SIMD <c>mov vd.s[i], vn</c> 是按 lane 插入，保住其它分量；<c>movk</c> 是按 16 位槽
    /// 插入。后者写成 <c>(old &amp; ~mask) | imm</c> 之后，常量折叠就能拼出 <c>0.15f</c>
    /// 的完整位型。前者不能走位运算——立即数没有预移位，mask 会把源 lane 清掉。
    /// </summary>
    private SemanticExpression LowerPiece(SsaOperation operation)
    {
        if (operation.Inputs.Length >= 2
            && operation.Attributes?.GetValueOrDefault("vector-insert") == "true"
            && int.TryParse(
                operation.Attributes.GetValueOrDefault("vector-lane"),
                out var lane)
            && lane >= 0)
        {
            var laneEvidence = operation.Evidence;
            var aggregate = Value(operation.Inputs[0]);
            var inserted = Value(operation.Inputs[1]);
            if (operation.Attributes?.GetValueOrDefault("memory-element") == "true")
            {
                var elementWidth = int.TryParse(
                    operation.Attributes.GetValueOrDefault("element-width"),
                    out var parsedWidth)
                    && parsedWidth > 0
                        ? parsedWidth
                        : 32;
                var address = inserted;
                if (int.TryParse(
                        operation.Attributes.GetValueOrDefault("displacement"),
                        out var displacement)
                    && displacement != 0)
                {
                    address = new SemanticExpression.Binary(
                        "+",
                        address,
                        new SemanticExpression.Constant(
                            (long)displacement,
                            new TypeConstraint.Integer(64, Signedness.Signed, laneEvidence),
                            laneEvidence),
                        address.Type,
                        laneEvidence);
                }

                // 读了多宽记在这次读上（`ld1 {v19.s}[1], [x8]` 是 4 字节）：没记的读在帧槽那几趟里不算读，
                // 入口栈上只读不写的那一格（栈传的 HFA 实参的首个分量）就被当成没人读过的帧变量提升成局部，读出来是 0
                // （trench LeanTween.drawBezierPath 的 c.x、d.x）。
                inserted = new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [address],
                    new TypeConstraint.Float(elementWidth, laneEvidence),
                    laneEvidence)
                {
                    AccessWidth = elementWidth / 8
                };
            }
            if (int.TryParse(
                    operation.Attributes.GetValueOrDefault("source-lane"),
                    out var sourceLane)
                && (sourceLane > 0 || WiderThanElement(inserted.Type, operation)))
            {
                inserted = new SemanticExpression.RuntimeIntrinsic(
                    LoadUnknownTrace.Name("LaneExtract", "load.compound_part"),
                    [
                        inserted,
                        new SemanticExpression.Constant(
                            (long)sourceLane,
                            new TypeConstraint.Integer(32, Signedness.Signed, laneEvidence),
                            laneEvidence)
                    ],
                    // 取出来的是一条 lane，按元素宽定型，不是源寄存器整体（`ins v4.s[1], v1.s[1]` 的 v1 是 64 位）。
                    // 8 / 16 位的元素（`mov v4.h[3], v5.h[3]`）是整数，不是半截 float。
                    int.TryParse(operation.Attributes?.GetValueOrDefault("element-width"), out var extractedBits) && extractedBits is 32 or 64
                        ? new TypeConstraint.Float(extractedBits, laneEvidence)
                        : extractedBits is 8 or 16
                            ? new TypeConstraint.Integer(extractedBits, Signedness.Unknown, laneEvidence)
                            : inserted.Type is TypeConstraint.Float
                                ? inserted.Type
                                : new TypeConstraint.Float(32, laneEvidence),
                    laneEvidence)
                {
                    // 下标的单位是元素宽：`mov v6.d[1], v3.d[1]` 取的是 v3 的第 8..16 字节，不是它的第 1 条 32 位 lane；
                    // `mov v4.h[3], v5.h[3]` 取的是第 6..8 字节。没记宽度的读后面一律按 4 字节一格数。
                    AccessWidth = extractedBits is 8 or 16 or 32 or 64 ? extractedBits / 8 : 0
                };
            }

            var resultType = aggregate.Type is TypeConstraint.ManagedValue
                ? aggregate.Type
                : OutputType(operation);
            // lane 的字节宽记在插入上：下标的单位就是它（插入值的类型照抄源寄存器整体，`ins v4.s[1], v1.s[1]` 会定成 f64）。
            var laneBytes = int.TryParse(operation.Attributes?.GetValueOrDefault("element-width"), out var laneBits) && laneBits is 8 or 16 or 32 or 64
                ? laneBits / 8
                : 0;
            return new SemanticExpression.RuntimeIntrinsic(
                "insert.compound_part",
                [
                    aggregate,
                    new SemanticExpression.Constant(
                        (long)lane,
                        new TypeConstraint.Integer(32, Signedness.Signed, laneEvidence),
                        laneEvidence),
                    inserted
                ],
                resultType,
                laneEvidence)
            {
                AccessWidth = laneBytes
            };
        }

        if (operation.Inputs.Length < 2
            || operation.Attributes?.GetValueOrDefault("preserve-other-bits") != "true"
            || !int.TryParse(
                operation.Attributes.GetValueOrDefault("insert-offset"),
                out var offset)
            || offset < 0)
        {
            return Intrinsic(operation, "ssa.piece");
        }

        var insertWidth = int.TryParse(
            operation.Attributes.GetValueOrDefault("insert-width"),
            out var parsed)
            ? parsed
            : 16;
        if (insertWidth <= 0 || insertWidth > 64 || offset + insertWidth > 64)
        {
            return Intrinsic(operation, "ssa.piece");
        }

        var mask = insertWidth >= 64
            ? ulong.MaxValue
            : ((1UL << insertWidth) - 1) << offset;
        var evidence = operation.Evidence;
        var type = OutputType(operation);
        var cleared = new SemanticExpression.Binary(
            "&",
            Value(operation.Inputs[0]),
            new SemanticExpression.Constant(unchecked((long)~mask), type, evidence),
            type,
            evidence);
        return new SemanticExpression.Binary(
            "|",
            cleared,
            Value(operation.Inputs[1]),
            type,
            evidence);
    }

    private SemanticExpression Logical(SsaOperation operation, string name)
    {
        if (operation.Inputs.Length != 2)
        {
            return Intrinsic(operation, $"ssa.{operation.Opcode.ToString().ToLowerInvariant()}");
        }

        var right = Value(operation.Inputs[1]);
        var invert = operation.Attributes?.GetValueOrDefault("invert-rhs", "false") == "true";
        if (name == "&" && !invert && RedundantNarrowMask(operation) is { } narrow)
        {
            return narrow;
        }

        if (operation.Attributes?.GetValueOrDefault("vector-mask-replicated") == "true"
            && operation.Attributes.GetValueOrDefault("element-width") is ("32" or "16") and var elemWidthText
            && operation.Attributes.GetValueOrDefault("vector-mask-lane") is { } maskHex
            && maskHex.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            && ulong.TryParse(maskHex[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var rawLaneMask))
        {
            // 128 位/64 位向量立即数位运算（如 `bic v0.4s, #0x80, lsl #24` 或 `bic/orr v0.8h, #imm`）：
            // 按每条 32 位段独立作用到全部分量（16 位 lane 两两拼成 32 位段），绝不按 64 位截断清零 [127:64]。
            var vectorBits = int.TryParse(operation.Attributes.GetValueOrDefault("vector-width"), out var vw) && vw is 64 or 128
                ? vw
                : TrySimdLaneCount(operation) is { } sl && sl > 0
                    ? sl * (elemWidthText == "16" ? 16 : 32)
                    : 0;
            var wordLanes = vectorBits / 32;
            if (wordLanes is 2 or 4)
            {
                var laneMask32 = elemWidthText == "16"
                    ? ((rawLaneMask & 0xFFFFUL) << 16) | (rawLaneMask & 0xFFFFUL)
                    : rawLaneMask & 0xFFFFFFFFUL;
                var replicatedMask64 = (laneMask32 << 32) | laneMask32;
                var evidence = operation.Evidence;
                var leftCandidate = Value(operation.Inputs[0]);
                // 防御性保护：若操作数意外被交换（Inputs[0] 是复制掩码常量而 Inputs[1] 是实际向量），改取 Inputs[1]。
                var left = leftCandidate is SemanticExpression.Constant
                    && SemanticConstants.TryInt64(leftCandidate, out var leftConstBits)
                    && unchecked((ulong)leftConstBits) == replicatedMask64
                    && right is not SemanticExpression.Constant
                        ? right
                        : leftCandidate;
                var maskType = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
                var laneMaskExpr = new SemanticExpression.Constant(unchecked((long)(uint)laneMask32), maskType, evidence);
                var isIntImm = IsIntegerLaneVector(operation.Inputs[0]) || left.Type is TypeConstraint.Integer;
                SemanticExpression packed = new SemanticExpression.Constant(0UL, PackedVectorType(wordLanes * 32, isIntImm, Signedness.Unknown, evidence), evidence);
                var intLaneType = new TypeConstraint.Integer(32, Signedness.Unknown, evidence);
                for (var lane = 0; lane < wordLanes; lane++)
                {
                    var leftLane = NarrowSplatWord(left, evidence)
                        ?? (isIntImm ? IntegerLane(left, lane, evidence) : WordLane(CompoundLane(left, lane, evidence)));
                    packed = InsertLane(
                        packed,
                        lane,
                        new SemanticExpression.Binary(name, leftLane, laneMaskExpr, isIntImm ? intLaneType : leftLane.Type, evidence),
                        evidence);
                }

                return packed;
            }
        }

        if (VectorLogicalLanes(operation) is { } lanes)
        {
            // 向量按位运算（`bic v0.8b, v0.8b, v5.8b` 按掩码清 lane）逐位作用，按 32 位一段切开一字不差：拆成每条 lane 一个标量运算、
            // 再插回，lane 级的掩码（逐 lane 比较的结果）才对得上它清掉的那条 lane（`Mathf.Clamp01` 的双 lane 形）。
            var evidence = operation.Evidence;
            var left = Value(operation.Inputs[0]);
            var isIntLogical = operation.Inputs.Take(2).Any(IsIntegerLaneVector)
                || (left.Type is TypeConstraint.Integer && right.Type is TypeConstraint.Integer);
            SemanticExpression packed = new SemanticExpression.Constant(0UL, PackedVectorType(lanes * 32, isIntLogical, Signedness.Unknown, evidence), evidence);
            var intLaneType = new TypeConstraint.Integer(32, Signedness.Unknown, evidence);
            for (var lane = 0; lane < lanes; lane++)
            {
                // 另一边是整数 lane 的向量时，常量那一边的这条 lane 就是那 32 位的整数（`and v2.8b, v2.8b, v6.8b`，v6 = `movi d6, #0x000000ff000000ff`
                // 掩 `c >> 16`、`c >> 8` 的低字节）：按 lane 读一颗常量默认当 float 位模式，掩码 255 就成了 `3.57E-43f`。
                var leftLane = IntegerMaskLane(operation.Inputs[0], operation.Inputs[1], lane, evidence)
                    ?? NarrowSplatWord(left, evidence)
                    ?? (isIntLogical ? IntegerLane(left, lane, evidence) : WordLane(CompoundLane(left, lane, evidence)));
                var rightLane = IntegerMaskLane(operation.Inputs[1], operation.Inputs[0], lane, evidence)
                    ?? NarrowSplatWord(right, evidence)
                    ?? (isIntLogical ? IntegerLane(right, lane, evidence) : WordLane(CompoundLane(right, lane, evidence)));
                if (invert)
                {
                    rightLane = new SemanticExpression.Unary("~", rightLane, isIntLogical ? intLaneType : rightLane.Type, evidence);
                }

                packed = InsertLane(
                    packed,
                    lane,
                    new SemanticExpression.Binary(name, leftLane, rightLane, isIntLogical ? intLaneType : leftLane.Type, evidence),
                    evidence);
            }

            return packed;
        }

        var lhs = Value(operation.Inputs[0]);
        if (_abi.ImplicitZeroExtend32To64 && OperationBits(operation) == 64)
        {
            // `and x8, x20, #0xff`（不含 `bic`）的掩码高 32 位全 0 时，按位与本身就已清零高 32 位，无需多写一层 `(ulong)(uint)`。
            var maskClearsHigh32 = name == "&"
                && !invert
                && ((SemanticConstants.TryInt64(right, out var rMask) && (unchecked((ulong)rMask) & ~0xFFFFFFFFUL) == 0)
                    || (SemanticConstants.TryInt64(lhs, out var lMask) && (unchecked((ulong)lMask) & ~0xFFFFFFFFUL) == 0));
            if (!maskClearsHigh32)
            {
                lhs = ZeroExtend32BitRegisterWrite(operation.Inputs[0], lhs, operation.Evidence);
                right = ZeroExtend32BitRegisterWrite(operation.Inputs[1], right, operation.Evidence);
            }
        }

        if (invert)
        {
            right = new SemanticExpression.Unary(
                "~",
                right,
                right.Type,
                operation.Evidence);
        }

        return new SemanticExpression.Binary(
            name,
            lhs,
            right,
            OutputType(operation),
            operation.Evidence);
    }

    /// <summary>
    /// ARM64（ARM ARM C1.2.4）：任意写 32 位 W 寄存器的指令（如 <c>mov w8, w21</c>、<c>ldr w8, ...</c>）都会把对应 64 位 X 寄存器的高 32 位清零。
    /// 当 64 位按位指令（<c>orr x3, x9, x8</c>）读该寄存器而语义值被定成有符号 32 位 <c>int</c> 时，直接按 C# 拓宽会符号扩展（负数会污染高 32 位），
    /// 必须按硬件语义显式写回 <c>(ulong)(uint)v</c>。
    /// </summary>
    private SemanticExpression ZeroExtend32BitRegisterWrite(SsaValueId input, SemanticExpression operand, EvidenceSet evidence)
    {
        if (operand is SemanticExpression.Constant
            || operand.Type is not TypeConstraint.Integer { Width: <= 32, Signedness: not Signedness.Unsigned }
            || Definition(input) is not { } def
            || OperationBits(def) != 32)
        {
            return operand;
        }

        var u32 = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        var u64 = new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
        return new SemanticExpression.Unary(
            "zero_extend",
            new SemanticExpression.Unary("cast", operand, u32, evidence),
            u64,
            evidence);
    }

    /// <summary>常量操作数（立即数、只读段上的读）与一颗整数 lane 的向量做按位运算时，它的第 <paramref name="lane"/> 条是那 32 位的整数常量；别的情形为 null。</summary>
    private SemanticExpression? IntegerMaskLane(SsaValueId constant, SsaValueId other, int lane, EvidenceSet evidence) =>
        IsIntegerLaneVector(other) && StoredSimdElement(constant, 32, lane) is { } bits
            ? new SemanticExpression.Constant(unchecked((long)bits), new TypeConstraint.Integer(32, Signedness.Unknown, evidence), evidence)
            : null;

    /// <summary>
    /// 两个寄存器操作数的向量按位运算（<c>.8b</c> / <c>.16b</c> 排列）按 32 位切成几段：8 字节 2 段、16 字节 4 段。
    /// 至少一侧是逐 lane 拼出来的值（<c>insert.compound_part</c>）才拆——整颗的位运算（符号位掩码、整数打包）照旧留着。
    /// </summary>
    private int? VectorLogicalLanes(SsaOperation operation)
    {
        var text = operation.Attributes?.GetValueOrDefault("operand-text") ?? "";
        var lanes = text.Contains(".16b", StringComparison.Ordinal) ? 4 : text.Contains(".8b", StringComparison.Ordinal) ? 2 : 0;
        return lanes > 0
            && operation.Inputs.Any(input => Definition(input) is { } definition && IsLaneTuple(definition) && !IsNarrowSplat(definition))
            ? lanes
            : null;
    }

    /// <summary>
    /// 8 / 16 位元素的 splat（<c>movi v0.8b, #1</c>、<c>movi v0.4h, #1</c>）：按 32 位一段切开时每段是元素重复几次拼成的数，
    /// 不是 32 位 lane 拼出来的值。逐字节的按位运算（SLP 并起来的相邻 bool 取反）整颗留着，交给逐字节追踪。
    /// </summary>
    private static bool IsNarrowSplat(SsaOperation definition) =>
        definition.Attributes?.GetValueOrDefault("vector-splat") == "true"
        && VectorFormatEvidence.Parse(definition.Attributes.GetValueOrDefault("operand-text")) is (1 or 2, _);

    /// <summary>窄元素常数 splat 的一段 32 位：元素按宽度重复铺满 4 字节（<c>movi v0.8b, #1</c> 每段是 0x01010101）。不是这种值为 null。</summary>
    private static SemanticExpression? NarrowSplatWord(SemanticExpression value, EvidenceSet evidence)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat",
                Arguments: [SemanticExpression.Constant element],
                AccessWidth: (1 or 2) and var elementBytes
            }
            || element.Value is float or double
            || !SemanticConstants.TryInt64(element, out var bits))
        {
            return null;
        }

        var unit = elementBytes == 1 ? (ulong)(byte)bits : (ulong)(ushort)bits;
        var word = 0UL;
        for (var offset = 0; offset < 4; offset += elementBytes)
        {
            word |= unit << (offset * 8);
        }

        return new SemanticExpression.Constant(word, new TypeConstraint.Integer(32, Signedness.Unknown, evidence), evidence);
    }

    private SemanticExpression.RuntimeIntrinsic Intrinsic(
        SsaOperation operation,
        string name,
        EvidenceSet? evidence = null) =>
        new(
            name,
            Inputs(operation),
            OutputType(operation),
            evidence is null ? operation.Evidence : operation.Evidence.Union(evidence))
        {
            AccessWidth = operation.Opcode == MachineOpcode.Load ? AccessSize(operation) : 0
        };

    private SemanticExpression.Unknown Unknown(SsaOperation operation, string reason) =>
        new(reason, EvidenceAddress(operation.Evidence), OutputType(operation), operation.Evidence);

    private SemanticExpression.RuntimeIntrinsic LowerPhi(SsaOperation operation)
    {
        var inputs = operation.PhiInputs
            .OrderBy(input => input.Predecessor.Id)
            .ToArray();
        var predecessors = string.Join(",", inputs.Select(input => $"b{input.Predecessor.Id}"));
        return new SemanticExpression.RuntimeIntrinsic(
            $"ssa.phi[{predecessors}]",
            inputs.Select(input => Value(input.Value)).ToImmutableArray(),
            OutputType(operation),
            operation.Evidence);
    }

    private ImmutableArray<SemanticExpression> Inputs(SsaOperation operation) =>
        operation.Inputs.Select(Value).ToImmutableArray();

    /// <summary>
    /// 目标 arity 未知的调用的实参：丢掉本方法从未写过的 AAPCS64 实参寄存器。
    ///
    /// 这些槽位里装的是调用者留下的残值——本方法既没有写过它，也没有把它当参数收进来
    /// （自身参数会被绑定，不会落到未绑定 live-in 这条路）。把它们列成实参是在声称
    /// 一件没有依据的事，而不是保留信息。省略数量会作为证据记下来。
    ///
    /// x0 不在此列：它既可能是 this 也可能是首个实参，宁可保留。
    /// </summary>
    private ImmutableArray<SemanticExpression> ArityUnknownArguments(
        SsaOperation operation,
        out int elided)
    {
        var targetIndex = IndirectTargetInputIndex(operation);
        var slots = ArgumentSlotRegisters(operation, targetIndex);
        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        var registers = ImmutableArray.CreateBuilder<string>();
        string RegisterOf(int index) =>
            index == targetIndex ? "target" : slots is not null && index < slots.Length ? slots[index] : "?";
        var dropped = 0;
        _droppedFrameStructureReturn = false;
        _droppedStructureReturn = null;
        var floatRegisters = new SemanticExpression?[8];
        var entryUse = CalleeEntryUse(operation);
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            var input = operation.Inputs[index];
            var value = Value(input);
            _source.Values.TryGetValue(input, out var ssa);
            // 实参格对应哪个寄存器看它在调用输入里的位置，不看值叫什么：`mov x0, x8` 被 SSA 合并后
            // x0 格里的值名叫 x8#n，那仍是 x0 传的实参（object_new 的 klass），不是 sret 指针。
            var slotRegister = slots is not null && index < slots.Length ? slots[index] : ssa?.Variable;
            // 目标指针自己放在实参寄存器里（`ldr x3, [x0, #8]; br x3`）：这一格是跳转目标，不是实参。
            if (index != targetIndex
                && targetIndex is { } target
                && input == operation.Inputs[target]
                && slotRegister == ssa?.Variable)
            {
                dropped++;
                continue;
            }

            // 被调方的机器码证明它不读这颗寄存器：调用点上里面留着什么都不是实参（自己的形参还待在入口寄存器里、上一句的临时量、
            // 下一次调用要用的 MethodInfo）。没读但原样带回、调用方又读结果的（`T Identity(T x)` 只有一句 ret）仍是它传的值；
            // 被调方把结果算进了另一类返回寄存器（写 x0 的 helper 不碰 v0）时那只是调用方留着的状态，不算。
            // 例外是为这次调用装进实参寄存器的 MethodInfo：il2cpp 的调用约定里调用方总传它，非共享的实例体不用它，可这次调用是谁全凭它认。
            // 本方法自己的那颗（还待在入口寄存器里的隐藏形参）不算——它不是装给谁的。
            if (entryUse is { } use
                && slots is not null
                && index < slots.Length
                && !use.Reads(slots[index])
                && !(use.Returns(slots[index]) && !use.OnlyPreserves(slots[index]) && ReadsAfterCall(operation, slots[index]))
                && !(!IsOwnMethodInfo(value) && IsProvenHiddenMethodInfo(input, value)))
            {
                dropped++;
                continue;
            }

            if (index != targetIndex && slotRegister == "x8")
            {
                // x8 是 AAPCS64 的间接结果寄存器，不传实参：MethodInfo* 落在真正的 x8 格里只是取 methodPointer 用过的临时量
                // （`ldr x8, [rgctx, #40]; ldr x23, [x8]; bl 别的函数`），留着的话那次调用会被认成对这个方法的调用。
                // 寄存器布局不明、只能按值名判时，名叫 x8 的值可能其实在实参格里，照旧留下。
                if (slots is null && IsProvenHiddenMethodInfo(input, value))
                {
                    arguments.Add(value);
                    registers.Add(RegisterOf(index));
                    continue;
                }

                // x8 指向本方法栈帧：那是 sret 目的地，被调方会经它写栈。丢掉实参的同时记下这一点。
                // 被调方的机器码证明它先写 x8 再读（调用前的 x8 它没看）时，那只是调用方够远处溢出格的临时基址。
                if (IsFrameAddress(value) && !CalleeIgnoresIndirectResult(operation))
                {
                    _droppedFrameStructureReturn = true;
                    _droppedStructureReturn = FrameAddressExpression(value);
                }
                dropped++;
                continue;
            }

            // 被调用破坏的寄存器虽然"有定义"，但那个定义就是未定义本身，和从未绑定的
            // live-in 一样不该出现在实参里。它在使用点往往已经落成局部变量，所以只看
            // 它是不是破坏产物，不看渲染成什么形态。
            var uninformative = _clobbered.Contains(input)
                || (value is SemanticExpression.Unknown && !_definedValues.Contains(input));
            if (uninformative && IsArgumentRegister(slotRegister) && index != targetIndex)
            {
                // 例外：上一次调用返回 9..16 字节的非 HFA 聚合时，结果占 x0:x1（AAPCS64 返回值规则），
                // x1 是返回值的第 1 个 lane，不是被破坏的垃圾（哪怕之后被 `mov x2, x1` 搬进别的实参寄存器）。
                // 留下这颗值，HfaReturnUseFolding / RegisterWordFieldFolding 会把它写成那次返回值的高半（对应的字段）。
                if (ssa?.Variable is "x1" or "w1"
                    && (_clobbered.Contains(input) ? Definition(input) : KilledBy(input)) is { } producer
                    && ReturnsInTwoGeneralRegisters(producer))
                {
                    arguments.Add(SecondReturnLane(producer, operation.Evidence));
                    registers.Add(RegisterOf(index));
                    continue;
                }

                // 间接调用时，若某个通用实参寄存器里装的是由 `mov xK, x1` 显式搬来的「上一次未解出调用的 x1」
                // （带 LateSecondReturnLaneFolding 记号且槽号 ≠ 源寄存器名，如 `foreach (var kv in dict) ht.Add(kv.Key, kv.Value)` 的 `mov x2, x1`）：
                // 这是有意传递的第二返回字，绝不能当垃圾丢掉；等分派解出后 LateSecondReturnLaneFolding 会把它换成 `load.register_lane(ret, 1)`。
                if (targetIndex is not null
                    && slotRegister is ['x' or 'w', >= '0' and <= '7']
                    && ssa?.Variable is "x1" or "w1"
                    && !string.Equals(slotRegister, ssa.Variable, StringComparison.Ordinal)
                    && value is SemanticExpression.Unknown pendingWord
                    && LateSecondReturnLaneFolding.Producer(pendingWord) is not null)
                {
                    arguments.Add(value);
                    registers.Add(RegisterOf(index));
                    continue;
                }

                // 间接调用（目标还没解出）时 v 寄存器里是上一次调用留下的值：浮点返回原样留在 v0（getter 的结果
                // 不经搬运就喂给虚 setter）。签名没定，不当实参；记在旁路上，等虚分派按 NSRN 取用。
                if (targetIndex is not null
                    && VectorRegisterNumber(slotRegister) is { } vector
                    && (_clobbered.Contains(input) && Definition(input) is { Opcode: MachineOpcode.Call }
                        // 上一次调用返回 HFA 时 v1…v3 也是它留下的（第 k 个元素在 vk），降层记成带记号的 live-in。
                        || value is SemanticExpression.Unknown { Reason: var reason } && LateHfaReturnElementFolding.Producer(reason) is not null))
                {
                    floatRegisters[vector] = value;
                }

                dropped++;
                continue;
            }

            arguments.Add(value);
            registers.Add(RegisterOf(index));
        }

        elided = dropped;
        _argumentRegisters = slots is null ? default : registers.ToImmutable();
        // 中间可能有空位：v1 是显式搬进去的（在实参表里，按 ArgumentRegisters 取），v0、v2 是前面调用留下的（`new Color(c1.r, c2.g, c3.b, 1f)`）。
        // 只留开头连续的那段，后面的就对不上寄存器号了。
        var lastFloat = Array.FindLastIndex(floatRegisters, register => register is not null);
        _droppedFloatRegisters = [.. floatRegisters.Take(lastFloat + 1).Select(register => register ?? SemanticExpression.Unknown.FloatRegisterHole)];
        return arguments.ToImmutable();
    }

    /// <summary>最近一次 <see cref="ArityUnknownArguments"/> 留下的各实参所在寄存器（见 RuntimeIntrinsic.ArgumentRegisters）；寄存器布局不明时为 default。</summary>
    private ImmutableArray<string> _argumentRegisters;

    /// <summary>最近一次 <see cref="ArityUnknownArguments"/> 丢掉的、从 v0 起连续的向量寄存器值（见 RuntimeIntrinsic.FloatRegisters）。</summary>
    private ImmutableArray<SemanticExpression> _droppedFloatRegisters = [];

    /// <summary>v / q / d / s / h / b 寄存器的编号（0–7，AAPCS64 的浮点实参寄存器）。</summary>
    /// <summary>结果写进通用寄存器（x0–x30 / w0–w30）：整数运算按寄存器宽，不是逐 lane 的 SIMD 运算。</summary>
    private bool WritesGeneralPurposeRegister(SsaOperation operation) =>
        operation.Outputs.Length > 0
        && _source.Values.TryGetValue(operation.Outputs[0], out var output)
        && output.Variable is { Length: >= 2 } name
        && name[0] is 'x' or 'w'
        && int.TryParse(name.AsSpan(1), out var number)
        && number is >= 0 and <= 30;

    private static int? VectorRegisterNumber(string? register) =>
        register is { Length: >= 2 } name
        && name[0] is 'v' or 'q' or 'd' or 's' or 'h' or 'b'
        && int.TryParse(name.AsSpan(1), out var number)
        && number is >= 0 and < 8
            ? number
            : null;

    private Dictionary<SsaValueId, SsaOperation>? _killers;

    /// <summary>这颗值是哪条操作的 kill（调用毁掉、但不承载结果的寄存器）。</summary>
    private SsaOperation? KilledBy(SsaValueId value)
    {
        _killers ??= _source.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(operation => operation.Kills.Select(kill => (Kill: kill, Operation: operation)))
            .GroupBy(pair => pair.Kill)
            .ToDictionary(group => group.Key, group => group.First().Operation);
        return _killers.TryGetValue(value, out var operation) ? operation : null;
    }

    /// <summary>
    /// 两寄存器返回值的高半（x1）。偏移 8 处恰好是一个 8 字节字段时就是那个字段，
    /// 否则写成返回值的第 1 个 lane。不能留成未定义值：那会被当成 ABI 占位从实参里剪掉。
    /// </summary>
    private SemanticExpression SecondReturnLane(SsaOperation producer, EvidenceSet evidence)
    {
        var whole = Value(producer.Outputs[0]);
        if (ReturnedValueType(producer) is TypeConstraint.ManagedValue { Type: var owner }
            && _resolvers.Fields?.FindInstanceField(owner, 8) is { } field
            && field.Type is TypeConstraint.ManagedReference
                or TypeConstraint.NativePointer
                or TypeConstraint.Integer { Width: 64 }
                or TypeConstraint.Float { Width: 64 })
        {
            return new SemanticExpression.Field(field.Key, whole, false, field.Type, evidence);
        }

        return RegisterLanes.LoadLane(whole, 1, evidence);
    }

    /// <summary>
    /// 返回 HFA 的调用的第 <paramref name="element"/> 个元素（在 v<paramref name="element"/> 里）：返回值布局上那个偏移的标量字段，
    /// 找不到字段就写成返回值的第 <paramref name="element"/> 条 lane。返回类型不是元素够多的 HFA 时为 null。
    /// </summary>
    private SemanticExpression? HfaReturnElement(SsaOperation call, int element, EvidenceSet evidence)
    {
        if (_resolvers.Abi is not { } abi
            || HfaWhole(call) is not { Type: TypeConstraint.ManagedValue { Type: var owner } managed } whole
            || abi.TryClassifyValueTypeReturn(managed) is not
            {
                IsHomogeneousFloatingAggregate: true,
                HomogeneousElementCount: var count,
                HomogeneousElementKind: var kind
            }
            || element >= count)
        {
            return null;
        }

        var width = kind == Disassembly.Aapcs64TypeKind.Float64 ? 64 : 32;
        if (_resolvers.Fields is IInstanceFieldLookup fields
            && InstanceOffsetFields.Resolve(owner, element * (width / 8), whole, fields, null, evidence)
                is { Type: TypeConstraint.Float { Width: var found } } field
            && found == width)
        {
            return field;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [whole, new SemanticExpression.Constant((long)element, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            new TypeConstraint.Float(width, evidence),
            evidence);
    }

    /// <summary>调用写进的整值局部（见 <see cref="HfaCarrier"/>）；按操作记。</summary>
    private readonly Dictionary<OperationId, SemanticExpression.Local> _hfaCarriers = [];

    /// <summary>返回 HFA 的那次调用的整颗返回值：拆出来的整值局部，否则是 v0 那颗结果（降层约定首个 lane 的寄存器代表整颗值）。</summary>
    private SemanticExpression? HfaWhole(SsaOperation call)
    {
        if (_hfaCarriers.TryGetValue(call.SourceOperation, out var carrier))
        {
            return carrier;
        }

        return call.Outputs.Cast<SsaValueId?>().FirstOrDefault(output =>
                   _source.Values.TryGetValue(output!.Value, out var carried) && carried.Variable == "v0")
               is { } primary
               && _definedValues.Contains(primary)
            ? Value(primary)
            : null;
    }

    /// <summary>
    /// 返回 HFA 的调用（AAPCS64：第 k 个元素在 v<sub>k</sub> 里，每个寄存器一个元素），结果寄存器 v0 的局部却是元素宽的浮点：
    /// 出 SSA 时这次的 v0 和别的路上只装一个分量的 v0 并进了同一个变量，按标量定了型。寄存器里实际是第 0 个元素：
    /// 调用写进一颗新的整值局部，v0 取它的第 0 个元素，随后读到的 v1..v3（<see cref="HfaReturnElement"/>）取同一颗整值局部的元素。
    /// 以前整颗返回值塞进 float 局部，v1..v3 成了未绑定的 live-in（g3 WaveformGenerator.Generate：TransformDirection 的 y、z 写进帧上的
    /// 叉乘临时量，读回来留成 <c>load.unknown(z, 4)</c>）。判据只有返回类型的 ABI 分类与 v0 局部的类型。
    /// </summary>
    private (SemanticExpression.Local Whole, SemanticExpression First)? HfaCarrier(
        SsaOperation call,
        SemanticExpression expression,
        SemanticExpression target)
    {
        if (target is not SemanticExpression.Local { Type: TypeConstraint.Float { Width: var scalarBits } }
            || expression.Type is not TypeConstraint.ManagedValue { Type: var owner } managed
            || _resolvers.Abi is not { } abi
            || abi.TryClassifyValueTypeReturn(managed) is not { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var kind }
            || (kind == Disassembly.Aapcs64TypeKind.Float64 ? 64 : 32) != scalarBits
            || _resolvers.Fields is not IInstanceFieldLookup fields)
        {
            return null;
        }

        var whole = new SemanticExpression.Local(_nextSyntheticLocal, null, managed, call.Evidence);
        if (InstanceOffsetFields.Resolve(owner, 0, whole, fields, null, call.Evidence) is not { Type: TypeConstraint.Float { Width: var first } } field
            || first != scalarBits)
        {
            return null;
        }

        _nextSyntheticLocal++;
        _hfaCarriers[call.SourceOperation] = whole;
        return (whole, field);
    }

    private bool ReturnsInTwoGeneralRegisters(SsaOperation? call) =>
        call is { Opcode: MachineOpcode.Call }
        && _resolvers.Abi is { } abi
        && call.Outputs.Length > 0
        && ReturnedValueType(call) is TypeConstraint.ManagedValue managed
        && Khymics.Decompiler.Metadata.ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(managed));

    /// <summary>
    /// 调用的返回类型。共享泛型实现的地址只说明是哪一份共享代码，隐藏的 <c>MethodInfo*</c> 实参才说明是哪个实例
    /// （libil2cpp 的共享方法体靠它区分实例）：同名方法的实例签名按它代换。
    /// </summary>
    private TypeConstraint ReturnedValueType(SsaOperation call)
    {
        var type = Value(call.Outputs[0]).Type;
        if (type is TypeConstraint.ManagedValue
            || (_resolvers.Fields ?? (object?)_resolvers.MetadataUsages) is not IMethodReturnTypeLookup returns
            || _resolvers.MetadataUsages is not { } usages
            || _resolvers.Calls.ResolveCall(_source, call)?.Value.Method is not { } target)
        {
            return type;
        }

        foreach (var input in call.Inputs)
        {
            if (Definition(input) is { } definition
                && usages.ResolveUsage(_source, definition) is { CanRewrite: true, Value: { Kind: MetadataUsageKind.Method, Method: { } method } }
                // 按定义名比（usage 上的名字带元数记号 `…`1`，共享代码的目标名不带）：与 ProvenInstance 同一口径。
                && SharedGenericUseFolding.MethodDefinitionName(method.Name) == SharedGenericUseFolding.MethodDefinitionName(target.Name)
                && (method.DeclaringType.IsConstructed || method.IsConstructed)
                && returns.MethodReturnType(method) is { } declared)
            {
                return declared;
            }
        }

        // 结果寄存器没人读（只用高半：`var (_, n) = M(); mov x21, x1`）时输出还没定型，按解析出的调用目标的返回类型算。
        return type is TypeConstraint.Unknown && _resolvers.Calls.ResolveCall(_source, call)?.Value.ReturnType is TypeConstraint.ManagedValue resolved
            ? resolved
            : type;
    }

    /// <summary>本方法自己的隐藏 <c>MethodInfo*</c> 形参。</summary>
    private static bool IsOwnMethodInfo(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);

    private bool IsProvenHiddenMethodInfo(
        SsaValueId input,
        SemanticExpression value)
    {
        if (value is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("rgctx.methodinfo", StringComparison.Ordinal)))
        {
            return true;
        }

        // A load may have lost its display name while the resolver still knows
        // that the defining operation reads a Method/RGCTX usage.  Ask the
        // metadata resolver at the defining operation instead of guessing from
        // a pointer-shaped type or an arbitrary constant.
        var definition = Definition(input);
        if (definition is not null
            && _resolvers.MetadataUsages?.ResolveUsage(_source, definition)
                is { CanRewrite: true, Value.Kind: MetadataUsageKind.Method or MetadataUsageKind.RuntimeGenericContext })
        {
            return true;
        }

        return false;
    }

    /// <summary>
    /// 调用输入按 <c>argument-registers</c>（<c>x0-x7,v0-v7,x8</c>）的顺序排，间接目标跟在最后。
    /// 输入个数与这份布局对不上（升 SSA 时被裁过）就返回 <see langword="null"/>，退回按值名判。
    /// </summary>
    private static string[]? ArgumentSlotRegisters(SsaOperation operation, int? targetIndex)
    {
        if (operation.Attributes?.GetValueOrDefault("argument-registers") is not { Length: > 0 } layout)
        {
            return null;
        }

        var names = new List<string>();
        foreach (var part in layout.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
        {
            var dash = part.IndexOf('-');
            if (dash < 0)
            {
                names.Add(part);
                continue;
            }

            var prefix = part[0];
            if (!int.TryParse(part[1..dash], out var from) || !int.TryParse(part[(dash + 2)..], out var to))
            {
                return null;
            }

            for (var register = from; register <= to; register++)
            {
                names.Add($"{prefix}{register}");
            }
        }

        var expected = targetIndex ?? operation.Inputs.Length;
        return expected == names.Count ? names.ToArray() : null;
    }

    /// <summary>
    /// <c>blr xn</c> 的目标在 Call 输入末尾，下标写在
    /// <c>target-input-index</c>。Unity 2022 常把 <c>invoke_impl</c> /
    /// vtable methodPtr 放进 <c>x8</c> 再 <c>blr</c>，不能和 sret 槽一起丢掉。
    /// </summary>
    private static int? IndirectTargetInputIndex(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("indirect") != "true"
            || operation.Attributes.GetValueOrDefault("target-input-index") is not { } text
            || !int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out var index)
            || index < 0
            || index >= operation.Inputs.Length)
        {
            return null;
        }

        return index;
    }

    /// <summary>AAPCS64 的实参寄存器 x1–x7 与 v0–v7（含其窄别名）。</summary>
    private static bool IsArgumentRegister(string? register)
    {
        if (string.IsNullOrEmpty(register) || register.Length != 2)
        {
            return false;
        }

        var index = register[1] - '0';
        return register[0] switch
        {
            'x' or 'w' => index is >= 1 and <= 7,
            'v' or 'd' or 's' or 'q' or 'h' or 'b' => index is >= 0 and <= 7,
            _ => false
        };
    }

    private EvidenceSet WithElisionNote(EvidenceSet evidence, int elided)
    {
        var noted = elided == 0
            ? evidence
            : evidence.Add(new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                "abi.unset-argument-register",
                $"省略 {elided} 个本方法从未写入的实参寄存器；其中是调用者残值，"
                + "不是本次调用传递的值"));
        var intoFrame = _droppedFrameStructureReturn;
        _droppedFrameStructureReturn = false;
        return intoFrame
            ? noted.Add(new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                StructureReturnIntoFrameRule,
                "x8 指向本方法栈帧（sret 目的地）：被调方经它写栈，实参里没有留下"))
            : noted;
    }

    /// <summary>调用经被省略的 x8 往本方法栈帧写 sret 结果：栈上分析不能当它没碰栈。</summary>
    public const string StructureReturnIntoFrameRule = "abi.sret-frame";

    private bool CalleeIgnoresIndirectResult(SsaOperation operation) =>
        CalleeEntryUse(operation) is { } use && (use.General & 1u << EntryRegisterUse.IndirectResult) == 0;

    /// <summary>直接调用的被调方入口上用哪几个传参寄存器（按它的机器码）；间接调用、判不出的为 null。</summary>
    private EntryRegisterUse? CalleeEntryUse(SsaOperation operation) =>
        _resolvers.EntryUses is { } uses && TryInstructionTarget(operation, out var target) ? uses.EntryUse(target) : null;

    /// <summary>
    /// 调用之后调用方读不读这颗寄存器：x0 / v0 是调用的输出，别的返回寄存器记在 kill 上（被读就是当返回值的另一半用）。
    /// 要的是真的读（<see cref="ReadValues"/>）：<c>_usedValues</c> 里「后面的调用把它列在输入里」「v1…v3 有人用就算 v0 也有人用」都算，
    /// 拿它判的话，<c>Object::Unbox</c>（不碰 v0）之后隔一次调用，调用前留在 v0 里的清零向量就成了拆箱的第二个实参。
    /// </summary>
    private bool ReadsAfterCall(SsaOperation call, string register) =>
        (call.Opcode == MachineOpcode.TailCall && CurrentMethodReturnsRegister(register))
        || ResultRead(call, register, ReadValues);

    /// <summary>当前方法在 AAPCS64 下是否经由 <paramref name="register"/> 返回值给调用方（void / 共享缓冲返回方法不经任何寄存器返回）。</summary>
    private bool CurrentMethodReturnsRegister(string register)
    {
        if (IsVoid(_methodModel.ReturnType) || _methodModel.ReturnsThroughSharedBuffer)
        {
            return false;
        }

        if (_methodModel.ReturnType is TypeConstraint.Unknown)
        {
            return true;
        }

        if (_methodModel.ReturnType is TypeConstraint.ManagedValue managed
            && _resolvers.Abi?.TryClassifyValueTypeReturn(managed) is { IsHomogeneousFloatingAggregate: false, Size: > 16 })
        {
            return false;
        }

        foreach (var index in ReturnInputIndices(_methodModel.ReturnType))
        {
            var reg = index switch
            {
                0 => "x0",
                1 => "v0",
                2 => "x1",
                3 => "v1",
                4 => "v2",
                5 => "v3",
                _ => null
            };
            if (reg == register)
            {
                return true;
            }
        }

        return false;
    }

    private HashSet<SsaValueId>? _readValues;

    /// <summary>
    /// 有指令真的读的值。调用把调用点上的实参寄存器全列成输入，那只说明寄存器里有这个值：被调方的机器码不读的那几颗不算读，
    /// 原样带回的看调用之后那颗寄存器有没有人真读（尾调用的带回给了调用方，算读）；被调方判不出的照旧全算。
    /// </summary>
    private HashSet<SsaValueId> ReadValues => _readValues ??= CollectReadValues();

    private HashSet<SsaValueId> CollectReadValues()
    {
        var read = new HashSet<SsaValueId>();
        // 被调方不读、只原样带回的那几格：调用之后同一颗寄存器的值有人真读，它才算读（传递下去：
        // 连着调两次不碰 v0 的 helper，前一次的 v0 不能因为后一次也「带回」它就成了实参——
        // FGS 体里 `get_instance_field_data_pointer(t, field)` 因此多出个 v0，读字段被认成写字段）。
        var passedThrough = new List<(SsaValueId Input, SsaOperation Call, string Register)>();
        foreach (var operation in _source.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
                && CalleeEntryUse(operation) is { } use
                && ArgumentSlotRegisters(operation, IndirectTargetInputIndex(operation)) is { } slots)
            {
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    if (index >= slots.Length || use.Reads(slots[index]) || operation.Opcode == MachineOpcode.TailCall && use.Returns(slots[index]))
                    {
                        read.Add(operation.Inputs[index]);
                    }
                    else if (use.Returns(slots[index]) && !use.OnlyPreserves(slots[index]))
                    {
                        passedThrough.Add((operation.Inputs[index], operation, slots[index]));
                    }
                }

                continue;
            }

            read.UnionWith(UsedInputs(operation));
        }

        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (input, call, register) in passedThrough)
            {
                if (!read.Contains(input) && ResultRead(call, register, read))
                {
                    read.Add(input);
                    changed = true;
                }
            }
        }

        return read;
    }

    /// <summary>调用之后 <paramref name="register"/> 那颗寄存器的值（调用的输出 / kill）在 <paramref name="read"/> 里。</summary>
    private bool ResultRead(SsaOperation call, string register, HashSet<SsaValueId> read) =>
        call.Outputs.Concat(call.Kills).Any(value =>
            read.Contains(value)
            && _source.Values.TryGetValue(value, out var after)
            && after.Variable is { Length: > 1 } variable
            && variable.AsSpan(1).SequenceEqual(register.AsSpan(1))
            && (variable[0] is 'x' or 'w') == (register[0] == 'x'));

    private bool _droppedFrameStructureReturn;

    /// <summary>最近一次 <see cref="ArityUnknownArguments"/> 丢掉的、指向本方法栈帧的 x8（sret 目的地）。</summary>
    private SemanticExpression? _droppedStructureReturn;

    /// <summary>
    /// sret 目的地写成地址算式（<c>sp + k</c>）。IR 里调用的 <c>StructureReturn</c> 若是局部，意思是「结果写进这个变量」，
    /// 不能放一个存着地址的寄存器局部，否则那条地址赋值会被当成被调用覆盖的死写。
    /// 缓冲就在帧基址上（<c>mov x8, sp</c>，位移 0）时这颗值是帧基址局部本身，写成 <c>sp + 0</c>：原样放局部是「结果写进变量 sp」；
    /// 把它的定义（开帧那条 <c>sub sp, sp, #N</c>）展开又成了「入口 sp - N」，按帧基址记槽的各趟认不出那是哪一格。两种写法下
    /// 按地址认「被调方写了哪一格」的趟都看不见这次写，之后读 <c>[sp]</c> 会被接到同一格上别处的写
    /// （Spine Skin.GetAttachments：<c>entry.slotIndex != slotIndex</c> 成了 <c>slotIndex != slotIndex</c>）。
    /// </summary>
    private SemanticExpression FrameAddressExpression(SemanticExpression value)
    {
        if (value is not SemanticExpression.Local local)
        {
            return value;
        }

        if (_abi.IsStackPointerRegister(local.PreferredName)
            || Definition(new SsaValueId(local.Id)) is not { Opcode: MachineOpcode.Add or MachineOpcode.Subtract, Inputs.Length: 2 } arithmetic)
        {
            return new SemanticExpression.Binary(
                "+",
                value,
                new SemanticExpression.Constant(0L, new TypeConstraint.Integer(_abi.PointerBits, Signedness.Signed, value.Evidence), value.Evidence),
                new TypeConstraint.Integer(_abi.PointerBits, Signedness.Unknown, value.Evidence),
                value.Evidence);
        }

        var left = Value(arithmetic.Inputs[0]);
        var right = Value(arithmetic.Inputs[1]);
        return new SemanticExpression.Binary(
            arithmetic.Opcode == MachineOpcode.Add ? "+" : "-",
            left is SemanticExpression.Constant && arithmetic.Opcode == MachineOpcode.Add ? right : left,
            left is SemanticExpression.Constant && arithmetic.Opcode == MachineOpcode.Add ? left : right,
            new TypeConstraint.Integer(_abi.PointerBits, Signedness.Unknown, value.Evidence),
            value.Evidence);
    }

    private SemanticExpression Value(SsaValueId id) => ValueCore(id, null);

    private SemanticExpression ValueWithType(
        SsaValueId id,
        TypeConstraint type) =>
        ValueCore(id, type);

    private SemanticExpression ValueCore(
        SsaValueId id,
        TypeConstraint? refined)
    {
        // 与 φ 目标合并过的版本共用一个变量：定义点直接写目标，边上的搬运就不必发了。
        id = Representative(id);
        if (_knownValues.TryGetValue(id, out var known))
        {
            return known;
        }

        // 元数据推出来的类型比调用点顺手带来的更可靠（φ 汇合处只有它知道这是个数组）；
        // 但若推出来的仅是共享泛型擦除占位（如 FGS 签名带来的 __Il2CppFullySharedGenericType[] / object），
        // 而调用点已按隐藏 MethodInfo* 证出具体实例类型（如 Graphic[] / Image），必须以具体实例类型为准，
        // 防止下游数组元素读取与虚派发被污染成开放 T。
        var refinedType = _inferred.TryGetValue(id, out var inferred)
            ? refined is not null
              && refined is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
              && SharedGenericUseFolding.IsErasedResult(inferred)
              && !SharedGenericUseFolding.IsErasedResult(refined)
              && !(Definition(id)?.Opcode == MachineOpcode.Phi
                   && inferred is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } })
                ? refined
                : inferred
            : refined;

        if (!_source.Values.TryGetValue(id, out var value))
        {
            return new SemanticExpression.Unknown(
                $"SSA 值 {id} 不存在",
                null,
                new TypeConstraint.Unknown(EvidenceSet.Empty),
                EvidenceSet.Empty);
        }

        var constant = _typeModel.ResolveConstant(_source, value);
        if (constant is { CanRewrite: true })
        {
            var expression = new SemanticExpression.Constant(
                constant.Value.Value,
                constant.Value.Type,
                value.Evidence.Union(constant.Evidence));
            return Refine(expression, refinedType) ?? Cache(id, expression);
        }

        if (value.Constant is { } bits)
        {
            var expression = new SemanticExpression.Constant(
                bits,
                value.Type,
                value.Evidence);
            return Refine(expression, refinedType) ?? Cache(id, expression);
        }

        // 调用返回 9–16 字节的非 HFA 聚合时结果占 x0:x1（AAPCS64）：调用之后的 x1 不是被毁的垃圾，
        // 是返回值的 [8,16)。拷进 callee-saved 再读（mov x26, x1）也一样。
        if (!_definedValues.Contains(id)
            && value.Variable is "x1" or "w1"
            && KilledBy(id) is { } producer
            && ReturnsInTwoGeneralRegisters(producer))
        {
            return Cache(id, SecondReturnLane(producer, value.Evidence));
        }

        // HFA 返回（Vector3 在 s0–s2、Quaternion 在 s0–s3：AAPCS64 的返回值与同类型实参走同一组寄存器）：调用之后的
        // v1..v3 是返回值的第 1..3 个元素，不是被毁的垃圾。lifting 的 result-registers 只记 x0,v0，这几条在 SSA 里是 kill；
        // 留成未定义值的话，`fmov s15, s1` 把 up.y 存进 callee-saved、再写进栈传实参区的那几次写会先被当成死写删掉。
        if (!_definedValues.Contains(id)
            && VectorRegisterNumber(value.Variable) is { } element and >= 1 and <= 3
            && KilledBy(id) is { Opcode: MachineOpcode.Call } call
            && HfaReturnElement(call, element, value.Evidence) is { } returned)
        {
            return Cache(id, returned);
        }

        if (!_definedValues.Contains(id))
        {
            // 调用之后读到的 x1，而那次调用的目标降层时还没解出（接口 / 虚分派的 blr）：返回类型说不清，它可能是两寄存器返回值的第二格。
            // 记下调用结果局部，分派解出之后按返回类型决定其寄存器角色。
            var reason = $"未绑定的 SSA live-in {value.Variable}#{value.Version}";
            int? pendingReturnWord = null;
            if (value.Variable is "x1" or "w1"
                && KilledBy(id) is { Opcode: MachineOpcode.Call, Outputs.Length: > 0 } pending
                && _definedValues.Contains(pending.Outputs[0])
                && _resolvers.Calls.ResolveCall(_source, pending) is null
                && Value(pending.Outputs[0]) is SemanticExpression.Local result)
            {
                pendingReturnWord = result.Id;
            }
            // 同理，调用之后读到的 v1..v3：返回类型这时说不清（上面 HFA 那条没接上），记下杀掉它的那次调用的结果局部（v0）和元素号，
            // 解出之后由 LateHfaReturnElementFolding 按返回类型接成那颗返回值的元素，别的趟也据此不把它接给别的调用。
            else if (VectorRegisterNumber(value.Variable) is { } lane and >= 1 and <= 3
                && KilledBy(id) is { Opcode: MachineOpcode.Call } killer
                && HfaWhole(killer) is SemanticExpression.Local carrier)
            {
                reason += LateHfaReturnElementFolding.Marker(carrier.Id, lane);
            }

            var expression = SemanticAbi.UnboundLiveIn(
                value.Variable,
                value.Version,
                EvidenceAddress(value.Evidence),
                value.Type,
                value.Evidence,
                reason) with { PendingReturnWordOf = pendingReturnWord };
            _knownValues[id] = expression;
            return expression;
        }

        // 通用寄存器绝不承载标量浮点类型；避免由 fmov/umov lane 降级反染为 f32。
        if (refinedType is TypeConstraint.Float
            && (_abi.IsGeneralPurposeRegister(value.Variable)
                || (value.Variable is [var gpPrefix, >= '0' and <= '9', ..] && gpPrefix is 'x' or 'w')))
        {
            refinedType = null;
        }

        if (!_locals.TryGetValue(id, out var local))
        {
            local = new SemanticExpression.Local(
                id.Id,
                string.IsNullOrWhiteSpace(value.Variable) ? null : value.Variable,
                refinedType ?? value.Type,
                value.Evidence)
            {
                // 这颗局部就是 SSA 值 id：来源引擎只凭这个身份把语义局部认回 SSA 值。
                SsaIdentity = Analysis.Origins.OriginScope.IdentityOf(_source, id)
            };
            _locals.Add(id, local);
        }
        else if (refinedType is not null && IsMoreSpecific(refinedType, local.Type))
        {
            local = local with { Type = refinedType };
            _locals[id] = local;
        }

        return local;
    }

    private SemanticExpression Cache(SsaValueId id, SemanticExpression expression)
    {
        _knownValues[id] = expression;
        return expression;
    }

    /// <summary>
    /// 常量按谁要它就写成谁的类型：同一个 <c>1</c> 在 bool 形参上是 <c>true</c>、在枚举形参上是
    /// 枚举成员。局部要防类型来回摇摆，所以 <see cref="IsMoreSpecific"/> 卡得很紧；常量没有
    /// 第二个定义点，只要位串在目标类型里写得出来就照使用点的要求写。引用类型例外：只有零能
    /// 写成 <c>null</c>，非零的指针值照原样留着。这一份是给当前使用点的，不进缓存。
    /// </summary>
    private static SemanticExpression? Refine(
        SemanticExpression.Constant constant,
        TypeConstraint? refined)
    {
        if (refined is null || constant.Value is null or string)
        {
            return null;
        }

        var fits = refined switch
        {
            TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float => true,
            TypeConstraint.ManagedValue managed => managed.Type.Namespace == "System",
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef =>
                constant.Value is 0UL or 0L or 0,
            _ => false
        };
        return fits && CSharpTypeName(refined) != CSharpTypeName(constant.Type)
            ? constant with
            {
                Type = refined,
                Evidence = constant.Evidence.Union(refined.Evidence)
            }
            : null;
    }

    private static string CSharpTypeName(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer =>
            $"i{integer.Width}{(integer.Signedness == Signedness.Unsigned ? "u" : string.Empty)}",
        TypeConstraint.Float number => $"f{number.Width}",
        TypeConstraint.Enum enumeration => enumeration.Type.FullName,
        TypeConstraint.ManagedValue managed => managed.Type.FullName,
        TypeConstraint.ManagedReference { Type: { } reference } => reference.FullName,
        _ => type.GetType().Name
    };

    /// <summary>
    /// 局部的类型只许沿"更具体"的方向收敛，不许来回摇摆。指针宽的整数要算在可细化之列：
    /// SSA 先按寄存器宽度把值定成 64 位整数，托管引用的证据往往晚一步才到，若把整数当作
    /// 已定型就会锁死，后面 <c>x0_v321 = phi_tmp</c> 这类赋值会因类型不符编译不过。
    /// </summary>
    private static bool IsMoreSpecific(TypeConstraint candidate, TypeConstraint current)
    {
        if (candidate is TypeConstraint.Unknown)
        {
            return false;
        }

        return current switch
        {
            TypeConstraint.Unknown => true,
            TypeConstraint.NativePointer =>
                candidate is not TypeConstraint.NativePointer,
            TypeConstraint.Integer { Width: not 1, Signedness: not Signedness.Signed, IsCharacter: false, IsZeroLiteral: true } =>
                candidate is TypeConstraint.Float
                    or TypeConstraint.ManagedReference
                    or TypeConstraint.ManagedByRef,
            TypeConstraint.Integer { Width: 64 } =>
                candidate is TypeConstraint.ManagedReference
                    or TypeConstraint.ManagedByRef,
            _ => false
        };
    }

    private TypeConstraint OutputType(SsaOperation operation) =>
        operation.Outputs.Length > 0
        && _source.Values.TryGetValue(operation.Outputs[0], out var output)
            ? output.Type is TypeConstraint.Float { Width: 128 } && ScalarFloatDestinationWidth(operation) is { } scalar
                ? new TypeConstraint.Float(scalar, output.Evidence)
                : output.Type is TypeConstraint.Unknown or TypeConstraint.Conflict && ScalarFloatArithmeticWidth(operation) is { } arithmetic
                    ? new TypeConstraint.Float(arithmetic, output.Evidence)
                    : output.Type
            : new TypeConstraint.Unknown(operation.Evidence);

    /// <summary>
    /// 浮点运算指令写标量 <c>sN</c> / <c>hN</c> / <c>dN</c>（<c>faddp s1, v1.2s</c>、<c>fmaxnmv s0, v0.4s</c>、<c>fadd d0, d1, d2</c>）：
    /// 结果就是那个宽度的浮点数。SSA 没给这颗值定型（Unknown）时按目的寄存器定，否则后面会把它当成「不是 float 的残 lane」
    /// （HFA 打包把 <c>set_sizeDelta(new Vector2(v.x, faddp(…)))</c> 认回整颗 v，丢了改过的 y）。
    /// 比较（fcm* / fac* / fcmp）、转成整数（fcvtz* / fcvta* / fcvtm* / fcvtn* / fcvtp*、fjcvtzs）、fmov 搬的是位，不在此列。
    /// </summary>
    private static int? ScalarFloatArithmeticWidth(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("mnemonic") is not { Length: > 1 } mnemonic
            || (mnemonic[0] != 'f' && mnemonic is not ("scvtf" or "ucvtf"))
            || mnemonic.StartsWith("fcm", StringComparison.Ordinal)
            || mnemonic.StartsWith("fac", StringComparison.Ordinal)
            || mnemonic.StartsWith("fjcvt", StringComparison.Ordinal)
            || mnemonic.Length > 5 && mnemonic.StartsWith("fcvt", StringComparison.Ordinal) && mnemonic[4] is 'z' or 'a' or 'm' or 'n' or 'p'
                && mnemonic[5] is 's' or 'u'
            || mnemonic is "fmov" or "fcmp" or "fcmpe" or "fccmp" or "fccmpe" or "fcsel")
        {
            return null;
        }

        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { Length: > 1 } text)
        {
            return null;
        }

        var end = text.IndexOf(',', StringComparison.Ordinal);
        var destination = (end < 0 ? text : text[..end]).Trim();
        if (destination.Length < 2 || !destination[1..].All(char.IsAsciiDigit))
        {
            return null;
        }

        return destination[0] switch
        {
            's' => 32,
            'h' => 16,
            'd' => 64,
            _ => null
        };
    }

    /// <summary>
    /// 标量浮点指令写 <c>sN</c> / <c>hN</c>（<c>fcsel s0, s3, s0, pl</c>、<c>fmin s1, s0, s1</c>、<c>ldr s4, [x8, #36]</c>）：
    /// 结果是一个单精度 / 半精度标量，高位清零（ARM ARM 标量 FP 写入）。SSA 只记整颗 v 寄存器的 128 位，照抄会把这颗值声明成 double。
    /// <c>dN</c> 不在此列（HFA 的 x、y 两路也按一个 d 寄存器搬），<c>vN.2s</c> 这类向量形式也不在此列。
    /// </summary>
    private static int? ScalarFloatDestinationWidth(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { Length: > 1 } text)
        {
            return null;
        }

        var end = text.IndexOf(',', StringComparison.Ordinal);
        var destination = (end < 0 ? text : text[..end]).Trim();
        if (destination.Length < 2 || !destination[1..].All(char.IsAsciiDigit))
        {
            return null;
        }

        return destination[0] switch
        {
            's' => 32,
            'h' => 16,
            _ => null
        };
    }

    private void EmitResult(
        SsaOperation operation,
        SemanticExpression expression,
        ImmutableArray<SemanticStatement>.Builder statements,
        bool preserveWhenUnused)
    {
        if (operation.Outputs.Length == 0)
        {
            if (preserveWhenUnused)
            {
                statements.Add(new SemanticStatement.Expression(expression, operation.Evidence));
            }

            return;
        }

        // 只写标志的 ALU 指令（`ands/bics/adds/subs/negs wzr/xzr`：结果丢进零寄存器，唯一输出就是 NZCV）：
        // 统一从已降层表达式提取实际操作数（保留移位/扩展修饰及 bics 的 ~rhs），绝不退回裸 `nzcv = a + b`。
        if (operation.Outputs.Length == 1
            && operation.Attributes?.GetValueOrDefault("writes-flags", "false") == "true"
            && TryBuildFlagIntrinsic(operation, expression, out var flagsOnlyIntrinsic))
        {
            statements.Add(new SemanticStatement.Assign(
                Value(operation.Outputs[0]),
                flagsOnlyIntrinsic,
                operation.Evidence));
            return;
        }

        // lane 级 intrinsic（`arm64.smax/umax/fmax/add/mul/scvtf/...`）的实参全都
        // "每条 lane 同值"时，整条就是**标量运算**——按标量重写，下游的 `Math.Max` /
        // 类型折叠才认得（不然它留成 invoke，而且类型还是错的一整颗 128 位）。
        // 只对写 SIMD&FP 寄存器的指令：目的是通用寄存器时（`add x11, x11, w20, uxtw`，扩展寄存器形式没建模才留成同名的 arm64.add）
        // 那是整个寄存器宽的标量运算，没有 lane；按实参的 32 位定型就把 64 位的和截成了 int（BigIntegerCalculator.Add 的进位丢了，静默错码）。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var laneOpName } laneOp
            && IsLaneWiseOperation(laneOpName)
            && !WritesGeneralPurposeRegister(operation)
            && TryBroadcastValue(laneOp) is { } scalarLaneOp)
        {
            expression = scalarLaneOp;
        }

        // 结果落地那一刻就把"lane 一致"事实记下来：后面从**降层自造的局部**
        // （帧槽 / 临时 / 合成值）读它时，事实已经在那儿，不依赖 SSA 还认不认得这枚 id。
        // 两把键都记：SSA 值 id（后续按 id 取值）与**语句里那个局部的 id**（后续读它）。
        // 这里只走"表达式"这一侧（操作数都已落地），不会再触发别的值提前降层。
        RecordBroadcast(operation.Outputs[0], expression);
        var broadcastTarget = ValueWithType(operation.Outputs[0], expression.Type);
        if (broadcastTarget is SemanticExpression.Local broadcastLocal)
        {
            RecordLocalBroadcast(broadcastLocal.Id, expression);
        }

        if (expression is SemanticExpression.Field wideRead
            && WideAccessEvidence.Read(wideRead.Evidence) is { Width: > 4 })
        {
            _wideFieldReads[Representative(operation.Outputs[0]).Id] = wideRead;
            if (broadcastTarget is SemanticExpression.Local wideLocal)
            {
                _wideFieldReads[wideLocal.Id] = wideRead;
            }
        }

        // 从栈槽读回来的值：当初存进去的是"每条 lane 同值"的标量时，事实跟着回来
        // （`str x8,[sp,#k]` … `ldr x9,[sp,#k]` 这种帧里转圈在 il2cpp 产物里很常见）。
        NoteSlotReload(operation, broadcastTarget);

        var writesTrailingFlags = operation.Outputs.Length > 1
            && operation.Attributes?.GetValueOrDefault("writes-flags", "false") == "true";
        SemanticExpression.Local? preMutationSnapshot = null;
        SemanticExpression.RuntimeIntrinsic? trailingFlagsIntrinsic = null;
        if (writesTrailingFlags)
        {
            var flagsOut = operation.Outputs[^1];
            var flagsType = _source.Values.TryGetValue(flagsOut, out var flags)
                ? flags.Type
                : new TypeConstraint.Integer(4, Signedness.Unsigned, operation.Evidence);
            var (flagName, flagArgs) = ExtractFlagProducer(operation, expression);
            // 当指令原地改写源寄存器（`dst == src`）时：
            // 1) `ands`/`bics` 的 NZCV 完全由结果 `dst` 决定（C=V=0），直接以 `arm64.nzcv.result(dst)` 表达；
            // 2) `subs dst, dst, #k`（常量步长）保留原有 `SelfSubtract`/`RebasedSubtract` 惯用循环形态；
            // 3) 其余原地写（`subs w0, w0, w1`、`subs w0, w1, w0`、`adds w0, w0, #k`、`adds w0, w0, w0`、`negs w0, w0`）
            //    在改写 `dst` 之前先拍下前值快照 `pre = dst`，标志引用 `pre`，彻底根除原地覆写后的静默错条件。
            if (broadcastTarget is SemanticExpression.Local dstLocal && FlagArgsReferenceLocal(flagArgs, dstLocal.Id))
            {
                if (flagName == "arm64.nzcv.and")
                {
                    flagName = "arm64.nzcv.result";
                    flagArgs = [broadcastTarget];
                }
                else if (!(flagName == "arm64.nzcv.subtract"
                    && flagArgs is [SemanticExpression.Local subLeft, var subRight]
                    && subLeft.Id == dstLocal.Id
                    && !FlagArgsReferenceLocal([subRight], dstLocal.Id)
                    && SemanticConstants.TryInt64(subRight, out var subStep)
                    && subStep != 0))
                {
                    preMutationSnapshot = new SemanticExpression.Local(
                        _nextSyntheticLocal++,
                        "pre",
                        dstLocal.Type,
                        operation.Evidence);
                    flagArgs =
                    [
                        .. flagArgs.Select(arg => SemanticExpressionMap.Map(
                            arg,
                            node => node is SemanticExpression.Local loc && loc.Id == dstLocal.Id
                                ? preMutationSnapshot with { Type = loc.Type, Evidence = loc.Evidence }
                                : node))
                    ];
                }
            }

            trailingFlagsIntrinsic = new SemanticExpression.RuntimeIntrinsic(
                flagName,
                flagArgs,
                flagsType,
                operation.Evidence);
        }

        if (preMutationSnapshot is not null)
        {
            statements.Add(new SemanticStatement.Assign(
                preMutationSnapshot,
                broadcastTarget,
                operation.Evidence));
        }

        statements.Add(new SemanticStatement.Assign(
            broadcastTarget,
            expression,
            operation.Evidence));
        for (var index = 1; index < operation.Outputs.Length; index++)
        {
            if (index == operation.Outputs.Length - 1
                && trailingFlagsIntrinsic is not null)
            {
                statements.Add(new SemanticStatement.Assign(
                    Value(operation.Outputs[index]),
                    trailingFlagsIntrinsic,
                    operation.Evidence));
                continue;
            }

            // 后变址单元素 NEON 读（`ld1 {v0.s}[1], [x8], #4` / `[x8], x9`）：第 2 个输出是基址寄存器回写 `base + step`。
            if (index == 1
                && operation.Opcode == MachineOpcode.Piece
                && operation.Attributes?.GetValueOrDefault("writeback") == "true"
                && operation.Attributes?.GetValueOrDefault("memory-element") == "true"
                && operation.Inputs.Length >= 2)
            {
                var baseExpr = Value(operation.Inputs[1]);
                SemanticExpression? stepExpr = null;
                if (int.TryParse(operation.Attributes.GetValueOrDefault("post-index-reg-input"), out var regInputIndex)
                    && regInputIndex >= 0
                    && regInputIndex < operation.Inputs.Length)
                {
                    stepExpr = Value(operation.Inputs[regInputIndex]);
                }
                else if (long.TryParse(operation.Attributes.GetValueOrDefault("post-index-step"), out var immStep))
                {
                    stepExpr = new SemanticExpression.Constant(
                        immStep,
                        new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
                        operation.Evidence);
                }
                else if (int.TryParse(operation.Attributes.GetValueOrDefault("element-width"), out var elemBits) && elemBits > 0)
                {
                    stepExpr = new SemanticExpression.Constant(
                        (long)(elemBits / 8),
                        new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
                        operation.Evidence);
                }

                if (stepExpr is not null)
                {
                    statements.Add(new SemanticStatement.Assign(
                        Value(operation.Outputs[index]),
                        new SemanticExpression.RuntimeIntrinsic(
                            WritebackFolding.AddressWriteback,
                            [baseExpr, stepExpr],
                            baseExpr.Type,
                            operation.Evidence),
                        operation.Evidence));
                    continue;
                }
            }

            statements.Add(new SemanticStatement.Assign(
                Value(operation.Outputs[index]),
                new SemanticExpression.Unknown(
                    "多结果操作仅执行一次，其余结果未建模",
                    EvidenceAddress(operation.Evidence),
                    _source.Values.TryGetValue(operation.Outputs[index], out var value)
                        ? value.Type
                        : new TypeConstraint.Unknown(operation.Evidence),
                    operation.Evidence),
                operation.Evidence));
        }
    }

    private bool TryBuildFlagIntrinsic(
        SsaOperation operation,
        SemanticExpression expression,
        out SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        var (flagName, flagArgs) = ExtractFlagProducer(operation, expression);
        if (flagName is not ("arm64.nzcv.and" or "arm64.nzcv.add" or "arm64.nzcv.subtract"))
        {
            intrinsic = null!;
            return false;
        }

        var flagsType = _source.Values.TryGetValue(operation.Outputs[0], out var onlyFlags)
            ? onlyFlags.Type
            : new TypeConstraint.Integer(4, Signedness.Unsigned, operation.Evidence);
        intrinsic = new SemanticExpression.RuntimeIntrinsic(flagName, flagArgs, flagsType, operation.Evidence);
        return true;
    }

    private (string Name, ImmutableArray<SemanticExpression> Arguments) ExtractFlagProducer(
        SsaOperation operation,
        SemanticExpression expression)
    {
        var narrow32 = OperationBits(operation) == 32;
        SemanticExpression FitWidth(SemanticExpression arg) =>
            narrow32 ? NarrowCompareOperand(arg, operation) : arg;

        if (operation.Opcode == MachineOpcode.And && expression is SemanticExpression.Binary { Operator: "&" } logical)
        {
            return ("arm64.nzcv.and", [FitWidth(logical.Left), FitWidth(logical.Right)]);
        }

        if (operation.Opcode == MachineOpcode.Add)
        {
            if (expression is SemanticExpression.Binary { Operator: "+" } added)
            {
                return ("arm64.nzcv.add", [FitWidth(added.Left), FitWidth(added.Right)]);
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pL, var pR] })
            {
                return ("arm64.nzcv.add", [FitWidth(pL), FitWidth(pR)]);
            }
        }

        if (operation.Opcode == MachineOpcode.Subtract)
        {
            if (expression is SemanticExpression.Binary { Operator: "-" } subtracted)
            {
                return ("arm64.nzcv.subtract", [FitWidth(subtracted.Left), FitWidth(subtracted.Right)]);
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var pL, var pR] })
            {
                return ("arm64.nzcv.subtract", [FitWidth(pL), FitWidth(pR)]);
            }
        }

        if (expression is SemanticExpression.Unary { Operator: "-" } negated
            && (operation.Opcode == MachineOpcode.Subtract
                || operation.Attributes?.GetValueOrDefault("mnemonic") is "negs" or "ngcs"))
        {
            var zeroType = narrow32
                ? new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence)
                : new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence);
            return ("arm64.nzcv.subtract", [new SemanticExpression.Constant(0L, zeroType, operation.Evidence), FitWidth(negated.Operand)]);
        }

        var flagOpName = operation.Opcode == MachineOpcode.Opaque
            ? operation.Attributes?.GetValueOrDefault("mnemonic") ?? "opaque"
            : operation.Opcode.ToString().ToLowerInvariant();
        var rawInputs = Inputs(operation);
        return ($"arm64.nzcv.{flagOpName}", narrow32 ? [.. rawInputs.Select(FitWidth)] : rawInputs);
    }

    private static bool FlagArgsReferenceLocal(ImmutableArray<SemanticExpression> args, int localId)
    {
        foreach (var arg in args)
        {
            foreach (var node in SemanticExpressionWalk.All(arg))
            {
                if (node is SemanticExpression.Local loc && loc.Id == localId)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool MustEvaluate(MachineOpcode opcode) =>
        opcode is MachineOpcode.Load
            or MachineOpcode.SignedDivide
            or MachineOpcode.UnsignedDivide
            or MachineOpcode.Opaque;

    private static ulong? EvidenceAddress(EvidenceSet evidence) =>
        evidence.Items.Select(item => item.AddressStart).FirstOrDefault(address => address.HasValue);

    /// <summary>
    /// ARM64 数据运算的移位寄存器操作数：<c>add xd, xn, xm, lsl #k</c> 就是
    /// <c>xn + (xm &lt;&lt; k)</c>。机器层故意把带修饰的加法留成未建模，但移位量写在
    /// operand-text 里，这里按 ISA 展开。<c>sxtw #k</c> / <c>uxtw #k</c>（k = 1..4）
    /// 是数组下标的符号扩展再乘元素宽，和 <c>lsl #k</c> 同一条比例。
    /// <c>#0</c> 只做扩展、不移位，仍留成 intrinsic。ror 也留成 intrinsic。
    /// </summary>
    private SemanticExpression? TryLowerShiftedRegister(SsaOperation operation)
    {
        // bic/orn/eon（invert-rhs）的移位作用在**取反之前**：`bic wd, wn, wm, asr #31`
        // 是 `wn & ~(wm asr #31)`（il2cpp 用它做 `max(len, 0)`）。以前这里对 invert-rhs
        // 直接放弃、留成 `arm64.bic` intrinsic，而下游按 `bic a, b` 折叠的趟看不出
        // 那个被吞掉的移位（a == b 时折成 0），循环条件随之变常数、出口消失。
        var inverted = operation.Attributes?.GetValueOrDefault("invert-rhs") == "true";
        if (operation.Inputs.Length == 2
            && !inverted
            && TryDataOperator(operation.Opcode, out var extendedName)
            && TryParseRegisterExtend(operation, out var signed, out var bits, out var scale)
            && (bits is 8 or 16
                // 不带移位的 `uxtw` / `sxtw`（`sub x9, xzr, w0, uxtw`）只取低 32 位再扩展。源寄存器里是整颗值类型（打包的小结构体）时
                // 高 32 位是别的字段，丢了这次扩展就读成了整个寄存器；整数源照旧按隐式扩展写。
                || bits == 32 && scale == 0 && IsWiderPackedStruct(Value(operation.Inputs[ShiftedRegisterInput(operation)]).Type)
                // 64 位运算、另一个运算数也只有 32 位（`add x11, x11, w20, uxtw`，x11 是 `ldr w11` 读出的 uint）：C# 按两边的类型会在 32 位里算，
                // 隐式扩展等于没写。带移位的 `uxtw #k` 也必须先零扩展再左移，否则有符号 int32 直接按 64 位移位会带出高 32 位符号扩展。
                || bits == 32 && OperationBits(operation) == _abi.PointerBits && _abi.PointerBits == 64
                    && ((!signed && scale > 0)
                        || (scale == 0 && Value(operation.Inputs[ShiftedRegisterInput(operation) == 0 ? 1 : 0]).Type is TypeConstraint.Integer { Width: <= 32 })
                        || (!signed && scale == 0 && Value(operation.Inputs[ShiftedRegisterInput(operation) == 0 ? 1 : 0]).Type is TypeConstraint.Integer))))
        {
            var extendedIndex = ShiftedRegisterInput(operation);
            var plain = Value(operation.Inputs[extendedIndex == 0 ? 1 : 0]);
            var extended = ExtendedRegister(Value(operation.Inputs[extendedIndex]), signed, bits, scale, operation);
            return extendedName is "+" or "-" && IsAddressOperand(plain.Type) && OperationBits(operation) == _abi.PointerBits
                ? new SemanticExpression.RuntimeIntrinsic(
                    extendedName == "+" ? "ptr.add" : "ptr.subtract",
                    [plain, extended],
                    PointerArithmeticType(extendedName, plain, extended, OutputType(operation)),
                    operation.Evidence)
                : new SemanticExpression.Binary(extendedName, plain, extended, OutputType(operation), operation.Evidence);
        }

        if (operation.Inputs.Length != 2
            || !TryDataOperator(operation.Opcode, out var name)
            || !TryParseRegisterShift(operation, out var shiftOperator, out var amount))
        {
            return null;
        }

        var shiftedIndex = ShiftedRegisterInput(operation);
        var unshifted = Value(operation.Inputs[shiftedIndex == 0 ? 1 : 0]);
        var shifted = Value(operation.Inputs[shiftedIndex]);
        if (amount > 0)
        {
            // Rm 才带 lsl。元素宽是 2 的幂时编译器偶尔把数组放在 Rm：
            // `add x, i, arr, lsl #k`（k = 1..4）。那次移位是元素比例，
            // 语义仍是 `arr + (i << k)`。只在这个范围内交换；
            // `lsl #32` 是 `(len << 32) + (-1 << 32)`，用来算 `arr[len - 1]`，
            // 不能因为长度像指针就把移位挪走。
            if (!inverted
                && amount <= 4
                && IsAddressOperand(shifted.Type)
                && !IsAddressOperand(unshifted.Type))
            {
                (unshifted, shifted) = (shifted, unshifted);
            }

            // 移位按这条指令的数据宽做（ARM ARM ShiftReg(m, type, amount, datasize)）：`add x0, x8, x9, lsl #48` 里 x9 装的是 byte，
            // 移位仍是 64 位的；按操作数的类型定成 32 位，C# 里 `num8 << 48` 的移位数按 5 位取模成了 16（Mirror Compression.DecompressVarUInt）。
            var opBits = OperationBits(operation);
            var shiftType = shifted.Type is TypeConstraint.Integer integer && integer.Width != opBits
                ? integer with { Width = opBits, IsCharacter = false }
                : shifted.Type;
            shifted = new SemanticExpression.Binary(
                shiftOperator,
                shifted,
                new SemanticExpression.Constant(
                    (long)amount,
                    new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                    operation.Evidence),
                shiftType,
                operation.Evidence);
        }

        if (inverted)
        {
            shifted = new SemanticExpression.Unary("~", shifted, shifted.Type, operation.Evidence);
            return new SemanticExpression.Binary(
                name,
                unshifted,
                shifted,
                OutputType(operation),
                operation.Evidence);
        }

        if (name is "+" or "-"
            && OperationBits(operation) == _abi.PointerBits
            && (IsAddressOperand(unshifted.Type) || IsAddressOperand(shifted.Type)))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name == "+" ? "ptr.add" : "ptr.subtract",
                [unshifted, shifted],
                PointerArithmeticType(name, unshifted, shifted, OutputType(operation)),
                operation.Evidence);
        }

        return new SemanticExpression.Binary(
            name,
            unshifted,
            shifted,
            OutputType(operation),
            operation.Evidence);
    }

    /// <summary>
    /// 操作数文本里，紧挨在 <c>lsl/lsr/asr</c> 前的那个寄存器才是 Rm。
    /// 常数折叠之后它不一定还在 <c>Inputs[1]</c>。对不上就保持旧约定：第二源。
    /// </summary>
    private int ShiftedRegisterInput(SsaOperation operation)
    {
        if (operation.Inputs.Length != 2
            || operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return 1;
        }

        var marker = -1;
        foreach (var needle in new[] { ", lsl #", ", lsr #", ", asr #", ", sxtw", ", uxtw", ", sxth", ", uxth", ", sxtb", ", uxtb", ", sxtx", ", uxtx" })
        {
            var index = text.LastIndexOf(needle, StringComparison.OrdinalIgnoreCase);
            if (index > marker)
            {
                marker = index;
            }
        }

        if (marker <= 0)
        {
            return 1;
        }

        var head = text[..marker];
        var parts = head.Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
        if (parts.Length == 0)
        {
            return 1;
        }

        // 从后往前找：Rm 是最后一个源。第一源可能是别的寄存器抄来的一版同名值（`ldr x9, [sp]` 读回 x8 的溢出，SSA 里它还叫 x8），
        // 按名字先碰上它就把 `x9 + (w8 << 2)` 写成了 `w8 + (x9 << 2)`。
        var shiftedName = parts[^1].Split(' ', StringSplitOptions.RemoveEmptyEntries)[0];
        for (var index = operation.Inputs.Length - 1; index >= 0; index--)
        {
            if (_source.Values.TryGetValue(operation.Inputs[index], out var value)
                && SameGeneralRegister(value.Variable, shiftedName))
            {
                return index;
            }
        }

        return 1;
    }

    private static bool SameGeneralRegister(string? variable, string token)
    {
        if (string.IsNullOrEmpty(variable))
        {
            return false;
        }

        variable = variable.ToLowerInvariant();
        token = token.ToLowerInvariant();
        if (variable == token)
        {
            return true;
        }

        return variable.Length >= 2
            && token.Length >= 2
            && variable[1..] == token[1..]
            && variable[0] is 'x' or 'w'
            && token[0] is 'x' or 'w';
    }

    /// <summary>
    /// <c>ldr wt, [xn, wm, sxtw #2]</c> / <c>lsl #k</c>：按下标比例取数。
    /// 基址不是托管数组时，数组惯用式认不出，至少把移位留在 <c>load.unknown</c> 里，
    /// 后面按越界检查读常量表。
    /// </summary>
    private SemanticExpression? TryLowerIndexedLoad(SsaOperation operation)
    {
        if (operation.Opcode != MachineOpcode.Load
            || operation.Inputs.Length != 2
            || !TryIndexedLoadShift(operation, out var amount))
        {
            return null;
        }

        var index = ApplyIndexExtend(operation, Value(operation.Inputs[1]));
        if (amount > 0)
        {
            index = new SemanticExpression.Binary(
                "<<",
                index,
                new SemanticExpression.Constant(
                    (long)amount,
                    new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                    operation.Evidence),
                index.Type,
                operation.Evidence);
        }

        // 访问宽度和别的读一样带上：元素 / 字段按宽度认，不能只看结果类型（游标上的这一读结果还是 Unknown）。
        return new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [Value(operation.Inputs[0]), index],
            IsFloatTableRead(operation) ? new TypeConstraint.Float(AccessSize(operation) * 8, operation.Evidence) : OutputType(operation),
            operation.Evidence)
        {
            AccessWidth = AccessSize(operation)
        };
    }

    /// <summary>
    /// 常量基址上按下标读进 s / d 寄存器：clang 把只返回浮点常数的稠密 switch 变成的只读表（<c>ldr s1, [x8, w0, sxtw #2]</c>）。
    /// 结果类型这时还不知道，表里的格子按 IEEE 解要靠它。读进来马上转浮点（scvtf）的是整数表。
    /// </summary>
    private bool IsFloatTableRead(SsaOperation operation)
    {
        if (operation.Outputs.Length != 1
            || OutputType(operation) is not TypeConstraint.Unknown
            || AccessSize(operation) is not (4 or 8)
            || Value(operation.Inputs[0]) is not SemanticExpression.Constant
            || !_source.Values.TryGetValue(operation.Outputs[0], out var output)
            || !output.Variable.StartsWith('v'))
        {
            return false;
        }

        return !_source.Blocks.Values
            .SelectMany(block => block.Operations)
            .Any(use => use.Inputs.Contains(operation.Outputs[0])
                && use.Attributes?.GetValueOrDefault("mnemonic") is "scvtf" or "ucvtf");
    }

    private SemanticExpression ApplyIndexExtend(SsaOperation operation, SemanticExpression index)
    {
        var extend = operation.Attributes?.GetValueOrDefault("index-extend")?.ToLowerInvariant();
        if (string.IsNullOrEmpty(extend)
            && operation.Attributes?.GetValueOrDefault("operand-text") is { } opText)
        {
            if (opText.Contains(", uxtw", StringComparison.OrdinalIgnoreCase))
            {
                extend = "uxtw";
            }
            else if (opText.Contains(", sxtw", StringComparison.OrdinalIgnoreCase))
            {
                extend = "sxtw";
            }
        }

        if (extend is not ("sxtw" or "uxtw"))
        {
            return index;
        }

        var signed = extend == "sxtw";
        if (index.Type is TypeConstraint.Integer { Width: <= 32 } integer
            && (signed ? integer.Signedness == Signedness.Signed : integer.Signedness == Signedness.Unsigned))
        {
            return index;
        }

        var word = new TypeConstraint.Integer(32, signed ? Signedness.Signed : Signedness.Unsigned, operation.Evidence);
        var wide = new TypeConstraint.Integer(_abi.PointerBits, signed ? Signedness.Signed : Signedness.Unsigned, operation.Evidence);
        var narrowed = index.Type is TypeConstraint.Integer { Width: <= 32 }
            ? index
            : new SemanticExpression.Unary("truncate", index, word, operation.Evidence);
        if (!signed
            && narrowed is not SemanticExpression.Constant
            && narrowed.Type is TypeConstraint.Integer { Width: <= 32, Signedness: not Signedness.Unsigned } intOp)
        {
            narrowed = new SemanticExpression.Unary(
                "cast",
                narrowed,
                new TypeConstraint.Integer(intOp.Width, Signedness.Unsigned, operation.Evidence),
                operation.Evidence);
        }

        return wide.Width <= 32
            ? narrowed
            : new SemanticExpression.Unary(signed ? "sign_extend" : "zero_extend", narrowed, wide, operation.Evidence);
    }

    private static bool TryIndexedLoadShift(SsaOperation operation, out int amount)
    {
        if (TryAttributeInt(operation, "index-shift", out amount)
            && amount is >= 0 and <= 4)
        {
            return true;
        }

        return TryParseIndexExtendShift(operation, out amount);
    }

    /// <summary>
    /// 寻址里的 <c>sxtw #2</c> / <c>uxtw #2</c> 与 <c>lsl #2</c> 一样是元素宽，
    /// 不是数据运算上未建模的扩展。
    /// </summary>
    private static bool TryParseIndexExtendShift(SsaOperation operation, out int amount)
    {
        amount = 0;
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return false;
        }

        string[] markers = [", lsl #", ", sxtw #", ", uxtw #", ", sxth #", ", uxth #"];
        var best = -1;
        var shift = 0;
        foreach (var marker in markers)
        {
            var index = text.LastIndexOf(marker, StringComparison.OrdinalIgnoreCase);
            if (index < 0 || index < best)
            {
                continue;
            }

            var digits = text[(index + marker.Length)..];
            var end = 0;
            while (end < digits.Length && char.IsAsciiDigit(digits[end]))
            {
                end++;
            }

            if (end == 0
                || !int.TryParse(
                    digits[..end],
                    NumberStyles.None,
                    CultureInfo.InvariantCulture,
                    out var parsed)
                || parsed is < 0 or > 4)
            {
                continue;
            }

            best = index;
            shift = parsed;
        }

        if (best >= 0)
        {
            amount = shift;
            return true;
        }

        if (text.Contains(", sxtw", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", uxtw", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", sxth", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", uxth", StringComparison.OrdinalIgnoreCase))
        {
            amount = 0;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 比较（<c>cmp / cmn / tst</c>）的第二源带移位或扩展：<c>cmp w8, w0, lsr #24</c> 比的是 <c>w0 &gt;&gt; 24</c>。
    /// 按 ARM ARM 的 ShiftReg / ExtendReg 把修饰后的操作数建出来，再走普通比较；丢掉修饰就比错了值。
    /// </summary>
    private SemanticExpression? TryLowerModifiedCompare(SsaOperation operation)
    {
        if (operation.Opcode != MachineOpcode.Compare || operation.Inputs.Length != 2)
        {
            return null;
        }

        var modifiedIndex = ShiftedRegisterInput(operation);
        var plain = Value(operation.Inputs[modifiedIndex == 0 ? 1 : 0]);
        var modified = Value(operation.Inputs[modifiedIndex]);
        if (TryParseRegisterExtend(operation, out var signed, out var bits, out var scale))
        {
            modified = ExtendedRegister(modified, signed, bits, scale, operation);
        }
        else if (TryParseRegisterShift(operation, out var shiftOperator, out var amount) && shiftOperator is "<<" or ">>u" or ">>")
        {
            // 移位在操作宽度上做（`cmp w8, w0, lsr #24` 是 32 位右移）：结果按操作宽度的整数定型。
            modified = amount == 0
                ? modified
                : new SemanticExpression.Binary(
                    shiftOperator,
                    modified,
                    new SemanticExpression.Constant((long)amount, new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence), operation.Evidence),
                    new TypeConstraint.Integer(
                        OperationBits(operation),
                        shiftOperator switch { ">>u" => Signedness.Unsigned, ">>" => Signedness.Signed, _ => Signedness.Unknown },
                        operation.Evidence),
                    operation.Evidence);
        }
        else
        {
            return null;
        }

        var (left, right) = CompareOperands(
            operation,
            modifiedIndex == 0 ? modified : plain,
            modifiedIndex == 0 ? plain : modified);
        return new SemanticExpression.Binary("compare", left, right, OutputType(operation), operation.Evidence);
    }

    /// <summary>扩展寄存器操作数 <c>uxt{b,h,w,x} / sxt{b,h,w,x} [#0..4]</c>：取低几位、零 / 符号扩展，再左移。</summary>
    private static bool TryParseRegisterExtend(SsaOperation operation, out bool signed, out int bits, out int scale)
    {
        signed = false;
        bits = 0;
        scale = 0;
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text || text.Contains('['))
        {
            return false;
        }

        var last = text[(text.LastIndexOf(',') + 1)..].Trim();
        var space = last.IndexOf(' ');
        var kind = (space < 0 ? last : last[..space]).ToLowerInvariant();
        if (kind.Length != 4 || kind[1..3] != "xt" || kind[0] is not ('u' or 's'))
        {
            return false;
        }

        bits = kind[3] switch
        {
            'b' => 8,
            'h' => 16,
            'w' => 32,
            'x' => 64,
            _ => 0
        };
        signed = kind[0] == 's';
        if (bits == 0)
        {
            return false;
        }

        if (space >= 0)
        {
            var amount = last[(space + 1)..].Trim().TrimStart('#');
            if (!int.TryParse(amount, NumberStyles.None, CultureInfo.InvariantCulture, out scale) || scale is < 0 or > 4)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>ExtendReg：寄存器的低 <paramref name="bits"/> 位零扩展（<c>&amp; 掩码</c>）或符号扩展，再左移 <paramref name="scale"/>。</summary>
    private SemanticExpression ExtendedRegister(SemanticExpression value, bool signed, int bits, int scale, SsaOperation operation)
    {
        var evidence = operation.Evidence;
        var wide = OperationBits(operation);
        var extended = bits >= wide
            ? value
            : signed
                ? new SemanticExpression.Unary(
                    "sign_extend",
                    new SemanticExpression.Unary("truncate", value, new TypeConstraint.Integer(bits, Signedness.Signed, evidence), evidence),
                    new TypeConstraint.Integer(wide, Signedness.Signed, evidence),
                    evidence)
                : new SemanticExpression.Binary(
                    "&",
                    value,
                    new SemanticExpression.Constant((long)((1UL << bits) - 1), new TypeConstraint.Integer(wide, Signedness.Unsigned, evidence), evidence),
                    new TypeConstraint.Integer(wide, Signedness.Unsigned, evidence),
                    evidence);
        return scale == 0
            ? extended
            : new SemanticExpression.Binary(
                "<<",
                extended,
                new SemanticExpression.Constant((long)scale, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                extended.Type,
                evidence);
    }

    /// <summary>
    /// 寄存器里装的是比 4 字节宽、不是枚举的值类型（打包的小结构体）：按 W 读它只读到开头 4 个字节。枚举在 IR 里也标成值类型，
    /// 它的 W 读就是整颗值（switch 的 `cbz w0` 是 case 0），不在此列。
    /// </summary>
    private bool IsWiderPackedStruct(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && _resolvers.Fields is IInstanceFieldLookup fields
        && fields.UnboxedInstanceSize(key) is > 4
        && fields.FindInstanceField(key, 0) is not { Key.Name: "value__" };

    /// <summary>操作宽度：优先从目标操作数寄存器宽判定，其次从 SSA 输出宽度与 ABI 指针宽判定。</summary>
    private int OperationBits(SsaOperation operation)
    {
        var operandText = operation.Attributes?.GetValueOrDefault("operand-text");
        if (_abi.TryGetOperandRegisterWidth(operandText) is { } regWidth)
        {
            return regWidth;
        }

        if (operandText?.TrimStart() is { Length: > 0 } text && text[0] is 'w' or 'W')
        {
            return 32;
        }

        if (operation.Outputs.Length == 1
            && _source.Values.TryGetValue(operation.Outputs[0], out var outValue)
            && outValue.Width is 32 or 64)
        {
            return outValue.Width;
        }

        return _abi.PointerBits;
    }

    private static bool TryDataOperator(MachineOpcode opcode, out string name)
    {
        name = opcode switch
        {
            MachineOpcode.Add => "+",
            MachineOpcode.Subtract => "-",
            MachineOpcode.And => "&",
            MachineOpcode.Or => "|",
            MachineOpcode.Xor => "^",
            _ => ""
        };
        return name.Length > 0;
    }

    /// <summary>
    /// 从 <c>x8, x8, x8, lsl #2</c> 这类操作数文本取出最后一个移位。
    /// 数组路径另有 0..4 的元素宽限制；这里按 ARM64 允许到 63。
    /// </summary>
    private static bool TryParseRegisterShift(
        SsaOperation operation,
        out string shiftOperator,
        out int amount)
    {
        shiftOperator = "";
        amount = 0;
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return false;
        }

        (string Marker, string Operator, int Min, int Max)[] shifts =
        [
            (", lsl #", "<<", 0, 63),
            (", lsr #", ">>u", 0, 63),
            (", asr #", ">>", 0, 63),
            // ADD (extended register)：#1..4 才是元素比例。#0 只符号扩展，不能当成移位。
            (", sxtw #", "<<", 1, 4),
            (", uxtw #", "<<", 1, 4),
            (", sxth #", "<<", 1, 4),
            (", uxth #", "<<", 1, 4)
        ];
        var best = -1;
        foreach (var (marker, op, min, max) in shifts)
        {
            var index = text.LastIndexOf(marker, StringComparison.OrdinalIgnoreCase);
            if (index < 0 || index < best)
            {
                continue;
            }

            var digits = text[(index + marker.Length)..];
            var end = 0;
            while (end < digits.Length && char.IsAsciiDigit(digits[end]))
            {
                end++;
            }

            if (end == 0
                || !int.TryParse(
                    digits[..end],
                    NumberStyles.None,
                    CultureInfo.InvariantCulture,
                    out var shift)
                || shift < min || shift > max)
            {
                continue;
            }

            best = index;
            shiftOperator = op;
            amount = shift;
        }

        return best >= 0;
    }

    /// <summary>
    /// 取反源操作数（<c>bic/bics/orn/eon/mvn</c>）没能建模的修饰符写进 intrinsic 名字
    /// （<c>arm64.bic.ror7</c>）：这类指令按精确名字折叠成 <c>a &amp; ~b</c> 的趟
    /// （见 <c>IntegerStrengthFolding.TryBitClear</c>）看不出被吞掉的移位，实测
    /// <c>bic w10, w12, w12, asr #31</c>（il2cpp 的 <c>max(len,0)</c>）被折成 0，
    /// 循环条件随之变常数、出口消失，产物退化成死循环。带上修饰符后缀之后，
    /// 只有真正无修饰的那条才会命中折叠。其它助记符的名字保持不变：下游有大量
    /// <c>arm64.add</c>/<c>arm64.sub</c> 精确匹配（指针算术、字段投影），改名会波及面过广。
    /// </summary>
    private static string ModifierSuffix(string mnemonic, SsaOperation operation)
    {
        if (mnemonic is not ("bic" or "bics" or "orn" or "eon" or "mvn"))
        {
            return "";
        }

        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return "";
        }

        var closing = text.LastIndexOf(']');
        (string Marker, string Name)[] modifiers =
        [
            (", lsl ", "lsl"),
            (", lsr ", "lsr"),
            (", asr ", "asr"),
            (", ror ", "ror"),
            (", sxtw", "sxtw"),
            (", uxtw", "uxtw"),
            (", sxth", "sxth"),
            (", uxth", "uxth")
        ];
        var best = -1;
        var name = "";
        foreach (var (marker, modifierName) in modifiers)
        {
            var index = text.LastIndexOf(marker, StringComparison.OrdinalIgnoreCase);
            if (index < 0 || index < best || index < closing)
            {
                continue;
            }

            best = index;
            name = modifierName;
        }

        if (best < 0)
        {
            return "";
        }

        var rest = text[(best + 2 + name.Length)..].TrimStart();
        if (rest.StartsWith('#'))
        {
            rest = rest[1..];
        }

        var digits = 0;
        while (digits < rest.Length && char.IsAsciiDigit(rest[digits]))
        {
            digits++;
        }

        return "." + name + (digits == 0 ? "" : rest[..digits]);
    }

    private static bool HasUnmodeledModifier(SsaOperation operation)
    {
        if (operation.Attributes?.TryGetValue("operand-text", out var text) != true
            || operation.Attributes.GetValueOrDefault("family", string.Empty) == "move-wide")
        {
            return false;
        }

        // `add x8, sp, #1, lsl #12`：移位修饰的是立即数，lifting 已把 4096 折进常数输入并
        // 打上 immediate-shift；这里再按移位寄存器展开会变成 `sp << 12`。
        if (operation.Attributes.GetValueOrDefault("immediate-shift") == "true")
        {
            return false;
        }

        // `movi v.2s, #0x3f, lsl #24` / `mvni v.2s, #0x7f, msl #16`：移位已经展开进
        // 通道位型。2020–6000 的 Advanced SIMD modified immediate 都是这条，
        // 再当成移位寄存器会把 0.5f / ±Inf 留成 arm64.movi。
        if (operation.Attributes.GetValueOrDefault("family") == "vector-immediate"
            || operation.Attributes.GetValueOrDefault("vector-splat") == "true")
        {
            return false;
        }

        return text.Contains(", lsl ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", lsr ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", asr ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", ror ", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", uxt", StringComparison.OrdinalIgnoreCase)
            || text.Contains(", sxt", StringComparison.OrdinalIgnoreCase);
    }
}
