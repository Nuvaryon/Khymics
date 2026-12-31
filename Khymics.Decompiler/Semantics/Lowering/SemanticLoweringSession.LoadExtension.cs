using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SemanticLoweringSession
{
    /// <summary>
    /// 窄读放进寄存器的是扩展后的整颗值（ARM ARM：<c>ldrb</c> / <c>ldrh</c> 零扩展，<c>ldrsb</c> / <c>ldrsh</c> 符号扩展），C# 里窄整数加宽则按它自己的有无符号。
    /// 两者不一致（short 字段用 <c>ldrh</c> 读、byte 元素用 <c>ldrsb</c> 读）时，寄存器里的值是 <c>(ushort)version</c> / <c>(sbyte)b</c>：
    /// 只要有一处使用读到窄宽以上的位，照字段类型写就错了（UniTaskCompletionSourceCore.ValidateToken 的 <c>ldrh w8, [x0, #16]; cmp w8, w1, uxth</c>
    /// 写成 <c>version != (uint)((uint)token &amp; 65535)</c>，version 一变成负数就误抛）。
    /// 只用低位的读（窄存储、同宽扩展、窄返回值与窄实参——AAPCS64 非 Darwin 不要求加宽，clang 对这种读随手选零扩展）看不出扩展方式，照写原值。
    /// </summary>
    private SemanticExpression WithLoadExtension(SsaOperation operation, SemanticExpression loaded)
    {
        var access = AccessSize(operation);
        if (access is not (1 or 2)
            || operation.Outputs.Length != 1
            || loaded.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed or Signedness.Unsigned } integer
            || integer.Width != access * 8
            || operation.Attributes?.GetValueOrDefault("mnemonic") is not { } mnemonic)
        {
            return loaded;
        }

        var signExtending = mnemonic.StartsWith("ldrs", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldurs", StringComparison.Ordinal);
        if (signExtending == (integer.Signedness == Signedness.Signed)
            || !HighBitsObserved(operation.Outputs[0], integer.Width, []))
        {
            return loaded;
        }

        return new SemanticExpression.Unary(
            "cast",
            loaded,
            new TypeConstraint.Integer(integer.Width, signExtending ? Signedness.Signed : Signedness.Unsigned, loaded.Evidence),
            loaded.Evidence);
    }

    /// <summary>
    /// <c>and rd, rn, #0xff / #0xffff</c> 掩的是一颗窄整数寄存器里窄宽以上的位：AAPCS64（非 Darwin）下窄返回值的高位未定义，clang 要整颗寄存器时先掩。
    /// 没有哪处使用读到窄宽以上的位时，掩码对这颗值什么都没做，它就是那次调用的窄结果本身（SanAndreas WorldSystem.GetAreaIndexesInRadius：
    /// <c>and x23, x0, #0xffff</c> 只给 <c>bfi x20, x23, #16, #16</c> 取低 16 位）。有使用读到高位时它是零扩展，照旧写掩码，
    /// 语义末段按值的有无符号写成 <c>(ushort)x</c>（IntegerWidthMaskFolding）。
    /// </summary>
    private SemanticExpression? RedundantNarrowMask(SsaOperation operation)
    {
        if (operation.Inputs.Length != 2
            || operation.Outputs.Length != 1
            || operation.Attributes?.GetValueOrDefault("invert-rhs") == "true")
        {
            return null;
        }

        for (var side = 0; side < 2; side++)
        {
            if (ConstantOf(operation.Inputs[1 - side]) is not { } mask || mask is not (0xFF or 0xFFFF))
            {
                continue;
            }

            var width = mask == 0xFF ? 8 : 16;
            return NarrowCallResult(operation.Inputs[side], width) is { } result
                && !HighBitsObserved(operation.Outputs[0], width, [])
                    ? Value(result)
                    : null;
        }

        return null;
    }

    /// <summary>
    /// 沿拷贝、保住低 <paramref name="width"/> 位的掩码（<c>mov w21, w0</c> 降成的 <c>&amp; 0xFFFFFFFF</c>）与扩展往上找：
    /// 源头是返回这么宽的窄整数的调用时，这颗值的低 <paramref name="width"/> 位就是那次调用的结果。
    /// </summary>
    private SsaValueId? NarrowCallResult(SsaValueId id, int width)
    {
        var low = (1UL << width) - 1;
        for (var step = 0; step < 8; step++)
        {
            switch (Definition(id))
            {
                case { Opcode: MachineOpcode.Call } call:
                    return call.Outputs.Length > 0
                        && call.Outputs[0] == id
                        && _source.Values.TryGetValue(id, out var result)
                        && result.Variable is "x0" or "w0"
                        && _resolvers.Calls?.ResolveCall(_source, call) is { CanRewrite: true, Value.ReturnType: { } returned }
                        && NarrowIntegerWidth(returned) == width
                            ? id
                            : null;
                case { Opcode: MachineOpcode.Copy, Inputs: [var copied] }:
                    id = copied;
                    continue;
                case { Opcode: MachineOpcode.And, Inputs: [var left, var right] } andOp
                    when andOp.Attributes?.GetValueOrDefault("invert-rhs") != "true"
                        && (ConstantOf(right) ?? ConstantOf(left)) is { } mask && (mask & low) == low:
                    id = ConstantOf(right) is not null ? left : right;
                    continue;
                case { Opcode: MachineOpcode.ZeroExtend or MachineOpcode.SignExtend, Inputs: [var extended] } extend
                    when ExtendedSourceBits(extend.Attributes?.GetValueOrDefault("mnemonic")) >= width:
                    id = extended;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// 这颗寄存器值有没有哪处使用读到低 <paramref name="width"/> 位以上（demanded bits，按每条指令读哪些位的 ISA 定义算）。
    /// 加、减、乘、按位运算、左移的结果低位只取决于操作数的低位，沿结果接着看；拷贝、选择、φ 原样传下去。
    /// </summary>
    private bool HighBitsObserved(SsaValueId id, int width, HashSet<SsaValueId> seen)
    {
        if (!seen.Add(id))
        {
            return false;
        }

        if (seen.Count > 64)
        {
            return true;
        }

        foreach (var consumer in ConsumersOf(id) ?? [])
        {
            if (consumer.Opcode == MachineOpcode.Phi)
            {
                if (consumer.Outputs.Any(output => HighBitsObserved(output, width, seen)))
                {
                    return true;
                }

                continue;
            }

            for (var index = 0; index < consumer.Inputs.Length; index++)
            {
                if (consumer.Inputs[index] == id && ReadsHighBits(consumer, index, width, seen))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private bool ReadsHighBits(SsaOperation consumer, int index, int width, HashSet<SsaValueId> seen)
    {
        // 修饰只作用在最后一个寄存器源上（ARM ARM C6 shifted / extended register）。
        RegisterOperandModifier.Modifier? modifier = index > 0
            && index == consumer.Inputs.Length - 1
            && RegisterOperandModifier.TryParse(consumer, out var parsed)
                ? parsed
                : null;
        var mnemonic = consumer.Attributes?.GetValueOrDefault("mnemonic");
        switch (consumer.Opcode)
        {
            case MachineOpcode.Store:
                // 单寄存器的窄存储只写低位；当地址 / 下标用、成对存储、比窄宽宽的存储都读到了高位。
                return !(index == 0
                    && TryAttributeInt(consumer, "addressInput", out var address)
                    && address == 1
                    && AccessSize(consumer) * 8 <= width);
            case MachineOpcode.SignExtend or MachineOpcode.ZeroExtend:
                return ExtendedSourceBits(mnemonic) is not { } bits || bits > width;
            case MachineOpcode.Copy:
                return consumer.Outputs.Any(output => HighBitsObserved(output, width, seen));
            case MachineOpcode.Select:
                // Select 的 Inputs[0] 是条件操作数（比较非零读整宽），Inputs[1]/[2] 是两路结果值（仅观察其输出）。
                return index == 0 || consumer.Outputs.Any(output => HighBitsObserved(output, width, seen));
            case MachineOpcode.And when consumer.Attributes?.GetValueOrDefault("invert-rhs") != "true"
                && OtherConstant(consumer, index) is { } mask
                && mask < 1UL << width:
                return false;
            case MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor:
            case MachineOpcode.Multiply when mnemonic is not ("umulh" or "smulh"):
                switch (modifier?.Kind)
                {
                    case null or RegisterOperandModifier.Kind.ShiftLeft:
                        return consumer.Outputs.Any(output => HighBitsObserved(output, width, seen));
                    case RegisterOperandModifier.Kind.SignExtend or RegisterOperandModifier.Kind.ZeroExtend:
                        return modifier.Value.SourceBits > width;
                    default:
                        return true;
                }
            case MachineOpcode.ShiftLeft:
                // 移位量只取低 5 / 6 位（按数据宽取模）。
                return index == 0 && consumer.Outputs.Any(output => HighBitsObserved(output, width, seen));
            case MachineOpcode.LogicalShiftRight or MachineOpcode.ArithmeticShiftRight:
                return index == 0;
            case MachineOpcode.Compare:
                return modifier is not { Kind: RegisterOperandModifier.Kind.SignExtend or RegisterOperandModifier.Kind.ZeroExtend } extend
                    || extend.SourceBits > width;
            case MachineOpcode.ConditionalBranch:
                // cbz / cbnz 只问是不是零：低位全零当且仅当零扩展、符号扩展后的整颗为零。tbz / tbnz 测第 k 位。
                return mnemonic switch
                {
                    "cbz" or "cbnz" => false,
                    "tbz" or "tbnz" => index != 0
                        || consumer.Inputs.Length < 2
                        || ConstantOf(consumer.Inputs[1]) is not { } bit
                        || bit >= (ulong)width,
                    _ => true
                };
            case MachineOpcode.Return:
                // ret 按 ABI 抄下整排寄存器；只有放返回值的那一格是读。
                if (IsVoid(_methodModel.ReturnType)
                    || _methodModel.ReturnsThroughSharedBuffer
                    || !ReturnInputIndices(_methodModel.ReturnType).Contains(index))
                {
                    return false;
                }

                return NarrowIntegerWidth(_methodModel.ReturnType) is not { } returned || returned > width;
            case MachineOpcode.Call or MachineOpcode.TailCall:
                return CallArgumentReadsHighBits(consumer, index, width);
            case MachineOpcode.Opaque:
                return BitfieldReadsHighBits(consumer, mnemonic, index, width, seen);
            default:
                return true;
        }
    }

    /// <summary>
    /// 位域指令读源的哪一段（ARM ARM，实参次序同提升：<c>ubfx/sbfx/ubfiz/sbfiz(源, lsb, 宽)</c>、<c>bfi/bfxil(目的, 源, lsb, 宽)</c>）：
    /// <c>ubfx</c> / <c>sbfx</c> / <c>bfxil</c> 取 <c>[lsb, lsb+宽)</c>，<c>ubfiz</c> / <c>sbfiz</c> / <c>bfi</c> 取 <c>[0, 宽)</c>。
    /// <c>bfi</c> / <c>bfxil</c> 的目的寄存器只换掉一段，其余位原样进结果：沿结果接着看。别的不透明指令都算读到。
    /// </summary>
    private bool BitfieldReadsHighBits(SsaOperation consumer, string? mnemonic, int index, int width, HashSet<SsaValueId> seen)
    {
        var inserts = mnemonic is "bfi" or "bfxil";
        if (mnemonic is not ("ubfx" or "sbfx" or "ubfiz" or "sbfiz" or "bfi" or "bfxil")
            || consumer.Inputs.Length != (inserts ? 4 : 3)
            || ConstantOf(consumer.Inputs[^2]) is not { } lsb
            || ConstantOf(consumer.Inputs[^1]) is not { } bits)
        {
            return true;
        }

        if (inserts && index == 0)
        {
            return consumer.Outputs.Any(output => HighBitsObserved(output, width, seen));
        }

        if (index != (inserts ? 1 : 0))
        {
            return false;
        }

        var highest = mnemonic is "ubfx" or "sbfx" or "bfxil" ? lsb + bits : bits;
        return highest > (ulong)width;
    }

    /// <summary>
    /// 实参位上的读：按被调方声明的形参宽度。解析不出被调方（未解析/虚调用/间接调用）时，
    /// GPR 实参槽位（x0–x7）按保守语义视为可能读到高位，避免把传给 <c>Foo(int)</c> 的
    /// <c>(ushort)</c>/<c>(sbyte)</c> 窄读扩展悄悄丢掉；非 GPR 槽位（v0–v7/x8 等无关 ABI 快照）不视为读高位。
    /// </summary>
    private bool CallArgumentReadsHighBits(SsaOperation call, int index, int width)
    {
        if (_resolvers.Calls?.ResolveCall(_source, call) is not { CanRewrite: true, Value: var target })
        {
            if (index >= 0
                && index < call.Inputs.Length
                && _source.Values.TryGetValue(call.Inputs[index], out var argVal)
                && argVal.Variable.Length >= 2
                && argVal.Variable[0] is 'x' or 'w'
                && int.TryParse(argVal.Variable.AsSpan(1), out var reg)
                && reg is >= 0 and <= 7)
            {
                return true;
            }

            return false;
        }

        if (target.ReceiverInputIndex == index)
        {
            return true;
        }

        var position = target.ArgumentInputIndices.IsDefault ? -1 : target.ArgumentInputIndices.IndexOf(index);
        if (position < 0)
        {
            return false;
        }

        return target.ParameterTypes.IsDefault
            || position >= target.ParameterTypes.Length
            || NarrowIntegerWidth(target.ParameterTypes[position]) is not { } parameter
            || parameter > width;
    }

    private ulong? OtherConstant(SsaOperation operation, int index) =>
        operation.Inputs.Length == 2 ? ConstantOf(operation.Inputs[1 - index]) : null;

    private static int? ExtendedSourceBits(string? mnemonic) => mnemonic switch
    {
        "sxtb" or "uxtb" => 8,
        "sxth" or "uxth" => 16,
        "sxtw" or "uxtw" => 32,
        _ => null
    };

    /// <summary>窄整数（bool、byte、short、char 及以它们为底的枚举）在寄存器里实际用到的位数；不是窄整数为 null。</summary>
    private static int? NarrowIntegerWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 8,
        TypeConstraint.Integer { Width: var bits and (8 or 16) } => bits,
        TypeConstraint.Enum { Underlying.Width: var bits and (8 or 16) } => bits,
        _ => null
    };
}
