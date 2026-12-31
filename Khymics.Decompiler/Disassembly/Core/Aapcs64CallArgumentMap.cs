using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 把用户实参摊到 lifting 留下的 call 输入下标：<c>x0-x7</c> 是 0–7，
/// <c>v0-v7</c> 是 8–15。HFA 只记录第一个寄存器下标——其余分量在 lowering 里按
/// <see cref="Aapcs64Type.HomogeneousElementCount"/> 向后读连续 SIMD 输入。
/// 大于 16 字节的聚合走 sret，目的指针在 <c>x8</c>，接在这 16 个后面，下标
/// <see cref="StructureReturnInputIndex"/>。栈上实参这一版不处理，对不上就让
/// 调用方走旧路径。
/// </summary>
/// <summary>单个用户实参在 AAPCS64 下的完整映射：保留多寄存器（9–16B 结构体 / HFA / HVA）及按值栈/间接栈区分。</summary>
public sealed record Aapcs64MappedArgument(
    Aapcs64LocationKind Kind,
    ImmutableArray<int> InputIndices,
    int? StackOffset,
    int Size,
    int Alignment)
{
    public bool IsIndirect => Kind is
        Aapcs64LocationKind.IndirectGeneralRegister
        or Aapcs64LocationKind.IndirectStack
        or Aapcs64LocationKind.IndirectResult;

    public int? EncodedStackIndex => Kind switch
    {
        Aapcs64LocationKind.Stack when StackOffset is { } offset => Aapcs64CallArgumentMap.StackInputIndex(offset),
        Aapcs64LocationKind.IndirectStack when StackOffset is { } offset => Aapcs64CallArgumentMap.IndirectStackInputIndex(offset),
        _ => null
    };
}

public static class Aapcs64CallArgumentMap
{
    /// <summary>
    /// sret 目的指针在 lifting 里接在 <c>v0–v7</c> 后面。不能插进 x0–x7，否则
    /// 会把 v0 的下标挤掉。
    /// </summary>
    public const int StructureReturnInputIndex = 16;

    /// <remarks>
    /// 仅返回每个参数的首寄存器下标以兼容既有 1-slot-per-param 调用方；
    /// 9–16B 结构体及 HFA/HVA 的全部 <c>Registers[0..3]</c> 请使用 <see cref="TryMapUserArgumentLocations"/> 或 <see cref="TryMapUserArgumentRegisters"/>。
    /// </remarks>
    public static bool TryMapUserArguments(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        out ImmutableArray<int> indices)
    {
        if (!TryMapUserArgumentLocations(isStatic, parameterTypes, out var mapped))
        {
            indices = [];
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<int>(mapped.Length);
        foreach (var argument in mapped)
        {
            if (argument.StackOffset is not null || argument.InputIndices.IsDefaultOrEmpty)
            {
                indices = [];
                return false;
            }

            builder.Add(argument.InputIndices[0]);
        }

        indices = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// 栈传实参（AAPCS64：寄存器用完之后从调用时的 <c>sp</c> 往上放）没有输入寄存器，按 NSAA 偏移编成负的输入下标。
    /// 用输入下标的地方都只认 <c>[0, 输入数)</c> 里的，负下标不会被当成哪个寄存器；降层见到它就放一个出参区占位，
    /// 语义层按调用前写进出参区的值填上（<see cref="Semantics.StackArgumentBinding"/>）。
    /// </summary>
    public const int StackInputBase = -0x10000;

    /// <summary>
    /// 超过 16 字节的非 HFA/HVA 结构体在寄存器用尽后以「栈上的 8 字节指针」间接传递（<see cref="Aapcs64LocationKind.IndirectStack"/>），
    /// 必须与按值栈参（<see cref="StackInputBase"/>）严格区分编码，防止下游把栈上 8B 指针误当成按值结构体直接解包。
    /// 与 <see cref="StackInputBase"/> 之间预留约 1 GiB 间隔，避免大栈帧参数偏移撞入间接区。
    /// </summary>
    public const int IndirectStackInputBase = -0x4000_0000;

    public static int StackInputIndex(int offset) => StackInputBase - offset;

    public static int IndirectStackInputIndex(int offset) => IndirectStackInputBase - offset;

    public static bool IsStackInput(int index, out int offset)
    {
        if (index <= StackInputBase && index > IndirectStackInputBase)
        {
            offset = StackInputBase - index;
            return true;
        }

        offset = 0;
        return false;
    }

    public static bool IsIndirectStackInput(int index, out int offset)
    {
        if (index <= IndirectStackInputBase)
        {
            offset = IndirectStackInputBase - index;
            return true;
        }

        offset = 0;
        return false;
    }

    public static bool IsAnyStackInput(int index, out int offset, out bool isIndirect)
    {
        if (IsIndirectStackInput(index, out offset))
        {
            isIndirect = true;
            return true;
        }

        if (IsStackInput(index, out offset))
        {
            isIndirect = false;
            return true;
        }

        isIndirect = false;
        offset = 0;
        return false;
    }

    /// <summary>
    /// 同 <see cref="TryMapUserArguments"/>，但落在栈上的按值形参给 <see cref="StackInputIndex"/>，
    /// 经栈传地址的大结构体（<see cref="Aapcs64LocationKind.IndirectStack"/>）给 <see cref="IndirectStackInputIndex"/>。
    /// </summary>
    /// <remarks>
    /// 仅返回每个参数的首寄存器/编码栈槽下标以兼容既有 1-slot-per-param 调用方；
    /// 多寄存器实参的完整下标列表请使用 <see cref="TryMapUserArgumentLocations"/>。
    /// </remarks>
    public static bool TryMapUserArgumentsWithStack(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        out ImmutableArray<int> indices)
    {
        if (!TryMapUserArgumentLocations(isStatic, parameterTypes, out var mapped))
        {
            indices = [];
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<int>(mapped.Length);
        foreach (var argument in mapped)
        {
            if (argument.EncodedStackIndex is { } encodedStack)
            {
                builder.Add(encodedStack);
                continue;
            }

            if (argument.InputIndices.IsDefaultOrEmpty)
            {
                indices = [];
                return false;
            }

            builder.Add(argument.InputIndices[0]);
        }

        indices = builder.ToImmutable();
        return true;
    }

    public static bool TryMapUserArgumentRegisters(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        out ImmutableArray<ImmutableArray<int>> registerGroups)
    {
        if (!TryMapUserArgumentLocations(isStatic, parameterTypes, out var mapped))
        {
            registerGroups = [];
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<ImmutableArray<int>>(mapped.Length);
        foreach (var argument in mapped)
        {
            if (argument.StackOffset is not null || argument.InputIndices.IsDefaultOrEmpty)
            {
                registerGroups = [];
                return false;
            }

            builder.Add(argument.InputIndices);
        }

        registerGroups = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// 完整结构化用户实参映射：暴露 9–16B 结构体 / HFA / HVA 的全部寄存器下标以及间接传参属性，不截断第二寄存器。
    /// </summary>
    public static bool TryMapUserArgumentLocations(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        out ImmutableArray<Aapcs64MappedArgument> mapped)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                Aapcs64Type.Void,
                parameterTypes.Select((type, index) => new Aapcs64Parameter($"p{index}", type)),
                hasThis: !isStatic));
        var builder = ImmutableArray.CreateBuilder<Aapcs64MappedArgument>();
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind != Aapcs64HiddenArgumentKind.None)
            {
                continue;
            }

            var location = parameter.Location;
            if (location.Kind is Aapcs64LocationKind.Stack or Aapcs64LocationKind.IndirectStack)
            {
                if (location.StackOffset is not { } offset)
                {
                    mapped = [];
                    return false;
                }

                builder.Add(new Aapcs64MappedArgument(
                    location.Kind,
                    [],
                    offset,
                    location.Size,
                    location.Alignment));
                continue;
            }

            if (location.Registers.IsDefaultOrEmpty)
            {
                mapped = [];
                return false;
            }

            var regIndices = ImmutableArray.CreateBuilder<int>(location.Registers.Length);
            foreach (var reg in location.Registers)
            {
                if (!TryInputIndex(reg, out var idx))
                {
                    mapped = [];
                    return false;
                }

                regIndices.Add(idx);
            }

            builder.Add(new Aapcs64MappedArgument(
                location.Kind,
                regIndices.ToImmutable(),
                null,
                location.Size,
                location.Alignment));
        }

        mapped = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// il2cpp 在用户实参（和 <paramref name="sharedGenericReturn"/> 时的 <c>il2cppRetVal</c>）之后传的 <c>const MethodInfo*</c>——
    /// 生成的 C 函数最后一个形参——落在哪个输入下标。寄存器用完、落到栈上时为空。
    /// </summary>
    public static int? RuntimeMethodInputIndex(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        bool sharedGenericReturn = false)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                Aapcs64Type.Void,
                parameterTypes.Select((type, index) => new Aapcs64Parameter($"p{index}", type)),
                hasThis: !isStatic,
                hasRuntimeMethod: true,
                hasSharedGenericReturn: sharedGenericReturn));
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.RuntimeMethod)
            {
                return !parameter.Location.Registers.IsDefaultOrEmpty && TryInputIndex(parameter.Location.Registers[0], out var index)
                    ? index
                    : null;
            }
        }

        return null;
    }

    /// <summary>
    /// 同一个形参（<see cref="RuntimeMethodInputIndex"/>）寄存器用完、落到栈上时的位移：相对调用时的 sp（NSAA）。在寄存器里时为空。
    /// </summary>
    public static long? RuntimeMethodStackOffset(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes,
        bool sharedGenericReturn = false)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                Aapcs64Type.Void,
                parameterTypes.Select((type, index) => new Aapcs64Parameter($"p{index}", type)),
                hasThis: !isStatic,
                hasRuntimeMethod: true,
                hasSharedGenericReturn: sharedGenericReturn));
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.RuntimeMethod)
            {
                return parameter.Location is { Kind: Aapcs64LocationKind.Stack, StackOffset: { } offset } ? offset : null;
            }
        }

        return null;
    }

    /// <summary>
    /// 完全泛型共享（FGS）返回开放类型时，il2cpp 在用户实参之后、隐藏 <c>MethodInfo*</c> 之前插入的
    /// <c>void* il2cppRetVal</c> 落在哪个输入寄存器下标（x0–x7）；寄存器用完落到栈上时为空。
    /// </summary>
    public static int? SharedGenericReturnInputIndex(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                Aapcs64Type.Void,
                parameterTypes.Select((type, index) => new Aapcs64Parameter($"p{index}", type)),
                hasThis: !isStatic,
                hasRuntimeMethod: true,
                hasSharedGenericReturn: true));
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.SharedGenericReturn)
            {
                return !parameter.Location.Registers.IsDefaultOrEmpty && TryInputIndex(parameter.Location.Registers[0], out var index)
                    ? index
                    : null;
            }
        }

        return null;
    }

    /// <summary>
    /// 同上，完全共享的 <c>il2cppRetVal</c> 寄存器用完、落到栈上时的位移（相对调用时的 sp）；在寄存器里时为空。
    /// </summary>
    public static long? SharedGenericReturnStackOffset(
        bool isStatic,
        IReadOnlyList<Aapcs64Type> parameterTypes)
    {
        ArgumentNullException.ThrowIfNull(parameterTypes);
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                Aapcs64Type.Void,
                parameterTypes.Select((type, index) => new Aapcs64Parameter($"p{index}", type)),
                hasThis: !isStatic,
                hasRuntimeMethod: true,
                hasSharedGenericReturn: true));
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.SharedGenericReturn)
            {
                return parameter.Location is { Kind: Aapcs64LocationKind.Stack, StackOffset: { } offset } ? offset : null;
            }
        }

        return null;
    }

    public static bool TryInputIndex(string register, out int index)
    {
        index = -1;
        if (string.IsNullOrWhiteSpace(register) || register.Length < 2)
        {
            return false;
        }

        if (register[0] == 'x'
            && int.TryParse(register.AsSpan(1), out var general)
            && general is >= 0 and < 8)
        {
            index = general;
            return true;
        }

        if (register[0] == 'v'
            && int.TryParse(register.AsSpan(1), out var vector)
            && vector is >= 0 and < 8)
        {
            index = 8 + vector;
            return true;
        }

        return false;
    }
}
