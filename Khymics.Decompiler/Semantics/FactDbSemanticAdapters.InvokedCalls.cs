using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 经 <c>invoker_method</c> 调用的方法按标准调用约定的摆法（<see cref="IInvokedCallPlanner"/>）。
///
/// invoker 的协议是 libil2cpp 定的（<c>RuntimeInvoker_*</c>）：args 是一列指针，形参在 C++ 里本身是指针的（引用、byref、指针）格里就是那个指针，
/// 按值传的值类型格里是指向值的指针；invoker 按方法的签名逐个取出来、按 AAPCS64 调 methodPointer，结果写进 ret。
/// 这里只做「签名 → 每个实参进哪个寄存器」这一步，用的是和直接调用同一个分类器（<see cref="Aapcs64Abi"/>）；类型形参按引用类型实例化
/// （与运行时特化的前提一致），带值类型约束的没有引用实例化，不答。说不准的一律不答，调用照原样留着。
/// </summary>
public sealed partial class FactDbSemanticAdapters : IInvokedCallPlanner
{
    private sealed record PlannedInvocation(
        InvokedCallLayout Layout,
        CallTargetBinding Binding,
        EvidenceConfidence Confidence,
        EvidenceSet Evidence);

    /// <summary>
    /// 按（正在分析的方法，被调方法）记：被调方法的键里可以带着调用方的类型形参（<c>List&lt;T&gt;.Contains</c>），那个 T 是谁、带什么约束随调用方变。
    /// </summary>
    private readonly Dictionary<(MethodKey? Context, MethodKey Method, bool Virtual), PlannedInvocation?> _invocations = [];

    private readonly Dictionary<string, PlannedInvocation> _invocationTokens = new(StringComparer.Ordinal);

    public InvokedCallLayout? PlanInvokedCall(MethodKey method, bool viaVirtualSlot = false)
    {
        var key = (SemanticMethodContext.Current, method, viaVirtualSlot);
        lock (_invocations)
        {
            if (!_invocations.TryGetValue(key, out var planned))
            {
                planned = BuildInvocation(method, string.Create(CultureInfo.InvariantCulture, $"invoked:{_invocations.Count}"));
                if (planned is not null && viaVirtualSlot)
                {
                    // 从接收者的虚表槽里取的方法：源码是一次虚调用，实例方法才有虚表槽。
                    planned = planned.Layout.HasThis ? planned with { Binding = planned.Binding with { Dispatch = CallDispatch.Virtual } } : null;
                }

                _invocations[key] = planned;
                if (planned is not null)
                {
                    _invocationTokens[planned.Layout.Token] = planned;
                }
            }

            return planned?.Layout;
        }
    }

    public MethodKey InstantiateOn(TypeKey receiverType, MethodKey method)
    {
        var declaring = method.DeclaringType;
        if (!declaring.Arguments.IsDefaultOrEmpty || Supertypes(receiverType) is not { } closure)
        {
            return method;
        }

        foreach (var super in closure)
        {
            if (!super.Arguments.IsDefaultOrEmpty
                && string.Equals(super.Name, declaring.Name, StringComparison.Ordinal)
                && string.Equals(super.Namespace, declaring.Namespace, StringComparison.Ordinal))
            {
                return method with { DeclaringType = super };
            }
        }

        return method;
    }

    /// <summary>带着 <c>managed-call</c> 属性的调用：目标是登记过的那个方法，实参已经按它的约定摆好。</summary>
    private ProvenFact<CallTargetBinding>? InvokedCallBinding(string token, SsaOperation operation)
    {
        lock (_invocations)
        {
            return _invocationTokens.TryGetValue(token, out var planned)
                ? new ProvenFact<CallTargetBinding>(planned.Binding, planned.Confidence, planned.Evidence.Union(operation.Evidence))
                : null;
        }
    }

    private static readonly bool s_traceInvoked = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKED") == "1";

    private PlannedInvocation? BuildInvocation(MethodKey method, string token)
    {
        var planned = BuildInvocation(method, token, out var reason);
        if (s_traceInvoked)
        {
            Console.Error.WriteLine(planned is null
                ? $"[invoked] {method.DeclaringType}::{method.Name} 不答：{reason}"
                : $"[invoked] {method.DeclaringType}::{method.Name} → {token} this={planned.Layout.HasThis} 实参 [{string.Join(" ", planned.Layout.Arguments)}] method=x{planned.Layout.MethodRegister} sret={planned.Layout.StructureReturn} 结果 [{string.Join(" ", planned.Layout.Results)}]");
        }

        return planned;
    }

    private PlannedInvocation? BuildInvocation(MethodKey method, string token, out string reason)
    {
        reason = "方法或返回类型查不到";
        if (FindMethod(method) is not { CanRewrite: true } found)
        {
            reason = "方法查不到（按键找不到唯一的定义）";
            return null;
        }

        // 没有形参的方法形参表是默认值；个数和 metadata 说的对不上才是签名不全。
        var parameterTypes = found.Value.ParameterTypeIndices.IsDefault ? [] : found.Value.ParameterTypeIndices;
        if (found.Value.IsStatic is not { } isStatic
            || parameterTypes.Length != Math.Max(0, found.Value.Parameters.Count)
            || found.Value.ReturnTypeIndex is not { } returnIndex
            || !_facts.TypeModels.TryGetValue(returnIndex, out var returnModel))
        {
            reason = $"签名不全（static={found.Value.IsStatic?.ToString() ?? "?"} 形参 {parameterTypes.Length}/{found.Value.Parameters.Count} 返回类型下标={found.Value.ReturnTypeIndex?.ToString(CultureInfo.InvariantCulture) ?? "?"}）";
            return null;
        }

        if (SubstitutedType(returnIndex, returnModel, method, returnModel.Evidence.Union(found.Evidence), parametersInScope: true) is not { } returnType)
        {
            reason = "返回类型代换不出";
            return null;
        }

        var declared = ImmutableArray.CreateBuilder<TypeConstraint>(parameterTypes.Length);
        var shapes = new List<(Aapcs64Type Abi, bool InCell)>();
        foreach (var index in parameterTypes)
        {
            if (!_facts.TypeModels.TryGetValue(index, out var model)
                || SubstitutedType(index, model, method, model.Evidence.Union(found.Evidence), parametersInScope: true) is not { } type)
            {
                reason = "形参类型代换不出";
                return null;
            }

            if (model.Value.Kind != 0x10 && model.Value.ByRef)
            {
                type = WrapByRef(type, model.Value.Attributes, type.Evidence);
            }

            if (InvokedShape(type) is not { } shape)
            {
                reason = $"形参的形状说不准：{type}";
                return null;
            }

            declared.Add(type);
            shapes.Add(shape);
        }

        Aapcs64Type returned;
        if (returnType is TypeConstraint.ManagedValue nothing && IsSystemVoid(nothing))
        {
            returned = Aapcs64Type.Void;
        }
        else if (InvokedShape(returnType) is var (abi, _))
        {
            returned = abi;
        }
        else
        {
            reason = $"返回类型的形状说不准：{returnType}";
            return null;
        }

        reason = "有实参或结果不在寄存器里，或宽度没有单条指令能表达";
        var layout = Aapcs64Abi.Instance.Classify(
            new Aapcs64MethodSignature(
                returned,
                shapes.Select((shape, index) => new Aapcs64Parameter(string.Create(CultureInfo.InvariantCulture, $"p{index}"), shape.Abi)),
                hasThis: !isStatic,
                hasRuntimeMethod: true));
        var pieces = ImmutableArray.CreateBuilder<CellPiece>();
        var inputs = ImmutableArray.CreateBuilder<int>();
        int? hidden = null;
        var cell = 0;
        foreach (var parameter in layout.Parameters)
        {
            var location = parameter.Location;
            switch (parameter.Parameter.HiddenKind)
            {
                case Aapcs64HiddenArgumentKind.This:
                    if (GeneralRegisters(location) is not [0])
                    {
                        return null;
                    }

                    continue;
                case Aapcs64HiddenArgumentKind.RuntimeMethod:
                    if (GeneralRegisters(location) is not [var register])
                    {
                        return null;
                    }

                    hidden = register;
                    continue;
                case Aapcs64HiddenArgumentKind.None:
                    break;
                default:
                    return null;
            }

            if (location.Registers.IsDefaultOrEmpty
                || !Aapcs64CallArgumentMap.TryInputIndex(location.Registers[0], out var input)
                || !AddCellPieces(pieces, cell, location, shapes[cell].InCell))
            {
                return null;
            }

            inputs.Add(input);
            cell++;
        }

        var results = ImmutableArray.CreateBuilder<ResultPiece>();
        var structureReturn = layout.ReturnLocation.Kind == Aapcs64LocationKind.IndirectResult;
        if (!structureReturn && layout.ReturnLocation.Kind != Aapcs64LocationKind.Void)
        {
            if (ValuePieces(layout.ReturnLocation) is not { } parts)
            {
                return null;
            }

            results.AddRange(parts.Select(part => new ResultPiece(part.Vector, part.Register, part.Offset, part.Bytes)));
        }

        return new PlannedInvocation(
            new InvokedCallLayout(token, !isStatic, pieces.ToImmutable(), hidden, structureReturn, results.ToImmutable()),
            new CallTargetBinding(
                method,
                found.Value.Name,
                CallDispatch.Direct,
                isStatic ? null : 0,
                inputs.ToImmutable(),
                returnType,
                declared.ToImmutable()),
            found.Confidence,
            found.Evidence);
    }

    /// <summary>
    /// 一个形参 / 返回类型的 ABI 形状，以及它在 invoker 实参列里的放法（<c>InCell</c>：格里就是值）。大小说不准的不答。
    /// </summary>
    private (Aapcs64Type Abi, bool InCell)? InvokedShape(TypeConstraint type)
    {
        switch (type)
        {
            case TypeConstraint.ManagedReference { Type: { } parameter } when IsBareTypeParameter(parameter) && HasValueTypeConstraint(parameter):
                return null;
            case TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                return (Aapcs64Type.Pointer, true);
            case TypeConstraint.Integer { Width: var bits }:
                return Scalar((bits + 7) / 8);
            case TypeConstraint.Enum { Underlying.Width: var bits }:
                return Scalar((bits + 7) / 8);
            case TypeConstraint.Float { Width: 32 }:
                return (Aapcs64Type.Float32, false);
            case TypeConstraint.Float { Width: 64 }:
                return (Aapcs64Type.Float64, false);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System" } primitive } when primitive.Arguments.IsDefaultOrEmpty:
                switch (primitive.Name)
                {
                    case "Boolean" or "SByte" or "Byte":
                        return Scalar(1);
                    case "Int16" or "UInt16" or "Char":
                        return Scalar(2);
                    case "Int32" or "UInt32":
                        return Scalar(4);
                    case "Int64" or "UInt64" or "IntPtr" or "UIntPtr":
                        return Scalar(8);
                    case "Single":
                        return (Aapcs64Type.Float32, false);
                    case "Double":
                        return (Aapcs64Type.Float64, false);
                    case "Void":
                        return null;
                }

                break;
        }

        if (type is not TypeConstraint.ManagedValue managed)
        {
            return null;
        }

        if (Classify(managed) is { IsHomogeneousFloatingAggregate: true } aggregate)
        {
            return (aggregate, false);
        }

        return UnboxedInstanceSize(managed.Type) is { } size and > 0
            ? (Aapcs64Type.Aggregate(size), false)
            : null;

        static (Aapcs64Type, bool)? Scalar(int bytes) =>
            bytes is 1 or 2 or 4 or 8 ? (new Aapcs64Type(Aapcs64TypeKind.Integer, bytes, bytes), false) : null;
    }

    private static bool AddCellPieces(ImmutableArray<CellPiece>.Builder pieces, int cell, Aapcs64Location location, bool inCell)
    {
        // 格里就是值，或者值太大、按约定传的是副本的地址（invoker 取的正是格里那个指针指着的值）：整格进一个通用寄存器。
        if (inCell || location.Kind == Aapcs64LocationKind.IndirectGeneralRegister)
        {
            if (GeneralRegisters(location) is not [var register])
            {
                return false;
            }

            pieces.Add(new CellPiece(cell, Indirect: false, 0, 8, Vector: false, register));
            return true;
        }

        if (ValuePieces(location) is not { } parts)
        {
            return false;
        }

        pieces.AddRange(parts.Select(part => new CellPiece(cell, Indirect: true, part.Offset, part.Bytes, part.Vector, part.Register)));
        return true;
    }

    /// <summary>一颗按值放在寄存器里的值的各段（AAPCS64：通用寄存器每个 8 字节、最后一个装剩下的；浮点寄存器每个装一个元素）。</summary>
    private static List<(bool Vector, int Register, int Offset, int Bytes)>? ValuePieces(Aapcs64Location location)
    {
        var parts = new List<(bool, int, int, int)>();
        switch (location.Kind)
        {
            case Aapcs64LocationKind.GeneralRegisters when GeneralRegisters(location) is { Length: > 0 } general:
                for (var index = 0; index < general.Length; index++)
                {
                    var bytes = Math.Min(8, location.Size - (8 * index));
                    if (bytes is not (1 or 2 or 4 or 8))
                    {
                        return null;
                    }

                    parts.Add((false, general[index], 8 * index, bytes));
                }

                return parts;
            case Aapcs64LocationKind.VectorRegisters when !location.Registers.IsDefaultOrEmpty && location.Size % location.Registers.Length == 0:
            {
                var element = location.Size / location.Registers.Length;
                if (element is not (4 or 8))
                {
                    return null;
                }

                for (var index = 0; index < location.Registers.Length; index++)
                {
                    if (RegisterNumber(location.Registers[index], 'v') is not { } vector)
                    {
                        return null;
                    }

                    parts.Add((true, vector, element * index, element));
                }

                return parts;
            }

            default:
                return null;
        }
    }

    private static int[]? GeneralRegisters(Aapcs64Location location)
    {
        if (location.Registers.IsDefaultOrEmpty
            || location.Kind is not (Aapcs64LocationKind.GeneralRegisters or Aapcs64LocationKind.IndirectGeneralRegister))
        {
            return null;
        }

        var numbers = new int[location.Registers.Length];
        for (var index = 0; index < numbers.Length; index++)
        {
            if (RegisterNumber(location.Registers[index], 'x') is not { } number)
            {
                return null;
            }

            numbers[index] = number;
        }

        return numbers;
    }

    private static int? RegisterNumber(string name, char prefix) =>
        name.Length >= 2 && name[0] == prefix && int.TryParse(name.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture, out var number)
            ? number
            : null;
}
