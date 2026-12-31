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
/// 与直接调用共用 <see cref="Aapcs64Abi"/> 分类器，分别保留开放签名与实例的物理布局。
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
        return !method.DeclaringType.IsConstructed && ClosedSupertype(receiverType, method.DeclaringType) is { } closed
            ? method with { DeclaringType = closed }
            : method;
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
        if (SignatureDefinition(method, out method) is not { } found)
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

        if (InSignaturePosition(SubstitutedType(returnIndex, returnModel, method,
                returnModel.Evidence.Union(found.Evidence), parametersInScope: true), returnModel.Value) is not { } returnType
            || ParameterTypes(method, found, parametersInScope: true) is not { } declared)
        {
            reason = "签名类型代换不出";
            return null;
        }

        var context = InvocationContext();
        var shapes = new List<(Aapcs64Type Abi, bool InCell)>();
        foreach (var type in declared)
        {
            if (InvocationType(type, context) is not { } argument
                || (argument.DependsOnSharedSlot == true
                    ? (new Aapcs64Type(Aapcs64TypeKind.Pointer, TargetPointerSize, TargetPointerSize), true)
                    : InvokedShape(argument.Type)) is not { } shape)
            {
                reason = $"形参的布局说不准：{type}";
                return null;
            }
            shapes.Add(shape);
        }

        if (InvocationType(returnType, context) is not { } result)
        {
            reason = "调用方返回类型的布局说不准";
            return null;
        }
        var returnsThroughShared = result.DependsOnSharedSlot is { } varies
            ? varies && !IsReferenceConstrainedTypeParameter(returnModel.Value) && method.Name is not (".ctor" or ".cctor")
            : ReturnsThroughSharedBuffer(method, returnType, returnIndex, null);
        Aapcs64Type returned;
        if (returnsThroughShared
            || returnType is TypeConstraint.ManagedValue nothing && IsSystemVoid(nothing))
        {
            returned = Aapcs64Type.Void;
        }
        else if (InvokedShape(result.Type) is var (abi, _))
        {
            returned = abi;
        }
        else
        {
            reason = $"返回类型的形状说不准：{returnType}";
            return null;
        }

        reason = "有实参或结果不在寄存器里，或宽度没有单条指令能表达";
        var abiTypes = shapes.Select(shape => shape.Abi).ToArray();
        var layout = _abiClassifier.Classify(
            new Aapcs64MethodSignature(
                returned,
                abiTypes.Select((abiType, index) => new Aapcs64Parameter(string.Create(CultureInfo.InvariantCulture, $"p{index}"), abiType)),
                hasThis: !isStatic,
                hasRuntimeMethod: true,
                hasSharedGenericReturn: returnsThroughShared));
        if (!_abiClassifier.TryMapCallArguments(
                isStatic,
                abiTypes,
                returnsThroughShared,
                out _,
                out var mappedArguments,
                out _,
                out var runtimeMethodStackOffset,
                out var sharedGenericReturnInputIndex,
                out var sharedGenericReturnStackOffset))
        {
            return null;
        }

        var pieces = ImmutableArray.CreateBuilder<CellPiece>();
        var inputs = ImmutableArray.CreateBuilder<int>();
        int? hidden = null;
        int? sharedReturnRegister = null;
        var cell = 0;
        foreach (var parameter in layout.Parameters)
        {
            var location = parameter.Location;
            switch (parameter.Parameter.HiddenKind)
            {
                case Aapcs64HiddenArgumentKind.This:
                    if (GeneralRegisters(location, _abiDescriptor) is not [0])
                    {
                        return null;
                    }

                    continue;
                case Aapcs64HiddenArgumentKind.SharedGenericReturn:
                    if (GeneralRegisters(location, _abiDescriptor) is not [var sharedReg])
                    {
                        return null;
                    }

                    sharedReturnRegister = sharedReg;
                    continue;
                case Aapcs64HiddenArgumentKind.RuntimeMethod:
                    if (GeneralRegisters(location, _abiDescriptor) is not [var register])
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

            if (cell >= mappedArguments.Length
                || mappedArguments[cell].StackOffset is not null
                || mappedArguments[cell].InputIndices.IsDefaultOrEmpty
                || !AddCellPieces(pieces, cell, location, shapes[cell].InCell, TargetPointerSize, _abiDescriptor))
            {
                return null;
            }

            inputs.Add(mappedArguments[cell].InputIndices[0]);
            cell++;
        }

        var results = ImmutableArray.CreateBuilder<ResultPiece>();
        var structureReturn = layout.ReturnLocation.Kind == Aapcs64LocationKind.IndirectResult;
        if (!returnsThroughShared && !structureReturn && layout.ReturnLocation.Kind != Aapcs64LocationKind.Void)
        {
            if (ValuePieces(layout.ReturnLocation, TargetPointerSize, _abiDescriptor) is not { } parts)
            {
                return null;
            }

            results.AddRange(parts.Select(part => new ResultPiece(part.Vector, part.Register, part.Offset, part.Bytes)));
        }

        if (returnsThroughShared && sharedReturnRegister is null)
        {
            return null;
        }

        return new PlannedInvocation(
            new InvokedCallLayout(token, !isStatic, pieces.ToImmutable(), hidden, structureReturn, results.ToImmutable(), sharedReturnRegister),
            new CallTargetBinding(
                method,
                found.Value.Name,
                CallDispatch.Direct,
                isStatic ? null : 0,
                inputs.ToImmutable(),
                returnType,
                declared)
            {
                RuntimeMethodStackOffset = runtimeMethodStackOffset,
                SharedGenericReturnInputIndex = sharedGenericReturnInputIndex,
                SharedGenericReturnStackOffset = sharedGenericReturnStackOffset
            },
            found.Confidence,
            found.Evidence);
    }

    private MethodKey? InvocationContext() => SemanticMethodContext.Current is { } caller
        && JointSolver.GenericSlotFacts.TryContext(caller, out var context, ResolvePrintedContextArgument)
        ? context : null;

    /// <summary>开放签名在调用方的机器布局。依赖性为空时沿用目标方法本身的 ABI。</summary>
    private (TypeConstraint Type, bool? DependsOnSharedSlot)? InvocationType(TypeConstraint signature, MethodKey? context)
    {
        var key = signature switch
        {
            TypeConstraint.ManagedReference { Type: { } parameter } when IsBareTypeParameter(parameter) => parameter,
            TypeConstraint.ManagedValue value when value.Type.IsConstructed => value.Type,
            _ => (TypeKey?)null
        };
        if (key is not { } open || !ContainsTypeParameter(open)) return (signature, null);
        if (context is not { } caller || BindInvocationKey(open, caller, 0) is not { } actual) return null;
        if (FullySharedGenericAbi.IsFullySharedGenericType(actual))
        {
            if (LayoutVariesWithGenericParameter(actual, caller.DeclaringType) is not { } varies) return null;
            if (varies) return (signature, true);
        }
        return SizeAlignOfKey(actual, signature.Evidence, 0)?.Type is { } concrete
            ? (concrete, false) : null;
    }

    // Resolve every occurrence against its declaring slot. The resulting keys are for ABI
    // classification only. An array's element type cannot affect its pointer layout.
    private TypeKey? BindInvocationKey(TypeKey key, MethodKey caller, int depth)
    {
        if (depth >= MaximumLayoutDepth) return null;
        if (ManagedArrayType.IsArray(key)) return key;
        if (IsBareTypeParameter(key))
        {
            if (ResolveScopedParameter(key, caller) is not { } slot) return null;
            var arguments = JointSolver.GenericSlotFacts.Arguments(caller, slot.OwnerKind);
            if (IsReferenceConstrainedInMethod(caller, key.Name)
                || arguments.IsDefaultOrEmpty && !FullySharedGenericAbi.IsFullySharedGenericMethod(caller)
                    && !HasValueTypeConstraint(key))
                return new TypeKey("mscorlib.dll", "System", "Object");
            if ((uint)slot.Position >= (uint)arguments.Length) return null;
            var actual = arguments[slot.Position];
            if (IsBareTypeParameter(actual)
                && !FullySharedGenericAbi.IsFullySharedGenericMethod(caller)
                && !HasValueTypeConstraint(actual)
                && !HasValueTypeConstraint(key))
                return new TypeKey("mscorlib.dll", "System", "Object");
            return ContainsTypeParameter(actual) ? null : actual;
        }
        if (!key.IsConstructed) return key;
        var bound = ImmutableArray.CreateBuilder<TypeKey>(key.Arguments.Length);
        foreach (var argument in key.Arguments)
        {
            if (BindInvocationKey(argument, caller, depth + 1) is not { } child) return null;
            bound.Add(child);
        }
        return key with { GenericArguments = bound.MoveToImmutable() };
    }

    /// <summary>InCell 表示实参格直接保存值。无法确定宽度时不生成调用。</summary>
    private (Aapcs64Type Abi, bool InCell)? InvokedShape(TypeConstraint type)
    {
        switch (type)
        {
            case TypeConstraint.ManagedReference { Type: { } parameter } when IsBareTypeParameter(parameter) && HasValueTypeConstraint(parameter):
                return null;
            case TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                return (new Aapcs64Type(Aapcs64TypeKind.Pointer, TargetPointerSize, TargetPointerSize), true);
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
                    case "Int64" or "UInt64":
                        return Scalar(8);
                    case "IntPtr" or "UIntPtr":
                        return Scalar(TargetPointerSize);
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

    private static bool AddCellPieces(
        ImmutableArray<CellPiece>.Builder pieces,
        int cell,
        Aapcs64Location location,
        bool inCell,
        int pointerSize,
        TargetAbiDescriptor abiDescriptor)
    {
        // 格里就是值，或者值太大、按约定传的是副本的地址（invoker 取的正是格里那个指针指着的值）：整格进一个通用寄存器。
        if (inCell || location.Kind == Aapcs64LocationKind.IndirectGeneralRegister)
        {
            if (GeneralRegisters(location, abiDescriptor) is not [var register])
            {
                return false;
            }

            pieces.Add(new CellPiece(cell, Indirect: false, 0, pointerSize, Vector: false, register));
            return true;
        }

        if (ValuePieces(location, pointerSize, abiDescriptor) is not { } parts)
        {
            return false;
        }

        pieces.AddRange(parts.Select(part => new CellPiece(cell, Indirect: true, part.Offset, part.Bytes, part.Vector, part.Register)));
        return true;
    }

    /// <summary>一颗按值放在寄存器里的值的各段（通用寄存器每个 pointerSize 字节、最后一个装剩下的；浮点寄存器每个装一个元素）。</summary>
    private static List<(bool Vector, int Register, int Offset, int Bytes)>? ValuePieces(
        Aapcs64Location location,
        int pointerSize,
        TargetAbiDescriptor abiDescriptor)
    {
        var parts = new List<(bool, int, int, int)>();
        switch (location.Kind)
        {
            case Aapcs64LocationKind.GeneralRegisters when GeneralRegisters(location, abiDescriptor) is { Length: > 0 } general:
                for (var index = 0; index < general.Length; index++)
                {
                    var bytes = Math.Min(pointerSize, location.Size - (pointerSize * index));
                    if (bytes is not (1 or 2 or 4 or 8))
                    {
                        return null;
                    }

                    parts.Add((false, general[index], pointerSize * index, bytes));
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
                    if (Analysis.Origins.CallResultRoles.Register(location.Registers[index], abiDescriptor) is not (true, var vector))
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

    private static int[]? GeneralRegisters(Aapcs64Location location, TargetAbiDescriptor abiDescriptor)
    {
        if (location.Registers.IsDefaultOrEmpty
            || location.Kind is not (Aapcs64LocationKind.GeneralRegisters or Aapcs64LocationKind.IndirectGeneralRegister))
        {
            return null;
        }

        var numbers = new int[location.Registers.Length];
        for (var index = 0; index < numbers.Length; index++)
        {
            if (Analysis.Origins.CallResultRoles.Register(location.Registers[index], abiDescriptor) is not (false, var number))
            {
                return null;
            }

            numbers[index] = number;
        }

        return numbers;
    }
}
