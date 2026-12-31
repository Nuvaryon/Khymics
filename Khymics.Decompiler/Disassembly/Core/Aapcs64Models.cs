using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

public enum Aapcs64TypeKind
{
    Void,
    Integer,
    Pointer,
    Float16,
    Float32,
    Float64,
    Vector64,
    Vector128,
    Aggregate
}

public sealed record Aapcs64Type(
    Aapcs64TypeKind Kind,
    int Size,
    int Alignment,
    Aapcs64TypeKind? HomogeneousElementKind = null,
    int HomogeneousElementCount = 0)
{
    public bool IsHomogeneousFloatingAggregate =>
        Kind == Aapcs64TypeKind.Aggregate
        && HomogeneousElementKind is Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64
        && HomogeneousElementCount is >= 1 and <= 4;

    public bool IsHomogeneousShortVectorAggregate =>
        Kind == Aapcs64TypeKind.Aggregate
        && HomogeneousElementKind is Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128
        && HomogeneousElementCount is >= 1 and <= 4;

    public bool IsHomogeneousAggregate =>
        IsHomogeneousFloatingAggregate || IsHomogeneousShortVectorAggregate;

    public static Aapcs64Type Void { get; } =
        new(Aapcs64TypeKind.Void, 0, 1);

    public static Aapcs64Type Int32 { get; } =
        new(Aapcs64TypeKind.Integer, 4, 4);

    public static Aapcs64Type Int64 { get; } =
        new(Aapcs64TypeKind.Integer, 8, 8);

    public static Aapcs64Type Pointer { get; } =
        new(Aapcs64TypeKind.Pointer, 8, 8);

    public static Aapcs64Type Pointer32 { get; } =
        new(Aapcs64TypeKind.Pointer, 4, 4);

    public static Aapcs64Type PointerFor(int pointerSize) =>
        pointerSize == 4 ? Pointer32 : Pointer;

    public static Aapcs64Type Float16 { get; } =
        new(Aapcs64TypeKind.Float16, 2, 2);

    public static Aapcs64Type Float32 { get; } =
        new(Aapcs64TypeKind.Float32, 4, 4);

    public static Aapcs64Type Float64 { get; } =
        new(Aapcs64TypeKind.Float64, 8, 8);

    public static Aapcs64Type Vector64 { get; } =
        new(Aapcs64TypeKind.Vector64, 8, 8);

    public static Aapcs64Type Vector128 { get; } =
        new(Aapcs64TypeKind.Vector128, 16, 16);

    public static Aapcs64Type Aggregate(int size, int alignment = 8) =>
        new(Aapcs64TypeKind.Aggregate, size, alignment);

    public static Aapcs64Type Hfa(Aapcs64TypeKind elementKind, int count)
    {
        if (elementKind is not (Aapcs64TypeKind.Float16 or Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64))
        {
            throw new ArgumentException("HFA 元素必须是 float16、float32 或 float64。", nameof(elementKind));
        }

        if (count is < 1 or > 4)
        {
            throw new ArgumentOutOfRangeException(nameof(count), "HFA 元素数必须为 1 到 4。");
        }

        var elementSize = elementKind switch
        {
            Aapcs64TypeKind.Float16 => 2,
            Aapcs64TypeKind.Float32 => 4,
            _ => 8
        };
        return new Aapcs64Type(
            Aapcs64TypeKind.Aggregate,
            elementSize * count,
            elementSize,
            elementKind,
            count);
    }

    public static Aapcs64Type Hva(Aapcs64TypeKind elementKind, int count)
    {
        if (elementKind is not (Aapcs64TypeKind.Vector64 or Aapcs64TypeKind.Vector128))
        {
            throw new ArgumentException("HVA 元素必须是 vector64 或 vector128。", nameof(elementKind));
        }

        if (count is < 1 or > 4)
        {
            throw new ArgumentOutOfRangeException(nameof(count), "HVA 元素数必须为 1 到 4。");
        }

        var elementSize = elementKind == Aapcs64TypeKind.Vector64 ? 8 : 16;
        return new Aapcs64Type(
            Aapcs64TypeKind.Aggregate,
            elementSize * count,
            elementSize,
            elementKind,
            count);
    }
}

public enum Aapcs64HiddenArgumentKind
{
    None,
    This,
    RuntimeMethod,
    StructureReturn,
    /// <summary>
    /// 完整泛型共享返回 <c>T</c> 时，codegen 在用户实参之后、<c>MethodInfo*</c>
    /// 之前插入的 <c>void* il2cppRetVal</c>。不是 AAPCS64 的 <c>x8</c> sret。
    /// </summary>
    SharedGenericReturn
}

public sealed record Aapcs64Parameter(
    string Name,
    Aapcs64Type Type,
    Aapcs64HiddenArgumentKind HiddenKind = Aapcs64HiddenArgumentKind.None);

public sealed record Aapcs64MethodSignature
{
    public Aapcs64MethodSignature(
        Aapcs64Type returnType,
        IEnumerable<Aapcs64Parameter> parameters,
        bool hasThis = false,
        bool hasRuntimeMethod = false,
        bool hasSharedGenericReturn = false)
    {
        ReturnType = returnType;
        Parameters = parameters.ToImmutableArray();
        HasThis = hasThis;
        HasRuntimeMethod = hasRuntimeMethod;
        HasSharedGenericReturn = hasSharedGenericReturn;
    }

    public Aapcs64Type ReturnType { get; }

    public ImmutableArray<Aapcs64Parameter> Parameters { get; }

    public bool HasThis { get; }

    public bool HasRuntimeMethod { get; }

    public bool HasSharedGenericReturn { get; }
}

public enum Aapcs64LocationKind
{
    Void,
    GeneralRegisters,
    VectorRegisters,
    Stack,
    IndirectGeneralRegister,
    IndirectStack,
    IndirectResult
}

public sealed record Aapcs64Location(
    Aapcs64LocationKind Kind,
    ImmutableArray<string> Registers,
    int? StackOffset,
    int Size,
    int Alignment)
{
    public bool IsIndirect => Kind is
        Aapcs64LocationKind.IndirectGeneralRegister
        or Aapcs64LocationKind.IndirectStack
        or Aapcs64LocationKind.IndirectResult;

    public static Aapcs64Location Void { get; } =
        new(Aapcs64LocationKind.Void, [], null, 0, 1);
}

public sealed record Aapcs64ParameterLayout(
    Aapcs64Parameter Parameter,
    Aapcs64Location Location);

public sealed record Aapcs64CallLayout(
    Aapcs64Location ReturnLocation,
    ImmutableArray<Aapcs64ParameterLayout> Parameters,
    Aapcs64ParameterLayout? StructureReturn,
    int StackArgumentSize);
