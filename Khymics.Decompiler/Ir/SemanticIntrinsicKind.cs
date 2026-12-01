using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义层内建原语的强类型分类：替代跨 150 个文件的散落字符串精确匹配，
/// 与现有 <see cref="SemanticExpression.RuntimeIntrinsic.Name"/> 保持一一对应，
/// 便于各趟按枚举快速分派而无需重复比较字符串。
/// </summary>
public enum SemanticIntrinsicKind
{
    Unknown = 0,
    LoadUnknown,
    LoadCompound,
    LoadCompoundPart,
    LoadRegisterLane,
    InsertRegisterLane,
    StoreUnknown,
    StoreCompound,
    CallUnknown,
    CallIndirect,
    CallMemcpy,
    CallMemmove,
    CallMemset,
    MetadataType,
    MetadataMethod,
    MetadataString,
    MetadataFieldRva,
    MetadataFieldOffset,
    SsaSelect,
    CSelect,
    PtrAdd,
    PtrSubtract,
    AddressOf,
    SizeOf,
    FloatConvert,
    BitCast,
    Arm64StoreWriteback,
    Arm64Adds,
    Arm64Subs,
    Arm64LaneSplat,
    Arm64Dup,
    Arm64Other,
    RuntimeSharedReturn,
    RuntimeCaughtException,
    YieldReturn,
    YieldBreak,
    LocalFunction,
    DefaultValue,
    Uninitialized,
    StackAlloc,
    MemoryBarrier,
    AtomicOperation,
    ConstrainedCall,
    ConstrainedCallData,
    StaticConstrainedCallData,
    DelegateInvoke,
    Box,
    Unbox,
    IsInst,
    CastClass,
    NewObj,
    InitArray,
    WriteBarrier,
    TypeOf
}

public static class SemanticIntrinsicClassifier
{
    public static SemanticIntrinsicKind Classify(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return SemanticIntrinsicKind.Unknown;
        }

        return name switch
        {
            "load.unknown" => SemanticIntrinsicKind.LoadUnknown,
            "load.compound" => SemanticIntrinsicKind.LoadCompound,
            "load.compound_part" => SemanticIntrinsicKind.LoadCompoundPart,
            "load.register_lane" => SemanticIntrinsicKind.LoadRegisterLane,
            "insert.register_lane" => SemanticIntrinsicKind.InsertRegisterLane,
            "store.unknown" => SemanticIntrinsicKind.StoreUnknown,
            "store.compound" => SemanticIntrinsicKind.StoreCompound,
            "call.unknown" => SemanticIntrinsicKind.CallUnknown,
            "call.indirect" => SemanticIntrinsicKind.CallIndirect,
            "call.memcpy" => SemanticIntrinsicKind.CallMemcpy,
            "call.memmove" => SemanticIntrinsicKind.CallMemmove,
            "call.memset" => SemanticIntrinsicKind.CallMemset,
            "ssa.select" => SemanticIntrinsicKind.SsaSelect,
            "cselect" => SemanticIntrinsicKind.CSelect,
            "ptr.add" => SemanticIntrinsicKind.PtrAdd,
            "ptr.subtract" => SemanticIntrinsicKind.PtrSubtract,
            "address_of" => SemanticIntrinsicKind.AddressOf,
            "sizeof" => SemanticIntrinsicKind.SizeOf,
            "float_convert" => SemanticIntrinsicKind.FloatConvert,
            "bit_cast" => SemanticIntrinsicKind.BitCast,
            "arm64.store_writeback" => SemanticIntrinsicKind.Arm64StoreWriteback,
            "arm64.adds" => SemanticIntrinsicKind.Arm64Adds,
            "arm64.subs" => SemanticIntrinsicKind.Arm64Subs,
            "arm64.lane_splat" => SemanticIntrinsicKind.Arm64LaneSplat,
            "arm64.dup" => SemanticIntrinsicKind.Arm64Dup,
            "runtime.shared_return" => SemanticIntrinsicKind.RuntimeSharedReturn,
            "caught.exception" => SemanticIntrinsicKind.RuntimeCaughtException,
            "yield.return" => SemanticIntrinsicKind.YieldReturn,
            "yield.break" => SemanticIntrinsicKind.YieldBreak,
            "default" or "Default" => SemanticIntrinsicKind.DefaultValue,
            "Uninitialized" => SemanticIntrinsicKind.Uninitialized,
            "stackalloc" => SemanticIntrinsicKind.StackAlloc,
            "memory.barrier" => SemanticIntrinsicKind.MemoryBarrier,
            "il2cpp.constrained_call" => SemanticIntrinsicKind.ConstrainedCall,
            "il2cpp.constrained_call_data" => SemanticIntrinsicKind.ConstrainedCallData,
            "il2cpp.static_constrained_call_data" => SemanticIntrinsicKind.StaticConstrainedCallData,
            "il2cpp.delegate_invoke" => SemanticIntrinsicKind.DelegateInvoke,
            "il2cpp.box" => SemanticIntrinsicKind.Box,
            "il2cpp.unbox" => SemanticIntrinsicKind.Unbox,
            "il2cpp.isinst" => SemanticIntrinsicKind.IsInst,
            "il2cpp.castclass" => SemanticIntrinsicKind.CastClass,
            "il2cpp.newobj" => SemanticIntrinsicKind.NewObj,
            "il2cpp.init_array" => SemanticIntrinsicKind.InitArray,
            "il2cpp.write_barrier" => SemanticIntrinsicKind.WriteBarrier,
            "typeof" => SemanticIntrinsicKind.TypeOf,
            _ when name.StartsWith("metadata.type:", StringComparison.Ordinal) => SemanticIntrinsicKind.MetadataType,
            _ when name.StartsWith("metadata.method:", StringComparison.Ordinal) => SemanticIntrinsicKind.MetadataMethod,
            _ when name.StartsWith("metadata.string:", StringComparison.Ordinal) => SemanticIntrinsicKind.MetadataString,
            _ when name.StartsWith("metadata.field_rva:", StringComparison.Ordinal) => SemanticIntrinsicKind.MetadataFieldRva,
            _ when name.StartsWith("metadata.field_offset:", StringComparison.Ordinal) => SemanticIntrinsicKind.MetadataFieldOffset,
            _ when name.StartsWith("local.function:", StringComparison.Ordinal) => SemanticIntrinsicKind.LocalFunction,
            _ when name.StartsWith("arm64.", StringComparison.Ordinal) => SemanticIntrinsicKind.Arm64Other,
            _ when name.StartsWith("atomic.", StringComparison.Ordinal) => SemanticIntrinsicKind.AtomicOperation,
            _ => SemanticIntrinsicKind.Unknown
        };
    }

    public static bool IsUnresolvedLoad(SemanticIntrinsicKind kind) =>
        kind is SemanticIntrinsicKind.LoadUnknown
            or SemanticIntrinsicKind.LoadCompound
            or SemanticIntrinsicKind.LoadCompoundPart
            or SemanticIntrinsicKind.LoadRegisterLane
            or SemanticIntrinsicKind.PtrAdd
            or SemanticIntrinsicKind.PtrSubtract
            or SemanticIntrinsicKind.Arm64StoreWriteback;

    public static bool IsUnresolvedStore(SemanticIntrinsicKind kind) =>
        kind is SemanticIntrinsicKind.StoreUnknown
            or SemanticIntrinsicKind.StoreCompound;

    public static bool IsResidue(SemanticIntrinsicKind kind) =>
        kind is SemanticIntrinsicKind.LoadUnknown
            or SemanticIntrinsicKind.LoadCompound
            or SemanticIntrinsicKind.LoadCompoundPart
            or SemanticIntrinsicKind.LoadRegisterLane
            or SemanticIntrinsicKind.InsertRegisterLane
            or SemanticIntrinsicKind.StoreUnknown
            or SemanticIntrinsicKind.StoreCompound
            or SemanticIntrinsicKind.CallUnknown
            or SemanticIntrinsicKind.CallIndirect
            or SemanticIntrinsicKind.PtrAdd
            or SemanticIntrinsicKind.PtrSubtract
            or SemanticIntrinsicKind.Arm64StoreWriteback
            or SemanticIntrinsicKind.Arm64Adds
            or SemanticIntrinsicKind.Arm64Subs
            or SemanticIntrinsicKind.Arm64LaneSplat
            or SemanticIntrinsicKind.Arm64Dup
            or SemanticIntrinsicKind.Arm64Other
            or SemanticIntrinsicKind.RuntimeSharedReturn;
}

/// <summary>语义层二元/一元运算符规范化辅助。</summary>
public static class SemanticOperators
{
    public static string NormalizeBinary(string op) => op switch
    {
        "eq" => "==",
        "ne" => "!=",
        "lt" => "<",
        "le" => "<=",
        "gt" => ">",
        "ge" => ">=",
        _ => op
    };

    public static bool IsEquality(string op) => op is "==" or "eq" or "!=" or "ne";
}
