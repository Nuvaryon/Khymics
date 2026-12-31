using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// AAPCS64 §6.9 的间接结果位置寄存器 x8：只有大于 16 字节的非 HFA/HVA 复合类型经它返回，别的返回类型下 x8 只是
/// 普通的临时寄存器——clang 常拿它暂存地址（栈传实参 <c>str x8, [sp]</c> 里的 out 槽地址就在 x8 里）。
/// 调用时 x8 指着帧，不能单凭这一点就当 sret：签名已经说明返回整数 / 浮点 / bool / 枚举 / void / 具体的类引用时，
/// 那个帧地址不是结果缓冲，当成缓冲会把调用的返回值写进那一格（<c>entry = TryBuildMeshEntry(…, out entry)</c>）。
/// 还没解出的返回类型、共享泛型擦成 <c>object</c> 的返回、值类型，才可能其实是间接返回。
/// </summary>
public static class IndirectResultAbi
{
    public static bool MayReturnIndirectly(TypeConstraint? type) =>
        type switch
        {
            null or TypeConstraint.Unknown or TypeConstraint.Conflict => true,
            TypeConstraint.ManagedReference { Type: null } => true,
            TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } } => true,
            // `List<T>.get_Item` 的 T：实参可能是大值类型（只有方法表的转储里调用只认得出定义，实例要到接收者定型才知道）。
            TypeConstraint.ManagedReference { Type: { } parameter } when SharedGenericUseFolding.IsTypeParameter(parameter) => true,
            TypeConstraint.ManagedValue managed => !IsPrimitive(managed),
            _ => false
        };

    /// <summary>解出的返回类型下还可能是间接返回时保留 <paramref name="structureReturn"/>，否则丢掉。</summary>
    public static SemanticExpression? Admit(TypeConstraint? returnType, SemanticExpression? structureReturn, IAbiLayoutClassifier? abi) =>
        structureReturn is not null
        && MayReturnIndirectly(returnType)
        // 值类型量得出布局时不用猜：按目标 ABI 规则判定是否走间接结果缓冲（如 AAPCS64 大于 16 字节非 HFA 走 x8）。
        && !(returnType is TypeConstraint.ManagedValue
            && abi?.TryClassifyValueTypeReturn(returnType) is { } layout
            && !ValueTypeAbiLayout.For(abi.AbiDescriptor.Abi).IsIndirectStructureReturn(layout))
            ? structureReturn
            : null;

    /// <summary>
    /// 放不进寄存器的值类型形参（按目标 ABI 规则，如 AAPCS64 B.4 大于 16 字节非 HFA）在寄存器里是指向调用方副本的指针：
    /// <c>str x2, [sp, #0x18]</c> 溢出的是那枚指针，只有指针字节宽度。按形参类型算成整颗的话会盖住旁边的格子。
    /// </summary>
    public static bool IsPointerToCallerCopy(SemanticExpression value, IInstanceFieldLookup? lookup)
    {
        if (value is not SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue { Type: var key } declared }
            || lookup is not IAbiLayoutClassifier abi)
        {
            return false;
        }

        var spec = Model.TargetAbiSpec.From(abi.AbiDescriptor.Abi);
        return lookup.UnboxedInstanceSize(key) is { } size
            && size > spec.MaxDirectAggregateReturnBytes
            && (!spec.SupportsHomogeneousFloatAggregate || abi.Classify(declared) is not { IsHomogeneousAggregate: true });
    }

    public static bool IsPrimitive(TypeConstraint.ManagedValue managed) =>
        managed.Type is { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true }
        && managed.Type.Name is "Void" or "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Single" or "Double";
}
