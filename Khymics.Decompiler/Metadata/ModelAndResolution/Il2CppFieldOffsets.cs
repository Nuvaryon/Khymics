namespace Khymics.Decompiler.Metadata;

/// <summary>
/// libil2cpp <c>il2cpp-class-internals.h</c> 的字段偏移约定，2020–6000 相同。
/// ThreadStatic 在 <c>fieldOffsets</c> 表里的值是
/// <c>tlsOff | THREAD_LOCAL_STATIC_MASK</c>；运行时
/// <c>MetadataCache::GetFieldOffsetFromIndexLocked</c> 再拆成 TLS 块内位移，
/// <c>FieldInfo.offset</c> 写成 <c>THREAD_STATIC_FIELD_OFFSET</c>（-1）。
/// </summary>
internal static class Il2CppFieldOffsets
{
    internal const uint ThreadLocalStaticMask = 0x80000000u;

    internal static bool IsThreadLocalStatic(int offset) =>
        (unchecked((uint)offset) & ThreadLocalStaticMask) != 0;

    internal static int ThreadLocalStorageOffset(int offset) =>
        unchecked((int)((uint)offset & ~ThreadLocalStaticMask));

    /// <summary>
    /// registration 的 <c>fieldOffsets</c> 表项。0 对类实例是占位（对象头占
    /// 0..pointer*2-1），对值类型第一槽合法。带 mask 的负数是 ThreadStatic，
    /// 必须绑上，否则 <c>load.unknown(new T(), tlsOff)</c> 对不上字段。
    /// </summary>
    internal static bool IsBindableRegistrationOffset(
        int offset,
        bool systemValueTypeOrEnum) =>
        offset > 0
        || IsThreadLocalStatic(offset)
        || (offset == 0 && systemValueTypeOrEnum);
}
