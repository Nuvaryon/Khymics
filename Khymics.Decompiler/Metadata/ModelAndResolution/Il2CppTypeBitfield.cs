using System.Runtime.CompilerServices;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// <c>Il2CppType</c> 位域字（<c>il2cpp-runtime-metadata.h</c>，Clang/AArch64 自低位分配）的两种排布：
/// <list type="bullet">
/// <item>2021.1 起：<c>attrs:16 | type:8 | num_mods:5 | byref:1 | pinned:1 | valuetype:1</c>，byref 在第 29 位；</item>
/// <item>2020.x：<c>attrs:16 | type:8 | num_mods:6 | byref:1 | pinned:1</c>，byref 在第 30 位，第 31 位是 pinned。</item>
/// </list>
/// 不按版本号判，按表里的数据判：带 valuetype 的排布里值类型必置这一位（运行时
/// <c>il2cpp_codegen_type_is_value_type</c> 直接读它），pinned 只出现在局部变量签名里、不进类型表。
/// 所以 VALUETYPE 项的第 31 位过半置位就是新排布；一个 VALUETYPE 项都没有时按新排布。
/// </summary>
internal static class Il2CppTypeBitfield
{
    public const int ValueTypeKind = 0x11;
    private const int SampleLimit = 4096;

    private static readonly ConditionalWeakTable<IBinaryImage, StrongBox<int>> ByRefBits = new();

    /// <summary>按 <c>MetadataRegistration.types</c> 判定并记下 byref 位；同一镜像只判一次。</summary>
    public static int Detect(IBinaryImage image, ulong table, int count)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (ByRefBits.TryGetValue(image, out var known))
        {
            return known.Value;
        }

        var bitsOffset = (ulong)image.PointerSize;
        var valueTypes = 0;
        var flagged = 0;
        for (var index = 0; index < count && valueTypes < SampleLimit; index++)
        {
            var slot = table + (ulong)index * (ulong)image.PointerSize;
            if (!image.TryReadPointer(slot, out _))
            {
                break;
            }

            var pointer = image.ReadRelocatedPointer(slot);
            if (pointer == 0
                || !image.TryReadUInt32(pointer + bitsOffset, out var bits)
                || ((bits >> 16) & 0xFF) != ValueTypeKind)
            {
                continue;
            }

            valueTypes++;
            if ((bits >> 31) != 0)
            {
                flagged++;
            }
        }

        var bit = valueTypes > 0 && flagged * 2 < valueTypes ? 30 : 29;
        ByRefBits.AddOrUpdate(image, new StrongBox<int>(bit));
        return bit;
    }

    /// <summary>已判定的 byref 位；还没判定（没有类型表）时按新排布。</summary>
    public static int ByRefBit(IBinaryImage image) =>
        ByRefBits.TryGetValue(image, out var known) ? known.Value : 29;

    public static bool IsByRef(uint bits, int byRefBit) => ((bits >> byRefBit) & 1) != 0;
}
