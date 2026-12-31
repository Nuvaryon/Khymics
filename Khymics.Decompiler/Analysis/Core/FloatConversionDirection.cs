using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 浮点 ↔ 整数的转换只有一侧是浮点：fcvtzs / fcvtzu 的结果、scvtf / ucvtf 的操作数是整数，有无符号取自指令。落在 SIMD 标量寄存器里
/// （`fcvtzs s0, s0; scvtf s0, s0` 是不经通用寄存器的 <c>(float)(int)x</c>）也一样。向量排布（`fcvtzs v0.2s`，升层时记了 simd-lanes）
/// 按 lane 走另一套折叠（il2cpp 的 +Inf 哨兵两条 lane 一起做时是 <c>fcmeq</c> + <c>bit</c>），定型照旧。重命名定初值、约束传播定终值，判据同一份。
/// </summary>
internal static class FloatConversionDirection
{
    public static bool ProducesInteger(ImmutableDictionary<string, string>? attributes)
    {
        if (!IsScalar(attributes))
        {
            return false;
        }

        if (attributes?.GetValueOrDefault("float-convert-direction") is { } direction)
        {
            if (string.Equals(direction, "float-to-int", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }

            if (string.Equals(direction, "int-to-float", StringComparison.OrdinalIgnoreCase))
            {
                return false;
            }
        }

        var mnemonic = Mnemonic(attributes)?.ToLowerInvariant();
        if (mnemonic is "fcvtzs" or "fcvtzu"
            or "fcvtas" or "fcvtau"
            or "fcvtms" or "fcvtmu"
            or "fcvtns" or "fcvtnu"
            or "fcvtps" or "fcvtpu"
            or "fjcvtzs"
            or "cvttss2si" or "cvttsd2si" or "cvtss2si" or "cvtsd2si")
        {
            return true;
        }

        return mnemonic is not null
            && (mnemonic.StartsWith("vcvt.s32.", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.u32.", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvtr.s32.", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvtr.u32.", StringComparison.Ordinal));
    }

    public static bool ConsumesInteger(ImmutableDictionary<string, string>? attributes)
    {
        if (!IsScalar(attributes))
        {
            return false;
        }

        if (attributes?.GetValueOrDefault("float-convert-direction") is { } direction)
        {
            if (string.Equals(direction, "int-to-float", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }

            if (string.Equals(direction, "float-to-int", StringComparison.OrdinalIgnoreCase))
            {
                return false;
            }
        }

        var mnemonic = Mnemonic(attributes)?.ToLowerInvariant();
        if (mnemonic is "scvtf" or "ucvtf" or "cvtsi2ss" or "cvtsi2sd")
        {
            return true;
        }

        return mnemonic is not null
            && (mnemonic.StartsWith("vcvt.f32.s32", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.f32.u32", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.f64.s32", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.f64.u32", StringComparison.Ordinal));
    }

    public static Signedness IntegerSignedness(ImmutableDictionary<string, string>? attributes)
    {
        var explicitSignedness = attributes?.GetValueOrDefault("float-convert-signedness")
            ?? attributes?.GetValueOrDefault("signedness");
        if (!string.IsNullOrEmpty(explicitSignedness))
        {
            if (string.Equals(explicitSignedness, "unsigned", StringComparison.OrdinalIgnoreCase))
            {
                return Signedness.Unsigned;
            }

            if (string.Equals(explicitSignedness, "signed", StringComparison.OrdinalIgnoreCase))
            {
                return Signedness.Signed;
            }
        }

        var mnemonic = Mnemonic(attributes)?.ToLowerInvariant();
        if (mnemonic is "fcvtzu" or "fcvtau" or "fcvtmu" or "fcvtnu" or "fcvtpu" or "ucvtf")
        {
            return Signedness.Unsigned;
        }

        if (mnemonic is not null
            && (mnemonic.StartsWith("vcvt.u32.", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvtr.u32.", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.f32.u32", StringComparison.Ordinal)
                || mnemonic.StartsWith("vcvt.f64.u32", StringComparison.Ordinal)))
        {
            return Signedness.Unsigned;
        }

        return Signedness.Signed;
    }

    private static string? Mnemonic(ImmutableDictionary<string, string>? attributes) =>
        attributes?.GetValueOrDefault("mnemonic");

    private static bool IsScalar(ImmutableDictionary<string, string>? attributes) =>
        attributes?.ContainsKey("simd-lanes") != true;
}
