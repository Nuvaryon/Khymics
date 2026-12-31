using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public enum Signedness
{
    Unknown,
    Signed,
    Unsigned
}

/// <summary>
/// C# 的 <c>ref</c> / <c>out</c> / <c>in</c>。IL2CPP 的 <c>Il2CppType.attrs</c> 里带
/// <c>PARAM_ATTRIBUTE_IN/OUT</c>，调用点必须写成对应关键字，否则对不上声明。
/// </summary>
public enum ByRefDirection
{
    Ref,
    Out,
    In
}

public abstract record TypeConstraint(EvidenceSet Evidence)
{
    public sealed record Unknown(EvidenceSet Evidence) : TypeConstraint(Evidence);

    public sealed record Integer(
        int Width,
        Signedness Signedness,
        EvidenceSet Evidence,
        bool IsCharacter = false,
        bool IsZeroLiteral = false) : TypeConstraint(Evidence)
    {
        // Native integers share a register width with long/int, but are distinct in
        // managed signatures, including ref, array and generic argument positions.
        public bool IsNativeInteger { get; init; }
    }

    public sealed record Float(int Width, EvidenceSet Evidence) : TypeConstraint(Evidence);

    public sealed record NativePointer(
        TypeConstraint? Pointee,
        MemoryRegion AddressSpace,
        EvidenceSet Evidence) : TypeConstraint(Evidence);

    public sealed record ManagedReference(
        TypeKey? Type,
        EvidenceSet Evidence) : TypeConstraint(Evidence);

    public sealed record ManagedByRef(
        TypeKey? Type,
        EvidenceSet Evidence,
        ByRefDirection Direction = ByRefDirection.Ref) : TypeConstraint(Evidence)
    {
        /// <summary>
        /// <see cref="Type"/> 为空有两种意思：被指的是什么说不出；或者被指的是「某个引用类型」——共享实例的 <c>out T</c>（T 是规范实参）、
        /// C++ 签名的 <c>Il2CppObject**</c>，类擦掉了，但那一格是一枚托管引用（与 <c>ManagedReference(null)</c> 同一个约定）。
        /// 后一种置位：那一格多大、里面是不是引用是定的。
        /// </summary>
        public bool ErasedReference { get; init; }
    }

    public sealed record ManagedValue(
        TypeKey Type,
        EvidenceSet Evidence) : TypeConstraint(Evidence);

    public sealed record Enum(
        TypeKey Type,
        Integer Underlying,
        EvidenceSet Evidence) : TypeConstraint(Evidence);

    /// <summary>ECMA-335 <c>ELEMENT_TYPE_FNPTR</c>（C# 9+ <c>delegate*&lt;...&gt;</c> / <c>delegate* unmanaged[...]&lt;...&gt;</c>）。</summary>
    public sealed record FunctionPointer(
        TypeConstraint ReturnType,
        ImmutableArray<TypeConstraint> ParameterTypes,
        string? CallingConvention,
        bool IsUnmanaged,
        EvidenceSet Evidence) : TypeConstraint(Evidence)
    {
        public ImmutableArray<TypeConstraint> Parameters =>
            ParameterTypes.IsDefault ? [] : ParameterTypes;

        public bool Equals(FunctionPointer? other) =>
            other is not null
            && EqualityContract == other.EqualityContract
            && TypeConstraintShape.Same(ReturnType, other.ReturnType)
            && string.Equals(CallingConvention, other.CallingConvention, StringComparison.Ordinal)
            && IsUnmanaged == other.IsUnmanaged
            && TypeConstraintShape.SameList(Parameters, other.Parameters);

        public override int GetHashCode()
        {
            var hash = new HashCode();
            hash.Add(EqualityContract);
            hash.Add(TypeConstraintShape.Hash(ReturnType));
            hash.Add(CallingConvention, StringComparer.Ordinal);
            hash.Add(IsUnmanaged);
            foreach (var parameter in Parameters)
            {
                hash.Add(TypeConstraintShape.Hash(parameter));
            }

            return hash.ToHashCode();
        }
    }

    public sealed record Conflict(
        TypeConstraint Left,
        TypeConstraint Right,
        EvidenceSet Evidence) : TypeConstraint(Evidence);
}

public static class TypeConstraintShape
{
    /// <summary>
    /// 只比较类型结构，忽略 <see cref="TypeConstraint.Evidence"/>。类型格的收敛必须以此为准：
    /// 证据是元数据，两个结构相同、证据不同的约束是同一个类型；若按 record 的结构相等去判，
    /// 每次合并证据都会产出新对象，传播趟就永远报"变了"，跑满迭代上限还越跑越慢。
    /// </summary>
    public static bool Same(TypeConstraint? left, TypeConstraint? right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        return (left, right) switch
        {
            (null, _) or (_, null) => false,
            (TypeConstraint.Unknown, TypeConstraint.Unknown) => true,
            (TypeConstraint.Integer a, TypeConstraint.Integer b) =>
                a.Width == b.Width
                && a.Signedness == b.Signedness
                && a.IsCharacter == b.IsCharacter
                && a.IsNativeInteger == b.IsNativeInteger
                && a.IsZeroLiteral == b.IsZeroLiteral,
            (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
            (TypeConstraint.NativePointer a, TypeConstraint.NativePointer b) =>
                a.AddressSpace == b.AddressSpace && Same(a.Pointee, b.Pointee),
            (TypeConstraint.ManagedReference a, TypeConstraint.ManagedReference b) =>
                Equals(a.Type, b.Type),
            (TypeConstraint.ManagedByRef a, TypeConstraint.ManagedByRef b) =>
                Equals(a.Type, b.Type) && a.Direction == b.Direction && a.ErasedReference == b.ErasedReference,
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) =>
                Equals(a.Type, b.Type),
            (TypeConstraint.Enum a, TypeConstraint.Enum b) =>
                Equals(a.Type, b.Type) && Same(a.Underlying, b.Underlying),
            (TypeConstraint.FunctionPointer a, TypeConstraint.FunctionPointer b) =>
                a.IsUnmanaged == b.IsUnmanaged
                && string.Equals(a.CallingConvention, b.CallingConvention, StringComparison.Ordinal)
                && Same(a.ReturnType, b.ReturnType)
                && SameList(a.Parameters, b.Parameters),
            (TypeConstraint.Conflict a, TypeConstraint.Conflict b) =>
                Same(a.Left, b.Left) && Same(a.Right, b.Right),
            _ => false
        };
    }

    public static bool SameList(ImmutableArray<TypeConstraint> left, ImmutableArray<TypeConstraint> right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Length; i++)
        {
            if (!Same(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    public static int Hash(TypeConstraint? type)
    {
        if (type is null)
        {
            return 0;
        }

        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        var hash = new HashCode();
        hash.Add(type.GetType());
        switch (type)
        {
            case TypeConstraint.Unknown:
                break;
            case TypeConstraint.Integer a:
                hash.Add(a.Width);
                hash.Add(a.Signedness);
                hash.Add(a.IsCharacter);
                hash.Add(a.IsNativeInteger);
                hash.Add(a.IsZeroLiteral);
                break;
            case TypeConstraint.Float a:
                hash.Add(a.Width);
                break;
            case TypeConstraint.NativePointer a:
                hash.Add(a.AddressSpace);
                hash.Add(Hash(a.Pointee));
                break;
            case TypeConstraint.ManagedReference a:
                hash.Add(a.Type);
                break;
            case TypeConstraint.ManagedByRef a:
                hash.Add(a.Type);
                hash.Add(a.Direction);
                hash.Add(a.ErasedReference);
                break;
            case TypeConstraint.ManagedValue a:
                hash.Add(a.Type);
                break;
            case TypeConstraint.Enum a:
                hash.Add(a.Type);
                hash.Add(Hash(a.Underlying));
                break;
            case TypeConstraint.FunctionPointer a:
                hash.Add(a.IsUnmanaged);
                hash.Add(a.CallingConvention, StringComparer.Ordinal);
                hash.Add(Hash(a.ReturnType));
                foreach (var parameter in a.Parameters)
                {
                    hash.Add(Hash(parameter));
                }

                break;
            case TypeConstraint.Conflict a:
                hash.Add(Hash(a.Left));
                hash.Add(Hash(a.Right));
                break;
        }

        return hash.ToHashCode();
    }
}

public sealed class TypeConstraintShapeComparer : IEqualityComparer<TypeConstraint>
{
    public static TypeConstraintShapeComparer Instance { get; } = new();

    public bool Equals(TypeConstraint? x, TypeConstraint? y) => TypeConstraintShape.Same(x, y);

    public int GetHashCode(TypeConstraint obj) => TypeConstraintShape.Hash(obj);
}

public static class TypeConstraintMerger
{
    public static TypeConstraint Merge(TypeConstraint left, TypeConstraint right)
    {
        if (left is TypeConstraint.Unknown)
        {
            return right;
        }

        if (right is TypeConstraint.Unknown)
        {
            return left;
        }

        if (TypeConstraintShape.Same(left, right))
        {
            var mergedEvidence = left.Evidence.Union(right.Evidence);
            return left.Evidence.Equals(mergedEvidence) ? left : left with { Evidence = mergedEvidence };
        }

        // 两个整数一律并成较宽的那个：AArch64 的 w 视图就是同一个 64 位寄存器的低半，
        // 写 w 会把高半清零，值本身没有变成另一个类型。判成 Conflict 的后果很实在——
        // 一个 `mov w20, #4` 起头、`add x20, x20, #1` 步进的循环变量会渲染成 object，
        // 它参与的每一次加减都退化成 intrinsic，读起来完全不像源码。
        // 但必须守住两条底线：
        // 1) bool（Width == 1）绝不与明确的非 bool 整数（有符号/无符号 int/uint、64 位整数或 char）静默并宽；
        //    但 AArch64 上 bool 恒常寄存在 32 位 W 寄存器（`mov w8, #0/#1`、`and w8, w8, #1`、`cbz w8` 等无符号性机器宽
        //    `Signedness.Unknown` 且 Width <= 32），此类机器宽约束与 bool 汇合应保持 bool，而非污染为 Conflict；
        // 2) char（Width == 16 && IsCharacter）与更宽的整数（如 int32/int64）汇合时绝不产生非法的 32/64 位 char，
        //    而是展宽为非字符整数。
        if (left is TypeConstraint.Integer a && right is TypeConstraint.Integer b)
        {
            if ((a.Width == 1) != (b.Width == 1))
            {
                var boolSide = a.Width == 1 ? a : b;
                var otherSide = a.Width == 1 ? b : a;
                if (otherSide.Signedness == Signedness.Unknown
                    && otherSide.Width <= 32
                    && !otherSide.IsCharacter)
                {
                    return boolSide with { Evidence = a.Evidence.Union(b.Evidence) };
                }

                return new TypeConstraint.Conflict(
                    left,
                    right,
                    left.Evidence.Union(right.Evidence));
            }

            var width = Math.Max(a.Width, b.Width);
            // Signedness.Unknown 是符号格底元（尚未确定），绝不是吸收顶元：
            // Unknown ⊔ Unsigned = Unsigned，Unknown ⊔ Signed = Signed；仅当 Signed 与 Unsigned 真正冲突时退回 Unknown。
            var signedness = a.Signedness == b.Signedness
                ? a.Signedness
                : a.Signedness == Signedness.Unknown
                    ? b.Signedness
                    : b.Signedness == Signedness.Unknown
                        ? a.Signedness
                        : Signedness.Unknown;
            // 有符号 short (Int16) 与 char (UInt16) 合并绝不可变成 char（否则负数变成 0..65535 无符号字符）。
            var isCharacter = width == 16
                && ((a.IsCharacter && b.IsCharacter)
                    || (a.IsCharacter && b.Signedness != Signedness.Signed)
                    || (b.IsCharacter && a.Signedness != Signedness.Signed));
            return new TypeConstraint.Integer(
                width,
                signedness,
                a.Evidence.Union(b.Evidence),
                isCharacter,
                a.IsZeroLiteral && b.IsZeroLiteral)
            {
                IsNativeInteger = signedness != Signedness.Unknown
                    && (a.IsNativeInteger && a.Width == width && (b.IsNativeInteger || b.Signedness == Signedness.Unknown)
                        || b.IsNativeInteger && b.Width == width && a.Signedness == Signedness.Unknown)
            };
        }

        if (left is TypeConstraint.Float fa && right is TypeConstraint.Float fb)
        {
            // AArch64 上 s(32)/d(64)/q(128) 是同一物理 NEON 寄存器 v 的低位视图（与 w/x 同理）；
            // 并成较宽浮点后，TypeConstraintPropagationPass.AtOwnWidth 按各 SsaValue 自身寄存器宽投影回 s/d/q。
            return new TypeConstraint.Float(
                Math.Max(fa.Width, fb.Width),
                fa.Evidence.Union(fb.Evidence));
        }

        // 同一 SSA 值上整数与 float 并存：C# 里是 `float x = 0` 的两种机器形态
        //（`fmov s0, #0` 对 `mov wzr` / 清寄存器），不是 object。宽度 1 的整数是 bool，
        // 明确有符号整数（Signed int/long）也不应被静默篡改成 float。
        if (MergeIntegerWithFloat(left, right) is { } real)
        {
            return real;
        }

        // 已经是 Conflict 的 0 再和 float 汇流：叶子若都是「非 bool 非明确有符号整数 / 浮点 / 未知」，
        // 仍然是 `float x = 0`，不要停在 object。含托管引用、指针、bool、明确有符号整数的 Conflict 不摊。
        if (MergeNumericConflict(left, right) is { } numeric)
        {
            return numeric;
        }

        // Conflict 是类型格的吸收顶元（⊤）：绝不把 Conflict 再嵌套进新的 Conflict，
        // 否则不动点迭代在 φ/拷贝环上会把 Conflict 树以 2^k 指数倍吹爆直至 OOM。
        if (left is TypeConstraint.Conflict leftConflict)
        {
            var mergedEvidence = leftConflict.Evidence.Union(right.Evidence);
            return leftConflict.Evidence.Equals(mergedEvidence)
                ? leftConflict
                : leftConflict with { Evidence = mergedEvidence };
        }

        if (right is TypeConstraint.Conflict rightConflict)
        {
            var mergedEvidence = left.Evidence.Union(rightConflict.Evidence);
            return rightConflict.Evidence.Equals(mergedEvidence)
                ? rightConflict
                : rightConflict with { Evidence = mergedEvidence };
        }

        return new TypeConstraint.Conflict(
            left,
            right,
            left.Evidence.Union(right.Evidence));
    }

    private static TypeConstraint? MergeIntegerWithFloat(TypeConstraint left, TypeConstraint right)
    {
        // 仅允许明确标记的字面量 0（`float x = 0`）与浮点合并，绝不把任意非零整型运算（如 Hash 位运算 / uint）静默污染成 float！
        if (left is TypeConstraint.Float real
            && right is TypeConstraint.Integer { Width: not 1, Signedness: not Signedness.Signed, IsCharacter: false, IsZeroLiteral: true })
        {
            return new TypeConstraint.Float(real.Width, real.Evidence.Union(right.Evidence));
        }

        if (right is TypeConstraint.Float other
            && left is TypeConstraint.Integer { Width: not 1, Signedness: not Signedness.Signed, IsCharacter: false, IsZeroLiteral: true })
        {
            return new TypeConstraint.Float(other.Width, left.Evidence.Union(other.Evidence));
        }

        return null;
    }

    private static TypeConstraint? MergeNumericConflict(TypeConstraint left, TypeConstraint right)
    {
        var leaves = new List<TypeConstraint>();
        if (!TryCollectNumericLeaves(left, leaves) || !TryCollectNumericLeaves(right, leaves))
        {
            return null;
        }

        TypeConstraint.Float? widest = null;
        var evidence = left.Evidence.Union(right.Evidence);
        foreach (var leaf in leaves)
        {
            evidence = evidence.Union(leaf.Evidence);
            if (leaf is TypeConstraint.Float current
                && (widest is null || current.Width > widest.Width))
            {
                widest = current;
            }
        }

        return widest is null
            ? null
            : new TypeConstraint.Float(widest.Width, evidence);
    }

    private static bool TryCollectNumericLeaves(
        TypeConstraint type,
        List<TypeConstraint> leaves)
    {
        switch (type)
        {
            case TypeConstraint.Unknown:
                return true;
            case TypeConstraint.Integer { Width: not 1, Signedness: not Signedness.Signed, IsCharacter: false, IsZeroLiteral: true } integer:
                leaves.Add(integer);
                return true;
            case TypeConstraint.Float real:
                leaves.Add(real);
                return true;
            case TypeConstraint.Conflict conflict:
                return TryCollectNumericLeaves(conflict.Left, leaves)
                    && TryCollectNumericLeaves(conflict.Right, leaves);
            default:
                return false;
        }
    }
}
