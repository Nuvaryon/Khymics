using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 转换类的一元运算：结果是什么由结点自己的 <see cref="SemanticExpression.Type"/> 说了算（转成哪个类型、截到 / 扩到多宽），
/// 运算符和操作数相同、目标不同的两个结点不是同一个值——<c>x as A</c> 与 <c>x as B</c>、截到 8 位与截到 16 位、<c>(float)x</c> 与 <c>(double)x</c>。
/// 别的结点上的 Type 只是「这颗值现在定成了什么型」，同一颗值在两处可以定得不一样，判等不看；转换结点的不能不看。
/// </summary>
public static class SemanticConversions
{
    public static bool IsConversion(string op) =>
        op is "cast" or "as" or "box" or "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert"
            or "float_convert" or "float_truncate" or "float_extend" or "conv" or "reinterpret" or "bit_cast" or "to_pointer";

    /// <summary>
    /// 两个转换的目标是不是同一个。整数只比宽度：有无符号在运算符上（<c>sign_extend</c> / <c>zero_extend</c>、<c>int_convert</c> / <c>uint_convert</c>），
    /// 类型上的符号、字符标记只是定型的痕迹。枚举与同宽的整数是同一组位。托管类型比类型键。
    /// </summary>
    public static bool SameTarget(TypeConstraint? left, TypeConstraint? right) =>
        (left, right) switch
        {
            (TypeConstraint.Integer a, TypeConstraint.Integer b) => a.Width == b.Width,
            (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
            (TypeConstraint.Enum a, TypeConstraint.Enum b) => a.Type.Equals(b.Type),
            (TypeConstraint.Enum a, TypeConstraint.Integer b) => a.Underlying.Width == b.Width,
            (TypeConstraint.Integer a, TypeConstraint.Enum b) => a.Width == b.Underlying.Width,
            (TypeConstraint.ManagedReference a, TypeConstraint.ManagedReference b) => Equals(a.Type, b.Type),
            (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => a.Type.Equals(b.Type),
            (TypeConstraint.ManagedByRef a, TypeConstraint.ManagedByRef b) =>
                Equals(a.Type, b.Type) && a.Direction == b.Direction && a.ErasedReference == b.ErasedReference,
            (TypeConstraint.NativePointer a, TypeConstraint.NativePointer b) =>
                a.AddressSpace == b.AddressSpace && SameTarget(a.Pointee, b.Pointee),
            (TypeConstraint.FunctionPointer a, TypeConstraint.FunctionPointer b) =>
                a.IsUnmanaged == b.IsUnmanaged
                && string.Equals(a.CallingConvention, b.CallingConvention, StringComparison.Ordinal)
                && SameTarget(a.ReturnType, b.ReturnType)
                && a.Parameters.Length == b.Parameters.Length
                && a.Parameters.Zip(b.Parameters).All(pair => SameTarget(pair.First, pair.Second)),
            (TypeConstraint.Unknown or null, TypeConstraint.Unknown or null) => true,
            _ => false
        };

    /// <summary>
    /// 名义转换：结果是哪个类的值由目标类型本身决定，不止是多少位——拆箱（<c>cast</c> 的操作数是对象）运行时按 <c>klass-&gt;element_class</c> 判等，
    /// <c>(char)o</c> 与 <c>(ushort)o</c>、<c>(sbyte)o</c> 与 <c>(byte)o</c>、<c>(int)o</c> 与 <c>(uint)o</c> 各查各的类；装箱按类分配对象；<c>as</c> 按类判型。
    /// </summary>
    public static bool IsNominal(string op) => op is "cast" or "as" or "box";

    private static bool DistinguishesSignedness(string op) => IsNominal(op) || op == "conv";

    /// <summary>
    /// 带运算符的口径：名义转换及通用 <c>conv</c> 的整数目标连符号、字符标记一起比，名义转换的枚举不与整数互认（装箱出来不是同一个类）；
    /// 其余转换（截断 / 扩展 / 数值转换）照 <see cref="SameTarget(TypeConstraint?, TypeConstraint?)"/> 只比宽度。
    /// 只比宽度时 Newtonsoft EnumUtils.ToUInt64 的 <c>case UInt16: return (ushort)value;</c> 被并进 <c>case Char: return (char)value;</c>（静默错码：拆箱抛 InvalidCast）。
    /// </summary>
    public static bool SameTarget(string op, TypeConstraint? left, TypeConstraint? right) =>
        !DistinguishesSignedness(op)
            ? SameTarget(left, right)
            : (left, right) switch
            {
                (TypeConstraint.Integer a, TypeConstraint.Integer b) =>
                    a.Width == b.Width && a.Signedness == b.Signedness && a.IsCharacter == b.IsCharacter,
                (TypeConstraint.Enum, TypeConstraint.Integer) or (TypeConstraint.Integer, TypeConstraint.Enum) when IsNominal(op) => false,
                (TypeConstraint.Enum a, TypeConstraint.Integer b) =>
                    a.Underlying.Width == b.Width && a.Underlying.Signedness == b.Signedness && a.Underlying.IsCharacter == b.IsCharacter,
                (TypeConstraint.Integer a, TypeConstraint.Enum b) =>
                    a.Width == b.Underlying.Width && a.Signedness == b.Underlying.Signedness && a.IsCharacter == b.Underlying.IsCharacter,
                _ => SameTarget(left, right)
            };

    /// <summary>带运算符的紧凑写法，同 <see cref="SameTarget(string, TypeConstraint?, TypeConstraint?)"/> 的口径。</summary>
    public static string TargetText(string op, TypeConstraint? target) =>
        DistinguishesSignedness(op) && target is TypeConstraint.Integer integer
            ? SignedIntegerText(integer)
            : IsNominal(op) && target is TypeConstraint.Enum enumeration
                ? "enum " + Key(enumeration.Type)
                : op == "conv" && target is TypeConstraint.Enum convEnum
                    ? SignedIntegerText(convEnum.Underlying)
                    : TargetText(target);

    /// <summary>目标的紧凑写法，同 <see cref="SameTarget(TypeConstraint?, TypeConstraint?)"/> 的口径：相同的目标写出来一样，不同的不一样。</summary>
    public static string TargetText(TypeConstraint? target) =>
        target switch
        {
            TypeConstraint.Integer integer => "i" + integer.Width,
            TypeConstraint.Float real => "f" + real.Width,
            TypeConstraint.Enum enumeration => "i" + enumeration.Underlying.Width,
            TypeConstraint.ManagedReference { Type: { } key } => "ref " + Key(key),
            TypeConstraint.ManagedReference => "ref",
            TypeConstraint.ManagedValue { Type: var key } => "val " + Key(key),
            TypeConstraint.ManagedByRef { Type: { } key } byRef => $"byref:{byRef.Direction}{(byRef.ErasedReference ? ":erased" : "")} " + Key(key),
            TypeConstraint.ManagedByRef byRef => $"byref:{byRef.Direction}{(byRef.ErasedReference ? ":erased" : "")}",
            TypeConstraint.NativePointer { Pointee: { } pointee } ptr => $"ptr:{ptr.AddressSpace}<" + TargetText(pointee) + ">",
            TypeConstraint.NativePointer ptr => $"ptr:{ptr.AddressSpace}",
            TypeConstraint.FunctionPointer fn =>
                $"fnptr:{(fn.IsUnmanaged ? "unmanaged" : "managed")}:{fn.CallingConvention ?? ""}<{string.Join(",", fn.Parameters.Select(TargetText).Append(TargetText(fn.ReturnType)))}>",
            _ => "?"
        };

    private static string SignedIntegerText(TypeConstraint.Integer integer) =>
        (integer.IsCharacter ? "c" : integer.Signedness switch { Signedness.Signed => "s", Signedness.Unsigned => "u", _ => "i" }) + integer.Width;

    private static string Key(TypeKey key) =>
        key.IsConstructed ? key.FullName + "<" + string.Join(",", key.Arguments.Select(Key)) + ">" : key.FullName;
}
