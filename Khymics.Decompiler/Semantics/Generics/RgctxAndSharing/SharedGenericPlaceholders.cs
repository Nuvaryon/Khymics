using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 共享泛型代码里顶替真实类型实参的占位。引用类型共享成 <c>System.Object</c>；枚举按底层整数共享成 il2cpp 自己的
/// <c>System.Int32Enum</c> 一族（libil2cpp vm/Runtime.cpp 的 <c>*_shared_enum</c>、metadata/GenericSharing.cpp）。
/// 它们只说明「这段代码是共用的」，不是值真正的类型。
/// </summary>
internal static class SharedGenericPlaceholders
{
    /// <summary>枚举占位顶替的那一类枚举的底层整数；不是枚举占位时为 null。</summary>
    public static (int Width, Signedness Signedness)? EnumUnderlying(TypeKey key) =>
        !key.IsConstructed && (string.IsNullOrEmpty(key.Namespace) || key.Namespace == "System")
            && (string.IsNullOrEmpty(key.Assembly) || TypeKey.IsCoreLibAssembly(key.Assembly))
            ? key.Name switch
            {
                "SByteEnum" => (8, Signedness.Signed),
                "ByteEnum" => (8, Signedness.Unsigned),
                "Int16Enum" => (16, Signedness.Signed),
                "UInt16Enum" => (16, Signedness.Unsigned),
                "Int32Enum" => (32, Signedness.Signed),
                "UInt32Enum" => (32, Signedness.Unsigned),
                "Int64Enum" => (64, Signedness.Signed),
                "UInt64Enum" => (64, Signedness.Unsigned),
                _ => null
            }
            : null;

    /// <summary>占位实参：按引用类型共享的 <c>object</c>，或枚举占位。</summary>
    public static bool IsPlaceholderArgument(TypeKey argument) =>
        argument is { Namespace: "System", Name: "Object", IsConstructed: false }
            && (string.IsNullOrEmpty(argument.Assembly) || TypeKey.IsCoreLibAssembly(argument.Assembly))
        || EnumUnderlying(argument) is not null;

    /// <summary>
    /// <paramref name="written"/> 是共享实现的实例（实参结构化地带着，或写在名字里：<c>Nullable&lt;Int32Enum&gt;</c>），
    /// <paramref name="declared"/> 是同一个泛型定义的闭合实例（实参里没有占位），前者的实参是后者擦出来的（<see cref="ErasedFrom"/>）：
    /// 这颗值在声明的位置上就是那个闭合实例。
    /// </summary>
    public static bool IsSharedInstanceOf(TypeConstraint written, TypeConstraint declared) =>
        declared is TypeConstraint.ManagedValue { Type: { IsConstructed: true } closed }
        && !closed.Arguments.Any(IsPlaceholderArgument)
        && written is TypeConstraint.ManagedValue { Type: var shared }
        && TypeKey.SameDefinition(shared, closed)
        && ErasedFrom(PrintedGenericTypeKeys.Normalize(shared).Arguments, closed.Arguments);

    /// <summary>
    /// 共享形的实参表是不是这张闭合实参表擦出来的：个数相同，占位以外的各位原样留着、和闭合的那一位是同一个类型。
    /// 值类型实参不擦（值类型各有各的代码），所以和引用实参混着的实例只在引用那几位上是占位：
    /// <c>KeyValuePair&lt;int, Foo&gt;</c> 的共享形是 <c>KeyValuePair&lt;int, object&gt;</c>，不要求实参全是占位
    /// （一位占位也没有、各位都相同的，是同一个实例换了拼法，也算）。
    /// </summary>
    public static bool ErasedFrom(ImmutableArray<TypeKey> shared, ImmutableArray<TypeKey> closed) =>
        shared.Length == closed.Length
        && shared.Zip(closed).All(pair => IsPlaceholderArgument(pair.First) || SameKeptArgument(pair.First, pair.Second));

    /// <summary>
    /// 共享形里原样留着的那一位和闭合实例的那一位是同一个类型（泛型的逐层比）。共享形多半来自转储的名字，实参只打印了短名——
    /// 没有命名空间、没有程序集（<c>Dictionary.Enumerator&lt;Vector3i, object&gt;</c>）；闭合的那边是 metadata 的全名。短名的那一边按名字认。
    /// </summary>
    public static bool SameKeptArgument(TypeKey kept, TypeKey closed)
    {
        kept = PrintedGenericTypeKeys.Normalize(kept);
        closed = PrintedGenericTypeKeys.Normalize(closed);
        if (kept.Arguments.Length != closed.Arguments.Length
            || !kept.Arguments.Zip(closed.Arguments).All(pair => SameKeptArgument(pair.First, pair.Second)))
        {
            return false;
        }

        return TypeKey.SameDefinition(kept, closed)
            || string.IsNullOrEmpty(kept.Assembly)
                && string.IsNullOrEmpty(kept.Namespace)
                && string.Equals(kept.Name, closed.Name, StringComparison.Ordinal);
    }
}
