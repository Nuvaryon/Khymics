using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把已经认出托管名字的 <c>call.Get</c> / <c>call.build</c> 占位调用收成一次
/// <see cref="SemanticExpression.Call"/>。
///
/// lowering 在调用绑定置信度不够、或 HFA/隐藏 <c>MethodInfo*</c> 对不齐时，
/// 仍可能从地址/符号拿到 C# 方法名，却发成 <c>RuntimeIntrinsic</c>。那不是
/// 某个游戏的脚本形状：2020–6000 的 il2cpp 托管入口都是
/// <c>fn(this?, 用户实参…, MethodInfo*)</c>，名字来自 metadata / PLT 之外的
/// 方法符号。libc / personality / memcpy 那类保留名仍留 intrinsic，交给各自
/// 的专用折叠。
/// </summary>
public static class NamedCallIntrinsicFolding
{
    public static SemanticExpression.Call? TryBind(
        string intrinsicName,
        ImmutableArray<SemanticExpression> arguments,
        TypeConstraint type,
        EvidenceSet evidence,
        MethodKey? method = null,
        CallDispatch? dispatch = null)
    {
        if (!intrinsicName.StartsWith("call.", StringComparison.Ordinal)
            || !TryBareName(intrinsicName, out var name))
        {
            return null;
        }

        arguments = StripHiddenMethodInfo(arguments);
        SemanticExpression? receiver = null;
        if (arguments.Length > 0 && LooksLikeInstanceReceiver(arguments[0]))
        {
            receiver = arguments[0];
            arguments = arguments.RemoveAt(0);
        }

        return new SemanticExpression.Call(
            method,
            name,
            receiver,
            arguments,
            dispatch ?? CallDispatch.Recovered,
            type,
            evidence);
    }

    /// <summary>
    /// <c>call.BuildMetadataJson</c> 只有名字。按接收者类型（没有就用当前方法的声明类型）
    /// 向 metadata 要唯一签名，按值传的大结构体才知道实参是那颗值而不是 <c>sp+N</c>。
    /// 同名重载对不上实参个数就不猜。
    /// </summary>
    private static TypeKey? OwnerOf(SemanticExpression? receiver) =>
        receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key } => key,
            TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } key } => key,
            _ => null
        };

    public static bool TryBareName(string display, out string name)
    {
        name = display;
        if (name.StartsWith("call.", StringComparison.Ordinal))
        {
            name = name["call.".Length..];
        }

        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            name = name[(separator + 2)..];
        }

        var dot = name.LastIndexOf('.');
        if (dot >= 0)
        {
            name = name[(dot + 1)..];
        }

        if (!IsSimpleIdentifier(name) || IsReservedRuntimeName(name))
        {
            name = string.Empty;
            return false;
        }

        return true;
    }

    public static bool IsManagedCallName(string display) => TryBareName(display, out _);

    internal static bool IsReservedRuntimeName(string name)
    {
        if (name.StartsWith("__", StringComparison.Ordinal)
            || name.StartsWith("il2cpp_", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        return name is "unknown"
            or "indirect"
            or "box"
            or "unbox"
            or "object_new"
            or "compound"
            or "memcpy"
            or "memmove"
            or "memset"
            or "memcmp"
            or "modf"
            or "sincos"
            or "sincosf"
            or "exp2"
            or "exp2f"
            or "pow"
            or "powf"
            or "log"
            or "logf"
            or "log10"
            or "log10f"
            or "sqrt"
            or "sqrtf"
            or "fabs"
            or "fabsf"
            or "floor"
            or "floorf"
            or "ceil"
            or "ceilf"
            or "round"
            or "roundf"
            or "fmod"
            or "fmodf"
            or "ldexp"
            or "ldexpf"
            or "abort"
            or "raise"
            or "longjmp"
            or "setjmp"
            or "malloc"
            or "free"
            or "calloc"
            or "realloc";
    }

    internal static bool IsSimpleIdentifier(string name)
    {
        if (string.IsNullOrEmpty(name)
            || name[0] is not ('_' or >= 'A' and <= 'Z' or >= 'a' and <= 'z'))
        {
            return false;
        }

        for (var index = 1; index < name.Length; index++)
        {
            if (name[index] is not ('_' or >= 'A' and <= 'Z' or >= 'a' and <= 'z' or >= '0' and <= '9'))
            {
                return false;
            }
        }

        return true;
    }

    private static ImmutableArray<SemanticExpression> StripHiddenMethodInfo(
        ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.IsDefaultOrEmpty || !IsHiddenMethodInfo(arguments[^1]))
        {
            return arguments;
        }

        return arguments.RemoveAt(arguments.Length - 1);
    }

    private static bool IsHiddenMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || name.StartsWith("metadata.method:", StringComparison.Ordinal));

    private static bool LooksLikeInstanceReceiver(SemanticExpression expression)
    {
        if (IsHiddenMethodInfo(expression) || IsTypeInfo(expression))
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.Parameter { Type: TypeConstraint.Integer or TypeConstraint.Float } =>
                false,
            SemanticExpression.Parameter => true,
            SemanticExpression.Local { Type: TypeConstraint.Integer or TypeConstraint.Float } =>
                false,
            SemanticExpression.Local => true,
            SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float } =>
                false,
            SemanticExpression.Field => true,
            SemanticExpression.NewObject => true,
            SemanticExpression.Call { Type: TypeConstraint.ManagedReference or TypeConstraint.Unknown } =>
                true,
            SemanticExpression.Unary { Operator: "as" or "cast", Type: TypeConstraint.ManagedReference } =>
                true,
            _ => false
        };
    }

    private static bool IsTypeInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.StartsWith("typeof:", StringComparison.Ordinal)
            || name.StartsWith("metadata.type:", StringComparison.Ordinal));
}
