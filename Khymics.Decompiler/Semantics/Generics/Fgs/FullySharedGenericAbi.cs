using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// Unity 2021.2 起完整泛型共享（full generic sharing）的本机调用约定。
///
/// libil2cpp 把开放的 <c>T</c> 写成 <c>Il2CppFullySharedGenericAny</c>（<c>void*</c>，
/// 见 2021–6000 的 <c>il2cpp-object-internals.h</c>）。体积未知，不能按 AAPCS64
/// 把返回值放进 <c>x0</c> / <c>x8</c> sret。codegen 把 C++ 函数改成 <c>void</c>，
/// 并在用户实参之后、<c>const MethodInfo* method</c> 之前插入
/// <c>Il2CppFullySharedGenericAny* il2cppRetVal</c>。
///
/// 2020 没有 <c>__Il2CppFullySharedGenericType</c> 这份实例化，仍按具体 T / object
/// 共享走寄存器返回，不能套这条。
/// </summary>
public static class FullySharedGenericAbi
{
    public const string AnyTypeName = "__Il2CppFullySharedGenericType";
    public const string StructTypeName = "__Il2CppFullySharedGenericStructType";
    public const string SharedObjectTypeName = "__Il2CppSharedObjectType";
    public const string AnyTypedefName = "Il2CppFullySharedGenericAny";
    public const string StructTypedefName = "Il2CppFullySharedGenericStruct";

    public static bool ReturnsByHiddenBuffer(MethodKey method, TypeConstraint returnType) =>
        IsOpenSharedReturn(returnType) && IsFullySharedGenericMethod(method);

    public static bool ReturnsByHiddenBuffer(MethodKey method, TypeConstraint returnType, TargetAbiDescriptor? abi) =>
        IsOpenSharedReturn(returnType, abi) && IsFullySharedGenericMethod(method);

    internal static bool IsOpenSharedReturn(TypeConstraint type, TargetAbiDescriptor? abi) =>
        (abi is null || abi.PointerSize > 0) && IsOpenSharedReturn(type);

    public static bool IsFullySharedGeneric(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return method.IsFullySharedGeneric
            || IsFullySharedGenericMethod(method.Method)
            || HasOpenTypeParameters(method);
    }

    private static bool HasOpenTypeParameters(SemanticMethod method)
    {
        if (method.Method.GenericArity > 0 && method.Method.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (ContainsOpenTypeParameter(method.Method.DeclaringType))
        {
            return true;
        }

        foreach (var arg in method.Method.Arguments)
        {
            if (ContainsOpenTypeParameter(arg))
            {
                return true;
            }
        }

        if (ConstraintContainsOpenTypeParameter(method.ReturnType))
        {
            return true;
        }

        foreach (var param in method.Parameters)
        {
            if (ConstraintContainsOpenTypeParameter(param.Type))
            {
                return true;
            }
        }

        return false;
    }

    private static bool ConstraintContainsOpenTypeParameter(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } rt } => ContainsOpenTypeParameter(rt),
            TypeConstraint.ManagedValue { Type: var vt } => ContainsOpenTypeParameter(vt),
            TypeConstraint.ManagedByRef { Type: { } bt } => ContainsOpenTypeParameter(bt),
            _ => false
        };

    private static bool ContainsOpenTypeParameter(TypeKey key)
    {
        if (IsTypeParameter(key) || FactDbSemanticAdapters.IsBareTypeParameter(key))
        {
            return true;
        }

        if (key.Arguments.IsDefaultOrEmpty && key.Name.Contains('`', StringComparison.Ordinal))
        {
            return true;
        }

        foreach (var arg in key.Arguments)
        {
            if (ContainsOpenTypeParameter(arg))
            {
                return true;
            }
        }

        return false;
    }

    public static bool IsFullySharedGenericMethod(MethodKey method)
    {
        if (ContainsMarker(method.Name) || IsFullySharedGenericType(method.DeclaringType))
        {
            return true;
        }

        foreach (var argument in method.Arguments)
        {
            if (IsFullySharedGenericType(argument))
            {
                return true;
            }
        }

        return false;
    }

    public static bool IsFullySharedGenericType(TypeKey type)
    {
        if (ContainsMarker(type.Name) || ContainsMarker(type.Namespace))
        {
            return true;
        }

        foreach (var argument in type.Arguments)
        {
            if (IsFullySharedGenericType(argument))
            {
                return true;
            }
        }

        return false;
    }

    public static bool ContainsMarker(string? text)
    {
        if (string.IsNullOrEmpty(text))
        {
            return false;
        }

        return text.Contains(AnyTypeName, StringComparison.Ordinal)
            || text.Contains(StructTypeName, StringComparison.Ordinal)
            || text.Contains(AnyTypedefName, StringComparison.Ordinal)
            || text.Contains(StructTypedefName, StringComparison.Ordinal);
    }

    /// <summary>返回类型的体积随共享的 T 变（T 本身、占位类型，或按值带着它们的值类型）：完全共享的方法体里这样的返回值走隐藏缓冲。
    /// 注：按引用返回（<c>ref T</c> / <see cref="TypeConstraint.ManagedByRef"/>）在 ABI 上恒为 8 字节托管指针，
    /// 泛型类实例（<c>Dictionary&lt;TKey, TValue&gt;</c> / <c>List&lt;T&gt;</c>）与数组（<c>T[]</c>）同样恒为 8 字节堆对象指针，
    /// 永远走 <c>x0</c> 返回，绝不走 <c>il2cppRetVal</c>。</summary>
    internal static bool IsOpenSharedReturn(TypeConstraint type) =>
        IsOpenSharedReturn(type, lookup: null, context: null);

    internal static bool IsOpenSharedReturn(TypeConstraint type, IInstanceFieldLookup? lookup, TypeKey? context = null) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } =>
            IsTypeParameter(key)
            || (!Ir.ManagedArrayType.IsArray(key)
                && (ContainsMarker(key.Name) || ContainsMarker(key.Namespace))),
        TypeConstraint.ManagedValue { Type: { } key } =>
            IsTypeParameter(key) || LayoutVariesWithShared(key, lookup, context),
        TypeConstraint.ManagedByRef => false,
        _ => false
    };

    /// <summary>
    /// 值类型的布局随共享的 T 变：T 本身（或占位类型），或者某个类型实参在值的位置上随 T 变。
    /// 数组是引用（<c>UniTask&lt;T[]&gt;</c>），<c>Span&lt;T&gt;</c>/<c>ReadOnlySpan&lt;T&gt;</c>/<c>Memory&lt;T&gt;</c>/<c>ArraySegment&lt;T&gt;</c>/<c>NativeArray&lt;T&gt;</c>
    /// 内部只存托管/原生指针、数组引用与长度，布局与 T 无关：它们照常按 AAPCS64 传参/返回，绝不走 il2cppRetVal。
    /// </summary>
    public static bool LayoutVariesWithShared(TypeKey key) =>
        !Ir.ManagedArrayType.IsArray(key)
        && !IsFixedLayoutGenericStruct(key)
        && (IsTypeParameter(key)
            || ContainsMarker(key.Name)
            || ContainsMarker(key.Namespace)
            || key.Arguments.Any(LayoutVariesWithShared));

    /// <summary>
    /// 优先按 metadata 实例字段图判定值类型布局是否随开放/完全共享泛型参数变化（涵盖用户自定义固定布局泛型结构体与带引用约束的类型形参），
    /// 无 metadata 视图时回退至静态启发式 <see cref="LayoutVariesWithShared(TypeKey)"/>。
    /// </summary>
    public static bool LayoutVariesWithShared(TypeKey key, IInstanceFieldLookup? lookup, TypeKey? context = null) =>
        lookup?.LayoutVariesWithGenericParameter(key, context) ?? LayoutVariesWithShared(key);

    internal static bool IsFixedLayoutGenericStruct(TypeKey key) =>
        (key.Namespace == "System"
            && key.Name is "Span`1" or "ReadOnlySpan`1" or "Memory`1" or "ReadOnlyMemory`1" or "ArraySegment`1" or "ByReference`1")
        || (key.Namespace == "System.Runtime.CompilerServices" && key.Name == "ByReference`1")
        || (key.Namespace == "Unity.Collections"
            && key.Name is "NativeArray`1" or "NativeSlice`1" or "NativeList`1");

    private static bool IsTypeParameter(TypeKey type) =>
        SharedGenericUseFolding.IsTypeParameter(type);

    /// <summary>
    /// 方法体按运行期事实特化时，隐藏的返回缓冲换成了私有帧槽、返回前按标准约定装进了返回寄存器
    /// （<see cref="Disassembly.InstructionSubstitution.PrivateReturnBuffer"/>，入口块里那条运算带着 <c>return-buffer</c> 属性）：
    /// 这份方法体对后面各层就是一个按标准约定返回的方法，签名模型里不再有返回缓冲。别的方法原样。
    /// </summary>
    public static SemanticMethodModel WithPrivateReturnBuffer(Ir.SsaMethod method, SemanticMethodModel model)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(model);
        return model.ReturnsThroughSharedBuffer
            && method.Blocks.TryGetValue(method.EntryBlock, out var entry)
            && entry.Operations.Any(operation => operation.Attributes is { } attributes && attributes.ContainsKey("return-buffer"))
                ? model with { SharedGenericReturnValue = null, SharedGenericReturnStackOffset = null }
                : model;
    }
}
