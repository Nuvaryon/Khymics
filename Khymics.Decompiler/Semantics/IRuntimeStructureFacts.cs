using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Semantics;

/// <summary>运行时一格里装的是哪种运行时对象。</summary>
public enum RuntimeObjectKind
{
    /// <summary><c>Il2CppClass*</c>：TypeInfo 槽、RGCTX CLASS 项、il2cpp_defaults 的 *_class。</summary>
    Klass,

    /// <summary><c>Il2CppType*</c>：Type 槽、RGCTX TYPE 项。<c>typeof(T)</c> / <c>ldtoken</c> 的句柄。</summary>
    TypeHandle,

    /// <summary><c>MethodInfo*</c>：MethodDef / MethodRef / GenericMethod 槽、RGCTX METHOD 项。</summary>
    Method,

    /// <summary><c>FieldInfo*</c>。</summary>
    Field,

    /// <summary>字符串字面量对象。</summary>
    String
}

/// <summary>一格运行时对象：种类与它说的是哪个类型 / 方法 / 字段（沿用 metadata usage 的绑定）。</summary>
public sealed record RuntimeObject(RuntimeObjectKind Kind, MetadataUsageBinding Binding);

/// <summary>
/// 推断「这颗值是哪个运行时结构」要用的全部事实。全部来自 ELF 重定位、global-metadata、
/// 画像量出的结构布局与 CodeGenModule 的 RGCTX 表——都是 il2cpp 的不变量，不认代码形状。
/// </summary>
public interface IRuntimeStructureFacts
{
    Il2CppRuntimeLayout? RuntimeLayout { get; }

    /// <summary><c>il2cpp_defaults</c> 表的地址（见 <see cref="Binary.Il2CppDefaultsLocator"/>）。</summary>
    ulong? DefaultsAddress { get; }

    /// <summary>重定位槽（GOT 等）里装填的目标地址。</summary>
    bool TryRelocationTarget(ulong slot, out ulong target);

    /// <summary>metadata usage 槽本身（不经 GOT）在运行时装着的对象。</summary>
    RuntimeObject? UsageSlot(ulong slot);

    /// <summary>类的 <c>rgctx_data[index]</c>。<paramref name="owner"/> 是泛型定义（或其实例）。</summary>
    RuntimeObject? ClassRgctxEntry(TypeKey owner, int index);

    /// <summary>
    /// 正在分析的方法所在的类按定义视图写出来的键：键上的类型实参全是共享占位（方法体取自共享实例）时，换成定义自己的类型形参
    /// （按位置命名的 <c>T</c> / <c>T1</c>…，和 <see cref="ClassRgctxEntry"/> 膨胀表项用的是同一套）。不是这种情形为 null。
    /// </summary>
    TypeKey? OwnClassView(TypeKey declaring) => null;

    /// <summary>泛型方法的 <c>MethodInfo.rgctx_data[index]</c>。</summary>
    RuntimeObject? MethodRgctxEntry(MethodKey owner, int index);

    /// <summary>
    /// <c>static_fields(owner) + offset</c> 上的静态字段。<paramref name="owner"/> 是泛型实例时，
    /// 字段键带上实例化后的声明类型，字段类型里的类型形参按实参代换。
    /// </summary>
    InstanceFieldBinding? StaticFieldAt(TypeKey owner, long offset, TypeKey context);

    /// <summary>
    /// <paramref name="callSite"/> 处的 <c>bl</c> 调用的函数把入口 <c>x0</c> 原样返回（由被调方机器码证明，
    /// 见 <see cref="Binary.FirstArgumentReturn"/>）。
    /// </summary>
    bool CallReturnsFirstArgument(ulong callSite);

    /// <summary>
    /// 镜像里 <paramref name="address"/> 处的只读 C 字符串是某个方法的 icall 名字（<see cref="InternalCallNames"/>）时，那个方法。
    /// </summary>
    DispatchMethodInfo? InternalCallNamedAt(ulong address) => null;
}
