using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.Analyst;

/// <summary>
/// 一个字段的内存位置：<see cref="Offset"/> 是机器码访存时相对起点的位移——引用类型从对象指针算（含对象头），
/// 值类型从未装箱的值起点算，静态字段从类的 static_fields 块起算。
/// </summary>
public sealed record AnalystField(FieldKey Key, long Offset, int Width, TypeConstraint Type, bool IsStatic);

/// <summary>
/// 给本地模型出题、把模型答案绑回 IR 用的元数据目录。全部来自 global-metadata 与画像量出的布局。
/// </summary>
public interface IAnalystCatalog
{
    /// <summary>按源码写法的类型名（全名、短名、外层.内层）找类型定义。不唯一时全部返回。</summary>
    IReadOnlyList<TypeKey> FindTypes(string name, TypeKey context);

    /// <summary>类型及其基类上的实例字段，按位移排序。量不到返回空表。</summary>
    IReadOnlyList<AnalystField> InstanceFields(TypeKey owner, TypeKey context);

    /// <summary>类型自己的静态字段（不含基类的），按位移排序。</summary>
    IReadOnlyList<AnalystField> StaticFields(TypeKey owner, TypeKey context);

    /// <summary>直接基类；没有或量不到时为空。</summary>
    TypeKey? BaseType(TypeKey owner, TypeKey context);

    /// <summary>值类型时为真；量不到为空。</summary>
    bool? IsValueType(TypeKey owner, TypeKey context);

    /// <summary>未装箱体积（值类型）或装箱对象体积（引用类型）。</summary>
    int? InstanceSize(TypeKey owner, TypeKey context);

    /// <summary>类型自己声明的同名方法（不含基类）。</summary>
    IReadOnlyList<DispatchMethodInfo> Methods(TypeKey owner, string name, TypeKey context);

    /// <summary>类型自己声明的全部方法名（去重），出题时列给模型。</summary>
    IReadOnlyList<string> MethodNames(TypeKey owner, TypeKey context);
}
