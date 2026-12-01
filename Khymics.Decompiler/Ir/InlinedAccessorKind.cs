namespace Khymics.Decompiler.Ir;

/// <summary>调用节点是否是内联访问器折回来的（见 <see cref="SemanticExpression.Call.InlinedAccessor"/>）。</summary>
public enum InlinedAccessorKind
{
    None,

    /// <summary>二进制里是一次实例字段读。</summary>
    Getter,

    /// <summary>二进制里是一次实例字段写。</summary>
    Setter
}
