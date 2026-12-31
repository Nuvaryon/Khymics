namespace Khymics.Decompiler.Semantics;

/// <summary>Unity 向量常量（<c>Vector3.zero</c>、<c>Vector3.up</c> …）的分量值。UnityCsReference 2020–6000 一致；访问名与背后的 static readonly 字段（<c>zeroVector</c>）都认。</summary>
public static class KnownVectorConstants
{
    public static double? Component(string type, string constant, string component)
    {
        if (type is not ("Vector2" or "Vector3" or "Vector4"))
        {
            return null;
        }

        var name = constant.EndsWith("Vector", StringComparison.Ordinal) ? constant[..^"Vector".Length] : constant;
        return (name, component) switch
        {
            ("zero", _) => 0,
            ("one", _) => 1,
            ("up", "y") or ("right", "x") or ("forward", "z") => 1,
            ("down", "y") or ("left", "x") or ("back", "z") => -1,
            ("up" or "down" or "left" or "right" or "forward" or "back", _) => 0,
            _ => null
        };
    }
}
