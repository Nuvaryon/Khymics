using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>metadata 里某个类型自己声明了哪些运算符方法（静态、返回宿主类型）。</summary>
public interface IOperatorDeclarationLookup
{
    /// <summary>
    /// <paramref name="owner"/> 上声明了名为 <paramref name="name"/> 的静态方法，返回宿主类型本身，形参依次是 <paramref name="operands"/>：
    /// <see langword="null"/> 表示宿主类型，否则是那个宽度的浮点。
    /// </summary>
    bool DeclaresOperator(TypeKey owner, string name, IReadOnlyList<TypeConstraint.Float?> operands);
}

/// <summary>
/// metadata 里某个类型自己声明了某个方法（按名字、静态与否、各形参类型）。按机器码写回的 API（取整、Euler、Distance……）有几种等价写法，
/// 要写本游戏 metadata 里有的那一种：裁剪过的游戏里没有的方法源码也没调过它（链接器只留被 IL 引用的），写它在按游戏自己的程序集编译时也不存在。
/// </summary>
public interface IMethodDeclarationLookup
{
    /// <summary>
    /// <paramref name="owner"/> 上声明了名为 <paramref name="name"/> 的方法，静态与否是 <paramref name="isStatic"/>，形参依次是 <paramref name="parameters"/>：
    /// 浮点、整数按宽度比，值类型按命名空间和名字比，<see langword="null"/> 表示宿主类型本身。
    /// </summary>
    bool DeclaresMethod(TypeKey owner, string name, bool isStatic, IReadOnlyList<TypeConstraint?> parameters);
}
