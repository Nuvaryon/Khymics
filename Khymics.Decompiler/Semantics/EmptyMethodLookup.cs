using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 「这个方法的函数体只有一条 <c>ret</c>」的 ISA 事实。
///
/// 结构体枚举器（<c>List&lt;T&gt;.Enumerator</c>、<c>Dictionary.Enumerator</c> …）的 <c>Dispose()</c> 常常是空方法：
/// clang 把对它的 <c>bl</c> 整条丢掉（降层时 <c>empty-ret</c>），于是 C# 编译器为 <c>foreach</c> 生成的
/// <c>finally { en.Dispose(); }</c> 在机器码里没有任何痕迹，<c>foreach</c> 的还原就缺了一块证据。
/// 缺失的这一块可以由元数据 + 机器码补上：枚举器类型上的无参实例方法 <c>Dispose</c>，入口第一条指令就是 <c>ret</c>。
/// </summary>
public interface IEmptyMethodLookup
{
    /// <summary>
    /// <paramref name="owner"/> 上名为 <paramref name="name"/> 的无参实例方法是否是空方法。
    /// 找不到、有重载、入口地址未知、读不到指令，都返回 false——只有被证明为空才放行。
    /// </summary>
    bool IsEmptyInstanceMethod(TypeKey owner, string name);
}
