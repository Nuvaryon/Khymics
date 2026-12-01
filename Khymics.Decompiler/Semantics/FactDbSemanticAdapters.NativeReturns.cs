using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 没有方法定义的原生函数（il2cpp 给跨编译单元内联准备的 <c>_inline</c> 小方法在调用方单元里的本地副本）按调用点读的结果寄存器提升：
/// 提升期间给它的入口地址记一个返回类型，<see cref="DescribeMethod"/> 查不到定义时用它，<c>ret</c> 才按那个类型的 ABI 寄存器取值。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private readonly Dictionary<ulong, TypeConstraint> _nativeReturns = [];
    private readonly Dictionary<ulong, int> _nativeReturnFloatLanes = [];

    /// <summary>在返回的作用域里，入口 <paramref name="address"/> 的返回类型按 <paramref name="returnType"/> 算；为空时什么也不记。支持重入时按栈恢复旧值。</summary>
    internal IDisposable ReturningNative(ulong address, TypeConstraint? returnType)
    {
        if (returnType is null)
        {
            return NativeReturnScope.Empty;
        }

        var hadPrevious = _nativeReturns.TryGetValue(address, out var previous);
        _nativeReturns[address] = returnType;
        return new NativeReturnScope(() =>
        {
            if (hadPrevious && previous is not null)
            {
                _nativeReturns[address] = previous;
            }
            else
            {
                _nativeReturns.Remove(address);
            }
        });
    }

    /// <summary>
    /// 在返回的作用域里，入口 <paramref name="address"/> 按 <paramref name="laneCount"/> 条浮点返回值寄存器（<c>v0..v(k-1)</c>）提升：
    /// 用于编译器描出去的多浮点返回纯数学叶子函数（例如 4-float Hamilton 积），<c>ret</c> 降成 <c>abi.return_lanes(v0, …, v(k-1))</c>。
    /// </summary>
    internal IDisposable ReturningNativeFloatLanes(ulong address, int laneCount)
    {
        if (laneCount is < 2 or > 4)
        {
            return NativeReturnScope.Empty;
        }

        var hadPrevious = _nativeReturnFloatLanes.TryGetValue(address, out var previous);
        _nativeReturnFloatLanes[address] = laneCount;
        return new NativeReturnScope(() =>
        {
            if (hadPrevious)
            {
                _nativeReturnFloatLanes[address] = previous;
            }
            else
            {
                _nativeReturnFloatLanes.Remove(address);
            }
        });
    }

    private TypeConstraint? NativeReturn(ulong? address) =>
        address is { } entry && _nativeReturns.TryGetValue(entry, out var type) ? type : null;

    internal int? NativeReturnFloatLanes(ulong? address) =>
        address is { } entry && _nativeReturnFloatLanes.TryGetValue(entry, out var count) ? count : null;

    private sealed class NativeReturnScope(Action? leave) : IDisposable
    {
        public static readonly NativeReturnScope Empty = new(null);

        public void Dispose() => leave?.Invoke();
    }
}
