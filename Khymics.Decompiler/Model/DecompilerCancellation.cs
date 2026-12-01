namespace Khymics.Decompiler;

/// <summary>
/// 随当前方法分析异步流传播的协作取消作用域（<see cref="AsyncLocal{T}"/> 隔离，多线程完全独立）。
/// 让深层分析、语义折叠、结构化与发射热循环无需层层透传参数即可及时响应 <c>--method-budget</c> 取消，
/// 彻底杜绝单方法超时后工作线程继续空转。
/// </summary>
public static class DecompilerCancellation
{
    private static readonly AsyncLocal<CancellationToken> s_current = new();

    public static CancellationToken Current => s_current.Value;

    public static void ThrowIfCancellationRequested() => s_current.Value.ThrowIfCancellationRequested();

    public static Scope Enter(CancellationToken token)
    {
        var previous = s_current.Value;
        s_current.Value = token;
        return new Scope(previous);
    }

    public readonly struct Scope(CancellationToken previous) : IDisposable
    {
        public void Dispose() => s_current.Value = previous;
    }
}
