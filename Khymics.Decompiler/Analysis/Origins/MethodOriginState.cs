using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 一次方法分析期间的来源事实与根的定性：同一份 SSA 只算一份——拆尾的方案（<see cref="StaticJoinPlanner"/>）和语义阶段先后各问一次，
/// 两者都是 SSA 与 metadata 事实的纯函数，谁先问都一样。重新提升之后是另一份 SSA，旧的弃掉。
///
/// 它归这一次分析所有：管线在分析开始时建一个，随请求（<see cref="Pipeline.MethodAnalysisRequest.Origins"/>）交给各阶段，分析结束、请求弃掉时
/// 它也就没人引用了。定性攥着会话的布局 / 调用 / usage 查询，所以不按 SSA 对象记进弱表：最后分析的那个方法的 SSA 被各处
/// 「上一个方法」的单格缓存（每线程一格）留着，弱表的值经键活着，会话释放之后它的整套事实都回收不了
/// （<c>SessionMemoryRetentionTests.ADisposedSessionsFactsCanBeCollected</c>）。
/// </summary>
public sealed class MethodOriginState
{
    private SsaMethod? _method;
    private OriginFacts? _facts;
    private OriginTypes? _types;

    /// <summary>这份 SSA 的事实与定性；<paramref name="types"/> 按事实造定性（没有布局查询时给空）。</summary>
    public (OriginFacts Facts, OriginTypes? Types) For(SsaMethod method, Func<OriginFacts, OriginTypes?> types)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(types);
        if (_facts is null || !ReferenceEquals(_method, method))
        {
            var facts = OriginFacts.Run(method);
            _types = types(facts);
            _facts = facts;
            _method = method;
        }

        return (_facts, _types);
    }
}
