using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 帧模型（<see cref="FrameContents"/>）配上语义层此刻已解出的调用：机器层解不出目标的调用（接口 / 虚分派的 blr、经 RGCTX 取方法指针的调用）
/// 在语义层解出之后，它的返回类型和形参类型就是事实（<see cref="OriginTypes.FrameWith"/>）。各处消费者（读回落地、结果缓冲提升、死写判定）
/// 都问同一份，按语义方法的实例缓存；缓存归当前方法的环境所有（<see cref="OriginScope.FramesOf"/>），离开环境即清。
/// </summary>
internal static class OriginSemanticFrame
{
    /// <summary>
    /// 语义层的调用结点按调用指令索引：结点的证据里正好一条调用指令的才认；同一条指令对上几个结点时取第一个
    /// （同一次调用的几份写法，签名相同）。
    /// </summary>
    public static Dictionary<SsaOperation, SemanticExpression.Call> Calls(OriginFacts facts, SemanticMethod method)
    {
        var calls = new Dictionary<SsaOperation, SemanticExpression.Call>(ReferenceEqualityComparer.Instance);
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Call call)
            {
                foreach (var operation in facts.CallsIn(call.Evidence))
                {
                    calls.TryAdd(operation, call);
                }
            }
        }

        // 拆尾拷贝（TailUnmerging）产生的同源机器调用可能已被派发折叠从语义层摘掉，但仍在机器 SSA 中存在：
        // 若同一原始指令地址在语义层只对应同一个方法签名，把该调用信息同步补给已折叠的拷贝，使帧模型各路径一致。
        var byOriginal = new Dictionary<ulong, SemanticExpression.Call?>();
        foreach (var (operation, call) in calls)
        {
            if (OriginFacts.CallAddress(operation) is not { } address)
            {
                continue;
            }

            var physical = Disassembly.TailUnmerging.OriginalAddress(address);
            if (!byOriginal.TryGetValue(physical, out var seen))
            {
                byOriginal[physical] = call;
            }
            else if (seen is not null && seen.Method != call.Method)
            {
                byOriginal[physical] = null;
            }
        }

        foreach (var block in facts.Method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is MachineOpcode.Call
                    && !calls.ContainsKey(operation)
                    && OriginFacts.CallAddress(operation) is { } address
                    && byOriginal.TryGetValue(Disassembly.TailUnmerging.OriginalAddress(address), out var agreed)
                    && agreed is not null)
                {
                    calls[operation] = agreed;
                }
            }
        }

        return calls;
    }

    /// <summary>这个语义方法此刻的帧内容。不在这份事实的环境里问（没有地方记）就每次现算。</summary>
    public static FrameContents For(OriginFacts facts, OriginTypes types, SemanticMethod method)
    {
        var frames = OriginScope.FramesOf(facts);
        if (frames is not null && frames.TryGetValue(method, out var known))
        {
            return known;
        }

        var calls = Calls(facts, method);
        var frame = types.FrameWith(operation => calls.GetValueOrDefault(operation));
        frames?.AddOrUpdate(method, frame);
        return frame;
    }
}
