using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

public sealed record LateSecondReturnLaneFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 目标在降层时还没解出的调用（接口 / 虚分派的 <c>blr</c>）返回类型说不清，提升又只把 x0、v0 记成调用的结果寄存器：
/// 调用之后被读到的 x1 降成了「未绑定的 SSA live-in x1」。分派解出之后，那次调用若返回 9–16 字节的非 HFA 值类型
/// （AAPCS64 用 x0:x1 返回），x1 就是返回值的 [8,16)，换成 <c>load.register_lane(结果, 1)</c>，交给寄存器 lane 的整颗构造
/// 把两格收回整颗值。降层在那个未知值的原因后面记下是哪次调用的结果局部（前缀不变，ABI 占位的剪枝照旧认它）。
/// g3 ConversionEventsManager.Initialize：<c>Initialize(settings, firstAppLaunchDate)</c>（<c>DateTime?</c>），以前第二格是
/// <c>default(object)</c>，整颗写成 <c>insert.register_lane</c> 链。
/// 结果局部得只赋值一次、就是那次调用；返回类型不是两寄存器聚合的不动。最后一趟（<paramref name="final"/>）把没用上的记号去掉。
/// </summary>
public static class LateSecondReturnLaneFolding
{
    private const string Tag = " · 可能是调用 #";

    private const string Suffix = " 的第二格";

    /// <summary>记号的开头：原因里有它，这个未知值就是某次调用之后读到的 x1。</summary>
    internal const string MarkerStart = Tag;

    /// <summary>降层附在「未绑定的 SSA live-in x1」原因后面的记号：x1 被哪次调用的结果局部杀掉。</summary>
    public static string Marker(int resultLocal) =>
        Tag + resultLocal.ToString(CultureInfo.InvariantCulture) + Suffix;

    public static LateSecondReturnLaneFoldingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi, bool final = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigned = new Dictionary<int, List<(SemanticExpression.Local Target, SemanticExpression Value)>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assigned.TryGetValue(target.Id, out var values))
                {
                    assigned[target.Id] = values = [];
                }

                values.Add((target, value));
            }
        }

        // 接上第二格的那些结果局部：
        // 1) 单次赋值就是那次调用时，一并按调用的返回类型定型；
        // 2) 多次赋值（例如 φ 合并了快慢两路，慢路调用返回两寄存器 ValueTuple<bool, T>、紧跟的唯一后继块读 x1）：
        //    只要同一调用（CallResultRegisterBinding.SameCall 精确匹配指令地址）是该未知读处唯一到达的定义，
        //    照样把 x1 换成 `load.register_lane((T)target, 1)`，不强改别路上的局部类型。
        var singleTyped = new Dictionary<int, TypeConstraint.ManagedValue>();
        var boundUnknowns = new Dictionary<SemanticExpression.Unknown, (SemanticExpression.Local Target, TypeConstraint.ManagedValue Type)>(ReferenceEqualityComparer.Instance);
        if (abi is not null)
        {
            var predecessors = BuildPredecessors(method);
            var blocksById = method.Blocks.ToDictionary(block => block.Id);
            foreach (var block in method.Blocks)
            {
                for (var statementIndex = 0; statementIndex < block.Statements.Length; statementIndex++)
                {
                    foreach (var expression in SemanticExpressionWalk.All(block.Statements[statementIndex]))
                    {
                        if (expression is not SemanticExpression.Unknown unknown
                            || ResultOf(unknown.Reason) is not var (id, _)
                            || !assigned.TryGetValue(id, out var values))
                        {
                            continue;
                        }

                        if (values is [(var singleTarget, SemanticExpression.Call { Type: TypeConstraint.ManagedValue singleManaged } singleProducer)]
                            && CallResultRegisterBinding.SameCall(unknown, singleProducer)
                            && ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(singleManaged)))
                        {
                            singleTyped[id] = singleManaged;
                            boundUnknowns[unknown] = (singleTarget, singleManaged);
                            continue;
                        }

                        if (values.Count > 1
                            && FindReachingTwoRegisterCall(block, statementIndex, id, unknown, blocksById, predecessors, abi)
                                is var (multiTarget, multiManaged))
                        {
                            boundUnknowns[unknown] = (multiTarget, multiManaged);
                        }
                    }
                }
            }
        }

        var folded = 0;
        var changed = false;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedValue } local && singleTyped.TryGetValue(local.Id, out var localType))
            {
                changed = true;
                return local with { Type = localType };
            }

            if (expression is not SemanticExpression.Unknown unknown || ResultOf(unknown.Reason) is not var (_, start))
            {
                return expression;
            }

            if (boundUnknowns.TryGetValue(unknown, out var binding))
            {
                folded++;
                changed = true;
                return RegisterLanes.LoadLane(binding.Target with { Type = binding.Type }, 1, unknown.Evidence);
            }

            if (!final)
            {
                return expression;
            }

            changed = true;
            return unknown with { Reason = unknown.Reason[..start] };
        });
        return new LateSecondReturnLaneFoldingResult(changed ? result : method, folded);
    }

    private static Dictionary<int, List<int>> BuildPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                if (!list.Contains(block.Id))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors;
    }

    /// <summary>沿当前块及唯一前驱链往回找 <paramref name="id"/> 最近的定义：正好是那次两寄存器返回调用即命中。</summary>
    private static (SemanticExpression.Local Target, TypeConstraint.ManagedValue Type)? FindReachingTwoRegisterCall(
        SemanticBlock block,
        int beforeStatementIndex,
        int id,
        SemanticExpression.Unknown unknown,
        IReadOnlyDictionary<int, SemanticBlock> blocksById,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IAbiLayoutClassifier abi)
    {
        var current = block;
        var limit = beforeStatementIndex;
        var visited = new HashSet<int>();
        while (visited.Add(current.Id))
        {
            for (var index = limit - 1; index >= 0; index--)
            {
                if (current.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && target.Id == id)
                {
                    return value is SemanticExpression.Call { Type: TypeConstraint.ManagedValue managed } producer
                        && CallResultRegisterBinding.SameCall(unknown, producer)
                        && ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(managed))
                        ? (target, managed)
                        : null;
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var preds)
                || preds is not [var singlePred]
                || !blocksById.TryGetValue(singlePred, out var parent))
            {
                return null;
            }

            current = parent;
            limit = parent.Statements.Length;
        }

        return null;
    }

    private static (int Id, int Start)? ResultOf(string reason)
    {
        var start = reason.IndexOf(Tag, StringComparison.Ordinal);
        if (start < 0 || !reason.EndsWith(Suffix, StringComparison.Ordinal))
        {
            return null;
        }

        var digits = reason[(start + Tag.Length)..^Suffix.Length];
        return int.TryParse(digits, NumberStyles.None, CultureInfo.InvariantCulture, out var id) ? (id, start) : null;
    }
}
