using System.Collections;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 不是严格 SSA：寄存器合并之后，同一个局部编号在不同位置可能是不同的值（callee-saved 寄存器里
/// 先放一个地址、catch 块里再放异常对象）。"只写一次"推不出"定义支配所有使用"。
///
/// 这里做一次前向数据流：每个块入口"可能还没被定义"的局部集合（入口块全体；经正常边减去前驱里定义过的；
/// 经异常边不减——异常可能在定义之前发生）。一次使用若所在块入口可能未定义、且块内在它之前也没有定义，
/// 就是没被覆盖。凡有一次使用没被覆盖的局部，不能拿它的定义当它的值 / 类型。
/// 从未被赋值的局部（入参 / live-in）不在此列：它们的值就是入口值。
/// </summary>
internal static class DefinitionCoverage
{
    public static HashSet<int> Uncovered(SemanticMethod method)
    {
        // 定理：某局部 L 只有在「某块中存在位于 L 首次定义之前的读（上暴露读）」时，才可能落入 Uncovered。
        // 全在单块内先定后读的局部（巨型初始化方法里占 99%）不可能未覆盖，不必进入跨块位集数据流。
        var allDefined = new HashSet<int>();
        var exposedReads = new HashSet<int>();
        var blockDefs = new Dictionary<int, List<int>>(method.Blocks.Count);
        var blockExposed = new Dictionary<int, List<int>>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var definedHere = new HashSet<int>();
            List<int>? exposedHere = null;
            foreach (var statement in block.Statements)
            {
                foreach (var root in Uses(statement))
                {
                    foreach (var local in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                    {
                        if (!definedHere.Contains(local.Id))
                        {
                            exposedReads.Add(local.Id);
                            (exposedHere ??= []).Add(local.Id);
                        }
                    }
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    allDefined.Add(target.Id);
                    definedHere.Add(target.Id);
                }
            }

            if (definedHere.Count > 0)
            {
                blockDefs[block.Id] = [.. definedHere];
            }

            if (exposedHere is not null)
            {
                blockExposed[block.Id] = exposedHere;
            }
        }

        var defined = new Dictionary<int, int>();
        var indexToLocal = new List<int>();
        foreach (var id in exposedReads)
        {
            if (allDefined.Contains(id))
            {
                defined[id] = indexToLocal.Count;
                indexToLocal.Add(id);
            }
        }

        var result = new HashSet<int>();
        if (defined.Count == 0 || method.Blocks.Count == 0)
        {
            return result;
        }

        var words = (defined.Count + 63) / 64;
        var lastMask = (defined.Count & 63) == 0 ? ~0UL : (1UL << (defined.Count & 63)) - 1UL;
        var blockCount = method.Blocks.Count;
        var ordinalById = new Dictionary<int, int>(blockCount);
        for (var i = 0; i < blockCount; i++)
        {
            ordinalById[method.Blocks[i].Id] = i;
        }

        // 每块定义掩码（按 ~defsIn 存，转出时直接 outgoing = maybeUndefined & notDefsIn）
        var notDefsIn = new ulong[blockCount][];
        for (var i = 0; i < blockCount; i++)
        {
            var mask = new ulong[words];
            Array.Fill(mask, ~0UL);
            mask[words - 1] &= lastMask;
            if (blockDefs.TryGetValue(method.Blocks[i].Id, out var defs))
            {
                foreach (var id in defs)
                {
                    if (defined.TryGetValue(id, out var bit))
                    {
                        mask[bit >> 6] &= ~(1UL << (bit & 63));
                    }
                }
            }

            notDefsIn[i] = mask;
        }

        // 通过统一 SemanticCfg 构造每个块的常规后继与异常后继（精确纳入 CurrentJumpTables 跳转表边）；
        // 若存在未能由跳转表解析的间接分支，保守连向所有非入口块（避免遗漏同时有 fallthrough / goto case 前驱的 switch case）。
        var cfg = SemanticCfg.Build(method);
        var normalSuccs = new int[blockCount][];
        var excSuccs = new int[blockCount][];
        var entryOrd = ordinalById.GetValueOrDefault(method.EntryBlockId, -1);
        int[]? allNonEntry = null;
        for (var i = 0; i < blockCount; i++)
        {
            var block = method.Blocks[i];
            if (cfg.HasUnresolvedIndirectBranch && block.Statements.Any(s => s is SemanticStatement.IndirectBranch))
            {
                allNonEntry ??= Enumerable.Range(0, blockCount).Where(ord => ord != entryOrd).ToArray();
                normalSuccs[i] = allNonEntry;
            }
            else
            {
                var succs = cfg.SuccessorsOf(block.Id, includeExceptions: false);
                if (succs.IsDefaultOrEmpty)
                {
                    normalSuccs[i] = [];
                }
                else
                {
                    var list = new List<int>(succs.Length);
                    foreach (var target in succs)
                    {
                        if (ordinalById.TryGetValue(target, out var ord))
                        {
                            list.Add(ord);
                        }
                    }

                    normalSuccs[i] = [.. list];
                }
            }

            if (block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                excSuccs[i] = [];
            }
            else
            {
                var list = new List<int>(block.ExceptionSuccessors.Length);
                foreach (var target in block.ExceptionSuccessors)
                {
                    if (ordinalById.TryGetValue(target, out var et))
                    {
                        list.Add(et);
                    }
                }

                excSuccs[i] = [.. list];
            }
        }

        var maybeUndefined = new ulong[blockCount][];
        for (var i = 0; i < blockCount; i++)
        {
            maybeUndefined[i] = new ulong[words];
        }

        // 逆后序（RPO）入队：无环图单趟收敛，避免按块号乱序导致的 O(B²) 级联重算。
        var work = new Queue<int>(blockCount);
        var queued = new bool[blockCount];
        if (ordinalById.TryGetValue(method.EntryBlockId, out var entryIndex))
        {
            Array.Fill(maybeUndefined[entryIndex], ~0UL);
            maybeUndefined[entryIndex][words - 1] &= lastMask;
            work.Enqueue(entryIndex);
            queued[entryIndex] = true;
        }

        var outgoing = new ulong[words];
        while (work.Count > 0)
        {
            var i = work.Dequeue();
            queued[i] = false;
            var current = maybeUndefined[i];
            var nSucc = normalSuccs[i];
            if (nSucc.Length > 0)
            {
                var mask = notDefsIn[i];
                for (var w = 0; w < words; w++)
                {
                    outgoing[w] = current[w] & mask[w];
                }

                foreach (var target in nSucc)
                {
                    var incoming = maybeUndefined[target];
                    var grew = false;
                    for (var w = 0; w < words; w++)
                    {
                        var next = incoming[w] | outgoing[w];
                        if (next != incoming[w])
                        {
                            incoming[w] = next;
                            grew = true;
                        }
                    }

                    if (grew && !queued[target])
                    {
                        queued[target] = true;
                        work.Enqueue(target);
                    }
                }
            }

            var eSucc = excSuccs[i];
            if (eSucc.Length > 0)
            {
                foreach (var target in eSucc)
                {
                    var incoming = maybeUndefined[target];
                    var grew = false;
                    for (var w = 0; w < words; w++)
                    {
                        var next = incoming[w] | current[w];
                        if (next != incoming[w])
                        {
                            incoming[w] = next;
                            grew = true;
                        }
                    }

                    if (grew && !queued[target])
                    {
                        queued[target] = true;
                        work.Enqueue(target);
                    }
                }
            }
        }

        // 仅检查每块的上暴露读：若对应位在块入口 maybeUndefined 为 1，则该局部未覆盖。
        for (var i = 0; i < blockCount; i++)
        {
            if (!blockExposed.TryGetValue(method.Blocks[i].Id, out var exposed))
            {
                continue;
            }

            var state = maybeUndefined[i];
            foreach (var id in exposed)
            {
                if (defined.TryGetValue(id, out var bit) && (state[bit >> 6] & (1UL << (bit & 63))) != 0)
                {
                    result.Add(id);
                }
            }
        }

        return result;
    }

    /// <summary>语句里读到的表达式：赋值的目标是局部时只看右边。</summary>
    private static IEnumerable<SemanticExpression> Uses(SemanticStatement statement) => statement switch
    {
        SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => [value],
        _ => SemanticExpressionWalk.Roots(statement)
    };

    private static IEnumerable<(int Target, bool Exceptional)> Successors(SemanticBlock block)
    {
        switch (block.Statements.LastOrDefault())
        {
            case SemanticStatement.Branch branch:
                yield return (branch.TargetBlock, false);
                break;
            case SemanticStatement.ConditionalBranch conditional:
                yield return (conditional.TrueBlock, false);
                yield return (conditional.FalseBlock, false);
                break;
        }

        foreach (var target in block.ExceptionSuccessors)
        {
            yield return (target, true);
        }
    }

    private static bool SameBits(BitArray left, BitArray right)
    {
        for (var index = 0; index < left.Length; index++)
        {
            if (left[index] != right[index])
            {
                return false;
            }
        }

        return true;
    }
}
