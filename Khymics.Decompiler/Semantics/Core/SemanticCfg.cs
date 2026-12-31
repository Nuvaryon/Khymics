using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 的统一控制流图：唯一真源地整合普通分支边（<see cref="SemanticStatement.Branch"/> /
/// <see cref="SemanticStatement.ConditionalBranch"/>）、switch 跳转表目标（<see cref="SemanticReachability.CurrentRegistry"/> /
/// <see cref="SemanticStatement.IndirectBranch"/>）以及异常边（<see cref="SemanticBlock.ExceptionSuccessors"/>）。
///
/// 所有语义趟（逃逸、转发、死局部删除、归纳变量、地址重写等）统一查询此类，彻底替代按 <c>block.Id</c>
/// 数值排序、漏掉异常边或漏掉跳转表的手写遍历。
/// </summary>
public sealed class SemanticCfg
{
    private readonly Dictionary<int, SemanticBlock> _blocks;
    private readonly Dictionary<int, ImmutableArray<int>> _normalSuccessors;
    private readonly Dictionary<int, ImmutableArray<int>> _allSuccessors;
    private readonly Dictionary<int, ImmutableArray<int>> _normalPredecessors;
    private readonly Dictionary<int, ImmutableArray<int>> _allPredecessors;
    private readonly int _entryBlockId;

    private SemanticCfg(
        int entryBlockId,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, ImmutableArray<int>> normalSuccessors,
        Dictionary<int, ImmutableArray<int>> allSuccessors,
        Dictionary<int, ImmutableArray<int>> normalPredecessors,
        Dictionary<int, ImmutableArray<int>> allPredecessors,
        bool hasUnresolvedIndirectBranch)
    {
        _entryBlockId = entryBlockId;
        _blocks = blocks;
        _normalSuccessors = normalSuccessors;
        _allSuccessors = allSuccessors;
        _normalPredecessors = normalPredecessors;
        _allPredecessors = allPredecessors;
        HasUnresolvedIndirectBranch = hasUnresolvedIndirectBranch;
    }

    public int EntryBlockId => _entryBlockId;

    /// <summary>是否存在未能从跳转表精确解析目标的间接分支。</summary>
    public bool HasUnresolvedIndirectBranch { get; }

    public IReadOnlyDictionary<int, SemanticBlock> Blocks => _blocks;

    public static SemanticCfg Build(SemanticMethod method, JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var registry = jumpTables ?? SemanticReachability.CurrentRegistry;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var validIds = blocks.Keys.ToHashSet();

        var hasIndirect = method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.IndirectBranch));
        var fallbackIndirectTargets = hasIndirect ? SemanticReachability.IndirectTargets(method) : [];
        var unresolvedIndirect = false;

        var normalSuccs = new Dictionary<int, ImmutableArray<int>>(blocks.Count);
        var allSuccs = new Dictionary<int, ImmutableArray<int>>(blocks.Count);
        var normalPredsBuilder = blocks.Keys.ToDictionary(id => id, _ => new HashSet<int>());
        var allPredsBuilder = blocks.Keys.ToDictionary(id => id, _ => new HashSet<int>());

        foreach (var block in method.Blocks)
        {
            var normal = new List<int>();
            foreach (var s in SemanticReachability.StatementSuccessors(block))
            {
                if (validIds.Contains(s) && !normal.Contains(s))
                {
                    normal.Add(s);
                }
            }

            if (block.Statements.Any(st => st is SemanticStatement.IndirectBranch))
            {
                IReadOnlyList<int>? targets = null;
                if (registry is not null)
                {
                    var resolved = SemanticJumpTables.Targets(block, registry, validIds);
                    if (resolved is { Count: > 0 })
                    {
                        targets = resolved;
                    }
                }

                if (targets is null)
                {
                    unresolvedIndirect = true;
                    targets = fallbackIndirectTargets;
                }

                foreach (var target in targets)
                {
                    if (validIds.Contains(target) && !normal.Contains(target))
                    {
                        normal.Add(target);
                    }
                }
            }

            var all = new List<int>(normal);
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var ex in block.ExceptionSuccessors)
                {
                    if (validIds.Contains(ex) && !all.Contains(ex))
                    {
                        all.Add(ex);
                    }
                }
            }

            var normalArr = normal.ToImmutableArray();
            var allArr = all.ToImmutableArray();
            normalSuccs[block.Id] = normalArr;
            allSuccs[block.Id] = allArr;

            foreach (var s in normalArr)
            {
                normalPredsBuilder[s].Add(block.Id);
            }

            foreach (var s in allArr)
            {
                allPredsBuilder[s].Add(block.Id);
            }
        }

        return new SemanticCfg(
            method.EntryBlockId,
            blocks,
            normalSuccs,
            allSuccs,
            normalPredsBuilder.ToDictionary(p => p.Key, p => p.Value.OrderBy(id => id).ToImmutableArray()),
            allPredsBuilder.ToDictionary(p => p.Key, p => p.Value.OrderBy(id => id).ToImmutableArray()),
            unresolvedIndirect);
    }

    public ImmutableArray<int> SuccessorsOf(int blockId, bool includeExceptions = true) =>
        (includeExceptions ? _allSuccessors : _normalSuccessors).TryGetValue(blockId, out var list)
            ? list
            : [];

    public ImmutableArray<int> PredecessorsOf(int blockId, bool includeExceptions = true) =>
        (includeExceptions ? _allPredecessors : _normalPredecessors).TryGetValue(blockId, out var list)
            ? list
            : [];

    internal int SkipEmptyEdges(int id)
    {
        // Stop at the first join, exceptional edge, entry or executable block.
        var remaining = _blocks.Count;
        while (id != _entryBlockId && remaining-- > 0 && PredecessorsOf(id).Length == 1
            && _blocks.TryGetValue(id, out var block) && block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.Statements is [SemanticStatement.Branch jump])
            id = jump.TargetBlock;
        return id;
    }

    /// <summary>从 <paramref name="startBlock"/> 出发沿出边可达的块集合（含自身，可选择是否算入自环第一步）。</summary>
    public HashSet<int> ReachableFrom(int startBlock, bool includeSelf = true, bool includeExceptions = true)
    {
        var visited = new HashSet<int>();
        var stack = new Stack<int>();
        if (includeSelf)
        {
            if (_blocks.ContainsKey(startBlock))
            {
                visited.Add(startBlock);
                stack.Push(startBlock);
            }
        }
        else
        {
            foreach (var s in SuccessorsOf(startBlock, includeExceptions))
            {
                if (visited.Add(s))
                {
                    stack.Push(s);
                }
            }
        }

        while (stack.Count > 0)
        {
            var current = stack.Pop();
            foreach (var s in SuccessorsOf(current, includeExceptions))
            {
                if (visited.Add(s))
                {
                    stack.Push(s);
                }
            }
        }

        return visited;
    }

    /// <summary>
    /// 语句点 <c>(fromBlock, fromIndex)</c> 之后（严格在之后，包含沿回边再次回到 <c>fromBlock</c> 较早语句）
    /// 是否能到达语句点 <c>(toBlock, toIndex)</c>。
    /// </summary>
    public bool CanReachStatementAfter(
        int fromBlock,
        int fromIndex,
        int toBlock,
        int toIndex,
        bool includeExceptions = true)
    {
        if (fromBlock == toBlock && toIndex > fromIndex)
        {
            return true;
        }

        // 从 fromBlock 的直接后继出发能否到达 toBlock（含经循环回边重新进入 fromBlock 访问 <= fromIndex 的语句）。
        var reachableAfter = ReachableFrom(fromBlock, includeSelf: false, includeExceptions);
        return reachableAfter.Contains(toBlock);
    }

    /// <summary>按逆后序（RPO）返回从入口可达的所有块。</summary>
    public List<int> ReversePostOrder(bool includeExceptions = true)
    {
        var post = new List<int>(_blocks.Count);
        var visited = new HashSet<int>();
        var stack = new Stack<(int Id, int NextChild)>();
        if (_blocks.ContainsKey(_entryBlockId) && visited.Add(_entryBlockId))
        {
            stack.Push((_entryBlockId, 0));
        }

        while (stack.Count > 0)
        {
            var (id, nextIdx) = stack.Pop();
            var succs = SuccessorsOf(id, includeExceptions);
            if (nextIdx < succs.Length)
            {
                stack.Push((id, nextIdx + 1));
                var child = succs[nextIdx];
                if (visited.Add(child))
                {
                    stack.Push((child, 0));
                }
            }
            else
            {
                post.Add(id);
            }
        }

        post.Reverse();
        return post;
    }

    /// <summary>计算包含跳转表边（以及可选异常边）的支配集合。</summary>
    public Dictionary<int, HashSet<int>> ComputeDominators(bool includeExceptions = true)
    {
        var order = ReversePostOrder(includeExceptions);
        var all = order.ToHashSet();
        var dom = order.ToDictionary(id => id, _ => new HashSet<int>(all));
        if (dom.ContainsKey(_entryBlockId))
        {
            dom[_entryBlockId] = [_entryBlockId];
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in order)
            {
                if (id == _entryBlockId)
                {
                    continue;
                }

                HashSet<int>? merged = null;
                foreach (var pred in PredecessorsOf(id, includeExceptions))
                {
                    if (!dom.TryGetValue(pred, out var predDom))
                    {
                        continue;
                    }

                    if (merged is null)
                    {
                        merged = [.. predDom];
                    }
                    else
                    {
                        merged.IntersectWith(predDom);
                    }
                }

                merged ??= [];
                merged.Add(id);
                if (!merged.SetEquals(dom[id]))
                {
                    dom[id] = merged;
                    changed = true;
                }
            }
        }

        return dom;
    }
}
