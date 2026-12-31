using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class DeadLocalElimination
{
    /// <summary>未定义（入口带进来的值）。</summary>
    private static readonly (int Block, int Index) Undefined = (-1, -1);

    /// <summary>不按定义分开的局部：它的全部赋值算一个节点（与 <see cref="EliminateDeadWebs"/> 一样是变量级）。</summary>
    private static (int Block, int Index) Variable(int id) => (-2, id);

    /// <summary>
    /// 网的标记-清除按定义再做一遍（流敏感）。变量级的 <see cref="EliminateDeadWebs"/> 只要一个局部在任何地方被真正读过，它的所有赋值都留下；
    /// 寄存器跨回边复用时，一个局部的几段活跃区被 φ 拷贝并进同一张网——RTLFixerTool.RemoveTashkeel 的 x0 在循环头是
    /// <c>φ(letters, 各臂的新对象, get_Item 的结果)</c>，字段写那一段确实读它，其余在循环里转圈的拷贝却从没到达任何真正的读，
    /// 还把各臂的分配一起拖住（各臂留下 <c>call.unknown(typeof(TashkeelLocation))</c>，网被定成 char[]）。
    /// 对多次赋值、含拷贝赋值的局部做到达定义：一次定义到达某个真正的读、或到达一次有用的纯赋值的读，才有用；没用的纯赋值删掉。
    /// 其余局部不分定义，整颗算一个节点（<see cref="Variable"/>），读它的纯赋值同样只是「喂」它：转圈里 <c>x2 = x1; x1 = x2</c>
    /// 的 x2 只赋一次也不算真正读了 x1。所以这一遍是 <see cref="EliminateDeadWebs"/> 的加细，不会比它多留。
    /// 按引用交出去、被 lambda 读到的局部所有定义都算有用；落地点并进抛出块里的全部定义；间接分支的目标（没有语句前驱、
    /// 又不是落地点的块）并进所有间接分支块的出口；到不了的块里的读看到被跟踪局部的全部定义。
    /// </summary>
    internal static SemanticMethod EliminateDeadDefinitions(SemanticMethod method, out int removed)
    {
        removed = 0;
        var counts = new Dictionary<int, int>();
        var copied = new HashSet<int>();
        var pinned = new HashSet<int>();
        foreach (var symbol in method.Locals.Symbols.Values)
        {
            if (symbol.IsCaptured)
            {
                pinned.Add(symbol.Id);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
                if (IsRemovable(value))
                {
                    copied.Add(target.Id);
                }
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                pinned.UnionWith(SemanticFlow.ByRefLocals(root));
                foreach (var lambda in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Lambda>())
                {
                    pinned.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
                }
            }
        }

        var tracked = counts
            .Where(entry => entry.Value >= 2 && copied.Contains(entry.Key) && !pinned.Contains(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
        if (tracked.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var normal = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        var exceptional = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        var cfg = SemanticCfg.Build(method);
        var everyBlock = cfg.HasUnresolvedIndirectBranch ? method.Blocks.Select(block => block.Id).ToArray() : null;
        foreach (var block in method.Blocks)
        {
            IEnumerable<int> blockNormal = cfg.HasUnresolvedIndirectBranch && block.Statements.Any(s => s is SemanticStatement.IndirectBranch)
                ? everyBlock!
                : cfg.SuccessorsOf(block.Id, includeExceptions: false);
            foreach (var successor in blockNormal.Distinct())
            {
                normal.GetValueOrDefault(successor)?.Add(block.Id);
            }

            foreach (var successor in block.ExceptionSuccessors.Distinct())
            {
                exceptional.GetValueOrDefault(successor)?.Add(block.Id);
            }
        }

        // 被跟踪局部的定义按位编号：每个局部先占一位「未定义」（入口带进来的值），再按块序占它的各次赋值。块入口的到达定义是一条位集
        // （块数 × 定义数 / 64 个 ulong）；按「块 × 局部」各开一个集合的话，几千个块的方法上每次 DCE 都要分配上百万个集合。
        var sites = tracked.ToDictionary(id => id, _ => new List<(int Block, int Index)>());
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef, Id: var id } }
                    && tracked.Contains(id))
                {
                    sites[id].Add((block.Id, index));
                }
            }
        }

        var bits = new List<(int Block, int Index)>();
        var bitOf = new Dictionary<(int Block, int Index), int>();
        var ranges = new Dictionary<int, (int Start, int Count)>();
        foreach (var id in tracked.Order())
        {
            ranges[id] = (bits.Count, sites[id].Count + 1);
            bits.Add(Undefined);
            foreach (var site in sites[id])
            {
                bitOf[site] = bits.Count;
                bits.Add(site);
            }
        }

        var words = (bits.Count + 63) / 64;

        // 每块：赋过值的被跟踪局部、每个局部最后一次赋值的位、块里全部赋值的位（抛出点在块中间，落地点看得到其中任何一次）。
        var assignedLocals = new Dictionary<int, List<int>>();
        var lastBits = new Dictionary<int, List<int>>();
        var allBits = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            var lastHere = new Dictionary<int, int>();
            var allHere = new List<int>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (bitOf.TryGetValue((block.Id, index), out var bit)
                    && block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef, Id: var id } })
                {
                    lastHere[id] = bit;
                    allHere.Add(bit);
                }
            }

            assignedLocals[block.Id] = [.. lastHere.Keys];
            lastBits[block.Id] = [.. lastHere.Values];
            allBits[block.Id] = allHere;
        }

        var successors = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var predecessor in normal[block.Id].Concat(exceptional[block.Id]))
            {
                successors.GetValueOrDefault(predecessor)?.Add(block.Id);
            }
        }

        var entries = method.Blocks.ToDictionary(block => block.Id, _ => new ulong[words]);
        var exit = new ulong[words];
        var into = new ulong[words];
        void Exit(int block)
        {
            Array.Copy(entries[block], exit, words);
            foreach (var id in assignedLocals[block])
            {
                ClearRange(exit, ranges[id]);
            }

            foreach (var bit in lastBits[block])
            {
                SetBit(exit, bit);
            }
        }

        // 入口按 RPO 顺序入队，按前驱重算、变了才把后继放回工作表；集合只增不减，必收敛。
        var rpo = cfg.ReversePostOrder(includeExceptions: true);
        var pending = new Queue<int>(method.Blocks.Count);
        var queued = new HashSet<int>(method.Blocks.Count);
        foreach (var id in rpo)
        {
            if (queued.Add(id))
            {
                pending.Enqueue(id);
            }
        }

        foreach (var block in method.Blocks)
        {
            if (queued.Add(block.Id))
            {
                pending.Enqueue(block.Id);
            }
        }
        for (var visits = 0; pending.TryDequeue(out var id); visits++)
        {
            if (visits > 64 * method.Blocks.Count + 64)
            {
                return method;
            }

            queued.Remove(id);
            Array.Clear(into);
            if (id == method.EntryBlockId)
            {
                foreach (var (start, _) in ranges.Values)
                {
                    SetBit(into, start);
                }
            }

            foreach (var predecessor in normal[id])
            {
                Exit(predecessor);
                OrInto(into, exit);
            }

            foreach (var predecessor in exceptional[id])
            {
                OrInto(into, entries[predecessor]);
                foreach (var bit in allBits[predecessor])
                {
                    SetBit(into, bit);
                }
            }

            if (into.AsSpan().SequenceEqual(entries[id]))
            {
                continue;
            }

            Array.Copy(into, entries[id], words);
            foreach (var successor in successors[id])
            {
                if (queued.Add(successor))
                {
                    pending.Enqueue(successor);
                }
            }
        }

        (int Block, int Index) Node(int id, int block, int index) => tracked.Contains(id) ? (block, index) : Variable(id);

        // 回放：真正的读把读到的节点标成有用；纯赋值记下它读到的节点（它有用时它们才有用）。
        var useful = new HashSet<(int Block, int Index)>();
        var feeds = new Dictionary<(int Block, int Index), List<(int Block, int Index)>>();
        var current = new ulong[words];
        foreach (var block in method.Blocks)
        {
            Array.Copy(entries[block.Id], current, words);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                (int Block, int Index)? fed = statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef, Id: var assigned }, Value: var value }
                    && !pinned.Contains(assigned)
                    && IsRemovable(value)
                        ? Node(assigned, block.Id, index)
                        : null;
                var reads = statement is SemanticStatement.Assign other
                    ? Expressions(other.Value).Concat(ReceiverSide(other.Target))
                    : Expressions(statement);
                foreach (var read in reads.OfType<SemanticExpression.Local>())
                {
                    if (pinned.Contains(read.Id))
                    {
                        continue;
                    }

                    IEnumerable<(int Block, int Index)> reaching = tracked.Contains(read.Id)
                        ? Reaching(current, ranges[read.Id], bits) is { Count: > 0 } hits ? hits : sites[read.Id]
                        : [Variable(read.Id)];
                    if (fed is { } node)
                    {
                        if (!feeds.TryGetValue(node, out var list))
                        {
                            feeds[node] = list = [];
                        }

                        list.AddRange(reaching);
                    }
                    else
                    {
                        useful.UnionWith(reaching);
                    }
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef, Id: var target } }
                    && tracked.Contains(target))
                {
                    ClearRange(current, ranges[target]);
                    SetBit(current, bitOf[(block.Id, index)]);
                }
            }
        }

        var closure = new Queue<(int Block, int Index)>(useful);
        while (closure.TryDequeue(out var site))
        {
            foreach (var source in feeds.GetValueOrDefault(site) ?? [])
            {
                if (useful.Add(source))
                {
                    closure.Enqueue(source);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var dead = Enumerable.Range(0, block.Statements.Length)
                .Where(index => block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef, Id: var id }, Value: var value }
                    && !pinned.Contains(id)
                    && !useful.Contains(Node(id, block.Id, index))
                    && IsRemovable(value))
                .ToHashSet();
            if (dead.Count == 0)
            {
                continue;
            }

            removed += dead.Count;
            rewritten[block.Id] = block with
            {
                Statements = [.. block.Statements.Where((_, index) => !dead.Contains(index))]
            };
        }

        if (removed == 0)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return result;
    }

    /// <summary>位集里 <paramref name="range"/> 这一段置着的位对应的定义。</summary>
    private static List<(int Block, int Index)> Reaching(ulong[] set, (int Start, int Count) range, List<(int Block, int Index)> bits)
    {
        var hits = new List<(int Block, int Index)>();
        for (var bit = range.Start; bit < range.Start + range.Count; bit++)
        {
            if ((set[bit >> 6] & (1UL << (bit & 63))) != 0)
            {
                hits.Add(bits[bit]);
            }
        }

        return hits;
    }

    private static void SetBit(ulong[] set, int bit) => set[bit >> 6] |= 1UL << (bit & 63);

    private static void ClearRange(ulong[] set, (int Start, int Count) range)
    {
        for (var bit = range.Start; bit < range.Start + range.Count; bit++)
        {
            set[bit >> 6] &= ~(1UL << (bit & 63));
        }
    }

    private static void OrInto(ulong[] into, ulong[] from)
    {
        for (var word = 0; word < into.Length; word++)
        {
            into[word] |= from[word];
        }
    }
}
