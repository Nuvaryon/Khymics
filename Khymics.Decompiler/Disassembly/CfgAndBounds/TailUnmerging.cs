using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 一处拆分：汇合块 <see cref="Join"/> 的前驱按 <see cref="Groups"/> 分开，第 0 组留用原来的块，其余每组各得
/// <see cref="Region"/>（<see cref="Join"/> 和只经它才到得了的块）的一份拷贝。
/// </summary>
public sealed record TailSplit(
    BlockId Join,
    ImmutableArray<BlockId> Region,
    ImmutableArray<ImmutableArray<BlockId>> Groups);

/// <summary>一轮拆分方案：互不相干的几处拆分（区域两两不相交，谁的前驱也不在别人的区域里）。</summary>
public sealed record TailUnmergePlan(ImmutableArray<TailSplit> Splits);

/// <summary>
/// 把编译器合并掉的尾巴拆回各前驱（方案由 <c>Analysis.Origins.StaticJoinPlanner</c> 按机器事实给出）。
///
/// clang 的尾合并（cross-jumping）把几条路径上逐条相同的后缀并成一份，各路不同的值变成汇合处的 φ。
/// 在指令级的控制流图上把那一段按前驱抄回去，是这个变换的逆：每份拷贝里的指令、先后、出口都和原来一样，只是各走各的，
/// 所以对任何输入都保持语义。拷贝里的指令占用新的地址（原地址 + 序号 × 2⁴⁸，和 <c>_inline</c> 副本并进调用方时的做法一样——
/// 那边用 2⁴⁴ 的步长），下游凡是按指令地址认身份的地方（证据、调用点、访存点）各份互不混淆；
/// 要对回镜像的地方（打印、查表）用 <see cref="OriginalAddress"/> 取原地址。
/// 只动图：块、边、跳转表登记。指令的操作数原样不动（控制流以边为准）。
/// </summary>
public static class TailUnmerging
{
    /// <summary>拷贝的地址步长：原地址（含 <c>_inline</c> 副本的 2⁴⁴ 步长位）之上的第 48–62 位放拷贝序号。</summary>
    public const int OrdinalShift = 48;

    /// <summary>序号上限（不碰最高位：跳转表登记的合成键在 <c>0xFFFF…</c> 一段）。</summary>
    public const int MaximumOrdinal = 0x7FFE;

    /// <summary>拷贝出来的指令 / 块地址对回镜像里的原地址。不是拷贝的地址原样返回。</summary>
    public static ulong OriginalAddress(ulong address) =>
        address >> 63 == 0 ? address & ((1UL << OrdinalShift) - 1) : address;

    /// <summary>这个地址是不是拆尾拷贝出来的。</summary>
    public static bool IsCopy(ulong address) => address >> 63 == 0 && address >> OrdinalShift != 0;

    public static Arm64ControlFlowGraph Apply(
        Arm64ControlFlowGraph graph,
        IReadOnlyList<TailUnmergePlan> plans,
        JumpTableRegistry? tables)
    {
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(plans);
        foreach (var plan in plans)
        {
            graph = Apply(graph, plan, tables);
        }

        return graph;
    }

    public static Arm64ControlFlowGraph Apply(Arm64ControlFlowGraph graph, TailUnmergePlan plan, JumpTableRegistry? tables)
    {
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(plan);
        if (plan.Splits.IsDefaultOrEmpty || graph.Blocks.IsDefaultOrEmpty)
        {
            return graph;
        }

        var blocks = graph.Blocks.ToDictionary(block => block.Id);
        var order = graph.Blocks.Select(block => block.Id).ToList();
        var nextBlock = graph.Blocks.Max(block => block.Id.Id) + 1;
        var nextOrdinal = graph.Blocks
            .SelectMany(block => block.Instructions.Select(instruction => instruction.Address).Append(block.StartAddress))
            .Where(IsCopy)
            .Select(address => (int)(address >> OrdinalShift))
            .DefaultIfEmpty(0)
            .Max() + 1;
        var touched = new HashSet<BlockId>();
        foreach (var split in plan.Splits)
        {
            if (!IsApplicable(split, blocks, touched)
                || nextOrdinal + (long)(split.Groups.Length - 1) * split.Region.Length > MaximumOrdinal)
            {
                continue;
            }

            var region = split.Region.ToHashSet();
            touched.UnionWith(region);
            for (var group = 1; group < split.Groups.Length; group++)
            {
                // 这一组的拷贝：区域里每个块一个新块号、一个新地址序号。
                var copies = new Dictionary<BlockId, (BlockId Id, ulong Shift)>();
                foreach (var original in split.Region)
                {
                    copies[original] = (new BlockId(nextBlock++), (ulong)nextOrdinal++ << OrdinalShift);
                }

                foreach (var original in split.Region)
                {
                    var source = blocks[original];
                    var (id, shift) = copies[original];
                    var copy = new Arm64BasicBlock(
                        id,
                        ShiftAddress(source.StartAddress, shift),
                        [.. source.Instructions.Select(instruction => instruction with { Address = ShiftAddress(instruction.Address, shift) })],
                        [.. source.Successors.Select(edge => Retarget(edge with { Source = id }, copies, blocks))]);
                    blocks[id] = copy;
                    order.Add(id);
                    CopyTable(tables, source, copy, copies);
                }

                // 这一组的前驱改指这一组的汇合块。
                var join = copies[split.Join];
                var joinOnly = new Dictionary<BlockId, (BlockId Id, ulong Shift)> { [split.Join] = join };
                foreach (var predecessor in split.Groups[group])
                {
                    var source = blocks[predecessor];
                    blocks[predecessor] = source with { Successors = [.. source.Successors.Select(edge => Retarget(edge, joinOnly, blocks))] };
                    if (tables is not null && source.Instructions.Length > 0)
                    {
                        tables.RemapCases(
                            source.Instructions[^1].Address,
                            new Dictionary<int, int> { [split.Join.Id] = join.Id.Id });
                    }
                }
            }
        }

        return graph with { Blocks = [.. order.Select(id => blocks[id])] };
    }

    /// <summary>
    /// 方案对得上这张图才用：块都在；每组的前驱都在区域之外、确实有边进汇合块；区域里除汇合块之外没有从外面进来的边
    /// （方案是在同一张图建出的 SSA 上算的，这里再核一遍，对不上的那一处不拆）；和这一轮已经拆过的不相干。
    /// </summary>
    private static bool IsApplicable(TailSplit split, Dictionary<BlockId, Arm64BasicBlock> blocks, HashSet<BlockId> touched)
    {
        if (split.Groups.IsDefault
            || split.Groups.Length < 2
            || split.Region.IsDefaultOrEmpty
            || !split.Region.Contains(split.Join)
            || split.Region.Distinct().Count() != split.Region.Length
            || split.Region.Any(block => !blocks.ContainsKey(block) || touched.Contains(block)))
        {
            return false;
        }

        var region = split.Region.ToHashSet();
        var grouped = new HashSet<BlockId>();
        foreach (var predecessor in split.Groups.SelectMany(group => group))
        {
            if (region.Contains(predecessor)
                || touched.Contains(predecessor)
                || !grouped.Add(predecessor)
                || !blocks.TryGetValue(predecessor, out var source)
                || !source.Successors.Any(edge => edge.Target == split.Join))
            {
                return false;
            }
        }

        foreach (var block in blocks.Values)
        {
            if (region.Contains(block.Id))
            {
                continue;
            }

            foreach (var edge in block.Successors)
            {
                if (edge.Target is not { } target || !region.Contains(target))
                {
                    continue;
                }

                // 从外面进区域只能进汇合块，而且进来的前驱都得分了组。
                if (target != split.Join || !grouped.Contains(block.Id))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static ulong ShiftAddress(ulong address, ulong shift) =>
        address >> 63 == 0 ? OriginalAddress(address) | shift : address;

    private static Arm64ControlFlowEdge Retarget(
        Arm64ControlFlowEdge edge,
        Dictionary<BlockId, (BlockId Id, ulong Shift)> copies,
        Dictionary<BlockId, Arm64BasicBlock> blocks) =>
        edge.Target is { } target && copies.TryGetValue(target, out var copy)
            ? edge with
            {
                Target = copy.Id,
                NativeTarget = edge.NativeTarget is null ? null : ShiftAddress(blocks[target].StartAddress, copy.Shift)
            }
            : edge;

    /// <summary>拷贝的块末尾是一条登记过跳转表的 <c>br</c>：给拷贝登记一张自己的表（键是拷贝的指令地址，目标里落在区域内的换成拷贝）。</summary>
    private static void CopyTable(
        JumpTableRegistry? tables,
        Arm64BasicBlock source,
        Arm64BasicBlock copy,
        Dictionary<BlockId, (BlockId Id, ulong Shift)> copies)
    {
        if (tables is null
            || source.Instructions.Length == 0
            || !tables.TryGet(source.Instructions[^1].Address, out var table))
        {
            return;
        }

        BlockId Moved(BlockId target) => copies.TryGetValue(target, out var moved) ? moved.Id : target;
        tables.Add(table with
        {
            BranchAddress = copy.Instructions[^1].Address,
            BoundedIndexLoad = table.BoundedIndexLoad is { } load
                ? ShiftAddress(load, copy.StartAddress & (ulong.MaxValue << OrdinalShift)) : null,
            Cases = [.. table.Cases.Select(item => (item.Case, Moved(item.Target)))],
            Default = Moved(table.Default)
        });
    }
}
