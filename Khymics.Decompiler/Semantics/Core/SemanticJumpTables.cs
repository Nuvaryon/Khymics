using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// switch 跳转表在语义层的后继。机器层建图时已把 <c>br</c> 的字节表读出并验证（每个目标都在方法体内），
/// 按 <c>br</c> 指令地址登记；<see cref="SemanticStatement.IndirectBranch"/> 的证据里带着同一个地址。
/// 语义层的数据流要把这几条边算进去：不算的话 case 块在分析里是「不可达」的，
/// 而同时有普通前驱的汇合块会漏掉经跳转表进来的前驱。
/// </summary>
internal static class SemanticJumpTables
{
    /// <summary>
    /// 以间接分支收尾的块的 case 目标。不是间接分支时返回空集合；是间接分支却认不出唯一一张表、
    /// 或表里有目标块已不在方法里时返回 null——后继不全，需要完整 CFG 的分析应当放弃。
    /// </summary>
    public static IReadOnlyList<int>? Targets(SemanticBlock block, JumpTableRegistry? registry, IReadOnlySet<int> blocks)
    {
        if (block.Statements.LastOrDefault() is not SemanticStatement.IndirectBranch branch)
        {
            return [];
        }

        return registry is not null && Registered(branch, registry) is { } targets
            ? targets.All(blocks.Contains) ? targets : null
            : null;
    }

    /// <summary>
    /// 间接分支按登记表的 case 目标（块号不核对是否还在方法里）；认不出唯一一张表时为 null。
    /// <see cref="SemanticReachability.StatementSuccessors"/> 用它把 case 边算进语句后继。
    /// </summary>
    public static IReadOnlyList<int>? Registered(SemanticStatement.IndirectBranch branch, JumpTableRegistry registry)
    {
        if (Resolve(branch, registry) is not { } found) return null;

        // A sparse dispatch owns the default edge. A dense table has a separate range guard.
        return found.Cases
            .Select(item => item.Target.Id)
            .Concat(found.SparseLabel is not null ? [found.Default.Id] : [])
            .Distinct()
            .ToList();
    }

    private static ResolvedJumpTable? Resolve(SemanticStatement.IndirectBranch branch, JumpTableRegistry registry)
    {
        ResolvedJumpTable? found = null;
        foreach (var item in branch.Evidence.Items)
        {
            if (item.AddressStart is not { } address || !registry.TryGet(address, out var table))
            {
                continue;
            }

            if (found is not null && !ReferenceEquals(found, table))
            {
                return null;
            }

            found = table;
        }

        return found;
    }

    // A partial registry cannot prove which block IDs are safe to remove.
    internal static bool TryCollect(SemanticMethod method, JumpTableRegistry? registry,
        out HashSet<ulong> addresses, out HashSet<int> targets)
    {
        addresses = [];
        targets = [];
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.IndirectBranch branch) continue;
                if (registry is null || Resolve(branch, registry) is not { } table) return false;
                addresses.Add(table.BranchAddress);
                targets.Add(table.Default.Id);
                foreach (var item in table.Cases) targets.Add(item.Target.Id);
            }
        }
        return true;
    }
}
