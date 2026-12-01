using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record MemoryAccessHoistingResult(SemanticMethod Method, int Hoisted);

/// <summary>
/// 地址先算好、中间插进寄存器上的步进、再访存：<c>p = ptr.add(a, i &lt;&lt; 2); i = 1 + i; flags = n compare i; store(v, p, 32)</c>。
/// LLVM 把循环计数器的步进排到访存前面，机器码里访存用的仍是这一圈的 i；出 SSA 之后 i 的新旧两版是同一个局部，
/// 后面按定义看穿地址局部的各趟（<see cref="UnknownStoreFolding"/>、<see cref="UnknownLoadFolding"/>）把 p 写成 <c>a[i]</c>、
/// 却留在步进之后，下标就差了一（g2 RopeVisual.EnsureMeshCapacity：<c>num12++; radialSin[num12] = num15;</c>，
/// 源码 <c>_radialSin[i] = Mathf.Sin(a)</c>）。
/// 中间只隔着寄存器上的赋值（不读写内存、不调用）、它们不写访存读的局部、也不读写访存赋值的目标、块没有异常出边时，
/// 访存与这些赋值谁先谁后看不出来：把访存提到第一句改写地址定义所读局部的语句之前，回到源码的次序，地址的定义在访存处仍是同一个值。
/// 中间隔着别的访存提不上去时，反过来把步进沉到访存之后（<see cref="SunkSteps"/>）：步进只在寄存器上算，越过的语句不碰它的局部就行。
/// </summary>
public static class MemoryAccessHoisting
{
    public static MemoryAccessHoistingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var hoisted = 0;
        foreach (var block in method.Blocks)
        {
            // 访存在块中间抛出时，落地点看得到排在它前面的那些赋值。
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            List<SemanticStatement>? statements = null;
            IReadOnlyList<SemanticStatement> current = block.Statements;
            Dictionary<int, List<int>>? writes = null;
            for (var use = 0; use < current.Count; use++)
            {
                if (ChainRoots(current[use]).Count == 0)
                {
                    continue;
                }

                // 每个局部在块里被整句赋值的位置（有序）：找最近的定义、定义之后第一次改写都是二分，上万句的直线块也不退化成平方。
                writes ??= Writes(current);
                if (Address(current[use]) is not null && HoistTarget(current, use, writes, singleDefs) is { } target)
                {
                    statements ??= [.. block.Statements];
                    var access = statements[use];
                    statements.RemoveAt(use);
                    statements.Insert(target, access);
                }
                else if (SunkSteps(current, use, writes, singleDefs) is { } sunk)
                {
                    statements = sunk;
                }
                else
                {
                    continue;
                }

                current = statements;
                writes = null;
                hoisted++;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = [.. statements] };
            }
        }

        return hoisted == 0
            ? new MemoryAccessHoistingResult(method, 0)
            : new MemoryAccessHoistingResult(SemanticReachability.KeepReachable(method, rewritten), hoisted);
    }

    private static Dictionary<int, List<int>> Writes(IReadOnlyList<SemanticStatement> statements)
    {
        var writes = new Dictionary<int, List<int>>();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } })
            {
                if (!writes.TryGetValue(id, out var sites))
                {
                    writes[id] = sites = [];
                }

                sites.Add(index);
            }
        }

        return writes;
    }

    /// <summary>
    /// 访存的地址顺着同一块里的定义链往回看（地址局部的定义读的局部、再往前它们的定义……）：后面的折叠在访存处把整条链重新求值，
    /// 链上任何一环读的局部在那一环的定义之后、访存之前被改写的位置都在这里
    /// （<c>p = ptr.add(cursor, a); q = load(p); cursor = next; store(v, q, -108)</c>：q 的地址最终读的是步进之前的 cursor）。
    /// </summary>
    private static SortedSet<int> ChainClobbers(
        IReadOnlyList<SemanticStatement> statements,
        int use,
        Dictionary<int, List<int>> writes,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        var clobbers = new SortedSet<int>();
        var visited = new HashSet<int>();
        var pending = new Stack<(int Local, int Before)>();
        foreach (var root in ChainRoots(statements[use]))
        {
            pending.Push((root, use));
        }

        while (pending.TryPop(out var item))
        {
            if (visited.Count >= 16 || !visited.Add(item.Local))
            {
                continue;
            }

            SemanticExpression definedValue;
            int afterIndex;
            if (item.Before > 0
                && writes.TryGetValue(item.Local, out var sites)
                && Before(sites, item.Before) is { } definition)
            {
                // 同一块里、在读它的那一句之前最近的那次定义。
                definedValue = ((SemanticStatement.Assign)statements[definition]).Value;
                afterIndex = definition;
            }
            else if (!writes.ContainsKey(item.Local) && singleDefs.TryGetValue(item.Local, out var crossBlockValue))
            {
                // 跨块单赋值定义（支配本块，例如 B19 算好的 `p = ptr.add(off, arr)` 在 B21 使用，而 B21 开头先把 `off += 12` 步进）：
                // 本块在访存之前对定义链所读局部的任何改写都会破坏它在访存处的稳定性。
                definedValue = crossBlockValue;
                afterIndex = -1;
            }
            else
            {
                continue;
            }

            foreach (var read in Locals(definedValue))
            {
                if (writes.TryGetValue(read, out var readSites))
                {
                    var next = afterIndex < 0 ? 0 : (readSites.BinarySearch(afterIndex) is var at && at >= 0 ? at + 1 : ~at);
                    for (; next < readSites.Count && readSites[next] < use; next++)
                    {
                        clobbers.Add(readSites[next]);
                    }
                }

                pending.Push((read, afterIndex < 0 ? 0 : afterIndex));
            }
        }

        return clobbers;
    }

    /// <summary>第 <paramref name="use"/> 句是访存、要提到哪一句之前；不用提或提不了时为 null。</summary>
    private static int? HoistTarget(
        IReadOnlyList<SemanticStatement> statements,
        int use,
        Dictionary<int, List<int>> writes,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        var access = statements[use];
        if (ChainClobbers(statements, use, writes, singleDefs) is not { Count: > 0 } clobbers)
        {
            return null;
        }

        var from = clobbers.Min;
        var accessReads = access is SemanticStatement.Assign assign
            ? Locals(assign.Value)
            : SemanticExpressionWalk.Roots(access).SelectMany(Locals).ToHashSet();
        var accessTarget = access is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var loaded } } ? loaded : (int?)null;
        for (var index = from; index < use; index++)
        {
            if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written }, Value: var value }
                || !IsRegisterOnly(value)
                || accessReads.Contains(written)
                || accessTarget is { } result && (result == written || Locals(value).Contains(result)))
            {
                return null;
            }
        }

        return from;
    }

    /// <summary>
    /// 提不上去（中间隔着访存）时反过来：把改写地址链所读局部的那几句（只在寄存器上算的步进）沉到访存之后。
    /// 越过的语句不提这个局部、不改写步进读的局部（含按引用交出去）时，步进与它们谁先谁后看不出来——步进不碰内存，
    /// 中间有访存也无妨；块没有异常出边（Apply 里判过），越过的语句抛出时步进之后的值也没人看得到。
    /// 从后往前一句句沉，几句步进的相对次序不变；有一句沉不了就都不动。
    /// </summary>
    private static List<SemanticStatement>? SunkSteps(
        IReadOnlyList<SemanticStatement> statements,
        int use,
        Dictionary<int, List<int>> writes,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        // 步进只能沉到块内：终结语句（跳转、返回、抛出）之后没有位置。
        var clobbers = ChainClobbers(statements, use, writes, singleDefs);
        if (clobbers.Count == 0
            || statements[use] is SemanticStatement.Return
                or SemanticStatement.Branch
                or SemanticStatement.ConditionalBranch
                or SemanticStatement.IndirectBranch
                or SemanticStatement.Throw)
        {
            return null;
        }

        var result = statements.ToList();
        var access = use;
        foreach (var step in clobbers.Reverse())
        {
            if (result[step] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var stepped }, Value: var value }
                || !IsRegisterOnly(value))
            {
                return null;
            }

            var operands = Locals(value);
            for (var index = step + 1; index <= access; index++)
            {
                var crossed = result[index];
                var roots = SemanticExpressionWalk.Roots(crossed).ToArray();
                if (roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Any(local => local.Id == stepped)
                    || crossed is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && (written == stepped || operands.Contains(written))
                    || roots.SelectMany(SemanticFlow.ByRefLocals).Any(operands.Contains))
                {
                    return null;
                }
            }

            var moved = result[step];
            result.RemoveAt(step);
            result.Insert(access, moved);
            access--;
        }

        return result;
    }

    /// <summary>有序位置表里在 <paramref name="index"/> 之前的最后一个。</summary>
    private static int? Before(List<int> sites, int index)
    {
        var at = sites.BinarySearch(index);
        var previous = (at >= 0 ? at : ~at) - 1;
        return previous >= 0 ? sites[previous] : null;
    }

    /// <summary>有序位置表里在 <paramref name="index"/> 之后的第一个。</summary>
    private static int? After(List<int> sites, int index)
    {
        var at = sites.BinarySearch(index);
        var next = at >= 0 ? at + 1 : ~at;
        return next < sites.Count ? sites[next] : null;
    }

    /// <summary>
    /// 这一句的折叠会顺着定义链重新求值的那些局部：访存的地址；从一次宽读的结果里取 lane（<c>load.compound_part(token, k)</c>）——
    /// 那条 lane 收成字段时要顺着 token 的定义看到那次读的地址，同样得在步进之前（<c>token = load.compound(p, -16); cursor = next; x = lane(token, 1)</c>）。
    /// </summary>
    private static HashSet<int> ChainRoots(SemanticStatement statement)
    {
        var roots = Address(statement) is { } address
            ? SemanticExpressionWalk.All(address).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet()
            : [];
        foreach (var lane in SemanticExpressionWalk.Roots(statement)
                     .SelectMany(SemanticExpressionWalk.All)
                     .OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            if (lane is { Name: "load.compound_part" or RegisterLanes.Load, Arguments: [SemanticExpression.Local source, ..] })
            {
                roots.Add(source.Id);
            }
        }

        return roots;
    }

    /// <summary>访存的地址操作数：写是有位移常数时的倒数第二个实参、否则最后一个；读是整句赋给局部的 <c>load.*</c> 的第一个实参。</summary>
    private static SemanticExpression? Address(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store =>
                SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3 ? store.Arguments[^2] : store.Arguments[^1],
            SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var loaded, ..] }
            } when name.StartsWith("load.", StringComparison.Ordinal) && name is not ("load.compound_part" or RegisterLanes.Load) => loaded,
            _ => null
        };

    private static HashSet<int> Locals(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();

    /// <summary>只在寄存器上算：常量、形参、局部与它们的运算，指针加减、选择、条件码，以及不碰内存的 arm64 指令。</summary>
    private static bool IsRegisterOnly(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Constant
            or SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Binary
            or SemanticExpression.Unary
            || node is SemanticExpression.RuntimeIntrinsic { Name: var name } && IsRegisterIntrinsic(name));

    /// <summary>
    /// <see cref="SemanticValueStability.IsRegisterOnlyArm64Intrinsic"/> 说的是「不写内存」：读内存的 <c>ld*</c>、
    /// 带地址回写的访存（<c>load_writeback</c> / <c>store_writeback</c>）这里也不算。
    /// </summary>
    private static bool IsRegisterIntrinsic(string name) =>
        name is "ptr.add" or "ptr.subtract" or "ssa.select"
        || name.StartsWith("condition.", StringComparison.Ordinal)
        || SemanticValueStability.IsRegisterOnlyArm64Intrinsic(name)
            && !name.StartsWith("arm64.ld", StringComparison.Ordinal)
            && !name.EndsWith("_writeback", StringComparison.Ordinal);
}
