using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record JoinedWideReadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 汇合点上的宽读：寄存器局部 L 在各条来路上各赋值一次，每次都是同一个值类型 T 的某颗值 V_k 在同一偏移、同一宽度上的读
/// （<c>load.unknown(V_k, 16)</c> / <c>load.compound(V_k, 0)</c>：两条分支各读出一颗，编译器合并了把它写回去的尾部）。
/// L 用作一次写的值时，在每个赋值块里补 <c>w = V_k</c>，写的值换成从 w 的同一次读：整颗拷贝（<see cref="PiecewiseCopyFolding"/>）
/// 与逐字段拷（UnknownStoreFolding）才认得出同一个来源。sa Ped.DeserializeSyncVars 两次 <c>_Read_SoundId</c> 之后合并的
/// <c>str q0</c> / <c>str x9</c>，以前只认出 bankIndex，audioIndex 静默丢了。来源要都是局部 / 形参，各块里 L 只赋值一次；有一条来路对不上就不动。
/// </summary>
public static class JoinedWideReadFolding
{
    public static JoinedWideReadFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigned = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assigned.TryGetValue(target.Id, out var sites))
                    {
                        sites = [];
                        assigned[target.Id] = sites;
                    }

                    sites.Add((block.Id, index, value));
                }
            }
        }

        var byRef = SemanticDefinitions.ByRefArguments(method);
        // 来源得是整方法里不变的那颗值：只赋值一次（或没赋值的形参）、没被逐字段写、没按引用交出——w 的快照才与各次读对得上。
        var fieldWritten = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Field)
            .Select(assign => Root(assign.Target))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        // 同一组来路（各块各是哪颗值）共用一个 w：一次结构体拷贝的几路宽读都从它读。
        var joined = new Dictionary<string, SemanticExpression.Local>();
        var additions = new Dictionary<int, List<(int After, SemanticStatement Statement)>>();
        var placed = new Dictionary<(int Block, int Whole), int>();
        var rewritten = new Dictionary<int, ImmutableArray<SemanticStatement>.Builder>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } store)
                {
                    continue;
                }

                var values = SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3
                    ? store.Arguments.Length - 2
                    : store.Arguments.Length - 1;
                ImmutableArray<SemanticExpression>.Builder? arguments = null;
                for (var position = 0; position < values; position++)
                {
                    if (store.Arguments[position] is SemanticExpression.Local lane
                        && Join(lane) is { } read)
                    {
                        arguments ??= store.Arguments.ToBuilder();
                        arguments[position] = read;
                        folded++;
                    }
                }

                if (arguments is not null)
                {
                    if (!rewritten.TryGetValue(block.Id, out var statements))
                    {
                        statements = block.Statements.ToBuilder();
                        rewritten[block.Id] = statements;
                    }

                    statements[index] = store with { Arguments = arguments.ToImmutable() };
                }
            }
        }

        if (folded == 0)
        {
            return new JoinedWideReadFoldingResult(method, 0);
        }

        var result = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = rewritten.TryGetValue(block.Id, out var changed) ? changed.ToImmutable() : block.Statements;
            if (!additions.TryGetValue(block.Id, out var added))
            {
                if (changed is not null)
                {
                    result[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
                }

                continue;
            }

            var merged = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length + added.Count);
            for (var index = 0; index < statements.Length; index++)
            {
                merged.Add(statements[index]);
                merged.AddRange(added.Where(addition => addition.After == index).Select(addition => addition.Statement));
            }

            result[block.Id] = new SemanticBlock(block.Id, merged.ToImmutable(), block.ExceptionSuccessors);
        }

        return new JoinedWideReadFoldingResult(SemanticReachability.KeepReachable(method, result), folded);

        // L 的每次赋值都是同一类型、同一偏移、同一宽度的读：给出从合并的 w 的那次读。
        SemanticExpression? Join(SemanticExpression.Local lane)
        {
            // 写的值常是汇合局部的一层拷贝（`x9 = x8` 之后 `str x9`）：顺着只赋值一次的局部拷贝往回找。
            for (var depth = 0;
                 depth < 4
                 && assigned.TryGetValue(lane.Id, out var copies)
                 && copies is [(_, _, SemanticExpression.Local copied)]
                 && !byRef.Contains(lane.Id);
                 depth++)
            {
                lane = copied;
            }

            if (byRef.Contains(lane.Id)
                || !assigned.TryGetValue(lane.Id, out var sites)
                || sites.Count < 2
                || sites.Select(site => site.Block).Distinct().Count() != sites.Count)
            {
                return null;
            }

            SemanticExpression.RuntimeIntrinsic? first = null;
            var sources = new List<(int Block, int Index, SemanticExpression Receiver)>();
            foreach (var (block, index, value) in sites)
            {
                if (value is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var owner } } receiver and (SemanticExpression.Local or SemanticExpression.Parameter), var displacement]
                    } read
                    || !Invariant(receiver)
                    || read.AccessWidth <= 0
                    || !SemanticConstants.TryInt64(displacement, out var offset)
                    || first is not null
                        && (read.Name != first.Name
                            || read.AccessWidth != first.AccessWidth
                            || !SemanticConstants.TryInt64(first.Arguments[1], out var firstOffset)
                            || firstOffset != offset
                            || first.Arguments[0].Type is not TypeConstraint.ManagedValue { Type: var firstOwner }
                            || !TypeKey.SameDefinition(firstOwner, owner)))
                {
                    return null;
                }

                first ??= read;
                sources.Add((block, index, receiver));
            }

            var key = string.Join(";", sources.OrderBy(source => source.Block).Select(source => $"{source.Block}:{SemanticDump.Expression(source.Receiver)}"));
            if (!joined.TryGetValue(key, out var whole))
            {
                whole = new SemanticExpression.Local(nextLocal++, null, first!.Arguments[0].Type, first.Evidence);
                joined[key] = whole;
            }

            foreach (var (block, index, receiver) in sources)
            {
                if (!additions.TryGetValue(block, out var added))
                {
                    added = [];
                    additions[block] = added;
                }

                // 一组来路在同一块里只补一次，补在最早的那次读之后。
                if (placed.TryGetValue((block, whole.Id), out var earlier))
                {
                    if (earlier <= index)
                    {
                        continue;
                    }

                    added.RemoveAll(addition => addition.After == earlier
                        && addition.Statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == whole.Id);
                }

                placed[(block, whole.Id)] = index;
                added.Add((index, new SemanticStatement.Assign(whole, receiver, receiver.Evidence)));
            }

            return first! with { Arguments = [whole, first.Arguments[1]] };
        }

        bool Invariant(SemanticExpression receiver) =>
            receiver switch
            {
                SemanticExpression.Local local => assigned.TryGetValue(local.Id, out var writes) && writes.Count == 1
                    && !fieldWritten.Contains(local.Id)
                    && !byRef.Contains(local.Id),
                SemanticExpression.Parameter => true,
                _ => false
            };
    }

    private static SemanticExpression Root(SemanticExpression target)
    {
        var current = target;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current;
    }
}
