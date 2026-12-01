using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record PiecewiseCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 clang 内联展开的结构体 <c>memcpy</c> 收回一次整颗写。
///
/// 大于 16 字节的值类型在 il2cpp 里按值传递 / 赋值时都是 <c>memcpy</c>；clang 对几十字节的
/// 拷贝直接展开成 <c>ldp/ldr q</c> 读源、<c>stp/str q</c> 写目的：
/// <c>x8 = load.unknown(S, 16); v0 = load.compound(S, 0); store.unknown(x8, D, 16); store.compound(v0, D)</c>。
/// 尾部两路若已经收成字段（<c>S.a</c> / <c>S.b</c>），按字段的未装箱偏移继续拼，不要求它们还是 load。
/// 源码里那是 <c>D = S</c>（写进字段 / 数组元素 / 传参用的栈临时）。
///
/// 只认「同一目的地址、各段偏移与源偏移一致、拼起来正好覆盖 S 的体积」的一组写，
/// 收成 <c>store.unknown(S, base, off)</c>（值已经是整颗 S，随后的字段 / 元素 / 栈槽折叠照常认）。
/// 读段可以在别的块里（sret 结果先读进寄存器、经几次栈临时中转、最后才写进元素）：
/// 那时要求 S 在整个方法里除定义外没有任何写入，读到的每一段才始终是同一份值。
/// 各段之间对目的基址有再赋值、或夹着调用就不收。S 的体积来自 metadata
/// （<c>UnboxedInstanceSize</c>），算不出就不动。与 Unity / metadata 版本无关：这是 clang 的常规 memcpy 展开。
/// </summary>
public static class PiecewiseCopyFolding
{
    /// <summary>IL2CPP_TRACE_PIECEWISE=1：列出凑不成整颗写的候选组和卡住的那一条。</summary>
    private static readonly bool TracePieces = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PIECEWISE") == "1";

    public static PiecewiseCopyFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new PiecewiseCopyFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var globalLoads = CollectGlobalLoads(method, definitions, lookup, context);
        var written = WrittenLocals(method, definitions);
        // 结构体数组按字节游标遍历（`p = arr + 32` 进循环、`p += sizeof(T)`）：经游标读的几段就是当前元素的几段。
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var chain in StraightLineChains(method))
        {
            // 一条直线链（A 以 goto 收尾、B 只有 A 一个前驱……）当成一个语句序列找分组：
            // clang 常把一次拷贝的几段写用 `b` 切到两段代码里，中间只夹一条常量装载。
            var statements = chain.SelectMany(block => block.Statements).ToImmutableArray();
            var owners = chain
                .SelectMany(block => block.Statements.Select((_, index) => (Block: block, Index: index)))
                .ToArray();
            var groups = FindGroups(statements, definitions, globalLoads, written, lookup, context, cursors);
            if (groups.Count == 0)
            {
                continue;
            }

            var replacements = new Dictionary<int, ImmutableArray<SemanticStatement>>();
            var drop = new HashSet<int>();
            foreach (var group in groups)
            {
                var first = group.Stores.Min(store => store.Index);
                var head = statements[first];
                // 目的地址照抄源偏移 0 那一段自己的写法（`x8 = arr + 312` 时就是 `x8`），
                // 后面的元素 / 字段 / 栈槽折叠都按原来的基址局部认，不另造一个根。
                var start = group.Stores.OrderBy(store => store.Load.Offset).First();
                SemanticStatement whole = new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [group.Source, start.Base, Constant(start.Offset, head)],
                    head.Evidence)
                {
                    // 几段从头盖到尾：整条写的宽度就是它们盖住的那一段。
                    AccessWidth = (int)(group.Stores.Max(store => store.Load.Offset + store.Width) - group.Stores.Min(store => store.Load.Offset))
                };
                // 读完之后源又被写了（`ldp q0, q1, [sp]; stp xzr, x8, [sp]; stp q0, q1, [sp, #0x20]`）：拷贝读到的是那次写之前的源，整颗写排在它前面。
                if (group.OverwrittenAt is { } overwrite)
                {
                    replacements[overwrite] = replacements.TryGetValue(overwrite, out var existingAtOverwrite)
                        ? [whole, .. existingAtOverwrite]
                        : [whole, statements[overwrite]];
                    foreach (var store in group.Stores)
                    {
                        var keptLane = KeptLane(statements[store.Index], store);
                        if (keptLane is not null)
                        {
                            replacements[store.Index] = [keptLane];
                        }
                        else
                        {
                            drop.Add(store.Index);
                        }
                    }

                    folded++;
                    continue;
                }

                replacements[first] = [whole];
                foreach (var store in group.Stores)
                {
                    // 成对写里不属于这次拷贝的那一路原样留下（只是换成单路写）。
                    var keptLane = KeptLane(statements[store.Index], store);
                    if (store.Index == first)
                    {
                        if (keptLane is not null)
                        {
                            replacements[first] = [whole, keptLane];
                        }
                    }
                    else if (keptLane is not null)
                    {
                        replacements[store.Index] = [keptLane];
                    }
                    else
                    {
                        drop.Add(store.Index);
                    }
                }

                folded++;
            }

            foreach (var block in chain)
            {
                var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                for (var index = 0; index < owners.Length; index++)
                {
                    if (!ReferenceEquals(owners[index].Block, block))
                    {
                        continue;
                    }

                    if (drop.Contains(index))
                    {
                        changed = true;
                        continue;
                    }

                    if (replacements.TryGetValue(index, out var replaced))
                    {
                        kept.AddRange(replaced);
                        changed = true;
                        continue;
                    }

                    kept.Add(statements[index]);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
                }
            }
        }

        return folded == 0
            ? new PiecewiseCopyFoldingResult(method, 0)
            : new PiecewiseCopyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 把方法切成若干直线链：从不是别的块唯一直落后继的块起，沿「末句是 goto、目标只有这一个
    /// 前驱、不是异常落地点、不是入口」往下串。每个块恰好落在一条链里。
    /// </summary>
    private static List<List<SemanticBlock>> StraightLineChains(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, int>();
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
            }

            foreach (var target in block.ExceptionSuccessors)
            {
                exceptionTargets.Add(target);
            }
        }

        bool Continues(SemanticBlock block, out SemanticBlock next)
        {
            next = null!;
            return block.Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var target }
                && target != block.Id
                && target != method.EntryBlockId
                && predecessors.GetValueOrDefault(target) == 1
                && !exceptionTargets.Contains(target)
                && blocks.TryGetValue(target, out next!);
        }

        var continuation = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (Continues(block, out var next))
            {
                continuation.Add(next.Id);
            }
        }

        var chains = new List<List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            if (continuation.Contains(block.Id))
            {
                continue;
            }

            var chain = new List<SemanticBlock> { block };
            var current = block;
            var seen = new HashSet<int> { block.Id };
            while (Continues(current, out var next) && seen.Add(next.Id))
            {
                chain.Add(next);
                current = next;
            }

            chains.Add(chain);
        }

        return chains;
    }

    /// <summary>
    /// 源 S 上偏移 <see cref="Offset"/> 起 <see cref="Width"/> 字节的一段，读进局部 <see cref="Piece"/>。
    /// <see cref="Index"/> 是读段在当前块里的下标，别的块里读的记 -1。
    /// </summary>
    private sealed record PieceLoad(int Piece, SemanticExpression Source, long Offset, int Width, int Index);

    /// <summary>
    /// 写段：<see cref="Base"/> / <see cref="Offset"/> 是这条 store 自己写的基址与位移，
    /// <see cref="Width"/> 是这一段的字节数。
    /// </summary>
    private sealed record PieceStore(
        int Index,
        SemanticExpression Base,
        long Offset,
        int Width,
        PieceLoad Load,
        int? OverwrittenAt = null);

    private sealed record CopyGroup(
        SemanticExpression Source,
        List<PieceStore> Stores,
        int? OverwrittenAt = null);

    private static Dictionary<int, PieceLoad> CollectGlobalLoads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var loads = new Dictionary<int, PieceLoad>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local piece }
                    && definitions.ContainsKey(piece.Id))
                {
                    if (TryPieceLoad(statement, lookup, context, index: -1) is { } load)
                    {
                        loads[piece.Id] = load;
                    }
                    else if (TryFieldPiece(piece, definitions, lookup, context, index: -1) is { } field)
                    {
                        loads[piece.Id] = field;
                    }
                }
            }
        }

        return loads;
    }

    private static PieceLoad? TryPieceLoad(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int index)
    {
        // 位移 0 常被降层省掉（一实参的 `load.unknown(t)`）：与带位移的那几段是同一颗值的头一段。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local piece,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var source, ..] arguments
                } load
            }
            && arguments.Length <= 2
            && TryPieceOffset(arguments, out var loadOffset)
            && IsWholeValueSource(source, lookup, context))
        {
            return new PieceLoad(piece.Id, source, loadOffset, PieceWidth(load, piece.Type), index);
        }

        // `ldr q0, [elem]` 落在大于 16 字节的值起点，降层把它写成整颗的 `v0 = arr[i]`：读的是这颗值从 0 起的一段，
        // 宽度只有写它的那条 `str q` 说得清（宽度记 0，由写段定）。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local prefix, Value: var whole }
            && IsWholeValueSource(whole, lookup, context)
            && prefix.Type is TypeConstraint.ManagedValue { Type: { } prefixType }
            && whole.Type is TypeConstraint.ManagedValue { Type: { } wholeType }
            && TypeKey.SameDefinition(prefixType, wholeType))
        {
            return new PieceLoad(prefix.Id, whole, 0, 0, index);
        }

        return null;
    }

    /// <summary>
    /// 值类型数组元素经裸地址读的一段：<c>x9 = load.unknown(arr + i·40, 64)</c> 是 <c>arr[i]</c> 的 [32, 40)
    /// （同一次拷贝的前 32 字节已被降层写成 <c>t = arr[i]</c> 的两路，这一段因为盖住 bool 加填充没认成字段）。
    /// 源记成持有同一个元素的那颗局部（<paramref name="holders"/>），各段才分进同一组；没有就用元素本身。
    /// 地址也可以是每轮前进的字节游标（<paramref name="cursors"/>：<c>ldp q0, q1, [p]</c>、<c>ldr x9, [p, #0x20]</c> 把当前 RaycastHit 抄进栈上临时量）。
    /// </summary>
    private static PieceLoad? TryElementAddressPiece(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<string, SemanticExpression.Local> holders,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int index,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        // 位移 0 常被降层省掉（`ldr q0, [x8]` 是一实参的 `load.compound(x8)`）：与带位移的那几段是同一次拷贝。
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local piece,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var address, ..] arguments
                } load
            }
            || arguments.Length > 2
            || !TryPieceOffset(arguments, out var loadOffset)
            || IsWholeValueSource(address, lookup, context)
            || !ArrayAddressing.TrySlot(address, loadOffset, definitions, lookup, context, out var array, out var element, out var fieldOffset, out var elementType, cursors)
            || elementType is not TypeConstraint.ManagedValue { Type: { } type }
            || lookup.UnboxedInstanceSize(type, context) is not { } size
            || size <= 16
            || fieldOffset < 0
            || fieldOffset >= size)
        {
            return null;
        }

        var value = new SemanticExpression.ArrayElement(array, element, elementType, load.Evidence);
        SemanticExpression source = holders.TryGetValue(SemanticDump.Expression(value), out var holder) ? holder : value;
        return new PieceLoad(piece.Id, source, fieldOffset, PieceWidth(load, piece.Type), index);
    }

    /// <summary>
    /// 整颗读进局部的一块内存（<c>W = load(B, b)</c>，W 是大于 16 字节的值类型、只赋值一次）：基址的根写法 → (W, 起点, 体积, 下标)。
    /// 同一块内存别的几段可能直接按地址读（<see cref="TryHeldMemoryPiece"/>），两种读法要归到同一个源。
    /// </summary>
    private static Dictionary<string, List<(SemanticExpression.Local Holder, long Start, int Size, int Index)>> MemoryHolders(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var holders = new Dictionary<string, List<(SemanticExpression.Local, long, int, int)>>(StringComparer.Ordinal);
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } type } } holder,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, ..] arguments }
                }
                && definitions.ContainsKey(holder.Id)
                && arguments.Length <= 2
                && TryPieceOffset(arguments, out var displacement)
                && !IsWholeValueSource(address, lookup, context)
                && lookup.UnboxedInstanceSize(type, context) is > 16 and var size
                && FrameAddresses.TryFlatten(address, definitions, null, chaseLoads: false, out var root, out var rootOffset))
            {
                var key = SemanticDump.Expression(root);
                if (!holders.TryGetValue(key, out var list))
                {
                    holders[key] = list = [];
                }

                list.Add((holder, rootOffset + displacement, size, index));
            }
        }

        return holders;
    }

    /// <summary>
    /// 按地址读的一段落在前面整颗读进局部 W 的那块内存里（同一个根、位移在 [起点, 起点 + 体积) 内），两次读之间没有写内存、没有调用：
    /// 读到的就是 W 在这个位移上的那几个字节，源记成 W（actor-controller RaycastExt：<c>arr[j] = arr[j + 1]</c> 的 44 字节，
    /// 前 28 字节按地址读、后 16 字节经整颗读进的栈临时量读，两种写法各自成组就拼不满）。
    /// </summary>
    private static PieceLoad? TryHeldMemoryPiece(
        SemanticStatement statement,
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<string, List<(SemanticExpression.Local Holder, long Start, int Size, int Index)>> holders,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int index)
    {
        if (holders.Count == 0
            || statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local piece,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, ..] arguments } load
            }
            || arguments.Length > 2
            || !TryPieceOffset(arguments, out var displacement)
            || IsWholeValueSource(address, lookup, context)
            || !FrameAddresses.TryFlatten(address, definitions, null, chaseLoads: false, out var root, out var rootOffset)
            || !holders.TryGetValue(SemanticDump.Expression(root), out var candidates))
        {
            return null;
        }

        var at = rootOffset + displacement;
        foreach (var (holder, start, size, holderIndex) in candidates)
        {
            if (holderIndex < index
                && at >= start
                && at < start + size
                && holder.Id != piece.Id
                && !WritesBetween(statements, holderIndex, index, root, holder))
            {
                return new PieceLoad(piece.Id, holder, at - start, PieceWidth(load, piece.Type), index);
            }
        }

        return null;
    }

    /// <summary>(from, to) 之间有写内存（非单赋值局部的赋值、内建写、内存屏障）、任意调用或改写源/地址依赖局部的语句。</summary>
    private static bool WritesBetween(
        ImmutableArray<SemanticStatement> statements,
        int from,
        int to,
        SemanticExpression? watchedA = null,
        SemanticExpression? watchedB = null)
    {
        HashSet<int>? watchedLocals = null;
        HashSet<int>? watchedParams = null;
        void CollectWatched(SemanticExpression? expr)
        {
            if (expr is null)
            {
                return;
            }

            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local local)
                {
                    (watchedLocals ??= []).Add(local.Id);
                }
                else if (node is SemanticExpression.Parameter param)
                {
                    (watchedParams ??= []).Add(param.Index);
                }
            }
        }

        CollectWatched(watchedA);
        CollectWatched(watchedB);
        for (var index = from + 1; index < to; index++)
        {
            var statement = statements[index];
            if (statement is SemanticStatement.StoreIntrinsic
                || statement is SemanticStatement.MemoryFence
                || statement is SemanticStatement.Throw
                || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
                || (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var writtenLocal } }
                    && watchedLocals is not null && watchedLocals.Contains(writtenLocal))
                || (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: var writtenParam } }
                    && watchedParams is not null && watchedParams.Contains(writtenParam))
                || SemanticExpressionWalk.All(statement).Any(item =>
                    item is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.NewArray
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 按字段读的一段落在一个已整颗读进局部的数组元素上（<c>t = arr[i]</c> 在前、<c>x9 = arr[i].m_Collider</c> 在后，中间没有写、没有调用）：
    /// 源记成那颗局部，和经它按位移读的几段归到同一组（actor-controller BodySphere.CollisionCastAll 的 <c>hit.Hit = arr[i]</c>）。
    /// </summary>
    private static PieceLoad HeldElement(
        PieceLoad load,
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<string, SemanticExpression.Local> holders,
        int index)
    {
        if (load.Source is not SemanticExpression.ArrayElement element
            || !holders.TryGetValue(SemanticDump.Expression(element), out var holder)
            // 持有者自己整颗被写出去（`v0 = arr[k]; str q0, [D]`）：它那一段的源就是元素，字段读也留在元素上才分得进同一组。
            || statements.Any(statement => statement switch
            {
                SemanticStatement.StoreIntrinsic store => store.Arguments.Take(store.Arguments.Length - 1).Any(argument => argument is SemanticExpression.Local { Id: var stored } && stored == holder.Id),
                SemanticStatement.Assign { Value: SemanticExpression.Local { Id: var copied } } => copied == holder.Id,
                _ => false
            }))
        {
            return load;
        }

        for (var at = index - 1; at >= 0; at--)
        {
            if (statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } && defined == holder.Id)
            {
                return WritesBetween(statements, at, index, element, holder) ? load : load with { Source = holder };
            }
        }

        return load;
    }

    /// <summary>源是另一颗局部的单赋值拷贝（<c>t2838 = t2830</c>）时换成被拷的那颗：同一份值的几段才分进同一组。</summary>
    private static PieceLoad HeldSource(PieceLoad load, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var source = load.Source;
        for (var depth = 0; depth < 4
             && source is SemanticExpression.Local { Id: var id }
             && definitions.TryGetValue(id, out var copied)
             && copied is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } original
             && TypeConstraintShape.Same(original.Type, source.Type); depth++)
        {
            source = original;
        }

        return ReferenceEquals(source, load.Source) ? load : load with { Source = source };
    }

    private static bool TryPieceOffset(ImmutableArray<SemanticExpression> arguments, out long offset)
    {
        offset = 0;
        return arguments.Length == 1 || SemanticConstants.TryInt64(arguments[1], out offset);
    }

    /// <summary>这一串语句里单赋值、定义就是一个整颗值类型数组元素（<c>t = arr[i]</c>）的局部：元素写法 → 那个局部。</summary>
    private static Dictionary<string, SemanticExpression.Local> ElementHolders(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var holders = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local holder,
                    Value: SemanticExpression.ArrayElement { Second: null } element
                }
                && definitions.ContainsKey(holder.Id)
                && IsWholeValueSource(element, lookup, context))
            {
                holders.TryAdd(SemanticDump.Expression(element), holder);
            }
        }

        return holders;
    }

    /// <summary>
    /// 写段里就地的一次读（不经局部）：与 <see cref="TryPieceLoad"/> 同一套判据，下标就是这条写。
    /// 已经收成源上字段的读（<c>t.m_Collider</c>）按布局算回它在源里的那一段（<see cref="FieldPiece"/>）。
    /// </summary>
    private static PieceLoad? InlinePieceLoad(
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int index)
    {
        if (value is SemanticExpression.Field field)
        {
            return FieldPiece(field, lookup, context) is var (root, offset, width)
                ? new PieceLoad(-1, root, offset, width, index)
                : null;
        }

        return value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var source, var displacement]
            } load
            && SemanticConstants.TryInt64(displacement, out var loadOffset)
            && IsWholeValueSource(source, lookup, context)
                ? new PieceLoad(-1, source, loadOffset, PieceWidth(load, load.Type), index)
                : null;
    }

    /// <summary>
    /// 写段落在引用对象的一个值类型字段里（<c>this.hit.m_Collider</c> 是 <c>this.hit</c> 的 [32, 36)）时，换成对象上的位移
    /// （<c>this</c> 的 [80, 84)）：同一次拷贝的其余各段是按对象地址写的（<c>stp q0, q1, [x19, #0x30]</c>），两种写法要归到同一个根。
    /// trench LandmineSoldier.Update 的 <c>hit = Physics2D.Raycast(…)</c>：36 字节的 RaycastHit2D 拷成 32 字节的成对写加一次 4 字节写，
    /// 后一段降层时恰好落在 <c>hit.m_Collider</c> 上已成了字段赋值。字段位移查不到（泛型、值类型宿主）就照旧按字段那颗值算。
    /// </summary>
    private static (SemanticExpression Base, long Offset) ObjectAddress(
        SemanticExpression root,
        long offset,
        IInstanceFieldLookup lookup) =>
        root is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedReference } owner } holder
        && lookup.InstanceFieldOffset(holder.Key) is { } at
            ? (owner, at + offset)
            : (root, offset);

    /// <summary>段宽先看读指令本身（AccessWidth：ldr q / ldp q 的一路是 16）；没记下才按值的类型猜。</summary>
    private static int PieceWidth(SemanticExpression.RuntimeIntrinsic load, TypeConstraint valueType) =>
        load.AccessWidth > 0 ? load.AccessWidth : load.Name == "load.compound" ? 16 : WidthOf(valueType) ?? 8;

    /// <summary>
    /// 字段链 <c>S.a.b</c> 落在哪颗值里的哪一段：沿接收者往上，按布局累加各层的未装箱偏移，停在第一颗大于 16 字节的
    /// 值类型接收者（<see cref="IsWholeValueSource"/>）上——整颗拷贝的源 / 目的就是它（<c>arr[i].UpgradeWallPosition.z</c>
    /// 是 <c>arr[i]</c> 的 [16, 20)）。宽度量不出、找不到这颗值时为空。
    /// </summary>
    private static (SemanticExpression Root, long Offset, int Width)? FieldPiece(
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if ((WidthOf(field.Type)
            ?? (field.Type is TypeConstraint.ManagedValue { Type: { } fieldType }
                ? lookup.UnboxedInstanceSize(fieldType, context)
                : null)) is not { } width)
        {
            return null;
        }

        var offset = 0L;
        SemanticExpression current = field;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } level
                || receiver.Type is not TypeConstraint.ManagedValue { Type: { } owner }
                || lookup.UnboxedInstanceSize(owner, context) is not int size
                || size > 4096
                || FieldOffset(owner, level.Key.Name, size, lookup, context) is not { } at)
            {
                return null;
            }

            offset += at;
            if (IsWholeValueSource(receiver, lookup, context))
            {
                return (receiver, offset, width);
            }

            current = receiver;
        }

        return null;
    }

    /// <summary>
    /// 读段已经收成 <c>S.field</c>。偏移按未装箱布局问 <see cref="IInstanceFieldLookup"/>，
    /// 字段表里的装箱头由查找自己加。宽度对不上就不算这一段。
    /// </summary>
    private static PieceLoad? TryFieldPiece(
        SemanticExpression.Local piece,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int index)
    {
        var id = piece.Id;
        var seen = new HashSet<int>();
        SemanticExpression current = piece;
        while (seen.Add(id) && definitions.TryGetValue(id, out var definition))
        {
            if (definition is SemanticExpression.Local inner)
            {
                id = inner.Id;
                current = inner;
                continue;
            }

            current = definition;
            break;
        }

        if (current is not SemanticExpression.Field field
            || FieldPiece(field, lookup, context) is not var (receiver, offset, width))
        {
            return null;
        }

        return new PieceLoad(piece.Id, receiver, offset, width, index);
    }

    private static long? FieldOffset(
        TypeKey owner,
        string name,
        int size,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (var offset = 0; offset < size; offset++)
        {
            if (lookup.FindInstanceField(owner, offset, context) is { } field
                && field.Key.Name == name)
            {
                return offset;
            }
        }

        return null;
    }

    private static List<CopyGroup> FindGroups(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, PieceLoad> globalLoads,
        IReadOnlySet<int> written,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        var loads = new Dictionary<int, PieceLoad>();
        var elementHolders = ElementHolders(statements, definitions, lookup, context);
        var memoryHolders = MemoryHolders(statements, definitions, lookup, context);
        // 本块里 `v0 = v2`：v0 和 v2 在别的块还有别的定义，全局单赋值表对不上，
        // 但这次 store 用的就是本块刚抄过来的那一段。
        var alias = new Dictionary<int, int>();
        var candidates = new Dictionary<(string Source, string Base, long Delta), List<PieceStore>>();
        var groupBases = new Dictionary<(string Source, string Base, long Delta), (SemanticExpression Source, SemanticExpression Base)>();
        for (var index = 0; index < statements.Length; index++)
        {
            var statement = statements[index];
            if ((TryPieceLoad(statement, lookup, context, index)
                    ?? TryHeldMemoryPiece(statement, statements, definitions, memoryHolders, lookup, context, index)
                    ?? TryElementAddressPiece(statement, definitions, elementHolders, lookup, context, index, cursors)) is { } pieceLoad)
            {
                loads[pieceLoad.Piece] = HeldSource(pieceLoad, definitions);
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local named, Value: var namedValue }
                && (TryFieldPiece(named, definitions, lookup, context, index)
                    // 寄存器局部在别处还有定义（不在单赋值表里）：这一句读的就是这个字段。
                    ?? (namedValue is SemanticExpression.Field namedField && FieldPiece(namedField, lookup, context) is var (fieldRoot, fieldOffset, fieldWidth)
                        ? new PieceLoad(named.Id, fieldRoot, fieldOffset, fieldWidth, index)
                        : null)) is { } fieldLoad)
            {
                loads[fieldLoad.Piece] = HeldElement(fieldLoad, statements, elementHolders, index);
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local copied,
                    Value: SemanticExpression.Local from
                })
            {
                alias[copied.Id] = alias.TryGetValue(from.Id, out var via) ? via : from.Id;
            }

            if (PieceStores(statement, lookup, context) is not { } lanes)
            {
                continue;
            }

            // `stp a, b` 的第二路紧跟第一路之后，间距是第一路的宽度（q 对 16、x 对 8）。
            long pairCursor = 0;
            foreach (var (stored, storeBase, laneOffset, lane, singleCompound, laneWidth) in lanes)
            {
                PieceLoad? load;
                bool sameBlock;
                if (stored is SemanticExpression.Local storedLocal)
                {
                    var root = PieceRoot(Aliased(storedLocal, alias), definitions);
                    sameBlock = loads.TryGetValue(root, out load);
                    if (!sameBlock && !globalLoads.TryGetValue(root, out load))
                    {
                        if (lane == 0)
                        {
                            break;
                        }

                        continue;
                    }
                }
                else if (InlinePieceLoad(stored, lookup, context, index) is { } inline)
                {
                    // 就地的读与写是同一条语句：读到的就是写的这一刻的源，中间什么都没执行。
                    load = inline;
                    sameBlock = true;
                }
                else
                {
                    if (lane == 0)
                    {
                        break;
                    }

                    continue;
                }

                // 段的宽度：单寄存器 `store.compound`（str q）一次 16 字节；写的是字段时按字段宽；其余按读段的宽度。
                // 读段整颗定型（宽度 0，见 TryPieceLoad）时只有前两种说得清这一段有多宽。
                var width = singleCompound ? 16 : laneWidth > 0 ? laneWidth : load!.Width;
                if (width <= 0)
                {
                    continue;
                }

                var storeOffset = laneOffset + (lane == 0 ? 0 : pairCursor);
                pairCursor += width;
                int? overwrittenAt = null;
                if (sameBlock)
                {
                    if (!IsStillValid(statements, load!.Index, index, load.Source, storeBase, definitions, out overwrittenAt))
                    {
                        continue;
                    }
                }
                else if (load!.Source is not SemanticExpression.Local sourceLocal
                    || written.Contains(sourceLocal.Id))
                {
                    // 别的块里读的段：只有 S 除定义外从未被写过，才能断定这里写的还是那份值。
                    continue;
                }

                // 各段的基址可能各有各的写法：q 寄存器的立即数位移必须是 16 的倍数，
                // 偏移不对齐时 clang 给每一段单独 `add x8, arr, #312`。剥到同一个根再分组。
                if (!FrameAddresses.TryFlatten(
                        storeBase,
                        definitions,
                        null,
                        chaseLoads: false,
                        out var destinationRoot,
                        out var rootOffset))
                {
                    continue;
                }

                var delta = rootOffset + storeOffset - load.Offset;
                var key = (SemanticDump.Expression(load.Source), SemanticDump.Expression(destinationRoot), delta);
                if (TracePieces)
                {
                    Console.Error.WriteLine($"[piecewise-lane] #{index} {key.Item1}+{load.Offset} → {key.Item2}+{rootOffset + storeOffset} w{width}");
                }

                if (!candidates.TryGetValue(key, out var list))
                {
                    list = [];
                    candidates[key] = list;
                    groupBases[key] = (load.Source, destinationRoot);
                }

                list.Add(new PieceStore(index, storeBase, storeOffset, width, load, overwrittenAt));
            }
        }

        var groups = new List<CopyGroup>();
        foreach (var (key, stores) in candidates)
        {
            var (source, destinationRoot) = groupBases[key];
            var why = source.Type is not TypeConstraint.ManagedValue { Type: { } type }
                || lookup.UnboxedInstanceSize(type, context) is not { } size
                || size <= 16
                ? "源不是大于 16 字节的值类型"
                : !CoversExactly(stores, size, type, lookup, context)
                    ? "拼不满"
                    : !PiecesAreAdjacent(statements, stores, destinationRoot, definitions, source is SemanticExpression.Local ? CopiedRange(stores, definitions, size) : null)
                        ? "段间有写或调用"
                        : !WholeStatements(statements, stores, lookup, context)
                            ? "成对写只收了一路"
                            : stores.Any(store => KeptLane(statements[store.Index], store) is not null && store.Load.Offset + store.Width < size)
                                ? "留下的一路不在末尾"
                                : null;
            if (why is not null)
            {
                if (TracePieces && stores.Count > 1)
                {
                    Console.Error.WriteLine($"[piecewise] {key.Item1} → {key.Item2} Δ{key.Item3}: {why}；段 {string.Join(",", stores.Select(store => $"{store.Load.Offset}+{store.Width}@{store.Index}"))}");
                }

                continue;
            }

            var overwrittenAt = stores.Min(store => store.OverwrittenAt);
            if (overwrittenAt is { } overwrite && !CopyFitsBefore(statements, stores, overwrite, destinationRoot, lookup, context))
            {
                continue;
            }

            groups.Add(new CopyGroup(source, stores, overwrittenAt));
        }

        return groups;
    }

    /// <summary>
    /// 各段按源偏移排好后无缝、无重叠地铺满 [0, size)。同一段搬了两次（同一组里源偏移、宽度都相同，写的位置也就相同）只算一次：
    /// clang 用重叠的 q 写搬 44 字节（<c>str q0, [d, #28]; stp q1, q2, [d]</c>），[28, 32) 先后写两遍同一个值。
    /// </summary>
    private static bool CoversExactly(List<PieceStore> stores, int size, TypeKey type, IInstanceFieldLookup lookup, TypeKey context)
    {
        var ordered = stores.DistinctBy(store => (store.Load.Offset, store.Width)).OrderBy(store => store.Load.Offset).ToList();
        var expected = 0L;
        foreach (var store in ordered)
        {
            // 两段之间空着的字节在布局里不属于任何字段（`bool hasValue` 后面的对齐填充）：按字段搬的拷贝本来就不搬它，
            // 每个字段都搬到了就是整颗（Mirror ReadRectNullable：16 字节的 q 写先被按叶子拆成 1 + 4 + 4 + 4，[1, 4) 没人搬）。
            if (store.Load.Offset != expected
                && (store.Load.Offset < expected || !UnknownStoreFolding.IsPaddingRange(type, expected, store.Load.Offset, lookup, context)))
            {
                return false;
            }

            expected = store.Load.Offset + store.Width;
        }

        // 最后一段允许把体积尾部的对齐填充一起搬走（24 字节结构体用 16 + 8 写正好，
        // 20 字节的会用 16 + 8 多搬 4 字节填充）；没搬到体积末尾时剩下的得全是填充。
        return expected >= size
            ? expected - size < 8
            : UnknownStoreFolding.IsPaddingRange(type, expected, size, lookup, context);
    }

    /// <summary>
    /// 一组写段之间不能夹着调用，也不能有对目的基址的再赋值——否则拼出来的那一次整颗写
    /// 会跨过一个可能改写目的地的点。单赋值局部（SSA 名）的定义不算。
    /// </summary>
    /// <summary>这组写在目的根上盖住的区间 [起点, 起点 + 体积)：各段的基址剥到同一个根之后最低的那个位置起。</summary>
    private static (long Start, long End)? CopiedRange(List<PieceStore> stores, IReadOnlyDictionary<int, SemanticExpression> definitions, int size)
    {
        long? start = null;
        foreach (var store in stores)
        {
            if (!FrameAddresses.TryFlatten(store.Base, definitions, null, chaseLoads: false, out _, out var rootOffset))
            {
                return null;
            }

            start = Math.Min(start ?? long.MaxValue, rootOffset + store.Offset);
        }

        return start is { } low ? (low, low + size) : null;
    }

    /// <param name="copied">
    /// 源是一颗值（局部）时整颗写盖住的区间：段与段之间对同一个目的根、落在这个区间之外的写不碍事——源是值，写内存改不了它；
    /// 目的那几个字节也没被碰（BodySphere.CollisionCastAll 在 `hit.Hit` 的几段之间写了 `hit.HitOrigin` 的 x、y）。
    /// </param>
    private static bool PiecesAreAdjacent(
        ImmutableArray<SemanticStatement> statements,
        List<PieceStore> stores,
        SemanticExpression storeBase,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Start, long End)? copied = null)
    {
        var indices = stores.Select(store => store.Index).ToHashSet();
        var first = indices.Min();
        var last = indices.Max();
        for (var index = first + 1; index < last; index++)
        {
            if (indices.Contains(index))
            {
                continue;
            }

            var statement = statements[index];
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                if (target is SemanticExpression.Local { Id: var id } && definitions.ContainsKey(id))
                {
                    continue;
                }

                if (SemanticDefinitions.StructurallyEqual(FieldRoot(target), storeBase))
                {
                    return false;
                }
            }

            if (statement is SemanticStatement.MemoryFence or SemanticStatement.Throw
                || (statement is SemanticStatement.StoreIntrinsic store
                    && !(copied is { } range && OutsideRange(store, storeBase, definitions, range)))
                || SemanticExpressionWalk.All(statement).Any(item =>
                    item is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.NewArray
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>这次写落在 <paramref name="root"/> 上、宽度已知、整段在 <paramref name="range"/> 之外。</summary>
    private static bool OutsideRange(
        SemanticStatement.StoreIntrinsic store,
        SemanticExpression root,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Start, long End) range)
    {
        if (store.Name is not ("store.unknown" or "store.compound")
            || store.Arguments.Length < 3
            || !SemanticConstants.TryInt64(store.Arguments[^1], out var displacement)
            || !FrameAddresses.TryFlatten(store.Arguments[^2], definitions, null, chaseLoads: false, out var written, out var rootOffset)
            || !SemanticDefinitions.StructurallyEqual(written, root)
            || StoredBytes(store) is not { } width)
        {
            return false;
        }

        var start = rootOffset + displacement;
        return start + width <= range.Start || start >= range.End;
    }

    /// <summary>写了几个字节：指令记下的宽度，没记就把各路值的标量宽度加起来（有一路说不清就不知道）。</summary>
    private static long? StoredBytes(SemanticStatement.StoreIntrinsic store)
    {
        if (store.AccessWidth > 0)
        {
            return store.AccessWidth;
        }

        long total = 0;
        foreach (var value in store.Arguments.Take(store.Arguments.Length - 2))
        {
            switch (value.Type)
            {
                case TypeConstraint.Float { Width: 32 or 64 } floating:
                    total += floating.Width / 8;
                    break;
                case TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer:
                    total += integer.Width / 8;
                    break;
                default:
                    return null;
            }
        }

        return total > 0 ? total : null;
    }

    /// <summary>
    /// 成对写的两路必须都属于这一组：只收了一路就把整条语句换掉，另一路的写就丢了。
    /// </summary>
    private static bool WholeStatements(
        ImmutableArray<SemanticStatement> statements,
        List<PieceStore> stores,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        foreach (var group in stores.GroupBy(store => store.Index))
        {
            var lanes = PieceStores(statements[group.Key], lookup, context)?.Count() ?? 0;
            if (group.Count() != lanes)
            {
                return false;
            }
        }

        return true;
    }

    private static SemanticExpression FieldRoot(SemanticExpression target)
    {
        var root = target;
        while (root is SemanticExpression.Field { Receiver: { } receiver })
        {
            root = receiver;
        }

        return root;
    }

    private static bool IsWholeValueSource(
        SemanticExpression source,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        source is SemanticExpression.Local or SemanticExpression.Field
            or SemanticExpression.Parameter or SemanticExpression.ArrayElement
        && source.Type is TypeConstraint.ManagedValue { Type: { } type }
        && lookup.UnboxedInstanceSize(type, context) is > 16;

    private static SemanticExpression.Local Aliased(
        SemanticExpression.Local stored,
        IReadOnlyDictionary<int, int> alias) =>
        alias.TryGetValue(stored.Id, out var via)
            ? stored with { Id = via }
            : stored;

    /// <summary>写的值可能是读段局部的单赋值拷贝（`v0#2 = v0#1`，栈临时被转发后留下的），顺着拷贝找到读段。</summary>
    private static int PieceRoot(
        SemanticExpression.Local stored,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var id = stored.Id;
        var seen = new HashSet<int>();
        while (seen.Add(id)
            && definitions.TryGetValue(id, out var definition)
            && definition is SemanticExpression.Local inner)
        {
            id = inner.Id;
        }

        return id;
    }

    /// <summary>
    /// 一条 store 里的各段：<c>store.unknown(v, D, off)</c> / <c>store.compound(v, D, off)</c>
    /// 一段；<c>stp</c> 的 <c>store.compound(a, b, D[, off])</c> 两段（<c>Lane</c> 0 / 1），
    /// 第二段的位移由调用方按第一段的宽度累加。<c>SingleCompound</c> 是单寄存器的 <c>str q</c>。
    /// </summary>
    private static IEnumerable<(SemanticExpression Value, SemanticExpression Base, long Offset, int Lane, bool SingleCompound, int Width)>? PieceStores(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        statement switch
        {
            SemanticStatement.StoreIntrinsic store => PieceStores(store),
            // 降层已经把这一段写收成了字段（`D.UpgradeWallPosition.z = v`）：按布局算回它在 D 里的偏移。
            // 值可以是源上同一段的字段读（读段局部被代进来了：`this.hit.m_Collider = t.m_Collider`，见 InlinePieceLoad）。
            SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: SemanticExpression.Local or SemanticExpression.Field } assign
                when FieldPiece(target, lookup, context) is var (root, offset, width)
                    && ObjectAddress(root, offset, lookup) is var (basis, at) =>
                [(assign.Value, basis, at, 0, false, width)],
            _ => null
        };

    private static IEnumerable<(SemanticExpression Value, SemanticExpression Base, long Offset, int Lane, bool SingleCompound, int Width)> PieceStores(
        SemanticStatement.StoreIntrinsic store)
    {
        if (store.Name is not ("store.unknown" or "store.compound"))
        {
            yield break;
        }

        var compound = store.Name == "store.compound";
        switch (store.Arguments)
        {
            case [var value, var address] when IsPieceValue(value):
                yield return (value, address, 0, 0, compound, 0);
                break;
            case [var value, var address, var displacement]
                when IsPieceValue(value) && SemanticConstants.TryInt64(displacement, out var offset):
                yield return (value, address, offset, 0, compound, 0);
                break;
            case [var first, var second, var address]
                when compound && IsPieceValue(first) && IsPieceValue(second) && !SemanticConstants.TryInt64(address, out _):
                yield return (first, address, 0, 0, false, 0);
                yield return (second, address, 0, 1, false, 0);
                break;
            case [var first, var second, var address, var displacement]
                when compound && IsPieceValue(first) && IsPieceValue(second) && SemanticConstants.TryInt64(displacement, out var pairOffset):
                yield return (first, address, pairOffset, 0, false, 0);
                yield return (second, address, pairOffset, 1, false, 0);
                break;
            // `stp x9, xzr, [x19, #0x28]`：第一路是拷贝的最后一段，第二路是后面那颗字段的清零。只有第一路是一段，
            // 第二路由并组时单独留下（见 KeptLane）。
            case [var first, _, var address, var displacement]
                when compound && KeptLaneValue(store) is not null && SemanticConstants.TryInt64(displacement, out var headOffset):
                yield return (first, address, headOffset, 0, false, 0);
                break;
            case [var first, _, var address]
                when compound && KeptLaneValue(store) is not null:
                yield return (first, address, 0, 0, false, 0);
                break;
        }
    }

    /// <summary>
    /// 写段的值：读段读进来的局部，或就地的一次读（单用的读被代入进了 store：
    /// <c>store.compound(load.compound(S, 0), load.compound(S, 16), D, 0)</c>）。
    /// </summary>
    private static bool IsPieceValue(SemanticExpression value) =>
        value is SemanticExpression.Local
        || value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [_, var displacement] }
            && SemanticConstants.TryInt64(displacement, out _);

    /// <summary>
    /// 成对写 <c>store.compound(a, b, D[, off])</c> 的第二路不是局部（<c>xzr</c> 的 0 常见）：它不是任何读段搬来的，
    /// 不能跟着第一路并进整颗拷贝。3 参形状只认常量第二路——<c>(v, arr, i)</c> 的数组元素写第二路是数组。
    /// </summary>
    private static SemanticExpression? KeptLaneValue(SemanticStatement.StoreIntrinsic store) =>
        store switch
        {
            { Name: "store.compound", Arguments: [var first, var second, _, var displacement] }
                when IsPieceValue(first) && !IsPieceValue(second) && SemanticConstants.TryInt64(displacement, out _) => second,
            { Name: "store.compound", Arguments: [var first, SemanticExpression.Constant second, var address] }
                when IsPieceValue(first) && !SemanticConstants.TryInt64(address, out _) => second,
            _ => null
        };

    /// <summary>
    /// 并组后留下的那一路：<c>stp</c> 两路同宽，第二路紧跟第一路这一段之后（位移加段宽），按单路写原样写回。
    /// </summary>
    private static SemanticStatement? KeptLane(SemanticStatement statement, PieceStore store) =>
        statement is SemanticStatement.StoreIntrinsic pair && KeptLaneValue(pair) is { } second
            ? new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [second, store.Base, Constant(store.Offset + store.Width, pair)],
                pair.Evidence)
            {
                AccessWidth = store.Width
            }
            : null;

    /// <summary>
    /// 读段与写段之间不能再改源、目的基址，也不能有调用。单赋值局部（SSA 名）的那次定义
    /// 不算改写——目的地址 `x23 = ptr.add(424, this)` 常常就算在两段之间。
    /// 夹着的 <c>store.*</c> 写到源上时拷贝看到的仍是之前那份值：记下它的位置，整颗写要排在它前面（<paramref name="overwrittenAt"/>）。
    /// </summary>
    private static bool IsStillValid(
        ImmutableArray<SemanticStatement> statements,
        int loadIndex,
        int storeIndex,
        SemanticExpression source,
        SemanticExpression storeBase,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int? overwrittenAt)
    {
        overwrittenAt = null;
        for (var index = loadIndex + 1; index < storeIndex; index++)
        {
            var statement = statements[index];
            if (statement is SemanticStatement.StoreIntrinsic overwrite
                && UnreadValueLocalStores.Destination(overwrite) is { } written
                && SemanticDefinitions.StructurallyEqual(written, source))
            {
                overwrittenAt ??= index;
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: var target, Value: var value })
            {
                if (target is SemanticExpression.Local { Id: var id } && definitions.ContainsKey(id))
                {
                    continue;
                }

                var root = FieldRoot(target);
                // 同一次拷贝里排在前面的另一段（`D.m_Collider = S.m_Collider` 先于成对写）：写的是目的地的另一段，S 没变。
                if (value is SemanticExpression.Field
                    && SemanticDefinitions.StructurallyEqual(FieldRoot(value), source)
                    && !SemanticDefinitions.StructurallyEqual(root, source))
                {
                    continue;
                }

                // 写目的端不改源——源是一颗值（局部）时；源是内存时目的端的写可能就落在它上面。
                if (SemanticDefinitions.StructurallyEqual(root, source)
                    || SemanticDefinitions.StructurallyEqual(root, storeBase) && source is not SemanticExpression.Local
                    || SemanticDefinitions.StructurallyEqual(target, source))
                {
                    return false;
                }
            }

            if (statement is SemanticStatement.MemoryFence or SemanticStatement.Throw
                || SemanticExpressionWalk.All(statement).Any(item =>
                    item is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.NewArray
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 整颗写挪到 <paramref name="overwrite"/> 之前还成立：每一段都读在那之前、每条写都是整条收走的，
    /// 目的基址在那之后没有定义或写入。
    /// </summary>
    private static bool CopyFitsBefore(
        ImmutableArray<SemanticStatement> statements,
        List<PieceStore> stores,
        int overwrite,
        SemanticExpression destinationRoot,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (stores.Any(store => store.Load.Index >= overwrite || KeptLane(statements[store.Index], store) is not null))
        {
            return false;
        }

        var baseLocals = stores
            .SelectMany(store => SemanticExpressionWalk.All(store.Base))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var first = stores.Min(store => store.Index);
        for (var index = overwrite + 1; index < first; index++)
        {
            switch (statements[index])
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } when baseLocals.Contains(id):
                case SemanticStatement.Assign { Target: var target } when SemanticDefinitions.StructurallyEqual(FieldRoot(target), destinationRoot):
                case SemanticStatement.StoreIntrinsic other when UnreadValueLocalStores.Destination(other) is { } written && SemanticDefinitions.StructurallyEqual(written, destinationRoot):
                    return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 除单赋值定义之外还可能被写到的局部：字段写的根、store 的基址、调用的接收者、
    /// 按引用交出去的实参、进了未解析调用 / 指针算术的局部。跨块读段只信没被写过的 S。
    /// </summary>
    private static HashSet<int> WrittenLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var written = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    when !definitions.ContainsKey(local.Id):
                    written.Add(local.Id);
                    break;
                case SemanticStatement.Assign { Target: var target } when target is not SemanticExpression.Local:
                    if (FieldRoot(target) is SemanticExpression.Local fieldRoot)
                    {
                        written.Add(fieldRoot.Id);
                    }

                    break;
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var argument in store.Arguments.Skip(store.Arguments.Length >= 3 ? store.Arguments.Length - 2 : 1))
                    {
                        MarkAddressRoot(argument, definitions, written);
                    }

                    break;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Call call:
                        if (call.Receiver is SemanticExpression.Local receiver)
                        {
                            written.Add(receiver.Id);
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            var byRef = call.ParameterTypes.IsDefaultOrEmpty
                                || index >= call.ParameterTypes.Length
                                || call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                                    or TypeConstraint.NativePointer;
                            if (byRef)
                            {
                                MarkAddressRoot(call.Arguments[index], definitions, written);
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: { } name } intrinsic
                        when name.StartsWith("call.", StringComparison.Ordinal)
                            || name.StartsWith("ptr.", StringComparison.Ordinal)
                            || name.StartsWith("arm64.", StringComparison.Ordinal):
                        foreach (var argument in intrinsic.Arguments)
                        {
                            MarkAddressRoot(argument, definitions, written);
                        }

                        break;
                }
            }
        }

        return written;
    }

    private static void MarkAddressRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> written)
    {
        if (FrameAddresses.TryFlatten(expression, definitions, null, chaseLoads: false, out var root, out _)
            && root is SemanticExpression.Local local)
        {
            written.Add(local.Id);
        }
    }

    private static int? WidthOf(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        _ => null
    };

    private static SemanticExpression Constant(long value, SemanticStatement evidence) =>
        new SemanticExpression.Constant(
            value,
            new TypeConstraint.Integer(64, Signedness.Unknown, evidence.Evidence),
            evidence.Evidence);
}
