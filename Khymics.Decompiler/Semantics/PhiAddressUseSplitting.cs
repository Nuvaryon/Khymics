using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record PhiAddressUseSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// 撤销 clang 的公共语句下沉，<see cref="PhiAddressLoadSplitting"/> 管读，这里管写和调用：几个来路块各自算出一个地址
/// （各自帧上的临时 <c>sp+0xf0</c> / <c>sp+0xc0</c>、各自数组的元素 <c>ptr.add(items, size &lt;&lt; 1)</c>），汇合块里只做一次
/// <c>op_Implicit(φ)</c>（GetTaskValue 两个分支各拷一颗 40 字节的 ObscuredDouble 再共用一次转换）/
/// <c>strh w9, [φ, #0x20]</c>（RTLFixerTool 的 switch 里每个 case 内联一次 <c>List&lt;char&gt;.Add</c>，元素写下沉到汇合块）。
/// φ 既不是哪一格帧变量也不是哪个数组元素，帧恢复和元素折叠都解不出来。
/// 把这一句复制到每个来路块末尾、φ 换成那条路上算出的地址，汇合块里删掉。
///
/// 条件全部来自控制流与数据流：φ 只被这一句用到（下沉的是一串时——一颗值按 lane 分两次 <c>str</c>——连同紧跟着它、同样经这个地址的那几句）；
/// 每个来路块恰好给它赋一次值、只通向汇合块（经空跳板也算）；
/// 这一句是汇合块的第一句；来路块里那次赋值之后不再改写它读到的局部；方法里没有跳转表、汇合块不是异常落地点。
/// 复制过去的那句里，<c>ptr.add(arr, i &lt;&lt; k)[c]</c>（降层把下沉的元素地址当成了数组）按元素体积还原成 <c>arr[i + c]</c>。
/// </summary>
public static class PhiAddressUseSplitting
{
    /// <summary>IL2CPP_TRACE_PHIUSE=1：每个候选汇合块打一行（拆了 / 为什么没拆）。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHIUSE") == "1";

    public static PhiAddressUseSplittingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var ids = blocks.Keys.ToHashSet();
        var predecessors = new Dictionary<int, List<int>>();
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            // switch 跳转表的 case 目标也是前驱关系的一部分；认不出的间接分支意味着有前驱看不见，整方法不做。
            if (SemanticJumpTables.Targets(block, jumpTables, ids) is not { } jumps)
            {
                return new PhiAddressUseSplittingResult(method, 0);
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block).Concat(jumps).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                exceptionTargets.UnionWith(block.ExceptionSuccessors);
            }
        }

        // 每搬一次都按当前的块重数用处和赋值点：搬过去的句子在来路块里多出赋值，汇合块搬空之后成了跳板，
        // 下一个汇合块的来路和 φ 的赋值点都跟着变了。
        var current = new Dictionary<int, SemanticBlock>(blocks);
        SemanticBlock Current(int id) => current[id];
        var uses = new Dictionary<int, int>();
        var useBlocks = new Dictionary<int, HashSet<int>>();
        var defBlocks = new Dictionary<int, HashSet<int>>();
        var definitions = new Dictionary<int, List<(int Block, int Index)>>();
        ReachingDefinitions? flow = null;
        ReachingDefinitions Flow() => flow ??= new ReachingDefinitions(WithBlocks(method, method.Blocks.Select(block => current[block.Id])));
        void Scan()
        {
            flow = null;
            uses.Clear();
            useBlocks.Clear();
            defBlocks.Clear();
            definitions.Clear();
            foreach (var block in method.Blocks.Select(block => current[block.Id]))
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
                    if (target is not null)
                    {
                        if (!definitions.TryGetValue(target.Id, out var list))
                        {
                            list = [];
                            definitions[target.Id] = list;
                        }

                        list.Add((block.Id, index));
                        if (!defBlocks.TryGetValue(target.Id, out var defs))
                        {
                            defs = [];
                            defBlocks[target.Id] = defs;
                        }

                        defs.Add(block.Id);
                    }

                    // GC 写屏障（`il2cpp.write_barrier(addr, val)`）没有源码值语义，后续会被 BoundHelperFolding 删掉。
                    // 它读一下 φ 地址局部不该把前面真正经这个 φ 的写入挡住不拆（拆分并不删来路块里对 φ 局部的定义，屏障仍合法）。
                    if (IsWriteBarrier(statement))
                    {
                        continue;
                    }

                    foreach (var item in SemanticExpressionWalk.All(statement))
                    {
                        if (item is SemanticExpression.Local local && !ReferenceEquals(item, target))
                        {
                            uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                            if (!useBlocks.TryGetValue(local.Id, out var readers))
                            {
                                readers = [];
                                useBlocks[local.Id] = readers;
                            }

                            readers.Add(block.Id);
                        }
                    }
                }
            }
        }

        Scan();
        var context = method.Method.DeclaringType;
        var split = 0;
        // 汇合块整块搬空之后（见 SunkBody），它后面那一块的来路才数得出来：那一块排在前面时这一轮已经看过了，再看一轮。
        var emptied = true;
        for (var round = 0; round < 4 && emptied; round++)
        {
        emptied = false;
        foreach (var join in method.Blocks)
        {
            if (exceptionTargets.Contains(join.Id)
                || PhiAddressLoadSplitting.Sources(join.Id, current, predecessors, exceptionTargets, throughJoins: true) is not { Count: >= 2 } incoming
                // 复制品放在来路块的 goto 之前：来路块必须以一条无条件跳转收尾。
                || incoming.Any(source => current[source].Statements is not [.., SemanticStatement.Branch]))
            {
                if (Trace && predecessors.TryGetValue(join.Id, out var direct) && direct.Count >= 2)
                {
                    Console.Error.WriteLine($"[phiuse] B{join.Id} 来路不成：preds={string.Join(",", direct)} sources={string.Join(",", PhiAddressLoadSplitting.Sources(join.Id, current, predecessors, exceptionTargets, throughJoins: true) ?? [])}");
                }

                continue;
            }

            // 一次只搬汇合块的第一句；搬完再看下一句（它们原样按序执行在来路块末尾）。
            for (var guard = 0; guard < 8; guard++)
            {
                var statements = Current(join.Id).Statements;
                var first = statements.IsDefaultOrEmpty ? null : statements[0];
                // 各条来路上算出来的是同一个地址：这一句不是被下沉的公共语句，不抄到各路——就在原地读那个地址。留着 φ 局部的话它有几处赋值，
                // 后面按单一定义认帧地址的趟都看不穿（Newtonsoft JValue.Operation：装箱 BigInteger 的 `box(klass, x1, …)`，x1 在两条来路上
                // 各 `add x1, sp, #8` 一遍——帧上那颗临时量认不出来，栈保护的存取和 decimal 的 lane 一串都成了残留）。
                if (first is not null
                    && Movable(first)
                    && ChooseAddress(first, (join.Id, 0), incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, Flow, common: true) is var (shared, same))
                {
                    var definition = same.Values.First();
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[phiuse] B{join.Id} 各路同一个地址，原地读：{SemanticDump.Statement(first)}");
                    }

                    current[join.Id] = Current(join.Id) with
                    {
                        Statements = statements.SetItem(0, SemanticExpressionMap.Map(
                            OnBaseAndDisplacement(first, shared.Id, definition),
                            expression => expression is SemanticExpression.Local { Id: var id } && id == shared.Id
                                ? definition
                                : expression is SemanticExpression.ArrayElement element
                                    ? NormalizeInteriorElement(element, lookup, context)
                                    : expression))
                    };
                    Scan();
                    split++;
                    continue;
                }

                if (first is not null
                    && Movable(first)
                    && ChooseAddress(first, (join.Id, 0), incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, Flow, following: statements.Skip(1)) is null
                    && (SunkPrefix(statements, join.Id, incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, Flow)
                        ?? SunkBody(statements, join.Id, incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, exceptionTargets, Flow)) is { } prefix)
                {
                    emptied |= prefix == statements.Length - 1;
                    // 下沉的不止经 φ 的那一句：先是给它算值的几句（PrepareRay 三路各写 `raycastDistance[x] = num2 + 某个 extents`，
                    // 汇合块里先 `v = num2 + φ(extents)` 再 `str v, [φ, #32]`）。这几句原样搬到各来路块末尾——每条路照样各执行
                    // 一次、次序不变——下一轮再拆经 φ 的那一句。
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[phiuse] B{join.Id} 先搬 {prefix} 句到 {string.Join(",", incoming)}：{SemanticDump.Statement(first)}");
                    }

                    foreach (var source in incoming)
                    {
                        var block = Current(source);
                        var body = block.Statements;
                        var inserted = SubstituteBlockAddressDefs(statements.Take(prefix), body, lookup, context);
                        current[source] = block with { Statements = body.InsertRange(body.Length - 1, inserted) };
                    }

                    current[join.Id] = Current(join.Id) with { Statements = statements.RemoveRange(0, prefix) };
                    Scan();
                    continue;
                }

                if (first is null
                    || !Movable(first)
                    || ChooseAddress(first, (join.Id, 0), incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, Flow, following: statements.Skip(1)) is not { } chosen)
                {
                    // (1) 若首句无法搬动（例如被汇合块条件跳转读走的纯字段读 `x9 = obj._aligment`），但紧跟其后的 `store.unknown(v, φ)`
                    //     不依赖前面这几句、且前面这几句都是不与写目标别名的纯局部读/计算，可直接越过前导纯读将 `store.unknown` 拆回各来路块。
                    if (TryHoistIndependentStore(statements, join.Id, incoming, uses, useBlocks, defBlocks, definitions, Current, predecessors, Flow) is var (storeIndex, hoistedAddress, hoistedReaching))
                    {
                        var hoistedStmt = statements[storeIndex];
                        var hoistedOthers = OtherPhis(hoistedStmt, hoistedAddress, incoming, uses, definitions, Current, predecessors, Flow);
                        if (Trace)
                        {
                            Console.Error.WriteLine($"[phiuse] B{join.Id} 越过前导纯读拆第 {storeIndex} 句到 {string.Join(",", incoming)}：{SemanticDump.Statement(hoistedStmt)}");
                        }

                        foreach (var source in incoming)
                        {
                            var block = Current(source);
                            var definition = hoistedReaching[source];
                            var copy = SemanticExpressionMap.Map(
                                OnBaseAndDisplacement(hoistedStmt, hoistedAddress.Id, definition),
                                expression => expression is SemanticExpression.Local { Id: var id } && id == hoistedAddress.Id
                                    ? definition
                                    : expression is SemanticExpression.Local { Id: var other } && hoistedOthers.TryGetValue(other, out var perSource)
                                        ? perSource[source]
                                        : expression is SemanticExpression.ArrayElement element
                                            ? NormalizeInteriorElement(element, lookup, context)
                                            : expression);
                            var body = block.Statements;
                            current[source] = block with { Statements = body.Insert(body.Length - 1, copy) };
                        }

                        current[join.Id] = Current(join.Id) with { Statements = statements.RemoveAt(storeIndex) };
                        Scan();
                        split++;
                        continue;
                    }

                    // (2) 尾合并的读-改-写回写：多条来路各自经同一个 φ 地址读回并算出新值（`B46: v = *p - h; goto B49`、`B48: v = h + *p; goto B49`），
                    //     汇合块里只剩共用的回写（`B49: *p = v; goto B50`）。把回写复制回各来路块末尾后，各来路块内的读+写自成一体，下一轮即可各自沿 φ 的上游定义拆开。
                    if (first is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } sharedStore
                        && statements.Length == 2
                        && statements[1] is SemanticStatement.Branch
                        && TrySharedStoreLocal(sharedStore, incoming, definitions, Current) is { } sharedPhi
                        && !HasLaterReachableUse(sharedPhi.Id, (join.Id, 0), 0, useBlocks, defBlocks, Current))
                    {
                        if (Trace)
                        {
                            Console.Error.WriteLine($"[phiuse] B{join.Id} 尾合并回写上提至 {string.Join(",", incoming)}：{SemanticDump.Statement(sharedStore)}");
                        }

                        foreach (var source in incoming)
                        {
                            var block = Current(source);
                            var body = block.Statements;
                            current[source] = block with { Statements = body.Insert(body.Length - 1, sharedStore) };
                        }

                        current[join.Id] = Current(join.Id) with { Statements = statements.RemoveAt(0) };
                        emptied = true;
                        Scan();
                        split++;
                        continue;
                    }

                    if (Trace && first is not null)
                    {
                        Console.Error.WriteLine($"[phiuse] B{join.Id} 不拆：{SemanticDump.Statement(first)}");
                    }

                    break;
                }

                if (Trace)
                {
                    Console.Error.WriteLine($"[phiuse] B{join.Id} 拆到 {string.Join(",", incoming)}：{SemanticDump.Statement(first)}");
                }

                var (address, reaching) = chosen;
                // 同一句里别的 φ（每条来路各给它一份、只在这里用）一并按来路换掉：SurfaceGenerator 里三路共用一次
                // `WriteTris(ref φ1, ref φ2, …)`，φ2 是 TS_Mesh.triangles 的地址（拆的依据），φ1 是 this.surfaceTris / this.wallTris
                // 的地址——只换 φ2 的话，各路的调用仍读同一个三路赋值的 φ1，ref 字段就认不出来了。
                var others = OtherPhis(first, address, incoming, uses, definitions, Current, predecessors, Flow);
                foreach (var source in incoming)
                {
                    var block = Current(source);
                    var definition = reaching[source];
                    var copy = SemanticExpressionMap.Map(
                        OnBaseAndDisplacement(first, address.Id, definition),
                        expression => expression is SemanticExpression.Local { Id: var id } && id == address.Id
                            ? definition
                            : expression is SemanticExpression.Local { Id: var other } && others.TryGetValue(other, out var perSource)
                                ? perSource[source]
                                : expression is SemanticExpression.ArrayElement element
                                    ? NormalizeInteriorElement(element, lookup, context)
                                    : expression);
                    var body = block.Statements;
                    current[source] = block with { Statements = body.Insert(body.Length - 1, copy) };
                }

                current[join.Id] = Current(join.Id) with { Statements = statements.RemoveAt(0) };
                Scan();
                split++;
            }
        }
        }

        if (split == 0)
        {
            return new PhiAddressUseSplittingResult(method, 0);
        }

        return new PhiAddressUseSplittingResult(WithBlocks(method, method.Blocks.Select(block => current[block.Id])), split);
    }

    private static SemanticMethod WithBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
    {
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in blocks)
        {
            result.AddBlock(block);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return result;
    }

    private static bool Movable(SemanticStatement? statement) =>
        statement is SemanticStatement.Assign or SemanticStatement.Expression or SemanticStatement.StoreIntrinsic
        && !SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Lambda);

    /// <summary>
    /// 汇合块开头几句是无法搬动（例如被条件跳转读走）的纯读/计算，紧随其后的 <c>store.unknown(v, φ)</c>
    /// 不依赖前导各句的结果且不与前导字段读别名时，允许越过前导纯句直接把该写拆回各来路块。
    /// </summary>
    private static (int Index, SemanticExpression.Local Address, Dictionary<int, SemanticExpression> Reaching)? TryHoistIndependentStore(
        ImmutableArray<SemanticStatement> statements,
        int join,
        List<int> incoming,
        Dictionary<int, int> uses,
        Dictionary<int, HashSet<int>> useBlocks,
        Dictionary<int, HashSet<int>> defBlocks,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        Func<ReachingDefinitions> flow)
    {
        var definedByPrefix = new HashSet<int>();
        var prefixValueLocalBases = new HashSet<int>();
        var prefixReadsHeap = false;
        var maxIndex = Math.Min(MaximumSunkStatements, statements.Length - 1);
        for (var index = 0; index < maxIndex; index++)
        {
            var statement = statements[index];
            if (index > 0
                && statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" }
                && ChooseAddress(statement, (join, index), incoming, uses, useBlocks, defBlocks, definitions, current, predecessors, flow, following: statements.Skip(index + 1)) is var (address, reaching)
                && !definedByPrefix.Contains(address.Id)
                && !SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(l => definedByPrefix.Contains(l.Id))
                && !reaching.Values.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Any(l => definedByPrefix.Contains(l.Id))
                && !PrefixesMayAlias(prefixReadsHeap, prefixValueLocalBases, reaching.Values))
            {
                return (index, address, reaching);
            }

            // 仅允许越过无副作用的纯局部赋值（不含调用、未知加载、解引用、静态字段读或存储）；字段读做保守别名检查。
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target, Value: var value }
                || !IsPurePrefixValue(value, prefixValueLocalBases, ref prefixReadsHeap))
            {
                return null;
            }

            definedByPrefix.Add(target.Id);
        }

        return null;
    }

    private static bool IsPurePrefixValue(
        SemanticExpression expression,
        HashSet<int> valueLocalBases,
        ref bool readsHeap)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            switch (node)
            {
                case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    or SemanticExpression.Lambda or SemanticExpression.ArrayElement
                    or SemanticExpression.Dereference or SemanticExpression.Await or SemanticExpression.StackAlloc:
                    return false;
                case SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }:
                case SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }:
                    return false;
                case SemanticExpression.RuntimeIntrinsic { Name: not ("ssa.select" or "cselect") }:
                    return false;
                case SemanticExpression.Field { IsStatic: true }:
                    readsHeap = true;
                    break;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    var root = receiver;
                    while (root is SemanticExpression.Field { Receiver: { } outer })
                    {
                        root = outer;
                    }

                    if (root is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } localValueBase)
                    {
                        valueLocalBases.Add(localValueBase.Id);
                    }
                    else if (root is SemanticExpression.Local or SemanticExpression.Parameter)
                    {
                        // 堆对象引用局部/形参之间可能任意别名（如 `a.f` 与 `b + off`），统一按堆读处理。
                        readsHeap = true;
                    }
                    else
                    {
                        return false;
                    }

                    break;
            }
        }

        return true;
    }

    private static bool PrefixesMayAlias(
        bool prefixReadsHeap,
        HashSet<int> prefixValueLocalBases,
        IEnumerable<SemanticExpression> storeAddresses)
    {
        if (!prefixReadsHeap && prefixValueLocalBases.Count == 0)
        {
            return false;
        }

        // 前导含堆/静态字段读时，任意可能指向堆的 store 均不得越过它提前执行（`x = a.f; *b = v;` 中 a 与 b 可别名）。
        if (prefixReadsHeap)
        {
            return true;
        }

        foreach (var addr in storeAddresses)
        {
            var hasKnownBase = false;
            foreach (var node in SemanticExpressionWalk.All(addr))
            {
                if (node is SemanticExpression.Local local)
                {
                    hasKnownBase = true;
                    if (prefixValueLocalBases.Contains(local.Id))
                    {
                        return true;
                    }
                }
                else if (node is SemanticExpression.Parameter)
                {
                    hasKnownBase = true;
                }
            }

            if (!hasKnownBase)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 尾合并写语句 <c>store.unknown(v, φ[, off])</c> 指向一个多定义地址局部 φ，且所有直接来路块均读取 φ
    /// 而不重定义 φ（典型如 <c>B46: v = *p - h; goto B49</c> 与 <c>B48: v = h + *p; goto B49</c> 共用 <c>B49: *p = v</c>）。
    /// </summary>
    private static SemanticExpression.Local? TrySharedStoreLocal(
        SemanticStatement.StoreIntrinsic store,
        List<int> incoming,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current)
    {
        if (incoming.Count is < 2 or > 4)
        {
            return null;
        }

        var valueCount = store.Name == "store.compound" && store.Arguments.Length >= 4
            ? 2
            : store.Name == "store.compound" && store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out _)
                ? 2
                : 1;
        if (store.Arguments.Length < valueCount + 1
            || store.Arguments[valueCount] is not SemanticExpression.Local address
            || !definitions.TryGetValue(address.Id, out var sites)
            || sites.Count < 2)
        {
            return null;
        }

        var incomingSet = incoming.ToHashSet();
        if (sites.Any(site => incomingSet.Contains(site.Block)))
        {
            return null;
        }

        foreach (var source in incoming)
        {
            var readsAddress = current(source).Statements
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Any(local => local.Id == address.Id);
            if (!readsAddress)
            {
                return null;
            }
        }

        return address;
    }

    /// <summary>
    /// 汇合块开头几句（最多 3 句）之后紧跟一句拆得开的经 φ 用处时，这几句的条数。它们都要能原样搬（不含控制流、lambda），
    /// 而且不改写那个 φ、也不改写各来路上地址式读到的局部：搬到来路块末尾后，地址式在 φ 用处那一点的值不变。
    /// 汇合块以条件跳转 / 返回收尾、又读这几句赋的值时不搬（PrepareRay 的 <c>nzcv = x compare 1</c>）：
    /// 搬走只会把同一块里的比较和跳转拆开，换来一个各路赋值的 φ。
    /// </summary>
    private static int? SunkPrefix(
        ImmutableArray<SemanticStatement> statements,
        int join,
        List<int> incoming,
        Dictionary<int, int> uses,
        Dictionary<int, HashSet<int>> useBlocks,
        Dictionary<int, HashSet<int>> defBlocks,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        Func<ReachingDefinitions> flow)
    {
        for (var prefix = 1; prefix <= MaximumSunkStatements && prefix < statements.Length; prefix++)
        {
            if (!Movable(statements[prefix - 1]))
            {
                return null;
            }

            if (!Movable(statements[prefix])
                || ChooseAddress(statements[prefix], (join, prefix), incoming, uses, useBlocks, defBlocks, definitions, current, predecessors, flow, following: statements.Skip(prefix + 1)) is not var (address, reaching))
            {
                continue;
            }

            var protectedLocals = reaching.Values
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Append(address.Id)
                .ToHashSet();
            var terminator = statements[^1];
            if (terminator is not SemanticStatement.Branch)
            {
                protectedLocals.UnionWith(SemanticExpressionWalk.All(terminator).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }

            return statements.Take(prefix).Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && protectedLocals.Contains(target.Id))
                ? null
                : prefix;
        }

        return null;
    }

    /// <summary>
    /// 经 φ 的那次写 <c>store.unknown(v, φ[, d])</c>，这条来路上 φ 是「基址 + 常数」（<c>add x20, x8, #0x50</c>）：写成访存的规范式
    /// <c>store.unknown(v, 基址, 常数 + d)</c>，和不经 φ 时降层出来的一样。留成 <c>store.unknown(v, ptr.add(80, x8))</c> 的话，
    /// 两寄存器值的两格写（<c>str x0, [x20]; str x1, [x21]</c>）对不上「同一基址、位移差 8」，合不成一次整颗写，第二格里除首字段之外的字段就丢了。
    /// </summary>
    private static SemanticStatement OnBaseAndDisplacement(SemanticStatement statement, int address, SemanticExpression definition)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
        {
            return statement;
        }

        var valueCount = store.Name == "store.compound" ? 2 : 1;
        if (store.Arguments.Length < valueCount + 1
            || store.Arguments.Length > valueCount + 2
            || store.Arguments[valueCount] is not SemanticExpression.Local { Id: var written }
            || written != address)
        {
            return statement;
        }

        var existingOffset = store.Arguments.Length == valueCount + 2 ? store.Arguments[valueCount + 1] : null;
        if (existingOffset is not null && !SemanticConstants.TryInt64(existingOffset, out _))
        {
            return statement;
        }

        for (var i = 0; i < valueCount; i++)
        {
            if (SemanticExpressionWalk.All(store.Arguments[i]).Any(item => item is SemanticExpression.Local { Id: var id } && id == address))
            {
                return statement;
            }
        }

        // 基址还没有引用类型时，同一条 add 降层成的是普通加法（`x8 = 32 + x9`）。
        if (definition switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } => (first, second),
                SemanticExpression.Binary { Operator: "+" } sum => (sum.Left, sum.Right),
                _ => ((SemanticExpression, SemanticExpression)?)null
            } is not var (left, right))
        {
            return statement;
        }

        var (basis, constant) = SemanticConstants.TryInt64(left, out _) ? (right, left) : (left, right);
        // 基址得是一个值（局部、形参、读出来的字段）：本身还是地址运算的（元素地址 `ptr.add(items, size << 1)` 再加数组头）留给元素折叠按原样认。
        if (!SemanticConstants.TryInt64(constant, out var offset)
            || basis is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field))
        {
            return statement;
        }

        var extra = existingOffset is not null && SemanticConstants.TryInt64(existingOffset, out var more) ? more : 0;
        var combinedOffset = extra == 0
            ? constant
            : new SemanticExpression.Constant(offset + extra, constant.Type, constant.Evidence);
        var nextArgs = ImmutableArray.CreateBuilder<SemanticExpression>(valueCount + 2);
        for (var i = 0; i < valueCount; i++)
        {
            nextArgs.Add(store.Arguments[i]);
        }

        nextArgs.Add(basis);
        nextArgs.Add(combinedOffset);
        return store with { Arguments = nextArgs.ToImmutable() };
    }

    /// <summary>
    /// 跟着经 φ 的用处一起搬到来路块的句子，最多这么多句。搬过去只是撤销尾合并（每条路照样各执行一次、次序不变），限的是复制的代码量：
    /// 读改写两个分量（advanced-platformer-2d APCharacterController.AddImpulse：两条路各取 `.x`、`.y` 的地址，汇合后读回两路、各加一次、写回）
    /// 前缀就有 4 句；以前限 3 句，写回留在汇合处，φ 地址局部随后被当成一颗值，经它的写被当成给局部写删掉（x 的更新静默丢了）。
    /// </summary>
    private const int MaximumSunkStatements = 8;

    /// <summary>
    /// 汇合块整块（最多 3 句）都是给后面算值的，经 φ 的用处在它唯一的直线后继的开头——调用把块切开了：
    /// <c>B14: v = op_Decrement(φ 读出的值); goto B15</c>，<c>B15: str v, [φ]</c>（g3 ShopManager.ApplyDaily 两个分支各取一个
    /// ObscuredInt 字段的地址，汇合后读、减一、写回）。整块原样搬到各来路块末尾，汇合块成了空跳板，后继的来路就是这些来路块，
    /// 写回那一句照常拆开。不搬的话写回留在汇合后面、经 φ 写不到任何一个字段上，最后连同 φ 一起被当成没人读的局部删掉（减了个寂寞）。
    /// 条件与 <see cref="SunkPrefix"/> 相同：这几句都能原样搬，不改写那个 φ、也不改写各来路上地址式读到的局部。
    /// </summary>
    private static int? SunkBody(
        ImmutableArray<SemanticStatement> statements,
        int join,
        List<int> incoming,
        Dictionary<int, int> uses,
        Dictionary<int, HashSet<int>> useBlocks,
        Dictionary<int, HashSet<int>> defBlocks,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        HashSet<int> exceptionTargets,
        Func<ReachingDefinitions> flow)
    {
        var body = statements.Length - 1;
        if (body < 1
            || body > MaximumSunkStatements
            || statements[^1] is not SemanticStatement.Branch
            || !statements.Take(body).All(Movable)
            || SemanticReachability.StatementSuccessors(current(join)).Distinct().ToArray() is not [var immediateNext]
            || immediateNext == join
            || exceptionTargets.Contains(immediateNext))
        {
            return null;
        }

        // 跳过 join 后面串联的空无条件跳板块（如 B310 -> B179(goto B302) -> B302(goto B180) -> B180(ParseEntryFromBuffer)）。
        var next = immediateNext;
        var lastHop = join;
        var hopVisited = new HashSet<int> { join, next };
        while (current(next).Statements is [SemanticStatement.Branch { TargetBlock: var hop }]
            && !exceptionTargets.Contains(hop)
            && hopVisited.Add(hop))
        {
            lastHop = next;
            next = hop;
        }

        if (!predecessors.TryGetValue(next, out var entries)
            || current(next).Statements is not [var use, ..]
            || !Movable(use))
        {
            return null;
        }

        if (entries is [var only] && only == lastHop && lastHop == join)
        {
            if (ChooseAddress(use, (next, 0), incoming, uses, useBlocks, defBlocks, definitions, current, predecessors, flow, following: current(next).Statements.Skip(1)) is not var (address, reaching))
            {
                return null;
            }

            var protectedLocals = reaching.Values
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Append(address.Id)
                .ToHashSet();
            return statements.Take(body).Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && protectedLocals.Contains(target.Id)
                || SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local read && read.Id == address.Id))
                ? null
                : body;
        }

        // 嵌套汇合（{B196, B202} → B310 → [空跳板]* → B180）：B310 只含纯局部拷贝（SSA φ 拷贝），B180 还有其它直接前驱，
        // 且 B180 首句使用的地址 φ 在 B310 的各来路（B196 / B202）上分别赋了不同地址（如 sp+40 / sp+44）。
        // 把 B310 的纯拷贝搬进 B196 / B202，B310 变成空跳板，下一轮 B180 就能经 B310 看见所有真正来路并整句拆分。
        if (!entries.Contains(lastHop)
            || !statements.Take(body).All(static stmt => stmt is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
            }))
        {
            return null;
        }

        var useTarget = use is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
        foreach (var local in SemanticExpressionWalk.All(use).OfType<SemanticExpression.Local>())
        {
            if (ReferenceEquals(local, useTarget)
                || !definitions.TryGetValue(local.Id, out var sites)
                || sites.Count < incoming.Count
                || statements.Take(body).Any(stmt => stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } && t.Id == local.Id))
            {
                continue;
            }

            var reaching = new Dictionary<int, SemanticExpression>();
            foreach (var source in incoming)
            {
                if (Reaching(local.Id, source, sites, definitions, current, predecessors, flow) is not { } found)
                {
                    break;
                }

                reaching[source] = found;
            }

            if (reaching.Count != incoming.Count || SameOnEveryPath(reaching))
            {
                continue;
            }

            var protectedLocals = reaching.Values
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(item => item.Id)
                .Append(local.Id)
                .ToHashSet();
            if (!statements.Take(body).Any(stmt => stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } && protectedLocals.Contains(t.Id)))
            {
                return body;
            }
        }

        return null;
    }

    /// <summary>每条来路上的地址式都是同一个式子。</summary>
    private static bool SameOnEveryPath(Dictionary<int, SemanticExpression> reaching)
    {
        SemanticExpression? first = null;
        foreach (var address in reaching.Values)
        {
            first ??= address;
            if (!SemanticDefinitions.StructurallyEqual(first, address))
            {
                return false;
            }
        }

        return first is not null;
    }

    /// <summary>
    /// 这一句里经 φ 用到的那个地址局部：只在这里用一次；每条来路上恰好赋它一次（赋的是地址运算），那次赋值在来路块里，
    /// 或在来路块上方一串单前驱单后继的块里（φ 拷贝的边块 `x1 = x1#4008; goto` 夹在中间）；赋值之后到来路块末尾不再改写地址里读到的局部。
    /// 返回那个局部和每条来路上的地址式。<paramref name="common"/>：要的是各条来路算出同一个地址式的那种（否则要各路不同的）。
    /// </summary>
    /// <param name="following">
    /// 同一块里排在这一句后面的句子。下沉的经常不止一句——一颗值按 lane 分两次写（<c>str s0, [φ, #4]; str s1, [φ, #8]</c>）、
    /// 先写值再写长度——紧跟着的、同样搬得动的几句也经这个地址时，它们一并算作「只在这里用」：这一句搬走之后轮到它们。
    /// 这时地址式不能读内存：前一句搬到来路上是一次写，后一句的地址要在它之后再求一遍。
    /// </param>
    private static (SemanticExpression.Local Address, Dictionary<int, SemanticExpression> Reaching)? ChooseAddress(
        SemanticStatement statement,
        (int Block, int Index) at,
        List<int> incoming,
        Dictionary<int, int> uses,
        Dictionary<int, HashSet<int>> useBlocks,
        Dictionary<int, HashSet<int>> defBlocks,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        Func<ReachingDefinitions> flow,
        bool common = false,
        IEnumerable<SemanticStatement>? following = null)
    {
        var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
        foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
        {
            var followingCounts = following is null
                ? []
                : following.Select(next => UsesThrough(next, local.Id)).TakeWhile(count => count > 0).ToArray();
            var together = followingCounts.Sum();
            if (ReferenceEquals(local, target)
                || !definitions.TryGetValue(local.Id, out var sites)
                || sites.Count < incoming.Count)
            {
                continue;
            }

            // 沿汇聚块往下不再有经此 φ 的非写屏障用处（别的互不相交的分支若因为共用一条尾合并的 write_barrier 沾上同一个局部号，
            // 或某个前驱边块里顺手把同一地址抄给了下游局部，只要从本汇聚块往下走不到，就不影响把这一句拆到各来路块里）。
            var soleAlongJoin = uses.GetValueOrDefault(local.Id) == 1 + together
                || (UsesThrough(statement, local.Id) == 1
                    && !HasLaterReachableUse(local.Id, at, followingCounts.Length, useBlocks, defBlocks, current));
            if (!soleAlongJoin)
            {
                continue;
            }

            var reaching = new Dictionary<int, SemanticExpression>();
            foreach (var source in incoming)
            {
                if (Reaching(local.Id, source, sites, definitions, current, predecessors, flow) is not { } found)
                {
                    break;
                }

                reaching[source] = found;
            }

            // 各条来路上算出来的是同一个地址（每路各 `add x21, sp, #32` 一遍）：那不是被下沉的公共语句，不拆（调用方在原地把地址代进去）。
            // 拆了只是把它（连同跟着搬的汇合块）在每条来路上各抄一份：汇合的值成了各臂各写一次（AnyRPG SaveActionButtonNodeSaveData 的
            // `DisplayName = c ? string.Empty : x.ResourceName` 成了 if / else 两句、对象初始化器收不成），汇合块里的调用被抄成几份
            // （trench LTDescr.setColor 的 lambda：foreach 收尾的 `enumerator as IDisposable` 抄成四份，foreach 没了）。
            if (reaching.Count == incoming.Count
                && SameOnEveryPath(reaching) == common
                && (together == 0 || !reaching.Values.Any(address => SemanticExpressionWalk.All(address).Any(item => item is SemanticExpression.Field))))
            {
                return (local, reaching);
            }
        }

        return null;
    }

    private static bool IsWriteBarrier(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.WriteBarrier }
        };

    /// <summary>从 <paramref name="at"/> 紧跟着的 <paramref name="followingCount"/> 句之后往下沿 CFG 走（遇到同一局部的重定义即止），是否还会读到 <paramref name="id"/>。</summary>
    private static bool HasLaterReachableUse(
        int id,
        (int Block, int Index) at,
        int followingCount,
        Dictionary<int, HashSet<int>> useBlocks,
        Dictionary<int, HashSet<int>> defBlocks,
        Func<int, SemanticBlock> current)
    {
        var startBlock = current(at.Block);
        for (var i = at.Index + 1 + followingCount; i < startBlock.Statements.Length; i++)
        {
            var statement = startBlock.Statements[i];
            if (IsWriteBarrier(statement))
            {
                continue;
            }

            if (ReadsLocal(statement, id))
            {
                return true;
            }

            if (DefinesLocal(statement, id))
            {
                return false;
            }
        }

        if (!useBlocks.TryGetValue(id, out var readers)
            || readers.Count == 0
            || (readers.Count == 1 && readers.Contains(at.Block)))
        {
            return false;
        }

        defBlocks.TryGetValue(id, out var defs);
        var visited = new HashSet<int>();
        var pending = new Queue<int>();
        foreach (var successor in SemanticReachability.StatementSuccessors(startBlock))
        {
            if (visited.Add(successor))
            {
                pending.Enqueue(successor);
            }
        }

        while (pending.Count > 0)
        {
            var blockId = pending.Dequeue();
            var hasRead = readers.Contains(blockId);
            var hasDef = defs is not null && defs.Contains(blockId);
            if (hasRead && !hasDef)
            {
                return true;
            }

            if (!hasRead && hasDef)
            {
                continue;
            }

            var block = current(blockId);
            var redefined = false;
            if (hasRead)
            {
                foreach (var statement in block.Statements)
                {
                    if (IsWriteBarrier(statement))
                    {
                        continue;
                    }

                    if (ReadsLocal(statement, id))
                    {
                        return true;
                    }

                    if (DefinesLocal(statement, id))
                    {
                        redefined = true;
                        break;
                    }
                }
            }

            if (!redefined)
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(block))
                {
                    if (visited.Add(successor))
                    {
                        pending.Enqueue(successor);
                    }
                }
            }
        }

        return false;

        static bool ReadsLocal(SemanticStatement statement, int localId)
        {
            var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
            return SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Local local && local.Id == localId && !ReferenceEquals(item, target));
        }

        static bool DefinesLocal(SemanticStatement statement, int localId) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == localId;
    }

    /// <summary>
    /// 这一句经这个地址局部用了几次。搬不动的不算；自己给这个局部赋值的也不算——那是往前走的游标（<c>p = p + 8</c>），不是下沉下来的公共语句。
    /// </summary>
    private static int UsesThrough(SemanticStatement statement, int id) =>
        !Movable(statement) || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == id
            ? 0
            : SemanticExpressionWalk.All(statement).Count(item => item is SemanticExpression.Local { Id: var read } && read == id);

    /// <summary>
    /// 这一句里除拆分依据之外、同样是 φ 的局部：只在这里用一次、每条来路恰好赋一次，赋的是地址运算或别的局部 / 参数
    /// （φ 拷贝 `x1 = x21`），赋值之后到来路块末尾不再改写它读到的局部。返回每个这样的局部在各来路上的值。
    /// 常量不换：局部带着的类型（char 之类）换成常量就丢了，留着 φ 局部也不碍事（RTLFixerTool 的 `items[size] = c`）。
    /// </summary>
    private static Dictionary<int, Dictionary<int, SemanticExpression>> OtherPhis(
        SemanticStatement statement,
        SemanticExpression.Local address,
        List<int> incoming,
        Dictionary<int, int> uses,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        Func<ReachingDefinitions> flow)
    {
        var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
        var others = new Dictionary<int, Dictionary<int, SemanticExpression>>();
        foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
        {
            if (local.Id == address.Id
                || ReferenceEquals(local, target)
                || others.ContainsKey(local.Id)
                || uses.GetValueOrDefault(local.Id) != 1
                || !definitions.TryGetValue(local.Id, out var sites)
                || sites.Count != incoming.Count)
            {
                continue;
            }

            var reaching = new Dictionary<int, SemanticExpression>();
            foreach (var source in incoming)
            {
                if (Reaching(local.Id, source, sites, definitions, current, predecessors, flow, allowCopies: true) is not { } found)
                {
                    break;
                }

                reaching[source] = found;
            }

            if (reaching.Count == incoming.Count)
            {
                others[local.Id] = reaching;
            }
        }

        return others;
    }

    /// <summary>
    /// 从来路块末尾往上找这个局部的赋值：先在来路块里，再沿单前驱单后继的链往上（最多几层）。赋值必须是地址运算
    /// （<paramref name="allowCopies"/> 时也可以是别的局部 / 参数），而且从它到来路块末尾，地址里读到的局部都没被再赋值。
    /// </summary>
    private static SemanticExpression? Reaching(
        int id,
        int source,
        List<(int Block, int Index)> sites,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Dictionary<int, List<int>> predecessors,
        Func<ReachingDefinitions> flow,
        bool allowCopies = false)
    {
        var chain = new List<int>();
        var blockId = source;
        for (var hops = 0; hops < 6; hops++)
        {
            chain.Add(blockId);
            var site = sites.Where(item => item.Block == blockId).Select(item => (int?)item.Index).LastOrDefault();
            if (site is { } index)
            {
                var body = current(blockId).Statements;
                if (index >= body.Length
                    || body[index] is not SemanticStatement.Assign { Value: var assigned }
                    || (allowCopies ? assigned : ThroughCopy(AdvancedBase(assigned), (blockId, index), definitions, current, flow)) is not { } value
                    || !(IsAddress(value, fieldReads: true)
                        || allowCopies && value is SemanticExpression.Local or SemanticExpression.Parameter))
                {
                    return null;
                }

                var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
                read.Add(id);
                // 地址式里读了字段（`ptr.add(48, pair2.value)`）：搬到来路末尾再求值，中间不能有写内存、调用。
                var readsMemory = SemanticExpressionWalk.All(value).Any(item => item is SemanticExpression.Field);
                for (var position = chain.Count - 1; position >= 0; position--)
                {
                    var statements = current(chain[position]).Statements;
                    for (var next = position == chain.Count - 1 ? index + 1 : 0; next < statements.Length; next++)
                    {
                        if (statements[next] is SemanticStatement.Assign { Target: SemanticExpression.Local later } && read.Contains(later.Id))
                        {
                            return null;
                        }

                        if (readsMemory && !LeavesMemory(statements[next]))
                        {
                            return null;
                        }
                    }
                }

                return value;
            }

            if (!predecessors.TryGetValue(blockId, out var above)
                || above is not [var single]
                || SemanticReachability.StatementSuccessors(current(single)).Distinct().Count() != 1)
            {
                break;
            }

            blockId = single;
        }

        // 沿单前驱单后继的链找不到：按数据流问这条来路末尾（跳转之前）唯一到达的那次定义——定义在几条路共有的上游块里
        // （入口块算一次地址，经两条路都到条件跳转块、再从关键边进汇合块），定义读到的局部在任何一条路上都没被改写。
        var end = current(source).Statements.Length - 1;
        return flow().TryResolve(id, (source, Math.Max(0, end)), out var flowed)
            && (allowCopies ? flowed : AdvancedBase(flowed)) is var candidate
            && (IsAddress(candidate) || allowCopies && candidate is SemanticExpression.Local or SemanticExpression.Parameter)
                ? candidate
                : null;
    }

    /// <summary>
    /// 带回写的访存留下的基址（<c>str s1, [x8, #32]!</c> 之后的 x8）就是原基址加那个常数，和 <c>add</c> 算出来的地址是一回事：
    /// 写成同一种式子，这条来路上经它的访存才和别的来路一样落到「基址 + 位移」上。
    /// </summary>
    private static SemanticExpression AdvancedBase(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic
        {
            Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
            Arguments: [var basis, var step]
        } advanced
        && SemanticConstants.TryInt64(step, out _)
            ? new SemanticExpression.RuntimeIntrinsic("ptr.add", [basis, step], advanced.Type, advanced.Evidence)
            : value;

    /// <summary>
    /// 地址经寄存器拷贝传过来（<c>x8 = x20</c>，x20 在入口块算好 <c>this + 0x44a</c>）：拷贝那一刻 x20 唯一到达的那次定义，
    /// 或者当 x20 在多条分支上被重复赋成同一个纯形参地址式（含再转手一层拷贝）时，取该一致的纯形参地址式。
    /// 只认只读形参和常量的地址式——搬到哪条来路上都是同一个值；不是拷贝的原样返回。
    /// </summary>
    private static SemanticExpression? ThroughCopy(
        SemanticExpression value,
        (int Block, int Index) at,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Func<ReachingDefinitions> flow)
    {
        if (value is not SemanticExpression.Local copied)
        {
            return value;
        }

        // 栈指针本身就是帧上偏移 0 的地址（如 switch 某一路直接 `x9 = sp#77`，其余路是 `sp#77 + 4/8/12`）。
        if (copied.PreferredName == "sp")
        {
            return copied;
        }

        if (flow().TryResolve(copied.Id, at, out var defined) && IsPureParameterAddress(defined))
        {
            return defined;
        }

        return UniformParameterAddress(copied.Id, definitions, current, flow, []);
    }

    private static bool IsPureParameterAddress(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item => item is not SemanticExpression.Local)
        && SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Parameter);

    private static SemanticExpression? UniformParameterAddress(
        int localId,
        Dictionary<int, List<(int Block, int Index)>> definitions,
        Func<int, SemanticBlock> current,
        Func<ReachingDefinitions> flow,
        HashSet<int> visiting)
    {
        if (!visiting.Add(localId)
            || !definitions.TryGetValue(localId, out var sites)
            || sites.Count == 0)
        {
            return null;
        }

        SemanticExpression? agreed = null;
        foreach (var (blockId, index) in sites)
        {
            var body = current(blockId).Statements;
            if (index >= body.Length || body[index] is not SemanticStatement.Assign { Value: var rhs })
            {
                return null;
            }

            var resolved = AdvancedBase(rhs);
            if (resolved is SemanticExpression.Local inner)
            {
                if (flow().TryResolve(inner.Id, (blockId, index), out var reached) && IsPureParameterAddress(reached))
                {
                    resolved = reached;
                }
                else if (UniformParameterAddress(inner.Id, definitions, current, flow, visiting) is { } uniform)
                {
                    resolved = uniform;
                }
                else
                {
                    return null;
                }
            }
            else if (!IsPureParameterAddress(resolved))
            {
                return null;
            }

            if (agreed is null)
            {
                agreed = resolved;
            }
            else if (!SemanticDefinitions.StructurallyEqual(agreed, resolved))
            {
                return null;
            }
        }

        return agreed;
    }

    /// <summary>
    /// 地址运算：帧 / 对象 / 数组基址加常数或加按位移放大的下标；或者方法自己的 ref / out 形参——它在寄存器里就是一枚指针
    /// （g3 Localize.DeserializeTranslation 两条路各写一个 out 形参，clang 把两次 <c>str x0, [p]</c> 并成汇合块里经 φ(&amp;value, &amp;secondary) 的一次，
    /// 拆回来才是 <c>value = …</c> / <c>secondary = …</c>）。
    /// </summary>
    /// <param name="fieldReads">
    /// 基址可以是读出来的实例字段（<c>ptr.add(48, pair2.value)</c>：按值传进来的 KeyValuePair 里那个对象引用，AnyRPG AuctionPanel 的排序 lambda 里
    /// <c>pair2.Value.CurrencyAmount.CompareTo(…)</c> 的接收者）。调用方负责保证搬过去的路上没有写内存。
    /// </param>
    private static bool IsAddress(SemanticExpression value, bool fieldReads = false) =>
        value is SemanticExpression.Local { PreferredName: "sp" }
        || value is SemanticExpression.Parameter parameter
            && (parameter.Type is TypeConstraint.ManagedByRef || ByRefParameterAccessFolding.IsByRef(parameter))
        || value is SemanticExpression.Binary { Operator: "+" or "-" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" }
        && (fieldReads ? PureOrFieldRead(value) : PhiAddressLoadSplitting.Pure(value))
        && SemanticExpressionWalk.All(value).Any(item => item is SemanticExpression.Local or SemanticExpression.Parameter);

    /// <summary>不写内存、不调用：跳转，或值里没有调用 / 分配的局部赋值。</summary>
    private static bool LeavesMemory(SemanticStatement statement) =>
        statement is SemanticStatement.Branch
        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            && !SemanticExpressionWalk.All(value).Any(item => item is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });

    private static bool PureOrFieldRead(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => PureOrFieldRead(receiver),
            SemanticExpression.Unary unary => PureOrFieldRead(unary.Operand),
            SemanticExpression.Binary binary => PureOrFieldRead(binary.Left) && PureOrFieldRead(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" } intrinsic => intrinsic.Arguments.All(PureOrFieldRead),
            _ => PhiAddressLoadSplitting.Pure(expression)
        };

    /// <summary>
    /// <c>ptr.add(arr, i &lt;&lt; k)[c]</c> / <c>(arr + i * s)[c]</c>：数组地址加上按元素体积放大的下标，就是 <c>arr[i + c]</c>。
    /// 放大倍数必须等于元素体积，否则留原样。
    /// </summary>
    private static SemanticExpression NormalizeInteriorElement(
        SemanticExpression.ArrayElement element,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (element.Second is not null)
        {
            return element;
        }

        var (array, offset) = element.Array switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } => Split(left, right),
            SemanticExpression.Binary { Operator: "+" } sum => Split(sum.Left, sum.Right),
            _ => (null, null)
        };
        if (array is null
            || offset is null
            || !ManagedArrayType.TryElement(array.Type, out var elementType)
            || ElementBytes(elementType, lookup, context) is not { } stride
            || ScaledIndex(offset, stride) is not { } index)
        {
            return element;
        }

        var combined = SemanticConstants.TryInt64(element.Index, out var constant) && constant == 0
            ? index
            : new SemanticExpression.Binary("+", index, element.Index, index.Type, element.Evidence);
        return element with { Array = array, Index = combined };

        static (SemanticExpression? Array, SemanticExpression? Offset) Split(SemanticExpression left, SemanticExpression right) =>
            ManagedArrayType.IsArray(left.Type) ? (left, right)
            : ManagedArrayType.IsArray(right.Type) ? (right, left)
            : (null, null);
    }

    private static SemanticExpression? ScaledIndex(SemanticExpression offset, long stride) =>
        offset switch
        {
            SemanticExpression.Binary { Operator: "<<" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits) && bits is >= 0 and < 32 && 1L << (int)bits == stride => shift.Left,
            SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Right, out var factor) && factor == stride => product.Left,
            SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Left, out var factor) && factor == stride => product.Right,
            _ when stride == 1 && offset.Type is TypeConstraint.Integer => offset,
            _ => null
        };

    private static long? ElementBytes(TypeConstraint element, IInstanceFieldLookup? lookup, TypeKey context) =>
        element switch
        {
            TypeConstraint.Integer { Width: <= 8 } => 1,
            TypeConstraint.Integer { Width: var width } => width / 8,
            TypeConstraint.Float { Width: var width } => width / 8,
            TypeConstraint.ManagedReference { Type: { } key } when lookup?.IsValueType(key, context) == true =>
                lookup.UnboxedInstanceSize(key, context),
            TypeConstraint.ManagedReference => 8,
            _ => null
        };

    /// <summary>
    /// <c>SunkPrefix</c> / <c>SunkBody</c> 把汇合块前导语句原样搬回各来路块末尾时，若搬过去的访存语句
    /// （如 <c>v = load.unknown(x1#233)</c>）读的是本来路块前面刚算好的纯地址局部
    /// （如 <c>x1#233 = 8 + rBoxPoint</c> / <c>x1#233 = rBoxPoint</c>），就地把访存基址换成该来路块里的精确基址与位移，
    /// 避免多赋值地址局部因类型统一丢失常位移而被错误解成首字段（如 <c>rBoxPoint2.x</c> 替代 <c>rBoxPoint.z</c>）。
    /// </summary>
    private static IEnumerable<SemanticStatement> SubstituteBlockAddressDefs(
        IEnumerable<SemanticStatement> movedStatements,
        ImmutableArray<SemanticStatement> sourceBody,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        var reaching = new Dictionary<int, SemanticExpression>();
        var bodyLimit = Math.Max(0, sourceBody.Length - 1);
        for (var i = 0; i < bodyLimit; i++)
        {
            UpdateReaching(sourceBody[i], reaching);
        }

        if (reaching.Count == 0)
        {
            return movedStatements;
        }

        var result = new List<SemanticStatement>();
        foreach (var statement in movedStatements)
        {
            var rewritten = RewriteMemoryBase(statement, reaching, lookup, context);
            result.Add(rewritten);
            UpdateReaching(rewritten, reaching);
        }

        return result;

        static void UpdateReaching(SemanticStatement statement, Dictionary<int, SemanticExpression> map)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written, Value: var value })
            {
                InvalidateLocal(map, written.Id);
                if (IsPureBlockAddress(value, written.Id))
                {
                    map[written.Id] = value;
                }
                else
                {
                    map.Remove(written.Id);
                }

                return;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter writtenParam })
            {
                InvalidateParameter(map, writtenParam.Index);
                return;
            }

            // 若语句含调用，保守使所有经局部变量定义的地址失效（形参本身地址不变，但局部可能经 ref 改写）。
            if (SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                foreach (var key in map.Keys.ToList())
                {
                    if (SemanticExpressionWalk.All(map[key]).Any(node => node is SemanticExpression.Local))
                    {
                        map.Remove(key);
                    }
                }
            }
        }

        static void InvalidateLocal(Dictionary<int, SemanticExpression> map, int id)
        {
            map.Remove(id);
            foreach (var key in map.Keys.ToList())
            {
                if (SemanticExpressionWalk.All(map[key]).Any(node => node is SemanticExpression.Local local && local.Id == id))
                {
                    map.Remove(key);
                }
            }
        }

        static void InvalidateParameter(Dictionary<int, SemanticExpression> map, int index)
        {
            foreach (var key in map.Keys.ToList())
            {
                if (SemanticExpressionWalk.All(map[key]).Any(node => node is SemanticExpression.Parameter param && param.Index == index))
                {
                    map.Remove(key);
                }
            }
        }

        static bool IsPureBlockAddress(SemanticExpression expression, int targetId)
        {
            if (SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && local.Id == targetId))
            {
                return false;
            }

            return expression switch
            {
                SemanticExpression.Parameter => true,
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } =>
                    IsBasePlusConst(left, right) || IsBasePlusConst(right, left),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } =>
                    IsBasePlusConst(left, right) || IsBasePlusConst(right, left),
                _ => false
            };

            static bool IsBasePlusConst(SemanticExpression basis, SemanticExpression offset) =>
                basis is SemanticExpression.Parameter or SemanticExpression.Local
                && SemanticConstants.TryInt64(offset, out _);
        }

        static SemanticStatement RewriteMemoryBase(
            SemanticStatement statement,
            Dictionary<int, SemanticExpression> map,
            IInstanceFieldLookup? lookup,
            TypeKey context)
        {
            if (map.Count == 0)
            {
                return statement;
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
            {
                var valueCount = store.Name == "store.compound" ? 2 : 1;
                if (store.Arguments.Length > valueCount
                    && store.Arguments[valueCount] is SemanticExpression.Local { Id: var storeAddrId }
                    && map.TryGetValue(storeAddrId, out var storeAddr))
                {
                    var rebased = OnBaseAndDisplacement(statement, storeAddrId, storeAddr);
                    if (!ReferenceEquals(rebased, statement))
                    {
                        return rebased;
                    }

                    return store with { Arguments = store.Arguments.SetItem(valueCount, storeAddr) };
                }
            }

            return SemanticExpressionMap.Map(statement, expression =>
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local { Id: var loadAddrId }, .. var rest] } load
                    && map.TryGetValue(loadAddrId, out var loadAddr))
                {
                    if (TrySplitBaseOffset(loadAddr, out var basis, out var addedOffset))
                    {
                        if (rest.Length == 0)
                        {
                            return load with
                            {
                                Arguments = [basis, new SemanticExpression.Constant(addedOffset, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)]
                            };
                        }

                        if (rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var existing))
                        {
                            return load with
                            {
                                Arguments = [basis, new SemanticExpression.Constant(existing + addedOffset, rest[0].Type, load.Evidence)]
                            };
                        }
                    }

                    return load with { Arguments = load.Arguments.SetItem(0, loadAddr) };
                }

                return expression is SemanticExpression.ArrayElement element
                    ? NormalizeInteriorElement(element, lookup, context)
                    : expression;
            });
        }

        static bool TrySplitBaseOffset(SemanticExpression definition, out SemanticExpression basis, out long offset)
        {
            basis = default!;
            offset = 0;
            var pair = definition switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } => (left, right),
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } => (left, right),
                _ => ((SemanticExpression, SemanticExpression)?)null
            };
            if (pair is not var (a, b))
            {
                return false;
            }

            if (SemanticConstants.TryInt64(a, out offset) && b is SemanticExpression.Parameter or SemanticExpression.Local)
            {
                basis = b;
                return true;
            }

            if (SemanticConstants.TryInt64(b, out offset) && a is SemanticExpression.Parameter or SemanticExpression.Local)
            {
                basis = a;
                return true;
            }

            return false;
        }
    }
}
