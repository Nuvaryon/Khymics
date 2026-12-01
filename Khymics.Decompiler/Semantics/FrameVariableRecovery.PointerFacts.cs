using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class FrameVariableRecovery
{
    private sealed partial class FrameAddressResolver
    {
        /// <summary>同一颗指针最多认这么多个可能的帧位移，再多就当说不清。</summary>
        private const int MaximumPointees = 8;

        /// <summary>
        /// 一颗指针值可能指的帧位移、可能是 NULL；<see cref="Unknown"/> 时说不清（不是帧地址、或来路认不出）。
        /// 解的过程中「还没定下来」不用这个记录表示，用缺席（字典里没有）表示。
        /// </summary>
        private readonly record struct PointerFact(ImmutableHashSet<long> Offsets, bool MayBeNull, bool Unknown)
        {
            public static readonly PointerFact Varying = new([], false, true);

            public static readonly PointerFact Null = new([], true, false);

            public static PointerFact At(long offset) => new([offset], false, false);

            public PointerFact Join(PointerFact other)
            {
                if (Unknown || other.Unknown)
                {
                    return Varying;
                }

                var offsets = Offsets.Union(other.Offsets);
                return offsets.Count > MaximumPointees ? Varying : new PointerFact(offsets, MayBeNull || other.MayBeNull, false);
            }

            public PointerFact Shift(long delta) =>
                Unknown || MayBeNull ? Varying : new PointerFact([.. Offsets.Select(offset => offset + delta)], false, false);

            /// <summary>NULL 不指向任何一格：只当地址用的值里，那一路到不了用处（解引用 NULL 会崩，编译出的代码不会这么走）。</summary>
            public PointerFact WithoutNull() => this with { MayBeNull = false };

            public bool SameAs(PointerFact other) =>
                Unknown == other.Unknown && MayBeNull == other.MayBeNull && Offsets.SetEquals(other.Offsets);
        }

        /// <summary>多次写入、每次写的都是同一个帧地址（或只当地址用的格里写的 NULL）的格：格的偏移 → 它装着的帧地址的偏移。</summary>
        private readonly Dictionary<long, long> _solvedCells = [];

        /// <summary>
        /// 帧地址经多次赋值的局部、select、溢出格转手时，它可能指哪几格：乐观的不动点（局部与格一起解，没定下来的路不算）。
        /// 以前是三条单趟规则——每处赋值都解到同一格的局部、只写过一次的格、按路径找到达写的格——之间互相依赖时（局部的值从溢出格读回、
        /// 格里写的又是这个局部）谁也解不开；IL2CPP 给栈机临时量（<c>G_B*_0</c> 这种指针）在函数开头先赋 NULL，再在各臂赋成 <c>&amp;局部</c>，
        /// 带 NULL 的那一路也让「每处都是同一格」不成立（Newtonsoft ConvertUtils.DecimalTryParse 的 <c>bool? storeOnly28Digits</c>：
        /// 地址经两次 csel、溢出到 [sp+16] 再读回当构造的 this，栈着色共用的段因此整个不分网，留下二十多处残留）。
        /// NULL 只在「只当地址用」的局部 / 格上吸收：经它读写、当 ref / this 交给调用、转给别的这种局部或存进帧格；
        /// 拿去和 NULL 比、算别的东西的不吸收（那里 NULL 是真值）。
        /// </summary>
        private void SolvePointers(SemanticMethod method, IReadOnlyDictionary<int, int> counts)
        {
            var assigned = new Dictionary<int, List<SemanticExpression>>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && counts.GetValueOrDefault(target.Id) > 1)
                {
                    if (!assigned.TryGetValue(target.Id, out var values))
                    {
                        assigned[target.Id] = values = [];
                    }

                    values.Add(value);
                }
            }

            var cellWrites = CellWrites(method);
            var flow = AddressFlow.Collect(method, this);
            var state = new Dictionary<int, PointerFact>();
            var cells = new Dictionary<long, PointerFact>();
            var singles = new Dictionary<int, PointerFact?>();
            var changed = true;
            for (var round = 0; changed && round < 64; round++)
            {
                changed = false;
                singles.Clear();
                foreach (var (id, values) in assigned)
                {
                    if (JoinAll(values, state, cells, assigned, cellWrites, singles) is not { } fact)
                    {
                        continue;
                    }

                    fact = flow.AddressOnlyLocal(id) ? fact.WithoutNull() : fact;
                    if (!state.TryGetValue(id, out var previous) || !previous.SameAs(fact))
                    {
                        state[id] = previous.Offsets is null ? fact : previous.Join(fact);
                        changed = true;
                    }
                }

                foreach (var (cell, writes) in cellWrites)
                {
                    PointerFact? joined = null;
                    foreach (var value in writes)
                    {
                        var fact = value is null
                            ? PointerFact.Varying
                            : Evaluate(value, state, cells, assigned, cellWrites, singles, []);
                        if (fact is { } known)
                        {
                            joined = joined is { } sofar ? sofar.Join(known) : known;
                        }
                    }

                    if (joined is not { } result)
                    {
                        continue;
                    }

                    result = flow.AddressOnlyCell(cell) ? result.WithoutNull() : result;
                    if (!cells.TryGetValue(cell, out var previous) || !previous.SameAs(result))
                    {
                        cells[cell] = previous.Offsets is null ? result : previous.Join(result);
                        changed = true;
                    }
                }
            }

            if (changed)
            {
                // 没收敛（病态输入）：什么都不记。
                return;
            }

            foreach (var (id, fact) in state)
            {
                if (fact is { Unknown: false, MayBeNull: false, Offsets.Count: 1 })
                {
                    _agreeing[id] = fact.Offsets.Single();
                }
                else if (fact is { Unknown: false, MayBeNull: false, Offsets.Count: > 1 })
                {
                    _phis[id] = [.. fact.Offsets];
                }
            }

            foreach (var (cell, fact) in cells)
            {
                if (fact is { Unknown: false, MayBeNull: false, Offsets.Count: 1 })
                {
                    _solvedCells[cell] = fact.Offsets.Single();
                }
            }
        }

        private PointerFact? JoinAll(
            List<SemanticExpression> values,
            Dictionary<int, PointerFact> state,
            Dictionary<long, PointerFact> cells,
            Dictionary<int, List<SemanticExpression>> assigned,
            Dictionary<long, List<SemanticExpression?>> cellWrites,
            Dictionary<int, PointerFact?> singles)
        {
            PointerFact? joined = null;
            foreach (var value in values)
            {
                if (Evaluate(value, state, cells, assigned, cellWrites, singles, []) is { } fact)
                {
                    joined = joined is { } sofar ? sofar.Join(fact) : fact;
                }
            }

            return joined;
        }

        /// <summary>按当前的解求一颗表达式指哪：返回 null 表示还没定下来（引用了还没解出的局部 / 格）。</summary>
        private PointerFact? Evaluate(
            SemanticExpression expression,
            Dictionary<int, PointerFact> state,
            Dictionary<long, PointerFact> cells,
            Dictionary<int, List<SemanticExpression>> assigned,
            Dictionary<long, List<SemanticExpression?>> cellWrites,
            Dictionary<int, PointerFact?> singles,
            HashSet<int> visiting)
        {
            switch (expression)
            {
                case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var number) && number == 0:
                    return PointerFact.Null;
                case SemanticExpression.Local local when assigned.ContainsKey(local.Id):
                    return state.TryGetValue(local.Id, out var fact) ? fact : null;
                case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var definition)
                    && !_slotRoots.Contains(local.Id):
                {
                    if (singles.TryGetValue(local.Id, out var cached))
                    {
                        return cached;
                    }

                    if (!visiting.Add(local.Id))
                    {
                        return null;
                    }

                    var resolved = Evaluate(definition, state, cells, assigned, cellWrites, singles, visiting);
                    visiting.Remove(local.Id);
                    singles[local.Id] = resolved;
                    return resolved;
                }

                case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" } unary:
                    return Evaluate(unary.Operand, state, cells, assigned, cellWrites, singles, visiting);
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                {
                    var left = Evaluate(whenTrue, state, cells, assigned, cellWrites, singles, visiting);
                    var right = Evaluate(whenFalse, state, cells, assigned, cellWrites, singles, visiting);
                    return left is { } a && right is { } b ? a.Join(b) : left ?? right;
                }

                case SemanticExpression.Binary { Operator: "+" or "add" } add when SemanticConstants.TryInt64(add.Right, out var addend):
                    return Evaluate(add.Left, state, cells, assigned, cellWrites, singles, visiting)?.Shift(addend);
                case SemanticExpression.Binary { Operator: "+" or "add" } add when SemanticConstants.TryInt64(add.Left, out var addend):
                    return Evaluate(add.Right, state, cells, assigned, cellWrites, singles, visiting)?.Shift(addend);
                case SemanticExpression.Binary { Operator: "-" or "sub" } subtract when SemanticConstants.TryInt64(subtract.Right, out var subtrahend)
                    && !FramePointerAddressFolding.IsLostStackAllocation(subtract):
                    return Evaluate(subtract.Left, state, cells, assigned, cellWrites, singles, visiting)?.Shift(-subtrahend);
                // 写过不止一次的格上，按路径找到达写已经给这次读解出了地址（CollectReusedCellLoads）：逐个读节点的结果比整格的并集准。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: 0 or 8 } reload
                    when _addressLoads.TryGetValue(reload, out var reached):
                    return PointerFact.At(reached);
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load
                    when load.AccessWidth is 0 or 8 || load is { Name: "load.compound", AccessWidth: 16 }:
                {
                    var shift = 0L;
                    if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out shift))
                    {
                        return PointerFact.Varying;
                    }

                    var at = Evaluate(load.Arguments[0], state, cells, assigned, cellWrites, singles, visiting);
                    if (at is not { } address)
                    {
                        return null;
                    }

                    if (address is not { Unknown: false, MayBeNull: false, Offsets.Count: 1 })
                    {
                        return PointerFact.Varying;
                    }

                    var cell = address.Offsets.Single() + shift;
                    if (cellWrites.ContainsKey(cell))
                    {
                        return cells.TryGetValue(cell, out var held) ? held : null;
                    }

                    return TryAddressCell(load, out var pointee) ? PointerFact.At(pointee) : PointerFact.Varying;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var laneArg] }
                    when SemanticConstants.TryInt64(laneArg, out var laneIndex) && laneIndex is 0 or 1:
                {
                    var sourceLoad = whole is SemanticExpression.Local { Id: var wholeId } && _definitions.TryGetValue(wholeId, out var wholeDef)
                        ? wholeDef
                        : whole;
                    if (sourceLoad is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } pairLoad)
                    {
                        return PointerFact.Varying;
                    }

                    var shift = laneIndex * 8;
                    if (pairLoad.Arguments.Length == 2)
                    {
                        if (!SemanticConstants.TryInt64(pairLoad.Arguments[1], out var disp))
                        {
                            return PointerFact.Varying;
                        }

                        shift += disp;
                    }

                    var at = Evaluate(pairLoad.Arguments[0], state, cells, assigned, cellWrites, singles, visiting);
                    if (at is not { } address)
                    {
                        return null;
                    }

                    if (address is not { Unknown: false, MayBeNull: false, Offsets.Count: 1 })
                    {
                        return PointerFact.Varying;
                    }

                    var cell = address.Offsets.Single() + shift;
                    if (cellWrites.ContainsKey(cell))
                    {
                        return cells.TryGetValue(cell, out var held) ? held : null;
                    }

                    return TryAddressCell(pairLoad, laneIndex * 8, out var pointee) ? PointerFact.At(pointee) : PointerFact.Varying;
                }

                default:
                    return TryOffset(expression, out var offset) ? PointerFact.At(offset) : PointerFact.Varying;
            }
        }

        /// <summary>
        /// 帧上每一格（8 字节、按帧位移）的写：成对 / 多路写按路拆；8 字节一路的写记下写的值，别的宽度盖到这一格的记 null（说不清）。
        /// 经逃逸指针的写看不见——与只写过一次的格（<see cref="CollectAddressCells"/>）承担同一种风险。
        /// </summary>
        private Dictionary<long, List<SemanticExpression?>> CellWrites(SemanticMethod method)
        {
            var writes = new Dictionary<long, List<SemanticExpression?>>();
            var unclear = new List<(long Start, long End)>();
            var poisonAllCells = false;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Dereference })
                {
                    poisonAllCells = true;
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.memcpy" or "memcpy" or "call.memmove" or "memmove" or "call.memset" or "memset",
                            Arguments.Length: >= 1
                        } blockOp)
                    {
                        var args = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(blockOp.Arguments);
                        if (args.Length >= 1 && TryOffset(args[0], out var dstStart))
                        {
                            var dstEnd = args.Length >= 3 && SemanticConstants.TryInt64(args[2], out var len) && len > 0
                                ? unchecked(dstStart + len)
                                : long.MaxValue;
                            unclear.Add((dstStart, dstEnd));
                        }
                        else if (args.Length >= 1 && Analyst.AddressForm.Of(args[0], _definitions).Terms.ContainsKey(Analyst.AddressForm.FrameAtom))
                        {
                            poisonAllCells = true;
                        }
                    }
                }

                if (statement is not SemanticStatement.StoreIntrinsic store)
                {
                    continue;
                }

                if (!TryStoreAccess(store, this, out var offset, out var values) || values.Length == 0)
                {
                    if (store.Arguments.Length >= 2)
                    {
                        var addr = SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3
                            ? store.Arguments[^2]
                            : store.Arguments[^1];
                        if (Analyst.AddressForm.Of(addr, _definitions).Terms.ContainsKey(Analyst.AddressForm.FrameAtom))
                        {
                            poisonAllCells = true;
                        }
                    }

                    continue;
                }

                var lane = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 8;
                for (var index = 0; index < values.Length; index++)
                {
                    var start = offset + index * lane;
                    if (lane == 8)
                    {
                        if (!writes.TryGetValue(start, out var list))
                        {
                            writes[start] = list = [];
                        }

                        list.Add(values[index]);
                    }
                    else
                    {
                        unclear.Add((start, start + lane));
                    }
                }
            }

            foreach (var (cell, list) in writes)
            {
                if (poisonAllCells
                    || unclear.Any(range => range.Start < cell + 8 && cell < range.End)
                    || writes.Keys.Any(other => other != cell && other < cell + 8 && cell < other + 8))
                {
                    list.Add(null);
                }
            }

            return writes;
        }

        /// <summary>
        /// 哪些局部 / 帧格「只当地址用」：值只用来读写（访存的地址操作数、加常量后再当地址）、当 ref 实参或 this 交给调用、
        /// 转给别的局部（直接赋值、select 的一臂、宽度转换），或存进帧格。别的用处（比较、算术、交给按值的形参……）都算真值的用处，
        /// 顺着赋值往回传：一颗局部的值流进了有真值用处的局部 / 格，它自己也有。
        /// </summary>
        private sealed class AddressFlow
        {
            private readonly HashSet<int> _valueLocals = [];
            private readonly HashSet<long> _valueCells = [];

            public bool AddressOnlyLocal(int id) => !_valueLocals.Contains(id);

            public bool AddressOnlyCell(long cell) => !_valueCells.Contains(cell);

            public static AddressFlow Collect(SemanticMethod method, FrameAddressResolver resolver)
            {
                var flow = new AddressFlow();
                // 局部 s 的值流进局部 t / 帧格：t 有真值用处，s 也有。
                var intoLocal = new Dictionary<int, HashSet<int>>();
                var intoCell = new Dictionary<long, HashSet<int>>();
                // 读帧格 c 的值流进局部 t。
                var cellIntoLocal = new Dictionary<int, HashSet<long>>();
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    switch (statement)
                    {
                        case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                            flow.FlowInto(value, target.Id, intoLocal, cellIntoLocal, resolver);
                            break;
                        case SemanticStatement.StoreIntrinsic store when TryStoreAccess(store, resolver, out var offset, out var values) && values.Length > 0:
                        {
                            var lane = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 8;
                            for (var index = 0; index < values.Length; index++)
                            {
                                if (lane == 8 && values[index] is SemanticExpression.Local stored)
                                {
                                    var cell = offset + index * 8;
                                    if (!intoCell.TryGetValue(cell, out var sources))
                                    {
                                        intoCell[cell] = sources = [];
                                    }

                                    sources.Add(stored.Id);
                                }
                                else
                                {
                                    flow.Value(values[index], resolver);
                                }
                            }

                            foreach (var address in store.Arguments.Skip(values.Length))
                            {
                                flow.Address(address, resolver);
                            }

                            break;
                        }

                        // 尚未解出帧偏移的访存写（例如指向大结构体帧槽的待求解指针局部 `store.unknown(v, x27, 80)`）：
                        // 地址操作数天然只当地址用，绝不能落进 default 把它标成真值用处从而阻塞 WithoutNull 吸收。
                        case SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } unsolvedStore:
                        {
                            var hasDisp = unsolvedStore.Arguments.Length >= 3
                                && SemanticConstants.TryInt64(unsolvedStore.Arguments[^1], out _);
                            var addrIndex = hasDisp ? unsolvedStore.Arguments.Length - 2 : unsolvedStore.Arguments.Length - 1;
                            for (var index = 0; index < addrIndex; index++)
                            {
                                flow.Value(unsolvedStore.Arguments[index], resolver);
                            }

                            flow.Address(unsolvedStore.Arguments[addrIndex], resolver);
                            if (hasDisp)
                            {
                                flow.Value(unsolvedStore.Arguments[^1], resolver);
                            }

                            break;
                        }

                        default:
                            foreach (var root in SemanticExpressionWalk.Roots(statement))
                            {
                                flow.Value(root, resolver);
                            }

                            break;
                    }
                }

                // 往回传：真值用处顺着「流进」边传给来源。
                var pending = new Stack<int>(flow._valueLocals);
                var cellPending = new Stack<long>(flow._valueCells);
                while (pending.Count > 0 || cellPending.Count > 0)
                {
                    while (pending.TryPop(out var local))
                    {
                        foreach (var source in intoLocal.GetValueOrDefault(local) ?? [])
                        {
                            if (flow._valueLocals.Add(source))
                            {
                                pending.Push(source);
                            }
                        }

                        foreach (var cell in cellIntoLocal.GetValueOrDefault(local) ?? [])
                        {
                            if (flow._valueCells.Add(cell))
                            {
                                cellPending.Push(cell);
                            }
                        }
                    }

                    while (cellPending.TryPop(out var cell))
                    {
                        foreach (var source in intoCell.GetValueOrDefault(cell) ?? [])
                        {
                            if (flow._valueLocals.Add(source))
                            {
                                pending.Push(source);
                            }
                        }
                    }
                }

                return flow;
            }

            private void FlowInto(
                SemanticExpression value,
                int target,
                Dictionary<int, HashSet<int>> intoLocal,
                Dictionary<int, HashSet<long>> cellIntoLocal,
                FrameAddressResolver resolver)
            {
                switch (value)
                {
                    case SemanticExpression.Local source:
                        Edge(intoLocal, target, source.Id);
                        return;
                    case SemanticExpression.Constant:
                        return;
                    case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" } unary:
                        FlowInto(unary.Operand, target, intoLocal, cellIntoLocal, resolver);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }:
                        Value(condition, resolver);
                        FlowInto(whenTrue, target, intoLocal, cellIntoLocal, resolver);
                        FlowInto(whenFalse, target, intoLocal, cellIntoLocal, resolver);
                        return;
                    case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                        when SemanticConstants.TryInt64(binary.Right, out _):
                        FlowInto(binary.Left, target, intoLocal, cellIntoLocal, resolver);
                        return;
                    case SemanticExpression.Binary { Operator: "+" or "add" } binary
                        when SemanticConstants.TryInt64(binary.Left, out _):
                        FlowInto(binary.Right, target, intoLocal, cellIntoLocal, resolver);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load
                        when resolver.TryOffset(load.Arguments[0], out var basis)
                            && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _)):
                    {
                        var shift = load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var displacement) ? displacement : 0;
                        if (!cellIntoLocal.TryGetValue(target, out var cells))
                        {
                            cellIntoLocal[target] = cells = [];
                        }

                        cells.Add(basis + shift);
                        Address(load.Arguments[0], resolver);
                        return;
                    }

                    default:
                        Value(value, resolver);
                        return;
                }

                static void Edge(Dictionary<int, HashSet<int>> edges, int target, int source)
                {
                    if (!edges.TryGetValue(target, out var sources))
                    {
                        edges[target] = sources = [];
                    }

                    sources.Add(source);
                }
            }

            /// <summary>当地址用：局部本身不算真值用处；加减常量之后仍是地址。</summary>
            private void Address(SemanticExpression expression, FrameAddressResolver resolver)
            {
                switch (expression)
                {
                    case SemanticExpression.Local:
                    case SemanticExpression.Constant:
                        return;
                    case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary when SemanticConstants.TryInt64(binary.Right, out _):
                        Address(binary.Left, resolver);
                        return;
                    case SemanticExpression.Binary { Operator: "+" or "add" } binary when SemanticConstants.TryInt64(binary.Left, out _):
                        Address(binary.Right, resolver);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load
                        when load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _):
                        Address(load.Arguments[0], resolver);
                        return;
                    default:
                        Value(expression, resolver);
                        return;
                }
            }

            /// <summary>真值用处：里面的局部都算有真值用处；访存的地址、调用的 this 与 ref 实参按地址看。读帧格当真值时那一格也算。</summary>
            private void Value(SemanticExpression expression, FrameAddressResolver resolver)
            {
                switch (expression)
                {
                    case SemanticExpression.Local local:
                        _valueLocals.Add(local.Id);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load:
                    {
                        if (resolver.TryOffset(load.Arguments[0], out var basis)
                            && (load.Arguments.Length == 1 || load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out _)))
                        {
                            var shift = load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var displacement) ? displacement : 0;
                            _valueCells.Add(basis + shift);
                        }

                        Address(load.Arguments[0], resolver);
                        foreach (var argument in load.Arguments.Skip(1))
                        {
                            Value(argument, resolver);
                        }

                        return;
                    }

                    case SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var dst, var src, var len, ..] }:
                        Address(dst, resolver);
                        Address(src, resolver);
                        Value(len, resolver);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Name: "call.memset", Arguments: [var dst, var fill, var len, ..] }:
                        Address(dst, resolver);
                        Value(fill, resolver);
                        Value(len, resolver);
                        return;
                    case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [var boxType, var boxAddr, ..] }:
                        Value(boxType, resolver);
                        Address(boxAddr, resolver);
                        return;

                    case SemanticExpression.Call call:
                    {
                        // Unsafe.IsNullRef / Unsafe.AreSame / MemoryMarshal 等方法合法接收空引用/空指针，
                        // 不能把传给它们的实参当「解引用必非空」从而吸收掉 NULL 分支。
                        var acceptsNullAddress = call.Method is not { } method
                            || (method.DeclaringType.Namespace == "System.Runtime.CompilerServices"
                                && method.DeclaringType.Name == "Unsafe")
                            || (method.DeclaringType.Namespace == "System.Runtime.InteropServices"
                                && method.DeclaringType.Name is "MemoryMarshal" or "Marshal");
                        if (call.Receiver is { } receiver)
                        {
                            if (acceptsNullAddress || receiver.Type is TypeConstraint.NativePointer)
                            {
                                Value(receiver, resolver);
                            }
                            else
                            {
                                Address(receiver, resolver);
                            }
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (!acceptsNullAddress
                                && !call.ParameterTypes.IsDefaultOrEmpty
                                && index < call.ParameterTypes.Length
                                && call.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                            {
                                Address(call.Arguments[index], resolver);
                            }
                            else
                            {
                                Value(call.Arguments[index], resolver);
                            }
                        }

                        if (call.StructureReturn is { } buffer)
                        {
                            Address(buffer, resolver);
                        }

                        return;
                    }

                    case SemanticExpression.NewObject created:
                        for (var index = 0; index < created.Arguments.Length; index++)
                        {
                            if (!created.ParameterTypes.IsDefaultOrEmpty
                                && index < created.ParameterTypes.Length
                                && created.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                            {
                                Address(created.Arguments[index], resolver);
                            }
                            else
                            {
                                Value(created.Arguments[index], resolver);
                            }
                        }

                        return;
                    default:
                        foreach (var child in SemanticExpressionWalk.Children(expression))
                        {
                            Value(child, resolver);
                        }

                        return;
                }
            }
        }
    }
}
