using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record InductionPointerFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 强度削减的逆（LLVM LSR 的反方向）。循环里指针 p 与下标 i 同步前进：进循环前 <c>p = arr + c0</c>、<c>i = n0</c>，
/// 循环里每轮各前进一次（<c>p += s</c>、<c>i += t</c>，两处都支配回边），别处都不赋值。于是在循环里某一点，
/// 若这一轮 p 已前进 a 次、i 已前进 b 次（各为 0 或 1），就有 <c>p = arr + c0 + (s / t)·(i − n0) + s·(a − b)</c>。
/// arr 是数组、s / t 正是元素体积时，经 p 加常数位移的读写就是 <c>arr[i + d]</c> 上的某一格：d 与格内位移由
/// <c>c0 + 位移 − 数组头 − 体积·n0 + s·(a − b)</c> 按元素体积拆出，格内位移再按元素布局落到字段上。
/// 只认包住前进的最内层循环（自身没有内层循环，可以嵌在外层循环里、有几条回边）；p 与下标的初值在同一层循环里。
/// 判据只用 IR 结构（赋值次数、回边、支配、自然循环体）与 metadata 布局（元素体积、字段位移 / 宽度）。
/// </summary>
public static class InductionPointerFolding
{
    /// <summary>il2cpp 数组对象头（klass、monitor、bounds、max_length）之后才是元素：2020–6000 的 64 位都是 32 字节。</summary>
    private const long ArrayHeader = 32;

    private sealed record Assignment(int Block, int Index, SemanticExpression Value);

    private sealed record Induction(
        SemanticExpression Array,
        TypeConstraint Element,
        long ElementSize,
        long Start,
        long Stride,
        SemanticExpression.Local Counter,
        long CounterStart,
        int Header,
        Assignment PointerStep,
        Assignment CounterStep)
    {
        /// <summary>p 在循环外的那次赋值（<c>p = arr + c0</c>）。</summary>
        public required Assignment PointerInit { get; init; }

        /// <summary>经临时量前进时那次 <c>t = p + s</c>（随后 <c>p = t</c>）；直接前进为 null。</summary>
        public Assignment? Temporary { get; init; }

        /// <summary>合成的下标：在 p 的初值之后置 0、紧跟 p 的每次前进加 <see cref="Increment"/>。</summary>
        public bool Synthesized { get; init; }

        public long Increment { get; init; }

        /// <summary>
        /// 整数偏移的归纳量（<c>v = c0</c>、<c>v += s</c>）：数组不在它身上，取自使用点的 <c>arr + v</c>。
        /// 那一点 <c>arr + v</c> 就是指针 <c>p = arr + c0</c>、<c>p += s</c> 在同一点的值，同一套公式；元素体积在使用点按数组类型核对。
        /// </summary>
        public bool Offset { get; init; }

        /// <summary>同步下标每轮前进的量 t（偏移归纳量在使用点核对 s = t·体积）。</summary>
        public long CounterIncrement { get; init; }

        /// <summary>
        /// 两个初值差出来的、元素体积整数倍的那部分不变量（<c>v = at * 72 + 32</c> 对 <c>i = 0</c> 差 72·at）：下标上的平移，元素是 <c>arr[i + 平移 + d]</c>。
        /// 只有常数差时为 null。
        /// </summary>
        public SemanticExpression? IndexShift { get; init; }

        /// <summary>
        /// 数组基址不是循环里不变的局部（是字段读之类）时，在 p 的初值那一点把它读进 <see cref="Array"/> 这个新局部：
        /// 那正是 p 取地址的那个数组对象，之后字段再变也不影响。为 null 表示 <see cref="Array"/> 本身就不变。
        /// </summary>
        public SemanticExpression? CapturedFrom { get; init; }
    }

    public static InductionPointerFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IAnalystCatalog catalog)
        {
            return new InductionPointerFoldingResult(method, 0);
        }

        // 被 ref/out 传参、取址(&x) 或被 Lambda 捕获改写的局部不可视作纯归纳指针或纯归纳计数器。
        var externallyMutated = SemanticDefinitions.ByRefArguments(method);
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal })
            {
                externallyMutated.Add(addrLocal.Id);
            }
            else if (node is SemanticExpression.Lambda lambda && !lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var captured in lambda.Body.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    externallyMutated.Add(captured.Id);
                }
            }
        }

        var assignments = new Dictionary<int, List<Assignment>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    if (!assignments.TryGetValue(local.Id, out var list))
                    {
                        assignments[local.Id] = list = [];
                    }

                    list.Add(new Assignment(block.Id, index, value));
                }
            }
        }

        foreach (var id in externallyMutated)
        {
            assignments.Remove(id);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var cfg = SemanticCfg.Build(method);
        var dominators = SemanticDominators.Compute(method);
        var exceptionTargets = method.Blocks.SelectMany(b => b.ExceptionSuccessors).ToHashSet();
        var loops = NaturalLoops(blocks, dominators)
            .Where(loop => !loop.Body.Any(exceptionTargets.Contains)
                && !loop.Body.Any(id => cfg.PredecessorsOf(id, includeExceptions: true).Any(p => !cfg.PredecessorsOf(id, includeExceptions: false).Contains(p))))
            .ToList();
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var inductions = new Dictionary<int, Induction>();
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        foreach (var (pointer, list) in assignments)
        {
            if (list.Count == 2
                && (TryInduction(pointer, list, assignments, blocks, dominators, loops, catalog, context, definitions, ref nextLocal)
                    ?? TryOffsetInduction(pointer, list, assignments, blocks, dominators, loops, definitions)) is { } found)
            {
                inductions[pointer] = found;
            }
        }

        if (inductions.Count == 0)
        {
            return new InductionPointerFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var holders = assignments
            .Where(pair => pair.Value.Count == 1 && OffsetUse(pair.Value[0].Value) is not null)
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
        var derived = DerivedHolders(assignments, holders);
        var joined = JoinedHolders(assignments, holders, derived);
        var single = assignments.Where(pair => pair.Value.Count == 1).ToDictionary(pair => pair.Key, pair => pair.Value[0]);
        var counters = Counters(assignments, blocks, dominators, loops);
        var folding = new Folding(inductions, holders, derived, joined, single, counters, loops, dominators, blocks, catalog, context);
        var built = new Dictionary<int, (ImmutableArray<SemanticStatement>.Builder Statements, bool Changed)>();
        // 合成下标的落点（初值之后、p 的每次前进之后）：按块记在改写后语句表里的位置，用到了才插。
        var insertions = new Dictionary<int, List<(int Position, int Pointer, int Slot)>>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = folding.Rewrite(statement, block.Id, index);
                changed |= next.Count != 1 || !ReferenceEquals(next[0], statement);
                statements.AddRange(next);
                foreach (var (pointer, induction) in inductions)
                {
                    var init = induction.PointerInit;
                    var isInit = init.Block == block.Id && init.Index == index;
                    var isStep = induction.PointerStep.Block == block.Id && induction.PointerStep.Index == index;
                    if (!isInit && !isStep)
                    {
                        continue;
                    }

                    if (!insertions.TryGetValue(block.Id, out var points))
                    {
                        insertions[block.Id] = points = [];
                    }

                    if (isInit && induction.CapturedFrom is not null)
                    {
                        // 数组的快照排在 p 的初值那句之前（p 的初值就在这一点读那个数组）。
                        points.Add((statements.Count - next.Count, pointer, Slot: 0));
                    }

                    if (induction.Synthesized)
                    {
                        points.Add((statements.Count, pointer, Slot: isInit ? 1 : 2));
                    }
                }
            }

            built[block.Id] = (statements, changed);
        }

        foreach (var (blockId, points) in insertions)
        {
            var (statements, changed) = built[blockId];
            // 同一位置上：数组快照（0）在前、下标置 0（1）/ 前进（2）在后；从后往前插，位置不乱。
            foreach (var (position, pointer, slot) in points.OrderByDescending(point => point.Position).ThenByDescending(point => point.Slot))
            {
                if (!folding.Used.Contains(pointer))
                {
                    continue;
                }

                var induction = inductions[pointer];
                SemanticStatement inserted;
                if (slot == 0)
                {
                    inserted = new SemanticStatement.Assign(induction.Array, induction.CapturedFrom!, induction.Array.Evidence);
                }
                else
                {
                    var counter = induction.Counter;
                    var evidence = counter.Evidence;
                    SemanticExpression value = slot == 1
                        ? new SemanticExpression.Constant(0L, counter.Type, evidence)
                        : new SemanticExpression.Binary(
                            "+",
                            counter,
                            new SemanticExpression.Constant(induction.Increment, counter.Type, evidence),
                            counter.Type,
                            evidence);
                    inserted = new SemanticStatement.Assign(counter, value, evidence);
                }

                statements.Insert(position, inserted);
                changed = true;
            }

            built[blockId] = (statements, changed);
        }

        // 汇合之后那次写按路下沉到各前驱：放在前驱的跳转之前（合成下标都已插好，它们在写之前）。
        foreach (var (blockId, sunk) in folding.Sunk)
        {
            var (statements, _) = built[blockId];
            statements.InsertRange(statements.Count - 1, sunk);
            built[blockId] = (statements, true);
        }

        foreach (var (blockId, (statements, changed)) in built)
        {
            if (changed)
            {
                rewritten[blockId] = new SemanticBlock(blockId, statements.ToImmutable(), blocks[blockId].ExceptionSuccessors);
            }
        }

        return folding.Folded == 0
            ? new InductionPointerFoldingResult(method, 0)
            : new InductionPointerFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folding.Folded);
    }

    /// <summary>
    /// p 的两次赋值一次在循环外（<c>arr + c0</c>）、一次在循环里（<c>p + s</c>）；某个下标 i 也只赋两次
    /// （循环外一个常数、循环里 <c>i + t</c>）。循环只有一条回边、里面没有内层循环，两次前进都支配回边。
    /// </summary>
    private static Induction? TryInduction(
        int pointer,
        List<Assignment> list,
        Dictionary<int, List<Assignment>> assignments,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyList<NaturalLoop> loops,
        IAnalystCatalog catalog,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int nextLocal)
    {
        var step = list.FirstOrDefault(item => Advance(item, pointer, assignments, dominators) is { Stride: not 0 });
        var init = list.FirstOrDefault(item => !ReferenceEquals(item, step));
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INDUCTION") == "1" && step is not null && init is not null)
        {
            var loop = InnermostLoop(step.Block, loops);
            var basis = ArrayBase(init.Value);
            Console.Error.WriteLine(
                $"[induction] p={pointer} step={Advance(step, pointer, assignments, dominators)?.Stride} loop={(loop is { } shown ? shown.Header + ":" + string.Join(",", shown.Latches) : "-")}"
                + $" outside={(loop is { } h ? Outside(init.Block, h.Header, dominators) : false)}"
                + $" latch={(loop is { } l ? l.Latches.All(latch => dominators.Dominates(step.Block, latch)) : false)}"
                + $" base={(basis is var (a, c) ? SemanticDump.Expression(a) + "+" + c : "-")}"
                + $" invariant={(basis is var (a2, _) && loop is { } h2 ? Invariant(a2, h2.Header, assignments, dominators) : false)}"
                + $" size={(basis is var (a3, _) && ManagedArrayType.TryElement(a3.Type, out var traced) && Normalize(traced, catalog, context) is { } normalized ? ElementSize(normalized, catalog, context).ToString() : "-")}");
        }

        // 初值也可以停在一个符号下标上（`p = (arr + 32) + (n0 << 2)`、计数器同样从 n0 起步：从中间某格往后扫，g2 StaticShadowMap
        // RedistributeTileCentersEvenly）：那时 p − 体积·i 照样不变，等于从 arr + c 起、下标从 0 起（下面配计数器时核对 n0）。
        // 也可以从外层的游标起步（<see cref="OuterCursorBases"/>）：每个和它同步的外层计数器各给一个候选，计数器从哪个起步就用哪个。
        List<(SemanticExpression Array, long Start, SemanticExpression.Local Index, long Scale)> symbolic =
            init is null || ArrayBase(init.Value) is not null
                ? []
                : SymbolicBase(init, assignments) is { } direct
                    ? [direct]
                    : OuterCursorBases(init, assignments, blocks, dominators, loops, catalog, context);
        // 初值是一般的仿射式（Cinemachine SplineHelpers 倒着扫：`p = ctrl1 + ((long)(n − 3) << 4) + 48`，计数器从 n − 3 起每轮 −1）：
        // 进循环时 p − 体积·i 是「数组 + 常数」，常数就是起点。数组取初值里系数为 1 的那个托管数组原子；每个计数器候选在下面按
        // AddressForm 核对两次初值的差（与 Related 同一种代数），上面两种只认整颗形状的写法都是它的特例。
        SemanticExpression? affineArray = null;
        string? affineKey = null;
        var affineInit = init is not null && ArrayBase(init.Value) is null && symbolic.Count == 0
            ? AddressForm.Of(init.Value, definitions)
            : null;
        if (affineInit is not null)
        {
            foreach (var (key, coefficient) in affineInit.Terms)
            {
                if (coefficient == 1
                    && affineInit.Atoms.TryGetValue(key, out var atom)
                    && atom.Type is not TypeConstraint.ManagedByRef
                    && ManagedArrayType.IsSingleDimensional(atom.Type)
                    && ManagedArrayType.TryElement(atom.Type, out _))
                {
                    (affineArray, affineKey) = (atom, key);
                    break;
                }
            }
        }

        if (step is null
            || init is null
            || Advance(step, pointer, assignments, dominators) is not var (stride, temporary, copies)
            || InnermostLoop(step.Block, loops) is not { Header: var header, Latches: var latches }
            || !Inside(temporary, copies, step, header, dominators, blocks)
            || !Outside(init.Block, header, dominators)
            || !latches.All(latch => dominators.Dominates(step.Block, latch))
            || (symbolic.Count > 0
                    ? (symbolic[0].Array, symbolic[0].Start)
                    : ArrayBase(init.Value) ?? (affineArray is not null ? (affineArray, 0L) : null)) is not var (array, start)
            || !(Invariant(array, header, assignments, dominators) || Pure(array))
            || array.Type is TypeConstraint.ManagedByRef
            || !ManagedArrayType.IsSingleDimensional(array.Type)
            || !ManagedArrayType.TryElement(array.Type, out var declared)
            || Normalize(declared, catalog, context) is not { } element
            || ElementSize(element, catalog, context) is not (> 0 and var size))
        {
            return null;
        }

        foreach (var (counter, counterList) in assignments)
        {
            if (counter == pointer || counterList.Count != 2)
            {
                continue;
            }

            var counterStep = counterList.FirstOrDefault(item => Advance(item, counter, assignments, dominators) is { Stride: not 0 });
            var counterInit = counterList.FirstOrDefault(item => !ReferenceEquals(item, counterStep));
            var counterStart = 0L;
            var matched = counterInit is null
                ? -1
                : symbolic.FindIndex(from => from.Scale == size
                    && (counterInit.Value is SemanticExpression.Local { Id: var startId }
                            && startId == from.Index.Id
                            && (Unchanged(from.Index.Id, init, counterInit, blocks) || Unchanged(from.Index.Id, counterInit, init, blocks))
                        // 初值里的下标就是这个计数器本身（`j = n - 1; q = &a[0].z + j·12`，两端往中间走的交换）：计数器先置初值、
                        // 支配 p 的初值，两者都在循环外同一层，p 的初值读到的就是计数器的初值。
                        || from.Index.Id == counter && Precedes(counterInit, init, dominators)));
            long? affineStart = null;
            if (affineInit is not null && counterInit is not null)
            {
                var counterForm = AddressForm.Of(counterInit.Value, definitions);
                var residual = affineInit.Minus(counterForm.Times(size));
                if (residual.Terms.Count == 1
                    && residual.Terms.TryGetValue(affineKey!, out var arrayCoefficient)
                    && arrayCoefficient == 1
                    && affineInit.Atoms.Where(pair => pair.Key != affineKey).Select(pair => pair.Value)
                        .Concat(counterForm.Atoms.Values)
                        .All(atom => SameValueBetween(atom, init, counterInit, counter, blocks, dominators, definitions)))
                {
                    affineStart = residual.Constant;
                }
            }

            if (counterStep is null
                || counterInit is null
                || Advance(counterStep, counter, assignments, dominators) is not var (increment, counterTemporary, counterCopies)
                || stride != increment * size
                || !Inside(counterTemporary, counterCopies, counterStep, header, dominators, blocks)
                || (symbolic.Count > 0
                    ? matched < 0
                    : affineInit is not null
                        ? affineStart is null
                        : !SemanticConstants.TryInt64(counterInit.Value, out counterStart))
                || !Outside(counterInit.Block, header, dominators)
                || EnclosingHeader(counterInit.Block, loops) != EnclosingHeader(init.Block, loops)
                || !dominators.Dominates(header, counterStep.Block)
                || !SameLevel(counterStep.Block, header, loops)
                || !latches.All(latch => dominators.Dominates(counterStep.Block, latch))
                || blocks[counterStep.Block].Statements[counterStep.Index] is not SemanticStatement.Assign { Target: SemanticExpression.Local counterLocal })
            {
                continue;
            }

            return Captured(new Induction(array, element, size, matched >= 0 ? symbolic[matched].Start : affineStart ?? start, stride, counterLocal, counterStart, header, step, counterStep) { PointerInit = init, Temporary = temporary }, header, assignments, dominators, ref nextLocal);
        }

        // 没有同步前进的现成下标：合成一个。它在 p 的初值之后置 0、紧跟 p 的每次前进加 s / 体积，
        // 两者在循环里任何一点的进度都相同，于是 p = arr + c0 + 体积·i 恒成立——i 就是元素下标。
        // 初值停在符号下标上时合成的下标说不出从哪起，不合成。
        if (stride % size != 0 || symbolic.Count > 0 || affineInit is not null)
        {
            return null;
        }

        var evidence = init.Value.Evidence;
        var synthesized = new SemanticExpression.Local(
            nextLocal++,
            null,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);
        return Captured(
            new Induction(array, element, size, start, stride, synthesized, 0, header, step, step)
            {
                PointerInit = init,
                Temporary = temporary,
                Synthesized = true,
                Increment = stride / size
            },
            header,
            assignments,
            dominators,
            ref nextLocal);
    }

    /// <summary>
    /// 整数偏移的归纳量：循环外 <c>v = c0</c>，循环里 <c>v += s</c>（支配回边，可经拆 φ 的临时量、可为负），且有一个同步前进的现成下标
    /// （循环外置初值、循环里 <c>i += t</c>，s 是 t 的整数倍）。两个初值都是常数，或两者差 s / t 倍加常数（<see cref="Related"/>）。
    /// 数组与元素体积留到使用点（<c>arr + v</c>）再定。
    /// </summary>
    private static Induction? TryOffsetInduction(
        int offset,
        List<Assignment> list,
        Dictionary<int, List<Assignment>> assignments,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyList<NaturalLoop> loops,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var step = list.FirstOrDefault(item => Advance(item, offset, assignments, dominators) is { Stride: not 0 });
        var init = list.FirstOrDefault(item => !ReferenceEquals(item, step));
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INDUCTION") == "1" && step is not null && init is not null)
        {
            var loop = InnermostLoop(step.Block, loops);
            Console.Error.WriteLine(
                $"[induction-offset] v={offset} step={Advance(step, offset, assignments, dominators)?.Stride}"
                + $" loop={(loop is { } shown ? shown.Header + ":" + string.Join(",", shown.Latches) : "-")}"
                + $" outside={(loop is { } h ? Outside(init.Block, h.Header, dominators) : false)}"
                + $" latch={(loop is { } l ? l.Latches.All(latch => dominators.Dominates(step.Block, latch)) : false)}"
                + $" init={SemanticDump.Expression(init.Value)} form={AddressForm.Of(init.Value, definitions)}");
        }

        if (step is null
            || init is null
            || Advance(step, offset, assignments, dominators) is not var (stride, temporary, copies)
            || InnermostLoop(step.Block, loops) is not { Header: var header, Latches: var latches }
            || !Inside(temporary, copies, step, header, dominators, blocks)
            || !Outside(init.Block, header, dominators)
            || !latches.All(latch => dominators.Dominates(step.Block, latch)))
        {
            return null;
        }

        var constantStart = SemanticConstants.TryInt64(init.Value, out var start);

        foreach (var (counter, counterList) in assignments)
        {
            if (counter == offset || counterList.Count != 2)
            {
                continue;
            }

            var counterStep = counterList.FirstOrDefault(item => Advance(item, counter, assignments, dominators) is { Stride: not 0 });
            var counterInit = counterList.FirstOrDefault(item => !ReferenceEquals(item, counterStep));
            if (counterStep is null
                || counterInit is null
                || Advance(counterStep, counter, assignments, dominators) is not var (increment, counterTemporary, counterCopies)
                || stride % increment != 0
                || !Inside(counterTemporary, counterCopies, counterStep, header, dominators, blocks)
                || !Outside(counterInit.Block, header, dominators)
                || EnclosingHeader(counterInit.Block, loops) != EnclosingHeader(init.Block, loops)
                || !dominators.Dominates(header, counterStep.Block)
                || !SameLevel(counterStep.Block, header, loops)
                || !latches.All(latch => dominators.Dominates(counterStep.Block, latch))
                || blocks[counterStep.Block].Statements[counterStep.Index] is not SemanticStatement.Assign { Target: SemanticExpression.Local counterLocal })
            {
                continue;
            }

            // 两个初值都是常数；或两个初值之间差 (s / t) 倍加一个常数（<see cref="Related"/>）：
            // 两种都让 v = c0 + (s / t)·(i − n0) 在进循环时成立。
            // 差里还有 (s / t) 整数倍的不变量时（g3 Dreamteck Spline.Break：`v = at * 72 + 32`，下标 i 从 0 起，v 每轮 +72），
            // 那几倍就是下标上的平移：v = c0 + (s / t)·(i + 平移)，`arr + v` 是 `arr[i + at]`。以前留成 `memcpy(t, points + v, 72)`。
            long counterStart;
            SemanticExpression? shift = null;
            if (!(constantStart && SemanticConstants.TryInt64(counterInit.Value, out counterStart)))
            {
                if (Related(init, counterInit, counterLocal, stride / increment, definitions, blocks, dominators) is { } constant)
                {
                    start = constant;
                }
                else if (OuterLockstepDifference(init, counterInit, stride / increment, assignments, blocks, dominators, loops) is { } outer)
                {
                    start = outer;
                }
                else if (ScaledShift(init, counterInit, counterLocal.Id, stride / increment, definitions, blocks, dominators) is var (shifted, remainder))
                {
                    start = remainder;
                    shift = shifted;
                }
                else
                {
                    continue;
                }

                counterStart = 0;
            }

            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INDUCTION") == "1")
            {
                Console.Error.WriteLine($"[induction-offset-ok] v={offset} counter={counterLocal.Id} start={start} counterStart={counterStart} stride={stride} increment={increment}");
            }

            return new Induction(null!, null!, 0, start, stride, counterLocal, counterStart, header, step, counterStep)
            {
                PointerInit = init,
                Offset = true,
                CounterIncrement = increment,
                IndexShift = shift
            };
        }

        return null;
    }

    /// <summary>数组基址在循环里会变（字段读）时换成在 p 的初值处读进来的新局部。</summary>
    private static Induction Captured(
        Induction induction,
        int header,
        Dictionary<int, List<Assignment>> assignments,
        SemanticDominators dominators,
        ref int nextLocal)
    {
        if (Invariant(induction.Array, header, assignments, dominators))
        {
            return induction;
        }

        var captured = new SemanticExpression.Local(nextLocal++, null, induction.Array.Type, induction.Array.Evidence);
        return induction with { Array = captured, CapturedFrom = induction.Array };
    }

    /// <summary>
    /// 只赋一次、值是某个持有者（<c>h = arr + v</c>）加减常数的局部：记下它落在哪个持有者上、差多少。
    /// 链可以接好几层（<c>q = h - 300; r = q + 8</c>）。
    /// </summary>
    private static Dictionary<int, (SemanticExpression.Local Base, long Extra)> DerivedHolders(
        Dictionary<int, List<Assignment>> assignments,
        Dictionary<int, Assignment> holders)
    {
        var derived = new Dictionary<int, (SemanticExpression.Local Base, long Extra)>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (local, list) in assignments)
            {
                if (list.Count != 1
                    || holders.ContainsKey(local)
                    || derived.ContainsKey(local)
                    || Sum(list[0].Value) is not (SemanticExpression.Local { Id: var from } basis, var extra)
                    || from == local)
                {
                    continue;
                }

                if (holders.ContainsKey(from))
                {
                    derived[local] = (basis, extra);
                    changed = true;
                }
                else if (derived.TryGetValue(from, out var through))
                {
                    derived[local] = (through.Base, through.Extra + extra);
                    changed = true;
                }
            }
        }

        return derived;
    }

    /// <summary>
    /// 赋值不止一次、每一次都是某个持有者（或直接按下标算出的 <c>arr + i·体积</c>）加减常数的局部
    /// （几条路各算一次 <c>q = h_k + 32</c> 再汇合）：记下每一次落在哪个基上、差多少。
    /// 使用点按每一路各算一遍（<see cref="Folding"/> 里的 Agreed）。
    /// </summary>
    private static Dictionary<int, ImmutableArray<(SemanticExpression.Local Base, long Extra, Assignment Definition)>> JoinedHolders(
        Dictionary<int, List<Assignment>> assignments,
        Dictionary<int, Assignment> holders,
        Dictionary<int, (SemanticExpression.Local Base, long Extra)> derived)
    {
        var joined = new Dictionary<int, ImmutableArray<(SemanticExpression.Local Base, long Extra, Assignment Definition)>>();
        foreach (var (local, list) in assignments)
        {
            if (list.Count < 2 || holders.ContainsKey(local) || derived.ContainsKey(local))
            {
                continue;
            }

            var routes = ImmutableArray.CreateBuilder<(SemanticExpression.Local Base, long Extra, Assignment Definition)>(list.Count);
            foreach (var definition in list)
            {
                if (Sum(definition.Value) is not (SemanticExpression.Local { Id: var from } basis, var extra) || from == local)
                {
                    break;
                }

                if (holders.ContainsKey(from)
                    || assignments.TryGetValue(from, out var baseList) && baseList.Count == 1 && ScaledIndex(baseList[0].Value) is not null)
                {
                    routes.Add((basis, extra, definition));
                }
                else if (derived.TryGetValue(from, out var through))
                {
                    routes.Add((through.Base, through.Extra + extra, definition));
                }
                else
                {
                    break;
                }
            }

            if (routes.Count == list.Count)
            {
                joined[local] = routes.MoveToImmutable();
            }
        }

        return joined;
    }

    /// <summary><c>arr + i·c</c>（加法或 <c>ptr.add</c>，乘法两侧顺序不限），arr 是托管数组：返回 arr、i 与 c。</summary>
    private static (SemanticExpression Array, SemanticExpression Index, long Scale)? ScaledIndex(SemanticExpression value)
    {
        var (left, right) = value switch
        {
            SemanticExpression.Binary { Operator: "+" } sum => (sum.Left, sum.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } => (a, b),
            _ => (null, null)
        };
        foreach (var (array, product) in new[] { (left, right), (right, left) })
        {
            if (array is not null
                && array.Type is not TypeConstraint.ManagedByRef
                && ManagedArrayType.IsSingleDimensional(array.Type)
                && ManagedArrayType.TryElement(array.Type, out _)
                && product is SemanticExpression.Binary { Operator: "*" } times)
            {
                if (SemanticConstants.TryInt64(times.Right, out var scale))
                {
                    return (array, times.Left, scale);
                }

                if (SemanticConstants.TryInt64(times.Left, out scale))
                {
                    return (array, times.Right, scale);
                }
            }
        }

        return null;
    }

    /// <summary>一个计数器：循环外置常数初值、循环里每轮前进同样多（<see cref="Counters"/>）。</summary>
    private sealed record Counter(SemanticExpression.Local Local, long Start, long Increment, int Header, int Enclosing, Assignment Step);

    /// <summary>
    /// 只赋两次的局部里，那些循环外置常数、循环里每轮前进一次（前进支配每个尾块）的：初值、步长、循环头都相同、
    /// 又在同一层循环里置初值的两个计数器，在循环里进度相同的任何一点都相等（<see cref="Folding"/> 里比对几路地址时用）。
    /// </summary>
    private static Dictionary<int, Counter> Counters(
        Dictionary<int, List<Assignment>> assignments,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyList<NaturalLoop> loops)
    {
        var counters = new Dictionary<int, Counter>();
        foreach (var (local, list) in assignments)
        {
            if (list.Count != 2)
            {
                continue;
            }

            var step = list.FirstOrDefault(item => Advance(item, local, assignments, dominators) is { Stride: not 0 });
            var init = list.FirstOrDefault(item => !ReferenceEquals(item, step));
            if (step is null
                || init is null
                || Advance(step, local, assignments, dominators) is not var (increment, temporary, copies)
                || !SemanticConstants.TryInt64(init.Value, out var start)
                || InnermostLoop(step.Block, loops) is not { Header: var header, Latches: var latches }
                || !Inside(temporary, copies, step, header, dominators, blocks)
                || !Outside(init.Block, header, dominators)
                || !latches.All(latch => dominators.Dominates(step.Block, latch))
                || blocks[step.Block].Statements[step.Index] is not SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                continue;
            }

            counters[local] = new Counter(target, start, increment, header, EnclosingHeader(init.Block, loops), step);
        }

        return counters;
    }

    /// <summary>没有副作用、读它不改变任何状态的表达式：局部、形参、常数、字段链（接收者也纯）。</summary>
    private static bool Pure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { Receiver: var receiver } => receiver is null || Pure(receiver),
            _ => false
        };

    internal sealed record NaturalLoop(int Header, ImmutableArray<int> Latches, HashSet<int> Body);

    /// <summary>
    /// 自然循环：回边（尾块 → 头块，头块支配尾块）按头块归组，循环体是头块加上从各尾块逆着走、不经过头块能到的块。
    /// </summary>
    internal static List<NaturalLoop> NaturalLoops(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators)
    {
        var predecessors = new Dictionary<int, List<int>>();
        var latches = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
                if (dominators.Dominates(successor, block.Id))
                {
                    if (!latches.TryGetValue(successor, out var tails))
                    {
                        latches[successor] = tails = [];
                    }

                    tails.Add(block.Id);
                }
            }
        }

        var loops = new List<NaturalLoop>();
        foreach (var (header, tails) in latches)
        {
            var body = new HashSet<int> { header };
            var pending = new Stack<int>(tails);
            while (pending.Count > 0)
            {
                var current = pending.Pop();
                if (!body.Add(current))
                {
                    continue;
                }

                foreach (var predecessor in predecessors.GetValueOrDefault(current) ?? [])
                {
                    pending.Push(predecessor);
                }
            }

            loops.Add(new NaturalLoop(header, [.. tails], body));
        }

        return loops;
    }

    /// <summary>
    /// 包住这一块的最内层循环（可归约图里循环体互相嵌套，取体最小的那个）。头块可以有几条回边（<c>continue</c>），前进要支配每一个尾块。
    /// 体里可以还有内层循环：这一块（前进所在）不在任何内层循环里，每轮恰好执行一次；内层循环里的点一轮里会走过多次，
    /// 可那时 p 和下标都不动，关系照样成立（进度按支配 / 可达算，从前进那块不经回边走不进内层循环里在它之前的块）。
    /// 下标的前进也得在这一层（<see cref="SameLevel"/>），否则内层循环会让它一轮里前进多次。
    /// </summary>
    private static NaturalLoop? InnermostLoop(int inside, IReadOnlyList<NaturalLoop> loops)
    {
        NaturalLoop? innermost = null;
        foreach (var loop in loops)
        {
            if (loop.Body.Contains(inside) && (innermost is null || loop.Body.Count < innermost.Body.Count))
            {
                innermost = loop;
            }
        }

        return innermost;
    }

    /// <summary>这一块直接在头为 <paramref name="header"/> 的那层循环里（不在它的内层循环里）。</summary>
    private static bool SameLevel(int block, int header, IReadOnlyList<NaturalLoop> loops) =>
        EnclosingHeader(block, loops) == header;

    /// <summary>
    /// 包住这一块的最内层循环的头块（不在任何循环里为 -1）。p 与下标的初值得在同一层：外层每一轮都重新置一次的那个
    /// 与只在进外层之前置一次的那个，到了外层第二轮就不再同步。
    /// </summary>
    private static int EnclosingHeader(int block, IReadOnlyList<NaturalLoop> loops) =>
        loops.Where(loop => loop.Body.Contains(block)).MinBy(loop => loop.Body.Count)?.Header ?? -1;

    /// <summary>在循环外：支配循环头，循环头不支配它。</summary>
    private static bool Outside(int block, int header, SemanticDominators dominators) =>
        block != header && dominators.Dominates(block, header) && !dominators.Dominates(header, block);

    /// <summary>
    /// 一次前进（步长可正可负）。拆 φ 会留下两种拷贝，都还是每轮前进一次：
    /// <list type="bullet">
    /// <item><c>v = v + s</c>；</item>
    /// <item>新值先放进只赋一次的临时量：<c>t = v + s; …; v = t</c>，t 的定义先于这次拷贝；</item>
    /// <item>旧值先拷进临时量：<c>t = v; …; v = t + s</c>，t 的每次定义都是 v 的拷贝。</item>
    /// </list>
    /// 临时量是不是这一轮的值由调用方按循环头核对（<see cref="Inside"/>）。
    /// </summary>
    private static (long Stride, Assignment? Temporary, ImmutableArray<Assignment> Copies)? Advance(
        Assignment item,
        int local,
        Dictionary<int, List<Assignment>> assignments,
        SemanticDominators dominators)
    {
        if (Step(item.Value, local) is { } direct)
        {
            return (direct, null, []);
        }

        if (item.Value is SemanticExpression.Local { Id: var temporary }
            && temporary != local
            && assignments.TryGetValue(temporary, out var definitions)
            && definitions.Count == 1
            && Step(definitions[0].Value, local) is { } through
            && Precedes(definitions[0], item, dominators))
        {
            return (through, definitions[0], []);
        }

        return Sum(item.Value) is (SemanticExpression.Local { Id: var old }, var addend)
            && old != local
            && assignments.TryGetValue(old, out var copies)
            && copies.All(copy => copy.Value is SemanticExpression.Local { Id: var source } && source == local)
                ? (addend, null, [.. copies])
                : null;
    }

    /// <summary>
    /// 经临时量的前进，临时量得是这一轮的值：
    /// 新值临时量在循环里算出（头块支配它；在循环外算出的 t 每轮都是同一个值，<c>v = t</c> 不是前进）；
    /// 旧值临时量则要每轮从循环头走到这次前进都经过某次 <c>t = v</c>（去掉那几处之后从头块走不到前进；
    /// 循环外的拷贝挡不住循环里的路），v 只在这次前进时改变，那一刻 t 就是本轮的 v。
    /// </summary>
    private static bool Inside(
        Assignment? temporary,
        ImmutableArray<Assignment> copies,
        Assignment step,
        int header,
        SemanticDominators dominators,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (temporary is not null)
        {
            return dominators.Dominates(header, temporary.Block);
        }

        if (copies.IsDefaultOrEmpty)
        {
            return true;
        }

        var firstCopy = copies.GroupBy(copy => copy.Block).ToDictionary(group => group.Key, group => group.Min(copy => copy.Index));
        bool Cuts(int block) => firstCopy.TryGetValue(block, out var at) && (block != step.Block || at < step.Index);
        if (Cuts(header) || header == step.Block)
        {
            return Cuts(header);
        }

        var seen = new HashSet<int> { header };
        var pending = new Stack<int>();
        pending.Push(header);
        while (pending.Count > 0)
        {
            if (!blocks.TryGetValue(pending.Pop(), out var current))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(current))
            {
                if (successor == header || !dominators.Dominates(header, successor) || Cuts(successor))
                {
                    continue;
                }

                if (successor == step.Block)
                {
                    return false;
                }

                if (seen.Add(successor))
                {
                    pending.Push(successor);
                }
            }
        }

        return true;
    }

    /// <summary><paramref name="first"/> 在 <paramref name="second"/> 之前执行：同块看先后，不同块看支配。</summary>
    private static bool Precedes(Assignment first, Assignment second, SemanticDominators dominators) =>
        first.Block == second.Block ? first.Index < second.Index : dominators.Dominates(first.Block, second.Block);

    /// <summary>
    /// 偏移与下标的初值差 m 倍加常数（v₀ = m·i₀ + c）时的 c，按线性形（<see cref="AddressForm"/>）逐项比对：
    /// <list type="bullet">
    /// <item>v 的初值直接按下标算出（<c>v = i &lt;&lt; 4</c>），下标先置了初值；</item>
    /// <item>两边从同一批值线性算出（<c>i = id; v = (id + 2·id) &lt;&lt; 2</c>）。原子只能是形参或单赋值局部：
    /// 它们在两次置初值时是同一个值；字段读、调用、多次赋值的局部在两处可能不同。</item>
    /// </list>
    /// </summary>
    private static long? Related(
        Assignment offsetInit,
        Assignment counterInit,
        SemanticExpression.Local counter,
        long scale,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators)
    {
        var offset = AddressForm.Of(offsetInit.Value, definitions);
        var counterKey = AddressForm.AtomKey(counter);
        if (offset.Terms.TryGetValue(counterKey, out var direct))
        {
            return offset.Terms.Count == 1 && direct == scale && Precedes(counterInit, offsetInit, dominators)
                ? offset.Constant
                : null;
        }

        var start = AddressForm.Of(counterInit.Value, definitions);
        return offset.TryDistance(start.Times(scale), out var constant)
            && offset.Atoms.Values.Concat(start.Atoms.Values).All(atom =>
                SameValueBetween(atom, offsetInit, counterInit, counter.Id, blocks, dominators, definitions))
                ? constant
                : null;
    }

    /// <summary>
    /// 内层的偏移与计数器从外层两颗同步前进的归纳量起步（<c>v = W; i = K</c>，外层里 W 每轮 +s、K 每轮 +t，s = scale·t）：
    /// ootii ActorController.ProcessGrounding 的 <c>for (i …) for (j = i + 1 …)</c>，内层字节偏移从外层的 12·i 起、计数器从 i + 1 起。
    /// 外层里 W = w0 + s·(n + a_W)、K = k0 + t·(n + a_K)，W − scale·K 恒等于 w0 − scale·k0 + s·(a_W − a_K)（a 是这一轮到读它那一点前进的次数），
    /// 进内层时就是 v − scale·i 的常数，与 <see cref="Related"/> 给的同一种。W、K 的认法与外层游标相同（<see cref="OuterCursorBases"/>）。
    /// </summary>
    private static long? OuterLockstepDifference(
        Assignment offsetInit,
        Assignment counterInit,
        long scale,
        Dictionary<int, List<Assignment>> assignments,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyList<NaturalLoop> loops)
    {
        if (offsetInit.Value is not SemanticExpression.Local { Id: var outerOffset }
            || counterInit.Value is not SemanticExpression.Local { Id: var outerCounter }
            || outerOffset == outerCounter
            || OuterInduction(outerOffset) is not var (offsetStart, offsetStride, offsetStep, offsetOrigin, header)
            || OuterInduction(outerCounter) is not var (counterStart, counterStride, counterStep, counterOrigin, counterHeader)
            || counterHeader != header
            || offsetStride != scale * counterStride
            || EnclosingHeader(offsetOrigin.Block, loops) != EnclosingHeader(counterOrigin.Block, loops)
            || !dominators.Dominates(header, offsetInit.Block)
            || !dominators.Dominates(header, counterInit.Block)
            || !SameLevel(offsetInit.Block, header, loops)
            || !SameLevel(counterInit.Block, header, loops)
            || Progress(offsetStep, offsetInit, dominators, header, blocks) is not { } offsetAdvanced
            || Progress(counterStep, counterInit, dominators, header, blocks) is not { } counterAdvanced)
        {
            return null;
        }

        return offsetStart - scale * counterStart + offsetStride * (offsetAdvanced - counterAdvanced);

        // 循环外一次常数初值、循环里每轮前进一次（支配每个尾块）的局部：初值、步长、前进那句、初值那句、循环头。
        (long Start, long Stride, Assignment Step, Assignment Origin, int Header)? OuterInduction(int local)
        {
            if (!assignments.TryGetValue(local, out var list) || list.Count != 2)
            {
                return null;
            }

            var step = list.FirstOrDefault(item => Advance(item, local, assignments, dominators) is { Stride: not 0 });
            var origin = list.FirstOrDefault(item => !ReferenceEquals(item, step));
            return step is null
                || origin is null
                || Advance(step, local, assignments, dominators) is not var (stride, temporary, copies)
                || InnermostLoop(step.Block, loops) is not { Header: var loopHeader, Latches: var latches }
                || !Inside(temporary, copies, step, loopHeader, dominators, blocks)
                || !Outside(origin.Block, loopHeader, dominators)
                || !latches.All(latch => dominators.Dominates(step.Block, latch))
                || !SemanticConstants.TryInt64(origin.Value, out var start)
                    ? null
                    : (start, stride, step, origin, loopHeader);
        }
    }

    /// <summary>
    /// 偏移初值减去 scale 倍的下标初值之后，剩下的项系数都能被 scale 整除、原子都不会变（全方法没被赋值的形参、只赋一次的局部）：
    /// 返回 Σ(系数 / scale)·原子 与剩下的常数。全是常数的情形归 <see cref="Related"/>，这里不收。
    /// </summary>
    private static (SemanticExpression Shift, long Constant)? ScaledShift(
        Assignment offsetInit,
        Assignment counterInit,
        int counter,
        long scale,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators)
    {
        if (scale <= 0)
        {
            return null;
        }

        var offsetForm = AddressForm.Of(offsetInit.Value, definitions);
        var counterForm = AddressForm.Of(counterInit.Value, definitions);
        var residual = offsetForm.Minus(counterForm.Times(scale));
        if (residual.Terms.Count == 0)
        {
            return null;
        }

        // 被抵消掉的原子只需在两次初值之间保持同值；留进平移式的原子要在整个循环里保持不变。
        if (!offsetForm.Atoms.Where(pair => !residual.Terms.ContainsKey(pair.Key)).Select(pair => pair.Value)
            .Concat(counterForm.Atoms.Where(pair => !residual.Terms.ContainsKey(pair.Key)).Select(pair => pair.Value))
            .All(atom => SameValueBetween(atom, offsetInit, counterInit, counter, blocks, dominators, definitions)))
        {
            return null;
        }

        SemanticExpression? shift = null;
        foreach (var (key, coefficient) in residual.Terms)
        {
            if (coefficient % scale != 0
                || !residual.Atoms.TryGetValue(key, out var atom)
                || atom.Type is not TypeConstraint.Integer
                || !(atom is SemanticExpression.Local { Id: var id } && definitions.ContainsKey(id)
                    || atom is SemanticExpression.Parameter parameter && !AssignedParameter(parameter, blocks)))
            {
                return null;
            }

            var factor = coefficient / scale;
            var term = factor == 1
                ? atom
                : new SemanticExpression.Binary("*", atom, new SemanticExpression.Constant(factor, atom.Type, atom.Evidence), atom.Type, atom.Evidence);
            shift = shift is null ? term : new SemanticExpression.Binary("+", shift, term, shift.Type, atom.Evidence);
        }

        return (shift!, residual.Constant);
    }

    /// <summary>
    /// 原子 <paramref name="atom"/> 在两次初值点 <paramref name="first"/>、<paramref name="second"/> 读到的是同一个值：
    /// 全方法未赋值的形参、单赋值局部、或其中一处支配另一处且两者之间所有 CFG 路径上均无对该局部的赋值。
    /// 相比要求「全方法仅赋一次」，能覆盖前一个循环汇出的 φ 局部（如压缩写回下标 <c>num2</c> 传进清尾循环）。
    /// </summary>
    private static bool SameValueBetween(
        SemanticExpression atom,
        Assignment first,
        Assignment second,
        int counter,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (atom is SemanticExpression.Parameter parameter)
        {
            return !AssignedParameter(parameter, blocks);
        }

        if (atom is not SemanticExpression.Local { Id: var id })
        {
            return false;
        }

        if (definitions.ContainsKey(id))
        {
            return true;
        }

        if (id == counter && Precedes(second, first, dominators))
        {
            return true;
        }

        Assignment earlier;
        Assignment later;
        if (Precedes(first, second, dominators))
        {
            earlier = first;
            later = second;
        }
        else if (Precedes(second, first, dominators))
        {
            earlier = second;
            later = first;
        }
        else
        {
            return false;
        }

        if (earlier.Block == later.Block)
        {
            var statements = blocks[earlier.Block].Statements;
            for (var index = earlier.Index + 1; index < later.Index; index++)
            {
                if (AssignsLocal(statements[index], id))
                {
                    return false;
                }
            }

            return true;
        }

        var earlierStmts = blocks[earlier.Block].Statements;
        for (var index = earlier.Index + 1; index < earlierStmts.Length; index++)
        {
            if (AssignsLocal(earlierStmts[index], id))
            {
                return false;
            }
        }

        var laterStmts = blocks[later.Block].Statements;
        for (var index = 0; index < later.Index; index++)
        {
            if (AssignsLocal(laterStmts[index], id))
            {
                return false;
            }
        }

        var predecessors = new Dictionary<int, List<int>>(blocks.Count);
        foreach (var block in blocks.Values)
        {
            foreach (var succ in SuccessorIds(block))
            {
                if (!predecessors.TryGetValue(succ, out var list))
                {
                    list = [];
                    predecessors[succ] = list;
                }

                list.Add(block.Id);
            }
        }

        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        if (predecessors.TryGetValue(later.Block, out var directPreds))
        {
            foreach (var pred in directPreds)
            {
                if (pred != earlier.Block && visited.Add(pred))
                {
                    queue.Enqueue(pred);
                }
            }
        }

        while (queue.Count > 0)
        {
            var current = queue.Dequeue();
            if (current == later.Block)
            {
                // 若存在不经 earlier.Block 绕回 later.Block 的环，则 later.Index 及之后的写也会在下一圈到达 later.Index。
                for (var index = later.Index; index < laterStmts.Length; index++)
                {
                    if (AssignsLocal(laterStmts[index], id))
                    {
                        return false;
                    }
                }
            }
            else if (blocks.TryGetValue(current, out var midBlock))
            {
                foreach (var stmt in midBlock.Statements)
                {
                    if (AssignsLocal(stmt, id))
                    {
                        return false;
                    }
                }
            }

            if (predecessors.TryGetValue(current, out var preds))
            {
                foreach (var pred in preds)
                {
                    if (pred != earlier.Block && visited.Add(pred))
                    {
                        queue.Enqueue(pred);
                    }
                }
            }
        }

        return true;

        static bool AssignsLocal(SemanticStatement statement, int targetId) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == targetId;

        static IEnumerable<int> SuccessorIds(SemanticBlock block)
        {
            foreach (var handler in block.ExceptionSuccessors)
            {
                yield return handler;
            }

            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch { TargetBlock: var target }:
                    yield return target;
                    break;
                case SemanticStatement.ConditionalBranch { TrueBlock: var trueBlock, FalseBlock: var falseBlock }:
                    yield return trueBlock;
                    yield return falseBlock;
                    break;
            }
        }
    }

    private static bool AssignedParameter(SemanticExpression.Parameter parameter, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        blocks.Values.SelectMany(block => block.Statements).Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: var index } } && index == parameter.Index);

    /// <summary><c>x + 常数</c> / <c>ptr.add(常数, x)</c> 里 x 是 <paramref name="local"/> 本身时的步长。</summary>
    private static long? Step(SemanticExpression value, int local) =>
        Sum(value) is ({ } operand, var addend) && operand is SemanticExpression.Local { Id: var id } && id == local
            ? addend
            : null;

    private static (SemanticExpression Operand, long Addend)? Sum(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var constant) => (left, constant),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(left, out var constant) => (right, constant),
            SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var constant) => (left, -constant),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } when SemanticConstants.TryInt64(left, out var constant) => (right, constant),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } when SemanticConstants.TryInt64(right, out var constant) => (left, constant),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var left, var right] } when SemanticConstants.TryInt64(right, out var constant) => (left, -constant),
            // 前 / 后变址访存的回写值（`str s0, [p], #4` 之后的 p）：基址 + 立即数。
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var basis, var offset] }
                when SemanticConstants.TryInt64(offset, out var constant) => (basis, constant),
            _ => null
        };

    /// <summary><c>arr + v</c>（<c>ptr.add</c> 或加法，顺序不限）：v 是一个局部（不是数组），arr 是托管数组。</summary>
    private static (SemanticExpression Array, SemanticExpression.Local Offset)? OffsetUse(SemanticExpression value)
    {
        var (left, right) = value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } => (a, b),
            SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b } => (a, b),
            _ => (null, null)
        };
        return (left, right) switch
        {
            (SemanticExpression.Local offset, { } array) when !ManagedArrayType.TryElement(offset.Type, out _) && ManagedArrayType.TryElement(array.Type, out _) => (array, offset),
            ({ } array, SemanticExpression.Local offset) when !ManagedArrayType.TryElement(offset.Type, out _) && ManagedArrayType.TryElement(array.Type, out _) => (array, offset),
            _ => null
        };
    }

    /// <summary>
    /// <c>base + (n0 &lt;&lt; k)</c> / <c>base + n0·s</c>（顺序不限）：n0 是局部，base 是 <c>arr + c</c>，或定义是 <c>arr + c</c> 的局部
    /// （提到循环外的数据指针 <c>x26 = 32 + arr</c>）。那个局部只赋一次，或者它自己也是游标、在同一块里紧挨着先置了初值
    /// （<c>p = &amp;a[0].z; q = p + j·12</c>：tr LTUtility.reverse 两端往中间走，q 从 p 的初值算出）。
    /// </summary>
    private static (SemanticExpression Array, long Start, SemanticExpression.Local Index, long Scale)? SymbolicBase(
        Assignment init,
        Dictionary<int, List<Assignment>> assignments)
    {
        var (left, right) = init.Value switch
        {
            SemanticExpression.Binary { Operator: "+" } sum => (sum.Left, sum.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } => (a, b),
            _ => (null, null)
        };
        foreach (var (basis, scaled) in new[] { (left, right), (right, left) })
        {
            if (basis is null
                || scaled is null
                || ScaledLocal(scaled) is not var (index, scale)
                || (ArrayBase(basis)
                    ?? (basis is SemanticExpression.Local holder && assignments.TryGetValue(holder.Id, out var defined)
                        ? defined is [var only]
                            ? ArrayBase(only.Value)
                            : defined.LastOrDefault(definition => definition.Block == init.Block && definition.Index < init.Index) is { } near
                                ? ArrayBase(near.Value)
                                : null
                        : null)) is not var (array, start))
            {
                continue;
            }

            return (array, start, index, scale);
        }

        return null;
    }

    /// <summary>
    /// 内层游标从外层游标起步：<c>q = p; j = k; while (…) { …; q -= 44; j--; }</c>，p、k 是外层循环里同步前进的游标与计数器
    /// （ootii RaycastExt.Sort 的插入排序：外层 <c>p = &amp;a[0]</c>、<c>k = 2</c> 每轮各进一格，内层从 <c>&amp;a[k − 2]</c> 往回扫）。
    /// 外层里 p = arr + c0 + s·(n + aₚ)、k = k0 + t·(n + aₖ)（n 是外层已走完的轮数，aₚ / aₖ 是这一轮到起步那一点各前进了几次），
    /// s = t·体积时 p = arr + (c0 − 体积·k0 + s·(aₚ − aₖ)) + 体积·k：与 <see cref="SymbolicBase"/> 同一种初值，内层计数器从 k 起步时成立。
    /// p 的认法与 <see cref="TryInduction"/> 相同（循环外 <c>arr + c0</c>、循环里每轮前进一次）；起步那一点在外层这一层（不在别的内层循环里），
    /// 每个前进要么在它之前、要么在它之后（支配），这一轮的进度才说得清。每个和 p 同步的外层计数器各给一个候选。
    /// </summary>
    private static List<(SemanticExpression Array, long Start, SemanticExpression.Local Index, long Scale)> OuterCursorBases(
        Assignment init,
        Dictionary<int, List<Assignment>> assignments,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators,
        IReadOnlyList<NaturalLoop> loops,
        IAnalystCatalog catalog,
        TypeKey context)
    {
        var found = new List<(SemanticExpression Array, long Start, SemanticExpression.Local Index, long Scale)>();
        if (init.Value is not SemanticExpression.Local { Id: var outer }
            || !assignments.TryGetValue(outer, out var outerList)
            || outerList.Count != 2)
        {
            return found;
        }

        var step = outerList.FirstOrDefault(item => Advance(item, outer, assignments, dominators) is { Stride: not 0 });
        var start = outerList.FirstOrDefault(item => !ReferenceEquals(item, step));
        if (step is null
            || start is null
            || Advance(step, outer, assignments, dominators) is not var (stride, temporary, copies)
            || InnermostLoop(step.Block, loops) is not { Header: var header, Latches: var latches }
            || !Inside(temporary, copies, step, header, dominators, blocks)
            || !Outside(start.Block, header, dominators)
            || !latches.All(latch => dominators.Dominates(step.Block, latch))
            || ArrayBase(start.Value) is not var (array, origin)
            || !(Invariant(array, header, assignments, dominators) || Pure(array))
            || !ManagedArrayType.TryElement(array.Type, out var declared)
            || Normalize(declared, catalog, context) is not { } element
            || ElementSize(element, catalog, context) is not (> 0 and var size)
            || !dominators.Dominates(header, init.Block)
            || !SameLevel(init.Block, header, loops)
            || Progress(step, init, dominators, header, blocks) is not { } pointerAdvanced)
        {
            return found;
        }

        foreach (var (counter, counterList) in assignments)
        {
            if (counter == outer || counterList.Count != 2)
            {
                continue;
            }

            var counterStep = counterList.FirstOrDefault(item => Advance(item, counter, assignments, dominators) is { Stride: not 0 });
            var counterInit = counterList.FirstOrDefault(item => !ReferenceEquals(item, counterStep));
            if (counterStep is null
                || counterInit is null
                || Advance(counterStep, counter, assignments, dominators) is not var (increment, counterTemporary, counterCopies)
                || stride != increment * size
                || !Inside(counterTemporary, counterCopies, counterStep, header, dominators, blocks)
                || !SemanticConstants.TryInt64(counterInit.Value, out var counterStart)
                || !Outside(counterInit.Block, header, dominators)
                || EnclosingHeader(counterInit.Block, loops) != EnclosingHeader(start.Block, loops)
                || !SameLevel(counterStep.Block, header, loops)
                || !latches.All(latch => dominators.Dominates(counterStep.Block, latch))
                || Progress(counterStep, init, dominators, header, blocks) is not { } counterAdvanced
                || blocks[counterStep.Block].Statements[counterStep.Index] is not SemanticStatement.Assign { Target: SemanticExpression.Local counterLocal })
            {
                continue;
            }

            found.Add((array, origin - size * counterStart + stride * (pointerAdvanced - counterAdvanced), counterLocal, size));
        }

        return found;
    }

    /// <summary>
    /// 这一轮里一次前进在 <paramref name="point"/> 之前执行了几次：前进在它之前（同块靠前或支配它）为 1；从前进那句不经循环头走不到它
    /// （它在前进之前，或在前进走不到的一臂上：ProcessGrounding 的内层起步在 `if (i + 1 &lt; n)` 里，外层的前进在 if 之后）为 0；说不清为 null。
    /// 两处都在同一层循环里（不在内层循环里），一轮里各只经过一次。
    /// </summary>
    private static int? Progress(
        Assignment advance,
        Assignment point,
        SemanticDominators dominators,
        int header,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (Precedes(advance, point, dominators))
        {
            return 1;
        }

        if (Precedes(point, advance, dominators))
        {
            return 0;
        }

        // 从前进那句往后、不经循环头能不能走到这一点。
        if (advance.Block == point.Block)
        {
            return point.Index > advance.Index ? null : 0;
        }

        var seen = new HashSet<int> { advance.Block };
        var pending = new Stack<int>();
        pending.Push(advance.Block);
        while (pending.TryPop(out var current))
        {
            if (!blocks.TryGetValue(current, out var at))
            {
                return null;
            }

            foreach (var successor in SemanticReachability.Successors(at))
            {
                if (successor == point.Block)
                {
                    return null;
                }

                if (successor != header && seen.Add(successor))
                {
                    pending.Push(successor);
                }
            }
        }

        return 0;
    }

    /// <summary><c>n &lt;&lt; k</c> / <c>n * s</c> / <c>s * n</c> 里的局部 n（剥掉只改宽度的扩展）与倍数。</summary>
    private static (SemanticExpression.Local Index, long Scale)? ScaledLocal(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "<<", Right: var bits } shift
                when SemanticConstants.TryInt64(bits, out var amount) && amount is >= 0 and < 32 && Widened(shift.Left) is { } shifted => (shifted, 1L << (int)amount),
            SemanticExpression.Binary { Operator: "*", Right: var factor } product
                when SemanticConstants.TryInt64(factor, out var times) && Widened(product.Left) is { } multiplied => (multiplied, times),
            SemanticExpression.Binary { Operator: "*", Left: var factor } product
                when SemanticConstants.TryInt64(factor, out var times) && Widened(product.Right) is { } multiplied => (multiplied, times),
            _ => null
        };

    private static SemanticExpression.Local? Widened(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: SemanticExpression.Local local } => local,
            _ => null
        };

    /// <summary>
    /// 从 <paramref name="from"/> 那次赋值之后顺着无条件跳转走到 <paramref name="to"/> 那次赋值，路上没有给局部 <paramref name="local"/> 赋值：
    /// 两处读到的是同一个值。路上碰到条件分支、返回或走了 8 块还没到，都不算。
    /// </summary>
    private static bool Unchanged(int local, Assignment from, Assignment to, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var block = from.Block;
        var index = from.Index + 1;
        for (var hops = 0; hops < 8; hops++)
        {
            var statements = blocks[block].Statements;
            for (; index < statements.Length; index++)
            {
                if (block == to.Block && index == to.Index)
                {
                    return true;
                }

                switch (statements[index])
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } when assigned == local:
                        return false;
                    case SemanticStatement.Branch { TargetBlock: var next }:
                        block = next;
                        index = -1;
                        break;
                    case SemanticStatement.ConditionalBranch or SemanticStatement.Return or SemanticStatement.IndirectBranch:
                        return false;
                }

                if (index == -1)
                {
                    break;
                }
            }

            if (index != -1)
            {
                return false;
            }

            index = 0;
        }

        return false;
    }

    /// <summary><c>arr + c0</c>，arr 的类型是托管数组。</summary>
    private static (SemanticExpression Array, long Start)? ArrayBase(SemanticExpression value) =>
        Sum(value) is ({ } operand, var start) && ManagedArrayType.TryElement(operand.Type, out _)
            ? (operand, start)
            : null;

    /// <summary>数组基址在循环里不变：形参、或只赋一次且定义在循环外的局部。</summary>
    private static bool Invariant(
        SemanticExpression array,
        int header,
        Dictionary<int, List<Assignment>> assignments,
        SemanticDominators dominators) =>
        array switch
        {
            SemanticExpression.Parameter => true,
            SemanticExpression.Local local => assignments.TryGetValue(local.Id, out var list)
                && list.Count == 1
                && Outside(list[0].Block, header, dominators),
            _ => false
        };

    /// <summary>数组类型名只说出元素的类型键；是不是值类型要问 metadata。</summary>
    private static TypeConstraint Normalize(TypeConstraint element, IAnalystCatalog catalog, TypeKey context) =>
        element is TypeConstraint.ManagedReference { Type: { } key } && catalog.IsValueType(key, context) == true
            ? new TypeConstraint.ManagedValue(key, element.Evidence)
            : element;

    private static long ElementSize(TypeConstraint element, IAnalystCatalog catalog, TypeKey context) =>
        element switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer integer => integer.Width / 8,
            TypeConstraint.Float floating => floating.Width / 8,
            TypeConstraint.Enum enumeration => enumeration.Underlying.Width / 8,
            TypeConstraint.ManagedValue { Type: var type } => catalog.InstanceSize(type, context) ?? 0,
            _ => 0
        };

    private sealed class Folding(
        Dictionary<int, Induction> inductions,
        Dictionary<int, Assignment> holders,
        Dictionary<int, (SemanticExpression.Local Base, long Extra)> derived,
        Dictionary<int, ImmutableArray<(SemanticExpression.Local Base, long Extra, Assignment Definition)>> joined,
        Dictionary<int, Assignment> single,
        Dictionary<int, Counter> counters,
        IReadOnlyList<NaturalLoop> loops,
        SemanticDominators dominators,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IAnalystCatalog catalog,
        TypeKey context)
    {
        private readonly Dictionary<(int From, int Header), HashSet<int>> _reach = [];

        public int Folded { get; private set; }

        /// <summary>改写里用到过的游标（按 p 的局部编号）。合成的下标只给这些插。</summary>
        public HashSet<int> Used { get; } = [];

        public IReadOnlyList<SemanticStatement> Rewrite(SemanticStatement statement, int block, int index)
        {
            if (CopiedCursor(statement, block, index) is { } closed)
            {
                Folded++;
                return [closed];
            }

            var count = 0;
            var mapped = SemanticExpressionMap.Map(statement, expression =>
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load
                    && Address(load.Arguments, block, index) is var (element, within)
                    && (Load(load, element, within) ?? ReaddressedLoad(load, element, within)) is { } source)
                {
                    count++;
                    return source;
                }

                // 前面已按「数组 + 常数下标」认出、数组却还是地址和的元素（`(arr + v)[k]`）：
                // 它在 arr + v + 头 + k·体积 那一格，同一套地址算法。
                if (expression is SemanticExpression.ArrayElement { Second: null, Array: var through } shaped
                    && (OffsetUse(through) is not null || through is SemanticExpression.Local { Id: var held } && holders.ContainsKey(held))
                    && SemanticConstants.TryInt64(shaped.Index, out var subscript)
                    && ManagedArrayType.TryElement(through.Type, out var declared)
                    && ElementSize(Normalize(declared, catalog, context), catalog, context) is > 0 and var size
                    && Address([through, new SemanticExpression.Constant(ArrayHeader + subscript * size, new TypeConstraint.Integer(64, Signedness.Signed, shaped.Evidence), shaped.Evidence)], block, index) is var (target, offset)
                    && offset == 0)
                {
                    count++;
                    return target;
                }

                // 值类型的实例方法 / 属性以元素地址作 this（<c>Keyframe.get_inTangent(&amp;keys[i])</c>），
                // 字段访问以元素地址作接收者：地址恰在某一格的起点（格内位移 0）、那一格正是方法 / 字段所属的值类型时，就是这一格。
                if (expression is SemanticExpression.Call { Receiver: { } receiver, Method: { } callee } call
                    && Element(receiver, callee.DeclaringType, block, index) is { } self)
                {
                    count++;
                    return call with { Receiver = self };
                }

                if (expression is SemanticExpression.Field { Receiver: { } owner } field
                    && Element(owner, field.Key.DeclaringType, block, index) is { } holder)
                {
                    count++;
                    return field with { Receiver = holder };
                }

                // 元素地址作 ref / out 实参：clang 把 <c>float.TryParse(s, style, culture, out values[i])</c> 里的 &amp;values[i]
                // 强度削减成与 i 同步前进的指针。形参声明是 T 的 byref、地址恰在某一格 T 上时，实参就是那一格（发射按形参写 out / ref）。
                if (expression is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } byRefCall
                    && ByRefArguments(byRefCall, block, index) is { } byRefArguments)
                {
                    count++;
                    return byRefCall with { Arguments = byRefArguments };
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy", Arguments.Length: >= 3 } copy
                    && CopyAddresses(copy, block, index) is { } copyAddresses)
                {
                    count++;
                    return copy with { Arguments = copyAddresses };
                }

                return expression;
            });
            if (mapped is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && Store(store, block, index) is { } replaced)
            {
                Folded += count + 1;
                return replaced;
            }

            if (mapped is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } joinedStore
                && index == 0
                && Sink(joinedStore, block))
            {
                Folded += count + 1;
                return [];
            }

            Folded += count;
            return [count == 0 ? statement : mapped];
        }

        /// <summary>下沉到各前驱末尾（跳转之前）的写：前驱块 → 依次插入的语句。</summary>
        public Dictionary<int, List<SemanticStatement>> Sunk { get; } = [];

        /// <summary>
        /// 编译器把几个分支里各自的一次写合并到汇合之后（<c>str s0, [x8, #4]</c>，x8 在各前驱里指向不同的格）：
        /// 这次写是汇合块的第一句、每个前驱都无条件跳到这里、各自给地址局部赋过一次值时，把写按路放回各前驱的末尾——
        /// 写之前什么都没执行，挪过去不改变任何先后。每一路都得单独认出那一格，否则不动。
        /// </summary>
        private bool Sink(SemanticStatement.StoreIntrinsic store, int block)
        {
            if (AddressStart(store) is not { } addressStart
                || store.Arguments[addressStart] is not SemanticExpression.Local { Id: var joinedId }
                || !joined.TryGetValue(joinedId, out var routes))
            {
                return false;
            }

            var displacement = 0L;
            if (store.Arguments.Length - addressStart == 2 && !SemanticConstants.TryInt64(store.Arguments[^1], out displacement))
            {
                return false;
            }

            var incoming = blocks.Values.Where(candidate => SemanticReachability.Successors(candidate).Contains(block)).Select(candidate => candidate.Id).ToList();
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INDUCTION") == "1")
            {
                Console.Error.WriteLine(
                    $"[induction-sink] B{block} width={store.AccessWidth} incoming=[{string.Join(",", incoming)}] routes=[{string.Join(",", routes.Select(route => "B" + route.Definition.Block))}]"
                    + $" resolved=[{string.Join(" | ", incoming.Select(predecessor => blocks[predecessor].Statements is { Length: > 0 } tail && Route(routes, displacement, predecessor, tail.Length - 1, predecessor) is var (shown, at) ? SemanticDump.Expression(shown) + "@" + at : "-"))}]");
            }

            if (incoming.Count < 2 || incoming.Count != routes.Length)
            {
                return false;
            }

            var plan = new List<(int Block, List<SemanticStatement> Statements)>();
            foreach (var predecessor in incoming)
            {
                var statements = blocks[predecessor].Statements;
                if (routes.Count(route => route.Definition.Block == predecessor) != 1
                    || statements.Length == 0
                    || statements[^1] is not SemanticStatement.Branch { TargetBlock: var target }
                    || target != block
                    || Route(routes, displacement, predecessor, statements.Length - 1, predecessor) is not var (element, within)
                    || StoreInto(store, addressStart, element, within) is not { } assigns)
                {
                    return false;
                }

                plan.Add((predecessor, assigns));
            }

            foreach (var (predecessor, assigns) in plan)
            {
                if (!Sunk.TryGetValue(predecessor, out var list))
                {
                    Sunk[predecessor] = list = [];
                }

                list.AddRange(assigns);
            }

            return true;
        }

        /// <summary>
        /// byref 形参上的实参换成它指着的那一格：格的宽度取形参指向的类型（基元按宽度，值类型按 metadata 体积，引用 8 字节），
        /// 落到的那一格类型也得正是它。一个都换不了时返回 null。
        /// </summary>
        private ImmutableArray<SemanticExpression>? ByRefArguments(SemanticExpression.Call call, int block, int index)
        {
            ImmutableArray<SemanticExpression>.Builder? rewritten = null;
            for (var position = 0; position < call.Arguments.Length && position < call.ParameterTypes.Length; position++)
            {
                if (call.ParameterTypes[position] is not TypeConstraint.ManagedByRef { Type: { } pointee }
                    || Address([call.Arguments[position]], block, index) is not var (element, within)
                    || ElementSize(Normalize(ManagedArrayType.ConstraintOf(pointee, call.Evidence), catalog, context), catalog, context) is var width
                    && width <= 0
                    || Slot(element, within, (int)width, call.Evidence) is not { } slot
                    || ManagedArrayType.KeyOf(slot.Type) is not { } held
                    || !TypeKey.SameDefinition(held, pointee))
                {
                    continue;
                }

                rewritten ??= call.Arguments.ToBuilder();
                rewritten[position] = slot;
            }

            return rewritten?.ToImmutable();
        }

        /// <summary>地址 <paramref name="address"/> 恰是某一格 <paramref name="type"/> 值的起点时的那一格（含基元与枚举值类型，如 <c>skills[i].ToString()</c>）。</summary>
        private SemanticExpression? Element(SemanticExpression address, TypeKey type, int block, int index) =>
            ManagedArrayType.TryElement(address.Type, out _)
            && Address([address], block, index) is (var element, 0L)
            && element.Type is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            && ManagedArrayType.KeyOf(element.Type) is { } held
            && TypeKey.SameDefinition(held, type)
                ? element
                : null;

        /// <summary>
        /// 读：位移与宽度正好是元素本身或元素布局里的一个字段时写成它；对不上不动。宽度取自指令；
        /// 降层之后重建过的读没带宽度时，按读出值已定的标量类型（f32 是 4 字节……）。
        /// </summary>
        private SemanticExpression? Load(SemanticExpression.RuntimeIntrinsic load, SemanticExpression element, long within) =>
            (load.AccessWidth > 0 ? load.AccessWidth : ScalarWidth(load.Type)) is > 0 and var width
                ? Slot(element, within, width, load.Evidence)
                : null;

        private static int ScalarWidth(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
                TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                _ => 0
            };

        /// <summary>
        /// 写：单值写对上一个字段就是那次赋值；成对写（stp）按 lane 宽（指令总宽 / 路数）逐路对上相邻字段，
        /// 拆成逐字段赋值。任何一路对不上都不动。
        /// </summary>
        private List<SemanticStatement>? Store(SemanticStatement.StoreIntrinsic store, int block, int index) =>
            AddressStart(store) is { } addressStart
            && Address(store.Arguments[addressStart..], block, index) is var (element, within)
                ? StoreInto(store, addressStart, element, within) ?? Readdressed(store, addressStart, element, within)
                : null;

        /// <summary>
        /// 认出了落在哪一格、却折不成逐字段赋值的写（一次写跨好几个字段：tr LeanAudio 的 <c>str q0, [p], #28</c> 把 Keyframe 开头四个 float
        /// 整段写下，值是源那几个字节的寄存器像；<c>str x9, [p, #16]</c> 一次写 m_WeightedMode 与 m_InWeight）：地址换成规范的元素地址
        /// <c>arr + i·体积</c>、位移 <c>32 + 格内位移</c>，与 memcpy 两端同一种写法（<see cref="CopyAddresses"/>）。游标从此不再被用到，
        /// 按叶子字段切宽写交给语义阶段末尾的 SliceLeftoverStores。写得整段落在这一格里。
        /// </summary>
        private List<SemanticStatement>? Readdressed(SemanticStatement.StoreIntrinsic store, int addressStart, SemanticExpression element, long within)
        {
            if (element is not SemanticExpression.ArrayElement { Second: null } cell
                || !ManagedArrayType.TryElement(cell.Array.Type, out var declared)
                || ElementSize(Normalize(declared, catalog, context), catalog, context) is not (> 0 and var size)
                || store.AccessWidth <= 0
                || within < 0
                || within + store.AccessWidth > size)
            {
                return null;
            }

            var evidence = store.Evidence;
            var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            var address = new SemanticExpression.Binary(
                "+",
                cell.Array,
                new SemanticExpression.Binary("*", cell.Index, new SemanticExpression.Constant(size, integer, evidence), integer, evidence),
                store.Arguments[addressStart].Type,
                evidence);
            return [store with { Arguments = [.. store.Arguments[..addressStart], address, Constant(ArrayHeader + within, evidence)] }];
        }

        /// <summary>
        /// 认出了落在哪一格、却对不上单个字段的读（一次读跨好几个字段：ootii RaycastExt.Sort 经游标 <c>ldp q1, q2, [p]</c> 整段搬 RaycastHit 的前 32 字节、
        /// <c>ldur q0, [p, #28]</c> 搬后 16 字节）：地址换成规范的元素地址，与 <see cref="Readdressed"/> 的写同一种写法。游标从此不再被这一句用到，
        /// 整颗元素经栈上临时格的拷贝（<c>t = a[j]; a[j + 1] = t</c>）交给后面按地址认值类型拷贝的趟。读得整段落在这一格里。
        /// </summary>
        private SemanticExpression? ReaddressedLoad(SemanticExpression.RuntimeIntrinsic load, SemanticExpression element, long within)
        {
            if (element is not SemanticExpression.ArrayElement { Second: null } cell
                || !ManagedArrayType.TryElement(cell.Array.Type, out var declared)
                || ElementSize(Normalize(declared, catalog, context), catalog, context) is not (> 0 and var size)
                || load.AccessWidth <= 0
                || within < 0
                || within + load.AccessWidth > size)
            {
                return null;
            }

            var evidence = load.Evidence;
            var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            var address = new SemanticExpression.Binary(
                "+",
                cell.Array,
                new SemanticExpression.Binary("*", cell.Index, new SemanticExpression.Constant(size, integer, evidence), integer, evidence),
                load.Arguments[0].Type,
                evidence);
            return load with { Arguments = [address, Constant(ArrayHeader + within, evidence)] };
        }

        /// <summary>地址实参从哪一个起：最后一个（位移）是常数时基址在它前面。值的路数要能整除指令宽度。</summary>
        private static int? AddressStart(SemanticStatement.StoreIntrinsic store)
        {
            var hasDisplacement = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _);
            var addressStart = hasDisplacement ? store.Arguments.Length - 2 : store.Arguments.Length - 1;
            return addressStart >= 1 && store.AccessWidth > 0 && store.AccessWidth % addressStart == 0 ? addressStart : null;
        }

        private List<SemanticStatement>? StoreInto(SemanticStatement.StoreIntrinsic store, int addressStart, SemanticExpression element, long within)
        {
            var values = store.Arguments[..addressStart];
            var laneWidth = store.AccessWidth / values.Length;
            var assigns = new List<SemanticStatement>(values.Length);
            for (var lane = 0; lane < values.Length; lane++)
            {
                if (Slot(element, within + lane * laneWidth, laneWidth, store.Evidence) is not { } destination)
                {
                    return values.Length == 1 ? Leading(element, within, laneWidth, values[0], store.Evidence) : null;
                }

                assigns.Add(new SemanticStatement.Assign(destination, values[lane], store.Evidence));
            }

            return assigns;
        }

        /// <summary>
        /// 一颗整值只写了寄存器里的前几个字节（tr LTUtility.reverse 的 <c>stur d1, [q, #-8]</c> 把左端 Vector3 的 xy 写到右端、z 另写一次）：
        /// 值与目的那一格是同一个值类型、从格首写起时，就是落在这几个字节里的各字段逐个赋值。有字段跨过写宽就不动。
        /// </summary>
        private List<SemanticStatement>? Leading(SemanticExpression element, long within, int width, SemanticExpression value, EvidenceSet evidence)
        {
            if (value.Type is not TypeConstraint.ManagedValue { Type: var type }
                || ElementSize(value.Type, catalog, context) is not (> 0 and var size)
                || width >= size
                || Slot(element, within, (int)size, evidence) is not { Type: TypeConstraint.ManagedValue { Type: var held } } destination
                || !TypeKey.SameDefinition(held, type))
            {
                return null;
            }

            var assigns = new List<SemanticStatement>();
            foreach (var field in catalog.InstanceFields(type, context).Where(field => !field.IsStatic && field.Width > 0 && field.Offset < width))
            {
                if (field.Offset + field.Width > width)
                {
                    return null;
                }

                assigns.Add(new SemanticStatement.Assign(
                    new SemanticExpression.Field(field.Key, destination, false, field.Type, evidence),
                    new SemanticExpression.Field(field.Key, value, false, field.Type, evidence),
                    evidence));
            }

            return assigns.Count > 0 ? assigns : null;
        }

        /// <summary>访存地址实参（指针，或指针 ± 常数，再加可选的常数位移）→ arr[i + d] 与格内位移。</summary>
        private (SemanticExpression Element, long Within)? Address(ImmutableArray<SemanticExpression> parts, int block, int index, bool sameRound = false)
        {
            var displacement = 0L;
            var pointer = parts[0];
            SemanticExpression? scaledExtra = null;
            if (parts.Length == 2)
            {
                if (!SemanticConstants.TryInt64(parts[1], out displacement))
                {
                    // 寄存器位移的读（<c>ldr x, [arr, xv]</c>）：第二路是字节位移，地址就是 arr + v。
                    pointer = new SemanticExpression.RuntimeIntrinsic("ptr.add", [parts[0], parts[1]], parts[0].Type, parts[0].Evidence);
                    displacement = 0;
                    // 游标再加按元素体积放大的下标（ObjectBreak.SetupMeshBreaks：外层 p = cols + 40、每轮 += 8，内层
                    // <c>ldr x1, [p, j, lsl #3]</c>）：是 p 那一格之后的第 j 格。
                    if (parts[0] is SemanticExpression.Local { Id: var cursorId }
                        && inductions.TryGetValue(cursorId, out var cursor)
                        && !cursor.Offset
                        && ScaledBy(parts[1], cursor.ElementSize) is { } further)
                    {
                        pointer = parts[0];
                        scaledExtra = further;
                    }
                }
            }
            else if (parts.Length != 1)
            {
                return null;
            }

            if (Sum(pointer) is ({ } operand, var extra) && (operand is SemanticExpression.Local || OffsetUse(operand) is not null))
            {
                pointer = operand;
                displacement += extra;
            }

            // 持有者再加减常数存进另一个局部（<c>q = h - 300</c>）：就是 h 上的位移。
            if (pointer is SemanticExpression.Local { Id: var derivedId } && derived.TryGetValue(derivedId, out var link))
            {
                pointer = link.Base;
                displacement += link.Extra;
            }

            // 几条路各自 <c>q = h_k + c_k</c> 再汇合：按每一路的持有者各算一遍，落在同一格同一位移上才是它。
            if (pointer is SemanticExpression.Local { Id: var joinedId } && joined.TryGetValue(joinedId, out var routes))
            {
                return Agreed(routes, displacement, block, index);
            }

            // `arr + v`：v 是整数偏移的归纳量，数组取自这里。地址先存进一个只赋值一次的局部再用时，
            // 偏移按那次赋值那一点的进度算（局部里是那一刻的 arr + v），下标仍按使用点。
            var (pointBlock, pointIndex) = (block, index);
            if (pointer is SemanticExpression.Local { Id: var holderId }
                && holders.TryGetValue(holderId, out var holder))
            {
                pointer = holder.Value;
                (pointBlock, pointIndex) = (holder.Block, holder.Index);
            }

            // 经临时量前进（<c>t = p + s; …; p = t</c>）时，汇合后的读常经 t 而不经 p（g2 TerrainGLBExporter.WriteVector3Buffer：
            // 回边块里 <c>p = t; x = load(t, -8)</c>）。t 就是 t 赋值那一点的 p 加 s：同持有者一样，前进按那一点算、下标按使用点。
            // t 得是这一轮算出的（从那一点不经循环头走得到使用点），否则差一轮。
            var throughTemporary = false;
            if (pointer is SemanticExpression.Local { Id: var steppedId } && Stepped(steppedId) is var (stepCursor, stride, at))
            {
                pointer = stepCursor;
                displacement += stride;
                (pointBlock, pointIndex) = (at.Block, at.Index);
                throughTemporary = true;
            }

            SemanticExpression? used = null;
            if (OffsetUse(pointer) is var (offsetArray, offsetLocal))
            {
                used = offsetArray;
                pointer = offsetLocal;
                // 数组那一侧是循环外先加了常数存进去的局部（`x27 = arr + 52`，ootii ProcessGrounding 的内层从第 1 格的 z 起算）：按那个数组加位移算。
                if (used is SemanticExpression.Local { Id: var usedId }
                    && single.TryGetValue(usedId, out var usedDefinition)
                    && ArrayBase(usedDefinition.Value) is var (usedArray, usedStart))
                {
                    used = usedArray;
                    displacement += usedStart;
                }
            }

            if (pointer is not SemanticExpression.Local local
                || !inductions.TryGetValue(local.Id, out var induction)
                || !dominators.Dominates(induction.Header, block)
                || !dominators.Dominates(induction.Header, pointBlock)
                || used is not null && (pointBlock, pointIndex) != (block, index) && !Stable(used) && !Unchanged(used, pointBlock, pointIndex, block, index)
                || Progress(induction.PointerStep, induction.Header, pointBlock, pointIndex) is not { } pointerAdvanced
                || Progress(induction.CounterStep, induction.Header, block, index) is not { } counterAdvanced)
            {
                return null;
            }

            // 汇合的那几路：取地址那一点要在使用点的同一轮里（不经回边就走得到），否则进度的差不止一轮。
            if ((sameRound || throughTemporary)
                && (pointBlock, pointIndex) != (block, index)
                && !(pointBlock == block ? pointIndex < index : Reach(pointBlock, induction.Header).Contains(block)))
            {
                return null;
            }

            if (induction.Offset)
            {
                if (used is null
                    || !ManagedArrayType.TryElement(used.Type, out var declared)
                    || Normalize(declared, catalog, context) is not { } usedElement
                    || ElementSize(usedElement, catalog, context) is not (> 0 and var usedSize)
                    || induction.Stride != induction.CounterIncrement * usedSize)
                {
                    return null;
                }

                induction = induction with { Array = used, Element = usedElement, ElementSize = usedSize };
            }
            else if (used is not null)
            {
                return null;
            }

            Used.Add(local.Id);

            var relative = induction.Start + displacement - ArrayHeader
                - induction.ElementSize * induction.CounterStart
                + induction.Stride * (pointerAdvanced - counterAdvanced);
            var delta = (long)Math.Floor(relative / (double)induction.ElementSize);
            var within = relative - delta * induction.ElementSize;
            var evidence = induction.Counter.Evidence;
            SemanticExpression subscript = delta == 0
                ? induction.Counter
                : new SemanticExpression.Binary(
                    delta > 0 ? "+" : "-",
                    induction.Counter,
                    new SemanticExpression.Constant(Math.Abs(delta), induction.Counter.Type, evidence),
                    induction.Counter.Type,
                    evidence);
            if (scaledExtra is not null)
            {
                subscript = new SemanticExpression.Binary("+", subscript, scaledExtra, induction.Counter.Type, evidence);
            }

            if (induction.IndexShift is { } indexShift)
            {
                subscript = new SemanticExpression.Binary("+", subscript, indexShift, induction.Counter.Type, evidence);
            }

            return (new SemanticExpression.ArrayElement(induction.Array, subscript, induction.Element, evidence), within);
        }

        /// <summary>
        /// 游标（或游标加常数）原样抄进另一个局部：几条臂各选一个字段地址、汇合后只读 / 写一次（内联的 <c>knot[i][axis]</c>：
        /// LLVM 把各 case 的字段读合成「先选地址再读」，case 0 那一臂直接用强度削减出来的游标）。抄的那一点游标就是
        /// <c>arr + 下标·体积 + 头 + 格内位移</c>，按这一点的进度写成这个封闭式——值完全相同；后面认地址 φ / 元素的层才看得懂这一臂，
        /// 游标自己没人用了就随前进的那几句一起删掉（LSR 的逆变换对游标的每一处使用都成立，不只读写）。
        /// 游标自己的初值 / 前进 / 经临时量前进的那几句不动。
        /// </summary>
        private SemanticStatement? CopiedCursor(SemanticStatement statement, int block, int index)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var copied } assign
                || (Sum(copied) is ({ } summed, _) ? summed : copied) is not SemanticExpression.Local { Id: var cursorId }
                || cursorId == target.Id
                || !inductions.TryGetValue(cursorId, out var induction)
                || induction.Offset
                || induction.Temporary is { } temporary && temporary.Block == block && temporary.Index == index
                || Address([copied], block, index) is not var (element, within)
                || element is not SemanticExpression.ArrayElement { Second: null } cell
                || !ManagedArrayType.TryElement(cell.Array.Type, out var declared)
                || ElementSize(Normalize(declared, catalog, context), catalog, context) is not (> 0 and var size))
            {
                return null;
            }

            var evidence = assign.Evidence;
            var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            var start = new SemanticExpression.Binary(
                "+",
                cell.Array,
                new SemanticExpression.Binary("*", cell.Index, new SemanticExpression.Constant(size, integer, evidence), integer, evidence),
                copied.Type,
                evidence);
            return assign with
            {
                Value = new SemanticExpression.Binary(
                    "+",
                    start,
                    new SemanticExpression.Constant(ArrayHeader + within, integer, evidence),
                    copied.Type,
                    evidence)
            };
        }

        /// <summary>
        /// <c>il2cpp_codegen_memcpy(目的, 源, 体积)</c> 的源 / 目的恰在某一格的起点：写回成「数组 + 下标 × 体积 + 头」，交给值类型拷贝折叠按元素收
        /// （g3 Dreamteck Spline.Break：<c>memcpy(&amp;t, points + v, 72)</c>，v 从 <c>at·72 + 32</c> 起每轮 +72，是 <c>points[i + at]</c>）。
        /// </summary>
        private ImmutableArray<SemanticExpression>? CopyAddresses(SemanticExpression.RuntimeIntrinsic copy, int block, int index)
        {
            ImmutableArray<SemanticExpression>.Builder? rewritten = null;
            for (var position = 0; position < 2; position++)
            {
                if (Address([copy.Arguments[position]], block, index) is not var (element, within)
                    || within != 0
                    || element is not SemanticExpression.ArrayElement { Second: null } cell
                    || !ManagedArrayType.TryElement(cell.Array.Type, out var declared)
                    || ElementSize(Normalize(declared, catalog, context), catalog, context) is not (> 0 and var size))
                {
                    continue;
                }

                var evidence = copy.Evidence;
                var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
                rewritten ??= copy.Arguments.ToBuilder();
                rewritten[position] = new SemanticExpression.Binary(
                    "+",
                    new SemanticExpression.Binary(
                        "+",
                        cell.Array,
                        new SemanticExpression.Binary("*", cell.Index, new SemanticExpression.Constant(size, integer, evidence), integer, evidence),
                        copy.Arguments[position].Type,
                        evidence),
                    new SemanticExpression.Constant(ArrayHeader, integer, evidence),
                    copy.Arguments[position].Type,
                    evidence);
            }

            return rewritten?.ToImmutable();
        }

        /// <summary><c>j &lt;&lt; k</c> / <c>j * s</c>（放大倍数正是 <paramref name="size"/>）里的 j；体积 1 时整数位移本身。</summary>
        private static SemanticExpression? ScaledBy(SemanticExpression offset, long size) =>
            offset switch
            {
                SemanticExpression.Binary { Operator: "<<" } shift
                    when SemanticConstants.TryInt64(shift.Right, out var bits) && bits is >= 0 and < 32 && 1L << (int)bits == size => shift.Left,
                SemanticExpression.Binary { Operator: "*" } product
                    when SemanticConstants.TryInt64(product.Right, out var factor) && factor == size => product.Left,
                SemanticExpression.Binary { Operator: "*" } product
                    when SemanticConstants.TryInt64(product.Left, out var factor) && factor == size => product.Right,
                _ when size == 1 && offset.Type is TypeConstraint.Integer => offset,
                _ => null
            };

        /// <summary>
        /// 比对用：把计数器换成与它等价的那一个（初值、步长、循环头、置初值的那层都相同，在这一点进度也相同），
        /// 两路分别用了 x23、x22 这样同步前进的两个下标时也能认出是同一格。
        /// </summary>
        private SemanticExpression Canonical(SemanticExpression expression, int block, int index) =>
            SemanticExpressionMap.Map(expression, node =>
            {
                if (node is not SemanticExpression.Local { Id: var id }
                    || !counters.TryGetValue(id, out var counter)
                    || Progress(counter.Step, counter.Header, block, index) is not { } advanced)
                {
                    return node;
                }

                var representative = counters.Values
                    .Where(other => other.Start == counter.Start
                        && other.Increment == counter.Increment
                        && other.Header == counter.Header
                        && other.Enclosing == counter.Enclosing
                        && Progress(other.Step, other.Header, block, index) == advanced)
                    .MinBy(other => other.Local.Id);
                return representative?.Local ?? node;
            });

        private (SemanticExpression Element, long Within)? Agreed(
            ImmutableArray<(SemanticExpression.Local Base, long Extra, Assignment Definition)> routes,
            long displacement,
            int block,
            int index)
        {
            return Route(routes, displacement, block, index, null);
        }

        /// <summary>一路（或几路一致时那一格）：<paramref name="only"/> 不为空时只算从那个前驱进来的那一路，在那个前驱的末尾算。</summary>
        private (SemanticExpression Element, long Within)? Route(
            ImmutableArray<(SemanticExpression.Local Base, long Extra, Assignment Definition)> routes,
            long displacement,
            int block,
            int index,
            int? only)
        {
            (SemanticExpression Element, long Within)? agreed = null;
            string? shape = null;
            foreach (var (basis, extra, definition) in routes)
            {
                if (only is { } predecessor && definition.Block != predecessor)
                {
                    continue;
                }

                var resolved = single.TryGetValue(basis.Id, out var baseDefinition) && ScaledIndex(baseDefinition.Value) is var (array, subscript, scale)
                    ? Indexed(array, subscript, scale, displacement + extra, baseDefinition, block, index)
                    : Address([basis, new SemanticExpression.Constant(displacement + extra, new TypeConstraint.Integer(64, Signedness.Signed, basis.Evidence), basis.Evidence)], block, index, sameRound: true);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INDUCTION") == "1")
                {
                    Console.Error.WriteLine(
                        $"[induction-join] base={basis.Id} extra={extra} at=B{block}:{index}"
                        + $" -> {(resolved is var (shown, at) ? SemanticDump.Expression(shown) + "@" + at : "-")}");
                }

                if (resolved is not var (element, within))
                {
                    return null;
                }

                var key = SemanticDump.Expression(Canonical(element, block, index)) + "@" + within;
                if (shape is null)
                {
                    (shape, agreed) = (key, (element, within));
                }
                else if (shape != key)
                {
                    return null;
                }
            }

            return agreed;
        }

        /// <summary>
        /// 直接按下标算出的地址 <c>arr + i·c</c>（c 正是元素体积）再加位移：那一格就是 <c>arr[i + d]</c>。
        /// 数组与下标都得在取地址那一点到使用点之间没变（<see cref="Unchanged"/>，下标里的局部也算在内）。
        /// </summary>
        private (SemanticExpression Element, long Within)? Indexed(
            SemanticExpression array,
            SemanticExpression subscript,
            long scale,
            long displacement,
            Assignment definition,
            int block,
            int index)
        {
            if (!ManagedArrayType.TryElement(array.Type, out var declared)
                || Normalize(declared, catalog, context) is not { } element
                || ElementSize(element, catalog, context) is not (> 0 and var size)
                || scale != size
                || !Unchanged(array, definition.Block, definition.Index, block, index)
                || !Unchanged(subscript, definition.Block, definition.Index, block, index))
            {
                return null;
            }

            var relative = displacement - ArrayHeader;
            var delta = (long)Math.Floor(relative / (double)size);
            var evidence = subscript.Evidence;
            SemanticExpression shifted = delta == 0
                ? subscript
                : new SemanticExpression.Binary(
                    delta > 0 ? "+" : "-",
                    subscript,
                    new SemanticExpression.Constant(Math.Abs(delta), subscript.Type, evidence),
                    subscript.Type,
                    evidence);
            return (new SemanticExpression.ArrayElement(array, shifted, element, evidence), relative - delta * size);
        }

        /// <summary>
        /// 数组是字段读（<c>textInfo.characterInfo</c>）：从取地址那一点到使用点的每条路上
        /// 只给别的局部赋纯值、只做无副作用的分支、只写不可能是这次读的存储（没有调用、分配、经指针的写，
        /// 也没改写这次字段读用到的局部；写数组元素不会改到对象字段，写别的字段也不会），
        /// 两处读到的是同一颗。越界检查另一侧抛异常的那条路走不到使用点，不在其中；
        /// 取地址那一点不支配使用点（几条路汇合）时，只看从它出发的那些路。
        /// </summary>
        private bool Unchanged(SemanticExpression array, int fromBlock, int fromIndex, int toBlock, int toIndex)
        {
            if (!Pure(array) || fromBlock == toBlock && fromIndex >= toIndex)
            {
                return false;
            }

            var read = SemanticExpressionWalk.All(array).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
            var fieldsRead = SemanticExpressionWalk.All(array).OfType<SemanticExpression.Field>().Select(field => field.Key).ToHashSet();
            var readsElements = SemanticExpressionWalk.All(array).Any(item => item is SemanticExpression.ArrayElement);

            // 写到哪块存储：数组元素（或元素里的字段）只可能改到读元素的表达式；对象字段只可能改到读同一个字段的表达式。
            bool HoldsElement(SemanticExpression? receiver) =>
                receiver is SemanticExpression.ArrayElement
                || receiver is SemanticExpression.Field { Receiver: var inner } && HoldsElement(inner);
            bool Aliases(SemanticExpression target) =>
                target switch
                {
                    SemanticExpression.ArrayElement => readsElements,
                    SemanticExpression.Field field when HoldsElement(field.Receiver) => readsElements,
                    SemanticExpression.Field field => fieldsRead.Contains(field.Key),
                    _ => true
                };
            bool Quiet(SemanticStatement statement) =>
                statement switch
                {
                    SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value } =>
                        !read.Contains(target) && !Effects(value),
                    SemanticStatement.Assign { Target: var target, Value: var value } =>
                        !Aliases(target) && !Effects(target) && !Effects(value),
                    SemanticStatement.ConditionalBranch branch => !Effects(branch.Condition),
                    SemanticStatement.Branch => true,
                    _ => false
                };

            if (fromBlock == toBlock)
            {
                return blocks[fromBlock].Statements.Skip(fromIndex + 1).Take(toIndex - fromIndex - 1).All(Quiet);
            }

            if (!blocks[fromBlock].Statements.Skip(fromIndex + 1).All(Quiet)
                || !blocks[toBlock].Statements.Take(toIndex).All(Quiet))
            {
                return false;
            }

            // 两点在同一个循环里时只看这一轮：不跨过循环头（跨过去就是下一轮，取地址那一点会再走一遍或被别的路覆盖）。
            var loop = loops.Where(candidate => candidate.Body.Contains(toBlock)).MinBy(candidate => candidate.Body.Count);
            var header = loop is not null && loop.Body.Contains(fromBlock) && loop.Header != fromBlock ? loop.Header : -1;
            if (header == toBlock)
            {
                return false;
            }

            // 从取地址的块出发能到、又能走到使用块的那些块（都不经过取地址的块）：它们就是两点之间的每条路。
            var forward = Walk(fromBlock, fromBlock, header, block => SemanticReachability.Successors(blocks[block]));
            var predecessors = blocks.Values
                .SelectMany(block => SemanticReachability.Successors(block).Select(successor => (successor, block.Id)))
                .ToLookup(edge => edge.successor, edge => edge.Id);
            var backward = Walk(toBlock, fromBlock, header, block => predecessors[block]);
            return forward.Intersect(backward).Where(block => block != toBlock).All(block => blocks[block].Statements.All(Quiet));
        }

        private HashSet<int> Walk(int start, int stop, int header, Func<int, IEnumerable<int>> next)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(start);
            while (pending.Count > 0)
            {
                foreach (var neighbour in next(pending.Pop()))
                {
                    if (neighbour != stop && neighbour != header && blocks.ContainsKey(neighbour) && seen.Add(neighbour))
                    {
                        pending.Push(neighbour);
                    }
                }
            }

            return seen;
        }

        private static bool Effects(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).Any(item => item
                is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                || item is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && (name.StartsWith("call.", StringComparison.Ordinal) || name.StartsWith("store.", StringComparison.Ordinal)));

        /// <summary>数组在取地址那一点与使用点是同一颗：形参，或只赋值一次的局部（SSA 值）。</summary>
        private bool Stable(SemanticExpression array) =>
            array is SemanticExpression.Parameter
            || array is SemanticExpression.Local { Id: var id } && !inductions.ContainsKey(id) && Assignments(id) <= 1;

        private int Assignments(int local) =>
            blocks.Values.Sum(block => block.Statements.Count(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == local));

        /// <summary>
        /// 这一轮里这次前进在本点之前执行了没有：同块看先后；前进所在块支配本块 → 1（这一轮走到本点必经过它）；
        /// 不经回边从前进所在块走不到本块 → 0（这一轮里它只会在本点之后）；两样都不是 → 说不清。
        /// </summary>
        private int? Progress(Assignment step, int header, int block, int index)
        {
            if (step.Block == block)
            {
                return step.Index < index ? 1 : index < step.Index ? 0 : null;
            }

            return dominators.Dominates(step.Block, block) ? 1
                : !Reach(step.Block, header).Contains(block) ? 0
                : null;
        }

        /// <summary>从 <paramref name="from"/> 出发、不走回到循环头的边，在循环体里能到的块。</summary>
        /// <summary>局部 <paramref name="local"/> 是某个游标前进用的临时量 t（<c>t = p + s</c>）时：游标 p、步长 s、t 的那次赋值。</summary>
        private (SemanticExpression.Local Cursor, long Stride, Assignment At)? Stepped(int local)
        {
            foreach (var (pointer, induction) in inductions)
            {
                if (induction is { Offset: false, Temporary: { } at }
                    && blocks[at.Block].Statements[at.Index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } }
                    && target == local
                    && blocks[induction.PointerStep.Block].Statements[induction.PointerStep.Index] is SemanticStatement.Assign { Target: SemanticExpression.Local cursor }
                    && cursor.Id == pointer)
                {
                    return (cursor, induction.Stride, at);
                }
            }

            return null;
        }

        private HashSet<int> Reach(int from, int header)
        {
            if (_reach.TryGetValue((from, header), out var cached))
            {
                return cached;
            }

            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(from);
            while (pending.Count > 0)
            {
                if (!blocks.TryGetValue(pending.Pop(), out var current))
                {
                    continue;
                }

                foreach (var successor in SemanticReachability.Successors(current))
                {
                    if (successor != header && dominators.Dominates(header, successor) && seen.Add(successor))
                    {
                        pending.Push(successor);
                    }
                }
            }

            _reach[(from, header)] = seen;
            return seen;
        }

        /// <summary>元素上位移 <paramref name="within"/>、宽度 <paramref name="width"/>（0 表示不限）的那一格：元素本身或逐层下钻的字段。</summary>
        private SemanticExpression? Slot(SemanticExpression element, long within, int width, EvidenceSet evidence)
        {
            var current = element;
            var type = element.Type;
            var size = ElementSize(type, catalog, context);
            for (var depth = 0; depth < 6; depth++)
            {
                if (within == 0 && (width == 0 || width == size))
                {
                    return current;
                }

                if (type is not TypeConstraint.ManagedValue { Type: var owner }
                    || catalog.InstanceFields(owner, context).FirstOrDefault(field =>
                            !field.IsStatic && field.Width > 0 && field.Offset <= within && within < field.Offset + field.Width) is not { } field)
                {
                    return null;
                }

                current = new SemanticExpression.Field(field.Key, current, false, field.Type, evidence);
                within -= field.Offset;
                type = Normalize(field.Type, catalog, context);
                size = field.Width;
            }

            return null;
        }

        private static SemanticExpression Constant(long value, EvidenceSet evidence) =>
            new SemanticExpression.Constant(value, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
    }
}
