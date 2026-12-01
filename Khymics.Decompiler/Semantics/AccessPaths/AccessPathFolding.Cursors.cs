using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 游标换元：强度削减的逆，不看循环形状。
    ///
    /// clang 把 <c>a[i].f</c> 的遍历改成指针（或字节偏移）每轮加一个元素宽，于是那个局部有好几次赋值（初值、每次前进、
    /// 尾合并的副本），使用点上没有唯一的到达定义，地址求不出来。可只要它的每次赋值都是「数组 + 元素宽的整数倍 + 常数」，
    /// 或「另一颗（或自己这颗）游标 + 元素宽的整数倍」，就恒有 <c>x = base + E·k + c</c>（E 元素宽，c 固定的格内余量）：
    /// 每次赋值之后它都成立，与回边、支配、计数器配对无关。给 x 开一个下标局部 k（基址不是不变量时再开一颗基址快照），
    /// 每次赋值 x 改成赋值 k，每处使用 x 换成 <c>base + E·k + c</c>：访存就解成 <c>base[k + d].f</c>，
    /// 同基址的两颗游标比较换成下标比较，值类型方法的 this 换成那一格。
    /// 两轮：先换字节偏移游标（整数局部，元素宽取自使用点的数组），再换指针游标（含定义不纯、写一次的内部指针）。
    /// 一族（定义互相引用的游标）换完、折叠之后还剩指针形的使用，就整族撤回重来：换元从不让残留变多。
    /// </summary>
    public static AccessPathFoldingResult SubstituteCursors(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new AccessPathFoldingResult(method, 0);
        }

        var rejected = new HashSet<int>();
        while (true)
        {
            var substitution = new CursorSubstitution(method, lookup, rejected);
            SemanticMethod rewritten;
            try
            {
                rewritten = substitution.Run();
            }
            catch (Exception exception) when (exception is not OperationCanceledException)
            {
                // 换元是可有可无的一步：自己出错不能连累整个方法（协程折不回宿主、方法丢体）。原样退回，留一行诊断。
                Console.Error.WriteLine($"[cursor] {method.Method}	exception	{exception.GetType().Name}: {exception.Message}");
                return new AccessPathFoldingResult(method, 0);
            }

            if (substitution.Substituted == 0)
            {
                return new AccessPathFoldingResult(method, 0);
            }

            var folded = Apply(rewritten, lookup);
            var unresolved = substitution.Unresolved(folded.Method);
            if (CursorSubstitution.Tracing)
            {
                Console.Error.WriteLine(
                    $"[cursor] {method.Method}\tsubstituted={substitution.Substituted}\tunresolved={string.Join(",", unresolved.Order())}");
                if (unresolved.Count > 0)
                {
                    // 撤回之前：换元后的方法里还剩哪些访存、各卡在哪（[access] 行）。
                    Census(folded.Method, new AccessPathResolver(lookup, method.Method.DeclaringType));
                }
            }

            if (unresolved.Count == 0)
            {
                return new AccessPathFoldingResult(substitution.MergeLockstepIndexes(folded.Method), substitution.Substituted + folded.Folded);
            }

            // 每轮至少撤回一族；撤回的游标不再入选，族数有限。
            if (unresolved.IsSubsetOf(rejected))
            {
                return new AccessPathFoldingResult(method, 0);
            }

            rejected.UnionWith(unresolved);
        }
    }
}

/// <summary>
/// 一次换元尝试（见 <see cref="AccessPathFolding.SubstituteCursors"/>）。记下新开的局部替哪颗原游标、哪些游标同族，供撤回。
/// </summary>
internal sealed class CursorSubstitution
{
    public static readonly bool Tracing = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CURSOR") == "1";

    private readonly SemanticMethod _method;
    private readonly IInstanceFieldLookup _lookup;
    private readonly TypeKey _context;
    private readonly ISet<int> _rejected;

    /// <summary>同族关系（原局部编号上的并查集）。</summary>
    private readonly Dictionary<int, int> _parent = [];

    /// <summary>新开的下标 / 基址快照局部 → 它替的那颗原游标。</summary>
    private readonly Dictionary<int, int> _owners = [];

    /// <summary>按定义式展开的下标局部（<see cref="Cursor.Inline"/>）→ 那个式子。</summary>
    private readonly Dictionary<int, SemanticExpression> _inlineIndexes = [];

    /// <summary>指针轮的拷贝网成员 → 网外那个数组引用（见 <see cref="CopyWebs"/>）。</summary>
    private Dictionary<int, SemanticExpression> _aliases = [];

    private int _next;

    public CursorSubstitution(SemanticMethod method, IInstanceFieldLookup lookup, ISet<int> rejected)
    {
        _method = method;
        _lookup = lookup;
        _context = method.Method.DeclaringType;
        _rejected = rejected;
        _next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
    }

    public int Substituted { get; private set; }

    public SemanticMethod Run() => PointerRound(OffsetRound(_method));

    private sealed record Definition(int Block, int Index, SemanticStatement.Assign Statement);

    /// <summary>
    /// 游标的一次赋值归成 <c>x = 源 + Σ Terms + Offset</c>：源是数组（<see cref="Base"/>）、另一颗或自己这颗游标（<see cref="Source"/>）；
    /// 字节偏移游标的初值两者都没有（<c>x = Σ Terms + Offset</c>）。
    /// </summary>
    private sealed record Step(Definition At, SemanticExpression? Base, int? Source, ImmutableArray<ScaledTerm> Terms, long Offset);

    private sealed class Cursor(SemanticExpression.Local local, List<Step> steps)
    {
        public SemanticExpression.Local Local { get; } = local;

        public List<Step> Steps { get; } = steps;

        public long Stride { get; set; }

        public long? Residue { get; set; }

        /// <summary>换元后的基址：不变的数组表达式，或基址快照；字节偏移游标没有。</summary>
        public SemanticExpression? Base { get; set; }

        public SemanticExpression.Local? Snapshot { get; set; }

        public SemanticExpression.Local Index { get; set; } = null!;

        /// <summary>
        /// 写一次、各项全方法只有一个值的游标（循环外算好的 <c>p = arr + 4·half</c>）：下标就是 Σ 项 / 元素宽 + 常数，
        /// 派生游标的下标与经它的假数组、比较按这个式子展开，不经 <see cref="Index"/>（读起来是 <c>half − 8</c> 这种按数组头折算的数）。
        /// </summary>
        public (ImmutableArray<ScaledTerm> Terms, long Constant)? Inline { get; set; }

        /// <summary>使用点上相对游标的位移 → 次数（挑余量的代表，让最常见的那处下标从 k 本身数起）。</summary>
        public Dictionary<long, int> UseOffsets { get; } = [];
    }

    /// <summary>一处出现所在的位置。只有地址（访存的地址实参、游标自己的定义）、比较、值类型方法的 this 能换；别处出现就换不了。</summary>
    private enum Place
    {
        Free,
        Address,
        Compare,
        Receiver,

        /// <summary>早先已当成数组取了元素（<c>p[i]</c>）：能换，但单靠这种使用不值得换（元素本身已经解出来了）。</summary>
        Element
    }

    /// <summary><see cref="Link"/>：地址就是某个非游标局部的定义本身（偏移轮的 <c>w = arr + v</c>），v 与 w 同族。</summary>
    private sealed record Occurrence(int Local, Place Place, Func<LinearAddress?> Address, int? Link, SemanticStatement Statement);

    // ---------------------------------------------------------------- 第一轮：字节偏移游标

    /// <summary>
    /// 整数局部 v：初值是常数（或元素宽整数倍的下标和），每次前进加元素宽的整数倍，每处出现都是某个数组地址里系数为 1 的项
    /// （<c>arr + v</c>、<c>w = arr + v</c>）。元素宽取自那些数组。换成 <c>E·k + c</c>。
    /// </summary>
    private SemanticMethod OffsetRound(SemanticMethod method)
    {
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var definitions = Definitions(method);
        var candidates = definitions
            .Where(pair => pair.Value.Count >= 2
                && !_rejected.Contains(pair.Key)
                && facts.IsCovered(pair.Key)
                && pair.Value[0].Statement.Target.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown)
            .Select(pair => pair.Key)
            .ToHashSet();
        // 与 PointerRound 同理：写一次、定义里提到偏移游标候选的局部（`next = cur + 8; …; cur = next` 这种回边临时量）
        // 跟着成为候选，否则它在赋值里引用 cur 时会把 cur 当逃逸挡掉。
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var (id, list) in definitions)
            {
                if (list.Count == 1
                    && !candidates.Contains(id)
                    && !_rejected.Contains(id)
                    && facts.IsCovered(id)
                    && list[0].Statement.Target.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown
                    && Mentions(list[0].Statement.Value, candidates)
                    && Linear(list[0].Statement.Value, facts, candidates, 0) is { Base: null } linear
                    && SplitSource(linear, candidates) is { Source: not null })
                {
                    candidates.Add(id);
                    grown = true;
                }
            }
        }
        // 候选只是上界（同 PointerRound）：落选的候选下一遍按普通整数重新归类。候选单调变小，必收敛。
        Dictionary<int, Cursor> cursors;
        var links = new List<(int Cursor, int Local)>();
        while (true)
        {
            cursors = [];
            foreach (var id in candidates)
            {
                List<Step>? steps = [];
                foreach (var definition in definitions[id])
                {
                    if (Linear(definition.Statement.Value, facts, candidates, 0) is not { Base: null } address
                        || SplitSource(address, candidates) is not { } split)
                    {
                        steps = null;
                        break;
                    }

                    steps.Add(new Step(definition, null, split.Source, split.Terms, address.Offset));
                }

                if (steps is not null)
                {
                    cursors[id] = new Cursor((SemanticExpression.Local)definitions[id][0].Statement.Target, steps);
                }
            }

            Trace("offset.classified", cursors.Keys);
            var classified = cursors.Keys.ToHashSet();
            var dropped = new HashSet<int>();
            var alive = SettleOffsets(method, evaluator, cursors, links, dropped);
            // 只因来源落选而去掉的留作候选：来源下一遍按普通整数归类后它们可能就成了。
            var next = classified.Except(dropped).ToHashSet();
            if (next.SetEquals(candidates))
            {
                if (!alive)
                {
                    return method;
                }

                break;
            }

            candidates = next;
        }

        foreach (var (cursor, local) in links)
        {
            Union(cursor, local);
        }

        foreach (var cursor in cursors.Values)
        {
            Realign(cursor);
            Join(cursor);
            cursor.Index = NewLocal(Int32(cursor.Local.Evidence), cursor.Local);
        }

        Substituted += cursors.Count;
        var resolver = new AccessPathResolver(_lookup, _context) { Definition = facts.SingleDefinition };
        return Rewrite(
            method,
            cursors,
            cursor => Affine(cursor.Index, cursor.Stride, cursor.Residue!.Value, cursor.Local.Type, cursor.Local.Evidence),
            compares: expression => Simplify(expression, facts, resolver));
    }

    /// <summary>
    /// 偏移游标的修剪、元素宽（取自使用点）与余量；全部去掉时返回 false。<paramref name="links"/> 收到
    /// <c>w = arr + v</c> 这类使用的 (v, w)：w 若在指针轮换不成，v 要跟着撤回。
    /// </summary>
    private bool SettleOffsets(
        SemanticMethod method,
        AddressEvaluator evaluator,
        Dictionary<int, Cursor> cursors,
        List<(int Cursor, int Local)> links,
        ISet<int> dropped)
    {
        while (true)
        {
            Prune(cursors, hasOrigin: step => step.Source is null, dropped, isStill: step => step.Source is null && step.Terms.Length == 0);
            if (cursors.Count == 0)
            {
                return false;
            }

            var strides = new Dictionary<int, long>();
            var escaped = new HashSet<int>();
            links.Clear();
            foreach (var cursor in cursors.Values)
            {
                cursor.UseOffsets.Clear();
            }

            foreach (var occurrence in Occurrences(method, evaluator, cursors.Keys.ToHashSet(), linkValues: true))
            {
                // 比较（`v < 32 + n·72`）换完仍是整数比较，能约就约成下标比较。
                if (occurrence.Place == Place.Compare)
                {
                    continue;
                }

                // 值类型方法的 this（`(arr + v).set_type(1)`）也是元素地址：元素宽同样取自它。
                if (occurrence.Place is not (Place.Address or Place.Receiver))
                {
                    TraceEscape(occurrence);
                    escaped.Add(occurrence.Local);
                    continue;
                }

                if (occurrence.Address() is not { } address)
                {
                    escaped.Add(occurrence.Local);
                    continue;
                }

                var term = address.Terms.FirstOrDefault(item => item.Index is SemanticExpression.Local local && local.Id == occurrence.Local);
                var rect2d = false;
                if (term.Index is null && address.Base is { } rectBase && ManagedArrayType.RankOf(rectBase.Type) == 2)
                {
                    // 二维数组行偏移游标（`arr + 32 + arr.GetLength(1) * rowBytes + col * stride`）：游标乘在 GetLength(1) 上。
                    term = address.Terms.FirstOrDefault(item => item.Scale == 1 && IsRank2RowOffsetTerm(item.Index, rectBase, occurrence.Local));
                    rect2d = term.Index is not null;
                }

                if (term.Index is null)
                {
                    // 到达定义唯一时求值器已把它代成那次的值：这一处与换元无关。
                    continue;
                }

                if (term.Scale != 1 || address.Base is not { } arrayBase || !TryArrayStride(arrayBase.Type, out var stride, allowRank2: rect2d) || stride <= 1
                    || (strides.TryGetValue(occurrence.Local, out var seen) && seen != stride))
                {
                    escaped.Add(occurrence.Local);
                    continue;
                }

                strides[occurrence.Local] = stride;
                var uses = cursors[occurrence.Local].UseOffsets;
                uses[address.Offset] = uses.GetValueOrDefault(address.Offset) + 1;
                if (occurrence.Link is { } linked)
                {
                    links.Add((occurrence.Local, linked));
                }
            }

            // 步进临时量（单赋值 `next = cur + 8`，回边上只赋给游标、本身不直接进地址表达式）从它的源游标继承步长；
            // 嵌套循环的外层字节偏移游标（如 `outer = 0; outer += 12`，仅在内层游标初始化 `inner = outer` 时流出、自身不直接进地址表达式）
            // 只要所有下游游标对其步长达成唯一一致、自身未逃逸且每步偏移均为该步长的整数倍（且含非零步进），也从下游继承同一元素宽。
            var propagated = true;
            while (propagated)
            {
                propagated = false;
                foreach (var (id, cursor) in cursors)
                {
                    if (escaped.Contains(id) || strides.ContainsKey(id))
                    {
                        continue;
                    }

                    if (cursor.Steps is [{ Source: { } source }]
                        && !escaped.Contains(source)
                        && strides.TryGetValue(source, out var sourceStride))
                    {
                        strides[id] = sourceStride;
                        propagated = true;
                        continue;
                    }

                    long? consumerStride = null;
                    var conflict = false;
                    foreach (var (consumerId, consumer) in cursors)
                    {
                        if (consumerId == id || escaped.Contains(consumerId))
                        {
                            continue;
                        }

                        if (!consumer.Steps.Any(step => step.Source == id)
                            || !consumer.Steps.Any(step => step.Source == consumerId && step.Offset != 0)
                            || !strides.TryGetValue(consumerId, out var cStride))
                        {
                            continue;
                        }

                        if (consumerStride is { } prev && prev != cStride)
                        {
                            conflict = true;
                            break;
                        }

                        consumerStride = cStride;
                    }

                    if (!conflict
                        && consumerStride is { } inherited
                        && cursor.Steps.Any(step => step.Source == id && step.Offset != 0 && step.Offset % inherited == 0)
                        && cursor.Steps.All(step => step.Offset % inherited == 0 && step.Terms.All(term => term.Scale % inherited == 0)))
                    {
                        strides[id] = inherited;
                        propagated = true;
                    }
                }
            }

            Trace("offset.escaped", escaped);
            Trace("offset.strided", strides.Keys);
            var before = cursors.Count;
            foreach (var id in cursors.Keys.ToList())
            {
                if (escaped.Contains(id) || !strides.TryGetValue(id, out var stride))
                {
                    cursors.Remove(id);
                    dropped.Add(id);
                    continue;
                }

                cursors[id].Stride = stride;
            }

            // 去掉了游标就先回头修剪：留下的可能以它为源。
            if (cursors.Count != before)
            {
                continue;
            }

            if (!Settle(cursors, OffsetResidue, dropped))
            {
                continue;
            }

            return true;
        }
    }

    /// <summary>字节偏移游标的余量：初值不小于数组头时按元素区对齐（下标从 0 数起），否则按元素宽取模。</summary>
    private static long OffsetResidue(long offset, long stride) =>
        offset >= ManagedArrayType.VectorOffset
            ? ManagedArrayType.VectorOffset + Mod(offset - ManagedArrayType.VectorOffset, stride)
            : Mod(offset, stride);

    // ---------------------------------------------------------------- 第二轮：指针游标

    /// <summary>
    /// 指针局部 x：每次赋值是数组（不能是对象头里的位置）加元素宽整数倍，或另一颗 / 自己这颗游标加元素宽整数倍；
    /// 写多次的、定义不纯的写一次局部（基址是字段读之类），以及定义里提到游标的写一次局部都算。
    /// </summary>
    private SemanticMethod PointerRound(SemanticMethod method)
    {
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var definitions = Definitions(method);
        var candidates = definitions
            .Where(pair => !_rejected.Contains(pair.Key)
                && facts.IsCovered(pair.Key)
                && IsPointerSlot(pair.Value[0].Statement.Target.Type)
                && (pair.Value.Count >= 2 || !facts.TryPureDefinition(pair.Key, out _)))
            .Select(pair => pair.Key)
            .ToHashSet();
        // 写一次、定义里提到游标的局部（`end = p + n·8`）跟着成为游标，否则那一处出现就把 p 挡掉了。
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var (id, list) in definitions)
            {
                if (list.Count == 1 && !candidates.Contains(id) && !_rejected.Contains(id) && facts.IsCovered(id)
                    && IsPointerSlot(list[0].Statement.Target.Type) && Mentions(list[0].Statement.Value, candidates))
                {
                    candidates.Add(id);
                    grown = true;
                }
            }
        }

        _aliases = CopyWebs(method, definitions, candidates, facts);
        Trace("pointer.aliases", _aliases.Keys);
        candidates.ExceptWith(_aliases.Keys);

        // 候选只是上界：落选的候选（数组引用本身、计数器）下一遍按普通值重新归类——它们是游标的落地基址或下标项。
        // 候选单调变小，必收敛。
        Dictionary<int, Cursor> cursors;
        while (true)
        {
            cursors = [];
            foreach (var id in candidates)
            {
                List<Step>? steps = [];
                foreach (var definition in definitions[id])
                {
                    if (Linear(definition.Statement.Value, facts, candidates, 0, _aliases) is not { } address
                        || PointerStep(definition, address, candidates) is not { } step)
                    {
                        steps = null;
                        break;
                    }

                    steps.Add(step);
                }

                // 每次赋值都只是某个数组本身（无位移、无项：`colors = input.colors` 或 `new Color[n]` 两路汇合）的是数组引用变量，
                // 不是游标：留给派生的游标当基址（多写的基址局部是可信基址）。
                if (steps is not null && !steps.All(step => step.Base is not null && step.Source is null && step.Offset == 0 && step.Terms.Length == 0))
                {
                    cursors[id] = new Cursor((SemanticExpression.Local)definitions[id][0].Statement.Target, steps);
                }
            }

            Trace("pointer.candidates", candidates);
            Trace("pointer.classified", cursors.Keys);
            var classified = cursors.Keys.ToHashSet();
            var dropped = new HashSet<int>();
            while (true)
            {
                Prune(cursors, hasOrigin: step => step.Base is not null, dropped, isStill: step => step.Offset == 0 && step.Terms.Length == 0);
                // 值得换的族：至少一颗写多次（循环里前进、尾合并），或是写一次但定义不纯的内部指针（基址是字段读之类，求值器展不开它）
                // 且确有还没解开的使用（访存、比较、值类型方法的 this——早先已当数组取出元素的不算），或者定义里带着偏移轮刚开的下标。
                // 全是写一次的纯定义 / 数组引用本身的（`a = this.arr; p = a + 32`），求值器自己就按定义展开，不换。
                var strong = Occurrences(method, evaluator, cursors.Keys.ToHashSet(), linkValues: false)
                    .Where(occurrence => occurrence.Place is not (Place.Element or Place.Free))
                    .Select(occurrence => occurrence.Local)
                    .ToHashSet();
                var idle = Families(cursors)
                    .Where(family => !family.Any(id => definitions[id].Count >= 2
                        || (!facts.TryPureDefinition(id, out _)
                            && cursors[id].Steps.Any(step => step.Offset != 0 || step.Terms.Length > 0)
                            && (strong.Contains(id)
                                || cursors[id].Steps.Any(step => step.Terms.Any(term => SemanticExpressionWalk.All(term.Index)
                                    .Any(item => item is SemanticExpression.Local local && _owners.ContainsKey(local.Id))))))))
                    .SelectMany(family => family)
                    .ToList();
                if (idle.Count > 0)
                {
                    foreach (var id in idle)
                    {
                        cursors.Remove(id);
                        dropped.Add(id);
                    }

                    continue;
                }

                if (!Settle(cursors, PointerResidue, dropped))
                {
                    continue;
                }

                if (cursors.Count == 0)
                {
                    break;
                }

                var escaped = Occurrences(method, evaluator, cursors.Keys.ToHashSet(), linkValues: false)
                    .Where(occurrence => occurrence.Place == Place.Free)
                    .Select(occurrence => TraceEscape(occurrence).Local)
                    .ToHashSet();
                Trace("pointer.escaped", escaped);
                if (escaped.Count == 0)
                {
                    break;
                }

                foreach (var id in escaped)
                {
                    cursors.Remove(id);
                    dropped.Add(id);
                }
            }

            // 只因来源落选而去掉的留作候选：来源下一遍按普通基址归类后它们可能就成了。
            // 但因「定义提到候选」才进来的写一次纯定义局部，提到的候选都落选了就不再是候选——求值器自己展开它。
            var next = classified.Except(dropped).ToHashSet();
            for (var shrunk = true; shrunk;)
            {
                shrunk = false;
                foreach (var id in next.ToList())
                {
                    if (definitions[id].Count == 1 && facts.TryPureDefinition(id, out var pure)
                        && !Mentions(pure, next.Where(other => other != id).ToHashSet()))
                    {
                        next.Remove(id);
                        shrunk = true;
                    }
                }
            }

            if (next.SetEquals(candidates))
            {
                if (cursors.Count == 0)
                {
                    return method;
                }

                break;
            }

            candidates = next;
        }

        CollectPointerUses(method, facts, cursors);
        foreach (var cursor in cursors.Values)
        {
            Realign(cursor);
            Join(cursor);
            cursor.Index = NewLocal(Int32(cursor.Local.Evidence), cursor.Local);
        }

        // 只消有游标经它派生的拷贝网：整网换成网外那个数组引用，不然那个引用的活跃区间伸进循环、与网里的寄存器拷贝相交，
        // 发射时合不成一个变量（`colors3 = colors2`）。
        var derived = cursors.Values
            .SelectMany(cursor => cursor.Steps)
            .SelectMany(step => SemanticExpressionWalk.All(step.At.Statement.Value))
            .OfType<SemanticExpression.Local>()
            .Where(local => _aliases.ContainsKey(local.Id))
            .Select(local => _aliases[local.Id])
            .ToList();
        _aliases = _aliases
            .Where(pair => derived.Any(value => AccessPathFacts.SameValue(value, pair.Value)))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        ChooseBases(method, cursors, facts);
        InlineStatic(cursors, facts);
        Substituted += cursors.Count;
        var resolver = new AccessPathResolver(_lookup, _context) { Definition = facts.SingleDefinition };
        return Rewrite(
            method,
            cursors,
            cursor => new SemanticExpression.RuntimeIntrinsic(
                "ptr.add",
                [cursor.Base!, Affine(cursor.Index, cursor.Stride, cursor.Residue!.Value, Int64(cursor.Local.Evidence), cursor.Local.Evidence)],
                cursor.Local.Type,
                cursor.Local.Evidence),
            compares: expression => Simplify(expression, facts, resolver));
    }

    /// <summary>定下哪些游标的下标按定义式展开（见 <see cref="Cursor.Inline"/>）：写一次、项都是稳定值的纯算术，来源（若有）也是这样的游标。</summary>
    private void InlineStatic(Dictionary<int, Cursor> cursors, AccessPathFacts facts)
    {
        for (var progress = true; progress;)
        {
            progress = false;
            foreach (var cursor in cursors.Values)
            {
                if (cursor.Inline is not null || cursor.Steps is not [var step]
                    || !step.Terms.All(term => facts.IsPureArithmetic(term.Index, 0)))
                {
                    continue;
                }

                var terms = step.Terms;
                var landed = step.Offset;
                if (step.Source is { } source)
                {
                    if (cursors[source].Inline is not { } outer)
                    {
                        continue;
                    }

                    terms = Combine(outer.Terms, step.Terms);
                    landed += cursors[source].Residue!.Value + outer.Constant * cursor.Stride;
                }

                var constant = (landed - cursor.Residue!.Value) / cursor.Stride;
                cursor.Inline = (terms, constant);
                _inlineIndexes[cursor.Index.Id] = IndexSum(null, terms, cursor.Stride, constant, cursor.Local.Evidence);
                progress = true;
            }
        }
    }

    private static ImmutableArray<ScaledTerm> Combine(ImmutableArray<ScaledTerm> left, ImmutableArray<ScaledTerm> right)
    {
        var terms = left.ToList();
        foreach (var term in right)
        {
            var same = terms.FindIndex(existing => AccessPathFacts.SameValue(existing.Index, term.Index));
            if (same >= 0)
            {
                terms[same] = terms[same] with { Scale = terms[same].Scale + term.Scale };
            }
            else
            {
                terms.Add(term);
            }
        }

        terms.RemoveAll(term => term.Scale == 0);
        return [.. terms];
    }

    /// <summary>指针游标的余量：按元素区对齐（下标从 0 数起）。</summary>
    private static long PointerResidue(long offset, long stride) =>
        ManagedArrayType.VectorOffset + Mod(offset - ManagedArrayType.VectorOffset, stride);

    private Step? PointerStep(Definition definition, LinearAddress address, ISet<int> candidates)
    {
        if (address.Base is SemanticExpression.Local source && candidates.Contains(source.Id))
        {
            return new Step(definition, null, source.Id, address.Terms, address.Offset);
        }

        if (address.Base is null)
        {
            // 整数局部里装的指针：源是系数为 1 的那颗游标。
            return SplitSource(address, candidates) is { Source: { } integerSource } split
                ? new Step(definition, null, integerSource, split.Terms, address.Offset)
                : null;
        }

        // 偏移可以落在元素区之前（`&a[-1]` 起步、把数组头折进读的立即数时从对象起点起步）；
        // 只由对象起点赋值的是数组引用本身，在 Prune 里去掉。
        return TryArrayStride(address.Base.Type, out _)
            ? new Step(definition, address.Base, null, address.Terms, address.Offset)
            : null;
    }

    /// <summary>指针游标在使用点上的位移：访存地址、当数组用的那一格（<c>p[0]</c> 在 p + 32）、值类型方法的 this。</summary>
    private void CollectPointerUses(SemanticMethod method, AccessPathFacts facts, Dictionary<int, Cursor> cursors)
    {
        var ids = cursors.Keys.ToHashSet();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store && StoreAddressArguments(store) is var first and >= 0)
            {
                Count(store.Arguments[first], store.Arguments.Length > first + 1 && AccessPathFacts.TryInteger(store.Arguments[^1], out var stored) ? stored : 0);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address, ..] } load:
                        Count(address, load.Arguments.Length > 1 && AccessPathFacts.TryInteger(load.Arguments[1], out var loaded) ? loaded : 0);
                        break;
                    case SemanticExpression.ArrayElement { Second: null, Array: var array, Index: var index }
                        when AccessPathFacts.TryInteger(index, out var slot) && TryArrayStride(array.Type, out var declared):
                        Count(array, ManagedArrayType.VectorOffset + slot * declared);
                        break;
                    case SemanticExpression.Call { Receiver: { } receiver }:
                        Count(receiver, 0);
                        break;
                }
            }
        }

        void Count(SemanticExpression address, long extra)
        {
            if (Linear(address, facts, ids, 0) is { Base: SemanticExpression.Local local, Terms.Length: 0 } linear
                && cursors.TryGetValue(local.Id, out var cursor))
            {
                var offset = linear.Offset + extra;
                cursor.UseOffsets[offset] = cursor.UseOffsets.GetValueOrDefault(offset) + 1;
            }
        }
    }

    /// <summary>
    /// 余量只定到同余类；挑那个代表，使最常见的使用位移恰落在元素起点（<c>c + off − 32 ∈ [0, E)</c>），下标就从 k 本身数起，
    /// 不出现 <c>k − 1 … + 1</c>。各次赋值的下标按新余量重算，不变式不变。
    /// </summary>
    private static void Realign(Cursor cursor)
    {
        if (cursor.UseOffsets.Count == 0 || cursor.Residue is not { } residue)
        {
            return;
        }

        var offset = cursor.UseOffsets.OrderByDescending(pair => pair.Value).ThenBy(pair => SafeNumerics.UnsignedAbs(pair.Key)).First().Key;
        var preferred = ManagedArrayType.VectorOffset - offset;
        cursor.Residue = preferred + Mod(residue - preferred, cursor.Stride);
    }

    /// <summary>
    /// 换元后的基址：所有来路都是同一个不变的数组表达式（不重赋值的形参、写一次的局部，或游标定下之后再没被赋值的局部）时直接用它；
    /// 否则开一颗基址快照，在每次重定基址处赋值。只有一处来路的快照本身写一次，同族后继可以共用。
    /// </summary>
    private void ChooseBases(SemanticMethod method, Dictionary<int, Cursor> cursors, AccessPathFacts facts)
    {
        var assignments = Definitions(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var decided = new HashSet<int>();
        for (var progress = true; progress;)
        {
            progress = false;
            foreach (var cursor in cursors.Values)
            {
                if (decided.Contains(cursor.Local.Id))
                {
                    continue;
                }

                var origins = cursor.Steps.Where(step => step.Source != cursor.Local.Id).ToList();
                if (origins.Any(step => step.Source is { } source && !decided.Contains(source)))
                {
                    continue;
                }

                var bases = origins
                    .Select(step => step.Base ?? cursors[step.Source!.Value].Base)
                    .Where(item => item is not null)
                    .Cast<SemanticExpression>()
                    .ToList();
                if (bases.Count == 0)
                {
                    Capture(cursor, cursor.Local.Type);
                }
                else if (bases.All(item => facts.IsStable(item) || IsSnapshot(item) || Settled(item, cursor))
                    && bases.All(item => AccessPathFacts.SameValue(item, bases[0])))
                {
                    cursor.Base = bases[0];
                }
                else
                {
                    Capture(cursor, bases[0].Type);
                }

                decided.Add(cursor.Local.Id);
                progress = true;
            }
        }

        // 互为来路（成环）的游标：各自开快照。
        foreach (var cursor in cursors.Values.Where(cursor => !decided.Contains(cursor.Local.Id)))
        {
            var typed = cursor.Steps.FirstOrDefault(step => step.Base is not null)?.Base?.Type
                ?? cursors.Values
                    .SelectMany(other => other.Steps)
                    .FirstOrDefault(step => step.Base is not null)?.Base?.Type
                ?? cursor.Local.Type;
            Capture(cursor, typed);
        }

        void Capture(Cursor cursor, TypeConstraint type)
        {
            cursor.Snapshot = NewLocal(type, cursor.Local);
            cursor.Base = cursor.Snapshot;
        }

        // 只在一处赋值的快照写一次：它就是不变量。
        bool IsSnapshot(SemanticExpression expression) =>
            expression is SemanticExpression.Local local
            && cursors.Values.FirstOrDefault(other => other.Snapshot?.Id == local.Id) is { } owner
            && owner.Steps.Count(step => step.Source != owner.Local.Id) == 1;

        // 写多次的基址局部（`colors` 按分支取 input.colors 或新数组）：从这颗游标及其来源的任何一次赋值往后，控制流上再到不了
        // 它的赋值，它在游标的每个使用点上就还是游标定下那一刻的值，不用快照。
        bool Settled(SemanticExpression expression, Cursor cursor)
        {
            if (expression is not SemanticExpression.Local { Id: var id } || !assignments.TryGetValue(id, out var written)
                || byRef.Contains(id)
                || method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
            {
                return false;
            }

            var starts = new List<Definition>();
            var pending = new Stack<Cursor>([cursor]);
            var seen = new HashSet<int>();
            while (pending.TryPop(out var current))
            {
                if (!seen.Add(current.Local.Id))
                {
                    continue;
                }

                foreach (var step in current.Steps)
                {
                    starts.Add(step.At);
                    if (step.Source is { } source && cursors.TryGetValue(source, out var parent))
                    {
                        pending.Push(parent);
                    }
                }
            }

            return !starts.Any(start => Reaches(blocks, start, written));
        }
    }

    /// <summary>从 start 之后（不含）沿正常与异常出边能否走到 targets 里的某一句。</summary>
    private static bool Reaches(Dictionary<int, SemanticBlock> blocks, Definition start, List<Definition> targets)
    {
        if (targets.Any(target => target.Block == start.Block && target.Index > start.Index))
        {
            return true;
        }

        var visited = new HashSet<int>();
        var work = new Stack<int>(Successors(blocks[start.Block]));
        while (work.TryPop(out var id))
        {
            if (!visited.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (targets.Any(target => target.Block == id))
            {
                return true;
            }

            foreach (var successor in Successors(block))
            {
                work.Push(successor);
            }
        }

        return false;

        static IEnumerable<int> Successors(SemanticBlock block)
        {
            IEnumerable<int> normal = block.Statements.LastOrDefault() switch
            {
                SemanticStatement.Branch branch => [branch.TargetBlock],
                SemanticStatement.ConditionalBranch conditional => [conditional.TrueBlock, conditional.FalseBlock],
                _ => []
            };
            return normal.Concat(block.ExceptionSuccessors);
        }
    }

    /// <summary>
    /// 拷贝网：每次赋值都只是拷另一个局部 / 形参的候选（循环里来回倒的寄存器 <c>x6 = colors; … x6 = x6'</c>）。按拷贝方向
    /// （成员 → 它的来源成员）求强连通分量，从来源一侧往下定值：一个分量从外面流进来的都是同一个值 V，分量里每颗就是 V；
    /// 流进来的不止一个值（<c>colors</c> 按分支取 input.colors 或新数组），分量里每颗就是它自己，下游拷它得到的是它这个变量。
    /// 定为 V 的，若 V 是可信的数组引用，且 V 全方法一个值，或从这颗的任何一次赋值往后都再到不了 V 的赋值，就不是游标；
    /// 经它们派生的游标以 V 为基址（换元后读起来是 <c>colors[i]</c>，不是另开的快照）。
    /// </summary>
    private static Dictionary<int, SemanticExpression> CopyWebs(
        SemanticMethod method,
        Dictionary<int, List<Definition>> definitions,
        ISet<int> candidates,
        AccessPathFacts facts)
    {
        var aliases = new Dictionary<int, SemanticExpression>();
        if (method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            return aliases;
        }

        var copies = candidates
            .Where(id => definitions[id].All(definition => definition.Statement.Value is SemanticExpression.Local or SemanticExpression.Parameter))
            .ToHashSet();

        // Tarjan：来源一侧的分量先出来。
        var order = 0;
        var indices = new Dictionary<int, int>();
        var lowlinks = new Dictionary<int, int>();
        var stack = new Stack<int>();
        var components = new List<List<int>>();
        foreach (var id in copies)
        {
            if (!indices.ContainsKey(id))
            {
                Connect(id);
            }
        }

        var held = new Dictionary<int, SemanticExpression>();
        foreach (var component in components)
        {
            var members = component.ToHashSet();
            var inputs = component
                .SelectMany(id => definitions[id])
                .Select(definition => definition.Statement.Value)
                .Where(value => value is not SemanticExpression.Local { Id: var from } || !members.Contains(from))
                .Select(value => value is SemanticExpression.Local { Id: var from } && held.TryGetValue(from, out var flowed) ? flowed : value)
                .ToList();
            var single = inputs.Count > 0 && inputs.All(input => AccessPathFacts.SameValue(input, inputs[0]));
            foreach (var id in component)
            {
                held[id] = single ? inputs[0] : definitions[id][0].Statement.Target;
                if (single)
                {
                    aliases[id] = inputs[0];
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        foreach (var (id, value) in aliases.ToList())
        {
            var settled = AccessPathFacts.IsBaseType(value.Type) && facts.IsTrustedBase(value, out _)
                && (facts.IsStable(value)
                    || (value is SemanticExpression.Local { Id: var root } && !byRef.Contains(root)
                        && definitions.TryGetValue(root, out var written)
                        && !definitions[id].Any(definition => Reaches(blocks, definition, written))));
            if (!settled)
            {
                aliases.Remove(id);
            }
        }

        return aliases;

        void Connect(int id)
        {
            indices[id] = lowlinks[id] = order++;
            stack.Push(id);
            foreach (var definition in definitions[id])
            {
                if (definition.Statement.Value is not SemanticExpression.Local { Id: var from } || !copies.Contains(from))
                {
                    continue;
                }

                if (!indices.ContainsKey(from))
                {
                    Connect(from);
                    lowlinks[id] = Math.Min(lowlinks[id], lowlinks[from]);
                }
                else if (stack.Contains(from))
                {
                    lowlinks[id] = Math.Min(lowlinks[id], indices[from]);
                }
            }

            if (lowlinks[id] != indices[id])
            {
                return;
            }

            var component = new List<int>();
            int popped;
            do
            {
                popped = stack.Pop();
                component.Add(popped);
            }
            while (popped != id);
            components.Add(component);
        }
    }

    // ---------------------------------------------------------------- 共用

    private static Dictionary<int, List<Definition>> Definitions(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<Definition>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    if (!definitions.TryGetValue(local.Id, out var list))
                    {
                        definitions[local.Id] = list = [];
                    }

                    list.Add(new Definition(block.Id, index, assign));
                }
            }
        }

        return definitions;
    }

    /// <summary>
    /// 无基址的线性形里，系数为 1 的那颗候选（至多一颗）是源。别的项提到候选不在这里拒：候选只是上界（64 位整数计数器也在里面），
    /// 游标定下来之后 <see cref="Prune"/> 再去掉项里提到游标的。
    /// </summary>
    private static (int? Source, ImmutableArray<ScaledTerm> Terms)? SplitSource(LinearAddress address, ISet<int> candidates)
    {
        int? source = null;
        var rest = ImmutableArray.CreateBuilder<ScaledTerm>();
        foreach (var term in address.Terms)
        {
            if (term is { Scale: 1, Index: SemanticExpression.Local local } && candidates.Contains(local.Id))
            {
                if (source is not null)
                {
                    return null;
                }

                source = local.Id;
                continue;
            }

            rest.Add(term);
        }

        return (source, rest.ToImmutable());
    }

    private static bool IsPointerSlot(TypeConstraint type) => type is TypeConstraint.ManagedReference { Type: not null }
        or TypeConstraint.ManagedByRef { Type: not null }
        or TypeConstraint.NativePointer
        or TypeConstraint.Integer { Width: 64 }
        or TypeConstraint.Unknown;

    private static bool Mentions(SemanticExpression expression, ISet<int> locals) =>
        SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local local && locals.Contains(local.Id));

    /// <summary>
    /// 去掉（反复，直到不再变）：被别的游标的基址或下标项提到的（游标只能当源；当下标用就是普通整数，不是游标）、
    /// 来源不是游标的、整族没有落地基址的。
    /// </summary>
    private static void Prune(Dictionary<int, Cursor> cursors, Func<Step, bool> hasOrigin, ISet<int> dropped, Func<Step, bool> isStill)
    {
        for (var changed = true; changed;)
        {
            changed = false;
            var ids = cursors.Keys.ToHashSet();
            var mentioned = cursors.Values
                .SelectMany(cursor => cursor.Steps)
                .SelectMany(step => step.Terms.Select(term => term.Index).Concat(step.Base is { } stepBase ? [stepBase] : []))
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Where(ids.Contains)
                .ToHashSet();
            foreach (var id in mentioned)
            {
                cursors.Remove(id);
                dropped.Add(id);
                changed = true;
            }

            // 一族（经来源连在一起）的每次赋值都「不动」（指针轮：偏移 0、无下标项——只是数组引用落地与互相复制，`x = c ? a : b`、
            // 循环里来回倒的数组局部；偏移轮：只有常数初值、没有任何前进）：那是引用 / 常数的汇合，不是游标，整族不换。
            // 也挡住了把自己上一轮开的基址快照（同样只是引用的汇合）再换一遍、一轮叠一层下标的事。
            foreach (var family in Families(cursors))
            {
                if (family.All(id => cursors[id].Steps.All(isStill)))
                {
                    foreach (var id in family)
                    {
                        cursors.Remove(id);
                        dropped.Add(id);
                    }

                    changed = true;
                }
            }

            foreach (var (id, cursor) in cursors.ToList())
            {
                if (cursor.Steps.Any(step => step.Source is { } source && !cursors.ContainsKey(source)))
                {
                    cursors.Remove(id);
                    changed = true;
                }
            }

            var grounded = cursors.Where(pair => pair.Value.Steps.Any(hasOrigin)).Select(pair => pair.Key).ToHashSet();
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var (id, cursor) in cursors)
                {
                    if (!grounded.Contains(id) && cursor.Steps.Any(step => step.Source is { } source && grounded.Contains(source)))
                    {
                        grounded.Add(id);
                        grew = true;
                    }
                }
            }

            foreach (var id in cursors.Keys.Where(id => !grounded.Contains(id)).ToList())
            {
                cursors.Remove(id);
                changed = true;
            }
        }
    }

    /// <summary>经来源步连在一起的游标族。</summary>
    private static List<List<int>> Families(Dictionary<int, Cursor> cursors)
    {
        var parent = cursors.Keys.ToDictionary(id => id);
        int Find(int id) => parent[id] == id ? id : parent[id] = Find(parent[id]);
        foreach (var cursor in cursors.Values)
        {
            foreach (var step in cursor.Steps)
            {
                if (step.Source is { } source && parent.ContainsKey(source))
                {
                    parent[Find(cursor.Local.Id)] = Find(source);
                }
            }
        }

        return [.. cursors.Keys.GroupBy(Find).Select(group => group.ToList())];
    }

    /// <summary>
    /// 定下每颗游标的元素宽与余量：数组来路给元素宽（指针轮；偏移轮已从使用点定好），经游标来路传递；余量按
    /// <paramref name="residue"/> 从第一处落地来路取，其余来路必须同余；每项系数都得是元素宽的整数倍。
    /// 有冲突的游标去掉并返回 false（调用方重新修剪）。
    /// </summary>
    private bool Settle(Dictionary<int, Cursor> cursors, Func<long, long, long> residue, ISet<int> dropped)
    {
        foreach (var cursor in cursors.Values)
        {
            cursor.Residue = null;
            if (cursor.Stride == 0)
            {
                foreach (var step in cursor.Steps.Where(step => step.Base is not null))
                {
                    TryArrayStride(step.Base!.Type, out var stride);
                    if (cursor.Stride == 0)
                    {
                        cursor.Stride = stride;
                    }
                    else if (cursor.Stride != stride)
                    {
                        cursor.Stride = -1;
                    }
                }
            }
        }

        var conflicted = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var cursor in cursors.Values)
            {
                if (conflicted.Contains(cursor.Local.Id))
                {
                    continue;
                }

                foreach (var step in cursor.Steps)
                {
                    if (step.Source is { } missing && !cursors.ContainsKey(missing))
                    {
                        conflicted.Add(cursor.Local.Id);
                        break;
                    }

                    long? stride = step.Source is { } source && source != cursor.Local.Id ? cursors[source].Stride : null;
                    if (stride is > 0 && cursor.Stride == 0)
                    {
                        cursor.Stride = stride.Value;
                        changed = true;
                    }
                    else if (stride is { } other && other != 0 && other != cursor.Stride)
                    {
                        conflicted.Add(cursor.Local.Id);
                        break;
                    }

                    if (cursor.Stride <= 0)
                    {
                        continue;
                    }

                    // 这一来路落在 x 上的位置：落地来路是 Offset；游标来路是来源的余量 + Offset。
                    long? landed = step.Source switch
                    {
                        null => step.Offset,
                        { } from when from == cursor.Local.Id => null,
                        { } from => cursors[from].Residue is { } fromResidue ? fromResidue + step.Offset : null
                    };
                    if (landed is not { } at)
                    {
                        continue;
                    }

                    if (cursor.Residue is null)
                    {
                        cursor.Residue = residue(at, cursor.Stride);
                        changed = true;
                    }
                    else if (Mod(at - cursor.Residue.Value, cursor.Stride) != 0)
                    {
                        conflicted.Add(cursor.Local.Id);
                        break;
                    }
                }
            }
        }

        foreach (var cursor in cursors.Values)
        {
            if (cursor.Stride <= 0 || cursor.Residue is null
                || cursor.Steps.Any(step => step.Terms.Any(term => term.Scale % cursor.Stride != 0))
                || cursor.Steps.Any(step => step.Source == cursor.Local.Id && step.Offset % cursor.Stride != 0))
            {
                conflicted.Add(cursor.Local.Id);
            }
        }

        foreach (var id in conflicted)
        {
            cursors.Remove(id);
            dropped.Add(id);
        }

        return conflicted.Count == 0;
    }

    /// <summary>
    /// 每处出现候选的位置。地址：访存（<c>load.unknown</c> / <c>load.compound</c> 的实参、写的地址实参）里经纯算术到达；
    /// <paramref name="linkValues"/> 时（偏移轮）非游标局部的定义本身也是地址（<c>w = arr + v</c>）。游标自己的定义不算出现。
    /// </summary>
    private List<Occurrence> Occurrences(
        SemanticMethod method,
        AddressEvaluator evaluator,
        ISet<int> cursors,
        bool linkValues)
    {
        var found = new List<Occurrence>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var point = (block.Id, index);
                LinearAddress? At(Func<LinearAddress?> evaluate)
                {
                    evaluator.Use = point;
                    evaluator.Statement = statement;
                    try
                    {
                        return evaluate();
                    }
                    finally
                    {
                        evaluator.Use = null;
                        evaluator.Statement = null;
                    }
                }

                var visitor = new Visitor(this, evaluator, cursors, (local, place, address, link) =>
                    found.Add(new Occurrence(local, place, () => At(address), link, statement)));
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target } when cursors.Contains(target.Id):
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local linked, Value: var value } when linkValues:
                        visitor.Visit(value, Place.Address, () => evaluator.Evaluate(value, out _), linked.Id);
                        break;
                    case SemanticStatement.Assign assign:
                        if (assign.Target is not SemanticExpression.Local)
                        {
                            visitor.Visit(assign.Target, Place.Free, null, null);
                        }

                        visitor.Visit(assign.Value, Place.Free, null, null);
                        break;
                    case SemanticStatement.StoreIntrinsic store when StoreAddressArguments(store) is var first and >= 0:
                        for (var argument = 0; argument < store.Arguments.Length; argument++)
                        {
                            var isAddress = argument >= first;
                            visitor.Visit(
                                store.Arguments[argument],
                                isAddress ? Place.Address : Place.Free,
                                isAddress ? () => StoreLinear(store, evaluator) : null,
                                null);
                        }

                        break;
                    default:
                        foreach (var root in SemanticExpressionWalk.Roots(statement))
                        {
                            visitor.Visit(root, Place.Free, null, null);
                        }

                        break;
                }
            }
        }

        return found;
    }

    /// <summary>写的地址实参从哪一格起：<c>store.unknown(v, addr[, off])</c> 从 1，<c>store.compound(v…, addr[, off])</c> 末格为常数偏移时从末两格、否则末格；别的写 -1。</summary>
    private static int StoreAddressArguments(SemanticStatement.StoreIntrinsic store) => store.Name switch
    {
        "store.unknown" when store.Arguments.Length is 2 or 3 => 1,
        "store.compound" when store.Arguments.Length == 2 => 1,
        "store.compound" when store.Arguments.Length >= 3 =>
            AccessPathFacts.TryInteger(store.Arguments[^1], out _) ? store.Arguments.Length - 2 : store.Arguments.Length - 1,
        _ => -1
    };

    private static LinearAddress? StoreLinear(SemanticStatement.StoreIntrinsic store, AddressEvaluator evaluator)
    {
        if (store.Name == "store.compound")
        {
            if (store.Arguments.Length >= 3 && AccessPathFacts.TryInteger(store.Arguments[^1], out var offset))
            {
                return evaluator.Evaluate(store.Arguments[^2], offset, out _);
            }

            return store.Arguments.Length >= 2 ? evaluator.Evaluate(store.Arguments[^1], out _) : null;
        }

        return AccessPathFolding.StoreAddress(store, evaluator, out _, out _);
    }

    /// <summary>
    /// 自顶向下找候选的出现。地址 / 比较 / 接收者位置只经纯算术往下传；访存把实参变成地址位置，比较把两侧变成比较位置，
    /// 值类型方法的 this 是接收者位置；其余节点的子表达式一律回到 Free。
    /// </summary>
    private sealed class Visitor(
        CursorSubstitution owner,
        AddressEvaluator evaluator,
        ISet<int> cursors,
        Action<int, Place, Func<LinearAddress?>, int?> add)
    {
        public void Visit(SemanticExpression expression, Place place, Func<LinearAddress?>? address, int? link)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when cursors.Contains(local.Id):
                    add(local.Id, place, address ?? (() => null), place == Place.Address ? link : null);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                    foreach (var argument in load.Arguments)
                    {
                        Visit(argument, Place.Address, () => AccessPathFolding.LoadAddress(load, evaluator, out _), null);
                    }

                    return;
                // 块拷贝的指针实参也是地址；调用本身换元前后都是残留，实参里的游标换成线性式不添残留（见 Unresolved）。
                case SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset" } block:
                    foreach (var argument in block.Arguments)
                    {
                        Visit(argument, Place.Address, () => evaluator.Evaluate(argument, out _), null);
                    }

                    return;
                case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare:
                    Visit(compare.Left, Place.Compare, null, null);
                    Visit(compare.Right, Place.Compare, null, null);
                    return;
                case SemanticExpression.Call { Receiver: { } receiver, Method: { } called } call
                    when owner._lookup.IsValueType(called.DeclaringType, owner._context) is true:
                    Visit(receiver, Place.Receiver, () => evaluator.Evaluate(receiver, out _), null);
                    foreach (var argument in call.Arguments)
                    {
                        Visit(argument, Place.Free, null, null);
                    }

                    if (call.StructureReturn is { } structureReturn)
                    {
                        Visit(structureReturn, Place.Free, null, null);
                    }

                    return;
                // 早先把内部指针当成了数组（`p[0].f`，p = arr + 72·t）：那一格就在 p + 32 + 下标·元素宽，也是地址。
                case SemanticExpression.ArrayElement { Second: null } element:
                    Visit(element.Array, Place.Element, null, null);
                    Visit(element.Index, Place.Free, null, null);
                    return;
            }

            var through = place != Place.Free && IsArithmetic(expression);
            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child, through ? place : Place.Free, through ? address : null, through ? link : null);
            }
        }
    }

    private static bool IsArithmetic(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant => true,
        SemanticExpression.Binary { Operator: "+" or "-" or "*" or "<<" or "|" or "or" } => true,
        SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } => true,
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "arm64.sbfiz" or "arm64.ubfiz"
                or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
        } => true,
        _ => false
    };

    /// <summary>
    /// 换元改写：游标的每次赋值换成下标（与快照）的赋值；别处出现换成 <paramref name="replacement"/>；
    /// <paramref name="compares"/> 再看一遍换过的比较与接收者。
    /// </summary>
    private SemanticMethod Rewrite(
        SemanticMethod method,
        Dictionary<int, Cursor> cursors,
        Func<Cursor, SemanticExpression> replacement,
        Func<SemanticExpression, SemanticExpression>? compares)
    {
        var steps = cursors.Values
            .SelectMany(cursor => cursor.Steps.Select(step => (Cursor: cursor, Step: step)))
            .ToDictionary(item => (item.Step.At.Block, item.Step.At.Index));
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (steps.TryGetValue((block.Id, index), out var definition))
                {
                    statements.AddRange(Reassign(definition.Cursor, definition.Step, cursors));
                    continue;
                }

                // 拷贝网（见 CopyWebs）里的拷贝删掉，读它们的地方换成网外那个数组引用。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local copied } && _aliases.ContainsKey(copied.Id))
                {
                    continue;
                }

                statements.Add(SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is SemanticExpression.Local local && cursors.TryGetValue(local.Id, out var cursor))
                    {
                        return replacement(cursor);
                    }

                    if (expression is SemanticExpression.Local member && _aliases.TryGetValue(member.Id, out var value))
                    {
                        return value;
                    }

                    return compares is null ? expression : compares(expression);
                }));
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return AccessPathFolding.WithBlocks(method, blocks);
    }

    /// <summary>一次赋值 x 换成：（重定基址时）快照赋值，再加下标赋值。</summary>
    private static IEnumerable<SemanticStatement> Reassign(Cursor cursor, Step step, Dictionary<int, Cursor> cursors)
    {
        var evidence = step.At.Statement.Evidence;
        var stride = cursor.Stride;
        var residue = cursor.Residue!.Value;
        if (cursor.Snapshot is { } snapshot && step.Source != cursor.Local.Id)
        {
            yield return new SemanticStatement.Assign(
                snapshot,
                step.Base ?? cursors[step.Source!.Value].Base!,
                evidence);
        }

        SemanticExpression? start = null;
        var terms = step.Terms;
        long landed;
        if (step.Source is { } source)
        {
            var from = cursors[source];
            landed = from.Residue!.Value + step.Offset;
            // 来源的下标就是它的定义式：并进来（`half + j`），不经来源那颗只写一次的下标局部。
            if (source != cursor.Local.Id && from.Inline is { } outer)
            {
                terms = Combine(outer.Terms, step.Terms);
                landed += outer.Constant * stride;
            }
            else
            {
                start = from.Index;
            }
        }
        else
        {
            landed = step.Offset;
        }

        yield return new SemanticStatement.Assign(
            cursor.Index,
            IndexSum(start, terms, stride, (landed - residue) / stride, evidence),
            evidence);
    }

    /// <summary><c>start + Σ (Scale/E)·Index + constant</c>，按 int 下标。</summary>
    private static SemanticExpression IndexSum(
        SemanticExpression? start,
        ImmutableArray<ScaledTerm> terms,
        long stride,
        long constant,
        EvidenceSet evidence)
    {
        var type = Int32(evidence);
        var sum = start;
        foreach (var term in terms)
        {
            // 乘积按 C# 的整数提升定型：bool / byte / short 的项（g3 SurfaceGenerator 的 `count - isClosed` 游标，isClosed 乘 -1）乘出来是 int，
            // 按项自己的 bool 定型会写成 `(bool)((isClosed ? 1 : 0) * -1)`。
            var factor = term.Scale / stride;
            var product = term.Index.Type is TypeConstraint.Integer { Width: >= 32 } ? term.Index.Type : type;
            var part = factor == 1
                ? term.Index
                : new SemanticExpression.Binary("*", term.Index, Constant(factor, product, evidence), product, evidence);
            sum = sum is null ? part : new SemanticExpression.Binary("+", sum, part, type, evidence);
        }

        if (sum is null)
        {
            return Constant(constant, type, evidence);
        }

        return constant switch
        {
            0 => sum,
            > 0 => new SemanticExpression.Binary("+", sum, Constant(constant, type, evidence), type, evidence),
            _ => new SemanticExpression.Binary("-", sum, Constant(-constant, type, evidence), type, evidence)
        };
    }

    /// <summary><c>E·k + c</c>。</summary>
    private static SemanticExpression Affine(SemanticExpression.Local index, long stride, long residue, TypeConstraint type, EvidenceSet evidence)
    {
        SemanticExpression scaled = stride == 1
            ? index
            : new SemanticExpression.Binary("*", index, Constant(stride, type, evidence), type, evidence);
        return residue == 0
            ? scaled
            : new SemanticExpression.Binary("+", scaled, Constant(residue, type, evidence), type, evidence);
    }

    /// <summary>
    /// 换过之后：同一基址上的两颗地址比较换成下标比较（元素宽为正，指针序就是下标序）；值类型方法的 this 换成那一格。
    /// 化不开的原样留着，验收时整族撤回。
    /// </summary>
    private SemanticExpression Simplify(SemanticExpression expression, AccessPathFacts facts, AccessPathResolver resolver)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare
                when IsSubstituted(compare.Left) || IsSubstituted(compare.Right):
            {
                if (Linear(Expand(compare.Left), facts, null, 0, _aliases) is not { } lhs || Linear(Expand(compare.Right), facts, null, 0, _aliases) is not { } rhs)
                {
                    return expression;
                }

                // 两侧同一基址时按元素宽约；都没有基址（字节偏移）时按各项系数的最大公约数约。
                long stride;
                if (lhs.Base is not null || rhs.Base is not null)
                {
                    if (lhs.Base is not { } left || rhs.Base is not { } right
                        || !AccessPathFacts.SameValue(left, right) || !TryArrayStride(left.Type, out stride))
                    {
                        return expression;
                    }
                }
                else
                {
                    if (lhs.Terms.Concat(rhs.Terms).Any(term => term.Scale == long.MinValue))
                    {
                        return expression;
                    }

                    stride = lhs.Terms.Concat(rhs.Terms).Aggregate(0L, (gcd, term) => Gcd(gcd, Math.Abs(term.Scale)));
                    if (stride <= 0)
                    {
                        return expression;
                    }
                }

                var delta = rhs.Offset - lhs.Offset;
                if (delta % stride != 0 || lhs.Terms.Concat(rhs.Terms).Any(term => term.Scale % stride != 0))
                {
                    return expression;
                }

                // 元素宽为正，指针序就是下标序；常数挪到右边。
                return new SemanticExpression.Binary(
                    compare.Operator.TrimEnd('u'),
                    IndexSum(null, lhs.Terms, stride, 0, compare.Evidence),
                    IndexSum(null, rhs.Terms, stride, delta / stride, compare.Evidence),
                    compare.Type,
                    compare.Evidence);
            }

            case SemanticExpression.Call { Receiver: { } receiver, Method: { } called } call
                when IsSubstituted(receiver) && _lookup.IsValueType(called.DeclaringType, _context) is true:
            {
                var access = new TypeConstraint.ManagedValue(called.DeclaringType, call.Evidence);
                return Linear(Expand(receiver), facts, null, 0, _aliases) is { Base: not null } address
                    && resolver.Resolve(address, access, call.Evidence, out _) is { } slot
                        ? call with { Receiver = slot }
                        : expression;
            }

            // 当成数组用过的游标再取字段（`p[0].y`，p = vertices + 40 + 12·t）：按真实基址加上数组头、元素偏移与字段偏移重新解
            // （`vertices + 40 + 32 + 4 = vertices + 32 + 3·12 + 8 = vertices[t + 3].z`）。
            case SemanticExpression.Field { IsStatic: false, Receiver: not null } field
                when IsSubstituted(field.Receiver)
                    && TryFieldOverSubstitutedElement(field, facts, resolver) is { } resolvedField:
                return resolvedField;

            // 当成数组用过的游标：`p[i]` 就是 p + 32 + i·S 那一格（S 是 p 标的数组元素宽），按真实基址重新解。
            case SemanticExpression.ArrayElement { Second: null } element
                when IsSubstituted(element.Array) && !IsSubstituted(element.Index)
                    && TryArrayStride(element.Array.Type, out var declared)
                    && Linear(Expand(element.Array), facts, null, 0, _aliases) is { Base: not null } at
                    && Linear(Expand(element.Index), facts, null, 0, _aliases) is { Base: null } index:
            {
                var address = new LinearAddress(
                    at.Base,
                    [.. at.Terms, .. index.Terms.Select(term => term with { Scale = term.Scale * declared })],
                    at.Offset + ManagedArrayType.VectorOffset + index.Offset * declared);
                return resolver.Resolve(address, element.Type, element.Evidence, out _) ?? expression;
            }

            default:
                return expression;
        }
    }

    /// <summary>按定义式展开的下标局部换回式子（见 <see cref="Cursor.Inline"/>）。</summary>
    private SemanticExpression Expand(SemanticExpression expression) =>
        _inlineIndexes.Count == 0
            ? expression
            : SemanticExpressionRewrite.Expression(expression, item =>
                item is SemanticExpression.Local local && _inlineIndexes.TryGetValue(local.Id, out var inline) ? inline : item);

    private bool IsSubstituted(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local local && _owners.ContainsKey(local.Id));

    /// <summary>
    /// 线性形：<c>ptr.add</c> / 加减 / 乘常数 / 左移常数 / 扩展后移位 / 抬宽穿过去，写一次的纯定义展开（循环外算好的
    /// <c>end = arr + 32 + n·4</c>），基址类型的值是基址，别的整数值是下标项。<paramref name="atoms"/>（候选游标）原样当原子：
    /// 它们的定义是 <c>ptr.add</c> 之类的 intrinsic，按 <see cref="AccessPathFacts.IsTrustedBase"/> 不算可信基址，
    /// 可换元正是要按它们的定义整体代换；给了 <paramref name="atoms"/> 时别的基址仍要可信。
    /// </summary>
    private static LinearAddress? Linear(
        SemanticExpression expression,
        AccessPathFacts facts,
        ISet<int>? atoms,
        int depth,
        IReadOnlyDictionary<int, SemanticExpression>? aliases = null)
    {
        if (depth > 24)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Constant constant when AccessPathFacts.TryInteger(constant, out var value):
                return LinearAddress.Constant(value);
            // 拷贝网里的局部就是网外那个数组引用（见 CopyWebs）。
            case SemanticExpression.Local local when aliases is not null && aliases.TryGetValue(local.Id, out var alias):
                return Linear(alias, facts, atoms, depth + 1, aliases);
            case SemanticExpression.Local local when atoms?.Contains(local.Id) == true:
                return AccessPathFacts.IsBaseType(local.Type) ? LinearAddress.OfBase(local) : LinearAddress.OfIndex(local);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                Arguments: [var a, var b]
            }:
                return Sum(Linear(a, facts, atoms, depth + 1, aliases), Linear(b, facts, atoms, depth + 1, aliases), 1);
            case SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b }:
                return Sum(Linear(a, facts, atoms, depth + 1, aliases), Linear(b, facts, atoms, depth + 1, aliases), 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var a, var b] }:
                return Sum(Linear(a, facts, atoms, depth + 1, aliases), Linear(b, facts, atoms, depth + 1, aliases), -1);
            case SemanticExpression.Binary { Operator: "-", Left: var a, Right: var b }:
                return Sum(Linear(a, facts, atoms, depth + 1, aliases), Linear(b, facts, atoms, depth + 1, aliases), -1);
            case SemanticExpression.Binary { Operator: "*", Left: var a, Right: var b } when AccessPathFacts.TryInteger(b, out var factor):
                return Times(Linear(a, facts, atoms, depth + 1, aliases), factor);
            case SemanticExpression.Binary { Operator: "*", Left: var a, Right: var b } when AccessPathFacts.TryInteger(a, out var factor):
                return Times(Linear(b, facts, atoms, depth + 1, aliases), factor);
            case SemanticExpression.Binary { Operator: "<<", Left: var a, Right: var b }
                when AccessPathFacts.TryInteger(b, out var shift) && shift is >= 0 and <= 16:
                return Times(Linear(a, facts, atoms, depth + 1, aliases), 1L << (int)shift);
            // `sbfiz / ubfiz x, #lsb, #32`、`(x << 32) >> s`：32 位下标扩展后乘 2^k。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz" or "arm64.ubfiz", Arguments: [var inserted, var lsbArgument, var widthArgument] }
                when AccessPathFacts.TryInteger(lsbArgument, out var lsb) && lsb is >= 0 and <= 16
                    && AccessPathFacts.TryInteger(widthArgument, out var bits) && bits == 32:
                return Times(Linear(inserted, facts, atoms, depth + 1, aliases), 1L << (int)lsb);
            case SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Binary { Operator: "<<", Left: var widened, Right: var up }, Right: var down }
                when AccessPathFacts.TryInteger(up, out var upBits) && upBits == 32
                    && AccessPathFacts.TryInteger(down, out var downBits) && downBits is >= 16 and <= 32:
                return Times(Linear(widened, facts, atoms, depth + 1, aliases), 1L << (int)(32 - downBits));
            case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } widen:
                return Linear(widen.Operand, facts, atoms, depth + 1, aliases);
            case SemanticExpression.Local local when facts.TryPureDefinition(local.Id, out var definition):
                return Linear(definition, facts, atoms, depth + 1, aliases);
        }

        if (expression.Type is TypeConstraint.ManagedValue { Type: var arrayKey } && ManagedArrayType.IsArray(arrayKey))
        {
            expression = expression with { Type = new TypeConstraint.ManagedReference(arrayKey, expression.Type.Evidence) };
        }

        if (AccessPathFacts.IsBaseType(expression.Type))
        {
            return atoms is null || facts.IsTrustedBase(expression, out _) ? LinearAddress.OfBase(expression) : null;
        }

        return expression.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown
            && expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                or SemanticExpression.ArrayElement or SemanticExpression.Call or SemanticExpression.Unary
                ? LinearAddress.OfIndex(expression)
                : null;

        static LinearAddress? Sum(LinearAddress? left, LinearAddress? right, long sign)
        {
            if (left is null || right is null || (right.Base is not null && (sign != 1 || left.Base is not null)))
            {
                return null;
            }

            var terms = left.Terms.ToList();
            foreach (var term in right.Terms)
            {
                var same = terms.FindIndex(existing => AccessPathFacts.SameValue(existing.Index, term.Index));
                if (same >= 0)
                {
                    terms[same] = terms[same] with { Scale = terms[same].Scale + sign * term.Scale };
                }
                else
                {
                    terms.Add(term with { Scale = sign * term.Scale });
                }
            }

            terms.RemoveAll(term => term.Scale == 0);
            return new LinearAddress(left.Base ?? right.Base, [.. terms], unchecked(left.Offset + sign * right.Offset));
        }

        static LinearAddress? Times(LinearAddress? value, long factor) =>
            value is null || value.Base is not null
                ? null
                : new LinearAddress(
                    null,
                    [.. value.Terms.Select(term => term with { Scale = unchecked(term.Scale * factor) })],
                    unchecked(value.Offset * factor));
    }

    /// <summary>
    /// 验收：折叠之后，新开的下标 / 快照仍出现在指针形里（任何 intrinsic 的实参、写的地址实参、指针类型的算术）的，
    /// 它所在的整族都要撤回。返回这些族的全部原局部编号。
    /// </summary>
    public HashSet<int> Unresolved(SemanticMethod method)
    {
        var owners = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var before = owners.Count;
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic store:
                    var first = StoreAddressArguments(store);
                    for (var argument = 0; argument < store.Arguments.Length; argument++)
                    {
                        Scan(store.Arguments[argument], first < 0 || argument >= first, owners);
                    }

                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Scan(root, inPointer: false, owners);
                    }

                    break;
            }

            if (Tracing && owners.Count != before)
            {
                Console.Error.WriteLine($"[cursor] {_method.Method}\tleft\t{SemanticDump.Statement(statement)}");
            }
        }

        var families = owners.Select(Find).ToHashSet();
        return _parent.Keys.Where(id => families.Contains(Find(id))).ToHashSet();
    }

    private void Scan(SemanticExpression expression, bool inPointer, HashSet<int> owners)
    {
        if (expression is SemanticExpression.Local local)
        {
            if (inPointer && _owners.TryGetValue(local.Id, out var owner))
            {
                owners.Add(owner);
            }

            return;
        }

        // 块拷贝换元前就是残留：实参里的线性式不算新留下的指针形。整颗元素的拷贝已由 TryBlockCopy 写成赋值
        // （Spline.Break 的 `memcpy(t, points + v, 72)`）；剩下的（另一头是帧上临时量）撤回也收不掉，只会把指针算术原样放回来。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset" })
        {
            return;
        }

        var pointer = expression switch
        {
            SemanticExpression.RuntimeIntrinsic => true,
            SemanticExpression.ArrayElement => false,
            SemanticExpression.Binary or SemanticExpression.Unary =>
                inPointer || AccessPathFacts.IsBaseType(expression.Type) || expression.Type is TypeConstraint.NativePointer,
            _ => inPointer
        };
        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            Scan(child, pointer, owners);
        }
    }

    private SemanticExpression.Local NewLocal(TypeConstraint type, SemanticExpression.Local owner)
    {
        var local = new SemanticExpression.Local(_next++, null, type, owner.Evidence);
        _owners[local.Id] = owner.Id;
        Find(owner.Id);
        return local;
    }

    private void Join(Cursor cursor)
    {
        Find(cursor.Local.Id);
        foreach (var step in cursor.Steps)
        {
            if (step.Source is { } source)
            {
                Union(cursor.Local.Id, source);
            }
        }
    }

    private int Find(int id)
    {
        if (!_parent.TryGetValue(id, out var parent))
        {
            _parent[id] = id;
            return id;
        }

        if (parent == id)
        {
            return id;
        }

        var root = Find(parent);
        _parent[id] = root;
        return root;
    }

    private void Union(int left, int right)
    {
        var a = Find(left);
        var b = Find(right);
        if (a != b)
        {
            _parent[a] = b;
        }
    }

    private SemanticExpression? TryFieldOverSubstitutedElement(
        SemanticExpression.Field outer,
        AccessPathFacts facts,
        AccessPathResolver resolver)
    {
        var chain = new List<SemanticExpression.Field>();
        SemanticExpression current = outer;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } member)
        {
            chain.Add(member);
            current = receiver;
        }

        if (current is not SemanticExpression.ArrayElement { Second: null } element
            || !IsSubstituted(element.Array)
            || IsSubstituted(element.Index)
            || !TryArrayStride(element.Array.Type, out var declared)
            || Linear(Expand(element.Array), facts, null, 0, _aliases) is not { Base: not null } at
            || Linear(Expand(element.Index), facts, null, 0, _aliases) is not { Base: null } index)
        {
            return null;
        }

        long fieldOffset = 0;
        var ownerType = element.Type;
        for (var i = chain.Count - 1; i >= 0; i--)
        {
            if (ownerType is not TypeConstraint.ManagedValue { Type: var ownerKey }
                || resolver.OffsetOf(ownerKey, chain[i].Key.Name) is not { } step)
            {
                return null;
            }

            fieldOffset += step;
            ownerType = chain[i].Type;
        }

        var address = new LinearAddress(
            at.Base,
            [.. at.Terms, .. index.Terms.Select(term => term with { Scale = term.Scale * declared })],
            at.Offset + ManagedArrayType.VectorOffset + index.Offset * declared + fieldOffset);
        return resolver.Resolve(address, outer.Type, outer.Evidence, out _);
    }

    private static bool IsRank2RowOffsetTerm(SemanticExpression expression, SemanticExpression array, int cursorLocalId)
    {
        if (expression is not SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right })
        {
            return false;
        }

        return IsGetLength1(left, array) && PeelLocal(right) == cursorLocalId
            || IsGetLength1(right, array) && PeelLocal(left) == cursorLocalId;

        static bool IsGetLength1(SemanticExpression node, SemanticExpression arr)
        {
            while (node is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } u)
            {
                node = u.Operand;
            }

            return node is SemanticExpression.Call
            {
                DisplayName: "GetLength",
                Receiver: { } receiver,
                Arguments: [var dim]
            }
            && AccessPathFacts.TryInteger(dim, out var d) && d == 1
            && AccessPathFacts.SameValue(receiver, arr);
        }

        static int PeelLocal(SemanticExpression node)
        {
            while (node is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } u)
            {
                node = u.Operand;
            }

            return node is SemanticExpression.Local local ? local.Id : -1;
        }
    }

    private bool TryArrayStride(TypeConstraint type, out long stride, bool allowRank2 = false)
    {
        stride = 0;
        if (type is TypeConstraint.ManagedValue { Type: var valueKey } && ManagedArrayType.IsArray(valueKey))
        {
            type = new TypeConstraint.ManagedReference(valueKey, type.Evidence);
        }

        if (type is not TypeConstraint.ManagedReference { Type: not null }
            || !ManagedArrayType.IsArray(type)
            || !(ManagedArrayType.IsSingleDimensional(type) || allowRank2 && ManagedArrayType.RankOf(type) == 2)
            || !ManagedArrayType.TryElement(type, out var parsed))
        {
            return false;
        }

        var element = ArrayAddressing.RefineValueElement(parsed, _lookup, _context);
        if (!ArrayAddressing.TryElementStride(element, _lookup, _context, out var value) || value <= 0)
        {
            return false;
        }

        stride = value;
        return true;
    }

    /// <summary>
    /// 新开的下标 k 与原有的整数计数器 i 同步：两者各只赋值两次，初值是同一个基（常数，或同一个局部 / 形参）加常数，
    /// 等步长的前进；两组配对语句各在同一块或同一条直线链上（见 <see cref="Span"/>），之间都没碰 k、i 和那个基。
    /// 于是处处 k = i + (a − b)，k 换成 i（原来那个计数器读起来就是源码里的下标）。
    /// </summary>
    public SemanticMethod MergeLockstepIndexes(SemanticMethod method)
    {
        var definitions = Definitions(method);
        var facts = new AccessPathFacts(method);
        // 作 ref / out 实参交出去的计数器另有看不见的写。
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var replacements = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in definitions)
        {
            if (!_owners.ContainsKey(id) || list.Count != 2 || list[0].Statement.Target.Type is not TypeConstraint.Integer
                || byRef.Contains(id) || Lockstep(id, list) is not ({ } kInit, { } kStep, var kBase, var a, var step))
            {
                continue;
            }

            foreach (var (other, otherList) in definitions)
            {
                if (other == id || _owners.ContainsKey(other) || otherList.Count != 2 || byRef.Contains(other)
                    || otherList[0].Statement.Target.Type is not TypeConstraint.Integer
                    || Lockstep(other, otherList) is not ({ } iInit, { } iStep, var iBase, var b, var otherStep)
                    || otherStep != step
                    || Span(method, kInit, iInit) is not { } inits || Span(method, kStep, iStep) is not { } steps
                    || !Quiet(inits, id, other, kBase) || !Quiet(steps, id, other, null))
                {
                    continue;
                }

                // 同基：两者的初值是同一个根加常数（`k = n`、`i = (long)n`）；或者 k 的初值就是刚定下初值的 i 本身（`i = this.f; k = i`）。
                var sameBase = (kBase is null) == (iBase is null) && (kBase is null || AccessPathFacts.SameValue(Root(kBase), Root(iBase!)));
                var fromCounter = kBase is SemanticExpression.Local { Id: var kb } && kb == other && ReferenceEquals(inits.Later, kInit);
                // 不同的基，但都是全方法只有一个值的局部 / 形参：差 kBase − iBase 处处不变（`k = at`、`i = 0`：k = i + at）。
                var stableBases = !sameBase && !fromCounter && (kBase is not null || iBase is not null)
                    && (kBase is null || IsStableLeaf(kBase)) && (iBase is null || IsStableLeaf(iBase));
                if (!sameBase && !fromCounter && !stableBases)
                {
                    continue;
                }

                if (fromCounter)
                {
                    b = 0;
                }

                var counter = (SemanticExpression.Local)iInit.Statement.Target;
                SemanticExpression merged = counter;
                if (stableBases)
                {
                    if (kBase is not null)
                    {
                        merged = new SemanticExpression.Binary("+", merged, kBase, counter.Type, counter.Evidence);
                    }

                    if (iBase is not null)
                    {
                        merged = new SemanticExpression.Binary("-", merged, iBase, counter.Type, counter.Evidence);
                    }
                }

                replacements[id] = Shifted(merged, a - b);
                break;
            }
        }

        if (replacements.Count == 0)
        {
            return method;
        }

        // 换进去的 `i + d` 外面解析器又拼了常数（`k + c`）：自底向上改写时就地并成 `i + (d + c)`。按引用认换进去的那几颗，
        // 光秃的计数器不算（`i + 1` 本来就是规整的，原有的同一局部也可能共用这颗对象）。
        var produced = new HashSet<SemanticExpression>(
            replacements.Values.Where(value => value is not SemanticExpression.Local), ReferenceEqualityComparer.Instance);
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements
                .Where(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    || !replacements.ContainsKey(target.Id))
                .Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is SemanticExpression.Local local && replacements.TryGetValue(local.Id, out var counter))
                    {
                        return counter;
                    }

                    if (expression is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } binary
                        && produced.Contains(left) && AccessPathFacts.TryInteger(right, out var shift))
                    {
                        var folded = Shifted(left, binary.Operator == "+" ? shift : -shift);
                        if (folded is not SemanticExpression.Local)
                        {
                            produced.Add(folded);
                        }

                        return folded;
                    }

                    return expression;
                }))]
        });
        return AccessPathFolding.WithBlocks(method, blocks);

        bool IsStableLeaf(SemanticExpression expression) =>
            expression is SemanticExpression.Local or SemanticExpression.Parameter && facts.IsStable(expression);

        (Definition? Init, Definition? Step, SemanticExpression? Base, long Start, long Increment)? Lockstep(int id, List<Definition> list)
        {
            Definition? init = null, step = null;
            SemanticExpression? basis = null;
            long start = 0, by = 0;
            foreach (var definition in list)
            {
                if (Advance(id, definition) is { } increment)
                {
                    step = definition;
                    by = increment;
                    continue;
                }

                switch (definition.Statement.Value)
                {
                    case SemanticExpression.Constant constant when AccessPathFacts.TryInteger(constant, out var value):
                        init = definition;
                        start = value;
                        break;
                    // 初值是某个局部 / 形参（加减常数）：`index = num`。
                    case SemanticExpression.Local or SemanticExpression.Parameter when definition.Statement.Value is not SemanticExpression.Local { Id: var self } || self != id:
                        init = definition;
                        basis = definition.Statement.Value;
                        break;
                    case SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local or SemanticExpression.Parameter, Right: var shift } offset
                        when AccessPathFacts.TryInteger(shift, out var amount)
                            && (offset.Left is not SemanticExpression.Local { Id: var own } || own != id):
                        init = definition;
                        basis = offset.Left;
                        start = offset.Operator == "+" ? amount : -amount;
                        break;
                    // 别的不引用自己的初值（`i = c ? 2 : 1`）：没有可比的基，只够「k 的初值就是 i」那一种配对用。
                    case var other when !SemanticExpressionWalk.All(other).Any(item => item is SemanticExpression.Local { Id: var mentioned } && mentioned == id):
                        init = definition;
                        basis = other;
                        break;
                }
            }

            return init is not null && step is not null && by != 0 ? (init, step, basis, start, by) : null;
        }

        // 前进：值是 self ± 常数，或经写一次的临时归回 self + c（`t = i + 1; …; i = t + 2`，clang 拆开的 i += 3）——
        // 每个临时到这次前进在同一条直线链上，其间没改写 self（临时读到的就是这次前进之前的 self）。
        long? Advance(int self, Definition step)
        {
            var value = step.Statement.Value;
            long by = 0;
            for (var depth = 0; depth < 8; depth++)
            {
                SemanticExpression.Local operand;
                switch (value)
                {
                    case SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local left, Right: var right }
                        when AccessPathFacts.TryInteger(right, out var increment):
                        operand = left;
                        by += increment;
                        break;
                    case SemanticExpression.Binary { Operator: "+", Left: var left, Right: SemanticExpression.Local right }
                        when AccessPathFacts.TryInteger(left, out var increment):
                        operand = right;
                        by += increment;
                        break;
                    case SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local left, Right: var right }
                        when AccessPathFacts.TryInteger(right, out var decrement):
                        operand = left;
                        by -= decrement;
                        break;
                    // 临时只是拷贝（`t = i`）。最外层的 `i = j` 是初值，不是前进。
                    case SemanticExpression.Local copied when depth > 0:
                        operand = copied;
                        break;
                    default:
                        return null;
                }

                if (operand.Id == self)
                {
                    return by;
                }

                if (!definitions.TryGetValue(operand.Id, out var temporaries) || temporaries.Count != 1 || byRef.Contains(operand.Id)
                    || Span(method, temporaries[0], step) is not { } span || !ReferenceEquals(span.Later, step)
                    || span.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } }
                        && assigned == self))
                {
                    return null;
                }

                value = temporaries[0].Statement.Value;
            }

            return null;
        }

        // 写一次、定义就是另一个局部 / 形参（或它的符号扩展，数值不变）的，顺着找到根
        // （线性化会把 `n = count` 展开成 count，计数器的初值却写的是 n；`x21 = (long)x0` 与 x0 是同一个数）。
        SemanticExpression Root(SemanticExpression expression)
        {
            for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local
                && facts.TryPureDefinition(local.Id, out var definition); depth++)
            {
                while (definition is SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" } widen)
                {
                    definition = widen.Operand;
                }

                if (definition is not (SemanticExpression.Local or SemanticExpression.Parameter))
                {
                    break;
                }

                expression = definition;
            }

            return expression;
        }

        // 两句之间（不含两端）没有读写 k / i、没有改写初值的基。在 try 里的话，这些语句与后一句还都不能抛：
        // 处理块看到的不能是只走了一半的那一对。
        static bool Quiet(PairSpan span, int k, int i, SemanticExpression? basis)
        {
            foreach (var statement in span.Statements)
            {
                if (SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local local && (local.Id == k || local.Id == i))
                    // 基只是不能在两句之间被改写（读它无妨）。
                    || (basis is SemanticExpression.Local { Id: var based }
                        && statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == based)
                    || (span.Guarded && !Throwless(statement)))
                {
                    return false;
                }
            }

            return !span.Guarded || Throwless(span.Later.Statement);
        }

        static bool Throwless(SemanticStatement statement) => statement switch
        {
            SemanticStatement.Branch => true,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => AccessPathFacts.IsLoosePure(value),
            _ => false
        };
    }

    /// <summary><c>x + delta</c>：x 末尾本来就加减常数的并进去（<c>(i + 2) − 2</c> 是 i），负数写成减法。</summary>
    private static SemanticExpression Shifted(SemanticExpression expression, long delta)
    {
        var inner = expression;
        var total = delta;
        if (expression is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } binary
            && AccessPathFacts.TryInteger(right, out var constant))
        {
            inner = left;
            total = unchecked(delta + (binary.Operator == "+" ? constant : -constant));
        }
        else if (delta == 0)
        {
            return expression;
        }

        return total switch
        {
            0 => inner,
            > 0 => new SemanticExpression.Binary("+", inner, Constant(total, inner.Type, inner.Evidence), inner.Type, inner.Evidence),
            _ => new SemanticExpression.Binary("-", inner, Constant(-total, inner.Type, inner.Evidence), inner.Type, inner.Evidence)
        };
    }

    /// <summary>一对语句之间（不含两端）的语句、执行在后的那句，以及途经的块有没有异常出边。</summary>
    private sealed record PairSpan(List<SemanticStatement> Statements, Definition Later, bool Guarded);

    /// <summary>
    /// 两句执行了一句就必然接着执行另一句：同一块里一先一后，或在一条直线链上——前一块以无条件 goto 结尾，
    /// 落到只有它这一个前驱的后一块（循环前置块拆成「k = 1; goto B」与「B: i = 0; …」那种）。不是这样就是 null。
    /// 有间接跳转的方法前驱数不可信，只认同一块。
    /// </summary>
    private static PairSpan? Span(SemanticMethod method, Definition one, Definition two)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var opaque = method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch));
        var predecessors = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            int[] targets = block.Statements.LastOrDefault() switch
            {
                SemanticStatement.Branch branch => [branch.TargetBlock],
                SemanticStatement.ConditionalBranch conditional => [conditional.TrueBlock, conditional.FalseBlock],
                _ => []
            };
            foreach (var target in targets.Concat(block.ExceptionSuccessors).Distinct())
            {
                predecessors[target] = predecessors.GetValueOrDefault(target) + 1;
            }
        }

        return Walk(one, two) ?? Walk(two, one);

        PairSpan? Walk(Definition from, Definition to)
        {
            var statements = new List<SemanticStatement>();
            var block = blocks[from.Block];
            var guarded = !block.ExceptionSuccessors.IsEmpty;
            var index = from.Index + 1;
            for (var hops = 0; hops <= 8; hops++)
            {
                if (block.Id == to.Block && index <= to.Index)
                {
                    statements.AddRange(block.Statements.Skip(index).Take(to.Index - index));
                    return new PairSpan(statements, to, guarded);
                }

                statements.AddRange(block.Statements.Skip(index));
                if (opaque || block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next }
                    || next == from.Block || next == method.EntryBlockId || predecessors.GetValueOrDefault(next) != 1
                    || !blocks.TryGetValue(next, out var following))
                {
                    return null;
                }

                block = following;
                guarded |= !block.ExceptionSuccessors.IsEmpty;
                index = 0;
            }

            return null;
        }
    }

    private Occurrence TraceEscape(Occurrence occurrence)
    {
        if (Tracing)
        {
            Console.Error.WriteLine($"[cursor] {_method.Method}\tescape {occurrence.Local}\t{SemanticDump.Statement(occurrence.Statement)}");
        }

        return occurrence;
    }

    private void Trace(string what, IEnumerable<int> ids)
    {
        if (Tracing)
        {
            Console.Error.WriteLine($"[cursor] {_method.Method}\t{what}\t{string.Join(",", ids.Order())}");
        }
    }

    private static long Gcd(long left, long right) => right == 0 ? left : Gcd(right, left % right);

    private static long Mod(long value, long modulus)
    {
        var remainder = value % modulus;
        return remainder < 0 ? remainder + modulus : remainder;
    }

    private static SemanticExpression.Constant Constant(long value, TypeConstraint type, EvidenceSet evidence) =>
        new(type is TypeConstraint.Integer { Width: <= 32 } && value is >= int.MinValue and <= int.MaxValue ? (object)(int)value : value, type, evidence);

    private static TypeConstraint Int32(EvidenceSet evidence) => new TypeConstraint.Integer(32, Signedness.Signed, evidence);

    private static TypeConstraint Int64(EvidenceSet evidence) => new TypeConstraint.Integer(64, Signedness.Signed, evidence);
}
