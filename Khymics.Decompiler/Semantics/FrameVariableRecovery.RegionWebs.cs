using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public static partial class FrameVariableRecovery
{
    /// <summary>
    /// 帧上一段区间里的一次访问：语句位置、读到的字节、写到的字节（<c>Kills</c> 表示这几个字节确实整段被写，宽度靠得住），
    /// 以及搬家时改哪里：<c>Container</c> 是写语句 / 读节点 / 调用节点，<c>Operand</c> 是要挪的那个操作数（<see cref="Displacement"/> 表示改位移常数）。
    /// 按地址交给调用的那一段既读又写；读不到写也无妨（可能是 out）。
    /// </summary>
    private sealed record RegionAccess(
        int Block,
        int Index,
        long Start,
        long End,
        bool Reads,
        bool Writes,
        bool Kills,
        bool SoftRead,
        object Container,
        int Operand,
        bool PointerLoad = false,
        ImmutableArray<(long Start, long End)> Occupied = default);

    /// <summary>一趟扫描收下的区间访问，以及没法当访问记的帧地址出现（地址交给了不认识的东西、调用拿走的那段体积说不清）。</summary>
    private sealed class RegionScan
    {
        public IInstanceFieldLookup? Lookup { get; init; }

        public Model.TypeKey? Context { get; init; }

        public List<RegionAccess> Accesses { get; } = [];

        /// <summary>已经记成访问的读节点。</summary>
        public HashSet<SemanticExpression> Loads { get; } = new(ReferenceEqualityComparer.Instance);

        public List<long> Loose { get; } = [];

        /// <summary>
        /// 存进帧格的帧地址（foreach / try-finally 的 [&amp;] 捕获记录、指针溢出格）：格、它装的地址、出处。
        /// 那一格的每一次读都是解析器认回这个地址的指针读时，地址经它去到的每一处都按访问记着了，不算说不清。
        /// </summary>
        public List<(long Cell, long Pointee, string Site)> Captures { get; } = [];

        public List<string> LooseSites { get; } = [];

        /// <summary>单一定义表：判断从帧地址上减掉的量是不是非负用。</summary>
        public IReadOnlyDictionary<int, SemanticExpression>? Definitions { get; init; }

        /// <summary>
        /// <c>帧地址 - 非负的变量</c>（alloca：<c>sp' = sp - ((size + 15) &amp; ~15)</c>）里那个帧地址的位移：结果在它下面。
        /// 它不高于段上每一处访问时，这种地址指不进任何一格，不算「说不清指到哪」。
        /// </summary>
        public List<long> Below { get; } = [];

        /// <summary>接住帧地址却解不出的局部（各处赋的不是同一个帧地址，如汇合处的 φ）：局部 → 它可能指的那些位移。</summary>
        public Dictionary<int, HashSet<long>> DynamicAliases { get; } = [];

        public bool Dynamic { get; set; }
    }

    /// <summary>
    /// 栈着色：生命期不相交的几颗结构体临时量共用同一段栈（GlbBuilder.Build 的 @-224 先后装过 Int32 / Matrix4x4 / AccessorDef / GltfMeshDef；
    /// FontGradient.ModifyMesh 的 @352 先是内联 <c>List&lt;UIVertex&gt;.Add(vertex)</c> 的按值实参，后又借给一颗 Vector4）。
    /// <see cref="BuildSlots"/> 遇到同起点、同强度、不同类型整组放弃，这一段的读写全留成裸访存；<see cref="SplitSpillWebs"/> 只拆单值标量的溢出格。
    /// 这里按字节到达定义把一段上的访问连成网：一次读连上每条路上最后写到它各字节的那些写。网与网互不相干，除第一张网外，
    /// 每张网整体搬到帧底下一段没人用的位移（只改这张网里访问的地址操作数），之后再从头恢复一遍，各段各自定型。
    /// 宁可少拆不可拆错：读按可能的最宽算，写只有宽度靠得住时才算盖掉那几个字节（盖不掉就继续往上连）。
    /// 只拆这样的段：段里的帧地址只当读写的地址、memcpy 的两端、或交给调用（拿走多少由同起点的候选体积给出）；
    /// 没有加变量偏移的帧地址、没有间接跳转；每次读（调用拿走的那段除外）在每条路上都读得到写，不读入口带进来的值。
    /// </summary>
    private static (SemanticMethod Method, int Split)? SplitRegionWebs(
        SemanticMethod method,
        FrameAddressResolver resolver,
        List<Candidate> candidates,
        IInstanceFieldLookup lookup,
        JumpTableRegistry? jumpTables,
        bool everySegment = false,
        IReadOnlyCollection<long>? only = null,
        bool deadOnly = false)
    {
        var targets = (only
                ?? (everySegment
                    ? candidates.Select(candidate => candidate.Start)
                    : AbandonedSlots(candidates, lookup)
                        .Where(item => item.Strong.Exists(candidate => !IsSpillKey(candidate.Type, lookup))
                            // 纯标量冲突槽若被另一候选在区间内重叠（如 4B float @-400 与 @-396 共用后半格的 8B List @-400），
                            // SplitSpillWebs 按单格宽度拒绝拆分，必须交给按字节到达定义的 SplitRegionWebs 处理。
                            || (item.Strong.Max(candidate => candidate.Size) is var span
                                && candidates.Exists(other => other.Start != item.Start
                                    && other.Start < item.Start + span
                                    && item.Start < other.Start + other.Size)))
                        .Select(item => item.Start)))
            .Distinct()
            .OrderBy(start => start)
            .ToList();
        if (targets.Count == 0 || HasUnresolvedIndirectBranch(method, jumpTables))
        {
            return null;
        }

        var extents = candidates
            .GroupBy(candidate => candidate.Start)
            .ToDictionary(group => group.Key, group => group.Max(candidate => candidate.Size));
        var scan = new RegionScan { Lookup = lookup, Context = method.Method.DeclaringType, Definitions = SemanticDefinitions.Collect(method) };
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && resolver.TryOffset(value, out var aliased)
                && (!resolver.TryOffset(target, out var alias) || alias != aliased))
            {
                if (!scan.DynamicAliases.TryGetValue(target.Id, out var offsets))
                {
                    scan.DynamicAliases[target.Id] = offsets = [];
                }

                offsets.Add(aliased);
            }
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                ScanRegionStatement(block.Statements[index], block.Id, index, resolver, extents, scan);
                // 解得出的地址操作数被整个当成一个位移用掉了；它里面若有一次帧上的读（读一格装着帧地址的格：`ldr x8, [sp, #80]; str x0, [x8]`），
                // 那次读照样是对那一格的读。不记的话那一格上的写就没有读连着：分网时被当成死写删掉，或者网搬走了、读还留在原地。
                foreach (var node in SemanticExpressionWalk.All(block.Statements[index]))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load && !scan.Loads.Contains(load))
                    {
                        ScanRegionLoad(load, block.Id, index, resolver, scan);
                    }
                }
            }
        }

        // 存进帧格的帧地址：那一格上的读全是认回这个地址的指针读，地址去到的每一处都按访问记着了；有别的读（宽读整颗搬走、调用拿走、
        // 认不回的读）就说不清它去了哪，照旧算裸地址。16 字节成对读（ldp）若两路均解析回已跟踪的帧地址格，同样不泄漏。
        foreach (var (cell, pointee, site) in scan.Captures)
        {
            if (scan.Accesses.Any(access => access.Reads && access.Start < cell + 8 && cell < access.End
                && !(access.PointerLoad
                    && (access.Start == cell
                        || access.Container is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: 0 or 16 } pairLoad
                            && access.Start + 8 == cell
                            && resolver.TryAddressCellLane(pairLoad, 8, out _)))))
            {
                scan.Loose.Add(pointee);
                if (TraceFrame)
                {
                    scan.LooseSites.Add(site);
                }
            }
        }

        if (TraceFrame)
        {
            Console.Error.WriteLine($"[frame] {method.Method} 帧段候选 {string.Join(",", targets)} dynamic={scan.Dynamic} accesses={scan.Accesses.Count} loose={string.Join(",", scan.Loose.Distinct())} {string.Join(" ; ", scan.LooseSites.Take(6))}");
        }

        // alloca 的起点要在段上所有访问、所有候选之下：不然减出来的地址可能落进某一格。
        if (scan.Below.Count > 0
            && scan.Accesses.Count > 0
            && scan.Below.Max() > Math.Min(scan.Accesses.Min(access => access.Start), candidates.Min(candidate => candidate.Start)))
        {
            scan.Dynamic = true;
        }

        if (scan.Dynamic || scan.Accesses.Count == 0)
        {
            return null;
        }

        // 都搬的时候也放过纯标量的格：没有宽读写碰它、没有结构体候选、也不属于调用栈着色冲突格或区间重叠的冲突标量格，那是溢出格，归 SplitSpillWebs（地址交出去的格子它不拆）。
        if (everySegment)
        {
            var coloredSlots = ColoredSlots(candidates, lookup).ToHashSet();
            var overlappingAbandoned = AbandonedSlots(candidates, lookup)
                .Where(item => item.Strong.Max(candidate => candidate.Size) is var span
                    && candidates.Exists(other => other.Start != item.Start
                        && other.Start < item.Start + span
                        && item.Start < other.Start + other.Size))
                .Select(item => item.Start)
                .ToHashSet();
            targets = targets
                .Where(start => coloredSlots.Contains(start)
                    || overlappingAbandoned.Contains(start)
                    || candidates.Exists(candidate => candidate.Start == start && !IsSpillKey(candidate.Type, lookup))
                    || scan.Accesses.Exists(access => access.Start <= start && start < access.End && access.End - access.Start >= 16))
                .ToList();
        }

        // 搬去的位移在所有已用位移之下，按 16 对齐，一段一段往下排。
        var floor = Math.Min(scan.Accesses.Min(access => access.Start), candidates.Min(candidate => candidate.Start));
        floor = (long)Math.Floor(floor / 16.0) * 16 - 64;
        var edits = new Dictionary<object, Dictionary<int, long>>(ReferenceEqualityComparer.Instance);
        var deadStores = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var laneDrops = new Dictionary<SemanticStatement.StoreIntrinsic, HashSet<int>>(ReferenceEqualityComparer.Instance);
        var occurrences = ContainerOccurrences(method, scan);
        var claimed = new List<(long Start, long End)>();
        var split = 0;
        foreach (var target in targets)
        {
            if (claimed.Exists(range => range.Start <= target && target < range.End)
                || Region(target, extents[target], scan, candidates) is not { } region
                || claimed.Exists(range => range.Start < region.End && region.Start < range.End))
            {
                continue;
            }

            claimed.Add(region);
            if (scan.Loose.Exists(address => address < region.End
                && (address >= region.Start || !extents.TryGetValue(address, out var extent) || address + extent > region.Start)))
            {
                continue;
            }

            var own = scan.Accesses.Where(access => access.Start < region.End && region.Start < access.End).ToList();
            var used = new Dictionary<RegionAccess, List<(long Start, long End)>>(ReferenceEqualityComparer.Instance);
            var found = RegionWebs(method, own, jumpTables, used);
            if (TraceFrame)
            {
                Console.Error.WriteLine($"[frame] 帧段 [{region.Start},{region.End}) 访问 {own.Count} 网 {(found is null ? "放弃" : found.Count.ToString())}");
            }

            if (found is not { } webs || webs.Count < (deadOnly ? 1 : 2))
            {
                continue;
            }

            // 要改的那几处（写语句 / 读节点 / 调用节点）在方法里各只出现一次，同一处的同一个操作数也只归一张网：否则说不清该往哪搬，不拆。
            var stride = (region.End - region.Start + 15) / 16 * 16 + 64;
            var moved = new Dictionary<object, Dictionary<int, long>>(ReferenceEqualityComparer.Instance);
            var clean = webs.SelectMany(web => web).All(access => occurrences.GetValueOrDefault(access.Container) == 1 && !edits.ContainsKey(access.Container));
            var bottom = floor;
            // 只有写、没有任何读的网（交给调用的那段也算读）：这一段里每个帧地址都认得出，没有读连得上它们，这些写是死的——
            // 读它们的宽读早被前面的趟换成了写进去的值。GlbBuilder.Build 的 @-224 有 47 张这样的网，搬开只是多出一段段没人读的裸写；
            // 写语句直接删掉，不搬。调用写进这段（sret、按地址交出）的不算死写；写进去的值里带着调用的也留着，删了那次调用就没了。
            // 只写零的死网（`stp xzr, xzr` 清一颗结构体）不删：零不带类型、改不出错码，却是「整颗定义」的证据——
            // `new T { a = …, b = … }` 先清零再逐字段写，清零那次的字节随后都被盖掉或没人读，删了它这一段就只剩逐字段的窄写，
            // 一次跨两颗字段的宽读（`ldr x1, [sp]` 读 id、score 交给 Add）把它们拆成的两颗标量槽都挡在提升之外（TournamentManager.SyncPlayers）。
            // 提升成局部之后真没人读的清零由后面的死赋值删掉。
            // 同理，死网里写的是一颗活网也在写的值的一部分（`stp x2, x30, [sp, #8]` 把 p2.name 和返回地址并成一次写，
            // p2 的前 8 字节另一句写、被 CompareTo 读）：那是同一颗值的逐片拷贝，删掉一片它就不再是整颗 `t = p2`。
            // 只删写的是别的值的那种（栈着色：UniTask.WhenAll 里 RentArray 搬走之后同一段装 UniTask）。
            // 这两条豁免只管定型之前那一遍（deadOnly）：拆网时死网照旧删（留在原处的是第一张活网，GlbBuilder.Build 的几十张死网搬开只多出裸写）。
            var deadWebs = webs.Where(web => web.All(access => !access.Reads && access.Container is SemanticStatement.StoreIntrinsic store && !CarriesCall(store))
                && !(deadOnly && web.All(access => access.Container is SemanticStatement.StoreIntrinsic store
                        && TryStoreAccess(store, resolver, out _, out var stored)
                        && stored.All(IsZeroPlaceholder))
                    // 只有清零的正是某张活网（有读）读写的那几个字节时才是那颗值的整颗定义；和活网不相交的清零（栈着色后这段另作他用）
                    // 留着只会把后来装进这段的东西（落地点存下的异常对象）并进那颗值（TerrainGLBExporter.ExportTerrainGlb）。
                    && webs.Exists(other => other != web
                        && other.Exists(item => item.Reads)
                        && other.Exists(item => web.Exists(zero => item.Start < zero.End && zero.Start < item.End))))
                && !(deadOnly && web.Exists(access => access.Container is SemanticStatement.StoreIntrinsic store
                    && StoredRoots(store, resolver).Any(root => webs.Where(other => other != web && other.Exists(item => item.Reads))
                        .SelectMany(other => other)
                        .Any(other => other.Writes
                            && other.Container is SemanticStatement.StoreIntrinsic otherStore
                            && StoredRoots(otherStore, resolver).Contains(root)))))).ToList();
            var drops = DeadLanes(webs.Where(web => !deadWebs.Contains(web)), used, occurrences, resolver);
            var moving = deadOnly ? [] : webs.Where(web => !deadWebs.Contains(web)).Skip(1).ToList();
            foreach (var web in moving)
            {
                bottom -= stride;
                var delta = bottom - region.Start;
                foreach (var access in web)
                {
                    if (!moved.TryGetValue(access.Container, out var operands))
                    {
                        moved[access.Container] = operands = [];
                    }

                    clean &= !operands.TryGetValue(access.Operand, out var existing) || existing == delta;
                    operands[access.Operand] = delta;
                }
            }

            clean &= !webs.Where(web => !moving.Contains(web)).SelectMany(web => web)
                .Any(access => moved.TryGetValue(access.Container, out var operands) && operands.ContainsKey(access.Operand));
            clean &= !deadWebs.SelectMany(web => web).Any(access => moved.ContainsKey(access.Container));
            if (TraceFrame && webs.Count > 1)
            {
                foreach (var web in webs)
                {
                    Console.Error.WriteLine(
                        $"[frame]   网 {(deadWebs.Contains(web) ? "死" : moving.Contains(web) ? "搬" : "留")}："
                        + string.Join(" ; ", web.Select(access => $"{(access.Reads ? "读" : "")}{(access.Writes ? "写" : "")}[{access.Start},{access.End}) ×{occurrences.GetValueOrDefault(access.Container)} {Short(access.Container switch { SemanticStatement statement => SemanticDump.Statement(statement), SemanticExpression expression => SemanticDump.Expression(expression), _ => "?" })}")));
                }

                if (!clean)
                {
                    Console.Error.WriteLine("[frame]   不拆：同一处出现不止一次 / 同一操作数归了两张网");
                }
            }

            if (!clean)
            {
                continue;
            }

            floor = bottom;
            foreach (var (container, operands) in moved)
            {
                edits[container] = operands;
            }

            foreach (var access in deadWebs.SelectMany(web => web))
            {
                deadStores.Add(access.Container);
            }

            foreach (var (store, lanes) in drops)
            {
                laneDrops[store] = lanes;
                if (TraceFrame || TraceDeadLanes)
                {
                    Console.Error.WriteLine($"[{(TraceFrame ? "frame" : "deadlanes")}]   {method.Method} 多路写删掉没人读的第 {string.Join(",", lanes.Order())} 路{(deadOnly ? "（定型前）" : "")}：{Short(SemanticDump.Statement(store))}");
                }
            }

            if (moved.Count == 0 && deadWebs.Count == 0 && drops.Count == 0)
            {
                continue;
            }

            split += moved.Count + deadWebs.Count + drops.Count;
            if (TraceFrame)
            {
                Console.Error.WriteLine(
                    $"[frame] {method.Method} 帧段 [{region.Start},{region.End}) 按到达定义拆成 {webs.Count} 张网：{string.Join(" | ", webs.Select(web => $"读{web.Count(access => access.Reads)}写{web.Count(access => access.Writes)}"))}");
            }
        }

        if (split == 0)
        {
            return null;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (deadStores.Contains(statement))
                {
                    continue;
                }

                // 先按搬家挪位移，再把留下的几路各写一次（挪过的位移跟着每一路走）。
                var relocated = Relocate(statement, edits);
                if (statement is SemanticStatement.StoreIntrinsic dropping
                    && laneDrops.TryGetValue(dropping, out var lanes)
                    && relocated is SemanticStatement.StoreIntrinsic relocatedStore)
                {
                    statements.AddRange(RemainingLanes(relocatedStore, lanes));
                }
                else
                {
                    statements.Add(relocated);
                }
            }

            result.AddBlock(block with { Statements = statements.ToImmutable() });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return (result, split);
    }

    /// <summary>一次帧写写进去的各个值的根：字段 / lane 投影剥到底的形参或局部（<c>p2.name</c> 的根是 p2）。常数、调用结果等不给根。</summary>
    private static IEnumerable<(bool Parameter, int Id)> StoredRoots(SemanticStatement.StoreIntrinsic store, FrameAddressResolver resolver)
    {
        if (!TryStoreAccess(store, resolver, out _, out var values))
        {
            yield break;
        }

        foreach (var value in values)
        {
            if (StoredRoot(value) is { } root)
            {
                yield return root;
            }
        }
    }

    private static (bool Parameter, int Id)? StoredRoot(SemanticExpression value)
    {
        var root = value;
        while (root is SemanticExpression.Field { IsStatic: false, Receiver: not null }
               or SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments.Length: > 0 })
        {
            root = root is SemanticExpression.Field { Receiver: { } receiver }
                ? receiver
                : ((SemanticExpression.RuntimeIntrinsic)root).Arguments[0];
        }

        return root switch
        {
            SemanticExpression.Parameter parameter => (true, parameter.Index),
            SemanticExpression.Local local => (false, local.Id),
            _ => null
        };
    }

    private static bool CarriesCall(SemanticStatement.StoreIntrinsic store) =>
        SemanticExpressionWalk.All(store).Any(IsCallNode);

    private static bool IsCallNode(SemanticExpression node) =>
        node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.Await
            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] };

    /// <summary>
    /// 活网里一次多路写（成对写 <c>stp</c>、整组 lane 写）有几路的字节没有任何读连得上：那几路是死写，删掉，只留有人读的几路各写一次。
    /// il2cpp 的 try/finally 辅助对象（vm-utils/Finally.h 的 <c>FinallyHelper { m_Exception; m_FinallyBlock }</c>）用一次 <c>stp xzr, x20</c> 初始化：
    /// 异常指针清零、lambda 捕获 <c>&amp;enumerator</c>；Dispose 内联成空之后捕获的那一路没人读。整条写留着，那个帧地址就算逃逸了，
    /// 它所在的那段栈（先前装过 get_Item 的 JsonPosition 临时量，栈着色）又被收成那颗值的字段写：Newtonsoft <c>JsonPosition.BuildPath</c>
    /// 写成 <c>position.PropertyName = (string)((object)enumerator._list)</c>，foreach 认不出。
    /// 不删的：写零的路（清零是整颗定义的证据，同 deadOnly 对死网的豁免）、值里带调用的、值的根另有一路也在写的（同一颗值的逐片拷贝，
    /// 删一片它就不再是整颗拷贝）；值类型的值不按路切（首路常挂着整颗值的类型）。
    /// </summary>
    private static Dictionary<SemanticStatement.StoreIntrinsic, HashSet<int>> DeadLanes(
        IEnumerable<List<RegionAccess>> liveWebs,
        Dictionary<RegionAccess, List<(long Start, long End)>> used,
        Dictionary<object, int> occurrences,
        FrameAddressResolver resolver)
    {
        var writes = liveWebs.SelectMany(web => web).Where(access => access.Writes).ToList();
        var lanes = writes
            .Select(access => (access, store: access.Container as SemanticStatement.StoreIntrinsic))
            .Where(item => item.store is { Name: "store.compound", AccessWidth: > 0 }
                && item.access.Kills
                && item.access.End - item.access.Start == item.store.AccessWidth
                && occurrences.GetValueOrDefault(item.store) == 1)
            .Select(item => (item.access, item.store!, parts: StoreLaneParts(item.store!)))
            .Where(item => item.parts is { Values.Length: >= 2 })
            .ToList();
        var roots = writes
            .Select(access => access.Container)
            .OfType<SemanticStatement.StoreIntrinsic>()
            .Distinct(ReferenceEqualityComparer.Instance)
            .Cast<SemanticStatement.StoreIntrinsic>()
            .SelectMany(store => StoredRoots(store, resolver))
            .CountBy(root => root)
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        var drops = new Dictionary<SemanticStatement.StoreIntrinsic, HashSet<int>>(ReferenceEqualityComparer.Instance);
        foreach (var (access, store, parts) in lanes)
        {
            var (values, _, _, width) = parts!.Value;
            if (values.Any(value => value.Type is TypeConstraint.ManagedValue))
            {
                continue;
            }

            var reached = used.GetValueOrDefault(access) ?? [];
            var dead = Enumerable.Range(0, values.Length)
                .Where(lane => access.Start + lane * width is var start
                    && !reached.Exists(range => range.Start < start + width && start < range.End)
                    && !IsZeroPlaceholder(values[lane])
                    && !SemanticExpressionWalk.All(values[lane]).Any(IsCallNode)
                    && !(StoredRoot(values[lane]) is { } root && roots.GetValueOrDefault(root) > 1))
                .ToHashSet();
            if (dead.Count > 0 && dead.Count < values.Length)
            {
                drops[store] = dead;
            }
        }

        return drops;
    }

    /// <summary>
    /// 候选全是标量的格子上，另有一次单值、非零、比候选宽的写：这一格上不止这颗标量。给出这些格的起点。
    /// 宽清零不算（一次 <c>str xzr</c> 盖住相邻几颗标量是常事，改写时逐颗清）。
    /// </summary>
    private static List<long> WiderStoredScalars(SemanticMethod method, FrameAddressResolver resolver, List<Candidate> candidates, IInstanceFieldLookup lookup)
    {
        var sizes = candidates
            .GroupBy(candidate => candidate.Start)
            .Where(group => group.All(candidate => IsSpillKey(candidate.Type, lookup)))
            .ToDictionary(group => group.Key, group => group.Max(candidate => candidate.Size));
        var shared = new HashSet<long>();
        if (sizes.Count == 0)
        {
            return [];
        }

        foreach (var store in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
        {
            if (store.Name == "store.unknown"
                && TryStoreAccess(store, resolver, out var offset, out var values)
                && values.Length == 1
                && sizes.TryGetValue(offset, out var size)
                && store.AccessWidth > size
                && !(SemanticConstants.TryInt64(values[0], out var zero) && zero == 0))
            {
                shared.Add(offset);
            }
        }

        return [.. shared.Order()];
    }

    /// <summary>
    /// 同一起点上两次调用各给了一种值类型（sret 的 Enumerator、按值实参的 WheelSyncData），谁也不是谁的前缀或字段：生命期不相交的两颗值共用这段栈。
    /// 证据强度不同时 <see cref="AbandonedSlots"/> 不算它，按强的那颗定型又会把另一颗的写读成它的字段（<c>item._list = (long)brakeTorque</c>）。
    /// </summary>
    private static List<long> ColoredSlots(List<Candidate> candidates, IInstanceFieldLookup lookup)
    {
        var colored = new List<long>();
        foreach (var rawGroup in candidates.GroupBy(candidate => candidate.Start))
        {
            var group = RefineSharedArgumentsWithin(rawGroup.ToList(), lookup);
            var best = group.OrderByDescending(candidate => (int)candidate.Kind).ThenByDescending(candidate => candidate.Size).First();
            if (IsCallEvidence(best)
                && (IsPrimitive(best.Type) || lookup.IsValueType(best.Type) == true)
                && RivalsOf(group, best, lookup).Any(rival => IsCallEvidence(rival) && (IsPrimitive(rival.Type) || lookup.IsValueType(rival.Type) == true)))
            {
                colored.Add(rawGroup.Key);
            }
        }

        return colored;

        static bool IsCallEvidence(Candidate candidate) =>
            (int)candidate.Kind >= (int)EvidenceKind.ByValueArgument
            || candidate.Kind == EvidenceKind.PrimitiveThis;
    }

    /// <summary>有颗值类型候选的区间里落着另一颗切开了它字段的候选（UIVertex 的 @+12 上写了一颗 Vector4，或 12B ValueTuple&lt;int,int,int&gt; 上落着 8B Exception）：这段栈上不止一颗值。</summary>
    private static bool HasCutFields(List<Candidate> candidates, IInstanceFieldLookup lookup, TypeKey? context)
    {
        var paths = new AccessPathResolver(lookup, context);
        foreach (var outer in candidates.Where(candidate => candidate.Size > 8 && paths.IsValueOwner(candidate.Type)))
        {
            foreach (var inner in candidates)
            {
                if (inner.Start < outer.Start + outer.Size
                    && outer.Start < inner.Start + inner.Size
                    && inner.Size < outer.Size
                    && (inner.Start < outer.Start
                        || inner.Start + inner.Size > outer.Start + outer.Size
                        || paths.PiecesInSpan(outer.Type, inner.Start - outer.Start, (int)inner.Size) is null
                        // 一颗结构体落在外层一串小字段上（CombineInstance 开头写了一颗 Matrix4x4）：字节切得开，但那不是外层的字段。
                        || paths.IsValueOwner(inner.Type) && !IsFieldAt(outer, inner, lookup) && !FitsOneValueField(outer, inner, lookup)
                        // 引用落在外层的标量字段上（m_Exception 那一格复用了结构体开头的两个 float）：也不是外层的字段。
                        || lookup.IsValueType(inner.Type) == false
                            && paths.PiecesInSpan(outer.Type, inner.Start - outer.Start, (int)inner.Size) is { } pieces
                            && pieces.Exists(piece => piece.Path[^1].Type is TypeConstraint.Float or TypeConstraint.Integer
                                // 落在引用字段上、却不能是那个字段的类型（FinallyHelper 的 m_Exception 复用了 List<T>.Enumerator 开头的 _list，
                                // trench SoundManager.UpdateMusic：读回来的是要再抛的 Exception）：同样不是外层的字段。
                                || piece.Path[^1].Type is TypeConstraint.ManagedReference { Type: { } fieldType }
                                    && lookup.IsAssignableTo(inner.Type, fieldType, context) == false)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 类型不同、但和外层一个值类型字段正好一样大（<c>uv3 = graphic.color</c>：Color 的隐式转换内联成整颗写进 Vector4 字段）：这是对那个字段的赋值。
    /// </summary>
    private static bool FitsOneValueField(Candidate outer, Candidate inner, IInstanceFieldLookup lookup) =>
        lookup.FindInstanceField(outer.Type, inner.Start - outer.Start) is { Type: TypeConstraint.ManagedValue { Type: var field } }
        && lookup.UnboxedInstanceSize(field) == inner.Size;

    /// <summary>
    /// 浮点写落在一颗值类型候选的引用字段上（<c>str s8, [sp]</c> 借用 Dictionary.Enumerator 的 sret 缓冲来装箱一个 float）：这段栈上不止一颗值。
    /// 这种写落在整块搬运的区间里时不算候选（见 CollectEvidence），候选表里看不出冲突。
    /// </summary>
    private static bool HasFloatOverReference(SemanticMethod method, FrameAddressResolver resolver, List<Candidate> candidates, IInstanceFieldLookup lookup)
    {
        var outers = candidates.Where(candidate => candidate.Size > 16).ToList();
        if (outers.Count == 0)
        {
            return false;
        }

        foreach (var store in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
        {
            if (TryStoreAccess(store, resolver, out var offset, out var values)
                && values.Any(value => value.Type is TypeConstraint.Float)
                && outers.Exists(outer => offset >= outer.Start
                    && offset < outer.Start + outer.Size
                    && lookup.FindInstanceField(outer.Type, offset - outer.Start) is { Type: TypeConstraint.ManagedReference }))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>改的是位移常数（写 / 读本身的位移）而不是某个实参。</summary>
    private const int Displacement = -1;

    /// <summary>调用的接收者（值类型 this）。</summary>
    private const int Receiver = -2;

    /// <summary>调用的 sret 目的地。</summary>
    private const int StructureReturnOperand = -3;

    /// <summary>操作数在实参表里的位置（按引用找：<see cref="TryMemcpyOperands"/> 交出来的就是这张表里的元素）。</summary>
    private static int OperandIndex(ImmutableArray<SemanticExpression> arguments, SemanticExpression operand)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (ReferenceEquals(arguments[index], operand))
            {
                return index;
            }
        }

        return int.MinValue;
    }

    /// <summary>各个要改的容器（写语句、读节点、调用节点）在方法里出现几次：同一个节点实例出现在两处时，改一处就两处都变了。</summary>
    private static Dictionary<object, int> ContainerOccurrences(SemanticMethod method, RegionScan scan)
    {
        var counts = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
        foreach (var access in scan.Accesses)
        {
            counts[access.Container] = 0;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (counts.ContainsKey(statement))
            {
                counts[statement]++;
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (counts.ContainsKey(node))
                {
                    counts[node]++;
                }
            }
        }

        return counts;
    }

    /// <summary>
    /// 按记下的位置挪地址：写语句改位移常数（没有位移实参的补一个），读节点同样，调用 / memcpy 节点把那个操作数包一层 <c>+ delta</c>。
    /// 先改语句本身，再按先序逐个改里面的节点：外层节点改了不碍里层节点（还是原来那个实例）。
    /// </summary>
    private static SemanticStatement Relocate(SemanticStatement statement, IReadOnlyDictionary<object, Dictionary<int, long>> edits)
    {
        var current = statement;
        if (edits.TryGetValue(statement, out var own) && current is SemanticStatement.StoreIntrinsic store && own.TryGetValue(Displacement, out var moved))
        {
            current = store with { Arguments = Displaced(store.Arguments, moved) };
        }

        foreach (var node in SemanticExpressionWalk.All(statement).ToList())
        {
            if (!edits.TryGetValue(node, out var operands))
            {
                continue;
            }

            var replacement = node switch
            {
                SemanticExpression.RuntimeIntrinsic intrinsic when operands.TryGetValue(Displacement, out var delta) =>
                    intrinsic with { Arguments = intrinsic.Arguments.Length == 2 ? intrinsic.Arguments.SetItem(1, Offset(intrinsic.Arguments[1], delta)) : intrinsic.Arguments.Add(Constant(delta, intrinsic.Evidence)) },
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
                {
                    Arguments = Shifted(intrinsic.Arguments, operands),
                    StructureReturn = operands.TryGetValue(StructureReturnOperand, out var buffer) && intrinsic.StructureReturn is { } result ? Offset(result, buffer) : intrinsic.StructureReturn
                },
                SemanticExpression.Call call => call with
                {
                    Receiver = operands.TryGetValue(Receiver, out var self) && call.Receiver is { } receiver ? Offset(receiver, self) : call.Receiver,
                    Arguments = Shifted(call.Arguments, operands),
                    StructureReturn = operands.TryGetValue(StructureReturnOperand, out var buffer) && call.StructureReturn is { } result ? Offset(result, buffer) : call.StructureReturn
                },
                SemanticExpression.NewObject created => created with { Arguments = Shifted(created.Arguments, operands) },
                _ => node
            };
            current = current is SemanticStatement.Assign assign
                ? assign with { Value = SemanticExpressionRewrite.Expression(assign.Value, item => ReferenceEquals(item, node) ? replacement : item) }
                : SemanticExpressionRewrite.Statement(current, item => ReferenceEquals(item, node) ? replacement : item);
        }

        return current;

        static ImmutableArray<SemanticExpression> Displaced(ImmutableArray<SemanticExpression> arguments, long delta) =>
            SemanticConstants.TryConstantInt64(arguments[^1], out _) && arguments.Length >= 3
                ? arguments.SetItem(arguments.Length - 1, Offset(arguments[^1], delta))
                : arguments.Add(Constant(delta, arguments[^1].Evidence));

        static ImmutableArray<SemanticExpression> Shifted(ImmutableArray<SemanticExpression> arguments, Dictionary<int, long> operands)
        {
            var builder = arguments.ToBuilder();
            foreach (var (position, delta) in operands)
            {
                if (position >= 0 && position < builder.Count)
                {
                    builder[position] = Offset(builder[position], delta);
                }
            }

            return builder.ToImmutable();
        }

        static SemanticExpression Offset(SemanticExpression expression, long delta) =>
            SemanticConstants.TryConstantInt64(expression, out var value)
                ? Constant(value + delta, expression.Evidence)
                : new SemanticExpression.Binary("+", expression, Constant(delta, expression.Evidence), expression.Type, expression.Evidence);

        static SemanticExpression Constant(long value, Khymics.Decompiler.Evidence.EvidenceSet evidence) =>
            new SemanticExpression.Constant(value, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
    }

    /// <summary>恢复之后还留在帧上的访存（读、写、memcpy 的两端）有几处：比较搬与不搬时用。</summary>
    private static int RawFrameAccesses(SemanticMethod method)
    {
        var resolver = new FrameAddressResolver(method);
        if (!resolver.HasFrame)
        {
            return 0;
        }

        var count = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store && TryStoreAccess(store, resolver, out _, out _))
            {
                count++;
            }

            if (TryMemcpyOperands(statement, out var destination, out var source, out _, out _))
            {
                count += (resolver.TryOffset(destination, out _) ? 1 : 0) + (resolver.TryOffset(source, out _) ? 1 : 0);
            }

            count += SemanticExpressionWalk.All(statement).Count(node =>
                node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load && TryLoadAccess(load, resolver, out _, out _));
        }

        return count;
    }

    /// <summary>
    /// 恢复之后没落到位的访存：还留在帧上的，加上落到了值类型局部却对不上它字段的（切开了字段、把引用写进了非引用字段）。
    /// 后者是把一颗值的写读成了另一颗的字段，裸访问里看不出来，但同样说明这段栈上不止一颗值。比较搬与不搬时用。
    /// </summary>
    private static int UnsettledFrameAccesses(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var count = RawFrameAccesses(method);
        var paths = new AccessPathResolver(lookup, method.Method.DeclaringType);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && StoreLaneParts(store) is var (values, address, displacement, width)
                && ValueOwner(address) is { } owner)
            {
                var pieces = paths.PiecesInSpan(owner, displacement, values.Length * width);
                if (pieces is null
                    || values.Any(value => value.Type is TypeConstraint.ManagedReference)
                        && pieces.Exists(piece => piece.Path[^1].Type is not TypeConstraint.ManagedReference)
                    || values.Any(value => value.Type is TypeConstraint.Float)
                        && pieces.Exists(piece => piece.Path[^1].Type is TypeConstraint.ManagedReference))
                {
                    count++;
                }
            }

            foreach (var load in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.RuntimeIntrinsic>())
            {
                if (load is { Name: "load.unknown" or "load.compound", AccessWidth: > 0, Arguments: [var basis, ..] }
                    && ValueOwner(basis) is { } from
                    && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _))
                    && paths.PiecesInSpan(from, load.Arguments.Length == 1 ? 0 : SemanticConstants.TryInt64(load.Arguments[1], out var at) ? at : 0, load.AccessWidth) is null)
                {
                    count++;
                }
            }
        }

        return count;

        TypeKey? ValueOwner(SemanticExpression address) =>
            address is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } && paths.IsValueOwner(type) ? type : null;
    }

    /// <summary>从冲突格的起点出发，把与之重叠的候选和访问都并进来，直到不再变大。太大（超过一页）就不拆。</summary>
    private static (long Start, long End)? Region(long target, long extent, RegionScan scan, List<Candidate> candidates)
    {
        var start = target;
        var end = target + extent;
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (low, high) in scan.Accesses.Select(access => (access.Start, access.End))
                         .Concat(candidates.Select(candidate => (candidate.Start, candidate.Start + candidate.Size))))
            {
                if (low < end && start < high && (low < start || high > end))
                {
                    start = Math.Min(start, low);
                    end = Math.Max(end, high);
                    grew = true;
                }
            }

            if (end - start > 4096)
            {
                return null;
            }
        }

        return (start, end);
    }

    private static void ScanRegionStatement(
        SemanticStatement statement,
        int block,
        int index,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<long, long> extents,
        RegionScan scan)
    {
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic store when TryStoreAccess(store, resolver, out var offset, out var values):
            {
                // 宽度靠得住：指令给了宽度（成对写记的是两路的总宽，`stp q0, q1` 是 32 字节；写的是两片结构体时值的类型说明不了宽度），
                // 或每个值都有定宽的整数 / 浮点类型（xzr 对）。GlbBuilder.Build 的 @-224 拿 stp q 先后写进 AccessorDef / GltfMeshDef，
                // 以前这些写都不算盖掉，后面整颗拷走的读一路连到入口，整段放弃拆网。
                var exact = store.AccessWidth > 0
                    ? store.AccessWidth
                    : values.All(value => value.Type is TypeConstraint.Integer { Width: > 0 } or TypeConstraint.Float { Width: > 0 })
                        ? values.Sum(value => StoredWidth(store, value))
                        : (long?)null;
                var widest = Math.Max(exact ?? 0, values.Sum(value => Math.Max(StoredWidth(store, value), 16)));
                scan.Accesses.Add(new RegionAccess(block, index, offset, offset + (exact ?? widest), Reads: false, Writes: true, Kills: exact is not null, SoftRead: false, store, Displacement));
                var lane = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 8;
                for (var position = 0; position < values.Length; position++)
                {
                    if (lane == 8 && resolver.TryOffset(values[position], out var pointee))
                    {
                        scan.Captures.Add((offset + position * 8, pointee, $"@{pointee} 存进 {offset + position * 8} B{block}#{index}"));
                        continue;
                    }

                    ScanRegionExpression(values[position], block, index, resolver, extents, scan);
                }

                return;
            }

            case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                when resolver.TryOffset(value, out var aliased):
                // 帧地址的别名（`x8 = sp + 88`）：经它的读写解析得出。接住帧地址却解不出的局部（汇合处的 φ）在预扫里记下了可能指的位移，
                // 经它的读写这里解不出，按那些位移记成说不清的取址。
                return;
        }

        if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } dynamicStore
            && (SemanticConstants.TryInt64(dynamicStore.Arguments[^1], out var storeShift) && dynamicStore.Arguments.Length >= 3
                    ? dynamicStore.Arguments[^2]
                    : dynamicStore.Arguments[^1]) is SemanticExpression.Local { Id: var storeBase }
            && scan.DynamicAliases.TryGetValue(storeBase, out var storeBases))
        {
            scan.Loose.AddRange(storeBases.Select(basis => basis + storeShift));
            scan.Loose.AddRange(storeBases);
        }

        if (TryMemcpyOperands(statement, out var destination, out var source, out var size, out _)
            && statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic expressed } => expressed,
                SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic assigned } => assigned,
                _ => null
            } is { } copy)
        {
            if (resolver.TryOffset(destination, out var to))
            {
                scan.Accesses.Add(new RegionAccess(block, index, to, to + size, Reads: false, Writes: true, Kills: true, SoftRead: false, copy, OperandIndex(copy.Arguments, destination)));
            }
            else
            {
                ScanRegionExpression(destination, block, index, resolver, extents, scan);
            }

            if (resolver.TryOffset(source, out var from))
            {
                scan.Accesses.Add(new RegionAccess(block, index, from, from + size, Reads: true, Writes: false, Kills: false, SoftRead: false, copy, OperandIndex(copy.Arguments, source)));
            }
            else
            {
                ScanRegionExpression(source, block, index, resolver, extents, scan);
            }

            return;
        }

        // 赋值的目标局部不是用处：只当地址用的局部在开头先赋 NULL（IL2CPP 栈机临时量），目标解得出帧地址，不能当成一处裸地址。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assignedValue })
        {
            ScanRegionExpression(assignedValue, block, index, resolver, extents, scan);
            return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            ScanRegionExpression(root, block, index, resolver, extents, scan);
        }
    }

    private static void ScanRegionExpression(
        SemanticExpression expression,
        int block,
        int index,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<long, long> extents,
        RegionScan scan)
    {
        if (expression is SemanticExpression.Constant)
        {
            return;
        }

        if (expression is SemanticExpression.Local { Id: var aliasId } && scan.DynamicAliases.TryGetValue(aliasId, out var possible))
        {
            scan.Loose.AddRange(possible);
            return;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local { Id: var dynamicBase }, ..] } dynamicLoad
            && scan.DynamicAliases.TryGetValue(dynamicBase, out var bases))
        {
            var shift = dynamicLoad.Arguments.Length == 2 && SemanticConstants.TryInt64(dynamicLoad.Arguments[1], out var displacement) ? displacement : 0;
            scan.Loose.AddRange(bases.Select(basis => basis + shift));
            scan.Loose.AddRange(bases);
            return;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
            && ScanRegionLoad(load, block, index, resolver, scan))
        {
            foreach (var argument in load.Arguments.Skip(1))
            {
                ScanRegionExpression(argument, block, index, resolver, extents, scan);
            }

            return;
        }

        // 写屏障只记下地址，不读不写内容（帧上根本用不着它）：地址算在前面那次写的网里，跟着搬。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier", Arguments.Length: >= 1 } barrier
            && resolver.TryOffset(barrier.Arguments[0], out var barriered))
        {
            scan.Accesses.Add(new RegionAccess(block, index, barriered, barriered + 8, Reads: false, Writes: true, Kills: false, SoftRead: false, barrier, 0));
            foreach (var argument in barrier.Arguments.Skip(1))
            {
                ScanRegionExpression(argument, block, index, resolver, extents, scan);
            }

            return;
        }

        // 按地址交给调用：接收者（值类型 this）、实参（ref / out / 按值大结构体）读写这一段；sret 只写。
        // 构造调用收成 new 之后（`t = new KeyValuePair<K, V>(key, &帧上那份 V)`）实参照样是这么交的；正在构造的那颗由赋值的目标接着，不在实参里。
        // 以前不认 new：实参里的帧地址算「裸地址」，那一段就整个不分网——同一段栈先借给构造的实参、再借给后面两次调用的实参（UniTask
        // WeakDictionary.ToList 的 [sp+224]）并成一个槽，构造读到的成了后一颗值的局部（静默错码）。
        if (expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] })
        {
            var (receiver, arguments, structureReturn) = expression switch
            {
                SemanticExpression.Call call => (call.Receiver, call.Arguments, call.StructureReturn),
                SemanticExpression.NewObject created => (null, created.Arguments, null),
                SemanticExpression.RuntimeIntrinsic intrinsic => ((SemanticExpression?)null, intrinsic.Arguments, intrinsic.StructureReturn),
                _ => (null, ImmutableArray<SemanticExpression>.Empty, null)
            };
            // 还没解析的调用带着的 v0… 残值也是表达式，里面的帧读一样要记下（搬家时漏改就读到别人的格）。
            if (expression is SemanticExpression.RuntimeIntrinsic { FloatRegisters.IsDefaultOrEmpty: false } withRegisters)
            {
                foreach (var register in withRegisters.FloatRegisters)
                {
                    ScanRegionExpression(register, block, index, resolver, extents, scan);
                }
            }

            foreach (var position in (receiver is null ? [] : new[] { Receiver }).Concat(Enumerable.Range(0, arguments.Length)))
            {
                var operand = position == Receiver ? receiver! : arguments[position];
                if (resolver.TryOffset(operand, out var passed))
                {
                    // 装箱（box(typeof(T), &v)）只读这颗 T，不写：同起点最大的候选可能是复用这段栈的另一颗。
                    if (expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [{ Type: TypeConstraint.ManagedReference { Type: { } boxed } }, ..] } box
                        && position == 1
                        && (IsPrimitive(boxed) ? (long?)PrimitiveSize(boxed) : scan.Lookup?.UnboxedInstanceSize(boxed, scan.Context)) is { } boxedSize and > 0)
                    {
                        var boxedOccupied = !IsPrimitive(boxed)
                            ? OccupiedSpans(scan, boxed, passed, boxedSize)
                            : default;
                        scan.Accesses.Add(new RegionAccess(block, index, passed, passed + boxedSize, Reads: true, Writes: false, Kills: false, SoftRead: false, box, position, Occupied: boxedOccupied));
                        continue;
                    }

                    // libm 的出参（modf(x, &整数部分)）：只写这几个字节，不读，也盖得住之前写在这里的别的值。
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.modf" or "call.modff" } libm)
                    {
                        scan.Accesses.Add(new RegionAccess(block, index, passed, passed + (libm.Name == "call.modf" ? 8 : 4), Reads: false, Writes: true, Kills: true, SoftRead: false, expression, position));
                        continue;
                    }

                    if (extents.TryGetValue(passed, out var extent))
                    {
                        // 按值传的结构体只拿形参那么大：同起点最大的候选可能是复用这段栈的另一颗。多算的几个字节没人写，读就连到了那一颗上。
                        // 这段是专门给被调方的副本，它改了调用方也不会再读：只算读。
                        var byValue = false;
                        var reads = true;
                        var writes = true;
                        var kills = false;
                        var softRead = true;
                        ImmutableArray<(long Start, long End)> occupied = default;
                        var parameters = expression switch
                        {
                            SemanticExpression.Call call => call.ParameterTypes,
                            SemanticExpression.NewObject created => created.ParameterTypes,
                            _ => default
                        };
                        if (position >= 0
                            && !parameters.IsDefault
                            && position < parameters.Length)
                        {
                            // 泛型方法形参（如 IStateMachineRunnerPromise<T>.SetResult(T)）在元数据签名里是类型形参，
                            // 按调用实参代换出具体值类型后同样按值只读该结构体的字段有效字节（不含对齐填充）。
                            TypeKey? passedValueType = parameters[position] switch
                            {
                                TypeConstraint.ManagedValue { Type: var vt } => vt,
                                TypeConstraint.ManagedReference { Type: { } rt }
                                    when expression is SemanticExpression.Call genericCall
                                        && SubstituteGenericParameter(rt, genericCall) is { Name.Length: > 0 } substituted
                                        && scan.Lookup?.IsValueType(substituted, scan.Context) == true
                                    => substituted,
                                _ => null
                            };
                            if (passedValueType is { } passedType
                                && scan.Lookup?.UnboxedInstanceSize(passedType, scan.Context) is { } taken and > 0)
                            {
                                byValue = true;
                                writes = false;
                                extent = Math.Min(extent, taken);
                                if (extent == taken)
                                {
                                    occupied = OccupiedSpans(scan, passedType, passed, taken);
                                }
                            }
                            else if (parameters[position] is TypeConstraint.ManagedByRef byRef)
                            {
                                var resolvedRefKey = byRef.Type is { } rawRefKey
                                    ? (expression is SemanticExpression.Call refCall && IsTypeParameter(rawRefKey)
                                        ? SubstituteGenericParameter(rawRefKey, refCall)
                                        : rawRefKey)
                                    : null;
                                long? byRefSize = resolvedRefKey is { } refKey
                                    ? (IsPrimitive(refKey)
                                        ? PrimitiveSize(refKey)
                                        : scan.Lookup?.IsValueType(refKey, scan.Context) switch
                                        {
                                            false => 8,
                                            true => scan.Lookup.UnboxedInstanceSize(refKey, scan.Context),
                                            null => null
                                        })
                                    : byRef.ErasedReference ? 8 : null;
                                if (byRefSize is > 0)
                                {
                                    extent = Math.Min(extent, byRefSize.Value);
                                }

                                // ECMA-335 §II.23.1.13：out 形参严格只写不读（定值赋值规则不允许被调方先读旧值）；in 形参只读不写。
                                if (byRef.Direction == ByRefDirection.Out)
                                {
                                    reads = false;
                                    writes = true;
                                    kills = byRefSize is > 0;
                                    softRead = false;
                                }
                                else if (byRef.Direction == ByRefDirection.In)
                                {
                                    reads = true;
                                    writes = false;
                                    kills = false;
                                    softRead = true;
                                    if (resolvedRefKey is { } inKey
                                        && !IsPrimitive(inKey)
                                        && byRefSize is > 0
                                        && extent == byRefSize.Value
                                        && scan.Lookup?.IsValueType(inKey, scan.Context) == true)
                                    {
                                        occupied = OccupiedSpans(scan, inKey, passed, byRefSize.Value);
                                    }
                                }
                            }
                        }

                        if (TraceFrame && !byValue)
                        {
                            Console.Error.WriteLine(
                                $"[frame] 交给调用不按值 B{block}#{index} @{passed} 位置 {position} 体积 {extent} 读={reads} 写={writes} 杀={kills}："
                                + (parameters.IsDefault ? "无形参类型" : position >= 0 && position < parameters.Length ? SemanticDump.Type(parameters[position]) : $"位置越界（{parameters.Length}）"));
                        }

                        scan.Accesses.Add(new RegionAccess(block, index, passed, passed + extent, Reads: reads, Writes: writes, Kills: kills, SoftRead: softRead, expression, position, Occupied: occupied));
                    }
                    else
                    {
                        scan.Loose.Add(passed);
                        if (TraceFrame)
                        {
                            scan.LooseSites.Add($"@{passed} 交给调用 B{block}#{index}");
                        }
                    }

                    continue;
                }

                ScanRegionExpression(operand, block, index, resolver, extents, scan);
            }

            if (structureReturn is not null)
            {
                if (resolver.TryOffset(structureReturn, out var buffer) && extents.TryGetValue(buffer, out var extent))
                {
                    scan.Accesses.Add(new RegionAccess(block, index, buffer, buffer + extent, Reads: false, Writes: true, Kills: true, SoftRead: false, expression, StructureReturnOperand));
                }
                else if (resolver.TryOffset(structureReturn, out var unknownBuffer))
                {
                    scan.Loose.Add(unknownBuffer);
                }
            }

            return;
        }

        if (resolver.TryOffset(expression, out var address))
        {
            scan.Loose.Add(address);
            if (TraceFrame)
            {
                scan.LooseSites.Add($"@{address} 裸地址 B{block}#{index} {SemanticDump.Expression(expression)}");
            }

            return;
        }

        // 从帧地址上减掉一个证得出非负的量（运行期大小的 alloca）：结果在那个地址下面，等扫完再看它是不是在所有访问之下。
        if (expression is SemanticExpression.Binary { Operator: "-" or "sub", Left: var top, Right: var amount }
            && resolver.TryOffset(top, out var from)
            && IsNonNegative(amount, scan.Definitions))
        {
            scan.Below.Add(from);
            ScanRegionExpression(amount, block, index, resolver, extents, scan);
            return;
        }

        // 帧地址加了变量偏移（`sp + i * 4`）：指到哪一格说不清。
        if (expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" }
            && SemanticExpressionWalk.Children(expression).Any(child => child is not SemanticExpression.Constant && resolver.TryOffset(child, out _)))
        {
            if (TraceFrame && !scan.Dynamic)
            {
                Console.Error.WriteLine($"[frame] 帧段：变量偏移的帧地址 B{block}#{index} {SemanticDump.Expression(expression)}");
            }

            scan.Dynamic = true;
            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            ScanRegionExpression(child, block, index, resolver, extents, scan);
        }
    }

    /// <summary>帧上的一次读记成访问。读按可能的最宽算：成对 / 宽读没有可靠宽度时按 16。</summary>
    private static bool ScanRegionLoad(SemanticExpression.RuntimeIntrinsic load, int block, int index, FrameAddressResolver resolver, RegionScan scan)
    {
        if (!TryLoadAccess(load, resolver, out var offset, out var width))
        {
            return false;
        }

        if (scan.Loads.Add(load))
        {
            // 指令没给宽度时类型只说得出标量的宽度：读进一颗值类型是整颗读（布局查得到按它的大小，查不到按 16），
            // 按 8 算会把盖住尾部字节的写（Vector3 的 z）当成没人读的死写。
            var widest = Math.Max(width, load.Name == "load.compound" ? 16 : 0);
            if (load.AccessWidth <= 0 && ValueTypeKeyOf(load.Type) is { } held && !IsPrimitive(held))
            {
                widest = Math.Max(widest, scan.Lookup?.UnboxedInstanceSize(held, scan.Context) ?? 16);
            }

            scan.Accesses.Add(new RegionAccess(block, index, offset, offset + widest, Reads: true, Writes: false, Kills: false, SoftRead: false, load, Displacement,
                PointerLoad: (load.AccessWidth is 0 or 8 || load is { Name: "load.compound", AccessWidth: 16 }) && resolver.TryOffset(load, out _)));
        }

        return true;
    }

    /// <summary>证得出非负的量：非负常数、与一个非负掩码相与（<c>(size + 15) &amp; 0x1FFFFFFF0</c>）、零扩展；隔着单一定义的局部也认。</summary>
    private static bool IsNonNegative(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        (definitions is null ? value : SemanticDefinitions.Deref(value, definitions)) switch
        {
            SemanticExpression.Constant constant => SemanticConstants.TryInt64(constant, out var number) && number >= 0,
            SemanticExpression.Binary { Operator: "&" or "and", Left: var left, Right: var right } =>
                SemanticConstants.TryInt64(right, out var mask) && mask >= 0 || SemanticConstants.TryInt64(left, out mask) && mask >= 0,
            SemanticExpression.Unary { Operator: "zero_extend" } => true,
            _ => false
        };

    /// <summary>有间接跳转、机器层又没读出它的表：这条路去哪说不清，到达定义算不了。</summary>
    private static bool HasUnresolvedIndirectBranch(SemanticMethod method, JumpTableRegistry? jumpTables) =>
        method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch branch
            && (jumpTables is null || JumpTableSwitchProvider.TableOf(jumpTables, branch) is null)));

    /// <summary>块的语句后继；跳转表的目标不在语句里，按机器层读出的表算（异步 / 迭代器状态机的 MoveNext 开头多半就是一张表）。</summary>
    private static IEnumerable<int> FlowSuccessors(SemanticBlock block, JumpTableRegistry? jumpTables) =>
        block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch branch
        && jumpTables is not null
        && JumpTableSwitchProvider.TableOf(jumpTables, branch) is { } table
            ? table.Cases.Select(item => item.Target.Id)
            : SemanticReachability.StatementSuccessors(block);

    /// <summary>
    /// 段上的网（按首次出现排序）。每次读从读之前往上走：碰到与还没着落的字节重叠的写就连上，写得靠得住的那几个字节就此有了着落；
    /// 着落全齐了这条路就停，到了块头就往各前驱接着走（异常前驱块里哪一句都可能抛：块里与之重叠的写都连上，不算有着落）。
    /// 读（调用拿走的那段除外）走到入口还有字节没着落、或路太多，返回 null。
    /// <paramref name="used"/> 给了的话，记下每次写有哪几个字节被某次读连上（连上时那次读还没着落的字节与写的交集）：按最宽的读算，只会多不会少。
    /// </summary>
    private static List<List<RegionAccess>>? RegionWebs(
        SemanticMethod method,
        List<RegionAccess> accesses,
        JumpTableRegistry? jumpTables,
        Dictionary<RegionAccess, List<(long Start, long End)>>? used = null)
    {
        var normal = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        var exceptional = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in FlowSuccessors(block, jumpTables).Distinct())
            {
                normal.GetValueOrDefault(successor)?.Add(block.Id);
            }

            foreach (var successor in block.ExceptionSuccessors.Distinct())
            {
                exceptional.GetValueOrDefault(successor)?.Add(block.Id);
            }
        }

        var writes = accesses
            .Select((access, id) => (access, id))
            .Where(item => item.access.Writes)
            .GroupBy(item => item.access.Block)
            .ToDictionary(group => group.Key, group => group.OrderByDescending(item => item.access.Index).ToList());
        var parent = Enumerable.Range(0, accesses.Count).ToArray();
        int Find(int id)
        {
            while (parent[id] != id)
            {
                parent[id] = parent[parent[id]];
                id = parent[id];
            }

            return id;
        }

        void Union(int left, int right) => parent[Find(left)] = Find(right);

        void Use(int writeId, List<(long Start, long End)> open)
        {
            if (used is null)
            {
                return;
            }

            var write = accesses[writeId];
            if (!used.TryGetValue(write, out var ranges))
            {
                used[write] = ranges = [];
            }

            foreach (var range in open)
            {
                if (Math.Max(range.Start, write.Start) is var start && Math.Min(range.End, write.End) is var end && start < end)
                {
                    ranges.Add((start, end));
                }
            }
        }

        var budget = 20000;
        for (var readId = 0; readId < accesses.Count; readId++)
        {
            var read = accesses[readId];
            if (!read.Reads)
            {
                continue;
            }

            var pending = new Stack<(int Block, int Before, List<(long Start, long End)> Open)>();
            var initialOpen = read.Occupied.IsDefaultOrEmpty
                ? new List<(long Start, long End)> { (read.Start, read.End) }
                : [.. read.Occupied];
            var totalReadBytes = initialOpen.Sum(range => range.End - range.Start);
            pending.Push((read.Block, read.Index, initialOpen));
            var seen = new HashSet<(int Block, string Open)>();
            while (pending.Count > 0)
            {
                if (--budget < 0)
                {
                    if (TraceFrame)
                    {
                        Console.Error.WriteLine("[frame] 帧段：到达定义的路太多");
                    }

                    return null;
                }

                var (block, before, open) = pending.Pop();
                foreach (var (write, writeId) in writes.GetValueOrDefault(block, []))
                {
                    if (write.Index >= before || !Touches(open, write.Start, write.End))
                    {
                        continue;
                    }

                    Union(readId, writeId);
                    Use(writeId, open);
                    if (write.Kills)
                    {
                        open = Without(open, write.Start, write.End);
                        if (open.Count == 0)
                        {
                            break;
                        }
                    }
                }

                if (open.Count == 0)
                {
                    continue;
                }

                if (block == method.EntryBlockId)
                {
                    // 一次宽读里有一部分字节写过、另一部分一路走到入口都没人写：那是这颗值的填充，读到什么都一样。一个字节都没人写才说不清。
                    if (open.Sum(range => range.End - range.Start) < totalReadBytes)
                    {
                        continue;
                    }

                    if (TraceFrame)
                    {
                        Console.Error.WriteLine($"[frame] 帧段：B{read.Block}#{read.Index} 的读 [{read.Start},{read.End}) 走到入口还有 {string.Join(",", open.Select(range => $"[{range.Start},{range.End})"))} 没着落");
                    }

                    return null;
                }

                var key = string.Join(";", open.Select(range => $"{range.Start},{range.End}"));
                foreach (var predecessor in normal.GetValueOrDefault(block, []))
                {
                    if (seen.Add((predecessor, key)))
                    {
                        pending.Push((predecessor, int.MaxValue, open));
                    }
                }

                foreach (var predecessor in exceptional.GetValueOrDefault(block, []))
                {
                    foreach (var (write, writeId) in writes.GetValueOrDefault(predecessor, []))
                    {
                        if (Touches(open, write.Start, write.End))
                        {
                            Union(readId, writeId);
                            Use(writeId, open);
                        }
                    }

                    if (seen.Add((predecessor, key + "!")))
                    {
                        pending.Push((predecessor, 0, open));
                    }
                }
            }

        }

        return accesses
            .Select((access, id) => (access, root: Find(id)))
            .GroupBy(item => item.root)
            .Select(group => group.Select(item => item.access).ToList())
            .OrderBy(web => web.Min(access => (access.Block, access.Index)))
            .ToList();

        static bool Touches(List<(long Start, long End)> open, long start, long end) =>
            open.Exists(range => range.Start < end && start < range.End);
        static List<(long Start, long End)> Without(List<(long Start, long End)> open, long start, long end)
        {
            var rest = new List<(long Start, long End)>();
            foreach (var range in open)
            {
                if (range.End <= start || end <= range.Start)
                {
                    rest.Add(range);
                    continue;
                }

                if (range.Start < start)
                {
                    rest.Add((range.Start, start));
                }

                if (end < range.End)
                {
                    rest.Add((end, range.End));
                }
            }

            return rest;
        }
    }

    /// <summary>
    /// 按 metadata 字段布局返回结构体在栈上真正承载有效数据的字节区间（不含对齐填充间隙），
    /// 避免整颗按值/装箱/in 传参读在到达定义搜索时穿透未写填充字节误连到复用该栈段的前序值。
    /// </summary>
    private static ImmutableArray<(long Start, long End)> OccupiedSpans(
        RegionScan scan,
        TypeKey type,
        long baseOffset,
        long size)
    {
        if (scan.Lookup is null || size is <= 0 or > int.MaxValue)
        {
            return default;
        }

        if (new AccessPathResolver(scan.Lookup, scan.Context).PiecesInSpan(type, 0, (int)size) is not { Count: > 0 } pieces)
        {
            return default;
        }

        var builder = ImmutableArray.CreateBuilder<(long Start, long End)>(pieces.Count);
        foreach (var piece in pieces)
        {
            var start = baseOffset + piece.Offset;
            var end = start + piece.Width;
            if (builder.Count > 0 && start <= builder[^1].End)
            {
                if (end > builder[^1].End)
                {
                    builder[^1] = (builder[^1].Start, end);
                }
            }
            else
            {
                builder.Add((start, end));
            }
        }

        return builder.Count > 0 ? builder.ToImmutable() : default;
    }

    private static string Short(string text) =>
        text.Length <= 120 ? text : text[..120] + "…";
}
