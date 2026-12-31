using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// il2cpp 给每个 null 检查、每个数组越界检查都插了一条跳向"抛异常"尾块的边，而同一个
/// 方法里的所有检查往往共享同一个尾块。共享的后果是结构化全线失效：这条检查边不再
/// 独占任何区域，if 找不到汇合点；循环则凭空多出一堆出口目标，while/do-while 的
/// 单出口前提直接不成立，于是整个方法只能摊平成 goto。
///
/// Ghidra 处理共享出口用的是复制（tail duplication）。抛异常/返回这类尾块自身没有
/// 后继也没有环，复制一份不改变语义，只是把尾巴还给各自的检查边，让后面的 if 与循环
/// 归约重新成立。
///
/// <c>if (a || b) { 工作(); }</c> 两臂无条件跳进同一段 then：里面常有方法调用，
/// 薄赋值复制碰不到。把这段链按前驱拆开，归约才能收成 if / ||，而不是整份 goto。
/// </summary>
internal sealed class TerminalTailDuplication
{
    private readonly JumpTableRegistry? _jumpTables;

    /// <summary>分发块（以 <c>br</c> 收尾）到它那条分支指令地址的缓存；表本身每次从登记处现取，跳板折叠改过块号也不会读到旧表。</summary>
    private readonly Dictionary<int, ulong?> _switchAddresses = [];

    /// <summary>
    /// 只撤销抛异常 / 返回尾巴（Terminal、Epilogue）的合并。这两类区域封闭（出边全在段内、叶子是
    /// throw/return），复制不会给任何环多出入口；结构化层在全量复制把可约图弄成不可约时用它重跑。
    /// </summary>
    private readonly bool _tailsOnly;

    /// <summary>方法入口。支配树以它为根，只数从它走得到的前驱。</summary>
    private int _entry;

    /// <summary>IL2CPP_TRACE_TAILDUP=1：每复制一份区域打一行（模式、前驱、区域、拷贝入口）。</summary>
    private static readonly bool Trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_TAILDUP") is "1" or "2";

    /// <summary>
    /// 设了就只拆可见载荷不超过这么多句的返回尾巴（<c>return x;</c>、一两句收尾写回）：大段的共享收尾在源码里只写一次，
    /// 留给归约当汇合点。抛异常尾巴照常拆（il2cpp 每个检查各调一次 throw helper，合并的一定是编译器）。
    /// </summary>
    private readonly int? _epilogueBudget;

    /// <summary>
    /// 结构化用的 switch 事实（登记表之外的提供者，如测试里的随机图、别的前端）：只用来让分析看见 case 边。
    /// 看不见时 case 体在本趟的可达 / 支配里全不存在，循环一个都认不出，循环里的边被当成离开循环去复制——随机图上把 B2↔B5 的环
    /// 一轮轮展开，直到额度用完，归约收出与原图轨迹不同的 goto 产物。改 case 目标仍只经登记表（没有表的分发块不当复制的前驱）。
    /// </summary>
    private readonly ISwitchStructureProvider? _switches;

    /// <summary>传给 <see cref="_switches"/> 的原方法（提供者按它与块查）。</summary>
    private SemanticMethod? _method;

    private TerminalTailDuplication(JumpTableRegistry? jumpTables, bool tailsOnly, int? epilogueBudget, ISwitchStructureProvider? switches)
    {
        _jumpTables = jumpTables;
        _tailsOnly = tailsOnly || epilogueBudget is not null;
        _epilogueBudget = epilogueBudget;
        _switches = switches;
    }

    /// <summary>il2cpp 的检查尾巴通常就一块（取类型 + 调 helper），留一点余量。</summary>
    private const int MaximumRegionBlocks = 3;

    private const int MaximumRegionStatements = 16;

    /// <summary>复制是拿体积换结构，给单个方法设个上限，避免病态图上翻倍。</summary>
    private const int MaximumAddedBlocks = 192;

    /// <summary>
    /// 抛异常尾巴单独记账：工作链复制不能把它的预算吃光，否则循环里几十条
    /// 越界检查仍共享一个 throw，整份方法只能摊成 goto。
    /// </summary>
    private const int MaximumTerminalAddedBlocks = 256;

    private const int MaximumThinJoins = 32;

    private const int MaximumWorkChainBlocks = 24;

    private const int MaximumWorkChainStatements = 80;

    /// <summary>
    /// 共享 epilogue 比抛异常尾巴长一些：clang 会把 <c>x0</c> 赋值、写回字段、
    /// 一次收尾调用连同 <c>ret</c> 一起合并。
    /// </summary>
    private const int MaximumEpilogueBlocks = 8;

    private const int MaximumEpilogueStatements = 32;

    private const int MaximumEpilogueAddedBlocks = 256;

    private const int MaximumRounds = 4;

    /// <summary>
    /// 中段的 cross-jumping 段比 epilogue 短：它只是两条路重合的那几块，
    /// 后面还有正文接着走。
    /// </summary>
    private const int MaximumCrossJumpBlocks = 8;

    private const int MaximumCrossJumpStatements = 32;

    private const int MaximumCrossJumpAddedBlocks = 128;

    /// <summary>
    /// 被穿进 case 的那段体：<c>if (i &gt;= n || i == K) { 体 } else switch (i)</c> 编出来是
    /// 查找循环 miss 直接落进体、case K 也直接落进体。体是源码里完整的一段，比 cross-jumping
    /// 的重合段长。
    /// </summary>
    private const int MaximumSwitchThreadBlocks = 24;

    private const int MaximumSwitchThreadStatements = 80;

    private const int MaximumSwitchThreadAddedBlocks = 96;

    private enum CopyMode
    {
        ThinJoin,
        WorkChain,
        Terminal,
        Epilogue,
        CrossJump,
        SwitchThread
    }

    public static SemanticMethod Apply(
        SemanticMethod method,
        JumpTableRegistry? jumpTables = null,
        bool tailsOnly = false,
        int? epilogueBudget = null,
        ISwitchStructureProvider? switches = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 诊断开关：关掉复制，用来判断"不可约"是原图如此还是复制造出来的。
        if (Environment.GetEnvironmentVariable("IL2CPP_TAILDUP") == "0")
        {
            return method;
        }

        return new TerminalTailDuplication(jumpTables, tailsOnly, epilogueBudget, switches).Run(method);
    }

    private SemanticMethod Run(SemanticMethod method)
    {
        _entry = method.EntryBlockId;
        _method = method;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var nextId = blocks.Count == 0 ? 0 : blocks.Keys.Max() + 1;
        var added = 0;
        var collapsed = 0;
        // 复制薄汇合会给后面的空跳板多出一条前驱；空跳板折叠又会让新的薄汇合露出来。
        // 两步交替做，直到都不再变化。抛异常尾巴单独放在后面，避免占薄汇合的预算。
        for (var round = 0; round < MaximumRounds; round++)
        {
            var removed = CollapseEmptyTrampolines(blocks, method.EntryBlockId, _jumpTables);
            var copied = 0;
            if (!_tailsOnly)
            {
                copied += DuplicateRegions(
                    method,
                    blocks,
                    ref nextId,
                    added,
                    MaximumThinJoins,
                    CopyMode.ThinJoin);
                copied += DuplicateRegions(
                    method,
                    blocks,
                    ref nextId,
                    added + copied,
                    MaximumAddedBlocks,
                    CopyMode.WorkChain);
            }

            collapsed += removed;
            added += copied;
            if (removed == 0 && copied == 0)
            {
                break;
            }
        }

        added += DuplicateRegions(
            method,
            blocks,
            ref nextId,
            0,
            MaximumTerminalAddedBlocks,
            CopyMode.Terminal);
        added += DuplicateRegions(
            method,
            blocks,
            ref nextId,
            0,
            MaximumEpilogueAddedBlocks,
            CopyMode.Epilogue);
        if (!_tailsOnly)
        {
            added += DuplicateRegions(
                method,
                blocks,
                ref nextId,
                0,
                MaximumCrossJumpAddedBlocks,
                CopyMode.CrossJump);
            added += DuplicateRegions(
                method,
                blocks,
                ref nextId,
                0,
                MaximumSwitchThreadAddedBlocks,
                CopyMode.SwitchThread);
        }

        collapsed += CollapseEmptyTrampolines(blocks, method.EntryBlockId, _jumpTables);

        if (added == 0 && collapsed == 0)
        {
            return method;
        }

        var rewritten = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        rewritten.CopyMetadataFrom(method);
        foreach (var block in blocks.Values.OrderBy(block => block.Id))
        {
            rewritten.AddBlock(block);
        }

        foreach (var item in method.Diagnostics.Items)
        {
            rewritten.Diagnostics.Add(item);
        }

        return rewritten;
    }

    private int DuplicateRegions(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        ref int nextId,
        int alreadyAdded,
        int maximumAdded,
        CopyMode mode)
    {
        var added = 0;
        for (var round = 0; round < MaximumRounds && alreadyAdded + added < maximumAdded; round++)
        {
            var predecessors = Predecessors(blocks);
            var landingPads = LandingPadsWithHandlers(blocks);
            var workDominators = mode is CopyMode.WorkChain
                or CopyMode.ThinJoin
                or CopyMode.Terminal
                or CopyMode.Epilogue
                or CopyMode.CrossJump
                or CopyMode.SwitchThread
                ? BuildDominators(blocks)
                : null;
            var regions = new Dictionary<int, ImmutableArray<int>>();
            foreach (var id in blocks.Keys.Order())
            {
                if (id == method.EntryBlockId
                    || landingPads.Contains(id)
                    || !predecessors.TryGetValue(id, out var sources)
                    || sources.Count < 2
                    || !TryCopyableRegion(
                        blocks,
                        predecessors,
                        id,
                        mode,
                        workDominators,
                        out var region)
                    || region.Contains(method.EntryBlockId)
                    || region.Any(landingPads.Contains)
                    // 分发块的 case 目标登记在跳转表里，按分支指令地址共享。拷贝出来的分发块没有自己的表，
                    // 只能跳回原来那批 case 体，给那里凭空多出环外入口；SwitchThread 改表时又会把原块和
                    // 所有拷贝一起改走。哪种模式都不复制分发块。
                    || region.Any(member => IsSwitchDispatch(blocks[member])))
                {
                    continue;
                }

                regions.Add(id, region);
            }

            // 外层区域已经把内层整块复制过去了，内层再复制一次只会重复膨胀。
            var outermost = regions
                .Where(entry => !regions.Any(other =>
                    other.Key != entry.Key && other.Value.Contains(entry.Key)))
                .OrderBy(entry => entry.Key)
                .ToArray();
            if (outermost.Length == 0)
            {
                break;
            }

            foreach (var (entry, region) in outermost)
            {
                var sources = mode is CopyMode.WorkChain or CopyMode.Terminal
                    ? NormalPredecessors(blocks, entry)
                    : predecessors[entry];
                if (TraceSkips && mode is CopyMode.CrossJump or CopyMode.Epilogue)
                {
                    Console.Error.WriteLine(
                        $"[taildup-sources {mode}] B{entry} 前驱 [{string.Join(",", sources.Select(id => $"B{id}"))}]"
                        + $" → 复制给 [{string.Join(",", EpilogueSources(blocks, sources, entry, workDominators!, region.Length).Select(id => $"B{id}"))}]");
                }

                // 循环内的边不复制：把循环之后的代码搬进循环体，break/continue 的
                // 形状就没了，循环反而归约不出来。中段重合段和 epilogue 同一个道理。
                foreach (var group in CopyGroups(mode, blocks, sources, entry, workDominators!, region.Length))
                {
                    if (alreadyAdded + added + region.Length > maximumAdded)
                    {
                        break;
                    }

                    // 分发块的出边只能改它自己那张表：表不止它一个块在用（或根本找不到表）时，
                    // 改表会把别的块一起改走，不改表拷贝又没人跳，这一份不复制。
                    var members = group
                        .Where(source => !(IsSwitchDispatch(blocks[source]) && !OwnsSwitchTable(blocks, source)))
                        .ToArray();
                    if (members.Length == 0)
                    {
                        continue;
                    }

                    var allocated = nextId;
                    var mapping = region.ToDictionary(id => id, _ => allocated++);
                    nextId = allocated;
                    if (Trace)
                    {
                        Console.Error.WriteLine(
                            $"[taildup {mode}] {string.Join(",", members.Select(id => $"B{id}"))}→B{entry} 复制 [{string.Join(",", region.Select(id => $"B{id}"))}] → B{mapping[entry]}");
                    }

                    foreach (var id in region)
                    {
                        blocks.Add(
                            mapping[id],
                            Rewrite(blocks[id], mapping) with { Id = mapping[id] });
                    }

                    foreach (var source in members)
                    {
                        // 分发块的边在跳转表里，不在语句上：case 目标要改登记处。查找循环 miss 与某条
                        // case 共用一段体（`if (i >= n || i == K) { 体 }` 被编译器穿成 case K 直接跳进体）
                        // 就是这样拆开的。
                        if (IsSwitchDispatch(blocks[source]))
                        {
                            if (SwitchAddress(blocks[source]) is { } branchAddress)
                            {
                                _jumpTables?.RemapCases(
                                    branchAddress,
                                    new Dictionary<int, int> { [entry] = mapping[entry] });
                            }
                        }
                        else
                        {
                            blocks[source] = Rewrite(
                                blocks[source],
                                new Dictionary<int, int> { [entry] = mapping[entry] });
                        }
                    }

                    added += region.Length;
                }
            }
        }

        return added;
    }

    /// <summary>
    /// 哪些前驱合用一份拷贝（每组一份，没列出的前驱留在原块上）。
    ///
    /// 工作链 / 薄汇合：同一臂里几条路汇到那段工作，源码里本来就是汇合（<c>if (HaveUIInputFromJoystick()) { … } showInfo = false;</c>），
    /// 按 idom(入口) 在支配树上的子树给前驱分组，每组一份：组之间撤销合并，组内的汇合留给归约。以前每个前驱一份，同一臂里的汇合也被拆开，
    /// 归约只好把循环末尾抄进各条路写成 <c>yield return …; continue;</c>（game_9 Tutorial.TutorialBase 的 case 63）。
    /// 收尾（Epilogue / CrossJump）仍按前驱各一份：几个 case 标签各自判等后落到同一段收尾，分组会让一些合用、一些留原块，
    /// 字符串 switch 收不干净（LocaleFontSwitcher）；相同的 case 体由 switch 那边并成多标签。抛异常尾巴按前驱拆；穿进 case 的体只给分发块。
    /// </summary>
    private IEnumerable<IReadOnlyList<int>> CopyGroups(
        CopyMode mode,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> sources,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        int regionBlocks)
    {
        switch (mode)
        {
            case CopyMode.SwitchThread:
                return sources.Where(source => IsSwitchDispatch(blocks[source])).Select(source => (IReadOnlyList<int>)[source]);
            case CopyMode.Terminal:
            {
                var entryPads = blocks[entry].ExceptionSuccessors;
                if (entryPads.IsDefaultOrEmpty)
                {
                    return sources.Skip(1).Select(source => (IReadOnlyList<int>)[source]);
                }

                // 带异常边的抛异常尾巴只在同一受保护作用域（相同 ExceptionSuccessors）的前驱之间拆分：
                // 既不把受保护块复制到 try 之外，也不拆散单入口 try 区域，同时消除跨百行的共享 throw 回跳边。
                var sameScope = sources
                    .Where(source => blocks[source].ExceptionSuccessors.SequenceEqual(entryPads))
                    .ToArray();
                if (sameScope.Length <= 1)
                {
                    return [];
                }

                var toCopy = sources.Any(source => !blocks[source].ExceptionSuccessors.SequenceEqual(entryPads))
                    ? sameScope
                    : sameScope[1..];
                return toCopy.Select(source => (IReadOnlyList<int>)[source]);
            }
        }

        IReadOnlyList<int> chosen = mode is CopyMode.Epilogue or CopyMode.CrossJump
            ? EpilogueSources(blocks, sources, entry, dominators, regionBlocks)
            : [.. sources.Skip(1)];
        // 收尾（Epilogue / CrossJump）每个前驱一份：几个 case 标签各自判等后落到同一段收尾，按子树分组时有的合用一份、有的留原块，
        // 字符串 switch 的比较树收不干净（g2 LocaleFontSwitcher.GetFallbacksForLocale 73 → 215 行、一度整份退回支配树）。
        // 按子树分组只用在工作链 / 薄汇合上：同一臂里几条路汇到循环末尾那段工作，源码里本来就汇合（game_9 Tutorial.TutorialBase 的 yield）。
        if (mode is CopyMode.Epilogue or CopyMode.CrossJump)
        {
            return chosen.Select(source => (IReadOnlyList<int>)[source]);
        }

        // 留在原块上的前驱（离开循环的边、或按惯例第一个前驱）所在的那一组整组留着：同一子树里的汇合本来就在。
        var keepers = sources.Except(chosen).ToHashSet();
        return GroupBySubtree(sources, entry, dominators)
            .Where(group => !group.Any(keepers.Contains) && group.All(chosen.Contains));
    }

    /// <summary>前驱按 idom(入口) 在支配树上的哪棵子树分组（前驱就是 idom 本身的自成一组；没有支配信息的新拷贝块各自一组），保持出现顺序。</summary>
    private List<IReadOnlyList<int>> GroupBySubtree(
        IReadOnlyList<int> sources,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        var top = ImmediateDominator(dominators, entry);
        var above = top is { } head && dominators.TryGetValue(head, out var headDominators) ? headDominators : null;
        var groups = new List<List<int>>();
        var byKey = new Dictionary<int, List<int>>();
        foreach (var source in sources.Distinct())
        {
            var key = source;
            if (top is { } idom
                && above is not null
                && source != idom
                && dominators.TryGetValue(source, out var chain)
                && chain.Contains(idom))
            {
                // chain 里 idom 以下的那些支配者里离 idom 最近的（支配集最小）就是 idom 在这条链上的孩子。
                key = chain
                    .Where(candidate => !above.Contains(candidate))
                    .OrderBy(candidate => dominators.TryGetValue(candidate, out var set) ? set.Count : int.MaxValue)
                    .ThenBy(candidate => candidate)
                    .First();
            }

            if (!byKey.TryGetValue(key, out var group))
            {
                group = [];
                byKey.Add(key, group);
                groups.Add(group);
            }

            group.Add(source);
        }

        return [.. groups];
    }

    /// <summary>
    /// 同一个前驱可能有两条边都指向同一块（两臂同目标），那仍然只算一个前驱：复制它
    /// 解决不了任何共享问题，反而要把两条边分开。按块去重，保持确定顺序。
    /// </summary>
    private Dictionary<int, List<int>> Predecessors(
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var result = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values.OrderBy(block => block.Id))
        {
            foreach (var target in Successors(block).Distinct())
            {
                if (!blocks.ContainsKey(target))
                {
                    continue;
                }

                if (!result.TryGetValue(target, out var sources))
                {
                    sources = [];
                    result.Add(target, sources);
                }

                sources.Add(block.Id);
            }
        }

        return result;
    }

    private IEnumerable<int> Successors(SemanticBlock block)
    {
        switch (StructuredStatementFactory.Terminator(block))
        {
            case SemanticStatement.Branch direct:
                yield return direct.TargetBlock;
                break;
            case SemanticStatement.ConditionalBranch conditional:
                yield return conditional.TrueBlock;
                yield return conditional.FalseBlock;
                break;
            case SemanticStatement.IndirectBranch indirect:
                foreach (var target in SwitchTargets(block, indirect))
                {
                    yield return target;
                }

                break;
        }

        foreach (var target in block.ExceptionSuccessors)
        {
            yield return target;
        }
    }

    /// <summary>
    /// 跳转表的 case 目标。语句本身不带目标，得按分支指令地址去登记处取；表按 case 值列，
    /// 同一目标常出现多次，这里去重。默认块不算——真机上 <c>br</c> 到不了它，去那里的是守卫。
    /// 看不见这些边，分发块就成了没有后继的死胡同：各 case 臂像是从天而降，switch 之后的
    /// 汇合也认不出是汇合，共享收尾会被当成 cross-jumping 复制进每一条臂。
    /// </summary>
    private IEnumerable<int> SwitchTargets(SemanticBlock block, SemanticStatement.IndirectBranch indirect)
    {
        if (SwitchAddress(block, indirect) is { } address && _jumpTables!.TryGet(address, out var table))
        {
            return table.Cases.Select(item => item.Target.Id)
                .Concat(table.Default is { } fallback ? [fallback.Id] : [])
                .Distinct()
                .ToArray();
        }

        // 登记表里没有（提供者不是跳转表、或本趟没拿到表）：按结构化用的提供者认 case 边，只为分析（见 _switches）。
        return _method is not null && _switches?.GetSwitch(_method, block) is { } structure
            ? structure.Cases.Select(item => item.TargetBlock).Append(structure.DefaultBlock).Distinct().ToArray()
            : [];
    }

    private ulong? SwitchAddress(SemanticBlock block) =>
        StructuredStatementFactory.Terminator(block) is SemanticStatement.IndirectBranch indirect
            ? SwitchAddress(block, indirect)
            : null;

    /// <summary>分支指令地址在语句证据里，与 <c>JumpTableSwitchProvider.FindTable</c> 同一套规则。</summary>
    private ulong? SwitchAddress(SemanticBlock block, SemanticStatement.IndirectBranch indirect)
    {
        if (_jumpTables is null)
        {
            return null;
        }

        if (!_switchAddresses.TryGetValue(block.Id, out var address))
        {
            address = null;
            foreach (var item in indirect.Evidence.Items)
            {
                if (item.AddressStart is { } candidate && _jumpTables.TryGet(candidate, out _))
                {
                    address = candidate;
                    break;
                }
            }

            _switchAddresses[block.Id] = address;
        }

        return address;
    }

    private bool IsSwitchDispatch(SemanticBlock block) =>
        StructuredStatementFactory.Terminator(block) is SemanticStatement.IndirectBranch;

    /// <summary>这个分发块的分支地址登记过表，且方法里没有别的块带着同一个地址。</summary>
    private bool OwnsSwitchTable(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int dispatch) =>
        SwitchAddress(blocks[dispatch]) is { } address
        && blocks.Values.Count(block => SwitchAddress(block) == address) == 1;

    /// <summary>
    /// 空跳板（块里只有 <c>goto T</c>）不改变语义，却会制造假汇合点，也会把
    /// 单前驱的 fallthrough 拉成一条无人要的中间块。switch 的 case 臂常是
    /// <c>工作; goto 空块; goto 共享尾巴</c>，不拆掉的话共享尾巴看不到真正的前驱。
    /// 把前驱改接到 T，空块删掉。指向 return/throw 的跳板仍保留：那是提前退出的出口。
    /// </summary>
    private int CollapseEmptyTrampolines(
        Dictionary<int, SemanticBlock> blocks,
        int entry,
        JumpTableRegistry? jumpTables)
    {
        var removed = 0;
        var changed = true;
        while (changed)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            changed = false;
            var predecessors = Predecessors(blocks);
            var dominators = BuildDominators(blocks);
            var touched = new HashSet<int>();
            var roundRemaps = new Dictionary<int, int>();
            foreach (var block in blocks.Values.OrderBy(item => item.Id).ToArray())
            {
                if (touched.Contains(block.Id)
                    || !TryEmptyJoinTrampoline(
                        blocks,
                        predecessors,
                        dominators,
                        entry,
                        block,
                        out var sources,
                        out var targetId)
                    || touched.Contains(targetId)
                    || sources.Any(touched.Contains))
                {
                    continue;
                }

                var singleMap = new Dictionary<int, int> { [block.Id] = targetId };
                foreach (var pred in sources)
                {
                    blocks[pred] = Rewrite(blocks[pred], singleMap);
                    touched.Add(pred);
                }

                blocks.Remove(block.Id);
                touched.Add(block.Id);
                touched.Add(targetId);
                roundRemaps[block.Id] = targetId;
                removed++;
                changed = true;
            }

            if (roundRemaps.Count > 0 && jumpTables is not null)
            {
                // 同轮批量折叠的所有跳板一次性同步重映射到本方法跳转表，将支配树重建次数从 O(N) 降到 O(链深)。
                RemapOwnTables(blocks, roundRemaps, jumpTables);
            }
        }

        return removed;
    }

    /// <summary>
    /// 跳板折叠删掉的块号同步进跳转表，但只改本方法分发块自己的表（按分支指令地址找）。
    /// 登记处整个会话共享，块号却是每个方法（每张 lambda 块图）各自从 0 编的：按块号去改所有表，
    /// 别的方法里恰好同号的 case 目标会被悄悄改到无关的块上。
    /// </summary>
    private static void RemapOwnTables(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> remaps,
        JumpTableRegistry jumpTables)
    {
        var resolved = new Dictionary<int, int>();
        foreach (var id in remaps.Keys)
        {
            var current = id;
            var seen = new HashSet<int>();
            while (seen.Add(current) && remaps.TryGetValue(current, out var next))
            {
                current = next;
            }

            resolved[id] = current;
        }

        foreach (var address in OwnSwitchAddresses(blocks.Values, jumpTables))
        {
            jumpTables.RemapCases(address, resolved);
        }
    }

    /// <summary>方法里各分发块（<c>br</c> 收尾）证据上登记过表的分支指令地址。</summary>
    private static HashSet<ulong> OwnSwitchAddresses(
        IEnumerable<SemanticBlock> blocks,
        JumpTableRegistry jumpTables)
    {
        var addresses = new HashSet<ulong>();
        foreach (var block in blocks)
        {
            if (StructuredStatementFactory.Terminator(block) is not SemanticStatement.IndirectBranch indirect)
            {
                continue;
            }

            foreach (var item in indirect.Evidence.Items)
            {
                if (item.AddressStart is { } address && jumpTables.TryGet(address, out _))
                {
                    addresses.Add(address);
                }
            }
        }

        return addresses;
    }

    /// <summary>
    /// 记下方法自己那几张跳转表，返回把它们恢复原样的动作。复制会改表（case 改指拷贝、跳板折叠改块号），
    /// 结构化层放弃一次复制结果、从原方法重跑时，表也得回到复制之前。
    /// </summary>
    internal static Action CaptureJumpTables(
        SemanticMethod method,
        JumpTableRegistry? jumpTables)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (jumpTables is null)
        {
            return () => { };
        }

        var saved = new List<ResolvedJumpTable>();
        foreach (var address in OwnSwitchAddresses(method.Blocks, jumpTables))
        {
            if (jumpTables.TryGet(address, out var table))
            {
                saved.Add(table);
            }
        }

        return () =>
        {
            foreach (var table in saved)
            {
                jumpTables.Add(table);
            }
        };
    }

    private bool TryEmptyJoinTrampoline(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        int entry,
        SemanticBlock block,
        out List<int> sources,
        out int targetId)
    {
        sources = [];
        targetId = -1;
        if (block.Id == entry
            || block.Statements.Length != 1
            || block.Statements[0] is not SemanticStatement.Branch branch
            || branch.TargetBlock == block.Id
            || !blocks.TryGetValue(branch.TargetBlock, out var target)
            || HasExceptionEdges(block)
            || StructuredStatementFactory.Terminator(target)
                is SemanticStatement.Return
                or SemanticStatement.Throw
            || !predecessors.TryGetValue(block.Id, out sources)
            || sources.Count < 1)
        {
            return false;
        }

        targetId = branch.TargetBlock;
        // 空 latch / continue 跳到循环头：目标支配这块，折叠会抹掉回边身份。
        // 循环体里的前向空跳板绕一圈也能到达自己的前驱，旧的 Reaches 检查
        // 会把它们全部留下，两臂就会把同一块消费两次。
        if (dominators.TryGetValue(block.Id, out var dominated)
            && dominated.Contains(targetId))
        {
            return false;
        }

        return true;
    }

    private bool HasExceptionEdges(SemanticBlock block) =>
        !block.ExceptionSuccessors.IsDefaultOrEmpty;

    /// <summary>
    /// 落地点，以及沿「纯转发块」折叠之后的真处理器。
    ///
    /// 编译器给每个 <c>invoke</c> 各发一个落地点蹦床，蹦床里只有一条跳往公共处理器
    /// 的分支。那个处理器于是有多条前驱、看起来像"薄汇合"，会被这里复制成两份——
    /// 同一个源码 <c>try</c> 的几个蹦床就折叠到不同副本，结构化层再也认不出它们
    /// 属于一段，整个 try/catch 只能退回 goto。所以处理器和落地点一样不能复制。
    ///
    /// 落地点多半不是空蹦床：它得先把异常对象解包出来，带着一两句载荷再跳去公共处理器。
    /// 只认空蹦床的话折叠就停在落地点自己，处理器照样被复制走。汇合点的普通前驱
    /// 全是落地点时，那几份载荷互为副本，一并折过去。
    /// </summary>
    private HashSet<int> LandingPadsWithHandlers(
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var pads = blocks.Values
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var result = new HashSet<int>(pads);
        foreach (var pad in pads)
        {
            var visited = new HashSet<int>();
            var current = pad;
            while (visited.Add(current)
                && blocks.TryGetValue(current, out var node)
                && node.ExceptionSuccessors.IsDefaultOrEmpty
                && StructuredStatementFactory.Terminator(node)
                    is SemanticStatement.Branch branch
                && (node.Statements.Length == 1
                    || SharesCatchPrologue(blocks, pads, branch.TargetBlock)))
            {
                current = branch.TargetBlock;
                result.Add(current);
            }
        }

        return result;
    }

    /// <summary>汇合点的普通前驱全是落地点：那是同一个 catch 的几份序言汇到一处。</summary>
    private bool SharesCatchPrologue(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> pads,
        int target)
    {
        var sources = NormalPredecessors(blocks, target);
        return sources.Count > 1 && sources.All(pads.Contains);
    }

    private bool TryCopyableRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int entry,
        CopyMode mode,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region) =>
        mode switch
        {
            CopyMode.ThinJoin => TryThinJoinBlock(
                blocks,
                predecessors,
                entry,
                dominators,
                out region),
            CopyMode.WorkChain => TryWorkChainRegion(blocks, entry, dominators, out region),
            CopyMode.Epilogue => TryEpilogueRegion(blocks, entry, dominators, out region),
            CopyMode.CrossJump => TryCrossJumpRegion(blocks, entry, dominators, out region),
            CopyMode.SwitchThread => TrySwitchThreadRegion(blocks, predecessors, entry, dominators, out region),
            _ => TryTerminalJoinRegion(blocks, entry, dominators!, out region)
        };

    /// <summary>
    /// 抛异常尾巴的入口若是一颗 if 两臂的汇合（<c>"…" + x</c> 编成 <c>Concat("…", x?.ToString())</c>：两臂各给实参一个值，
    /// 汇进同一段 Concat + throw），它属于一句源码，两臂是表达式里的 <c>?.</c> / <c>?:</c>，不是各自的 throw。
    /// 复制进一臂之后菱形没了，条件表达式收不回来，空的那条路写成 <c>throw …("…" + null)</c>（XmlNodeConverter.ReadJson）。
    /// il2cpp 各检查共用的那块 throw 不是这种汇合：检查失败是侧出口，正常路径接着往下走。
    /// </summary>
    private bool TryTerminalJoinRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        return !IsIfElseJoin(blocks, entry, dominators)
            && TryTerminalRegion(blocks, entry, out region);
    }

    /// <summary>
    /// 编译器把 <c>if (i &gt;= n || i == K) { 体 } else switch (i) { … }</c> 里的 <c>i == K</c>
    /// 穿进了跳转表：case K 直接落进体，查找循环 miss 也直接落进体，体成了 switch 与 switch
    /// 之外那条路共用的一段。共用之后 switch 找不到自己的汇合（体的出口既是 switch 的汇合也是外层
    /// if 的汇合，还不受 switch 支配），外层 if 的弱汇合又被 case K 那条边拉到体的入口，两层都收
    /// 不成。给分发块单独复制一份体，case K 走拷贝、miss 走原块，两层各自的汇合就都回来了。
    /// 体是受入口支配、沿普通边走到不再受支配为止的那段；里面不能有回边、不能带异常边。
    /// </summary>
    private bool TrySwitchThreadRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        dominators ??= BuildDominators(blocks);
        if (!blocks.TryGetValue(entry, out var start)
            || !predecessors.TryGetValue(entry, out var sources)
            || sources.Count(source => IsSwitchDispatch(blocks[source])) != 1
            || sources.Count(source => !IsSwitchDispatch(blocks[source])) == 0
            || StructuredStatementFactory.Terminator(start) is SemanticStatement.Return or SemanticStatement.Throw)
        {
            return false;
        }

        // 回边跳板不是体：复制会把 latch 拆开。
        if (UniqueBranchTarget(start) is { } back
            && dominators.TryGetValue(entry, out var entryDominators)
            && entryDominators.Contains(back))
        {
            return false;
        }

        if (!TryDominatedWorkRegion(blocks, entry, dominators, out var members)
            || members.Length > MaximumSwitchThreadBlocks
            || HasInternalBackEdge(blocks, members, dominators))
        {
            return false;
        }

        var statements = 0;
        var payload = 0;
        foreach (var id in members)
        {
            var block = blocks[id];
            if (HasExceptionEdges(block) || IsSwitchDispatch(block))
            {
                return false;
            }

            statements += block.Statements.Length;
            payload += block.Statements.Count(statement =>
                !StructuredStatementFactory.IsTerminator(statement));
        }

        if (payload == 0 || statements > MaximumSwitchThreadStatements)
        {
            return false;
        }

        region = members;
        return true;
    }

    /// <summary>
    /// clang 的 cross-jumping 也发生在方法中段，不只在收尾处。两颗 if 的四条臂
    /// 两两走到同样的后续，编译器把重复的那两段各留一份，四条臂交叉汇进去。合并之后
    /// 谁也不独占那两段，两颗 if 都找不到能独占的汇合点，整份方法只能摊成 goto。
    ///
    /// 和 epilogue 那一路的差别只在收尾：这段后面还有正文，不以 <c>return</c> 结束，
    /// 所以收到「不再受入口支配」的前沿为止——那正是两条路真正汇合的地方。段内的块
    /// 只能经入口到达，复制回各前驱语义等价。
    ///
    /// 源码本来就有的汇合（<c>if (c) A; else B; 收尾;</c>）由 <see cref="IsIfElseJoin"/>
    /// 放过：那是一颗 if 两臂的必经后缀，拆开只会让代码变难读。
    /// </summary>
    private bool TryCrossJumpRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        dominators ??= BuildDominators(blocks);
        if (!blocks.TryGetValue(entry, out var start)
            || NormalPredecessors(blocks, entry).Count < 2)
        {
            return false;
        }

        if (IsIfElseJoin(blocks, entry, dominators, returnIsSideExit: true))
        {
            return Skip(entry, "if-else 汇合");
        }

        if (IsLoopExitJoin(
                blocks,
                NormalPredecessors(blocks, entry),
                entry,
                dominators))
        {
            return Skip(entry, "循环出口汇合");
        }

        // 回边跳板不是重合段：复制会把一条 latch 拆成多条，循环形状就认不出来了。
        if (UniqueBranchTarget(start) is { } back
            && dominators.TryGetValue(entry, out var entryDominators)
            && entryDominators.Contains(back))
        {
            return Skip(entry, "回边跳板");
        }

        if (!TryDominatedWorkRegion(blocks, entry, dominators, out var members)
            || members.Length > MaximumCrossJumpBlocks
            || HasInternalBackEdge(blocks, members, dominators)
            || JumpsBackOutOf(blocks, members, entry, dominators))
        {
            return Skip(entry, "段太大 / 含环 / 含 latch");
        }

        var statements = 0;
        var payload = 0;
        foreach (var id in members)
        {
            var block = blocks[id];
            if (HasExceptionEdges(block))
            {
                return Skip(entry, $"B{id} 挂着异常边");
            }

            statements += block.Statements.Length;
            payload += block.Statements.Count(statement =>
                !StructuredStatementFactory.IsTerminator(statement));
        }

        // 段里没有载荷就不是重合出来的代码，只是个汇合点：函数天然的单一 return、
        // 空跳板都长这样。复制它们只会把干净的 if/else 拆成一串提前 return。
        if (payload == 0 || statements > MaximumCrossJumpStatements)
        {
            return Skip(entry, payload == 0 ? "没有载荷" : "语句太多");
        }

        region = members;
        return true;
    }

    /// <summary>IL2CPP_TRACE_TAILDUP=2：中段重合段（CrossJump）每个被拒的汇合块及原因。</summary>
    private static readonly bool TraceSkips =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_TAILDUP") == "2";

    private static bool Skip(int entry, string reason)
    {
        if (TraceSkips)
        {
            Console.Error.WriteLine($"[taildup-skip CrossJump] B{entry}：{reason}");
        }

        return false;
    }

    /// <summary>
    /// clang 的 tail merging（cross-jumping）把若干条语义独立的返回路径并成同一段
    /// epilogue：<c>Reset(); return false</c>、<c>UpdateRestLengths(); return</c>、
    /// <c>x0 = 0; ret</c> 都是这样来的。合并之后这段尾巴不再独占任何区域，if 找不到
    /// 汇合点，归约器只能把整份方法摊成 goto——或者让某一条臂独吞尾巴，把另一条臂
    /// 的收尾调用悄悄丢掉。
    ///
    /// 撤销合并（复制回各前驱）是这类形状的通用解，不必逐个形状匹配：尾巴无环、
    /// 叶子全是 <c>return</c>/<c>throw</c>、出边全在段内，复制永远语义等价。
    ///
    /// 只收带载荷的尾巴。光秃 <c>return</c> 是函数天然的单一出口，不是合并产物；
    /// 复制它只会把干净的 if/else 拆成一串提前 return，读起来更差。
    ///
    /// 同样要放过源码本来就有的汇合：<c>if (c) A; else B; 收尾; return;</c> 里的收尾
    /// 是两臂的必经后缀，不是 tail merging 并出来的。判据与工作链共用
    /// <see cref="IsIfElseJoin"/>，不另立形状。
    /// </summary>
    /// <summary>
    /// 挑哪些前驱该拿到自己的一份 epilogue。
    ///
    /// tail merging 常常跨越循环边界：<c>while (…) { … break; }</c> 的两条 break 边和
    /// 「循环根本没进」那条边会并到同一段收尾。给循环内的边复制一份，等于把循环之后的
    /// 代码搬进循环体，do-while 的单出口前提就没了，循环反而归约不出来。所以只撤销
    /// 循环外那一侧，循环内的边继续共享原块。
    ///
    /// 前驱全在循环内时这段收尾就是循环的出口汇合点，一份都不复制。
    /// counted for 的空长度跳过臂和 latch 出口也是这种汇合：拆开 after
    /// 会让两份 ToString 抢同一份 landing，using 整段退回 goto。
    /// </summary>
    /// <param name="regionBlocks">要复制的区域有几块。前驱与尾巴同在一个循环里时只复制一块的：clang 的尾合并（cross-jumping）把各前驱相同的
    /// 直线尾段并成<b>一块</b>公共尾巴，撤销它就是每臂一份那一块；带内部分支的多块区域不是尾合并造出来的，在循环体里抄它只是拿代码量换结构，
    /// 会给循环多出成串的 break / continue 路径（g3 HindiFixer.Fix 一串互不相干的字符判断，抄出 8 块的区域后 206 行涨到 285 行、多出四个标志变量）。</param>
    private List<int> EpilogueSources(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> sources,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        int regionBlocks)
    {
        // 返回常量的光秃 return 是 clang 的尾巴合并（相同的 `return false` 块并成一个）：每个前驱各拿一份，
        // 循环里的也一样——循环里的 `if (…) return false;` 是一条侧出口，不给环添入口、也不改出口形状。
        if (IsBareConstantReturn(blocks[entry]))
        {
            return [.. sources.Skip(1)];
        }

        if (IsLoopExitJoin(blocks, sources, entry, dominators))
        {
            return [];
        }

        var outside = new List<int>();
        var inside = 0;
        var loops = NaturalLoops(blocks, dominators);
        // 本趟从入口走不到的块没有支配信息，它在不在循环里说不清：当成在里面（留原块），不能因为认不出循环就当成离开循环去复制。
        var reachable = ReachableFromEntry(blocks);
        foreach (var source in sources)
        {
            if (!reachable.Contains(source))
            {
                inside++;
                continue;
            }

            if (loops.FirstOrDefault(body => body.Contains(source) && !body.Contains(entry)) is { } enclosing)
            {
                if (TraceSkips)
                {
                    Console.Error.WriteLine(
                        $"[taildup-loop] B{entry} 前驱 B{source} 在不含入口的循环 {{{string.Join(",", enclosing.Order().Select(id => $"B{id}"))}}} 里");
                }

                inside++;
            }
            else if (regionBlocks > 1 && loops.Any(body => body.Contains(source) && body.Contains(entry)))
            {
                if (TraceSkips)
                {
                    Console.Error.WriteLine($"[taildup-loop] B{entry} 前驱 B{source} 与尾巴同在循环里、区域 {regionBlocks} 块：不复制");
                }

                inside++;
            }
            else
            {
                outside.Add(source);
            }
        }

        if (inside > 0)
        {
            // 循环内的边保留原块，循环外的边可以各拿一份。
            return outside;
        }

        return [.. outside.Skip(1)];
    }

    /// <summary>
    /// 各自然循环的体：每条回边 u → h（h 支配 u）圈出 h 加上不经过 h 能走到 u 的块，同一个头的几条回边并成一个循环。
    /// 选前驱时按它判一条边是不是离开循环：前驱在某个循环体里、尾巴入口不在，复制尾巴才是把循环之后的代码搬进循环体。
    /// 尾巴与前驱同在一组循环里时（循环体中段被 clang 尾合并的一段：几个 switch 臂共用的 <c>SetNextStep()</c>，各臂只跳过来），
    /// 复制回各前驱不跨循环边界，出口与回边都不变；以前按「前驱在不在循环里」一刀切，循环体里的尾合并一份都不拆，
    /// 整段循环退回 goto（game_9 Tutorial.TutorialBase：几十层 <c>do { flag = false; … } while (flag)</c>）。尾巴本身不在任何循环里
    /// （epilogue）时与原判据相同。
    /// </summary>
    private List<HashSet<int>> NaturalLoops(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        var predecessors = new Dictionary<int, List<int>>();
        var latches = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values.OrderBy(item => item.Id))
        {
            foreach (var target in NormalTargets(block).Distinct())
            {
                if (!blocks.ContainsKey(target))
                {
                    continue;
                }

                if (!predecessors.TryGetValue(target, out var sources))
                {
                    sources = [];
                    predecessors.Add(target, sources);
                }

                sources.Add(block.Id);
                if (dominators.TryGetValue(block.Id, out var dominating) && dominating.Contains(target))
                {
                    if (!latches.TryGetValue(target, out var tails))
                    {
                        tails = [];
                        latches.Add(target, tails);
                    }

                    tails.Add(block.Id);
                }
            }
        }

        var loops = new List<HashSet<int>>();
        foreach (var (header, tails) in latches.OrderBy(pair => pair.Key))
        {
            var body = new HashSet<int> { header };
            var pending = new Stack<int>();
            foreach (var tail in tails)
            {
                if (body.Add(tail))
                {
                    pending.Push(tail);
                }
            }

            while (pending.TryPop(out var current))
            {
                foreach (var source in predecessors.GetValueOrDefault(current) ?? [])
                {
                    if (body.Add(source))
                    {
                        pending.Push(source);
                    }
                }
            }

            loops.Add(body);
        }

        return loops;
    }

    /// <summary>
    /// 段里有块跳回包住入口的循环头（支配入口的块）：段里含着 latch。复制它会给那个循环多出几条回边，
    /// 循环体被拆成几份 continue 路径，比共享一份更难归约。
    /// </summary>
    private bool JumpsBackOutOf(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        ImmutableArray<int> members,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators) =>
        dominators.TryGetValue(entry, out var entryDominators)
        && members.Any(id =>
            blocks.TryGetValue(id, out var block)
            && NormalTargets(block).Any(target => entryDominators.Contains(target)));

    /// <summary>
    /// 只有一句 <c>return 常量</c> 的块：复制它和原来那条 goto 一样长，复制之后原块常常整块消失，源码就是各处的
    /// <c>return false;</c>。返回局部的不算（真汇合：各臂把不同的值汇进同一个变量，源码就是一个 return）；
    /// 不带值的 <c>return;</c> 也不算（void 方法末尾隐式的那一句，复制它只会把循环的 break 写成 return）。
    /// </summary>
    private static bool IsBareConstantReturn(SemanticBlock block) =>
        block.ExceptionSuccessors.IsDefaultOrEmpty
        && block.Statements is [SemanticStatement.Return { Value: SemanticExpression.Constant }];

    private bool TryEpilogueRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        dominators ??= BuildDominators(blocks);
        if (IsIfElseJoin(blocks, entry, dominators, returnIsSideExit: true)
            || IsLoopExitJoin(
                blocks,
                NormalPredecessors(blocks, entry),
                entry,
                dominators))
        {
            return false;
        }

        var members = new List<int>();
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        var statements = 0;
        var payload = 0;
        var visible = 0;
        var exits = 0;
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current))
            {
                continue;
            }

            if (!blocks.TryGetValue(current, out var block)
                || members.Count >= MaximumEpilogueBlocks
                || HasExceptionEdges(block))
            {
                return false;
            }

            var terminator = StructuredStatementFactory.Terminator(block);
            if (terminator is not SemanticStatement.Return
                and not SemanticStatement.Throw
                and not SemanticStatement.Branch
                and not SemanticStatement.ConditionalBranch)
            {
                return false;
            }

            if (terminator is SemanticStatement.Return or SemanticStatement.Throw)
            {
                exits++;
            }

            members.Add(current);
            statements += block.Statements.Length;
            payload += block.Statements.Count(statement =>
                !StructuredStatementFactory.IsTerminator(statement));
            visible += block.Statements.Count(statement =>
                !StructuredStatementFactory.IsTerminator(statement)
                && !StructuredStatementFactory.IsRenamingCopy(statement)
                && (_epilogueBudget != 0 || StructuredStatementFactory.HasEffect(statement)));
            if (statements > MaximumEpilogueStatements)
            {
                return false;
            }

            foreach (var target in Successors(block))
            {
                // 回到入口就是环；环上的块复制之后语义不再等价。
                if (target == entry)
                {
                    return false;
                }

                pending.Push(target);
            }
        }

        // 段里必须真的收尾（否则不是 epilogue），且必须带载荷（否则是光秃 return）——
        // 例外是返回常量的光秃 return（见 IsBareConstantReturn）。
        if (exits == 0 || members.Count == 0 || payload == 0 && !(members.Count == 1 && IsBareConstantReturn(blocks[entry])))
        {
            return false;
        }

        if (_epilogueBudget is { } budget && visible > budget)
        {
            return false;
        }

        // 确认 epilogue 区域内部完全无环（不仅仅是 target == entry，还包括 entry -> A -> B -> A 这类内部循环）。
        var memberSet = members.ToHashSet();
        if (HasInternalCycle(entry, memberSet, blocks))
        {
            return false;
        }

        region = [.. members];
        return true;
    }

    private bool HasInternalCycle(int entry, HashSet<int> memberSet, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        // 0 = 未访问，1 = 递归栈中（灰），2 = 已完成（黑）
        var color = new Dictionary<int, int>();
        bool Dfs(int id)
        {
            color[id] = 1;
            if (blocks.TryGetValue(id, out var block))
            {
                foreach (var target in Successors(block))
                {
                    if (!memberSet.Contains(target))
                    {
                        continue;
                    }

                    var state = color.GetValueOrDefault(target);
                    if (state == 1 || (state == 0 && Dfs(target)))
                    {
                        return true;
                    }
                }
            }

            color[id] = 2;
            return false;
        }

        return Dfs(entry);
    }

    /// <summary>
    /// 多前驱工作链：<c>if (a || b) { 工作; }</c>、<c>if (w) t(+); else if (s) t(-);</c>
    /// 共用 Translate，以及顺序 <c>if (dirty) alloc</c> 被 il2cpp 复制测试之后共用的 then。
    /// 只复制仍受入口支配的那一段，续流（有人跳过这条链就能走到的块）保持共享。
    ///
    /// 入口可以是条件块：<c>_baseAB = Dist(...); if (flag) …</c> 这种 then 常以比较结尾，
    /// 旧逻辑一见 Conditional 就放弃，两臂会把同一块消费两次。
    /// 但 if-else 汇合之后的续流（<c>dt = Time.deltaTime</c>）也是多前驱，不能当 then 拆：
    /// 拆开后死后支配点被推到更远，内层共享块会二次消费。
    /// 循环里 <c>if (inMid) continue; work;</c> 的 work 前驱是 skip-into，不是 or-arm；
    /// 把它当 then 拆开，死后支配点落到 latch，带越界 throw 的臂就到不了汇合。
    /// skip-into 薄赋值仍由 ThinJoin 处理。
    /// </summary>
    private bool TryWorkChainRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        if (!blocks.TryGetValue(entry, out var start)
            || HasExceptionEdges(start)
            || StructuredStatementFactory.Terminator(start)
                is SemanticStatement.Return
                or SemanticStatement.Throw)
        {
            return false;
        }

        dominators ??= BuildDominators(blocks);
        // 回边跳板（空 latch / i++ 后 goto 头）不是 then 工作链。复制会把一条
        // latch 拆成多条，do-while 就认不出 continue 跳到增量的形状。
        if (UniqueBranchTarget(start) is { } back
            && dominators.TryGetValue(entry, out var entryDom)
            && entryDom.Contains(back))
        {
            return false;
        }

        var sources = NormalPredecessors(blocks, entry);
        if (sources.Count < 2
            || IsLoopExitJoin(blocks, sources, entry, dominators)
            || !IsOrThenFanIn(blocks, sources, entry, dominators)
            || sources.Any(pred => ReachesForward(blocks, entry, pred, dominators)))
        {
            return false;
        }

        // 每个前驱各要一份：单份的大小有上限，抄出来的总量也要有。先做事再跳过来的 switch 各臂（各给 escapedValue 赋值）
        // 汇到同一段收尾时，按前驱复制会把整段收尾抄进每一臂（Newtonsoft WriteEscapedJavaScriptString 一段 10 块的收尾
        // 被抄了 15 份，嵌套 14 层，还代成了 `if ("\\b" == null)`）；而 LLVM 把各 case 的 `Token.Append(c)` 合成一处、
        // 各臂只赋一个字符（SimpleJSON Parse）时，抄回各臂正是源码的样子——两者块图同形，差别只在代价。
        if (IsIfElseJoin(blocks, entry, dominators)
            || !TryDominatedWorkRegion(blocks, entry, dominators, out var members)
            || (sources.Count - 1) * members.Length > MaximumWorkChainBlocks
            || HasInternalBackEdge(blocks, members, dominators)
            || members.Any(id =>
                HasExceptionEdges(blocks[id])
                || NormalTargets(blocks[id]).Any(target =>
                    dominators.TryGetValue(entry, out var entryDom)
                    && entryDom.Contains(target))))
        {
            return false;
        }

        region = members;
        return true;
    }

    /// <summary>
    /// 从入口沿普通边走到「不再受入口支配」的前沿。跳过入口就能到达的块是真续流，
    /// 不能圈进来；圈进来的才是各 then 臂各自该有一份的共享前缀。
    /// </summary>
    private bool TryDominatedWorkRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        var members = new List<int>();
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(entry);
        var statements = 0;
        while (pending.TryDequeue(out var current))
        {
            if (!seen.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (current != entry
                && (!dominators.TryGetValue(current, out var dominated)
                    || !dominated.Contains(entry)))
            {
                continue;
            }

            members.Add(current);
            statements += block.Statements.Length;
            if (members.Count > MaximumWorkChainBlocks
                || statements > MaximumWorkChainStatements)
            {
                return false;
            }

            foreach (var next in NormalTargets(block))
            {
                if (dominators.TryGetValue(current, out var currentDom)
                    && currentDom.Contains(next))
                {
                    continue;
                }

                // 越界 throw 尾巴由 Terminal 模式按前驱拆；圈进工作链只会把体积
                // 撑过预算，顺序 if 共享的 then（newarr + 填表循环）反而复制不成。
                if (TryTerminalRegion(blocks, next, out _))
                {
                    continue;
                }

                pending.Enqueue(next);
            }
        }

        if (members.Count == 0)
        {
            return false;
        }

        // 确认 epilogue 区域内部完全无环（不仅仅是 target == entry，还包括 entry -> A -> B -> A 这类内部循环）。
        var memberSet = members.ToHashSet();
        if (HasInternalCycle(entry, memberSet, blocks))
        {
            return false;
        }

        region = [.. members];
        return true;
    }

    /// <summary>
    /// then 工作链是直线前缀。圈进 foreach / while 会把整段循环复制进各臂，
    /// <c>if (arr != null) for; foreach;</c> 会变成两份 foreach 加 goto。
    /// </summary>
    private bool HasInternalBackEdge(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        ImmutableArray<int> members,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        var region = members.ToHashSet();
        foreach (var id in members)
        {
            if (!blocks.TryGetValue(id, out var block)
                || !dominators.TryGetValue(id, out var dominating))
            {
                continue;
            }

            foreach (var target in NormalTargets(block))
            {
                if (region.Contains(target) && dominating.Contains(target))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 入口是某颗 if 两臂的汇合点（<c>if (c) A; else B; 续流;</c>），不是
    /// <c>if (a || b) 工作</c> 的 then。复制续流会把死后支配点推远。
    /// 越界 throw 是侧出口，不算「跳过了汇合」。
    /// </summary>
    private bool IsIfElseJoin(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        bool returnIsSideExit = false)
    {
        if (ImmediateDominator(dominators, entry) is not { } idom
            || !blocks.TryGetValue(idom, out var head)
            || StructuredStatementFactory.Terminator(head)
                is not SemanticStatement.ConditionalBranch branch)
        {
            return false;
        }

        return AllNormalPathsHit(
                blocks,
                branch.TrueBlock,
                entry,
                dominators,
                returnIsSideExit)
            && AllNormalPathsHit(
                blocks,
                branch.FalseBlock,
                entry,
                dominators,
                returnIsSideExit);
    }

    private int? ImmediateDominator(
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        int id)
    {
        if (!dominators.TryGetValue(id, out var dominated) || dominated.Count <= 1)
        {
            return null;
        }

        return dominated
            .Where(candidate => candidate != id)
            .OrderByDescending(candidate =>
                dominators.TryGetValue(candidate, out var set) ? set.Count : 0)
            .ThenBy(candidate => candidate)
            .Select(candidate => (int?)candidate)
            .FirstOrDefault();
    }

    /// <summary>
    /// 从 <paramref name="start"/> 沿普通边走，每一条前向路径都要撞上
    /// <paramref name="join"/>。抛异常是侧出口。只剩回边的路径等于提前离开钻石，
    /// 不能算「必经汇合」——否则循环里共享的 then（<c>x = 0</c>）会被误判成
    /// if-else 续流，复制不成。
    ///
    /// <paramref name="returnIsSideExit"/>：判断一段收尾是不是两臂的必经后缀时，
    /// <c>if (blocked) return;</c> 这条提前退出根本走不到收尾，和抛异常一样是侧出口。
    /// 但「先做了自己的收尾再 return」不是侧出口——那条路径已经自己收了尾，说明这段
    /// 尾巴不是必经后缀，而是 tail merging 并出来的。所以沿路累计载荷：光秃退出放过，
    /// 带载荷退出判否。工作链复制不开这个开关：那里「臂以 return 收尾」正是要拆的形状。
    /// </summary>
    private bool AllNormalPathsHit(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int join,
        IReadOnlyDictionary<int, HashSet<int>> dominators,
        bool returnIsSideExit = false)
    {
        if (start == join)
        {
            return true;
        }

        var seen = new HashSet<(int Block, bool Payload)>();
        var pending = new Stack<(int Block, bool Payload)>();
        pending.Push((start, false));
        var hit = false;
        // 臂里整个包着的环不算离开钻石——除非汇合块只是一句光秃的常量 return：那是 clang 把各处同样的
        // `return false` 并成的一块，抄回各个前驱不增加代码，也就是源码里每处各写一句。
        var innerLoopsStay = !(blocks.TryGetValue(join, out var joinBlock) && IsBareConstantReturn(joinBlock));
        while (pending.TryPop(out var item))
        {
            var (current, carried) = item;
            if (current == join)
            {
                hit = true;
                continue;
            }

            if (!seen.Add(item) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            var terminator = StructuredStatementFactory.Terminator(block);
            if (terminator is SemanticStatement.Throw)
            {
                continue;
            }

            // 关掉开关时载荷恒为 false，去重键退化成"只按块号"，遍历与原来一致：
            // 工作链与薄汇合复制的判定不能因为多了这个参数而改变。
            var payload = returnIsSideExit
                && (carried
                    || block.Statements.Any(statement =>
                        !StructuredStatementFactory.IsTerminator(statement)));
            if (returnIsSideExit && terminator is SemanticStatement.Return)
            {
                if (payload)
                {
                    return false;
                }

                continue;
            }

            var targets = NormalTargets(block).ToArray();
            if (targets.Length == 0)
            {
                return false;
            }

            var forwarded = false;
            var innerLoop = false;
            foreach (var next in targets)
            {
                if (dominators.TryGetValue(current, out var currentDom)
                    && currentDom.Contains(next))
                {
                    // 回到这一臂自己的环头（臂入口支配它，整个环都在臂里）只是绕回去，环的出口另有路径去撞汇合；
                    // 回到臂外的环头（外层循环的 continue）才是离开了钻石。
                    innerLoop |= innerLoopsStay
                        && dominators.TryGetValue(next, out var headerDom)
                        && headerDom.Contains(start);
                    continue;
                }

                forwarded = true;
                pending.Push((next, payload));
            }

            // 只剩回边、而且回的是臂外的环：这条路径没撞上 join 就离开了钻石，不是 if-else 的必经汇合。
            if (!forwarded && !innerLoop)
            {
                return false;
            }
        }

        return hit;
    }

    private IEnumerable<int> NormalTargets(SemanticBlock block) =>
        StructuredStatementFactory.Terminator(block) switch
        {
            SemanticStatement.Branch direct => [direct.TargetBlock],
            SemanticStatement.ConditionalBranch conditional =>
                [conditional.TrueBlock, conditional.FalseBlock],
            SemanticStatement.IndirectBranch indirect => SwitchTargets(block, indirect),
            _ => []
        };

    /// <summary>
    /// 只看无条件 <c>goto</c> / 条件真假边。调用上的异常边是侧出口，不能当成工作链的后继，
    /// 否则 <c>get_deltaTime()</c> 一类会让整段 then 无法复制。
    /// </summary>
    private int? UniqueBranchTarget(SemanticBlock block) =>
        StructuredStatementFactory.Terminator(block) is SemanticStatement.Branch branch
        && branch.TargetBlock != block.Id
            ? branch.TargetBlock
            : null;

    private List<int> NormalPredecessors(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id)
    {
        var result = new List<int>();
        foreach (var block in blocks.Values.OrderBy(item => item.Id))
        {
            switch (StructuredStatementFactory.Terminator(block))
            {
                case SemanticStatement.Branch direct when direct.TargetBlock == id:
                    result.Add(block.Id);
                    break;
                case SemanticStatement.ConditionalBranch conditional
                    when conditional.TrueBlock == id || conditional.FalseBlock == id:
                    result.Add(block.Id);
                    break;
                case SemanticStatement.IndirectBranch indirect
                    when SwitchTargets(block, indirect).Contains(id):
                    result.Add(block.Id);
                    break;
            }
        }

        return result;
    }

    /// <summary>
    /// 多前驱的薄赋值块（<c>_holdTime = 0; goto 汇合</c>）。内层 if 的假分支常跳进
    /// 外层 else 的同一块，不拆开的话 TryArm 会把这块消费两次，整份方法摊成 goto。
    /// 只复制这一块，后继仍共享。
    /// </summary>
    private bool TryThinJoinBlock(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators,
        out ImmutableArray<int> region)
    {
        region = [];
        dominators ??= BuildDominators(blocks);
        if (!blocks.TryGetValue(entry, out var block)
            || HasExceptionEdges(block)
            || StructuredStatementFactory.Terminator(block) is not SemanticStatement.Branch branch
            || branch.TargetBlock == entry
            || !predecessors.TryGetValue(entry, out var sources)
            || UniqueBranchTarget(block) is { } latch
                && dominators.TryGetValue(entry, out var entryDom)
                && entryDom.Contains(latch)
            || sources.Any(pred => ReachesForward(blocks, entry, pred, dominators))
            || IsIfElseJoin(blocks, entry, dominators)
            || !IsDuplicableJoin(blocks, sources, entry))
        {
            return false;
        }

        var payload = block.Statements
            .Where(statement => statement is not SemanticStatement.Branch)
            .ToArray();
        if (payload.Length is 0 or > 5
            || payload.Any(statement =>
                statement is not SemanticStatement.Assign
                and not SemanticStatement.StoreIntrinsic))
        {
            return false;
        }

        // 一侧是方法调用、一侧跳过调用落到这块：这是 if 之后的续流，不是薄赋值汇合。
        // 复制它会把 `holdTime += dt` 拆进各臂，then 只能靠 goto 去汇合。
        var fat = sources.Count(pred => BlockHasCall(blocks, pred));
        if (fat is > 0 && fat < sources.Count)
        {
            return false;
        }

        region = [entry];
        return true;
    }

    private bool IsDuplicableJoin(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> sources,
        int entry) =>
        sources.Any(pred => IsSkipInto(blocks, pred, entry))
        || sources.Count >= 2
            && sources.All(pred => IsUnconditionalJumpTo(blocks, pred, entry));

    /// <summary>
    /// 前驱只要是无条件跳进汇合即可。il2cpp 常在 <c>_holdTime = 0</c> 旁边留下
    /// store / 未知表达式，那些不是第二条工作臂，不该挡住复制。
    /// </summary>
    private bool IsUnconditionalJumpTo(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id,
        int entry) =>
        blocks.TryGetValue(id, out var block)
        && StructuredStatementFactory.Terminator(block) is SemanticStatement.Branch branch
        && branch.TargetBlock == entry;

    /// <summary>
    /// 前驱是空跳板，或条件一侧直达本块、另一侧绕一圈也回到本块——
    /// 也就是 <c>if (c) skip; work; 汇合</c>，不是两条工作臂的真汇合。
    /// </summary>
    private bool IsSkipInto(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int pred,
        int entry,
        bool allowCallOnOtherPath = false,
        IReadOnlyDictionary<int, HashSet<int>>? dominators = null)
    {
        if (!blocks.TryGetValue(pred, out var block))
        {
            return false;
        }

        if (block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch branch
            && branch.TargetBlock == entry)
        {
            return true;
        }

        if (StructuredStatementFactory.Terminator(block)
            is not SemanticStatement.ConditionalBranch conditional)
        {
            return false;
        }

        if (conditional.TrueBlock == entry)
        {
            return ForwardReach(blocks, conditional.FalseBlock, entry, dominators)
                && (allowCallOnOtherPath
                    || !PathHasCall(blocks, conditional.FalseBlock, entry));
        }

        return conditional.FalseBlock == entry
            && ForwardReach(blocks, conditional.TrueBlock, entry, dominators)
            && (allowCallOnOtherPath
                || !PathHasCall(blocks, conditional.TrueBlock, entry));
    }

    /// <summary>
    /// 另一侧若要先做方法调用再回到汇合，那是 <c>if (a || b) 工作; 续流</c> 的 then，
    /// 不是薄赋值 skip-into。复制续流会把 after 拆开，then 反而拆不掉。
    /// </summary>
    private bool PathHasCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int target)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var current))
        {
            if (current == target || !seen.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            if (BlockHasCall(block))
            {
                return true;
            }

            foreach (var next in Successors(block))
            {
                pending.Push(next);
            }
        }

        return false;
    }

    private bool BlockHasCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id) =>
        blocks.TryGetValue(id, out var block) && BlockHasCall(block);

    private bool BlockHasCall(SemanticBlock block) =>
        block.Statements.Any(statement => statement switch
        {
            SemanticStatement.Expression => true,
            SemanticStatement.Assign { Value: SemanticExpression.Call } => true,
            _ => false
        });

    /// <summary>
    /// <c>if (a || b || c) 工作</c> 折叠空跳板之后，每个条件都有一侧直达 then。
    /// 中间那几臂的另一侧还会经过后续条件再进 then——那正是 OR 链，不能因此排除。
    /// 单条条件加一条落入是 <c>if (c) skip; work</c>，由 <see cref="IsSkipInto"/> 处理，
    /// 这里要求至少两条条件臂，或前驱全是无条件跳（跳板还没折完）。
    /// </summary>
    private bool IsOrThenFanIn(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> sources,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators)
    {
        var orArms = 0;
        var jumps = 0;
        foreach (var pred in sources)
        {
            if (IsUnconditionalJumpTo(blocks, pred, entry))
            {
                jumps++;
            }
            else if (IsOrArmInto(blocks, pred, entry, dominators))
            {
                orArms++;
            }
            else
            {
                return false;
            }
        }

        return orArms >= 2 || jumps == sources.Count;
    }

    /// <summary>
    /// 条件恰好一侧进 then。另一侧是否还能走到 then 不重要：OR 链中间臂会，
    /// 最后一臂不会。
    /// </summary>
    private bool IsOrArmInto(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int pred,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>>? dominators = null)
    {
        if (!blocks.TryGetValue(pred, out var block)
            || StructuredStatementFactory.Terminator(block)
                is not SemanticStatement.ConditionalBranch conditional)
        {
            return false;
        }

        if ((conditional.TrueBlock == entry) == (conditional.FalseBlock == entry))
        {
            return false;
        }

        // counted for 的 latch：一侧出循环，另一侧是回边。那是循环出口，不是 OR then。
        var other = conditional.TrueBlock == entry
            ? conditional.FalseBlock
            : conditional.TrueBlock;
        return dominators is null
            || !dominators.TryGetValue(pred, out var predDom)
            || !predDom.Contains(other);
    }

    /// <summary>
    /// 自然循环的 latch：某一后继支配自己，或先经过空 continue 跳板再回到
    /// 支配自己的头。<c>if (i &lt; n) goto hop; hop: goto header</c> 是
    /// clang 给 counted for 编出来的常见形状，不能只认直接回边。
    /// </summary>
    private bool IsLoopLatch(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        if (!blocks.TryGetValue(id, out var block)
            || !dominators.TryGetValue(id, out var dominating))
        {
            return false;
        }

        foreach (var target in NormalTargets(block))
        {
            var current = target;
            for (var hops = 0; hops < 4; hops++)
            {
                if (dominating.Contains(current))
                {
                    return true;
                }

                if (!IsEmptyPayloadBlock(blocks, current)
                    || UniqueBranchTarget(blocks[current]) is not { } next
                    || next == current)
                {
                    break;
                }

                current = next;
            }
        }

        return false;
    }

    /// <summary>
    /// counted for / while 的出口汇合：一边是 latch（或它前面的空跳板），
    /// 另一边是循环没进时的跳过臂。两条无条件跳看起来像 OR then 的跳板，
    /// 复制 after 会把同一段 ToString / Dispose 拆成两份，还共享 landing，
    /// using 再也收不成一段。判据只看回边和空跳，跟 Unity / metadata 无关。
    /// </summary>
    private bool IsLoopExitJoin(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<int> sources,
        int entry,
        IReadOnlyDictionary<int, HashSet<int>> dominators) =>
        sources.Any(source => ComesFromLatch(blocks, source, entry, dominators));

    private bool ComesFromLatch(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int join,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        var seen = new HashSet<int>();
        var current = start;
        var incoming = join;
        while (seen.Add(current))
        {
            if (IsLoopLatch(blocks, current, dominators)
                || IsLatchExitArm(blocks, current, incoming, dominators))
            {
                return true;
            }

            var preds = NormalPredecessors(blocks, current)
                .Where(pred =>
                    IsLoopLatch(blocks, pred, dominators)
                    || IsLatchExitArm(blocks, pred, current, dominators)
                    || IsEmptyPayloadBlock(blocks, pred)
                        && IsUnconditionalJumpTo(blocks, pred, current))
                .ToArray();
            if (preds.Length == 0)
            {
                return false;
            }

            if (preds.Any(pred =>
                    IsLoopLatch(blocks, pred, dominators)
                    || IsLatchExitArm(blocks, pred, current, dominators)))
            {
                return true;
            }

            if (preds.Length != 1)
            {
                return false;
            }

            incoming = current;
            current = preds[0];
        }

        return false;
    }

    /// <summary>
    /// 条件一侧进 <paramref name="join"/>，另一侧是回边。
    /// </summary>
    private bool IsLatchExitArm(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int pred,
        int join,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        if (!blocks.TryGetValue(pred, out var block)
            || StructuredStatementFactory.Terminator(block)
                is not SemanticStatement.ConditionalBranch conditional
            || (conditional.TrueBlock == join) == (conditional.FalseBlock == join)
            || !dominators.TryGetValue(pred, out var predDom))
        {
            return false;
        }

        var other = conditional.TrueBlock == join
            ? conditional.FalseBlock
            : conditional.TrueBlock;
        return predDom.Contains(other);
    }

    private bool IsEmptyPayloadBlock(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id) =>
        blocks.TryGetValue(id, out var block)
        && block.Statements.Length == 1
        && block.Statements[0] is SemanticStatement.Branch;

    private bool ForwardReach(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int target,
        IReadOnlyDictionary<int, HashSet<int>>? dominators) =>
        dominators is null
            ? Reaches(blocks, start, target)
            : ReachesForward(blocks, start, target, dominators);

    /// <summary>
    /// 顺着支配树向下走，不顺着回边。循环下一轮会从头部重新进来，
    /// 不能当成这一颗钻石里「另一臂也到得了」。
    /// </summary>
    private bool ReachesForward(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int target,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        if (start == target)
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var next in Successors(block))
            {
                if (next == target)
                {
                    return true;
                }

                if (dominators.TryGetValue(current, out var dom) && dom.Contains(next))
                {
                    continue;
                }

                pending.Push(next);
            }
        }

        return false;
    }

    /// <summary>
    /// 普通边支配树，根是方法入口，只在入口走得到的块上算（普通边、跳转表 case、LSDA 异常边都算「走得到」）。
    ///
    /// 不能拿「块号最小的无前驱块」当根，也不能把走不到的块算成前驱：折掉的类初始化 / once 标志慢路径
    /// 留着 <c>goto 环体</c>，按它算的话环头不再支配 latch，回边在这里全部隐身，
    /// 「不复制回边跳板」「区域里没有回边」这些守卫一条都不触发，环头和 latch 会被复制给环外前驱，
    /// 可约的循环就这样被复制成多入口。
    ///
    /// 落地点只能由异常边进入，普通前驱为空，支配集只有自己——和原来一样。走不到的块同样只有自己。
    /// </summary>
    private Dictionary<int, HashSet<int>> BuildDominators(
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var ids = ReachableFromEntry(blocks);
        var predecessors = ids.ToDictionary(id => id, _ => new List<int>());
        foreach (var block in blocks.Values.Where(block => ids.Contains(block.Id)))
        {
            switch (StructuredStatementFactory.Terminator(block))
            {
                case SemanticStatement.Branch direct
                    when predecessors.ContainsKey(direct.TargetBlock):
                    predecessors[direct.TargetBlock].Add(block.Id);
                    break;
                case SemanticStatement.ConditionalBranch conditional:
                    if (predecessors.ContainsKey(conditional.TrueBlock))
                    {
                        predecessors[conditional.TrueBlock].Add(block.Id);
                    }

                    if (predecessors.ContainsKey(conditional.FalseBlock))
                    {
                        predecessors[conditional.FalseBlock].Add(block.Id);
                    }

                    break;
                case SemanticStatement.IndirectBranch indirect:
                    foreach (var target in SwitchTargets(block, indirect))
                    {
                        if (predecessors.ContainsKey(target))
                        {
                            predecessors[target].Add(block.Id);
                        }
                    }

                    break;
            }
        }

        var dominators = blocks.Keys.ToDictionary(
            id => id,
            id => ids.Contains(id) && id != _entry ? new HashSet<int>(ids) : new HashSet<int> { id });
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in ids)
            {
                if (id == _entry)
                {
                    continue;
                }

                var sources = predecessors[id];
                HashSet<int> next;
                if (sources.Count == 0)
                {
                    next = [id];
                }
                else
                {
                    next = new HashSet<int>(dominators[sources[0]]);
                    foreach (var source in sources.Skip(1))
                    {
                        next.IntersectWith(dominators[source]);
                    }

                    next.Add(id);
                }

                if (!next.SetEquals(dominators[id]))
                {
                    dominators[id] = next;
                    changed = true;
                }
            }
        }

        return dominators;
    }

    private HashSet<int> ReachableFromEntry(IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(_entry);
        while (pending.TryPop(out var current))
        {
            if (!blocks.TryGetValue(current, out var block) || !seen.Add(current))
            {
                continue;
            }

            foreach (var next in Successors(block))
            {
                pending.Push(next);
            }
        }

        return seen;
    }

    private bool Reaches(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int target)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var next in Successors(block))
            {
                if (next == target)
                {
                    return true;
                }

                pending.Push(next);
            }
        }

        return false;
    }

    /// <summary>
    /// 从 <paramref name="entry"/> 出发的可达闭包必须是一段"抛异常尾巴"：块数与语句数都小，
    /// 每条叶子都以 <c>throw</c> 收尾。
    ///
    /// 刻意不收 <c>return</c> 尾块：正常返回是真汇合点，复制它只会把干净的 if/else 拆成
    /// 一串提前 return，读起来更差。间接分支的后继在语义层看不见，一律拒绝。
    /// </summary>
    private bool TryTerminalRegion(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int entry,
        out ImmutableArray<int> region)
    {
        region = [];
        var members = new List<int>();
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        var statements = 0;
        var entryPads = blocks.TryGetValue(entry, out var entryBlock)
            ? entryBlock.ExceptionSuccessors
            : ImmutableArray<int>.Empty;
        var hasThrow = false;
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current))
            {
                continue;
            }

            if (!blocks.TryGetValue(current, out var block)
                || members.Count >= MaximumRegionBlocks
                || !block.ExceptionSuccessors.SequenceEqual(entryPads))
            {
                return false;
            }

            var terminator = StructuredStatementFactory.Terminator(block);
            if (terminator is not SemanticStatement.Throw
                and not SemanticStatement.Branch
                and not SemanticStatement.ConditionalBranch)
            {
                return false;
            }

            if (terminator is SemanticStatement.Throw)
            {
                hasThrow = true;
            }

            members.Add(current);
            statements += block.Statements.Length;
            if (statements > MaximumRegionStatements)
            {
                return false;
            }

            // 仅沿普通控制流边收集抛异常尾区域，不把 ExceptionSuccessors 指向的 catch/finally 落地点拉入区域。
            foreach (var target in NormalTargets(block))
            {
                if (target == entry)
                {
                    return false;
                }

                pending.Push(target);
            }
        }

        if (!hasThrow)
        {
            return false;
        }

        // 确认抛异常尾区域沿普通控制流边完全无环。
        var memberSet = members.ToHashSet();
        if (HasNormalInternalCycle(entry, memberSet, blocks))
        {
            return false;
        }

        region = [.. members];
        return true;
    }

    private bool HasNormalInternalCycle(int entry, HashSet<int> memberSet, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var color = new Dictionary<int, int>();
        bool Dfs(int id)
        {
            color[id] = 1;
            if (blocks.TryGetValue(id, out var block))
            {
                foreach (var target in NormalTargets(block))
                {
                    if (!memberSet.Contains(target))
                    {
                        continue;
                    }

                    var state = color.GetValueOrDefault(target);
                    if (state == 1 || (state == 0 && Dfs(target)))
                    {
                        return true;
                    }
                }
            }

            color[id] = 2;
            return false;
        }

        return Dfs(entry);
    }

    private SemanticBlock Rewrite(
        SemanticBlock block,
        IReadOnlyDictionary<int, int> mapping) =>
        block with
        {
            Statements = [.. block.Statements.Select(statement => statement switch
            {
                SemanticStatement.Branch direct
                    when mapping.TryGetValue(direct.TargetBlock, out var target) =>
                    direct with { TargetBlock = target },
                SemanticStatement.ConditionalBranch conditional =>
                    conditional with
                    {
                        TrueBlock = mapping.TryGetValue(
                            conditional.TrueBlock,
                            out var whenTrue)
                            ? whenTrue
                            : conditional.TrueBlock,
                        FalseBlock = mapping.TryGetValue(
                            conditional.FalseBlock,
                            out var whenFalse)
                            ? whenFalse
                            : conditional.FalseBlock
                    },
                _ => statement
            })],
            ExceptionSuccessors = [.. block.ExceptionSuccessors.Select(
                target => mapping.TryGetValue(target, out var mapped) ? mapped : target)]
        };
}
