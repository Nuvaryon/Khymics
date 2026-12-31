using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>帧上一段字节的定义是怎么来的。</summary>
public enum FrameDefinitionKind
{
    /// <summary>入口时这段字节里的东西：本方法还没写过（c ≥ 0 是调用方摆的栈传实参，c &lt; 0 没有值）。</summary>
    Entry,

    /// <summary>一条存储指令写进去的值（<see cref="FrameDefinition.Value"/>；成对写的每一路各一条）。</summary>
    Store,

    /// <summary>一次调用把它的结果写在这里（返回值经内存返回，x8 指着这段）。</summary>
    CallResult,

    /// <summary>拿着这段地址的调用、地址流出去之后的调用、经说不清的指针的写：这段字节可能被改了，改成什么不知道。</summary>
    Clobbered,

    /// <summary>一次 memcpy / memmove 把别处的字节原样搬到这里（源在帧上时见 <see cref="FrameContents.CopySourceOf"/>）。</summary>
    Copied,

    /// <summary>一次 memset 把这段填成同一个字节（见 <see cref="FrameContents.FillByteOf"/>）。</summary>
    Filled
}

/// <summary>
/// 按（目的地址, 源地址 / 填充值, 字节数）搬 / 填内存的库函数的一次调用：目的、源各是调用的第几个输入，字节数（是常数时），
/// 字节数是第几个输入（不是字面常数时帧内容自己按「必然等于哪个常数」去定；没有为 -1）。
/// </summary>
public readonly record struct FrameMemoryCall(bool Fills, int Destination, int Source, long? Size, int Count = -1);

/// <summary>帧上 <c>[入口 sp + Start, 入口 sp + End)</c> 的一次定义。</summary>
public sealed record FrameDefinition(int Id, FrameDefinitionKind Kind, SsaOperation? Operation, long Start, long End, SsaValueId? Value);

/// <summary>出参区里调用前现摆的一格：相对调用时 sp 的位移、宽度、写它的存储指令和它是那条指令的第几路、写进去的值。</summary>
public readonly record struct OutgoingStore(long Offset, int Width, SsaOperation Store, int Lane, SsaValueId Value);

/// <summary>一次调用对帧上一段字节做的事（由签名定，见 docs/ORIGIN_ENGINE.md §8）。</summary>
public enum FrameCallEffect
{
    /// <summary>只读（按值传的大结构体的调用方拷贝、<c>in</c>）：不改内容。</summary>
    Reads,

    /// <summary>整段写成这次调用的结果（经 x8 间接返回）。</summary>
    Defines,

    /// <summary>可能改（<c>ref</c> / <c>out</c>、值类型的 this）。被调方只在这次调用期间拿着这个地址。</summary>
    MayWrite,

    /// <summary>
    /// 一列指针（每格 8 字节）：被调方只读这一列，每格里的指针被怎么用另行回答（<c>pointees</c>）。invoker 的 <c>void** args</c> 就是这样——
    /// 每格是一个实参的数据指针，被调方法的形参类型说它只读被指的值还是可能改它。
    /// </summary>
    ReadsPointers
}

/// <summary>
/// 帧模型的底座（docs/ORIGIN_ENGINE.md §8）：帧上字节的到达定义。只读机器 SSA，不看语义层的任何写法。
///
/// <para>谁能写帧（全是平台事实）：</para>
/// <list type="bullet">
/// <item>地址线性形正好是 <c>入口 sp + c</c> 的存储指令：写的就是那几个字节（成对写每一路各一段）。</item>
/// <item>实参寄存器里正好是帧地址的调用：按签名「只读 / 写成结果 / 可能改」那一段（<c>callEffects</c> 回答）；签名答不出的，被调方拿着地址能走到哪里不知道——
/// 整段帧可能被改，而且它可能把地址留下（此后每次调用、每条经外来指针的写都可能改帧）。</item>
/// <item>地址「可能是帧地址」而说不出是哪一格的指针（汇合 / 运算出来的、从可能存着帧地址的格子里读回来的、拿了帧地址的调用返回的）：经它的写可能落在帧上任何地方。</item>
/// <item>除此以外的写（堆对象、静态区、alloca 块 / 动态出参区）碰不到静态帧——除非帧地址已经流到了外面（写进了非帧内存、交给了签名答不出的调用、
/// 作为栈传实参摆进了出参区）。「流出去了」按路径算：流出去之前的调用改不了帧。</item>
/// </list>
///
/// <para>「可能是帧地址」的值集、「流出去了」的程序点、到达定义三者互相依赖：从「没有」起迭代到不动（每一步都只增不减），不收敛就不回答。</para>
///
/// <para>异常边上是调用执行到一半的状态：那次调用确定的写（结果缓冲）在处理器里只算「可能改」。</para>
///
/// <para>查询 <see cref="ReachingAt"/>：一条指令执行之前，某段字节上到达的定义。唯一一条存储就是它的内容（<see cref="StoredValueAt"/>）；
/// 几条是汇合；含 <see cref="FrameDefinitionKind.Clobbered"/> 就是不可知。</para>
/// </summary>
public sealed class FrameContents
{
    private const int MaximumRounds = 24;

    /// <summary>
    /// 调用效果的字节数说不出（按引用传的形参，被指类型的大小不知道）：从那个地址起往上到帧顶都算。
    /// 对象从它的地址往高处长，被调方碰不到地址以下的字节。
    /// </summary>
    public const int UnknownExtent = int.MaxValue;

    /// <summary>为补边界从头再来的次数上限。</summary>
    private const int MaximumRestarts = 3;

    /// <summary>块数 × 原子段数的上限：超过就不分析（不回答），由旧层处理。</summary>
    private const long MaximumWork = 3_000_000;

    private readonly OriginFacts _facts;
    private readonly TargetAbiDescriptor _abi;
    private readonly Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? _callEffects;
    private readonly Func<SsaOperation, int?>? _stackArgumentBytes;
    private readonly Func<SsaOperation, int, bool>? _isNotPassed;
    private readonly Func<SsaOperation, string, bool>? _resultIsNotAnAddress;
    private readonly Func<SsaOperation, MemorySite, bool>? _loadIsNotAnAddress;
    private readonly Func<SsaOperation, FrameMemoryCall?>? _memoryCalls;
    private readonly List<FrameDefinition> _definitions = [];
    private readonly Dictionary<(SsaOperation? Operation, long Start, long End, FrameDefinitionKind Kind), int> _ids = new(new DefinitionKeyComparer());
    private readonly List<long> _boundaries = [];
    private readonly Dictionary<BlockId, State> _entry = [];
    private readonly Dictionary<SsaOperation, Effect> _effects = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<SsaOperation, Lane[]> _lanes = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<SsaOperation, List<(int Input, long Offset, (FrameCallEffect Effect, int Size)? Effect)>> _passed =
        new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<SsaOperation, (long Start, long End)> _windows = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<SsaOperation, HashSet<int>> _notPassed = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<SsaOperation, FrameMemoryCall> _memoryShapes = new(ReferenceEqualityComparer.Instance);

    /// <summary>搬 / 填内存的调用按调用方给的原样（<see cref="_memoryShapes"/> 里的字节数每轮按当时的事实补上）。</summary>
    private readonly Dictionary<SsaOperation, FrameMemoryCall> _memoryDeclared = new(ReferenceEqualityComparer.Instance);

    /// <summary>地址被取走过的帧字节区间 [Start, End)（见 <see cref="IsAddressTaken"/>）。</summary>
    private readonly List<(long Start, long End)> _taken = [];

    /// <summary>「整段帧可能被改」的那些定义（签名答不出的调用、地址流出之后的调用 / 写）：内容完全不可知。</summary>
    private readonly HashSet<int> _wild = [];

    /// <summary>根可能等于的静态帧位移（<see cref="TargetSet"/>）；不在表里的根不是帧地址。每轮按上一轮的解从头闭合。</summary>
    private Dictionary<OriginRoot, TargetSet> _rootTargets = [];

    /// <summary>必然等于 <c>入口 sp + c</c> 的根（汇合的各路都是它、从只存过它的帧格里读回来的）：c。每轮按上一轮的解重算。</summary>
    private Dictionary<OriginRoot, long> _exactRoots = [];

    /// <summary>必然等于某个常数的根（汇合的各路都是它、从只存过它的帧格里读回来的）：那个常数，按根自己的宽度符号扩展。每轮按上一轮的解重算。</summary>
    private Dictionary<OriginRoot, long> _constantRoots = [];

    /// <summary>
    /// 起步的那一份解（见 <see cref="Iterate"/>）：只算确定的写，说不清的作用（可能改、整段可能被改、地址流出）一概先当没有。
    /// 只用来给第一轮的「必然等于什么」「可能指着哪里」做起点，不当结论。
    /// </summary>
    private bool _hopeful;

    private bool _prepared;

    private static readonly bool s_noHopefulStart = Environment.GetEnvironmentVariable("IL2CPP_NO_FRAME_HOPEFUL") == "1";

    /// <summary>地址字面上不是帧地址、却必然落在帧上某一格的读写（经上面那种指针）：它访问的各路字节。每轮重算。</summary>
    private Dictionary<SsaOperation, Lane[]> _exactLanes = new(ReferenceEqualityComparer.Instance);

    /// <summary>搬内存的调用搬进来的内容里可能有的帧地址（按搬的那一刻源上的内容）。每轮从头闭合。</summary>
    private Dictionary<SsaOperation, TargetSet> _copiedTargets = new(ReferenceEqualityComparer.Instance);

    /// <summary>搬 / 填内存的调用落在帧上的目的与源（必然相等的位移；说不出为空）。</summary>
    private readonly Dictionary<SsaOperation, (FrameMemoryCall Call, long? Destination, long? Source)> _memory = new(ReferenceEqualityComparer.Instance);

    /// <summary>经指针的访问要用到、原子段切分里还没有的边界（加进去从头再来）。</summary>
    private readonly SortedSet<long> _extraPoints = [];

    /// <summary>只算数据流（见 <see cref="IndirectReadersOf"/>）：不算「地址流出去之后什么都可能是帧地址」那一层。</summary>
    private bool _flowOnly;
    private Dictionary<OriginRoot, TargetSet>? _flowTargets;
    private HashSet<SsaOperation> _retainedAt = new(ReferenceEqualityComparer.Instance);
    private readonly List<LinearForm> _dynamicStacks = [];
    private readonly Dictionary<int, int[]> _singles = [];
    private bool _frameHolds;
    private bool _dynamicHolds;
    private bool _anyClobber;
    private bool _solvingInProgress;
    private bool _coarsened;
    private bool _solved;
    private Dictionary<BlockId, (List<BlockId> Normal, List<BlockId> Handlers)>? _blockEdges;
    private Dictionary<BlockId, int>? _rpoRank;
    private BlockId[]? _rpoOrder;

    private FrameContents(
        OriginFacts facts,
        Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? callEffects,
        Func<SsaOperation, int?>? stackArgumentBytes,
        Func<SsaOperation, int, bool>? isNotPassed,
        Func<SsaOperation, string, bool>? resultIsNotAnAddress,
        Func<SsaOperation, FrameMemoryCall?>? memoryCalls,
        Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? pointees,
        Func<SsaOperation, MemorySite, bool>? loadIsNotAnAddress)
    {
        _facts = facts;
        _abi = facts.Abi;
        _callEffects = callEffects;
        _stackArgumentBytes = stackArgumentBytes;
        _isNotPassed = isNotPassed;
        _resultIsNotAnAddress = resultIsNotAnAddress;
        _memoryCalls = memoryCalls;
        _pointees = pointees;
        _loadIsNotAnAddress = loadIsNotAnAddress;
    }

    /// <summary>指针列（<see cref="FrameCallEffect.ReadsPointers"/>）里第几格的指针被怎么用：调用、那一列是第几个输入、格在列里的字节位移。</summary>
    private readonly Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? _pointees;

    /// <summary>分析成立（有帧访问、规模在限内、迭代收敛）。不成立时所有查询都答「没有事实」。</summary>
    public bool IsUsable { get; private set; }

    /// <summary>解里有说不清的作用：某处整段帧可能被改，或帧地址可能流到了外面（两样都出自答不出的调用 / 写）。</summary>
    public bool HasUnclearEffects => IsUsable && (_wild.Count > 0 || _retainedAt.Count > 0);

    public IReadOnlyList<FrameDefinition> Definitions => _definitions;

    /// <param name="facts">这个方法的来源事实。</param>
    /// <param name="callEffects">
    /// 一次调用的第 <c>input</c> 个输入是帧地址 <c>入口 sp + offset</c> 时，这次调用对帧做了什么、多少字节
    /// （哪颗寄存器按输入的位置定，见 <see cref="CallSlots"/>）。答不出返回 null。
    /// </param>
    /// <param name="stackArgumentBytes">一次调用的栈传实参占出参区多少字节（由被调方签名定）。答不出返回 null。</param>
    /// <param name="isNotPassed">
    /// 一次调用的第 <c>input</c> 个输入不是它的实参：被调方的机器码不读那颗寄存器（调用点上里面留着的是别的东西——自己的形参、上一句的临时量、
    /// 够远处溢出格的基址）。对帧没有作用，地址也没有交出去。说不出就答 false。
    /// </param>
    /// <param name="resultIsNotAnAddress">
    /// 一次调用之后寄存器 <c>register</c> 里的东西按返回类型不可能是地址（bool / 整数 / 浮点 / 枚举 / 对象引用，或返回类型根本不占这颗寄存器）。
    /// 说不出就答 false。
    /// </param>
    /// <param name="memoryCalls">一次调用是 memcpy / memmove / memset 时它的形状（见 <see cref="FrameMemoryCall"/>）；不是为空。</param>
    /// <param name="pointees">
    /// 一次调用的第 <c>input</c> 个输入是一列指针（<see cref="FrameCallEffect.ReadsPointers"/>）时，列里字节位移 <c>offset</c> 上那一格的指针被怎么用
    /// （只读被指的多少字节 / 可能改多少字节）。答不出返回 null（那一格里若是帧地址，按「交给了说不清的被调方」算）。
    /// </param>
    public static FrameContents Run(
        OriginFacts facts,
        Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? callEffects = null,
        Func<SsaOperation, int?>? stackArgumentBytes = null,
        Func<SsaOperation, int, bool>? isNotPassed = null,
        Func<SsaOperation, string, bool>? resultIsNotAnAddress = null,
        Func<SsaOperation, FrameMemoryCall?>? memoryCalls = null,
        Func<SsaOperation, int, long, (FrameCallEffect Effect, int Size)?>? pointees = null,
        Func<SsaOperation, MemorySite, bool>? loadIsNotAnAddress = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        FrameContents Solved(bool hopeful)
        {
            var extra = new SortedSet<long>();
            for (var attempt = 0; ; attempt++)
            {
                var contents = new FrameContents(facts, callEffects, stackArgumentBytes, isNotPassed, resultIsNotAnAddress, memoryCalls, pointees, loadIsNotAnAddress);
                contents._extraPoints.UnionWith(extra);
                if (!contents.Prepare())
                {
                    return contents;
                }

                contents._prepared = true;

                // 经指针的访问落在哪几个字节上要解到一半才知道：切分里缺它们的边界时加上从头再来（不加也不出错，只是那几格并在一起看）。
                if (contents.Iterate(attempt < MaximumRestarts, hopeful) is not { } missing)
                {
                    return contents;
                }

                extra.UnionWith(missing);
            }
        }

        // 先从乐观的一份起步（见 Iterate）；那样迭代不收敛的，按原来的起步再算一遍。
        if (s_noHopefulStart)
        {
            return Solved(false);
        }

        var first = Solved(true);
        return first.IsUsable || !first._prepared ? first : Solved(false);
    }

    /// <summary>
    /// 迭代到自洽：每一轮按上一轮的解重算「必然等于哪个帧地址」「可能等于哪些帧地址」，再按它们重定各指令的作用、重解到达定义；
    /// 连续两轮事实相同就是自洽（每条事实都由别的事实在它前面那一点成立推出，是执行上的归纳不变式）。不收敛就不回答。
    /// 返回一组边界：切分里缺它们，加上重来；返回 null：结束（成立与否看 <see cref="IsUsable"/>）。
    ///
    /// <para>从哪里起步只决定停在哪一份自洽的解上，不影响解成不成立。从「帧读一概说不清」起步会停在最粗的一份上：
    /// 下标存在帧格里的帧上数组写（<c>帧地址 + 读回来的下标 × 步长</c>）说不出写的是哪一格，就算整段帧可能被改，
    /// 于是存下标的那一格也可能被改，下标更说不出——自己把自己锁死。<paramref name="hopeful"/> 时先按「只有确定的写」解一份当起点，
    /// 之后每轮照常如实重算：站不住的事实一轮轮掉下去，留下的是互相支撑得住的那些（执行中第一处不符的事实只取决于它之前的事实，而那些都成立）。</para>
    /// </summary>
    private SortedSet<long>? Iterate(bool mayRestart, bool hopeful)
    {
        if (hopeful)
        {
            CloseExact();
            CloseTargets();
            _hopeful = true;
            BuildEffects();
            Solve();
        }

        var settled = false;
        Dictionary<OriginRoot, TargetSet>? prevTargets = null;
        Dictionary<OriginRoot, long>? prevExact = null;
        Dictionary<OriginRoot, long>? prevConstants = null;
        for (var round = 0; round < MaximumRounds; round++)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            var targets = _rootTargets;
            var exact = _exactRoots;
            var constants = _constantRoots;
            var copied = _copiedTargets;
            CloseExact();
            CloseTargets();
            if (mayRestart && !_coarsened && MissingPoints() is { Count: > 0 } missing)
            {
                return missing;
            }

            if (round > 0
                && settled
                && SameTargets(targets, _rootTargets)
                && SameExact(exact, _exactRoots)
                && SameExact(constants, _constantRoots)
                && SameCopied(copied, _copiedTargets))
            {
                IsUsable = true;
                return null;
            }

            prevTargets = targets;
            prevExact = exact;
            prevConstants = constants;

            // 起步的那一份到此为止：上面那几步是按它看的，下面如实重算。
            _hopeful = false;
            BuildEffects();
            Solve();
            var earlier = _retainedAt;
            UpdateRetained();
            settled = earlier.SetEquals(_retainedAt);
        }

        if (!hopeful && prevTargets is not null && prevExact is not null && prevConstants is not null)
        {
            // 非乐观模式下仍未收敛时：对未稳定的根放宽为 TargetSet.Any、撤回不稳定的精确等价，再做两趟单调收尾，避免整函数退回不可用。
            var widened = new Dictionary<OriginRoot, TargetSet>();
            foreach (var (root, set) in _rootTargets)
            {
                widened[root] = prevTargets.TryGetValue(root, out var old) && old.Equals(set) ? set : TargetSet.Any;
            }

            foreach (var root in prevTargets.Keys)
            {
                if (!widened.ContainsKey(root))
                {
                    widened[root] = TargetSet.Any;
                }
            }

            _rootTargets = widened;
            _exactRoots = _exactRoots.Where(pair => prevExact.TryGetValue(pair.Key, out var v) && v == pair.Value)
                .ToDictionary(pair => pair.Key, pair => pair.Value);
            _constantRoots = _constantRoots.Where(pair => prevConstants.TryGetValue(pair.Key, out var v) && v == pair.Value)
                .ToDictionary(pair => pair.Key, pair => pair.Value);
            _exactLanes = _exactLanes
                .Where(pair => _facts.SiteOfOperation(pair.Key) is { } s && ExactOf(s.Address) is not null)
                .ToDictionary(pair => pair.Key, pair => pair.Value, (IEqualityComparer<SsaOperation>)ReferenceEqualityComparer.Instance);

            var pinnedAny = widened.Where(pair => pair.Value.IsAny).Select(pair => pair.Key).ToList();
            for (var pass = 0; pass < 2; pass++)
            {
                BuildEffects();
                Solve();
                UpdateRetained();
                var earlierTargets = _rootTargets;
                CloseTargets();
                foreach (var root in pinnedAny)
                {
                    _rootTargets[root] = TargetSet.Any;
                }

                foreach (var (root, set) in earlierTargets)
                {
                    if (set.IsAny)
                    {
                        _rootTargets[root] = TargetSet.Any;
                    }
                }
            }

            IsUsable = true;
            return null;
        }

        // 乐观试探未收敛时交由外层切换至非乐观重算。
        _entry.Clear();
        return null;
    }

    private static bool SameTargets(Dictionary<OriginRoot, TargetSet> left, Dictionary<OriginRoot, TargetSet> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        foreach (var (root, set) in left)
        {
            if (!right.TryGetValue(root, out var other) || !set.Equals(other))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameExact(Dictionary<OriginRoot, long> left, Dictionary<OriginRoot, long> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        foreach (var (root, offset) in left)
        {
            if (!right.TryGetValue(root, out var other) || other != offset)
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameCopied(Dictionary<SsaOperation, TargetSet> left, Dictionary<SsaOperation, TargetSet> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        foreach (var (operation, set) in left)
        {
            if (!right.TryGetValue(operation, out var other) || !set.Equals(other))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// <paramref name="operation"/> 执行之前，帧上 <c>[start, end)</c> 这段字节上到达的定义（按原子段取并，去重）。
    /// 区间超出见过的帧范围的部分、走不到的块、分析不成立时没有定义可报。
    /// </summary>
    public IReadOnlyList<FrameDefinition> ReachingAt(SsaOperation operation, long start, long end)
    {
        if (!IsUsable || Before(operation) is not { } state)
        {
            return [];
        }

        var ids = new SortedSet<int>();
        for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
        {
            if (_boundaries[atom] < end && _boundaries[atom + 1] > start)
            {
                ids.UnionWith(state.Atoms[atom]);
            }
        }

        return [.. ids.Select(id => _definitions[id])];
    }

    /// <summary>
    /// <paramref name="operation"/> 执行之前，<c>[start, end)</c> 这段字节的内容正好是一条存储指令写进去的一颗值（唯一到达、范围正好）：那颗值。
    /// 汇合、部分覆盖、可能被改、入口内容、调用结果都为空。
    /// </summary>
    public SsaValueId? StoredValueAt(SsaOperation operation, long start, long end) =>
        ReachingAt(operation, start, end) is [{ Kind: FrameDefinitionKind.Store, Value: { } value } single] && single.Start == start && single.End == end
            ? value
            : null;

    /// <summary>
    /// 帧上 <c>[start, end)</c> 这一格在整个方法里只被存储指令整格写过、每次存的都是同一颗值（入口时的内容不算）：那颗值。
    /// 有别的东西可能改它（调用、搬内存、经说不清的指针的写）、有只写一部分的、存过不同的值，都为空。与在哪里问无关——
    /// 「这一格是某颗值的溢出格」这件事，写了之后任何位置读它、取它的地址去读，看到的都是那颗值。
    /// </summary>
    public SsaValueId? OnlyValueStoredAt(long start, long end)
    {
        if (!IsUsable || end <= start)
        {
            return null;
        }

        SsaValueId? found = null;
        foreach (var definition in _definitions)
        {
            if (definition.Kind == FrameDefinitionKind.Entry || definition.End <= start || definition.Start >= end)
            {
                continue;
            }

            if (definition is not { Kind: FrameDefinitionKind.Store, Value: { } value }
                || definition.Start != start
                || definition.End != end
                || found is { } known && known != value)
            {
                return null;
            }

            found = value;
        }

        return found;
    }

    private readonly Dictionary<OriginRoot, LinearForm?> _resolved = [];

    /// <summary>
    /// 这颗值的线性形，把里面「从帧上一格 8 字节整格读回来的值」换成那一格里存着的那颗值的线性形（读之前唯一到达的定义是一条正好写这一格的存储；
    /// 存的是 x 寄存器而那颗值是按 32 位定义的，格里是它的零扩展），
    /// 一层层换到底。溢出到帧上再读回的地址（alloca 块的指针、它们的大小）由此和当初算出来的那颗值是同一个线性形——
    /// 读回来的就是存进去的，这是到达定义给的等式，不是猜。换不动的根（内容有几个来源、可能被改、不是整格）原样留着。
    /// </summary>
    public LinearForm Resolve(LinearForm form)
    {
        if (!IsUsable || form.IsConstant)
        {
            return form;
        }

        // 必然是常数的项（哪种宽度的格里读回来的、各路相同的汇合、它们的扩展）换成那个常数；8 字节整格读回来的换成存进去的那颗值的线性形。
        var result = LinearForm.Const(form.Constant, form.Width);
        var replaced = false;
        foreach (var (root, coefficient) in form.Terms)
        {
            var whole = LinearForm.Root(root, form.Width);
            var term = root.Kind is OriginRootKind.Memory or OriginRootKind.Phi or OriginRootKind.SignExtended or OriginRootKind.ZeroExtended
                && Evaluate(whole, _exactRoots, _constantRoots, null, out var held) == 3
                    ? LinearForm.Const(held, form.Width)
                    : form.Width == _abi.PointerBits ? ResolveRoot(root) : null;
            if (term is not null && term.Width != form.Width)
            {
                term = null;
            }

            replaced |= term is not null;
            result = result.Plus((term ?? whole).Times(coefficient));
        }

        return replaced ? result : form;
    }

    private LinearForm? ResolveRoot(OriginRoot root)
    {
        if (root.Kind != OriginRootKind.Memory)
        {
            return null;
        }

        if (_resolved.TryGetValue(root, out var known))
        {
            return known;
        }

        // 先占位：绕回自己的不换。
        _resolved[root] = null;
        LinearForm? result = null;
        var pointerBytes = _abi.PointerSize;
        var pointerBits = _abi.PointerBits;
        if (_facts.LoadOf(root.Value) is { } site
            && LanesOf(site.Operation) is { } lanes
            && Array.FindIndex(lanes, lane => lane.Value == root.Value) is >= 0 and var index
            && lanes[index].End - lanes[index].Start == pointerBytes
            && StoredValueAt(site.Operation, lanes[index].Start, lanes[index].End) is { } stored
            && _facts.Method.Values.TryGetValue(stored, out var described)
            && described.Width <= pointerBits
            && _facts.FormAs(stored, pointerBits) is { Width: var innerWidth } inner
            && innerWidth == pointerBits)
        {
            result = Resolve(inner);
        }

        _resolved[root] = result;
        return result;
    }

    /// <summary>
    /// 帧上 <c>[start, end)</c> 这段里有字节的地址被取走过：作为值写进了内存、交给了调用（被调方不读的寄存器不算）、进了汇合或别的运算。
    /// 经那个地址的读看不见（不是地址正好落在这里的读指令），所以落在这段上的写不能因为「后面没有读指令读它」就当成死写。
    /// 与路径、先后无关（保守）。
    /// </summary>
    public bool IsAddressTaken(long start, long end) =>
        end > start && _taken.Any(range => range.Start < end && start < range.End);

    private void RecordTaken(long start, long size)
    {
        var end = size is > 0 and < UnknownExtent
            ? (start > long.MaxValue - size ? long.MaxValue : start + size)
            : long.MaxValue;
        if (end > start)
        {
            _taken.Add((start, end));
        }
    }

    /// <summary>
    /// 这条读 / 写指令访问的帧字节（每路一段，成对读写按读出 / 存入的值的次序）：地址字面上是 <c>入口 sp + c</c> 的，
    /// 或者经一颗必然等于某个帧地址的指针的（指针是几路相同帧地址的汇合、从只存过那个地址的帧格里读回来的）。落点说不出为空。
    /// </summary>
    public IReadOnlyList<(long Start, long End)>? AccessOf(SsaOperation operation) =>
        IsUsable && LanesOf(operation) is { } lanes ? [.. lanes.Select(lane => (lane.Start, lane.End))] : null;

    /// <summary>这条读 / 写的地址字面上不是帧地址，是经指针落到帧上那一格的（见 <see cref="AccessOf"/>）。</summary>
    public bool IsThroughPointer(SsaOperation operation) => IsUsable && _exactLanes.ContainsKey(operation);

    /// <summary>
    /// 这个地址（线性形）必然等于 <c>入口 sp + c</c>：字面上就是，或者它的根是一颗必然等于某个帧地址的指针（见 <see cref="AccessOf"/>）。
    /// 是 SSA 值上的事实，与在哪里问无关。说不出为空。
    /// </summary>
    public long? ExactAddress(LinearForm address) => IsUsable ? ExactOf(address) : null;

    /// <summary>
    /// 经指针（地址字面上不是 <c>入口 sp + c</c>）做的读里，可能读到 <paramref name="store"/> 这条存储写进帧的字节的那些：
    /// 指针按数据流可能等于的帧地址（汇合 / 选择 / 从存过帧地址的帧格里读回来 / 运算出来的）盖住这条存储写的字节，而且那一点上这条存储的定义还到得了。
    /// 只算数据流，不算「地址流出去之后外来的指针什么都可能指」那层保守——那一层会把落地点里读异常对象的指针也算进来，
    /// 而地址流出去的格子由拿到地址的那次调用负责。
    /// 语义层用它判一条帧上的写是不是死写：经指针的读在语义层不一定认得出读的是哪一格。
    /// </summary>
    public IReadOnlyList<SsaOperation> IndirectReadersOf(SsaOperation store)
    {
        if (!IsUsable)
        {
            return [];
        }

        var written = new List<int>();
        foreach (var (key, id) in _ids)
        {
            if (ReferenceEquals(key.Operation, store) && key.Kind == FrameDefinitionKind.Store)
            {
                written.Add(id);
            }
        }

        if (written.Count == 0)
        {
            return [];
        }

        List<SsaOperation>? result = null;
        foreach (var (reader, visible) in _indirectReads ??= CollectIndirectReads())
        {
            foreach (var id in written)
            {
                if (Array.BinarySearch(visible, id) >= 0)
                {
                    (result ??= []).Add(reader);
                    break;
                }
            }
        }

        return result ?? (IReadOnlyList<SsaOperation>)[];
    }

    /// <summary>
    /// 这次调用拿到的正好是帧地址 <c>入口 sp + offset</c>（实参寄存器里字面上就是它）时，签名说它对那一段做什么、多少字节。
    /// 没拿到这个地址、签名答不出为空。
    /// </summary>
    public (FrameCallEffect Effect, int Size)? EffectAt(SsaOperation call, long offset)
    {
        if (!IsUsable || !_passed.TryGetValue(call, out var passed))
        {
            return null;
        }

        (FrameCallEffect Effect, int Size)? found = null;
        foreach (var (_, at, effect) in passed)
        {
            if (at != offset)
            {
                continue;
            }

            if (effect is null || found is not null && found != effect)
            {
                return null;
            }

            found = effect;
        }

        return found;
    }

    /// <summary>
    /// 可能读到 <paramref name="store"/> 这条存储写进帧的字节的指令：帧上的读（字面上的、经指针的——指针说不出指哪一格的算可能读到任何一格）、
    /// 按签名读得到那一段的调用（按值传的拷贝、ref / in、出参区）、搬内存的源。
    /// 返回 null：有说不清的读者——拿着说不清的帧指针 / 签名答不出的帧地址的调用、地址流出去之后的调用执行时，这条存储写的字节还到得了，谁读了说不出。
    /// </summary>
    public IReadOnlyList<SsaOperation>? ReadersOf(SsaOperation store)
    {
        if (!IsUsable)
        {
            return null;
        }

        var written = new List<int>();
        foreach (var (key, id) in _ids)
        {
            if (ReferenceEquals(key.Operation, store) && key.Kind == FrameDefinitionKind.Store)
            {
                written.Add(id);
            }
        }

        var result = new List<SsaOperation>();
        foreach (var (reader, visible, unknown) in _readers ??= CollectReaders())
        {
            foreach (var id in written)
            {
                if (Array.BinarySearch(visible, id) >= 0)
                {
                    if (unknown)
                    {
                        return null;
                    }

                    result.Add(reader);
                    break;
                }
            }
        }

        return result;
    }

    private List<(SsaOperation Reader, int[] Visible, bool Unknown)>? _readers;

    /// <summary>每条可能读帧的指令、它可能读到的字节上那一点到达的定义号（升序）、它是不是说不清的读者。</summary>
    private List<(SsaOperation Reader, int[] Visible, bool Unknown)> CollectReaders()
    {
        var result = new List<(SsaOperation, int[], bool)>();
        int[] Visible(State state, IEnumerable<(long Start, long End)>? ranges)
        {
            var visible = new SortedSet<int>();
            for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
            {
                if (ranges is null || ranges.Any(range => _boundaries[atom] < range.End && _boundaries[atom + 1] > range.Start))
                {
                    visible.UnionWith(state.Atoms[atom]);
                }
            }

            return [.. visible];
        }

        IEnumerable<(long Start, long End)>? Pointed(SsaValueId pointer, long? size)
        {
            if (ExactOf(pointer) is { } at)
            {
                return [(at, size is { } bytes ? at + bytes : High)];
            }

            var targets = TargetsOf(pointer);
            return targets.IsAny ? null : [.. targets.Offsets.Select(target => (target, size is { } bytes ? target + bytes : High))];
        }

        foreach (var (id, block) in _facts.Method.Blocks)
        {
            if (!_entry.TryGetValue(id, out var entry))
            {
                continue;
            }

            var state = entry.Clone();
            foreach (var operation in block.Operations)
            {
                switch (operation.Opcode)
                {
                    case MachineOpcode.Load when _facts.SiteOfOperation(operation) is { } site:
                        if (LanesOf(operation) is { } lanes)
                        {
                            result.Add((operation, Visible(state, lanes.Select(lane => (lane.Start, lane.End))), false));
                        }
                        else if (FrameOffset(site.Address) is not null)
                        {
                            // 落在帧上、宽度说不清。
                            result.Add((operation, Visible(state, null), false));
                        }
                        else if (!IsDynamic(site.Address) && TargetsOf(site.Address, _rootTargets) is { IsEmpty: false } targets)
                        {
                            result.Add((operation, Visible(state, targets.IsAny || site.Size <= 0 ? null : targets.Offsets.Select(target => (target, target + site.Size))), false));
                        }

                        break;
                    case MachineOpcode.Load:
                        if (operation.Inputs.Any(Tainted))
                        {
                            result.Add((operation, Visible(state, null), false));
                        }

                        break;
                    case MachineOpcode.Call or MachineOpcode.TailCall when _memoryShapes.TryGetValue(operation, out var shape):
                        if (!shape.Fills)
                        {
                            var sourceInput = operation.Inputs[shape.Source];
                            var source = Pointed(sourceInput, shape.Size is > 0 ? shape.Size : null);
                            if (source is null)
                            {
                                if (Tainted(sourceInput) || state.Retained)
                                {
                                    result.Add((operation, Visible(state, null), true));
                                }
                            }
                            else if (source.Any())
                            {
                                result.Add((operation, Visible(state, source), false));
                            }
                            else if (state.Retained)
                            {
                                // 帧地址此前已流出时，源指针目标未知的 memcpy/memmove 可能读到任意流出帧格。
                                result.Add((operation, Visible(state, null), true));
                            }
                        }

                        break;
                    case MachineOpcode.Call or MachineOpcode.TailCall when _effects.TryGetValue(operation, out var effect):
                    {
                        var (reached, _, unclear) = Reach(effect, state);
                        if (effect.ClobbersAll
                            || effect.ClobbersIfRetained && state.Retained
                            || unclear
                            || reached.Any(range => HoldsFrameAddress(state, range.Start, range.End)))
                        {
                            result.Add((operation, Visible(state, null), true));
                        }
                        else if (reached.Count > 0 || effect.Arrays.Count > 0)
                        {
                            // 指针列本身也是被调方读的。
                            reached.AddRange(effect.Arrays.Select(array => (array.Start, array.End)));
                            result.Add((operation, Visible(state, reached), false));
                        }

                        break;
                    }
                    case MachineOpcode.Store or MachineOpcode.Phi:
                        break;
                    default:
                        if (operation.MemoryOutput is not null && operation.Inputs.Any(Tainted))
                        {
                            result.Add((operation, Visible(state, null), true));
                        }

                        break;
                }

                Transfer(operation, state);
            }
        }

        return result;
    }

    private List<(SsaOperation Reader, int[] Visible)>? _indirectReads;

    /// <summary>每条经指针的读可能读到的帧字节上、那一点到达的定义号（升序）。</summary>
    private List<(SsaOperation Reader, int[] Visible)> CollectIndirectReads()
    {
        var flow = _flowTargets ??= FlowTargets();
        var result = new List<(SsaOperation, int[])>();
        foreach (var site in _facts.Sites)
        {
            if (site.IsStore || _lanes.ContainsKey(site.Operation) || FrameOffset(site.Address) is not null || IsDynamic(site.Address))
            {
                continue;
            }

            List<(long Start, long End)> ranges;
            if (_exactLanes.TryGetValue(site.Operation, out var lanes))
            {
                ranges = [.. lanes.Select(lane => (lane.Start, lane.End))];
            }
            else
            {
                var targets = TargetsOf(site.Address, flow);
                if (targets.IsEmpty)
                {
                    continue;
                }

                // 说不出是哪一格（下标寻址、算出来的指针）或宽度不明：帧上哪里都可能。
                ranges = targets.IsAny || site.Size <= 0
                    ? [(Low, High)]
                    : [.. targets.Offsets.Select(target => (target, target + site.Size))];
            }

            if (Before(site.Operation) is not { } state)
            {
                continue;
            }

            var visible = new SortedSet<int>();
            for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
            {
                if (ranges.Any(range => _boundaries[atom] < range.End && _boundaries[atom + 1] > range.Start))
                {
                    visible.UnionWith(state.Atoms[atom]);
                }
            }

            result.Add((site.Operation, [.. visible]));
        }

        return result;
    }

    /// <summary>「可能等于哪些帧地址」只按数据流再闭合一遍（不算地址流出去之后的那层保守），供 <see cref="IndirectReadersOf"/> 用。</summary>
    private Dictionary<OriginRoot, TargetSet> FlowTargets()
    {
        var saved = (_rootTargets, _copiedTargets, _frameHolds, _dynamicHolds);
        _flowOnly = true;
        try
        {
            CloseTargets();
            return _rootTargets;
        }
        finally
        {
            _flowOnly = false;
            (_rootTargets, _copiedTargets, _frameHolds, _dynamicHolds) = saved;
        }
    }

    /// <summary>
    /// 一条「搬进来」的定义（<see cref="FrameDefinitionKind.Copied"/>）的源必然在帧上时：这条定义的起点对应的源位移
    /// （目的与源逐字节对应：目的 <c>Start + i</c> ← 源 <c>返回值 + i</c>，搬的那一刻的内容）。源不在帧上或说不出为空。
    /// </summary>
    public long? CopySourceOf(FrameDefinition definition) =>
        definition is { Kind: FrameDefinitionKind.Copied, Operation: { } call }
        && _memory.TryGetValue(call, out var memory)
        && memory is { Destination: { } to, Source: { } from }
            ? from + (definition.Start - to)
            : null;

    /// <summary>一条「填充」的定义（<see cref="FrameDefinitionKind.Filled"/>）填的那个字节（是常数时）。</summary>
    public byte? FillByteOf(FrameDefinition definition) =>
        definition is { Kind: FrameDefinitionKind.Filled, Operation: { } call }
        && _memory.TryGetValue(call, out var memory)
        && memory.Call.Source >= 0
        && memory.Call.Source < call.Inputs.Length
        && _facts.FormOf(call.Inputs[memory.Call.Source]) is { IsConstant: true, Constant: var fill }
            ? unchecked((byte)fill)
            : null;

    /// <summary>这条读 / 调用执行之前，帧地址是不是已经可能流到了外面（之后外来的指针、被调方都可能碰帧）。</summary>
    public bool IsRetainedBefore(SsaOperation operation) => _retainedAt.Contains(operation);

    /// <summary>
    /// 诊断：这条指令对帧的作用是怎么定的（哪几个输入是帧地址 / 可能是帧地址、按签名答了什么、会不会把地址留下）。没有作用为空。
    /// </summary>
    public string? Explain(SsaOperation operation)
    {
        if (!IsUsable || !_effects.TryGetValue(operation, out var effect))
        {
            return null;
        }

        var parts = new List<string>();
        _passed.TryGetValue(operation, out var exact);
        _notPassed.TryGetValue(operation, out var skipped);
        var slots = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? CallSlots.Registers(operation) : null;
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            if (skipped?.Contains(index) == true)
            {
                continue;
            }

            var name = slots is not null && index < slots.Length
                ? slots[index]
                : _facts.Method.Values.TryGetValue(operation.Inputs[index], out var value) ? value.Variable : "?";
            var position = exact?.FindIndex(item => item.Input == index) ?? -1;
            if (position >= 0)
            {
                var (_, offset, known) = exact![position];
                parts.Add($"{name}=帧{offset:+#;-#;+0}:{(known is { } answer ? $"{answer.Effect}/{answer.Size}" : "签名答不出")}");
            }
            else if (slots is not null && ExactOf(operation.Inputs[index]) is { } pointed)
            {
                parts.Add($"{name}=经指针必是帧{pointed:+#;-#;+0}:{(Answer(operation, index, pointed) is { } answer ? $"{answer.Effect}/{answer.Size}" : "签名答不出")}");
            }
            else if (TargetsOf(operation.Inputs[index]) is { IsEmpty: false } targets)
            {
                parts.Add($"{name}=可能是帧地址{targets}[{_facts.Describe(_facts.FormOf(operation.Inputs[index]))}]");
            }
        }

        if (_memory.TryGetValue(operation, out var memory))
        {
            parts.Add($"{(memory.Call.Fills ? "填" : "搬")}→{(memory.Destination is { } to ? $"帧{to:+#;-#;+0}" : "?")}{(memory.Source is { } from ? $"←帧{from:+#;-#;+0}" : string.Empty)}:{memory.Call.Size?.ToString() ?? "?"}");
        }

        if (effect.ClobbersAll)
        {
            parts.Add("整段可能被改");
        }

        if (effect.Retains)
        {
            parts.Add("地址流出");
        }

        if (_windows.TryGetValue(operation, out var window))
        {
            parts.Add($"出参区[{window.Start:+#;-#;+0},{window.End:+#;-#;+0})");
        }

        return parts.Count == 0 ? null : string.Join(" ", parts);
    }

    private readonly record struct Lane(long Start, long End, SsaValueId? Value);

    /// <summary>
    /// 一颗值可能等于的静态帧位移（相对入口 sp）。空 = 不是帧地址；<see cref="IsAny"/> = 可能是帧上任何地方（说不出是哪一格）。
    /// 「可能」的意思是：要么根本不是帧地址，要么是其中之一。位移太多就并成「任何」。
    /// </summary>
    private sealed class TargetSet : IEquatable<TargetSet>
    {
        private const int Maximum = 8;

        public static readonly TargetSet None = new([], false);

        public static readonly TargetSet Any = new([], true);

        private TargetSet(long[] offsets, bool any)
        {
            Offsets = offsets;
            IsAny = any;
        }

        /// <summary>升序不重复。</summary>
        public long[] Offsets { get; }

        public bool IsAny { get; }

        public bool IsEmpty => !IsAny && Offsets.Length == 0;

        public static TargetSet Of(long offset) => new([offset], false);

        public TargetSet Shift(long delta) =>
            IsAny || Offsets.Length == 0 || delta == 0 ? this : new([.. Offsets.Select(offset => unchecked(offset + delta))], false);

        public TargetSet Union(TargetSet other)
        {
            if (IsAny || other.IsEmpty)
            {
                return this;
            }

            if (other.IsAny || IsEmpty)
            {
                return other;
            }

            var merged = new SortedSet<long>(Offsets);
            merged.UnionWith(other.Offsets);
            return merged.Count == Offsets.Length ? this : merged.Count > Maximum ? Any : new([.. merged], false);
        }

        public bool Equals(TargetSet? other) => other is not null && IsAny == other.IsAny && Offsets.AsSpan().SequenceEqual(other.Offsets);

        public override bool Equals(object? obj) => Equals(obj as TargetSet);

        public override int GetHashCode() => IsAny ? -1 : Offsets.Length;

        public override string ToString() => IsAny ? "{任何}" : "{" + string.Join(",", Offsets.Select(offset => offset.ToString("+#;-#;+0"))) + "}";
    }

    private sealed class Effect
    {
        /// <summary>写进帧的段。Weak：可能写（经可能指着这里的指针、可能改）——旧内容也还可能在。</summary>
        public readonly List<(long Start, long End, FrameDefinitionKind Kind, SsaValueId? Value, bool Weak)> Writes = [];

        /// <summary>被调方读得到的段（按值拷贝、可能改的段、出参区）：里面存着帧地址的话，被调方能顺着走到别的帧格。</summary>
        public readonly List<(long Start, long End)> Checked = [];

        /// <summary>
        /// 交给被调方的指针列（<see cref="FrameCallEffect.ReadsPointers"/>）：这一段每 8 字节一格指针，被调方读这一列；
        /// 格里存着的帧地址各按 <c>pointees</c> 的回答处理（见 <see cref="Reach"/>），不笼统算「存着帧地址的段」。
        /// </summary>
        public readonly List<(long Start, long End, SsaOperation Call, int Input)> Arrays = [];

        public bool ClobbersAll;

        public bool ClobbersIfRetained;

        public bool Retains;
    }

    /// <summary>每个原子段上到达的定义号（升序不重复的数组，按引用共享、写时新建）与「帧地址是否已流出去」。</summary>
    private sealed class State(int[][] atoms, bool retained)
    {
        public readonly int[][] Atoms = atoms;

        public bool Retained = retained;

        public State Clone() => new((int[][])Atoms.Clone(), Retained);
    }

    private long Low => _boundaries[0];

    private long High => _boundaries[^1];

    /// <summary>收集帧访问、调用拿到的帧地址、动态栈指针、出参区窗口，切出原子段。没有帧访问或规模超限返回 false。</summary>
    private bool Prepare()
    {
        var method = _facts.Method;
        var pointerBits = _abi.PointerBits;
        foreach (var value in method.Values.Values)
        {
            if (_abi.IsStackPointerRegister(value.Variable) && value.Width == pointerBits && value.Constant is null)
            {
                var form = _facts.FormOf(value.Id);
                if (_facts.Classify(form).Kind == AddressKind.StackRegion && !_dynamicStacks.Contains(form))
                {
                    _dynamicStacks.Add(form);
                }
            }
        }

        var points = new SortedSet<long>();
        // 出参区到此为止的位移：被本方法读的段、地址被取走的对象（出参区只写不读、没人取它的地址）。
        var anchors = new SortedSet<long>();
        foreach (var site in _facts.Sites)
        {
            if (_facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var offset })
            {
                continue;
            }

            if (site.Size <= 0 || site.Values.Length == 0 || site.Size % site.Values.Length != 0)
            {
                // 宽度说不清的帧访问：读不产生定义；写在 EffectOf 里按「整段帧可能被改」算。
                anchors.Add(offset);
                continue;
            }

            // 成对读写：属性里的宽度是总宽，每一路各占一段。
            var width = site.Size / site.Values.Length;
            var lanes = new Lane[site.Values.Length];
            for (var index = 0; index < lanes.Length; index++)
            {
                lanes[index] = new Lane(offset + (long)index * width, offset + (long)(index + 1) * width, site.Values[index]);
                points.Add(lanes[index].Start);
                points.Add(lanes[index].End);
                if (!site.IsStore)
                {
                    anchors.Add(lanes[index].Start);
                }
            }

            _lanes[site.Operation] = lanes;
        }

        foreach (var block in method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                var site = operation.Opcode is MachineOpcode.Load or MachineOpcode.Store ? _facts.SiteOfOperation(operation) : null;
                var call = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall;
                if (call && _memoryCalls?.Invoke(operation) is { } shape
                    && shape.Destination >= 0
                    && shape.Destination < operation.Inputs.Length
                    && (shape.Fills || shape.Source >= 0 && shape.Source < operation.Inputs.Length))
                {
                    // 搬 / 填内存的库函数：目的与源按（地址, 字节数）读写，不把地址留下。读写的字节不是读写指令访问的，算「地址被取走」。
                    _memoryShapes[operation] = shape;
                    _memoryDeclared[operation] = shape;
                    foreach (var pointer in shape.Fills ? [shape.Destination] : new[] { shape.Destination, shape.Source })
                    {
                        if (FrameOffset(operation.Inputs[pointer]) is { } at)
                        {
                            points.Add(at);
                            if (shape.Size is { } bytes and > 0)
                            {
                                points.Add(at + bytes);
                            }

                            anchors.Add(at);
                            RecordTaken(at, shape.Size is { } bytesTaken and > 0 ? bytesTaken : UnknownExtent);
                        }
                    }

                    continue;
                }

                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    // 被调方的机器码不读的传参寄存器：里面留着什么都没有交出去（帧地址也好、可能是帧地址的指针也好）。
                    if (call && _isNotPassed?.Invoke(operation, index) == true)
                    {
                        (_notPassed.TryGetValue(operation, out var skipped) ? skipped : _notPassed[operation] = []).Add(index);
                        continue;
                    }

                    if (FrameOffset(operation.Inputs[index]) is not { } offset)
                    {
                        continue;
                    }

                    switch (operation.Opcode)
                    {
                        case MachineOpcode.Call or MachineOpcode.TailCall:
                        {
                            var effect = _callEffects?.Invoke(operation, index, offset);
                            if (effect is { Size: <= 0 })
                            {
                                effect = null;
                            }

                            if (!_passed.TryGetValue(operation, out var list))
                            {
                                _passed[operation] = list = [];
                            }

                            list.Add((index, offset, effect));
                            points.Add(offset);
                            if (effect is { Size: < UnknownExtent } known)
                            {
                                points.Add(offset + known.Size);
                            }

                            anchors.Add(offset);
                            RecordTaken(offset, effect is { Size: < UnknownExtent and > 0 } knownSize ? knownSize.Size : UnknownExtent);
                            break;
                        }
                        case MachineOpcode.Store when site is not null && index >= site.Values.Length && _lanes.ContainsKey(operation):
                        case MachineOpcode.Load when site is not null && _lanes.ContainsKey(operation):
                            // 就是这次帧访问的地址：不算取地址。
                            break;
                        case MachineOpcode.Load or MachineOpcode.Store:
                            // 被当成值写进内存，或是一次说不清落点的访问的基址。
                            anchors.Add(offset);
                            RecordTaken(offset, UnknownExtent);
                            break;
                        default:
                            // 线性运算（加减常数、拷贝）出来的还是帧地址，看它自己被怎么用；别的运算把地址变成了说不清的值。
                            if (operation.Outputs.Length == 0 || operation.Outputs.Any(output => FrameOffset(output) is null))
                            {
                                anchors.Add(offset);
                                RecordTaken(offset, UnknownExtent);
                            }

                            break;
                    }
                }

                foreach (var input in operation.PhiInputs)
                {
                    if (FrameOffset(input.Value) is { } joined)
                    {
                        anchors.Add(joined);
                        RecordTaken(joined, UnknownExtent);
                    }
                }
            }
        }

        if (points.Count < 2)
        {
            return false;
        }

        points.UnionWith(_extraPoints);

        // 出参区窗口：调用时 sp 在静态帧上（入口 sp + s）时，被调方读得到的栈传实参在 [s, s + n)。n 由签名定；
        // 答不出时出参区最多到下一个「被读的段 / 被取地址的对象」为止（出参区只写不读、没人取它的地址，局部对象排在它上面）。
        var low = points.Min;
        var high = points.Max;
        foreach (var (call, stack) in _stackAtCalls ??= StackAtCalls())
        {
            long start;
            if (stack is { } pointer)
            {
                if (FrameOffset(_facts.FormOf(pointer)) is not { } offset)
                {
                    // 动态栈指针：出参区在 alloca 之下，经它摆的帧地址在存储处就按「流出去了」算。
                    continue;
                }

                start = offset;
            }
            else
            {
                start = low;
            }

            long end;
            if (_stackArgumentBytes?.Invoke(call) is { } bytes)
            {
                end = start + bytes;
            }
            else
            {
                var above = anchors.GetViewBetween(start, long.MaxValue);
                end = above.Count > 0 ? above.Min : high;
            }

            start = Math.Max(start, low);
            end = Math.Min(end, high);
            if (end > start)
            {
                _windows[call] = (start, end);
                points.Add(start);
                points.Add(end);
            }
        }

        if ((long)method.Blocks.Count * (points.Count - 1) > MaximumWork)
        {
            var maxAtoms = (int)(MaximumWork / Math.Max(1, method.Blocks.Count));
            if (maxAtoms < 1)
            {
                return false;
            }

            var maxPoints = maxAtoms + 1;
            var prioritized = new SortedSet<long> { low, high };
            foreach (var anchor in anchors)
            {
                if (anchor >= low && anchor <= high)
                {
                    prioritized.Add(anchor);
                }
            }

            foreach (var window in _windows.Values)
            {
                if (window.Start >= low && window.Start <= high)
                {
                    prioritized.Add(window.Start);
                }

                if (window.End >= low && window.End <= high)
                {
                    prioritized.Add(window.End);
                }
            }

            if (prioritized.Count <= maxPoints)
            {
                var all = points.ToList();
                var budget = maxPoints - prioritized.Count;
                if (budget > 0 && all.Count > prioritized.Count)
                {
                    var step = Math.Max(1.0, (double)(all.Count - 1) / maxPoints);
                    for (var cursor = step; cursor < all.Count - 1 && prioritized.Count < maxPoints; cursor += step)
                    {
                        prioritized.Add(all[(int)cursor]);
                    }
                }

                points = prioritized;
            }
            else
            {
                var source = prioritized.ToList();
                var reduced = new SortedSet<long> { low, high };
                var interiorBudget = maxPoints - 2;
                if (interiorBudget > 0)
                {
                    for (var i = 0; i < interiorBudget; i++)
                    {
                        var idx = 1 + (int)((long)i * (source.Count - 2) / interiorBudget);
                        reduced.Add(source[idx]);
                    }
                }

                points = reduced;
            }

            _coarsened = true;
        }

        CoalesceTaken();
        _boundaries.AddRange(points);
        return (long)method.Blocks.Count * (_boundaries.Count - 1) <= MaximumWork;
    }

    private void CoalesceTaken()
    {
        if (_taken.Count <= 1)
        {
            return;
        }

        _taken.Sort((left, right) => left.Start != right.Start ? left.Start.CompareTo(right.Start) : left.End.CompareTo(right.End));
        var writeIndex = 0;
        for (var i = 1; i < _taken.Count; i++)
        {
            var current = _taken[i];
            var last = _taken[writeIndex];
            if (current.Start <= last.End)
            {
                _taken[writeIndex] = (last.Start, Math.Max(last.End, current.End));
            }
            else
            {
                _taken[++writeIndex] = current;
            }
        }

        if (writeIndex + 1 < _taken.Count)
        {
            _taken.RemoveRange(writeIndex + 1, _taken.Count - (writeIndex + 1));
        }
    }

    private Dictionary<SsaOperation, SsaValueId?>? _stackAtCalls;

    /// <summary>
    /// 这次调用的出参区里调用前现摆的几格，限 sp 被挪到运行期栈块之下的情形（完全共享泛型的方法先 alloca 再调用：
    /// <c>sub sp, sp, #16</c> 或 <c>str x8, [块底, #-16]!</c> 在最低那块之下再开一小段，实参摆进去）。
    /// 出参区 = <c>[调用时的 sp, 挪之前的栈顶)</c>：调用时那颗 sp 是「另一个栈地址减一个常数」，这段里的写就是给这次调用的栈传实参
    /// （AAPCS64 §6.8.2：寄存器用完之后的实参从 sp 起往上摆）。同一块里从调用往回找到上一次调用为止；一格被写两次的取靠后的那次。
    /// 静态帧上的出参区（sp 没被挪到 alloca 之下）不在此列——那边有逐字节的到达定义；调用时的 sp 说不出、不是这样算出来的为空。
    /// </summary>
    public IReadOnlyList<OutgoingStore>? OutgoingStoresBelowBlocks(SsaOperation call)
    {
        ArgumentNullException.ThrowIfNull(call);
        if (!(_stackAtCalls ??= StackAtCalls()).TryGetValue(call, out var stack)
            || stack is not { } pointer
            || !_facts.BlockOf(call, out var home))
        {
            return null;
        }

        var top = Resolve(_facts.FormOf(pointer));
        var topKind = _facts.Classify(top).Kind;
        var fixedFrame = FrameOffset(top) is not null;
        if (topKind is not (AddressKind.StackRegion or AddressKind.Frame))
        {
            return null;
        }

        // 写进 sp 的那颗值是怎么算出来的：穿过纯拷贝（`mov sp, x10`）找到那条加 / 减。
        var computed = pointer;
        for (var hops = 0; hops < 8 && _facts.DefinitionOf(computed) is ({ Opcode: MachineOpcode.Copy, Inputs: [var source] }, _); hops++)
        {
            computed = source;
        }

        // `sub sp, 栈地址, #n`，或带写回的存储（`stp x21, x8, [sp, #-16]!`：写回的 sp 是这条存储的输出）。
        if (_facts.DefinitionOf(computed) is not var (moved, _)
            || moved.Opcode is not (MachineOpcode.Subtract or MachineOpcode.Add or MachineOpcode.Store))
        {
            return null;
        }

        // 固定帧上（alloca 特化成常数之后）只认本块里在主帧底之下临时压出的出参段（`above` 已在 SP0 之下），不碰函数序言。
        if (fixedFrame && (!_facts.BlockOf(moved, out var movedBlock) || movedBlock != home))
        {
            return null;
        }

        // 挪之前的栈顶：那条指令的操作数里有一个栈地址，正好比挪之后的 sp 高一个正的常数。
        long extent = 0;
        var pointerBits = _abi.PointerBits;
        foreach (var input in moved.Inputs)
        {
            var above = Resolve(_facts.FormOf(input));
            if (above.Width == pointerBits
                && above.Width == top.Width
                && _facts.Classify(above).Kind is AddressKind.StackRegion or AddressKind.Frame
                && (!fixedFrame || FrameOffset(above) is < 0)
                && above.Minus(top) is { IsConstant: true, Constant: > 0 and <= 4096 and var room })
            {
                extent = room;
            }
        }

        if (extent == 0)
        {
            return null;
        }

        var operations = _facts.Method.Blocks[home].Operations;
        var position = operations.IndexOf(call);
        var found = new SortedDictionary<long, OutgoingStore>();
        for (var index = position - 1; index >= 0; index--)
        {
            var operation = operations[index];
            if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
            {
                break;
            }

            if (operation.Opcode != MachineOpcode.Store
                || _facts.SiteOfOperation(operation) is not { Size: > 0, Values.Length: > 0 } site
                || site.Size % site.Values.Length != 0
                || Resolve(site.Address) is not { } resolvedSite
                || resolvedSite.Width != top.Width
                || resolvedSite.Minus(top) is not { IsConstant: true, Constant: var start }
                || start < 0
                || start + site.Size > extent)
            {
                continue;
            }

            var width = site.Size / site.Values.Length;
            for (var lane = 0; lane < site.Values.Length; lane++)
            {
                var offset = start + (long)lane * width;
                // 靠后的写已经记下的那几个字节不再被靠前的写盖。
                if (!found.Values.Any(known => known.Offset < offset + width && offset < known.Offset + known.Width))
                {
                    found[offset] = new OutgoingStore(offset, width, operation, lane, site.Values[lane]);
                }
            }
        }

        return [.. found.Values];
    }

    /// <summary>每次调用时 sp 是哪颗值（那一刻栈顶在哪）：沿块顺着 sp 的定义走；汇合处的 φ 就是块里的一条定义。说不出的为空。</summary>
    private Dictionary<SsaOperation, SsaValueId?> StackAtCalls()
    {
        var method = _facts.Method;
        SsaValueId? entry = null;
        foreach (var value in method.Values.Values)
        {
            if (_abi.IsStackPointerRegister(value.Variable)
                && _facts.DefinitionOf(value.Id) is null
                && _facts.FormOf(value.Id).TrySingleRoot(out var root, out var offset)
                && offset == 0
                && root.Kind == OriginRootKind.EntryStack)
            {
                entry = value.Id;
                break;
            }
        }

        var exits = new Dictionary<BlockId, SsaValueId?>();
        var result = new Dictionary<SsaOperation, SsaValueId?>(ReferenceEqualityComparer.Instance);
        var pending = new SortedSet<int>();
        foreach (var id in method.Blocks.Keys)
        {
            pending.Add(id.Id);
        }

        var maxSteps = Math.Max(16, method.Blocks.Count * 16);
        var steps = 0;
        while (pending.Count > 0 && steps++ < maxSteps)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            var id = new BlockId(pending.Min);
            pending.Remove(id.Id);
            if (!method.Blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var current = id == method.EntryBlock ? entry : null;
            if (current is null)
            {
                // 校验所有已到达前驱的 sp 一致性：若不同前驱带着不同栈深汇合到无 φ 块，保守置 null，不再盲目取第一个非空前驱。
                var agreed = false;
                foreach (var predecessor in block.Predecessors)
                {
                    if (!exits.TryGetValue(predecessor, out var known))
                    {
                        continue;
                    }

                    if (known is null)
                    {
                        current = null;
                        break;
                    }

                    if (!agreed)
                    {
                        current = known;
                        agreed = true;
                    }
                    else if (current != known)
                    {
                        current = null;
                        break;
                    }
                }
            }

            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    result[operation] = current;
                }

                foreach (var output in operation.Outputs)
                {
                    if (method.Values.TryGetValue(output, out var described) && _abi.IsStackPointerRegister(described.Variable))
                    {
                        current = output;
                    }
                }

                // 数据流上死掉的 sp 写（mov sp, x20）：墓碑上记着写进去的那颗值。
                if (_facts.StackPointerWrittenBy(operation) is { } written)
                {
                    current = written;
                }
            }

            if (!exits.TryGetValue(id, out var before) || before != current)
            {
                exits[id] = current;
                foreach (var successor in block.Successors)
                {
                    pending.Add(successor.Id);
                }
            }
        }

        return result;
    }

    /// <summary>值的线性形正好是 <c>入口 sp + c</c>：c；否则为空。</summary>
    private long? FrameOffset(SsaValueId value) =>
        _facts.Method.Values.TryGetValue(value, out var described) && described.Width == _abi.PointerBits && described.Constant is null
            ? FrameOffset(_facts.FormOf(value))
            : null;

    private long? FrameOffset(LinearForm form) =>
        _facts.Classify(form) is { Kind: AddressKind.Frame, Offset: var offset } ? offset : null;

    /// <summary>
    /// 地址落在动态栈区（alloca 块、挪过 sp 之后的出参区）：线性形里整个含着某颗动态 sp 值（<c>入口 sp + c − 运行期的量</c>）。
    /// 那一区在静态帧之下，块内的访问（对象边界之内）碰不到静态帧。<c>入口 sp + c + 下标 × 步长</c>（帧上数组的元素）不含动态 sp，不在此列。
    /// </summary>
    private bool IsDynamic(LinearForm form)
    {
        if (form.Width != _abi.PointerBits)
        {
            return false;
        }

        foreach (var stack in _dynamicStacks)
        {
            var contained = true;
            foreach (var (root, coefficient) in stack.Terms)
            {
                if (!form.Terms.TryGetValue(root, out var found) || found != coefficient)
                {
                    contained = false;
                    break;
                }
            }

            if (contained)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>这条读 / 写访问的帧字节：地址字面上是帧地址的，或（这一轮）经必然等于某个帧地址的指针的。</summary>
    private Lane[]? LanesOf(SsaOperation operation) =>
        _lanes.TryGetValue(operation, out var lanes) ? lanes : _exactLanes.GetValueOrDefault(operation);

    /// <summary>这颗值必然等于 <c>入口 sp + c</c>（字面上就是，或经汇合 / 帧格读回仍然是）：c。</summary>
    private long? ExactOf(SsaValueId value) =>
        _facts.Method.Values.TryGetValue(value, out var described) && described.Width == _abi.PointerBits && described.Constant is null
            ? ExactOf(_facts.FormOf(value))
            : null;

    private long? ExactOf(LinearForm form) =>
        FrameOffset(form) ?? (Evaluate(form, _exactRoots, _constantRoots, null, out var offset) == 1 ? offset : null);

    /// <summary>
    /// 线性形在给定的事实下必然等于什么。0：说不出；1：<c>入口 sp + value</c>；2：还没定（有根既没定下来也没被否掉，只在闭合当中、
    /// <paramref name="refuted"/> 不为空时有）；3：常数 value（按线性形的宽度符号扩展）。
    /// 各项的根换成它必然等于的那个：入口 sp 本身、必然等于帧地址 / 常数的汇合与帧读，以及被扩展的那颗值必然是常数的符号 / 零扩展。
    /// 帧地址只能有一项、系数是 1、64 位；其余各项都得是常数（<c>帧地址 + 下标 × 步长</c> 在下标定下来时就是帧上确定的一格）。
    /// </summary>
    private int Evaluate(
        LinearForm form,
        Dictionary<OriginRoot, long> exact,
        Dictionary<OriginRoot, long> constants,
        HashSet<OriginRoot>? refuted,
        out long value,
        int depth = 0)
    {
        value = form.Constant;
        var frame = false;
        var pending = false;
        foreach (var (root, coefficient) in form.Terms)
        {
            int verdict;
            long held = 0;
            switch (root.Kind)
            {
                case OriginRootKind.EntryStack:
                    verdict = 1;
                    break;
                case OriginRootKind.Phi or OriginRootKind.Memory:
                    verdict = exact.TryGetValue(root, out held) ? 1
                        : constants.TryGetValue(root, out held) ? 3
                        : refuted is null || refuted.Contains(root) ? 0 : 2;
                    break;
                case OriginRootKind.SignExtended or OriginRootKind.ZeroExtended when depth < 8:
                {
                    var source = _facts.FormOf(root.Value);
                    verdict = source.Width > 0 && source.Width < _abi.PointerBits ? Evaluate(source, exact, constants, refuted, out held, depth + 1) : 0;
                    if (verdict == 1)
                    {
                        verdict = 0;
                    }
                    else if (verdict == 3 && root.Kind == OriginRootKind.ZeroExtended)
                    {
                        held &= (1L << source.Width) - 1;
                    }

                    break;
                }
                default:
                    verdict = 0;
                    break;
            }

            switch (verdict)
            {
                case 0:
                    return 0;
                case 2:
                    pending = true;
                    break;
                case 1:
                    if (frame || coefficient != 1 || form.Width != _abi.PointerBits)
                    {
                        return 0;
                    }

                    frame = true;
                    value = unchecked(value + held);
                    break;
                default:
                    value = unchecked(value + coefficient * held);
                    break;
            }
        }

        if (pending)
        {
            return 2;
        }

        if (frame)
        {
            return 1;
        }

        value = LinearForm.Const(value, form.Width).Constant;
        return 3;
    }

    /// <summary>这颗值可能是一个指向静态帧的地址（正好是帧地址的也算）。</summary>
    private bool Tainted(SsaValueId value) => !TargetsOf(value).IsEmpty;

    private bool Tainted(LinearForm form) => !TargetsOf(form, _rootTargets).IsEmpty;

    /// <summary>这颗值可能等于哪些帧地址。</summary>
    private TargetSet TargetsOf(SsaValueId value) =>
        _facts.Method.Values.TryGetValue(value, out var described) && described.Constant is null
            ? TargetsOf(_facts.FormOf(value), _rootTargets)
            : TargetSet.None;

    /// <summary>
    /// 线性形可能等于哪些帧地址：单根、系数 1 的是根的集合整体挪常数；几个根搅在一起的（下标寻址、对齐）只要有一项可能是帧地址，
    /// 结果就是帧上说不清的地方。
    /// </summary>
    private TargetSet TargetsOf(LinearForm form, Dictionary<OriginRoot, TargetSet> roots)
    {
        if (form.IsConstant)
        {
            return TargetSet.None;
        }

        if (form.TrySingleRoot(out var single, out var offset))
        {
            var set = RootTargets(single, form, roots);
            return set.IsEmpty || set.IsAny ? set : form.Width == _abi.PointerBits ? set.Shift(offset) : TargetSet.Any;
        }

        foreach (var (root, _) in form.Terms)
        {
            if (!RootTargets(root, form, roots).IsEmpty)
            {
                return TargetSet.Any;
            }
        }

        return TargetSet.None;
    }

    private TargetSet RootTargets(OriginRoot root, LinearForm within, Dictionary<OriginRoot, TargetSet> roots) =>
        root.Kind switch
        {
            OriginRootKind.EntryStack => IsDynamic(within) ? TargetSet.None : TargetSet.Of(0),
            OriginRootKind.SignExtended or OriginRootKind.ZeroExtended =>
                _facts.Method.Values.TryGetValue(root.Value, out var described)
                && described.Constant is null
                && !TargetsOf(_facts.FormOf(root.Value), roots).IsEmpty
                    ? TargetSet.Any
                    : TargetSet.None,
            _ => roots.GetValueOrDefault(root, TargetSet.None)
        };

    private bool RetainedAt(SsaOperation operation) => !_flowOnly && _retainedAt.Contains(operation);

    /// <summary>
    /// 「必然等于什么」：必然等于哪个帧地址（<see cref="_exactRoots"/>），或必然等于哪个常数（<see cref="_constantRoots"/>）。
    /// 汇合的各路都必然是同一个；从一格帧上读回来、那一刻到达那一格的定义全是整格的存储、存的都必然是同一个
    /// （哪种宽度的格都一样：读回来的就是存进去的；帧地址只在 8 字节的格里）。线性形按这些事实求值（<see cref="Evaluate"/>）：
    /// <c>帧地址 + 下标 × 步长</c> 的下标必然是常数时它就是帧上确定的一格——帧上数组的元素、存在溢出格里的下标与长度都由此定下来。
    /// 环上的值乐观地等别的路先定（循环里绕回来的还是它自己），有一路不是就整个不是。帧格里有什么按上一轮的解看。
    /// 结论同时定出经这种指针的读写访问的是哪几个字节（<see cref="_exactLanes"/>）、搬 / 填内存的调用的字节数（是读回来的常数时）。
    /// </summary>
    private void CloseExact()
    {
        var method = _facts.Method;
        var exact = new Dictionary<OriginRoot, long>();
        var constants = new Dictionary<OriginRoot, long>();
        var refuted = new HashSet<OriginRoot>();

        // 0：说不出；1：必然是 入口 sp + value；2：还没定（在等环上别的值）；3：必然是常数 value。
        int ProbeForm(LinearForm form, out long value) => Evaluate(form, exact, constants, refuted, out value);

        // 这颗值当 width 位用时（存进 width 位的一格、汇合成 width 位的值）。
        int Probe(SsaValueId value, int width, out long held)
        {
            held = 0;
            return method.Values.ContainsKey(value) ? ProbeForm(_facts.FormAs(value, width), out held) : 0;
        }

        // 0：说不出；1：落点已知；2：地址还在等环上别的值。
        int ProbeLanes(MemorySite site, out Lane[]? lanes)
        {
            if (_lanes.TryGetValue(site.Operation, out lanes))
            {
                return 1;
            }

            lanes = null;
            if (FrameOffset(site.Address) is not null
                || site.Size <= 0
                || site.Values.Length == 0
                || site.Size % site.Values.Length != 0)
            {
                return 0;
            }

            var addrVerdict = ProbeForm(site.Address, out var at);
            if (addrVerdict == 2)
            {
                return 2;
            }

            if (addrVerdict != 1)
            {
                return 0;
            }

            var width = site.Size / site.Values.Length;
            lanes = new Lane[site.Values.Length];
            for (var index = 0; index < lanes.Length; index++)
            {
                lanes[index] = new Lane(at + (long)index * width, at + (long)(index + 1) * width, site.Values[index]);
            }

            return 1;
        }

        // 一格帧上那一刻的内容：0 说不清；1 必然是帧地址 value；2 还没定；3 必然是常数 value（按这一格的宽度）。
        int Stored(State state, Lane lane, out long value)
        {
            value = 0;
            var bits = (int)(lane.End - lane.Start) * 8;
            (int Verdict, long Value)? agreed = null;
            var pending = false;
            for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
            {
                if (_boundaries[atom] >= lane.End)
                {
                    break;
                }

                if (_boundaries[atom + 1] <= lane.Start)
                {
                    continue;
                }

                foreach (var id in state.Atoms[atom])
                {
                    var definition = _definitions[id];
                    if (definition is not { Kind: FrameDefinitionKind.Store, Value: { } stored }
                        || definition.Start > lane.Start
                        || definition.End < lane.End)
                    {
                        return 0;
                    }

                    int verdict;
                    long held;
                    if (definition.Start == lane.Start && definition.End == lane.End)
                    {
                        verdict = Probe(stored, bits, out held);
                    }
                    else
                    {
                        var storeBytes = definition.End - definition.Start;
                        if (storeBytes is <= 0 or > 8)
                        {
                            return 0;
                        }

                        var storeBits = (int)storeBytes * 8;
                        verdict = Probe(stored, storeBits, out var rawHeld);
                        if (verdict == 1)
                        {
                            // 帧地址指针不能按子字节切片。
                            return 0;
                        }

                        if (verdict == 3)
                        {
                            var byteShift = _facts.Method.Abi.IsLittleEndian
                                ? (int)(lane.Start - definition.Start)
                                : (int)(definition.End - lane.End);
                            held = LinearForm.Const(unchecked((long)((ulong)rawHeld >> (byteShift * 8))), bits).Constant;
                        }
                        else
                        {
                            held = 0;
                        }
                    }

                    if (verdict == 0 || verdict != 2 && agreed is { } other && other != (verdict, held))
                    {
                        return 0;
                    }

                    if (verdict == 2)
                    {
                        pending = true;
                    }
                    else
                    {
                        agreed = (verdict, held);
                    }
                }
            }

            if (agreed is not { } found)
            {
                return pending ? 2 : 0;
            }

            value = found.Value;
            return found.Verdict;
        }

        // 记下一个根的结论：说不出的否掉（此前乐观定下的也撤掉）；定下来的记一次；还没定的不动。有变化返回 true。
        bool Settle(OriginRoot root, int verdict, long value)
        {
            if (verdict == 0)
            {
                refuted.Add(root);
                exact.Remove(root);
                constants.Remove(root);
                return true;
            }

            if (verdict == 2 || exact.ContainsKey(root) || constants.ContainsKey(root))
            {
                return false;
            }

            (verdict == 1 ? exact : constants)[root] = value;
            return true;
        }

        bool changed;
        do
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            changed = false;
            foreach (var (id, block) in method.Blocks)
            {
                var state = _solved && _entry.TryGetValue(id, out var entry) ? entry.Clone() : null;
                foreach (var operation in block.Operations)
                {
                    switch (operation.Opcode)
                    {
                        case MachineOpcode.Phi:
                            foreach (var output in operation.Outputs)
                            {
                                var root = new OriginRoot(OriginRootKind.Phi, output);
                                if (refuted.Contains(root))
                                {
                                    continue;
                                }

                                var width = method.Values.TryGetValue(output, out var joined) ? joined.Width : 64;
                                (int Verdict, long Value)? agreed = null;
                                var refute = operation.PhiInputs.IsDefaultOrEmpty;
                                if (!refute)
                                {
                                    foreach (var input in operation.PhiInputs)
                                    {
                                        var verdict = Probe(input.Value, width, out var held);
                                        if (verdict == 0 || verdict != 2 && agreed is { } other && other != (verdict, held))
                                        {
                                            refute = true;
                                            break;
                                        }

                                        if (verdict != 2)
                                        {
                                            agreed = (verdict, held);
                                        }
                                    }
                                }

                                changed |= Settle(root, refute ? 0 : agreed?.Verdict ?? 2, agreed?.Value ?? 0);
                            }

                            break;
                        case MachineOpcode.Load:
                        {
                            var site = _facts.SiteOfOperation(operation);
                            Lane[]? lanes = null;
                            var laneVerdict = site is null ? 0 : ProbeLanes(site, out lanes);
                            foreach (var output in operation.Outputs)
                            {
                                var root = new OriginRoot(OriginRootKind.Memory, output);
                                if (refuted.Contains(root))
                                {
                                    continue;
                                }

                                var index = site?.Values.IndexOf(output) ?? -1;
                                var verdict = 0;
                                long value = 0;

                                if (state is not null && laneVerdict == 2 && index >= 0)
                                {
                                    verdict = 2;
                                }
                                else if (state is not null
                                    && laneVerdict == 1
                                    && lanes is not null
                                    && index >= 0
                                    && index < lanes.Length
                                    && method.Values.TryGetValue(output, out var loaded))
                                {
                                    var laneBits = (int)(lanes[index].End - lanes[index].Start) * 8;
                                    if (loaded.Width == laneBits)
                                    {
                                        verdict = Stored(state, lanes[index], out value);
                                    }
                                    else if (loaded.Width > laneBits && laneBits is 8 or 16 or 32)
                                    {
                                        verdict = Stored(state, lanes[index], out value);
                                        if (verdict == 1)
                                        {
                                            verdict = 0;
                                        }
                                        else if (verdict == 3)
                                        {
                                            var mnemonic = site!.Operation.Attributes?.GetValueOrDefault("mnemonic");
                                            var isSigned = string.Equals(site.Operation.Attributes?.GetValueOrDefault("signedness"), "signed", StringComparison.OrdinalIgnoreCase)
                                                || (mnemonic is not null && (mnemonic.StartsWith("ldrs", StringComparison.OrdinalIgnoreCase)
                                                    || string.Equals(mnemonic, "ldpsw", StringComparison.OrdinalIgnoreCase)));
                                            value = isSigned
                                                ? LinearForm.Const(value, loaded.Width).Constant
                                                : LinearForm.Const(value & ((1L << laneBits) - 1), loaded.Width).Constant;
                                        }
                                    }
                                }

                                changed |= Settle(root, verdict, value);
                            }

                            break;
                        }
                    }

                    if (state is not null)
                    {
                        Transfer(operation, state);
                    }
                }
            }
        }
        while (changed);

        _exactRoots = exact;
        _constantRoots = constants;
        var indirect = new Dictionary<SsaOperation, Lane[]>(ReferenceEqualityComparer.Instance);
        foreach (var site in _facts.Sites)
        {
            if (!_lanes.ContainsKey(site.Operation) && ProbeLanes(site, out var lanes) == 1 && lanes is not null)
            {
                indirect[site.Operation] = lanes;
            }
        }

        _exactLanes = indirect;

        // 搬 / 填内存的调用：字节数不是字面常数、却必然等于某个常数（存在帧格里读回来的）时，就是那个常数。
        foreach (var (call, declared) in _memoryDeclared)
        {
            var size = declared.Size;
            if (size is null
                && declared.Count >= 0
                && declared.Count < call.Inputs.Length
                && ProbeForm(_facts.FormOf(call.Inputs[declared.Count]), out var bytes) == 3
                && bytes >= 0)
            {
                size = bytes;
            }

            _memoryShapes[call] = declared with { Size = size };
        }
    }

    /// <summary>
    /// 「可能等于哪些帧地址」从头闭合到不动：汇合 / 选择取各路之并；运算出来的说不清是哪一格；从帧格里读回来的看那一刻到达那一格的定义存的是什么；
    /// 经可能指着帧的指针读回来的看它可能指的那几格；拿了帧地址的调用返回的可能是它拿到的那几个；地址流出去之后从帧外读回来的、调用返回的什么都可能。
    /// 帧格里存着什么按上一轮的解看（第一轮还没有解，乐观地从「没有」起）。
    /// </summary>
    private void CloseTargets()
    {
        var method = _facts.Method;
        _rootTargets = [];
        _copiedTargets = new Dictionary<SsaOperation, TargetSet>(ReferenceEqualityComparer.Instance);
        _frameHolds = false;
        _dynamicHolds = false;

        bool Add(OriginRoot root, TargetSet set)
        {
            if (set.IsEmpty)
            {
                return false;
            }

            var old = _rootTargets.GetValueOrDefault(root, TargetSet.None);
            var merged = old.Union(set);
            if (ReferenceEquals(merged, old))
            {
                return false;
            }

            _rootTargets[root] = merged;
            return true;
        }

        bool changed;
        do
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            changed = false;
            foreach (var (id, block) in method.Blocks)
            {
                var state = _solved && _entry.TryGetValue(id, out var entry) ? entry.Clone() : null;
                foreach (var operation in block.Operations)
                {
                    switch (operation.Opcode)
                    {
                        case MachineOpcode.Phi:
                        {
                            var joined = TargetSet.None;
                            foreach (var input in operation.PhiInputs)
                            {
                                joined = joined.Union(TargetsOf(input.Value));
                            }

                            foreach (var output in operation.Outputs)
                            {
                                changed |= Add(new OriginRoot(OriginRootKind.Phi, output), joined);
                            }

                            break;
                        }
                        case MachineOpcode.Load:
                        {
                            var site = _facts.SiteOfOperation(operation);
                            foreach (var output in operation.Outputs)
                            {
                                changed |= Add(new OriginRoot(OriginRootKind.Memory, output), LoadedTargets(operation, site, output, state));
                            }

                            break;
                        }
                        case MachineOpcode.Store:
                        {
                            var site = _facts.SiteOfOperation(operation);
                            if (site is null ? operation.Inputs.Any(Tainted) : site.Values.Any(Tainted))
                            {
                                if (site is not null && LanesOf(operation) is null && FrameOffset(site.Address) is null && IsDynamic(site.Address))
                                {
                                    changed |= !_dynamicHolds;
                                    _dynamicHolds = true;
                                }
                                else if (site is null || LanesOf(operation) is not null || FrameOffset(site.Address) is not null || Tainted(site.Address))
                                {
                                    changed |= !_frameHolds;
                                    _frameHolds = true;
                                }
                            }

                            break;
                        }
                        case MachineOpcode.Call or MachineOpcode.TailCall:
                        {
                            if (_memoryShapes.TryGetValue(operation, out var shape))
                            {
                                // 搬进来的内容：源在帧上（必然 / 可能的那几格）看那一刻源上存着什么；源在帧外，地址流出去之后才可能搬回一个帧地址。
                                if (!shape.Fills)
                                {
                                    var source = operation.Inputs[shape.Source];
                                    var held = RetainedAt(operation) ? TargetSet.Any : TargetSet.None;
                                    var from = ExactOf(source) is { } at ? TargetSet.Of(at) : TargetsOf(source);
                                    if (from.IsAny)
                                    {
                                        held = held.Union(_frameHolds || !_flowOnly && _anyClobber ? TargetSet.Any : TargetSet.None);
                                    }
                                    else if (state is not null)
                                    {
                                        foreach (var start in from.Offsets)
                                        {
                                            held = held.Union(CellTargets(state, start, shape.Size is { } bytes and > 0 ? start + bytes : High));
                                        }
                                    }

                                    if (!held.IsEmpty)
                                    {
                                        var old = _copiedTargets.GetValueOrDefault(operation, TargetSet.None);
                                        var merged = old.Union(held);
                                        if (!ReferenceEquals(merged, old))
                                        {
                                            _copiedTargets[operation] = merged;
                                            changed = true;
                                        }
                                    }
                                }

                                break;
                            }

                            // 调用之后只有结果寄存器里有值；x0 / x1 里可能是它拿到的帧地址之一（原样带回的指针），按返回类型不可能装地址的不算。
                            // 浮点 / 向量结果寄存器里装的是浮点分量，不是地址。别的 caller-saved 寄存器里是被调方留下的残值，不是谁交出来的东西。
                            var returned = _flowOnly ? TargetSet.None : ReturnedTargets(operation, state);
                            if (!returned.IsEmpty)
                            {
                                foreach (var value in operation.Outputs.Concat(operation.Kills))
                                {
                                    if (method.Values.TryGetValue(value, out var described)
                                        && _abi.IsReturnRegister(described.Variable)
                                        && _abi.IsGeneralPurposeRegister(described.Variable)
                                        && _resultIsNotAnAddress?.Invoke(operation, described.Variable) != true)
                                    {
                                        changed |= Add(new OriginRoot(OriginRootKind.Call, value), returned);
                                    }
                                }
                            }

                            break;
                        }
                        case MachineOpcode.Select:
                        {
                            var either = TargetSet.None;
                            foreach (var input in operation.Inputs)
                            {
                                either = either.Union(TargetsOf(input));
                            }

                            foreach (var output in operation.Outputs)
                            {
                                changed |= Add(new OriginRoot(OriginRootKind.Select, output), either);
                            }

                            break;
                        }
                        default:
                            if (operation.Outputs.Length > 0 && operation.Inputs.Any(Tainted))
                            {
                                foreach (var output in operation.Outputs)
                                {
                                    changed |= Add(new OriginRoot(OriginRootKind.Computed, output), TargetSet.Any);
                                }
                            }

                            break;
                    }

                    if (state is not null)
                    {
                        Transfer(operation, state);
                    }
                }
            }
        }
        while (changed);
    }

    /// <summary>一次调用之后结果寄存器里可能有的帧地址：它拿到的那些（原样带回）、它读得到的帧格里存着的；地址早已流出去、或它拿着说不清的帧指针，就什么都可能。</summary>
    private TargetSet ReturnedTargets(SsaOperation call, State? before)
    {
        if (RetainedAt(call))
        {
            return TargetSet.Any;
        }

        var result = TargetSet.None;
        _notPassed.TryGetValue(call, out var skipped);
        for (var index = 0; index < call.Inputs.Length; index++)
        {
            if (skipped?.Contains(index) != true)
            {
                result = result.Union(TargetsOf(call.Inputs[index]));
            }
        }

        if (result.IsAny)
        {
            return result;
        }

        if (_effects.TryGetValue(call, out var effect))
        {
            if (!result.IsEmpty && (effect.ClobbersAll || effect.Retains))
            {
                return TargetSet.Any;
            }

            // 它读得到的格子（按值拷贝、ref / in、出参区里的栈传实参、指针列和列里指针指着的值）里存着的帧地址也可能被带回来。
            if (before is not null)
            {
                var (reached, _, unclear) = Reach(effect, before);
                if (unclear)
                {
                    return TargetSet.Any;
                }

                foreach (var (start, end) in reached)
                {
                    result = result.Union(CellTargets(before, start, end));
                }

                foreach (var (start, end, _, _) in effect.Arrays)
                {
                    result = result.Union(CellTargets(before, start, end));
                }
            }
        }

        return result;
    }

    /// <summary>这次读读出来的那颗值可能等于哪些帧地址：读的地方可能存着什么。</summary>
    private TargetSet LoadedTargets(SsaOperation operation, MemorySite? site, SsaValueId output, State? before)
    {
        var unclear = _frameHolds || !_flowOnly && _anyClobber ? TargetSet.Any : TargetSet.None;
        if (site is null)
        {
            return operation.Inputs.Any(Tainted) || RetainedAt(operation) ? TargetSet.Any : TargetSet.None;
        }

        var index = site.Values.IndexOf(output);
        if (LanesOf(operation) is { } lanes)
        {
            // 正好读帧上的一段：看这一刻到达它的定义存的是什么（上一轮的解；第一轮还没有解，乐观）。
            return before is not null && index >= 0 && index < lanes.Length ? CellTargets(before, lanes[index].Start, lanes[index].End) : TargetSet.None;
        }

        if (FrameOffset(site.Address) is not null)
        {
            // 落在帧上、宽度说不清：帧上任何一格存着帧地址、或有过说不清的写，就可能读到。
            return unclear;
        }

        if (IsDynamic(site.Address))
        {
            return _dynamicHolds ? TargetSet.Any : TargetSet.None;
        }

        // 帧以外的内存（指针也可能根本没指着帧）：只有帧地址流出去之后才可能读回一个帧地址。
        // 不足指针宽度的标量读装不下栈帧指针；从运行时只读元数据（RGCTX / TypeInfo / MethodInfo / 虚表）读出的指针也不是当前栈帧地址。
        var laneWidth = site.Size > 0 && site.Values.Length > 0 && site.Size % site.Values.Length == 0 ? site.Size / site.Values.Length : 0;
        if (laneWidth > 0 && laneWidth < _abi.PointerSize)
        {
            return TargetSet.None;
        }

        var result = RetainedAt(operation) && _loadIsNotAnAddress?.Invoke(operation, site) != true
            ? TargetSet.Any
            : TargetSet.None;
        var address = TargetsOf(site.Address, _rootTargets);
        if (address.IsEmpty || result.IsAny)
        {
            return result;
        }

        var width = laneWidth;
        if (address.IsAny || width <= 0 || index < 0)
        {
            return unclear;
        }

        if (before is not null)
        {
            foreach (var target in address.Offsets)
            {
                result = result.Union(CellTargets(before, target + (long)index * width, target + (long)(index + 1) * width));
            }
        }

        return result;
    }

    /// <summary>经指针的访问（必然落点、可能落点）用到而切分里还没有的边界。</summary>
    private SortedSet<long> MissingPoints()
    {
        var missing = new SortedSet<long>();
        void Need(long point)
        {
            if (_boundaries.BinarySearch(point) < 0)
            {
                missing.Add(point);
            }
        }

        foreach (var lanes in _exactLanes.Values)
        {
            foreach (var lane in lanes)
            {
                Need(lane.Start);
                Need(lane.End);
            }
        }

        foreach (var site in _facts.Sites)
        {
            if (!site.IsStore
                || LanesOf(site.Operation) is not null
                || FrameOffset(site.Address) is not null
                || IsDynamic(site.Address)
                || site.Size <= 0
                || TargetsOf(site.Address, _rootTargets) is not { IsAny: false, IsEmpty: false } targets)
            {
                continue;
            }

            foreach (var target in targets.Offsets)
            {
                Need(target);
                Need(target + site.Size);
            }
        }

        foreach (var (call, shape) in _memoryShapes)
        {
            foreach (var pointer in shape.Fills ? [shape.Destination] : new[] { shape.Destination, shape.Source })
            {
                if (FrameOffset(call.Inputs[pointer]) is null && ExactOf(call.Inputs[pointer]) is { } at)
                {
                    Need(at);
                    if (shape.Size is { } bytes and > 0)
                    {
                        Need(at + bytes);
                    }
                }
            }
        }

        return missing;
    }

    /// <summary>按当前的事实给每条指令定它对帧的作用。</summary>
    private void BuildEffects()
    {
        _effects.Clear();
        _memory.Clear();
        foreach (var block in _facts.Method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                if (EffectOf(operation) is { } effect)
                {
                    _effects[operation] = effect;
                }
            }
        }
    }

    private (FrameCallEffect Effect, int Size)? Answer(SsaOperation call, int input, long offset) =>
        _callEffects?.Invoke(call, input, offset) is { Size: > 0 } known ? known : null;

    /// <summary>被调方拿到帧地址 <c>入口 sp + offset</c>、签名答的是 <paramref name="known"/>：记进作用。weak：它拿到的不一定是这个地址。</summary>
    private void Hand(Effect effect, long offset, (FrameCallEffect Effect, int Size)? known, bool weak, SsaOperation? call = null, int input = -1)
    {
        // 字节数说不出的：到帧顶为止。
        long End(int size) => size == UnknownExtent ? Math.Max(offset, High) : offset + size;
        switch (known)
        {
            // 指针列：格数说得出、知道是哪次调用的哪个输入才逐格处理；否则就是一段被读的字节（里面的帧地址按说不清算）。
            case (FrameCallEffect.ReadsPointers, var size) when size != UnknownExtent && call is not null && input >= 0:
                effect.Arrays.Add((offset, offset + size, call, input));
                break;
            case (FrameCallEffect.ReadsPointers, var size):
                effect.Checked.Add((offset, End(size)));
                break;
            case (FrameCallEffect.Reads, var size):
                effect.Checked.Add((offset, End(size)));
                break;
            case (FrameCallEffect.Defines, var size) when size != UnknownExtent:
                effect.Writes.Add((offset, offset + size, weak ? FrameDefinitionKind.Clobbered : FrameDefinitionKind.CallResult, null, weak));
                break;
            case (FrameCallEffect.MayWrite or FrameCallEffect.Defines, var size):
                effect.Writes.Add((offset, End(size), FrameDefinitionKind.Clobbered, null, true));
                effect.Checked.Add((offset, End(size)));
                break;
            default:
                // 签名答不出：被调方拿着地址能走到哪里不知道，也可能把它留下。
                effect.ClobbersAll = true;
                effect.Retains = true;
                break;
        }
    }

    private Effect? EffectOf(SsaOperation operation)
    {
        switch (operation.Opcode)
        {
            case MachineOpcode.Store:
            {
                var effect = new Effect();
                var site = _facts.SiteOfOperation(operation);
                if (site is null)
                {
                    // 地址算不出：能不能落在帧上只看输入里有没有可能是帧地址的（或地址已经流出去）。
                    var any = operation.Inputs.Any(Tainted);
                    effect.ClobbersAll = any;
                    effect.ClobbersIfRetained = true;
                    effect.Retains = any;
                    return effect;
                }

                var holds = site.Values.Any(Tainted);
                if (LanesOf(operation) is { } lanes)
                {
                    // 字面上的帧地址，或经必然等于某个帧地址的指针：写的就是那几个字节。
                    foreach (var lane in lanes)
                    {
                        effect.Writes.Add((lane.Start, lane.End, FrameDefinitionKind.Store, lane.Value, false));
                    }
                }
                else if (FrameOffset(site.Address) is not null)
                {
                    // 落在帧上、宽度说不清。
                    effect.ClobbersAll = true;
                }
                else if (IsDynamic(site.Address))
                {
                    // alloca 块 / 动态出参区：碰不到静态帧；写进去的若是帧地址，它就可能作为栈传实参交给下一次调用。
                    effect.Retains = holds;
                }
                else
                {
                    var targets = TargetsOf(site.Address, _rootTargets);
                    var width = site.Size > 0 && site.Values.Length > 0 && site.Size % site.Values.Length == 0 ? site.Size / site.Values.Length : 0;
                    if (targets.IsAny || !targets.IsEmpty && width <= 0)
                    {
                        // 说不出是哪一格的帧指针。
                        effect.ClobbersAll = true;
                    }
                    else
                    {
                        // 可能指着帧上这几格之一：各格可能被写成这颗值（旧内容也还可能在）。
                        foreach (var target in targets.Offsets)
                        {
                            for (var index = 0; index < site.Values.Length; index++)
                            {
                                effect.Writes.Add((target + (long)index * width, target + (long)(index + 1) * width, FrameDefinitionKind.Store, site.Values[index], true));
                            }
                        }

                        // 也可能根本没指着帧（汇合里别的路是堆上的地址）：那就是一次帧外的写。
                        effect.ClobbersIfRetained = true;
                        effect.Retains = holds;
                    }
                }

                return effect;
            }

            case MachineOpcode.Call or MachineOpcode.TailCall:
            {
                if (_memoryShapes.TryGetValue(operation, out var shape))
                {
                    return MemoryEffect(operation, shape);
                }

                var effect = new Effect { ClobbersIfRetained = true };
                _passed.TryGetValue(operation, out var exact);
                _notPassed.TryGetValue(operation, out var skipped);
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    if (skipped?.Contains(index) == true)
                    {
                        continue;
                    }

                    var position = exact?.FindIndex(item => item.Input == index) ?? -1;
                    if (position >= 0)
                    {
                        Hand(effect, exact![position].Offset, exact[position].Effect, false, operation, index);
                    }
                    else if (ExactOf(operation.Inputs[index]) is { } pointed)
                    {
                        // 经指针交出去的、必然是这一格的地址。
                        Hand(effect, pointed, Answer(operation, index, pointed), false, operation, index);
                    }
                    else if (TargetsOf(operation.Inputs[index]) is { IsEmpty: false } targets)
                    {
                        if (targets.IsAny)
                        {
                            // 说不出是哪一格的帧指针交给了调用。
                            effect.ClobbersAll = true;
                            effect.Retains = true;
                        }
                        else
                        {
                            foreach (var target in targets.Offsets)
                            {
                                Hand(effect, target, Answer(operation, index, target), true, operation, index);
                            }
                        }
                    }
                }

                if (_windows.TryGetValue(operation, out var window))
                {
                    effect.Checked.Add(window);
                }

                return effect;
            }

            case MachineOpcode.Load:
                // 获取加载（ldar*/ldax*/ldapr*）与独占加载（ldxr*/ldaxr*/ldxp/ldaxp）建立跨线程同步屏障：
                // 若帧地址已流到帧外，不得跨屏障前传已缓存的栈槽写。
                return operation.Attributes?.ContainsKey("memory-order") == true
                    || operation.Attributes?.ContainsKey("atomic") == true
                    ? new Effect { ClobbersIfRetained = true }
                    : null;

            case MachineOpcode.Phi:
                return null;

            default:
                if (operation.MemoryOutput is null)
                {
                    return null;
                }

                // 别的会写内存的指令（没建模成存储的）：输入里有可能是帧地址的就可能写帧。
                var tainted = operation.Inputs.Any(Tainted);
                return new Effect { ClobbersAll = tainted, ClobbersIfRetained = true, Retains = tainted };
        }
    }

    /// <summary>
    /// memcpy / memmove / memset：目的那几个字节被搬来的内容 / 填充值整段盖掉（字节数是常数、目的必然是帧上那一格时是确定的写）；
    /// 字节数说不出时从目的起往上都可能被改；目的只是「可能」指着帧时各处可能被改。库函数不把地址留下，也不读写别处。
    /// </summary>
    private Effect MemoryEffect(SsaOperation call, FrameMemoryCall shape)
    {
        var effect = new Effect();
        var destination = call.Inputs[shape.Destination];
        var exactDestination = ExactOf(destination);
        long? exactSource = shape.Fills ? null : ExactOf(call.Inputs[shape.Source]);
        _memory[call] = (shape, exactDestination, exactSource);
        var kind = shape.Fills ? FrameDefinitionKind.Filled : FrameDefinitionKind.Copied;
        if (exactDestination is { } to)
        {
            if (shape.Size is { } bytes and > 0)
            {
                effect.Writes.Add((to, to + bytes, kind, null, false));
            }
            else if (shape.Size is null)
            {
                effect.Writes.Add((to, Math.Max(to, High), FrameDefinitionKind.Clobbered, null, true));
            }
        }
        else if (TargetsOf(destination) is { IsEmpty: false } targets)
        {
            if (targets.IsAny)
            {
                effect.ClobbersAll = true;
            }
            else
            {
                foreach (var target in targets.Offsets)
                {
                    effect.Writes.Add((target, shape.Size is { } bytes and > 0 ? target + bytes : Math.Max(target, High), FrameDefinitionKind.Clobbered, null, true));
                }
            }

            // 也可能根本没指着帧：那就是一次帧外的写，搬过去的若是帧地址，地址就流出去了。
            effect.ClobbersIfRetained = true;
            effect.Retains = _copiedTargets.ContainsKey(call);
        }
        else
        {
            // 目的在帧外（堆、静态区、alloca 块）：搬过去的内容里有帧地址，地址就流出去了。
            effect.ClobbersIfRetained = !IsDynamic(_facts.FormOf(destination));
            effect.Retains = _copiedTargets.ContainsKey(call);
        }

        return effect;
    }

    /// <summary>这段字节里可能存着哪些帧地址（存进去的值可能是、搬进来的内容里可能有、内容不可知）。</summary>
    private TargetSet CellTargets(State state, long start, long end)
    {
        var result = TargetSet.None;
        for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
        {
            if (_boundaries[atom] >= end)
            {
                break;
            }

            if (_boundaries[atom + 1] <= start)
            {
                continue;
            }

            foreach (var id in state.Atoms[atom])
            {
                var definition = _definitions[id];
                switch (definition.Kind)
                {
                    case FrameDefinitionKind.Store when definition.Value is { } value:
                        result = result.Union(TargetsOf(value));
                        break;
                    case FrameDefinitionKind.Copied:
                        result = result.Union(_copiedTargets.GetValueOrDefault(definition.Operation!, TargetSet.None));
                        break;
                    case FrameDefinitionKind.Clobbered when _wild.Contains(id):
                        if (!_flowOnly)
                        {
                            return TargetSet.Any;
                        }

                        break;
                    // 签名说得清的写（ref / out / 值类型 this 写被指的那一颗、调用执行到一半的结果缓冲）：写进去的是那个类型的内容，
                    // 被调方手里没有别的帧地址就写不进帧地址。
                    case FrameDefinitionKind.Clobbered or FrameDefinitionKind.CallResult when !_flowOnly && ResultMayHoldFrameAddress(definition.Operation!):
                        return TargetSet.Any;
                }

                if (result.IsAny)
                {
                    return result;
                }
            }
        }

        return result;
    }

    private bool HoldsFrameAddress(State state, long start, long end) => !CellTargets(state, start, end).IsEmpty;

    /// <summary>
    /// 这次调用在这一刻够得着帧上的哪些字节：签名说它读得到的段，加上顺着指针列里每格的帧地址走到的被指的值（读多少、会不会改由 <c>pointees</c> 答）。
    /// <c>Unclear</c>：有一格的指针说不出指着帧上哪里，或被指的值怎么用答不出——那就是把帧地址交给了说不清的被调方。
    /// 返回的 <c>Read</c> 不含指针列自己那几格（里面的帧地址已经逐个算过，不再笼统当「存着帧地址的段」）。
    /// </summary>
    private (List<(long Start, long End)> Read, List<(long Start, long End)> Changed, bool Unclear) Reach(Effect effect, State state)
    {
        var read = new List<(long Start, long End)>(effect.Checked);
        var changed = new List<(long Start, long End)>();
        var pointerSize = _abi.PointerSize;
        foreach (var (start, end, call, input) in effect.Arrays)
        {
            for (var cell = start; cell + pointerSize <= end; cell += pointerSize)
            {
                var targets = CellTargets(state, cell, cell + pointerSize);
                if (targets.IsEmpty)
                {
                    continue;
                }

                if (targets.IsAny)
                {
                    return (read, changed, true);
                }

                switch (_pointees?.Invoke(call, input, cell - start))
                {
                    case (FrameCallEffect.Reads, var size) when size is > 0 and not UnknownExtent:
                        read.AddRange(targets.Offsets.Select(target => (target, target + size)));
                        break;
                    case (FrameCallEffect.MayWrite, var size) when size is > 0 and not UnknownExtent:
                        read.AddRange(targets.Offsets.Select(target => (target, target + size)));
                        changed.AddRange(targets.Offsets.Select(target => (target, target + size)));
                        break;
                    default:
                        return (read, changed, true);
                }
            }
        }

        return (read, changed, false);
    }

    /// <summary>
    /// 一次调用按签名写进帧的内容（经内存返回的结果、经 ref / out 写的那一颗）里可能有帧地址：被调方除了这些签名说得清的帧地址之外
    /// 还拿到了说不清的帧指针 / 签名答不出的帧地址，或地址早已流出去。签名说得清的那几个地址本身不算——托管引用存不进字段
    /// （ref struct 除外，那类调用的返回值 / 其它输入会带出来）；结果里装着指向自身的指针的自引用 C++ 对象也不在此列（托管值类型没有这种布局）。
    /// </summary>
    private bool ResultMayHoldFrameAddress(SsaOperation call) =>
        _retainedAt.Contains(call) || _effects.TryGetValue(call, out var effect) && effect.Retains;

    private void Transfer(SsaOperation operation, State state, bool exceptional = false)
    {
        if (!_effects.TryGetValue(operation, out var effect))
        {
            return;
        }

        if (_hopeful)
        {
            // 起步的那一份：只算确定的写（存储、调用结果、字节数与目的都确定的搬 / 填）。
            foreach (var (start, end, written, value, may) in effect.Writes)
            {
                if (may
                    || written == FrameDefinitionKind.Clobbered
                    || exceptional && written is FrameDefinitionKind.CallResult or FrameDefinitionKind.Copied or FrameDefinitionKind.Filled)
                {
                    continue;
                }

                var id = Definition(operation, start, end, written, written == FrameDefinitionKind.Store ? value : null);
                for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
                {
                    if (_boundaries[atom] < end && _boundaries[atom + 1] > start)
                    {
                        var whole = _boundaries[atom] >= start && _boundaries[atom + 1] <= end;
                        state.Atoms[atom] = whole ? Single(id) : With(state.Atoms[atom], id);
                    }
                }
            }

            return;
        }

        var (reached, changed, unclear) = Reach(effect, state);
        var all = effect.ClobbersAll || effect.ClobbersIfRetained && state.Retained || unclear;
        var retain = effect.Retains || unclear;
        foreach (var (start, end) in reached)
        {
            if (HoldsFrameAddress(state, start, end))
            {
                // 被调方读得到的段里存着帧地址：它能顺着走到别的帧格，也可能把地址留下。
                all = true;
                retain = true;
                break;
            }
        }

        if (all)
        {
            var id = Definition(operation, Low, High, FrameDefinitionKind.Clobbered, null);
            if (_solvingInProgress)
            {
                _anyClobber = true;
            }

            _wild.Add(id);
            for (var atom = 0; atom < state.Atoms.Length; atom++)
            {
                state.Atoms[atom] = With(state.Atoms[atom], id);
            }
        }

        // 顺着指针列走到的、可能被改的值（形参是 ref / out）：旧内容也还可能在。
        foreach (var (start, end) in all ? [] : changed)
        {
            var id = Definition(operation, start, end, FrameDefinitionKind.Clobbered, null);
            if (_solvingInProgress)
            {
                _anyClobber = true;
            }

            for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
            {
                if (_boundaries[atom] < end && _boundaries[atom + 1] > start)
                {
                    state.Atoms[atom] = With(state.Atoms[atom], id);
                }
            }
        }

        foreach (var (start, end, written, value, may) in effect.Writes)
        {
            // 可能改 / 可能写：旧内容也还可能在；确定的写 / 调用结果：只剩它。异常边上调用只执行到一半，它的结果只算可能改。
            var weak = may || written == FrameDefinitionKind.Clobbered || exceptional && written is FrameDefinitionKind.CallResult or FrameDefinitionKind.Copied or FrameDefinitionKind.Filled;
            var kind = weak && written != FrameDefinitionKind.Store ? FrameDefinitionKind.Clobbered : written;
            var id = Definition(operation, start, end, kind, kind == FrameDefinitionKind.Store ? value : null);
            if (_solvingInProgress && kind == FrameDefinitionKind.Clobbered)
            {
                _anyClobber = true;
            }

            for (var atom = 0; atom + 1 < _boundaries.Count; atom++)
            {
                if (_boundaries[atom] >= end)
                {
                    break;
                }

                if (_boundaries[atom + 1] <= start)
                {
                    continue;
                }

                // 只盖住原子段的一部分时，没盖住的那部分旧内容还在。
                var whole = _boundaries[atom] >= start && _boundaries[atom + 1] <= end;
                state.Atoms[atom] = weak || !whole ? With(state.Atoms[atom], id) : Single(id);
            }
        }

        if (retain)
        {
            state.Retained = true;
        }
    }

    private void Solve()
    {
        var method = _facts.Method;
        var atoms = _boundaries.Count - 1;
        _entry.Clear();
        _solved = false;

        // 「整段帧可能被改」的定义按这一轮的作用重记（上一轮有、这一轮没有了的不留）。
        _wild.Clear();
        _anyClobber = false;
        if (!method.Blocks.ContainsKey(method.EntryBlock))
        {
            return;
        }

        _solvingInProgress = true;
        try
        {
            if (_blockEdges is null)
            {
                var builtEdges = new Dictionary<BlockId, (List<BlockId> Normal, List<BlockId> Handlers)>(method.Blocks.Count);
                foreach (var (blockId, blk) in method.Blocks)
                {
                    HashSet<BlockId>? handlerSet = null;
                    foreach (var edge in blk.Edges)
                    {
                        if (edge.Kind == ControlFlowEdgeKind.Exception && edge.Target is { } h)
                        {
                            (handlerSet ??= []).Add(h);
                        }
                    }

                    var normalSet = new HashSet<BlockId>();
                    foreach (var edge in blk.Edges)
                    {
                        if (edge.Kind != ControlFlowEdgeKind.Exception && edge.Target is { } n)
                        {
                            normalSet.Add(n);
                        }
                    }

                    foreach (var successor in blk.Successors)
                    {
                        if (handlerSet is null || !handlerSet.Contains(successor))
                        {
                            normalSet.Add(successor);
                        }
                    }

                    builtEdges[blockId] = ([.. normalSet], handlerSet is null ? [] : [.. handlerSet]);
                }

                // 一次计算并缓存反向后序（RPO），使多轮迭代里的每次 Solve() 均按拓扑数据流序推进，显著减少回边重访。
                var postOrder = new List<BlockId>(method.Blocks.Count);
                var visited = new HashSet<BlockId>();
                var dfs = new Stack<(BlockId Id, int NextIndex, List<BlockId> Succs)>();
                void PushBlock(BlockId startId)
                {
                    if (!visited.Add(startId) || !builtEdges.TryGetValue(startId, out var e))
                    {
                        return;
                    }

                    var succs = e.Handlers.Count == 0 ? e.Normal : [.. e.Normal, .. e.Handlers];
                    dfs.Push((startId, 0, succs));
                }

                PushBlock(method.EntryBlock);
                while (dfs.Count > 0)
                {
                    var top = dfs.Pop();
                    if (top.NextIndex < top.Succs.Count)
                    {
                        dfs.Push((top.Id, top.NextIndex + 1, top.Succs));
                        PushBlock(top.Succs[top.NextIndex]);
                    }
                    else
                    {
                        postOrder.Add(top.Id);
                    }
                }

                postOrder.Reverse();
                var rpoOrder = postOrder.ToArray();
                var rpoRank = new Dictionary<BlockId, int>(rpoOrder.Length);
                for (var i = 0; i < rpoOrder.Length; i++)
                {
                    rpoRank[rpoOrder[i]] = i;
                }

                _blockEdges = builtEdges;
                _rpoOrder = rpoOrder;
                _rpoRank = rpoRank;
            }

            var blockEdges = _blockEdges;
            var rpoOrderCached = _rpoOrder!;
            var rpoRankCached = _rpoRank!;

            var initial = Single(Definition(null, Low, High, FrameDefinitionKind.Entry, null));
            _entry[method.EntryBlock] = new State([.. Enumerable.Repeat(initial, atoms)], false);
            var pending = new SortedSet<int> { rpoRankCached[method.EntryBlock] };
            while (pending.Count > 0)
            {
                DecompilerCancellation.ThrowIfCancellationRequested();
                var rank = pending.Min;
                pending.Remove(rank);
                var id = rpoOrderCached[rank];
                if (!method.Blocks.TryGetValue(id, out var block))
                {
                    continue;
                }

                var (normal, handlers) = blockEdges[id];

                var state = _entry[id].Clone();
                State? thrown = null;
                foreach (var operation in block.Operations)
                {
                    if (handlers.Count > 0 && operation.Opcode == MachineOpcode.Call)
                    {
                        // 异常从这次调用里出来：处理器看到的是调用执行到一半的帧。
                        var during = state.Clone();
                        Transfer(operation, during, exceptional: true);
                        if (thrown is null)
                        {
                            thrown = during;
                        }
                        else
                        {
                            Join(thrown, during);
                        }
                    }

                    Transfer(operation, state);
                }

                if (handlers.Count > 0 && thrown is null)
                {
                    // 有异常边却没有调用：保守取块头与块尾之并。
                    thrown = _entry[id].Clone();
                    Join(thrown, state);
                }

                foreach (var successor in normal)
                {
                    if (Flow(successor, state) && rpoRankCached.TryGetValue(successor, out var succRank))
                    {
                        pending.Add(succRank);
                    }
                }

                foreach (var handler in handlers)
                {
                    if (Flow(handler, thrown!) && rpoRankCached.TryGetValue(handler, out var handlerRank))
                    {
                        pending.Add(handlerRank);
                    }
                }
            }

            _solved = true;
        }
        finally
        {
            _solvingInProgress = false;
        }
    }

    private bool Flow(BlockId target, State state)
    {
        if (!_facts.Method.Blocks.ContainsKey(target))
        {
            return false;
        }

        if (!_entry.TryGetValue(target, out var existing))
        {
            _entry[target] = state.Clone();
            return true;
        }

        return Join(existing, state);
    }

    /// <summary>把 <paramref name="other"/> 并进 <paramref name="into"/>；有变化返回 true。</summary>
    private static bool Join(State into, State other)
    {
        var changed = false;
        for (var atom = 0; atom < into.Atoms.Length; atom++)
        {
            if (ReferenceEquals(into.Atoms[atom], other.Atoms[atom]))
            {
                continue;
            }

            var merged = Union(into.Atoms[atom], other.Atoms[atom]);
            if (merged.Length != into.Atoms[atom].Length)
            {
                into.Atoms[atom] = merged;
                changed = true;
            }
        }

        if (other.Retained && !into.Retained)
        {
            into.Retained = true;
            changed = true;
        }

        return changed;
    }

    /// <summary>记下执行之前帧地址已可能流出去的读与调用（它们读回 / 返回的值因此可能是帧地址）。</summary>
    private void UpdateRetained()
    {
        var retained = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        foreach (var (id, entry) in _entry)
        {
            var state = entry.Clone();
            foreach (var operation in _facts.Method.Blocks[id].Operations)
            {
                if (state.Retained && operation.Opcode is MachineOpcode.Load or MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    retained.Add(operation);
                }

                Transfer(operation, state);
            }
        }

        _retainedAt = retained;
    }

    /// <summary><paramref name="operation"/> 执行之前的状态；它所在的块走不到时为空。</summary>
    private State? Before(SsaOperation operation)
    {
        if (!_facts.BlockOf(operation, out var block) || !_entry.TryGetValue(block, out var entry))
        {
            return null;
        }

        var state = entry.Clone();
        foreach (var current in _facts.Method.Blocks[block].Operations)
        {
            if (ReferenceEquals(current, operation))
            {
                return state;
            }

            Transfer(current, state);
        }

        return null;
    }

    private int Definition(SsaOperation? operation, long start, long end, FrameDefinitionKind kind, SsaValueId? value)
    {
        if (!_ids.TryGetValue((operation, start, end, kind), out var id))
        {
            _ids[(operation, start, end, kind)] = id = _definitions.Count;
            _definitions.Add(new FrameDefinition(id, kind, operation, start, end, value));
        }

        return id;
    }

    private int[] Single(int id) => _singles.TryGetValue(id, out var single) ? single : _singles[id] = [id];

    private int[] With(int[] set, int id)
    {
        if (set.Length == 0)
        {
            return Single(id);
        }

        var position = Array.BinarySearch(set, id);
        if (position >= 0)
        {
            return set;
        }

        position = ~position;
        var result = new int[set.Length + 1];
        Array.Copy(set, 0, result, 0, position);
        result[position] = id;
        Array.Copy(set, position, result, position + 1, set.Length - position);
        return result;
    }

    private static int[] Union(int[] left, int[] right)
    {
        if (left.Length == 0)
        {
            return right;
        }

        if (right.Length == 0)
        {
            return left;
        }

        var result = new List<int>(left.Length + right.Length);
        int i = 0, j = 0;
        while (i < left.Length && j < right.Length)
        {
            if (left[i] == right[j])
            {
                result.Add(left[i]);
                i++;
                j++;
            }
            else if (left[i] < right[j])
            {
                result.Add(left[i++]);
            }
            else
            {
                result.Add(right[j++]);
            }
        }

        while (i < left.Length)
        {
            result.Add(left[i++]);
        }

        while (j < right.Length)
        {
            result.Add(right[j++]);
        }

        return result.Count == left.Length ? left : [.. result];
    }

    private sealed class DefinitionKeyComparer : IEqualityComparer<(SsaOperation? Operation, long Start, long End, FrameDefinitionKind Kind)>
    {
        public bool Equals(
            (SsaOperation? Operation, long Start, long End, FrameDefinitionKind Kind) left,
            (SsaOperation? Operation, long Start, long End, FrameDefinitionKind Kind) right) =>
            ReferenceEquals(left.Operation, right.Operation) && left.Start == right.Start && left.End == right.End && left.Kind == right.Kind;

        public int GetHashCode((SsaOperation? Operation, long Start, long End, FrameDefinitionKind Kind) key) =>
            HashCode.Combine(
                key.Operation is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Operation),
                key.Start,
                key.End,
                key.Kind);
    }
}
