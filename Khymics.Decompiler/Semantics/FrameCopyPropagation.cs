using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record FrameCopyPropagationResult(SemanticMethod Method, int Folded);

/// <summary>
/// 栈帧内存的逐字节到达定义，与经栈的拷贝传播。
///
/// 栈上每个字节记下它最后一次是被哪次写、写进去的哪颗值的第几个字节（来源）。来源顺着拷贝一直追到底：
/// 从栈读出来又写回别处（16 字节的 q 寄存器、<c>ldp/stp</c> 一对）时，读出来的值不是新来源，而是被读那几个字节的来源；
/// lane 抽取 / 插入也照字节穿透。控制流汇合处来源不同就记冲突。
/// 读到的字节还没有来源（被调方经地址写的 sret / 出参、汇合处来源不一）时，读出来的那颗值就是这几格此刻的内容：
/// 从这次读起，那几格与这颗值是同一份字节（读也给内存立来源）。两次重叠的读因此共用重叠处的字节——clang 展开的结构体拷贝
/// 用 q / x 寄存器分段、段与段可以重叠（<c>ldr q0, [x24]; ldur q1, [x24, #12]</c>），拷到别处再读回时每个字节仍追得到是谁的。
/// 被调方经栈地址的写（sret、ref/out 实参、值类型 this）按 AAPCS64 / CLI 处理：栈地址交给了调用，这次调用之后那片字节一律算冲突；
/// 没拿到栈地址的调用碰不到栈帧（CLI 不允许托管引用逃逸到堆上，这是 IL 校验规则）。已证只读的运行时 helper（装箱、写屏障）不算写。
///
/// 改写只有两种，都是等值替换：
/// 1. 从栈读出的值，全部字节恰好是同一颗值的完整一份 → 就是那颗值；全部是常量 → 拼成常量。
/// 2. 一次写（写到哪都行）写出的字节来自几颗不同的值 → 按来源边界拆成几次写，每次写一颗完整的值、
///    一段常量或某颗值的一条 lane。拆开之后，写到对象上的那几次由下游按字段布局收成字段赋值。
/// 不认任何访问形状；只用 AArch64 访存语义、AAPCS64 的实参约定与 CLI 的托管引用规则。
/// </summary>
public static class FrameCopyPropagation
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAMECOPY") == "1";

    /// <summary>一颗来源值：它的表达式、身份键与字节宽度。</summary>
    private sealed record Source(SemanticExpression Value, string Key, int Width, bool Constant, ulong Bits);

    /// <summary>一个字节的来源：某颗值的第几个字节；Value 为空表示冲突（多处来源或被调方可能改过）。</summary>
    private readonly record struct ByteSource(Source? Value, int Index)
    {
        public static ByteSource Conflict => new(null, -1);

        public bool IsConflict => Value is null;

        public bool SameAs(ByteSource other) =>
            Index == other.Index
            && (ReferenceEquals(Value, other.Value) || (Value is not null && other.Value is not null && Value.Key == other.Value.Key));
    }

    /// <param name="forwardOnly">
    /// 只把栈上的读换成到达的值（含经 <c>StructureReturn</c> 写回栈槽的调用结果），不拆写、不改装箱载荷、不删写。
    /// 给后面才把调用收成具名调用（invoker 的 ret 槽）的那一段再跑一遍用。
    /// </param>
    /// <param name="jumpTables">机器层解出的 switch 跳转表：间接分支的 case 目标也是后继。</param>
    public static FrameCopyPropagationResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        bool forwardOnly = false,
        JumpTableRegistry? jumpTables = null,
        bool dropDeadStores = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var analysis = new Analysis(method, lookup, forwardOnly, jumpTables);
        if (!analysis.Run())
        {
            return new FrameCopyPropagationResult(method, 0);
        }

        var rewritten = analysis.Rewrite();
        if (forwardOnly && !(dropDeadStores && rewritten.Folded > 0))
        {
            return rewritten;
        }

        var dropped = DropDeadFrameStores(rewritten.Method, LowestFrameRead(method), out var removed);
        return new FrameCopyPropagationResult(dropped, rewritten.Folded + removed);
    }

    /// <summary>
    /// 参数个数固定、全在寄存器里的 C 运行时调用：不读调用方的出参区。
    /// </summary>
    private static readonly HashSet<string> RegisterOnlyHelpers = new(StringComparer.Ordinal)
    {
        "call.memcpy", "call.memmove", "call.memset", "call.modf", "call.modff", "call.exp2", "call.exp2f", "call.sincos", "call.sincosf", "call.box", "call.unbox",
        "call.__cxa_begin_catch", "call.__cxa_end_catch"
    };

    /// <summary>
    /// 这次调用可能经被调方的入口 sp 读调用方出参区里的栈传实参（AAPCS64：寄存器用完之后实参从调用时的 sp 往上放）：
    /// 目标未知的调用（签名不知道），或签名已知、实参却没绑全的具名调用（缺的就在栈上，或还是出参区占位）。
    /// </summary>
    internal static bool MayReadStackArguments(SemanticExpression expression) => expression switch
    {
        // 认出来的运行时 helper（类初始化、分配、接口查表…）签名固定、参数不多，全在寄存器里。
        SemanticExpression.RuntimeIntrinsic { Operation: not null, Arguments.Length: <= 4 } => false,
        SemanticExpression.RuntimeIntrinsic { Name: var name } =>
            name.StartsWith("call.", StringComparison.Ordinal) && !RegisterOnlyHelpers.Contains(name),
        SemanticExpression.Call call => !call.ParameterTypes.IsDefault && call.Arguments.Length < call.ParameterTypes.Length
            || StackArgumentBinding.HasPendingStackArguments(call),
        _ => false
    };

    /// <summary>
    /// 方法自己的局部在帧上的最低偏移（改写之前）：读过的最低那格，和交出去的最低帧地址（调用的实参、接收者、sret 缓冲——
    /// 交出去的是本方法的局部对象）。clang 把保留的调用帧（出参区）放在帧底，局部都在它上面，所以出参区不会越过这里。
    /// </summary>
    internal static long? LowestFrameRead(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression>? known = null)
    {
        var definitions = known ?? SemanticDefinitions.Collect(method);
        long? lowest = null;
        void Note(IEnumerable<SemanticExpression> parts)
        {
            var address = AddressForm.Zero;
            foreach (var part in parts)
            {
                address = address.Plus(AddressForm.Of(part, definitions));
            }

            if (address.IsFrame && (lowest is null || address.Constant < lowest))
            {
                lowest = address.Constant;
            }
        }

        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                    Note(load.Arguments);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var handed } when name.StartsWith("call.", StringComparison.Ordinal):
                    foreach (var argument in handed)
                    {
                        Note([argument]);
                    }

                    break;
                case SemanticExpression.Call call:
                    foreach (var argument in call.Receiver is { } receiver ? call.Arguments.Prepend(receiver) : call.Arguments)
                    {
                        Note([argument]);
                    }

                    if (call.StructureReturn is { } buffer)
                    {
                        Note([buffer]);
                    }

                    break;
            }
        }

        return lowest;
    }

    /// <summary>赋过栈地址、却不止赋一次的局部（单定义表看不见它们）。</summary>
    private static HashSet<int> FrameHolders(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        method.Blocks.SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local target
                && !definitions.ContainsKey(target.Id)
                && assign.Value is not SemanticExpression.Constant
                && AddressForm.Of(assign.Value, definitions).IsFrame)
            .Select(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToHashSet();

    /// <summary>
    /// 栈上的写，没有任何栈上的读与它的字节重叠，且栈地址从未被当成值交出去（传给调用、存进内存、返回）时，删掉。
    /// 有一处交出去就整体不删：被调方可能经那个地址读栈。
    /// </summary>
    private static SemanticMethod DropDeadFrameStores(SemanticMethod method, long? lowestLocal, out int removed)
    {
        removed = 0;
        var definitions = SemanticDefinitions.Collect(method);
        // 调用时的 sp：il2cpp 方法序言之后不再挪 sp，帧里的调用都在方法体的 sp 上发出（尾调用在入口 sp 上）。可能带栈传实参的调用读
        // [sp, 本方法最低的局部)——被调方经它自己的入口 sp 读，本方法里看不见这次读，写在那里的实参不是死写。
        var callSp = FramePointerAddressFolding.BodyStackPointer(definitions);

        // 目标未知的调用读多宽的出参区说不清：到本方法自己读过的最低那格为止（出参区在帧底，局部都在它上面），方法不读帧就不设上限。
        // 以前只算最低 64 字节，实参多的调用（cd MMF_ScaleShake 调 OnMMScaleShakeEvent，栈实参到 +184）上面的写被当死写删掉。
        var outgoingEnd = callSp is { } ? lowestLocal ?? long.MaxValue : 0;
        bool IsFrame(SemanticExpression expression) =>
            expression is not SemanticExpression.Constant && AddressForm.Of(expression, definitions).IsFrame;
        long? FrameOf(IEnumerable<SemanticExpression> parts)
        {
            var address = AddressForm.Zero;
            foreach (var part in parts)
            {
                address = address.Plus(AddressForm.Of(part, definitions));
            }

            return address.IsFrame ? address.Constant : null;
        }

        // 多次赋值的局部不在单定义表里：只要有一次赋的是栈地址（两处假装箱汇到同一个接收者），它被当成值用就是交出去。
        var frameHolders = FrameHolders(method, definitions);
        var reads = new List<(long From, long To)>();
        var stores = new Dictionary<SemanticStatement, (long From, long To)>(ReferenceEqualityComparer.Instance);
        var framePointerStores = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        // 结果没人用的读（等着 DCE 收掉）不算读。
        var used = method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                // 还等着填的栈实参占位给出确切的字节区间（尾调用的在入口 sp 上，没开帧也有）；目标未知的调用按最低一段算。
                if (node is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call))
                {
                    foreach (var argument in call.Arguments)
                    {
                        if (StackArgumentBinding.IsPlaceholder(argument, out var offset, out var size, out var tailCall)
                            && StackArgumentBinding.CallStackPointer(tailCall, callSp) is { } at)
                        {
                            reads.Add((at + offset, at + offset + Math.Max(size, 1)));
                        }
                    }
                }
                else if (node is SemanticExpression.NewObject created
                    && created.Arguments.Any(arg => StackArgumentBinding.IsPlaceholder(arg, out _, out _, out _)))
                {
                    foreach (var argument in created.Arguments)
                    {
                        if (StackArgumentBinding.IsPlaceholder(argument, out var offset, out var size, out var tailCall)
                            && StackArgumentBinding.CallStackPointer(tailCall, callSp) is { } at)
                        {
                            reads.Add((at + offset, at + offset + Math.Max(size, 1)));
                        }
                    }
                }
                else if (callSp is { } sp && MayReadStackArguments(node))
                {
                    // 保守保护 [sp, outgoingEnd)（当 lowestLocal == sp 时若 sp 处有只写槽或连续出参写，交由后续精确区间保护）。
                    if (outgoingEnd > sp)
                    {
                        reads.Add((sp, outgoingEnd));
                    }
                    else
                    {
                        // lowestLocal == sp 说明 [sp+0] 也被复用过；此时保守保护全方法 [sp, ∞) 中的出参区（防止误删 [sp+8] 上的栈传实参）。
                        reads.Add((sp, long.MaxValue));
                    }
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
                if (store.Arguments.Length > addressCount
                    && FrameOf(store.Arguments[^addressCount..]) is { } frame)
                {
                    if (store.AccessWidth <= 0)
                    {
                        if (Trace)
                        {
                            Console.Error.WriteLine($"[framecopy] {method.Method.Name} 栈上写形状不明：{SemanticDump.Statement(store)}");
                        }

                        return method;
                    }

                    stores[statement] = (frame, frame + store.AccessWidth);
                    var storesPureFramePointer = false;
                    foreach (var value in store.Arguments[..^addressCount])
                    {
                        if (FrameOf([value]) is not null)
                        {
                            // 把纯帧地址溅出到另一块帧槽（例如调用前保存 &awaiter 到 [sp+24]）：
                            // 只要该目标帧槽整方法无人读取（不与 reads 重叠），这次溅出就是死写；若有人读回则整方法保守退出。
                            storesPureFramePointer = true;
                            continue;
                        }

                        if (!Scan(value))
                        {
                            return method;
                        }
                    }

                    if (storesPureFramePointer)
                    {
                        framePointerStores.Add(statement);
                    }

                    continue;
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } local)
            {
                if (local.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } deadLoad
                    && !used.Contains(target.Id)
                    && deadLoad.Arguments.All(argument => argument is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Unknown or SemanticExpression.Binary))
                {
                    continue;
                }

                if (!Scan(local.Value, assignedToLocal: true))
                {
                    return method;
                }

                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (!Scan(root))
                {
                    return method;
                }
            }
        }

        // 若任何保存了帧地址的帧槽曾被读回（或落入传参区），该帧地址可能经间接路径访问其它帧槽，必须保守放弃。
        foreach (var pointerStore in framePointerStores)
        {
            var range = stores[pointerStore];
            if (reads.Any(read => read.From < range.To && range.From < read.To))
            {
                return method;
            }
        }

        var dead = stores.Where(pair => !reads.Any(read => read.From < pair.Value.To && pair.Value.From < read.To)).Select(pair => pair.Key).ToHashSet(ReferenceEqualityComparer.Instance);
        if (dead.Count == 0)
        {
            return method;
        }

        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Any(dead.Contains))
            {
                blocks[block.Id] = new SemanticBlock(block.Id, block.Statements.Where(statement => !dead.Contains(statement)).ToImmutableArray(), block.ExceptionSuccessors);
            }
        }

        removed = dead.Count;
        return SemanticReachability.KeepReachable(method, blocks);

        // 记下栈上的读；发现栈地址被当成值用（不是访存地址）就返回假。赋给局部的纯地址运算不算交出去。
        bool Scan(SemanticExpression expression, bool assignedToLocal = false)
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when FrameOf(load.Arguments) is { } frame:
                {
                    var width = load.AccessWidth > 0 ? load.AccessWidth : load.Name == "load.compound" ? 32 : 0;
                    if (width <= 0)
                    {
                        return false;
                    }

                    reads.Add((frame, frame + width));
                    return true;
                }

                case SemanticExpression.Lambda lambda:
                    foreach (var child in SemanticExpressionWalk.Children(lambda))
                    {
                        if (!Scan(child))
                        {
                            return false;
                        }
                    }

                    return true;

                // 写屏障只登记「这个地址刚写进一个引用」，不读栈上的内容，地址交给它不算交出去。
                case SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier" }:
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.WriteBarrier or RuntimeOperation.MemoryBarrier }:
                    return true;
            }

            if (!assignedToLocal && (IsFrame(expression) || expression is SemanticExpression.Local { Id: var holder } && frameHolders.Contains(holder)))
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[framecopy] {method.Method.Name} 栈地址交出去：{SemanticDump.Expression(expression)}");
                }

                return false;
            }

            if (assignedToLocal && IsFrame(expression))
            {
                return true;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                if (!Scan(child))
                {
                    return false;
                }
            }

            return true;
        }
    }

    private sealed class Analysis
    {
        private readonly SemanticMethod _method;
        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, int> _assignmentCounts = [];
        private readonly Dictionary<SemanticExpression, ByteSource[]> _loads = new(ReferenceEqualityComparer.Instance);

        /// <summary>读到没有来源的帧字节的那次读，给读出来的值立的来源（一次读一个，各轮复用同一个对象）。</summary>
        private readonly Dictionary<SemanticExpression, Source> _readSources = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 这样一次读读出的值自己的字节（<see cref="Bytes"/> 用）。<see cref="_loads"/> 记的是读之前那几格的来源，
        /// 用来判这次读能不能换成别的值——里面有没来源的字节，换不了。
        /// </summary>
        private readonly Dictionary<SemanticExpression, ByteSource[]> _readValues = new(ReferenceEqualityComparer.Instance);

        /// <summary>读立的来源是在帧上哪里读出来的：那次读的帧位移与地址（基址、常数位移）。</summary>
        private readonly Dictionary<Source, (long Frame, SemanticExpression Base, long Displacement)> _readOrigins = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 读到的是拷贝：这几个字节当初是从帧上另一处（原处）读出来、拷到这里的，而且走到这次读时原处那几格还是这几个字节。
        /// 记原处的地址——这次读改到原处去读，读的形状不变（见 <see cref="Forward"/>）。每次走到这次读时重记。
        /// </summary>
        private readonly Dictionary<SemanticExpression, (SemanticExpression Base, long Displacement)> _origins = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 读的就是读立来源的原处（同一格帧、之后没被写过，又读了一次）。这样的读不换成上一次读的局部：两次读到的是同一处存储里的同一个值，
        /// 留成读，这格随后恢复成变量时两处都是那个变量；换成局部的话变量之外多出一颗只为转手的拷贝
        /// （UniTask 各个 Promise.Create：<c>pool.TryPop(out result)</c> 之后每次用 result 都从帧上重读，换了之后成了 <c>result2 = result; result2.f = …</c>）。
        /// </summary>
        private readonly HashSet<SemanticExpression> _atOrigin = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 读出来的值后来只剩帧上那一份（承载它的寄存器局部另作他用了）、又在别处整颗读回：给它留底的局部，
        /// 改写时在读出它的那条语句后面赋一次（<c>留底 = 承载局部</c>）。
        /// </summary>
        private readonly Dictionary<Source, SemanticExpression.Local> _kept = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 同一个字节的两个名字：某次读的来源的第 i 个字节，读之前帧上已经知道是另一颗值的某个字节（那次读一半落在有来源的格上）。
        /// 每次走到那次读时重记，只反映最后一轮。
        /// </summary>
        private readonly Dictionary<(string Key, int Index), ByteSource> _aliases = [];

        /// <summary>装箱 helper 的数据指针指向栈格时，那一刻栈格里的字节（从数据指针起，最多 16 字节）。</summary>
        private readonly Dictionary<SemanticExpression, ByteSource[]> _boxed = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<(SemanticStatement Store, int Lane), Source> _laneSources = new();
        private readonly Dictionary<SemanticStatement, StoreShape> _stores = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<SemanticStatement, (int Block, int Index)> _positions = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Source, SemanticStatement> _writers = new(ReferenceEqualityComparer.Instance);
        private Dictionary<int, List<int>>? _predecessors;
        private Dictionary<int, List<int>>? _allPredecessors;
        private readonly HashSet<int> _assignedParameters = [];

        /// <summary>接收者是栈上假装箱对象的调用，及调用那一刻对象里值那段（A+16 起）的字节来源。</summary>
        private readonly Dictionary<SemanticExpression, (Source Klass, ByteSource[] Value)> _fakeBoxes = new(ReferenceEqualityComparer.Instance);
        private HashSet<int>? _frameHolders;
        private bool _mergedFakeBox;

        /// <summary>结果经 sret 写进栈上缓冲区、又赋给结构体局部的调用：缓冲区相对入口 sp 的位置与体积。</summary>
        private readonly Dictionary<SemanticStatement, (long Frame, int Size)> _sretResults = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<SemanticExpression, SemanticStatement> _sites = new(ReferenceEqualityComparer.Instance);
        private SemanticStatement? _current;
        private int _folded;

        private readonly IInstanceFieldLookup? _lookup;
        private readonly bool _forwardOnly;

        /// <summary>从 <paramref name="floor"/> 起的帧字节里还是调用结果局部的那些：记进 <see cref="_handedOutHolders"/>。</summary>
        private void NoteHandedOutHolders(Dictionary<long, ByteSource> state, long floor)
        {
            foreach (var (key, source) in state)
            {
                if (key >= floor && source.Value?.Value is SemanticExpression.Local { Id: var id })
                {
                    _handedOutHolders.Add(id);
                }
            }
        }

        /// <summary>结果经 <c>StructureReturn</c> 写回栈槽、调用本身是表达式语句时，给结果补的局部（前递用到它才落成赋值）。</summary>
        private readonly Dictionary<SemanticStatement, SemanticExpression.Local> _returnHolders = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 调用结果局部里，有字节经帧地址整块交出去被读的（memcpy / memmove 的源、按地址交给调用）：结果还经那段缓冲在内存里被读，
        /// 调用上的缓冲地址不能摘（见 <see cref="ClobberEscaped"/>）。
        /// </summary>
        private readonly HashSet<int> _handedOutHolders = [];
        private bool _frameEscapedIndirectly;
        private int _nextLocal;

        private readonly JumpTableRegistry? _jumpTables;

        public Analysis(SemanticMethod method, IInstanceFieldLookup? lookup, bool forwardOnly = false, JumpTableRegistry? jumpTables = null)
        {
            _method = method;
            _lookup = lookup;
            _forwardOnly = forwardOnly;
            _jumpTables = jumpTables;
            _definitions = SemanticDefinitions.Collect(method);
            var highest = 0;
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    _positions[statement] = (block.Id, index);
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                    {
                        _assignmentCounts[local.Id] = _assignmentCounts.GetValueOrDefault(local.Id) + 1;
                    }
                    else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter })
                    {
                        _assignedParameters.Add(parameter.Index);
                    }

                    foreach (var item in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                    {
                        highest = Math.Max(highest, item.Id);
                    }
                }
            }

            _nextLocal = highest + 1;
        }

        /// <summary>一次写的形状：几个值、每个值几个字节、写到哪（帧上时给出相对入口 sp 的位移）。</summary>
        private sealed record StoreShape(
            ImmutableArray<SemanticExpression> Values,
            int LaneWidth,
            ImmutableArray<SemanticExpression> Address,
            long? Frame);

        /// <summary>做到不动点。没有任何栈上读写时返回假。</summary>
        public bool Run()
        {
            var blocks = _method.Blocks.ToDictionary(block => block.Id);
            var anyFrame = false;
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic store && Shape(store) is { } shape)
                {
                    _stores[statement] = shape;
                    anyFrame |= shape.Frame is not null;
                }
            }

            // 没有显式写也可能有栈帧活动：sret 由被调方写栈、装箱读栈、显式的栈上读。
            anyFrame |= _method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(expression => expression switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load => FrameOffset(load.Arguments) is not null,
                    SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: >= 2 } box => IsFrameAddress(box.Arguments[1]),
                    // 写进局部的 sret（值类型局部；Invoker 协议经 ret 指针写回的标量 / 引用局部）：要收成对它的赋值。
                    SemanticExpression.Call { StructureReturn: SemanticExpression.Local } => true,
                    SemanticExpression.Call { StructureReturn: { } buffer } => IsFrameAddress(buffer),
                    _ => false
                });
            if (Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 帧上写 {_stores.Count(pair => pair.Value.Frame is not null)} / 写 {_stores.Count}，有帧活动={anyFrame}");
            }

            if (!anyFrame)
            {
                return false;
            }

            // switch 跳转表的 case 目标也是后继。认不出的间接分支意味着有前驱看不见，合并会把别的路上的字节当成这里的，整方法不做。
            var ids = _method.Blocks.Select(block => block.Id).ToHashSet();
            var jumps = new Dictionary<int, IReadOnlyList<int>>();
            foreach (var block in _method.Blocks)
            {
                if (SemanticJumpTables.Targets(block, _jumpTables, ids) is not { } targets)
                {
                    return false;
                }

                if (targets.Count > 0)
                {
                    jumps[block.Id] = targets;
                }
            }

            IEnumerable<int> Jumps(SemanticBlock block) => jumps.TryGetValue(block.Id, out var targets) ? targets : [];
            var order = SemanticFlow.ReversePostOrder(_method, Jumps);

            var predecessors = SemanticFlow.Predecessors(_method, includeExceptionEdges: false, Jumps);
            _predecessors = predecessors;
            _allPredecessors = SemanticFlow.Predecessors(_method, includeExceptionEdges: true, Jumps);
            var handlers = _method.Blocks.SelectMany(block => block.ExceptionSuccessors).ToHashSet();
            var exits = new Dictionary<int, Dictionary<long, ByteSource>>();
            _frameEscapedIndirectly = false;
            var changed = true;
            for (var round = 0; changed && round < 32; round++)
            {
                changed = false;
                var escapedBefore = _frameEscapedIndirectly;
                foreach (var id in order)
                {
                    var state = handlers.Contains(id) || id == _method.EntryBlockId && predecessors[id].Count == 0
                        ? new Dictionary<long, ByteSource>()
                        : Merge(predecessors[id].Where(exits.ContainsKey).Select(predecessor => exits[predecessor]).ToList(), predecessors[id].Count);
                    _blockLoads.Clear();
                    // 别的前驱上堆可能已经变过：每块从一个新纪元开始。
                    _epoch++;
                    foreach (var statement in blocks[id].Statements)
                    {
                        Step(statement, state);
                        NoteBlockLoad(statement);
                    }

                    if (!exits.TryGetValue(id, out var previous) || !Same(previous, state))
                    {
                        exits[id] = state;
                        changed = true;
                    }
                }

                if (!escapedBefore && _frameEscapedIndirectly)
                {
                    changed = true;
                }
            }

            // 块内到达定义只在走块的时候成立：改写阶段不能拿最后一块的残留去解别处的局部。
            _blockLoads.Clear();
            if (changed && Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 32 轮没收敛，整方法不做");
            }

            return !changed;
        }

        /// <summary>
        /// 不止一处赋值的局部（φ 拷贝、寄存器复用）全方法单定义表里没有它。块里顺序执行：它最近一次是从栈上读来的，
        /// 块内之后用到它时就是那次读——那次读的字节来源在读的那一刻已经记下。
        /// </summary>
        private readonly Dictionary<int, SemanticExpression.RuntimeIntrinsic> _blockLoads = [];

        private void NoteBlockLoad(SemanticStatement statement)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                return;
            }

            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load && _loads.ContainsKey(load))
            {
                _blockLoads[local.Id] = load;
            }
            else
            {
                _blockLoads.Remove(local.Id);
            }
        }

        /// <summary>
        /// 汇合：每个字节在所有已算到的前驱上来源一致才保留；某个前驱上没写过就算冲突。
        /// 回边上还没算到的前驱先不参与（乐观初值）：各块每轮都重算，取值只会单调地走向冲突，
        /// 收敛那一轮里所有前驱都已到齐，结论照样可证；32 轮内不收敛则整方法不做。
        /// 原来按冲突处理，循环头的字节首轮就全成了冲突、之后再也收不回来，跨循环的前递一律失败。
        /// </summary>
        private static Dictionary<long, ByteSource> Merge(List<Dictionary<long, ByteSource>> incoming, int expected)
        {
            if (incoming.Count == 0)
            {
                return [];
            }

            var merged = new Dictionary<long, ByteSource>(incoming[0]);
            foreach (var other in incoming.Skip(1))
            {
                foreach (var key in merged.Keys.ToList())
                {
                    merged[key] = other.TryGetValue(key, out var next) && merged[key].SameAs(next) ? merged[key] : ByteSource.Conflict;
                }

                foreach (var key in other.Keys)
                {
                    if (!merged.ContainsKey(key))
                    {
                        merged[key] = ByteSource.Conflict;
                    }
                }
            }

            return merged;
        }

        private static bool Same(Dictionary<long, ByteSource> left, Dictionary<long, ByteSource> right) =>
            left.Count == right.Count
            && left.All(pair => right.TryGetValue(pair.Key, out var other) && pair.Value.SameAs(other));

        /// <summary>一条语句对栈帧的作用：先求值里的读（记下来源），再是调用的副作用，最后是这条写。</summary>
        private void Step(SemanticStatement statement, Dictionary<long, ByteSource> state)
        {
            _current = statement;

            // AAPCS64 sret：x8 指向的栈格由被调方整颗写入返回的结构体，结构体就是赋给的那个局部。
            // 超过 512 字节的超大结构体（如 FixedString4096Bytes / [InlineArray]）跳过逐字节字典展开并作废覆盖区间，避免多轮克隆 OOM。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var returned } } result,
                    Value: SemanticExpression.Call { StructureReturn: { } buffer } sret
                }
                && FrameOffset([buffer]) is { } bufferFrame
                && _lookup?.UnboxedInstanceSize(returned, _method.Method.DeclaringType) is { } size and > 0
                && !PassesFrame(sret.Arguments, sret.Receiver, null))
            {
                foreach (var argument in sret.Receiver is { } receiver ? sret.Arguments.Insert(0, receiver) : sret.Arguments)
                {
                    Visit(argument, state);
                }

                if (_frameEscapedIndirectly && !KnownPureCalls.IsPure(sret))
                {
                    state.Clear();
                }

                if (size <= 512)
                {
                    var whole = new Source(result, (_assignmentCounts.GetValueOrDefault(result.Id) == 1 ? "L" + result.Id : "R" + RuntimeHelpers(statement)) + ":" + size, size, false, 0);
                    _writers[whole] = statement;
                    _sretResults[statement] = (bufferFrame, size);
                    for (var index = 0; index < size; index++)
                    {
                        state[bufferFrame + index] = new ByteSource(whole, index);
                    }
                }
                else
                {
                    var endFrame = unchecked(bufferFrame + size);
                    foreach (var key in state.Keys.Where(k => k >= bufferFrame && k < endFrame).ToArray())
                    {
                        state.Remove(key);
                    }
                }

                _epoch++;
                return;
            }

            // 结果经 StructureReturn 写回栈槽、调用本身没赋给谁（invoker 的 ret 槽、丢弃结果的 sret）：那几个字节就是这次调用的结果。
            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: { } retBuffer } returning }
                && FrameOffset([retBuffer]) is { } retFrame
                && ReturnSize(returning.Type) is > 0 and var retSize
                && !PassesFrame(returning.Arguments, returning.Receiver, null))
            {
                foreach (var argument in returning.Receiver is { } receiver ? returning.Arguments.Insert(0, receiver) : returning.Arguments)
                {
                    Visit(argument, state);
                }

                if (_frameEscapedIndirectly && !KnownPureCalls.IsPure(returning))
                {
                    state.Clear();
                }

                if (retSize <= 512)
                {
                    if (!_returnHolders.TryGetValue(statement, out var holder))
                    {
                        holder = new SemanticExpression.Local(_nextLocal++, null, returning.Type, returning.Evidence);
                        _returnHolders[statement] = holder;
                        _assignmentCounts[holder.Id] = 1;
                        if (Trace)
                        {
                            Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 返回缓冲 {SemanticDump.Expression(retBuffer)} ← {returning.DisplayName}（{retSize} 字节）");
                        }
                    }

                    var callResult = new Source(holder, "L" + holder.Id + ":" + retSize, retSize, false, 0);
                    _writers[callResult] = statement;
                    for (var index = 0; index < retSize; index++)
                    {
                        state[retFrame + index] = new ByteSource(callResult, index);
                    }
                }
                else
                {
                    var endRet = unchecked(retFrame + retSize);
                    foreach (var key in state.Keys.Where(k => k >= retFrame && k < endRet).ToArray())
                    {
                        state.Remove(key);
                    }
                }

                _epoch++;
                return;
            }

            if (statement is SemanticStatement.MemoryFence)
            {
                _epoch++;
                if (_frameEscapedIndirectly)
                {
                    state.Clear();
                }

                return;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Visit(root, state);
            }

            if (_stores.TryGetValue(statement, out var shape) && shape.Frame is { } frame)
            {
                var written = new ByteSource[shape.Values.Length * shape.LaneWidth];
                for (var lane = 0; lane < shape.Values.Length; lane++)
                {
                    var bytes = Resolve(shape.Values[lane], shape.LaneWidth, statement, lane);
                    for (var index = 0; index < shape.LaneWidth; index++)
                    {
                        state[frame + lane * shape.LaneWidth + index] = bytes[index];
                        written[lane * shape.LaneWidth + index] = bytes[index];
                    }
                }

                _storeBytes[statement] = written;
            }
            else if (shape is not null && TouchesFrame(shape.Address))
            {
                // 写地址含帧指针 φ / 算不出固定帧偏移的帧地址（如 `store.unknown(v, x9)`，x9 ∈ {sp+0, sp+4, sp+8, sp+12}）：
                // 哪些栈字节被改写不知道，必须整片作废，不能按帧外堆写跳过而把写前旧值穿透转发到后续读（静默丢写）。
                state.Clear();
            }
            else if (shape is not null)
            {
                // 写到帧外（对象字段、数组元素或未知指针）：若帧地址已间接逃逸，未知指针写可能回写本帧！
                if (shape.Values.Any(value => TouchesFrame([value])))
                {
                    _frameEscapedIndirectly = true;
                }

                if (_frameEscapedIndirectly && !IsKnownNonFrameHeapStore(shape.Address))
                {
                    state.Clear();
                }

                var written = new ByteSource[shape.Values.Length * shape.LaneWidth];
                for (var lane = 0; lane < shape.Values.Length; lane++)
                {
                    var bytes = Resolve(shape.Values[lane], shape.LaneWidth, statement, lane);
                    Array.Copy(bytes, 0, written, lane * shape.LaneWidth, shape.LaneWidth);
                }

                _storeBytes[statement] = written;
            }
            else if (statement is SemanticStatement.StoreIntrinsic store && shape is null && TouchesFrame(store.Arguments))
            {
                // 形状认不出、却写在栈上或把栈地址写入未知位置：哪些字节变了不知道，整片作废并标记潜在间接逃逸。
                _frameEscapedIndirectly = true;
                state.Clear();
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Dereference or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } })
            {
                _epoch++;
                if (_frameEscapedIndirectly)
                {
                    state.Clear();
                }
            }

            if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local, Value: var assignedToNonLocal }
                && TouchesFrame([assignedToNonLocal]))
            {
                _frameEscapedIndirectly = true;
            }

            // 写到帧外（字段、元素、认不出地址的写）：堆换一个纪元。
            if (statement is SemanticStatement.StoreIntrinsic heapStore && shape?.Frame is null && !(shape is not null && TouchesFrame(shape.Address)) && !(shape is null && TouchesFrame(heapStore.Arguments))
                || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                _epoch++;
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local reassigned }
                && _heapAddressLocals.Contains(reassigned.Id))
            {
                // 参与过同块帧外地址计算的循环变量/多赋值局部被改写：地址不再指同一位置，换纪元。
                _epoch++;
            }
        }

        private static bool IsKnownNonFrameHeapStore(ImmutableArray<SemanticExpression> address) =>
            address.Length > 0 && address[0].Type is TypeConstraint.ManagedReference;

        /// <summary>后序：子表达式先求值。栈上的读记下来源；拿到栈地址的调用之后，栈上的字节作废。</summary>
        private void Visit(SemanticExpression expression, Dictionary<long, ByteSource> state)
        {
            if (expression is SemanticExpression.Lambda lambda)
            {
                // 闭包体若捕获帧地址，帧状态可能随闭包执行逃逸。
                foreach (var inner in lambda.BodyStatements)
                {
                    if (TouchesFrame([.. SemanticExpressionWalk.Roots(inner)]))
                    {
                        _frameEscapedIndirectly = true;
                        break;
                    }
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child, state);
            }

            if (expression is SemanticExpression.Field { Receiver: not null, IsStatic: false }
                || expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } heapLoad && FrameOffset(heapLoad.Arguments) is null)
            {
                _heapReadEpochs[expression] = _epoch;
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } trackedLoad)
                {
                    foreach (var atom in SemanticExpressionWalk.All(trackedLoad).OfType<SemanticExpression.Local>())
                    {
                        if (_assignmentCounts.GetValueOrDefault(atom.Id) > 1)
                        {
                            _heapAddressLocals.Add(atom.Id);
                        }
                    }
                }
            }

            VisitEffects(expression, state);
            if (!LeavesHeapAlone(expression) && !PackedHfa(expression))
            {
                _epoch++;
            }
        }

        private void VisitEffects(SemanticExpression expression, Dictionary<long, ByteSource> state)
        {
            if (!_forwardOnly && expression is SemanticExpression.Call placed && StackArgumentBinding.HasPendingStackArguments(placed))
            {
                NoteStackArguments(placed, state);
            }

            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when Width(load) is var width && width > 0
                         && FrameOffset(load.Arguments) is { } frame:
                {
                    var bytes = new ByteSource[width];
                    for (var index = 0; index < width; index++)
                    {
                        bytes[index] = state.TryGetValue(frame + index, out var source) ? source : ByteSource.Conflict;
                    }

                    _sites[load] = _current!;
                    NoteOrigin(load, frame, bytes, state);
                    NoteRead(load, frame, bytes, state);
                    break;
                }

                // Box(klass, void* data)：只读 data 指向的字节。记下那一刻栈格的来源，之后把实参换成那颗值。
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: >= 2 } box
                    when FrameOffset([box.Arguments[1]]) is { } data:
                {
                    var bytes = new ByteSource[16];
                    for (var index = 0; index < bytes.Length; index++)
                    {
                        bytes[index] = state.TryGetValue(data + index, out var source) ? source : ByteSource.Conflict;
                    }

                    _boxed[box] = Normalize(bytes);
                    _sites[box] = _current!;
                    _siteEpochs[box] = _epoch;
                    break;
                }

                // 调用经被省略的 x8 往栈上写 sret 结果（降层时记下的）：写了哪几个字节不知道，整片作废。
                case SemanticExpression.RuntimeIntrinsic or SemanticExpression.Call
                    when expression.Evidence.Items.Any(note => note.RuleId == SemanticLoweringSession.StructureReturnIntoFrameRule):
                    state.Clear();
                    break;
                case SemanticExpression.Call call when PassesFrame(call.Arguments, call.Receiver, call.StructureReturn):
                    if (MayReturnOrConstructFrameView(call) || PassesFrameToNativePointer(call))
                    {
                        _frameEscapedIndirectly = true;
                    }

                    // 只有 Unsafe/MemoryMarshal/MemoryExtensions 或显式 NativePointer 参数可能通过负偏移指针算术（p[-1]/Unsafe.Subtract）
                    // 改写交出地址以下的帧槽；托管 `ref T` 返回（如 StyleDataRef<T>.Read()）在安全 CLI 下不会越过本槽向下写。
                    var mayWriteBelowFloor = MayWriteBelowFloor(call);
                    NoteFakeBox(call, call.Receiver, state);
                    if (mayWriteBelowFloor || !StepBoundedCall(call, state))
                    {
                        ClobberEscaped([.. call.Arguments, .. Wrap(call.Receiver), .. Wrap(call.StructureReturn)], state, mayWriteBelowFloor);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                         && intrinsic.Operation is not (RuntimeOperation.Box or RuntimeOperation.WriteBarrier or RuntimeOperation.MemoryBarrier)
                         && PassesFrame(intrinsic.Arguments, null, null):
                    NoteFakeBox(intrinsic, intrinsic.Arguments.FirstOrDefault(), state);
                    if (!StepBoundedMemoryIntrinsic(intrinsic, state))
                    {
                        ClobberEscaped(intrinsic.Arguments, state);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" }:
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.WriteBarrier }:
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.memory_barrier" }:
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.MemoryBarrier }:
                    _epoch++;
                    if (_frameEscapedIndirectly)
                    {
                        state.Clear();
                    }

                    break;
                case SemanticExpression.NewObject created when PassesFrame(created.Arguments, null, null):
                    _frameEscapedIndirectly = true;
                    ClobberEscaped(created.Arguments, state);
                    break;
                case SemanticExpression.AddressOf addressOf when TouchesFrame([addressOf.Target]):
                    _frameEscapedIndirectly = true;
                    break;
            }

            // 寄存器用完之后实参放在出参区（AAPCS64 C.12 起从调用时的 sp 往上放）：第 9 个起的 out 槽地址是先写进出参区的
            // （SetPropertyValue 的 `stp x10, x8, [sp]` 把 `&currentValue`、`&propertyContract` 交给 CalculatePropertyDetails）。
            // 这时栈实参还是占位（StackArgumentBinding 在后面才填），PassesFrame 看不见；被调方照样拿到了栈地址，经它写回那几格。
            if (expression is SemanticExpression.Call pending
                && StackArgumentBinding.HasPendingStackArguments(pending)
                && PassesFrameOnStack(pending, state))
            {
                state.Clear();
            }

            // 若帧地址曾经由内存存储 / 结构体（如 Span<T>）/ 闭包逃逸到帧外，
            // 后续任意非纯调用或获取/原子屏障都可能通过已保存的指针改写本帧栈格，必须保守作废。
            if (_frameEscapedIndirectly
                && (expression is SemanticExpression.Call opaqueCall && !KnownPureCalls.IsPure(opaqueCall)
                    || expression is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..], Operation: not (RuntimeOperation.Box or RuntimeOperation.WriteBarrier) }
                    || expression is SemanticExpression.RuntimeIntrinsic barrier && FrameByteIntervals.IsVolatileOrAcquireLoad(barrier)))
            {
                state.Clear();
            }
        }

        private bool MayReturnOrConstructFrameView(SemanticExpression.Call call)
        {
            if (FrameByteIntervals.CallMayRetainFramePointer(call, _lookup))
            {
                return true;
            }

            if (call.Type is TypeConstraint.ManagedValue { Type.Name: var returnName }
                && returnName.StartsWith("ByReference", StringComparison.Ordinal))
            {
                return true;
            }

            if (call.Method?.DeclaringType is { Name: "Unsafe" or "MemoryMarshal" or "MemoryExtensions" })
            {
                return true;
            }

            return false;
        }

        /// <summary>
        /// 精确建模有界帧拷贝/清零原语（<c>call.memcpy</c> / <c>call.memmove</c> / <c>call.memset</c>）：
        /// 当目标落在确定帧偏移且长度为已知小常数时，只搬移或作废 <c>[dst, dst + len)</c>，
        /// 避免退回 <see cref="ClobberEscaped"/> 把整个帧区清空导致大值类型假装箱（<c>Il2CppFakeBox</c>）丢失载荷字节。
        /// </summary>
        private bool StepBoundedMemoryIntrinsic(
            SemanticExpression.RuntimeIntrinsic intrinsic,
            Dictionary<long, ByteSource> state)
        {
            if (intrinsic.Arguments.Length < 3
                || !SemanticConstants.TryInt64(SemanticDefinitions.Deref(intrinsic.Arguments[2], _definitions), out var rawLength)
                || rawLength is <= 0 or > 512)
            {
                return false;
            }

            var length = (int)rawLength;
            if (intrinsic.Name is "call.memcpy" or "call.memmove")
            {
                if (FrameOffset([intrinsic.Arguments[0]]) is not { } dstOffset)
                {
                    return false;
                }

                if (FrameOffset([intrinsic.Arguments[1]]) is { } srcOffset)
                {
                    var snapshot = new ByteSource[length];
                    for (var index = 0; index < length; index++)
                    {
                        snapshot[index] = state.TryGetValue(srcOffset + index, out var byteSource)
                            ? byteSource
                            : ByteSource.Conflict;
                        // 本条 call.memcpy 未被改写，仍直接从帧上读取源区间字节：
                        // 若其中包含某个 sret 返回持有者局部的字节，不能提前剥掉该调用的 StructureReturn。
                        if (snapshot[index].Value?.Value is SemanticExpression.Local { Id: var holderId }
                            && _returnHolders.Values.Any(holder => holder.Id == holderId))
                        {
                            _handedOutHolders.Add(holderId);
                        }
                    }

                    for (var index = 0; index < length; index++)
                    {
                        if (snapshot[index].IsConflict)
                        {
                            state.Remove(dstOffset + index);
                        }
                        else
                        {
                            state[dstOffset + index] = snapshot[index];
                        }
                    }

                    return true;
                }

                for (var index = 0; index < length; index++)
                {
                    state.Remove(dstOffset + index);
                }

                return true;
            }

            if (intrinsic.Name == "call.memset"
                && FrameOffset([intrinsic.Arguments[0]]) is { } memsetOffset)
            {
                if (SemanticConstants.TryInt64(SemanticDefinitions.Deref(intrinsic.Arguments[1], _definitions), out var fill)
                    && fill == 0)
                {
                    var zeroExpr = new SemanticExpression.Constant(
                        0L,
                        new TypeConstraint.Integer(64, Signedness.Signed, intrinsic.Evidence),
                        intrinsic.Evidence);
                    var zeroSource = new Source(zeroExpr, "0:8", 8, true, 0);
                    for (var index = 0; index < length; index++)
                    {
                        state[memsetOffset + index] = new ByteSource(zeroSource, index & 7);
                    }
                }
                else
                {
                    for (var index = 0; index < length; index++)
                    {
                        state.Remove(memsetOffset + index);
                    }
                }

                return true;
            }

            return false;
        }

        /// <summary>
        /// 记下一次帧读。读到的字节都有来源：照旧（按别名收齐，见 <see cref="Normalize"/>）。
        /// 有没来源的字节、读出来又直接赋给了局部：那颗局部就是这几格此刻的内容——给它立一个来源，没来源的那几格从此记成它的字节；
        /// 已有来源的那几格记成别名（同一个字节两个名字）。读嵌在更大的式子里时没有承载这颗值的局部，照旧。
        /// </summary>
        private void NoteRead(SemanticExpression.RuntimeIntrinsic load, long frame, ByteSource[] bytes, Dictionary<long, ByteSource> state)
        {
            if (_readSources.TryGetValue(load, out var read))
            {
                for (var index = 0; index < read.Width; index++)
                {
                    _aliases.Remove((read.Key, index));
                }
            }

            _readValues.Remove(load);
            if (!bytes.Any(item => item.IsConflict))
            {
                _loads[load] = Normalize(bytes);
                return;
            }

            _loads[load] = bytes;
            if (_current is not SemanticStatement.Assign { Target: SemanticExpression.Local holder, Value: var assigned } || !ReferenceEquals(assigned, load))
            {
                return;
            }

            if (read is null)
            {
                read = MakeSource(holder, bytes.Length, "F" + RuntimeHelpers(load));
                _readSources[load] = read;
                _readSourceSet = null;
                if (load.Arguments.Length == 1)
                {
                    _readOrigins[read] = (frame, load.Arguments[0], 0);
                }
                else if (load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    _readOrigins[read] = (frame, load.Arguments[0], displacement);
                }
            }

            _writers[read] = _current;
            var own = new ByteSource[bytes.Length];
            for (var index = 0; index < bytes.Length; index++)
            {
                own[index] = new ByteSource(read, index);
                if (bytes[index].IsConflict)
                {
                    state[frame + index] = own[index];
                }
                else if (!bytes[index].SameAs(own[index]))
                {
                    _aliases[(read.Key, index)] = bytes[index];
                }
            }

            _readValues[load] = own;
            if (Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 读立来源 {read.Key} ← 帧 [{frame}, {frame + bytes.Length})，其中 {bytes.Count(item => item.IsConflict)} 字节原先没有来源");
            }
        }

        /// <summary>
        /// 这次读到的字节全是读立的来源、在各自出处上的位置依次相连（是原处一段连续的字节拷到这里来的），而且此刻原处那几格装的还是
        /// 这几个字节：这次读和在原处读同样宽的一段读到的东西逐字节相同。记下原处的地址；条件不成立就清掉上一轮记的。
        /// </summary>
        private void NoteOrigin(SemanticExpression.RuntimeIntrinsic load, long frame, ByteSource[] bytes, Dictionary<long, ByteSource> state)
        {
            _origins.Remove(load);
            _atOrigin.Remove(load);
            if (_readOrigins.Count == 0 || bytes.Length == 0)
            {
                return;
            }

            (long Frame, SemanticExpression Base, long Displacement)? origin = null;
            for (var index = 0; index < bytes.Length; index++)
            {
                if (bytes[index].Value is not { } source || !_readOrigins.TryGetValue(source, out var born))
                {
                    return;
                }

                var start = (born.Frame + bytes[index].Index - index, born.Base, born.Displacement + bytes[index].Index - index);
                if (origin is null)
                {
                    origin = start;
                }
                else if (origin.Value.Frame != start.Item1)
                {
                    return;
                }
            }

            if (origin is not { } found)
            {
                return;
            }

            if (found.Frame == frame)
            {
                _atOrigin.Add(load);
                return;
            }

            for (var index = 0; index < bytes.Length; index++)
            {
                if (!state.TryGetValue(found.Frame + index, out var held) || !SameByte(held, bytes[index]))
                {
                    return;
                }
            }

            _origins[load] = (found.Base, found.Displacement);
        }

        /// <summary>顺着别名找到这个字节最早的名字。</summary>
        private ByteSource Root(ByteSource item)
        {
            for (var depth = 0; depth < 8 && item.Value is { } source && _aliases.TryGetValue((source.Key, item.Index), out var earlier); depth++)
            {
                item = earlier;
            }

            return item;
        }

        /// <summary>两个名字是不是同一个字节（没来源的字节和谁都不是同一个）。</summary>
        private bool SameByte(ByteSource left, ByteSource right) =>
            !left.IsConflict
            && !right.IsConflict
            && (left.SameAs(right) || _aliases.Count > 0 && Root(left).SameAs(Root(right)));

        /// <summary>
        /// 按别名把一串字节收齐：依次正好是某颗来源的全部字节（哪怕其中几个记在别的名字下）就写成那颗来源；
        /// 不然把能接上前一个字节的接上，连续段尽量长。没有别名、或有没来源的字节时原样返回。
        /// </summary>
        private ByteSource[] Normalize(ByteSource[] bytes)
        {
            if (bytes.Length == 0 || bytes.Any(item => item.IsConflict))
            {
                return bytes;
            }

            if (NormalizeSameEpochHeap(bytes) is { } unifiedHeap)
            {
                return unifiedHeap;
            }

            if (NormalizeSameOriginOverlap(bytes) is { } unifiedOverlap)
            {
                return unifiedOverlap;
            }

            if (_aliases.Count == 0)
            {
                return bytes;
            }

            // 候选：某个字节（按最早的名字，或按原名）正好是一颗这么宽的来源里同一位置的字节。
            var tried = new HashSet<string>(StringComparer.Ordinal);
            for (var pass = 0; pass < 2; pass++)
            {
                for (var position = 0; position < bytes.Length; position++)
                {
                    var named = pass == 0 ? Root(bytes[position]) : bytes[position];
                    if (named.Value is not { Constant: false } candidate
                        || named.Index != position
                        || candidate.Width != bytes.Length
                        || !tried.Add(candidate.Key))
                    {
                        continue;
                    }

                    var whole = true;
                    for (var index = 0; index < bytes.Length && whole; index++)
                    {
                        whole = SameByte(bytes[index], new ByteSource(candidate, index));
                    }

                    if (whole)
                    {
                        return Enumerable.Range(0, bytes.Length).Select(index => new ByteSource(candidate, index)).ToArray();
                    }
                }
            }

            ByteSource[]? joined = null;
            for (var position = 1; position < bytes.Length; position++)
            {
                var previous = (joined ?? bytes)[position - 1];
                if (previous.Value is not { Constant: false } source || previous.Index + 1 >= source.Width)
                {
                    continue;
                }

                var next = new ByteSource(source, previous.Index + 1);
                if (!bytes[position].SameAs(next) && SameByte(bytes[position], next))
                {
                    joined ??= (ByteSource[])bytes.Clone();
                    joined[position] = next;
                }
            }

            return joined ?? bytes;
        }

        /// <summary>
        /// 同一纪元里对帧外同一段内存的重叠读（clang 拆 44 字节结构体拷贝为 <c>[+48..+64)</c> 与 <c>[+60..+76)</c> 再先后溅到栈上）：
        /// 字节虽来自两颗不同的读来源，但在同一堆纪元下对应同一连续地址区间；若其中一颗来源恰好盖满这整段，收齐为那一颗来源。
        /// </summary>
        private ByteSource[]? NormalizeSameEpochHeap(ByteSource[] bytes)
        {
            if (_heapReadEpochs.Count == 0 || WholeSource(bytes) is not null)
            {
                return null;
            }

            AddressForm? start = null;
            var epoch = -1;
            var candidates = new List<Source>();
            var seen = new HashSet<string>(StringComparer.Ordinal);
            for (var position = 0; position < bytes.Length; position++)
            {
                if (bytes[position].Value is not { Constant: false } source
                    || HeapOriginSameEpoch(source.Value) is not { } origin)
                {
                    return null;
                }

                if (epoch < 0)
                {
                    epoch = origin.Epoch;
                }
                else if (origin.Epoch != epoch)
                {
                    return null;
                }

                var first = origin.Address.Offset(bytes[position].Index - position);
                if (start is null)
                {
                    start = first;
                }
                else if (!start.SameAs(first))
                {
                    return null;
                }

                if (source.Width == bytes.Length && seen.Add(source.Key))
                {
                    candidates.Add(source);
                }
            }

            if (start is null)
            {
                return null;
            }

            foreach (var candidate in candidates)
            {
                if (HeapOriginSameEpoch(candidate.Value) is { } origin
                    && origin.Epoch == epoch
                    && origin.Address.SameAs(start))
                {
                    return Enumerable.Range(0, bytes.Length).Select(index => new ByteSource(candidate, index)).ToArray();
                }
            }

            return null;
        }

        /// <summary>
        /// 跨分支汇合的重叠未对齐拷贝（clang 搬运 11B/12B/15B 结构体尾巴时，在每个前驱块里分别发 <c>ldur x10, [src, #13]</c>（8B）
        /// 与 <c>ldr w8, [src, #20]</c>（4B），汇合块再写 <c>[dst+0..+8)</c> 与 <c>[dst+7..+11)</c>）：
        /// 第 7 字节被后一条重叠写覆写成 <c>tail[0]</c>，但每条到达前驱块里两条读指向的正是同一块帧/堆上相隔 <c>split</c> 字节的
        /// 同一段内存且其间无冲突写入，因此 <c>tail[tailStart + d] == primary[split + d]</c> 恒成立，整段就是 <c>primary</c>。
        /// </summary>
        private ByteSource[]? NormalizeSameOriginOverlap(ByteSource[] bytes)
        {
            if (bytes.Length < 2
                || WholeSource(bytes) is not null
                || bytes[0].Value is not { Constant: false } primary
                || bytes[0].Index != 0
                || primary.Width != bytes.Length)
            {
                return null;
            }

            var split = 1;
            while (split < bytes.Length
                && bytes[split].Value is { } current
                && current.Key == primary.Key
                && bytes[split].Index == split)
            {
                split++;
            }

            if (split >= bytes.Length
                || bytes[split].Value is not { Constant: false } tail
                || tail.Key == primary.Key)
            {
                return null;
            }

            var tailStart = bytes[split].Index;
            var tailLen = bytes.Length - split;
            for (var index = split; index < bytes.Length; index++)
            {
                if (bytes[index].Value is not { } item
                    || item.Key != tail.Key
                    || bytes[index].Index != tailStart + (index - split))
                {
                    return null;
                }
            }

            var locA = UnwrapCopiedLocal(primary.Value);
            var locB = UnwrapCopiedLocal(tail.Value);
            if (locA is null || locB is null || locA.Id == locB.Id)
            {
                return null;
            }

            var defsA = new Dictionary<int, (int Index, SemanticExpression Value)>();
            var defsB = new Dictionary<int, (int Index, SemanticExpression Value)>();
            foreach (var block in _method.Blocks)
            {
                for (var idx = 0; idx < block.Statements.Length; idx++)
                {
                    if (block.Statements[idx] is not SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var assignedValue })
                    {
                        continue;
                    }

                    if (assigned.Id == locA.Id)
                    {
                        if (!defsA.TryAdd(block.Id, (idx, assignedValue)))
                        {
                            return null;
                        }
                    }
                    else if (assigned.Id == locB.Id)
                    {
                        if (!defsB.TryAdd(block.Id, (idx, assignedValue)))
                        {
                            return null;
                        }
                    }
                }
            }

            if (defsA.Count == 0 || defsA.Count != defsB.Count)
            {
                return null;
            }

            foreach (var (blockId, defA) in defsA)
            {
                if (!defsB.TryGetValue(blockId, out var defB))
                {
                    return null;
                }

                if (UnwrapSingleLoad(defA.Value) is not { } loadA
                    || UnwrapSingleLoad(defB.Value) is not { } loadB
                    || Width(loadA) < bytes.Length
                    || Width(loadB) < tailStart + tailLen)
                {
                    return null;
                }

                var isFrame = false;
                long frameA = 0;
                if (FrameOffset(loadA.Arguments) is { } fA && FrameOffset(loadB.Arguments) is { } fB)
                {
                    if (fB + tailStart != fA + split)
                    {
                        return null;
                    }

                    isFrame = true;
                    frameA = fA;
                }
                else if (HeapAddress(loadA.Arguments) is { } hA && HeapAddress(loadB.Arguments) is { } hB)
                {
                    if (!hA.Offset(split).SameAs(hB.Offset(tailStart)))
                    {
                        return null;
                    }
                }
                else
                {
                    return null;
                }

                var block = _method.Blocks.First(b => b.Id == blockId);
                var lo = Math.Min(defA.Index, defB.Index);
                var hi = Math.Max(defA.Index, defB.Index);
                for (var mid = lo + 1; mid < hi; mid++)
                {
                    var midStmt = block.Statements[mid];
                    if (SemanticExpressionWalk.All(midStmt).Any(node =>
                        node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                        || node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal)))
                    {
                        return null;
                    }

                    if (midStmt is SemanticStatement.StoreIntrinsic)
                    {
                        if (!isFrame
                            || !_stores.TryGetValue(midStmt, out var midShape)
                            || midShape.Frame is not { } midFrame)
                        {
                            return null;
                        }

                        var midEnd = midFrame + midShape.Values.Length * midShape.LaneWidth;
                        if (midFrame < frameA + bytes.Length && frameA < midEnd)
                        {
                            return null;
                        }
                    }
                    else if (!isFrame && midStmt is SemanticStatement.Assign { Target: not SemanticExpression.Local })
                    {
                        return null;
                    }
                }
            }

            return Enumerable.Range(0, bytes.Length).Select(index => new ByteSource(primary, index)).ToArray();

            SemanticExpression.Local? UnwrapCopiedLocal(SemanticExpression expr)
            {
                var current = expr;
                for (var depth = 0; depth < 6; depth++)
                {
                    if (current is SemanticExpression.Local local)
                    {
                        if (_assignmentCounts.GetValueOrDefault(local.Id) == 1
                            && _definitions.TryGetValue(local.Id, out var defined)
                            && defined is SemanticExpression.Local nextLocal)
                        {
                            current = nextLocal;
                            continue;
                        }

                        return local;
                    }

                    break;
                }

                return null;
            }

            SemanticExpression.RuntimeIntrinsic? UnwrapSingleLoad(SemanticExpression expr)
            {
                var current = expr;
                for (var depth = 0; depth < 6; depth++)
                {
                    if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load)
                    {
                        return load;
                    }

                    if (current is SemanticExpression.Local local
                        && _assignmentCounts.GetValueOrDefault(local.Id) == 1
                        && _definitions.TryGetValue(local.Id, out var defined))
                    {
                        current = defined;
                        continue;
                    }

                    break;
                }

                return null;
            }
        }

        /// <summary>
        /// 同纪元帧外读地址：允许地址中含有循环下标等多赋值局部，因为任何出现在 <see cref="_heapAddressLocals"/> 里的局部被改写时
        /// 都会推进 <see cref="_epoch"/>，同纪元保证所有原子局部在两次读之间未变。仅用于同纪元字节去重。
        /// </summary>
        private (AddressForm Address, int Epoch)? HeapOriginSameEpoch(SemanticExpression value)
        {
            for (var depth = 0;
                 depth < 8
                 && value is SemanticExpression.Local local
                 && _assignmentCounts.GetValueOrDefault(local.Id) == 1
                 && _definitions.TryGetValue(local.Id, out var defined);
                 depth++)
            {
                value = defined;
            }

            if (!_heapReadEpochs.TryGetValue(value, out var epoch)
                || value is not SemanticExpression.RuntimeIntrinsic load)
            {
                return null;
            }

            var address = AddressForm.Zero;
            foreach (var part in load.Arguments)
            {
                address = address.Plus(AddressForm.Of(part, _definitions));
            }

            if (address.IsConstant || address.Terms.ContainsKey(AddressForm.FrameAtom))
            {
                return null;
            }

            return (address, epoch);
        }

        /// <summary>
        /// 拿到栈地址的调用能写的只有那几颗地址指向的对象。按 C / C++ 的对象模型，经指针只能访问它所指的那个对象，对象从指针往上占；
        /// 指针下面的格子是别的对象（编译器的溢出格、别的局部），被调方碰不到——FGS 方法把 args 数组、返回缓冲交给 invoker 之后，
        /// 入口处溢出的 MethodInfo 那一格照样还是它（Mirror SyncList.OnDeserializeDelta 的 RGCTX 链靠这次读回认出来）。
        /// alloca 出来的块（随 sp 挪动的运行期地址）本来就不算帧上的地址。所以只作废交出去的最低那个帧偏移往上的字节；
        /// 交出去的帧地址说不出偏移（几处赋值的帧地址局部）就整片作废。
        /// </summary>
        private bool MayWriteBelowFloor(SemanticExpression.Call call) =>
            call.Method?.DeclaringType is { Name: "Unsafe" or "MemoryMarshal" or "MemoryExtensions" }
            || PassesFrameToNativePointer(call);

        private bool PassesFrameToNativePointer(SemanticExpression.Call call)
        {
            if (call.ParameterTypes.IsDefaultOrEmpty)
            {
                return false;
            }

            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
            {
                if (call.ParameterTypes[i] is TypeConstraint.NativePointer && IsFrameAddress(call.Arguments[i]))
                {
                    return true;
                }
            }

            return false;
        }

        private void ClobberEscaped(IEnumerable<SemanticExpression> arguments, Dictionary<long, ByteSource> state, bool mayWriteBelowFloor = false)
        {
            if (mayWriteBelowFloor)
            {
                NoteHandedOutHolders(state, long.MinValue);
                state.Clear();
                return;
            }

            long? lowest = null;
            foreach (var argument in arguments)
            {
                if (!IsFrameAddress(argument))
                {
                    continue;
                }

                if (FrameOffset([argument]) is not { } offset)
                {
                    NoteHandedOutHolders(state, long.MinValue);
                    state.Clear();
                    return;
                }

                lowest = Math.Min(lowest ?? offset, offset);
            }

            // 交出去的那片里还装着调用结果的字节：被调方（memcpy 的源、按地址传的实参）读的就是那颗结果，它还经内存被读。
            // TerrainGLBExporter.BuildGlbEntries：`entries[i]` 的 sret 结果前 0x68 字节 memcpy 走，只有最后 8 字节是普通读；
            // 以前普通读前递完就把调用上的缓冲摘了，memcpy 读到的成了帧上回边带来的上一圈的值（错码）。
            if (lowest is { } handed)
            {
                NoteHandedOutHolders(state, handed);
            }

            if (lowest is not { } floor)
            {
                return;
            }

            // 逃逸是传递的：交出去的那片里存着的帧地址，被调方经它同样写得到（FGS 方法经 invoker 调 `TryGetValue(key, out index)`，
            // args[] 那一格放的是 `&index`，index 在 args[] 下面：spine OrderedDictionary.Contains 的 `values[index]` 曾读成初始化的 `values[0]`）。
            // 那颗地址往上也作废；说不出偏移就整片作废。
            for (var widened = true; widened;)
            {
                widened = false;
                foreach (var (key, source) in state)
                {
                    if (key < floor || source.Value is not { } held || !IsFrameAddress(held.Value))
                    {
                        continue;
                    }

                    if (FrameOffset([held.Value]) is not { } inner)
                    {
                        state.Clear();
                        return;
                    }

                    if (inner < floor)
                    {
                        floor = inner;
                        widened = true;
                        break;
                    }
                }
            }

            if (Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 交出去的帧地址最低 {floor}，作废它往上的 {state.Keys.Count(key => key >= floor)} / {state.Count} 字节");
            }

            foreach (var key in state.Keys.Where(key => key >= floor).ToList())
            {
                state.Remove(key);
            }
        }

        private static IEnumerable<SemanticExpression> Wrap(SemanticExpression? expression) =>
            expression is null ? [] : [expression];

        private bool PassesFrameOnStack(SemanticExpression.Call call, Dictionary<long, ByteSource> state)
        {
            if (!_bodyStackPointerKnown)
            {
                _bodyStackPointer = FramePointerAddressFolding.BodyStackPointer(_definitions);
                _bodyStackPointerKnown = true;
            }

            foreach (var argument in call.Arguments)
            {
                if (!StackArgumentBinding.IsPlaceholder(argument, out var offset, out var size, out var tailCall)
                    || StackArgumentBinding.CallStackPointer(tailCall, _bodyStackPointer) is not { } sp)
                {
                    continue;
                }

                for (var position = 0; position < Math.Max(size, 1); position++)
                {
                    if (state.TryGetValue(sp + offset + position, out var source)
                        && source.Value is { } value
                        && IsFrameAddress(value.Value))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        /// <summary>
        /// il2cpp 对值类型做约束调用（ToString / GetHashCode / Equals……）时在栈上造一个假装箱对象（Il2CppFakeBox，2020–6000 同一布局）：
        /// [A] = klass，[A+8] = monitor = UINTPTR_MAX（IL2CPP_FAKE_BOX_SENTRY，真对象的 monitor 不会是它），值从 A+16 起。
        /// 接收者（具名调用的 this、未解析调用的第一个实参）是这样的 A 时，被调用的是那颗值本身：记下调用那一刻 A+16 起的字节。
        /// </summary>
        private void NoteFakeBox(SemanticExpression call, SemanticExpression? receiver, Dictionary<long, ByteSource> state)
        {
            // 接收者是几处栈地址汇合出来的局部（两个假装箱汇到同一次调用）：这一处改写不了，它读的装箱也就不能当死写删；
            // 整个方法的假装箱都留给后面按装箱语义收的那一趟。
            if (receiver is SemanticExpression.Local { Id: var holder } && (_frameHolders ??= FrameHolders(_method, _definitions)).Contains(holder))
            {
                _mergedFakeBox = true;
                return;
            }

            if (receiver is null || FrameOffset([receiver]) is not { } box)
            {
                return;
            }

            for (var index = 0; index < 8; index++)
            {
                if (!state.TryGetValue(box + index, out var klass)
                    || klass.IsConflict
                    || !state.TryGetValue(box + 8 + index, out var sentinel)
                    || sentinel.IsConflict
                    || !sentinel.Value!.Constant
                    || ((sentinel.Value.Bits >> (sentinel.Index * 8)) & 0xFF) != 0xFF)
                {
                    return;
                }
            }

            var value = new ByteSource[BoxBytes(KlassType(state[box].Value!.Value))];
            for (var index = 0; index < value.Length; index++)
            {
                value[index] = state.TryGetValue(box + 16 + index, out var source) ? source : ByteSource.Conflict;
            }

            _fakeBoxes[call] = (state[box].Value!, value);
            _sites[call] = _current!;
            _siteEpochs[call] = _epoch;
        }

        /// <summary>已解析调用拿到的一段帧：哪个操作数（-1 是 this）、从哪起、多少字节、按什么类型理解、是不是按值副本。</summary>
        private sealed record FrameRegion(SemanticExpression Address, int Index, long Frame, int Size, TypeKey Type, bool Copy);

        /// <summary>被调方经 this / ref 写过的那段帧：调用之后那些字节是一颗新值，用到时在调用之后落成快照局部。</summary>
        private sealed record Snapshot(Source Source, SemanticExpression.Local Holder, SemanticExpression Address, int Size);

        /// <summary>超过 16 字节的按值实参（经指针传调用方的副本）：调用那一刻副本里的字节，按实参位置记。</summary>
        private readonly Dictionary<SemanticExpression, Dictionary<int, (ByteSource[] Bytes, TypeKey Type)>> _byValueArguments = new(ReferenceEqualityComparer.Instance);

        /// <summary>寄存器放不下、落进出参区的结构体实参（还是占位的那几个）：调用那一刻出参区里的字节，按实参位置记。</summary>
        private readonly Dictionary<SemanticExpression, Dictionary<int, (ByteSource[] Bytes, TypeKey Type)>> _stackArguments = new(ReferenceEqualityComparer.Instance);

        private long? _bodyStackPointer;
        private bool _bodyStackPointerKnown;

        /// <summary>
        /// 栈传的结构体实参：被调方从调用时的 sp 往上读。记下那一刻 [sp + 偏移, + 大小) 的来源，改写时按整颗值或帧外字段填占位。
        /// clang 拷字段进出参区时分段随意（Ped.DrawHealthBar 把 PedManager 上两个 Color 拆成 s / x 寄存器各几段写下去），
        /// 逐格看对不上分量，逐字节看是同一段对象内存。
        /// </summary>
        private void NoteStackArguments(SemanticExpression.Call call, Dictionary<long, ByteSource> state)
        {
            if (!_bodyStackPointerKnown)
            {
                _bodyStackPointer = FramePointerAddressFolding.BodyStackPointer(_definitions);
                _bodyStackPointerKnown = true;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (!StackArgumentBinding.IsPlaceholder(call.Arguments[index], out var offset, out var size, out var tailCall)
                    || call.Arguments[index].Type is not TypeConstraint.ManagedValue { Type: var type }
                    || size <= 0
                    || StackArgumentBinding.CallStackPointer(tailCall, _bodyStackPointer) is not { } sp)
                {
                    continue;
                }

                if (!_stackArguments.TryGetValue(call, out var arguments))
                {
                    _stackArguments[call] = arguments = [];
                }

                arguments[index] = (Normalize(Enumerable.Range(0, size)
                    .Select(position => state.TryGetValue(sp + offset + position, out var source) ? source : ByteSource.Conflict)
                    .ToArray()), type);
                _sites[call] = _current!;
                _siteEpochs[call] = _epoch;
            }
        }

        private readonly Dictionary<SemanticStatement, Dictionary<long, Snapshot>> _snapshots = new(ReferenceEqualityComparer.Instance);

        /// <summary>每次帧上的写最后一轮写下去的字节来源（按写入的先后，从写的起点算）。</summary>
        private readonly Dictionary<SemanticStatement, ByteSource[]> _storeBytes = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 帧外内存（对象、数组）的纪元：每块开头、每次写到帧外、每个可能写堆的节点（调用、分配、认不出的内建）之后换一个新号。
        /// 同一纪元里，同一个地址读到的是同一份字节。帧上的写不换纪元：托管代码拿不到指向本帧的堆指针。
        /// </summary>
        private int _epoch;

        /// <summary>帧外的读（实例字段、基址 + 位移）在哪个纪元求值。</summary>
        private readonly Dictionary<SemanticExpression, int> _heapReadEpochs = new(ReferenceEqualityComparer.Instance);

        /// <summary>参与过帧外读地址计算的多赋值局部（如循环下标）：被重新赋值时换纪元，使同块同纪元内的重叠读能按线性地址对齐。</summary>
        private readonly HashSet<int> _heapAddressLocals = [];

        /// <summary>登记按值实参的那次调用，实参求值时的纪元。</summary>
        private readonly Dictionary<SemanticExpression, int> _siteEpochs = new(ReferenceEqualityComparer.Instance);

        /// <summary>读、算术、地址运算、元数据引用、SSA 选择、纯寄存器运算（<c>arm64.fmin</c>……）不写堆；获取/volatile 读与其它节点换纪元。</summary>
        private static bool LeavesHeapAlone(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Unknown
                or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.RuntimeIntrinsic intrinsic when FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic) => false,
            SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.MemoryBarrier } => false,
            SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.memory_barrier" } => false,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("load.", StringComparison.Ordinal)
                || name.StartsWith("metadata.", StringComparison.Ordinal)
                || name is "ssa.select" or "insert.compound_part" or "ptr.add" or "ptr.subtract" or "unknown" or StackArgumentBinding.PlaceholderName
                || PureRegisterOperation(name),
            _ => false
        };

        /// <summary>
        /// 按寄存器 lane 拼出来的 HFA 值（<c>new Rect(s0, s1, s2, s3)</c>，ABI 绑定时打的包，不是带副作用的用户构造器）：
        /// 仅限已知纯值类型构造或明确带 ABI 打包证据的节点，绝不对任意用户自定义 HFA 结构体构造器免除堆纪元推进。
        /// </summary>
        private bool PackedHfa(SemanticExpression expression) =>
            expression is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue managed, Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true } packed
            && (_lookup as IAbiLayoutClassifier)?.Classify(managed) is { IsHomogeneousFloatingAggregate: true } hfa
            && hfa.HomogeneousElementCount == packed.Arguments.Length
            && (KnownPureCalls.IsPure(packed)
                || packed.Evidence.Items.Any(item => item.RuleId.Contains("hfa", StringComparison.OrdinalIgnoreCase)
                    || item.RuleId.Contains("abi", StringComparison.OrdinalIgnoreCase)
                    || item.RuleId.Contains("register-value", StringComparison.OrdinalIgnoreCase)));

        /// <summary>
        /// 降层没认出来、按助记符留成 <c>arm64.助记符[.修饰]</c> 的指令里只碰寄存器的那些（浮点 / 整数运算、比较、lane 重排、位域）。
        /// 名单之外的（访存、写回、系统寄存器、调用）照旧当作可能写堆。
        /// </summary>
        private static bool PureRegisterOperation(string name)
        {
            if (!name.StartsWith("arm64.", StringComparison.Ordinal))
            {
                return false;
            }

            var rest = name["arm64.".Length..];
            var dot = rest.IndexOf('.');
            var mnemonic = dot < 0 ? rest : rest[..dot];
            return mnemonic is "condition" or "nzcv"
                || PureMnemonics.Contains(mnemonic)
                || mnemonic.StartsWith("frint", StringComparison.Ordinal)
                || mnemonic.StartsWith("fcvt", StringComparison.Ordinal)
                || mnemonic.StartsWith("fcm", StringComparison.Ordinal);
        }

        private static readonly HashSet<string> PureMnemonics = new(StringComparer.Ordinal)
        {
            "fmin", "fmax", "fminnm", "fmaxnm", "fabs", "fneg", "fsqrt", "sqrt", "fabd", "fadd", "faddp", "fsub", "fmul", "fnmul", "fmla", "fmls",
            "dup", "lane_splat", "ext", "ins", "zip1", "zip2", "uzp1", "uzp2", "trn1", "trn2", "rev64", "bsl", "bit", "bif",
            "bfi", "bfxil", "ubfx", "sbfx", "ubfiz", "sbfiz", "add", "sub", "mul", "madd", "smaddl", "umaddl", "smulh", "smull", "umull",
            "and", "orr", "eor", "bic", "mvn", "neg", "abs", "lsl", "ror", "umin", "umax", "smin", "smax", "min", "max", "cmp", "exp2"
        };

        /// <summary>帧外的地址：线性形里的原子都不变（形参、只赋值一次的局部），且不含帧基址。</summary>
        private AddressForm? HeapAddress(IEnumerable<SemanticExpression> parts)
        {
            var address = AddressForm.Zero;
            foreach (var part in parts)
            {
                address = address.Plus(AddressForm.Of(part, _definitions));
            }

            return address.IsConstant
                   || address.Terms.ContainsKey(AddressForm.FrameAtom)
                   || !address.Terms.Keys.All(key => StableAddress(address.Atoms[key]))
                ? null
                : address;
        }

        /// <summary>一颗值是在哪个纪元、从帧外哪个地址读来的（顺着只赋值一次的局部找到那次读）。实例字段按元数据的位移化成地址。</summary>
        private (AddressForm Address, int Epoch)? HeapOrigin(SemanticExpression value, int nesting = 0)
        {
            for (var depth = 0;
                 depth < 8
                 && value is SemanticExpression.Local local
                 && _assignmentCounts.GetValueOrDefault(local.Id) == 1
                 && _definitions.TryGetValue(local.Id, out var defined);
                 depth++)
            {
                value = defined;
            }

            // 一次多寄存器读里的一条 lane（`ldp s5, s6, [x8, #0xbc]` 降层成 load.compound 再取 lane）：那次读的起点再加
            // lane 号 × lane 宽（降层时从指令记下的 AccessWidth）。第 0 条从起点开始，用不着宽度。
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var index] } part
                && SemanticConstants.TryInt64(index, out var lane)
                && (lane == 0 || part.AccessWidth > 0)
                && nesting < 4)
            {
                return HeapOrigin(whole, nesting + 1) is { } read
                    ? (read.Address.Offset(lane * part.AccessWidth), read.Epoch)
                    : null;
            }

            if (!_heapReadEpochs.TryGetValue(value, out var epoch))
            {
                return null;
            }

            var address = value switch
            {
                SemanticExpression.Field { Receiver: { } receiver, IsStatic: false, Key: var key } => HeapFieldAddress(receiver, key, 0),
                SemanticExpression.RuntimeIntrinsic load => HeapAddress(load.Arguments),
                _ => null
            };
            return address is null ? null : (address, epoch);
        }

        /// <summary>
        /// 帧外一个实例字段的地址。值类型字段里的字段（`ped.&lt;Velocity&gt;k__BackingField.z`）是外层字段的地址再加内层在值类型里的位移。
        /// </summary>
        private AddressForm? HeapFieldAddress(SemanticExpression receiver, FieldKey key, int depth)
        {
            if (receiver is SemanticExpression.Field { Receiver: { } outer, IsStatic: false, Key: var outerKey, Type: TypeConstraint.ManagedValue { Type: var owner } })
            {
                return depth < 4 && ValueFieldOffset(owner, key) is { } inner && HeapFieldAddress(outer, outerKey, depth + 1) is { } start
                    ? start.Offset(inner)
                    : null;
            }

            return _lookup?.InstanceFieldOffset(key) is { } offset ? HeapAddress([receiver])?.Offset(offset) : null;
        }

        /// <summary>
        /// 副本里的字节依次正好是同一段帧外内存 <c>[起点, 起点 + n)</c> 的全部字节，读的纪元就是这次使用时的纪元（其间堆没变过）：
        /// 传的就是那段内存里的值。元数据在那个位移上正好是这个类型的实例字段时，写成那个字段。
        /// </summary>
        private SemanticExpression? HeapValue(ByteSource[] bytes, TypeKey type, int siteEpoch)
        {
            AddressForm? start = null;
            for (var position = 0; position < bytes.Length; position++)
            {
                if (bytes[position].IsConflict
                    || bytes[position].Value is not { Constant: false } source
                    || HeapOrigin(source.Value) is not { } origin
                    || origin.Epoch != siteEpoch)
                {
                    return null;
                }

                var first = origin.Address.Offset(bytes[position].Index - position);
                if (start is null)
                {
                    start = first;
                }
                else if (!start.SameAs(first))
                {
                    return null;
                }
            }

            if (start is null
                || !start.TrySingleBase(out _, out var root, out var offset))
            {
                return null;
            }

            // 按值传进来的大结构体（AAPCS64 经地址传）从头到尾整段读出来：那段内存就是这个形参本身。
            if (offset == 0
                && root.Type is TypeConstraint.ManagedValue { Type: var whole }
                && TypeKey.SameDefinition(whole, type)
                && _lookup?.UnboxedInstanceSize(whole, _method.Method.DeclaringType) == bytes.Length)
            {
                return root;
            }

            if (root.Type is not TypeConstraint.ManagedReference { Type: { } owner }
                || _lookup?.FindInstanceField(owner, offset, _method.Method.DeclaringType) is not { Type: TypeConstraint.ManagedValue { Type: var fieldType } } field
                || !TypeKey.SameDefinition(fieldType, type)
                || _lookup.UnboxedInstanceSize(fieldType, _method.Method.DeclaringType) != bytes.Length)
            {
                return null;
            }

            return new SemanticExpression.Field(field.Key, root, false, field.Type, root.Evidence);
        }

        /// <summary>
        /// 同一块里几次写合起来，正好把同一颗值的全部字节按原来的顺序写进一段帧 <c>[d, d+n)</c>：那是一次整颗赋值。
        /// clang 展开的 memcpy 用 q / d / s 寄存器分段，段可以重叠——重叠的那几个字节两次写的都是同一颗值的同一个字节。
        /// 第一次到最后一次写之间没有读这段帧、没有拿到帧地址的调用、没有别的写落进这段时，收成在最后那次写的位置写那颗值本身，
        /// 其余几次删掉。那颗值在那里仍要成立，地址也要原样可用。
        /// </summary>
        private Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>> CoalescedCopies()
        {
            var plans = new Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>>(ReferenceEqualityComparer.Instance);
            foreach (var block in _method.Blocks)
            {
                var groups = new Dictionary<(string Key, string Destination, long Start), List<int>>();
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (_storeBytes.TryGetValue(statement, out var bytes)
                        && Destination(_stores[statement]) is var (destination, position, _)
                        && CopiedPart(bytes) is { } part)
                    {
                        var key = (part.Source.Key, destination, position - part.First);
                        if (!groups.TryGetValue(key, out var members))
                        {
                            groups[key] = members = [];
                        }

                        members.Add(index);
                    }
                }

                foreach (var ((_, destinationKey, start), members) in groups)
                {
                    if (members.Count < 2)
                    {
                        continue;
                    }

                    var onFrame = destinationKey == FrameDestination;
                    var source = CopiedPart(_storeBytes[block.Statements[members[0]]])!.Value.Source;
                    var size = source.Width;
                    var covered = new bool[size];
                    var inside = true;
                    foreach (var member in members)
                    {
                        var statement = block.Statements[member];
                        var offset = Destination(_stores[statement])!.Value.Position - start;
                        var length = _storeBytes[statement].Length;
                        if (offset < 0 || offset + length > size)
                        {
                            inside = false;
                            break;
                        }

                        Array.Fill(covered, true, (int)offset, length);
                    }

                    var last = block.Statements[members[^1]];
                    var head = members.Select(member => block.Statements[member]).FirstOrDefault(statement => Destination(_stores[statement])!.Value.Position == start);
                    // 帧外按剥掉常数位移之后的基址写：几段写的地址形状可以各不相同（寄存器里先加好的、ptr.add 的、带立即数的）。
                    ImmutableArray<SemanticExpression> address = head is null
                        ? []
                        : !onFrame && Destination(_stores[head])!.Value.Root is { } root
                            ? [root, new SemanticExpression.Constant(start, new TypeConstraint.Integer(64, Signedness.Unknown, root.Evidence), root.Evidence)]
                            : _stores[head].Address;
                    if (Trace)
                    {
                        Console.Error.WriteLine(
                            $"[framecopy] {_method.Method.Name} 拷贝组 {source.Key}@{start}+{size} 写{members.Count}次 inside={inside} covered={covered.All(item => item)} head={head is not null} "
                            + $"value={source.Value.Type is TypeConstraint.ManagedValue} natural={NaturalWidth(source.Value)} holds={Transportable(source.Value) || StillHolds(source, last)} "
                            + $"address={head is not null && address.All(StableAddress)} quiet={(onFrame ? QuietBetween(block, members, start, size) : QuietOffFrame(block, members))} frame={onFrame}");
                    }

                    if (!inside
                        || !covered.All(item => item)
                        || head is null
                        || source.Value.Type is not TypeConstraint.ManagedValue
                        || NaturalWidth(source.Value) is var natural && natural != 0 && natural != size
                        || !(Transportable(source.Value) || StillHolds(source, last))
                        || !address.All(StableAddress)
                        || !(onFrame ? QuietBetween(block, members, start, size) : QuietOffFrame(block, members))
                        || onFrame && ReadInPieces(source, start, size))
                    {
                        continue;
                    }

                    foreach (var member in members)
                    {
                        plans[block.Statements[member]] = [];
                    }

                    // 与 PiecewiseCopyFolding 收出的整颗写同一写法：store.unknown(S, 基址, 位移)，下游的字段 / 元素 / 栈槽折叠按它认整颗赋值。
                    plans[last] = [new SemanticStatement.StoreIntrinsic(
                        "store.unknown",
                        [source.Value, .. address],
                        last.Evidence)
                    {
                        AccessWidth = size
                    }];
                    _folded++;
                    Report("整颗拷贝", ((SemanticStatement.StoreIntrinsic)last).Arguments[^1], source.Value);
                }
            }

            return plans;
        }

        /// <summary>
        /// 写进 [start, start+size) 的这颗值之后被按块读（读到的是它的一部分字节）：那段帧是逐块搬运的中转，
        /// 不是被当成一颗值用掉的；收成整颗写只会让按块读的那些读找不到各自的那一块。
        /// </summary>
        private bool ReadInPieces(Source source, long start, int size) =>
            _loads.Any(pair =>
                FrameOffset(((SemanticExpression.RuntimeIntrinsic)pair.Key).Arguments) is { } read
                && read < start + size
                && start < read + pair.Value.Length
                && pair.Value.Any(item => !item.IsConflict && (ReferenceEquals(item.Value, source) || item.Value!.Key == source.Key))
                && WholeSource(pair.Value) is null);

        /// <summary>地址在整个方法里不变：常数、形参、至多赋值一次的局部（入口 sp 这种从不赋值的活入值也算）以及它们的和。</summary>
        private bool StableAddress(SemanticExpression address) => address switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter => true,
            SemanticExpression.Local local => _assignmentCounts.GetValueOrDefault(local.Id) <= 1,
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary => StableAddress(binary.Left) && StableAddress(binary.Right),
            _ => false
        };

        private const string FrameDestination = "\u0001frame";

        /// <summary>
        /// 写的目的地：帧上的写按相对入口 sp 的位移；帧外的写（对象字段、数组元素）按基址表达式加常数位移。
        /// 基址里有一个不是常数的部分就算不出来。基址上的常数位移先剥下来：位移不在 <c>str q</c> 的立即数范围里时编译器先
        /// <c>add x8, x0, #312</c> 再 <c>str q1, [x8]</c>（FortuneManager 里 40 字节 ObscuredDouble 数组的奇数格，
        /// 同一格另一段写成 <c>str q0, [ptr.add(328, x0)]</c>、末 8 字节 <c>str x, [x0, #344]</c>），三次写是同一个基址上的三段。
        /// 帧外的写还给出剥完的基址（<see cref="CoalescedCopies"/> 用它写整颗赋值）。
        /// </summary>
        private (string Key, long Position, SemanticExpression? Root)? Destination(StoreShape shape)
        {
            if (shape.Frame is { } frame)
            {
                return (FrameDestination, frame, null);
            }

            var (basis, offset) = shape.Address switch
            {
                [var only] => (only, 0L),
                [var first, var displacement] when SemanticConstants.TryInt64(displacement, out var constant) => (first, constant),
                _ => ((SemanticExpression?)null, 0L)
            };
            if (basis is null)
            {
                return null;
            }

            for (var guard = 0; guard < 4; guard++)
            {
                if (ConstantStep(basis, out var peeled, out var step)
                    || basis is SemanticExpression.Local { Id: var id }
                        && _assignmentCounts.GetValueOrDefault(id) <= 1
                        && _definitions.TryGetValue(id, out var held)
                        && ConstantStep(held, out peeled, out step))
                {
                    basis = peeled;
                    offset += step;
                    continue;
                }

                break;
            }

            return (SemanticDump.Expression(basis), offset, basis);
        }

        /// <summary><c>ptr.add(c, b)</c> / <c>ptr.add(b, c)</c> / <c>b + c</c> / <c>b - c</c>（c 常数）里的 b 与带符号的 c。</summary>
        private static bool ConstantStep(SemanticExpression address, out SemanticExpression basis, out long step)
        {
            (basis, step) = address switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                    when SemanticConstants.TryInt64(left, out var before) => (right, before),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                    when SemanticConstants.TryInt64(right, out var after) => (left, after),
                SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right }
                    when SemanticConstants.TryInt64(right, out var after) => (left, after),
                SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right }
                    when SemanticConstants.TryInt64(left, out var before) => (right, before),
                SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right }
                    when SemanticConstants.TryInt64(right, out var after) => (left, -after),
                _ => (address, 0L)
            };
            return !ReferenceEquals(basis, address);
        }

        /// <summary>
        /// 帧外目的地：组里第一次到最后一次写之间没有调用、没有组外的写、没有读帧外内存（堆上的读写可能与目的地别名）。
        /// 帧上的读不会落到堆上。
        /// </summary>
        private bool QuietOffFrame(SemanticBlock block, List<int> members)
        {
            var group = members.ToHashSet();
            for (var index = members[0]; index <= members[^1]; index++)
            {
                var statement = block.Statements[index];
                if (!group.Contains(index) && statement is SemanticStatement.StoreIntrinsic)
                {
                    return false;
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray:
                            return false;
                        case SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal):
                            return false;
                        case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load when FrameOffset(load.Arguments) is null:
                            return false;
                    }
                }
            }

            return true;
        }

        /// <summary>一次写的字节依次是同一颗（非常量）值从第 First 个起的连续字节时，给出那颗值。</summary>
        private static (Source Source, int First)? CopiedPart(ByteSource[] bytes)
        {
            if (bytes.Length == 0 || bytes[0].IsConflict || bytes[0].Value is not { Constant: false } source)
            {
                return null;
            }

            for (var index = 0; index < bytes.Length; index++)
            {
                if (bytes[index].IsConflict
                    || bytes[index].Index != bytes[0].Index + index
                    || !(ReferenceEquals(bytes[index].Value, source) || bytes[index].Value!.Key == source.Key))
                {
                    return null;
                }
            }

            return (source, bytes[0].Index);
        }

        /// <summary>组里第一次写到最后一次写之间：没有读 [start, start+size) 的帧读、没有拿到帧地址的调用、没有组外的写落进来。</summary>
        private bool QuietBetween(SemanticBlock block, List<int> members, long start, int size)
        {
            var group = members.ToHashSet();
            for (var index = members[0]; index <= members[^1]; index++)
            {
                var statement = block.Statements[index];
                if (!group.Contains(index)
                    && statement is SemanticStatement.StoreIntrinsic store
                    && (_stores.TryGetValue(statement, out var shape) ? shape.Frame is not { } other || other < start + size && start < other + shape.Values.Length * shape.LaneWidth : TouchesFrame(store.Arguments)))
                {
                    return false;
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                            when FrameOffset(load.Arguments) is { } read
                                 && read < start + size
                                 && start < read + Math.Max(1, Width(load)):
                            return false;
                        case SemanticExpression.Call call when PassesFrame(call.Arguments, call.Receiver, call.StructureReturn):
                            return false;
                        case SemanticExpression.RuntimeIntrinsic intrinsic
                            when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal) && PassesFrame(intrinsic.Arguments, null, null):
                            return false;
                    }
                }
            }

            return true;
        }

        /// <summary>
        /// 已解析调用拿到的帧地址都有界时，只作废被调方够得着的那几段，别的帧字节被调方拿不到地址，来源照旧。
        /// 界来自 CLI 与 AAPCS64：托管代码经 <c>ref T</c> / 值类型的 this 只碰 T 的那些字节（托管指针不能做算术、不能存进堆）；
        /// 超过 16 字节的按值结构体实参由调用方复制一份、只把副本地址交出去（AAPCS64 B.4），被调方碰的也只是副本那一段。
        /// this / ref 那段在调用之后是被调方留下的一颗新值；副本那段之后不再有意义，按冲突记。
        /// 有一个帧地址量不出界（形参类型不知道、≤16 字节的按值结构体里夹着帧地址、指针形参、sret）就返回假，交给整片作废。
        /// </summary>
        private bool StepBoundedCall(SemanticExpression.Call call, Dictionary<long, ByteSource> state)
        {
            var regions = new List<FrameRegion>();
            if (call.StructureReturn is { } buffer && IsFrameAddress(buffer))
            {
                return false;
            }

            if (call.Receiver is { } receiver && IsFrameAddress(receiver))
            {
                if (call.Method is not { } method || Region(receiver, -1, method.DeclaringType, copy: false) is not { } self)
                {
                    return false;
                }

                // ECMA-335 的基元类型不可变：它们的实例方法（ToString / Equals / CompareTo……）不改 this 指向的字节。
                // 只读，不作废也不造新值（`i.ToString()` 之后那一格仍是 i）。
                if (!IsCliPrimitive(method.DeclaringType))
                {
                    regions.Add(self);
                }
            }

            var parameters = call.ParameterTypes.IsDefault ? [] : call.ParameterTypes;
            for (var index = 0; index < call.Arguments.Length; index++)
            {
                var argument = call.Arguments[index];
                if (!IsFrameAddress(argument))
                {
                    continue;
                }

                var region = index < parameters.Length
                    ? parameters[index] switch
                    {
                        // `ref byte` 在 .NET 中广泛用作无界缓冲区首元素指针（BinaryPrimitives、Utf8Parser、MemoryMarshal 等），
                        // 除 System.Byte 自身方法外不能假定只碰 [o, o+1) 单字节。
                        TypeConstraint.ManagedByRef { Type: { } referenced }
                            when !(referenced is { Namespace: "System", Name: "Byte" }
                                && call.Method?.DeclaringType is not { Namespace: "System", Name: "Byte" })
                            => Region(argument, index, referenced, copy: false),
                        TypeConstraint.ManagedValue { Type: var copied } => Region(argument, index, copied, copy: true) is { Size: > 16 } copy ? copy : null,
                        _ => null
                    }
                    : null;
                if (region is null)
                {
                    return false;
                }

                regions.Add(region);
            }

            // 两段重叠（同一个地址交了两次）时谁先谁后说不清，按无界处理。
            if (regions.Any(left => regions.Any(right => !ReferenceEquals(left, right) && left.Frame < right.Frame + right.Size && right.Frame < left.Frame + left.Size)))
            {
                return false;
            }

            foreach (var copy in regions.Where(region => region.Copy))
            {
                if (!_byValueArguments.TryGetValue(call, out var arguments))
                {
                    _byValueArguments[call] = arguments = [];
                }

                arguments[copy.Index] = (Normalize(Enumerable.Range(0, copy.Size)
                    .Select(index => state.TryGetValue(copy.Frame + index, out var source) ? source : ByteSource.Conflict)
                    .ToArray()), copy.Type);
                _sites[call] = _current!;
                _siteEpochs[call] = _epoch;
            }

            foreach (var region in regions)
            {
                var written = region.Copy ? null : SnapshotOf(call, region);
                for (var index = 0; index < region.Size; index++)
                {
                    state[region.Frame + index] = written is null ? ByteSource.Conflict : new ByteSource(written, index);
                }
            }

            return true;
        }

        /// <summary>
        /// 带类型实参、或嵌在泛型类型里的类型：实参表非空、ECMA-335 名字里的 <c>`n</c>，
        /// 或实参直接写进名字（调用目标给出的 <c>Enumerator&lt;object&gt;</c>；编译器生成的 <c>&lt;Load&gt;d__13</c> 以 &lt; 开头，不算）。
        /// </summary>
        private static bool IsGenericDefinition(TypeKey type) =>
            !type.Arguments.IsEmpty
            || type.Name.Contains('`', StringComparison.Ordinal)
            || type.Namespace.Contains('`', StringComparison.Ordinal)
            || type.Name.EndsWith('>') && type.Name.IndexOf('<', StringComparison.Ordinal) > 0;

        /// <summary>ECMA-335 的内建基元值类型（元素类型 0x02–0x0D、0x18、0x19）。</summary>
        private static bool IsCliPrimitive(TypeKey type) =>
            type.Namespace == "System"
            && type.Arguments.IsEmpty
            && type.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
                or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr";

        /// <summary>类型 T 在帧地址上占的那一段：值类型按未装箱体积；引用类型（<c>ref string</c>）是一个指针。</summary>
        private FrameRegion? Region(SemanticExpression address, int index, TypeKey type, bool copy)
        {
            if (FrameOffset([address]) is not { } frame
                || _lookup?.IsValueType(type, _method.Method.DeclaringType) is not { } valueType)
            {
                return null;
            }

            // 泛型定义本身、或实参只有短名写在名字里（script.json 的 `Nullable<Color>`，短名查不出体积，退回定义表按指针宽算）量不出这次实例的体积：
            // 它的构造写 20 字节，按 16 算，第 5 个 float 读成了调用前清零的 0（sa Weapon：`Color.red` 的 alpha 成了 0）。`X<object>` 是共享实例，实参就是引用，量得准。
            if (valueType
                && type.Arguments.IsEmpty
                && (type.Name.Contains('`', StringComparison.Ordinal)
                    || type.Name.Contains('<', StringComparison.Ordinal) && !type.Name.Contains("<object", StringComparison.Ordinal) && !type.Name.StartsWith('<')))
            {
                return null;
            }

            var size = valueType ? _lookup.UnboxedInstanceSize(type, _method.Method.DeclaringType) ?? 0 : 8;
            return size > 0 && (valueType || !copy) ? new FrameRegion(address, index, frame, size, type, copy) : null;
        }

        /// <summary>
        /// 调用之后 this / ref 那段的字节：只在调用本身就是这条语句（表达式语句、赋给局部）时成立——语句里调用之后再没有别的写。
        /// 同一条语句同一段在各轮里是同一颗来源。
        /// </summary>
        private Source? SnapshotOf(SemanticExpression.Call call, FrameRegion region)
        {
            var whole = _current switch
            {
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Assign { Target: SemanticExpression.Local } assign => assign.Value,
                _ => null
            };
            // 泛型值类型不建：被调方若是共享代码，它的声明类型是共享那份（Enumerator&lt;object&gt;），不是这次的实例，
            // 照它定型会把字段类型说错（current 成了 object）。那段字节只作废。
            if (_current is null
                || !ReferenceEquals(whole, call)
                || IsGenericDefinition(region.Type)
                || _lookup?.IsValueType(region.Type, _method.Method.DeclaringType) is not true)
            {
                return null;
            }

            if (!_snapshots.TryGetValue(_current, out var byFrame))
            {
                _snapshots[_current] = byFrame = [];
            }

            if (!byFrame.TryGetValue(region.Frame, out var snapshot))
            {
                var holder = new SemanticExpression.Local(_nextLocal++, null, new TypeConstraint.ManagedValue(region.Type, call.Evidence), call.Evidence);
                _assignmentCounts[holder.Id] = 1;
                var source = new Source(holder, "M" + holder.Id + ":" + region.Size, region.Size, false, 0);
                _writers[source] = _current;
                snapshot = new Snapshot(source, holder, region.Address, region.Size);
                byFrame[region.Frame] = snapshot;
                if (Trace)
                {
                    Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 被调方留下的值 {call.DisplayName} {region.Type.Assembly}|{region.Type.Namespace}|{region.Type.Name}|{region.Type.Arguments.Length} @{region.Frame}+{region.Size} → t{holder.Id}");
                }
            }

            return snapshot.Source;
        }

        private bool PassesFrame(ImmutableArray<SemanticExpression> arguments, SemanticExpression? receiver, SemanticExpression? structureReturn) =>
            (receiver is not null && IsFrameAddress(receiver))
            || (structureReturn is not null && IsFrameAddress(structureReturn))
            || (!arguments.IsDefaultOrEmpty && arguments.Any(IsFrameAddress));

        private bool TouchesFrame(ImmutableArray<SemanticExpression> arguments) =>
            !arguments.IsDefaultOrEmpty
            && arguments.Any(argument => SemanticExpressionWalk.All(argument).Any(IsFrameAddress));

        private bool IsFrameAddress(SemanticExpression expression) =>
            expression is not SemanticExpression.Constant
            && (AddressForm.Of(expression, _definitions).IsFrame
                || expression is SemanticExpression.Local { Id: var holder } && (_frameHolders ??= FrameHolders(_method, _definitions)).Contains(holder));

        /// <summary>访存实参（基址 + 位移……）合成的地址若在栈帧上，给出相对入口 sp 的位移。</summary>
        private long? FrameOffset(ImmutableArray<SemanticExpression> parts)
        {
            if (parts.IsDefaultOrEmpty)
            {
                return null;
            }

            var address = AddressForm.Zero;
            foreach (var part in parts)
            {
                address = address.Plus(AddressForm.Of(part, _definitions));
            }

            return address.IsFrame ? address.Constant : null;
        }

        private static int Width(SemanticExpression.RuntimeIntrinsic load) =>
            load.AccessWidth > 0
                ? load.AccessWidth
                : load.Name == "load.compound" ? 16 : Analyst.ProposalVerifier.WidthOf(load.Type);

        /// <summary>
        /// 一次写：值在前，地址（基址 + 常数位移）在后。值的个数 = 实参数 − 地址实参数；
        /// 每个值的字节数 = 总宽 / 值的个数（<c>stp</c> 两个、<c>str</c> 一个，总宽来自指令）。
        /// </summary>
        private StoreShape? Shape(SemanticStatement.StoreIntrinsic store)
        {
            if (store.Name is not ("store.unknown" or "store.compound")
                || store.AccessWidth <= 0
                || store.Arguments.Length < 2)
            {
                return null;
            }

            // 值有几个由写指令定（降层记下的）：`str x0, [x8, x24, lsl #3]` 是 [值, 基址, 下标]，只看「最后一个不是常量」会当成
            // 两路各 4 字节的成对写 [x0, x8]、基址是下标——经栈中转的 x8 一追到来源，就把这次写「按来源」拆成了两句往下标里写的残留
            // （Json.NET EnumUtils.InitializeValuesAndNames 的 `values[i] = ToUInt64(…)`）。
            var addressCount = store.KnownAddressStart is { } start
                ? store.Arguments.Length - start
                : store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
            var valueCount = store.Arguments.Length - addressCount;
            if (valueCount <= 0 || store.AccessWidth % valueCount != 0)
            {
                return null;
            }

            var address = store.Arguments[^addressCount..];
            return new StoreShape(
                store.Arguments[..valueCount],
                store.AccessWidth / valueCount,
                address,
                FrameOffset(address));
        }

        /// <summary>
        /// 一颗写进去的值的每个字节来自哪里：常量、从栈读出的值（追到被读字节的来源）、lane 抽取 / 插入（照字节穿透），
        /// 其余就是这颗值本身。
        /// </summary>
        private ByteSource[] Resolve(SemanticExpression value, int width, SemanticStatement statement, int lane)
        {
            if (StoredBytes(value, width) is { } traced)
            {
                return traced;
            }

            var actualWidth = WholeWidth(value);
            var hasUntrackedTail = width > actualWidth
                && actualWidth > 0
                && value.Type is TypeConstraint.Float { Width: 32 or 64 }
                    or TypeConstraint.Integer { Width: <= 64 }
                    or TypeConstraint.Enum
                && WideAccessEvidence.Read(value.Evidence) is null;
            var sourceWidth = hasUntrackedTail ? actualWidth : Math.Max(actualWidth, width);
            if (!_laneSources.TryGetValue((statement, lane), out var source))
            {
                source = MakeSource(value, sourceWidth, "S" + RuntimeHelpers(statement) + ":" + lane);
                _laneSources[(statement, lane)] = source;
                _writers[source] = statement;
            }

            if (hasUntrackedTail)
            {
                var result = new ByteSource[width];
                for (var index = 0; index < actualWidth; index++)
                {
                    result[index] = new ByteSource(source, index);
                }

                return result;
            }

            return Enumerable.Range(0, width).Select(index => new ByteSource(source, index)).ToArray();
        }

        /// <summary>
        /// 一次写下去的 <paramref name="width"/> 个字节追到哪里。写得比值本身窄（<c>ldr q8</c> 读进 16 字节、<c>str s8</c> 只写 s8）：
        /// 小端下写下去的是这颗值低位的那几个字节，不是整颗值。按 lane 写（<c>st1 {v.s}[i]</c>）降层时已经是 <c>load.compound_part</c>，不走这里。
        /// </summary>
        private ByteSource[]? StoredBytes(SemanticExpression value, int width) =>
            Bytes(value, width, 0)
            ?? (WholeWidth(value) is var whole && whole > width && Bytes(value, whole, 0) is { } wider ? wider[..width] : null);

        private static int RuntimeHelpers(object node) => System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(node);

        /// <summary>最近一次 <see cref="Bytes"/> 是否经过了一次栈上的读（经栈拷贝）。</summary>
        private bool _throughFrame;

        /// <summary>顺着拷贝追一颗值的字节来源；追不下去返回空。</summary>
        private ByteSource[]? Bytes(SemanticExpression value, int width, int depth)
        {
            if (depth > 8)
            {
                return null;
            }

            if (Constant(value, width) is { } constant)
            {
                return Enumerable.Range(0, width).Select(index => new ByteSource(constant, index)).ToArray();
            }

            switch (value)
            {
                // 多处赋值、但每处都是同一个常量（φ 汇合前各臂都 `mov x9, #-1`）：哪条路过来都是它。
                case SemanticExpression.Local local
                    when _definitions.TryGetValue(local.Id, out var defined)
                         && (_assignmentCounts.GetValueOrDefault(local.Id) == 1 || defined is SemanticExpression.Constant):
                    return Bytes(defined, width, depth + 1);
                case SemanticExpression.Local local
                    when _assignmentCounts.GetValueOrDefault(local.Id) > 1
                         && _blockLoads.TryGetValue(local.Id, out var latest):
                    return Bytes(latest, width, depth + 1);
                // 读到没来源的字节的那次读：读出来的值自己就是来源（寄存器里的值，不是经栈拷贝来的）。
                // 其中本来就有来源的那几个字节（记了别名）却是经栈拷贝来的：写出去时照样要按它们原来的来源拆（见 Split）。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when _readValues.TryGetValue(load, out var own) && own.Length == width:
                    if (_aliases.Count > 0 && own.Any(item => _aliases.ContainsKey((item.Value!.Key, item.Index))))
                    {
                        _throughFrame = true;
                    }

                    return own;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when _loads.TryGetValue(load, out var loaded) && loaded.Length == width:
                    _throughFrame = true;
                    return loaded;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var index] }
                    when SemanticConstants.TryInt64(index, out var lane)
                         && WholeWidth(whole) is var total && total > 0
                         && (Bytes(whole, total, depth + 1) ?? WholeValueBytes(whole, total)) is { } all
                         && (lane + 1) * width <= total:
                    return all.Skip((int)lane * width).Take(width).ToArray();
                // 结构体值的一个字段（HFA 返回值按 lane 写进栈，`stp s0, s1` / `str s2` 降层成 v0.x、v0.y、v0.z）：
                // 就是那颗值从字段位移起的那几个字节，三次写拼回来才认得出是整颗 Vector3。
                // 按地址传进来的大结构体形参（AAPCS64 大于 16 字节按引用传）上的一次读（`ldp q2, q0, [x20, #0x10]` 降层成
                // `load.compound(pathNode, 16)`）：那颗值从位移起的那几个字节。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var holder } } basis, .. var rest] } read
                    when basis is SemanticExpression.Parameter or SemanticExpression.Local
                         && (rest.Length == 0 ? 0L : SemanticConstants.TryInt64(rest[0], out var at) && rest.Length == 1 ? at : -1L) is >= 0 and var start
                         && Width(read) == width
                         && ValueSize(basis, holder) is var held && start + width <= held
                         && (Bytes(basis, held, depth + 1) ?? WholeValueBytes(basis, held)) is { } owned:
                    return owned.Skip((int)start).Take(width).ToArray();
                // 一次比字段宽的读（`ldr q1, [x20]` 落在 4 字节字段上，降层把宽度记在证据里）是那颗值从字段起点起的「宽度」个字节；
                // 按地址传进来的大结构体形参（52 字节的 PathNode）用 q 寄存器分段拷，每段都是这种读。
                case SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } whole } field
                    when ValueFieldOffset(owner, field.Key) is { } offset
                         && (Analyst.ProposalVerifier.WidthOf(field.Type) == width || WideAccessEvidence.Read(field.Evidence) is { Width: var wide } && wide == width)
                         && ValueSize(whole, owner) is var total && offset + width <= total
                         && (Bytes(whole, total, depth + 1) ?? WholeValueBytes(whole, total)) is { } all:
                    return all.Skip(offset).Take(width).ToArray();
                // lane 宽以降层记在插入上的为准（见 LaneInserts）：插入值的类型常照抄源寄存器整体。
                case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var basis, var index, var inserted] } insert
                    when SemanticConstants.TryInt64(index, out var lane)
                         && (LaneInserts.UnitBytes(insert) is > 0 and var recorded ? recorded : Analyst.ProposalVerifier.WidthOf(inserted.Type)) is var laneWidth && laneWidth > 0
                         && (lane + 1) * laneWidth <= width
                         && Bytes(basis, width, depth + 1) is { } outer:
                {
                    var replaced = (ByteSource[])outer.Clone();
                    // 一条 lane 的值里出现比 lane 更宽的浮点操作数（4 字节 lane 里用了整颗 8 字节 d 寄存器）：
                    // 升层丢了取 lane 那一步，这个式子不是这条 lane 的值，按不知道处理。
                    var part = Bytes(inserted, laneWidth, depth + 1)
                        ?? (HasWiderFloatOperand(inserted, laneWidth)
                            ? Enumerable.Repeat(ByteSource.Conflict, laneWidth).ToArray()
                            : Enumerable.Range(0, laneWidth).Select(position => new ByteSource(MakeSource(inserted, laneWidth, null), position)).ToArray());
                    for (var position = 0; position < laneWidth; position++)
                    {
                        replaced[lane * laneWidth + position] = part[position];
                    }

                    return replaced;
                }
            }

            return null;
        }

        /// <summary>一颗值类型值的字节数：寄存器装得下的按 <see cref="WholeWidth"/>，更大的（按地址传的形参、结构体局部）按未装箱体积。</summary>
        private int ValueSize(SemanticExpression whole, TypeKey owner) =>
            WholeWidth(whole) is > 0 and var width
                ? width
                : _lookup?.UnboxedInstanceSize(owner, _method.Method.DeclaringType) is > 0 and <= 256 and var size ? size : 0;

        /// <summary>值类型 <paramref name="owner"/> 上字段 <paramref name="key"/> 相对起点的位移；布局查不到为空。</summary>
        private int? ValueFieldOffset(TypeKey owner, FieldKey key) =>
            _lookup?.ValueTypeInstanceFields(owner, _method.Method.DeclaringType) is { } fields
            && fields.Where(candidate => candidate.Key.Name == key.Name).ToList() is [var only]
                ? only.Offset
                : null;

        /// <summary>
        /// 一颗能原样搬动的整值（形参、只赋值一次的局部）本身就是字节来源：它的第 k 条 lane（两寄存器传进来的结构体的高 8 字节）
        /// 就是这颗值的那几个字节。
        /// </summary>
        private ByteSource[]? WholeValueBytes(SemanticExpression whole, int total)
        {
            if (whole is not (SemanticExpression.Parameter or SemanticExpression.Local) || !Transportable(whole))
            {
                return null;
            }

            var source = MakeSource(whole, total, null);
            return Enumerable.Range(0, total).Select(index => new ByteSource(source, index)).ToArray();
        }

        /// <summary>式子里有没有宽于 <paramref name="laneWidth"/> 字节的浮点叶子（局部、形参、字段、读）。</summary>
        private static bool HasWiderFloatOperand(SemanticExpression value, int laneWidth) =>
            SemanticExpressionWalk.All(value).Any(item =>
                item is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                    or SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                && item.Type is TypeConstraint.Float { Width: var bits }
                && bits > laneWidth * 8);

        private int WholeWidth(SemanticExpression value)
        {
            for (var depth = 0; depth < 8; depth++)
            {
                switch (value)
                {
                    case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                        value = defined;
                        continue;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                        return Width(load);
                }

                // 结构体值（按值传进来的 9–16 字节形参、结构体局部）：整颗就是它的未装箱体积。
                return value.Type is TypeConstraint.ManagedValue { Type: var type }
                    && _lookup?.UnboxedInstanceSize(type, _method.Method.DeclaringType) is > 0 and <= 16 and var size
                        ? size
                        : 0;
            }

            return 0;
        }

        /// <summary>常量（含 null / false）在 <paramref name="width"/> 字节上的位模式。</summary>
        private static Source? Constant(SemanticExpression value, int width)
        {
            if (width > 16)
            {
                return null;
            }

            ulong? bits = value switch
            {
                SemanticExpression.Constant { Value: null } => 0UL,
                SemanticExpression.Constant { Value: bool flag } => flag ? 1UL : 0UL,
                SemanticExpression.Constant { Value: float single } => BitConverter.SingleToUInt32Bits(single),
                SemanticExpression.Constant { Value: double real } constant =>
                    constant.Type is TypeConstraint.Float { Width: 32 } || width == 4
                        ? BitConverter.SingleToUInt32Bits((float)real)
                        : BitConverter.DoubleToUInt64Bits(real),
                SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var integer) => (ulong)integer,
                _ => null
            };
            if (bits is not { } known)
            {
                return null;
            }

            // 16 字节的常量只认全零（q 寄存器清零）：别的 128 位常量 IR 里没有写法。
            if (width > 8 && known != 0)
            {
                return null;
            }

            var mask = width >= 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1;
            var masked = known & mask;
            return new Source(value, "C" + masked + ":" + width, width, true, masked);
        }

        private Source MakeSource(SemanticExpression value, int width, string? fallbackKey)
        {
            var key = value switch
            {
                SemanticExpression.Local local when _assignmentCounts.GetValueOrDefault(local.Id) == 1 => "L" + local.Id,
                SemanticExpression.Parameter parameter => "P" + parameter.Index,
                _ => fallbackKey ?? "X" + RuntimeHelpers(value)
            };
            return new Source(value, key + ":" + width, width, false, 0);
        }

        public FrameCopyPropagationResult Rewrite()
        {
            var expressionPlans = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
            foreach (var (load, bytes) in _loads)
            {
                var intrinsic = (SemanticExpression.RuntimeIntrinsic)load;
                if (Forward(intrinsic, bytes) is { } replacement)
                {
                    expressionPlans[load] = replacement;
                }
                else if (ReconstructValueLoad(intrinsic, bytes) is { } constructed)
                {
                    expressionPlans[load] = constructed;
                    _folded++;
                    Report("结构体读", intrinsic, constructed);
                }
            }

            // 只按 lane 取用的帧读：整颗读回的字节来自几颗值（`str q0` 存进 x，读回插进 y 再存，`ldr q4` 读回来按 lane 乘），
            // 整颗前递不了；每条被取用的 lane 只看它自己那几个字节，单独前递，别的 lane 是什么、是不是冲突都不影响。
            foreach (var (extract, site, load, start, width) in LaneDemands().ToList())
            {
                if (expressionPlans.ContainsKey(load)
                    || expressionPlans.ContainsKey(extract)
                    || ForwardLane(extract, load, start, width, site) is not { } lane)
                {
                    continue;
                }

                expressionPlans[extract] = lane;
                _folded++;
                Report("lane", extract, lane);
            }

            // 按字段名取用的帧读（`t = load.compound(sp); r = t.r`）：与按 lane 取用同一字节切片模型，
            // 只看该字段自己的 [offset, offset + width) 字节，前递后整颗死读与死栈写一并消除。
            foreach (var (field, site, load, start, width) in FieldDemands().ToList())
            {
                if (expressionPlans.ContainsKey(load)
                    || expressionPlans.ContainsKey(field)
                    || ForwardSlice(field.Type, field.Evidence, load, start, width, site) is not { } value
                    || !SameCategory(value.Type, field.Type))
                {
                    continue;
                }

                expressionPlans[field] = value;
                _folded++;
                Report("字段", field, value);
            }

            // 按字节位移截断取用的帧读（`(int)x`、`cast(x)`、`(int)((uint)x >> 32)` 等从 8 字节打包帧读里拆子字）：
            // 与按 lane / 字段取用同一字节切片模型，直接按 [start, start + width) 前递。
            foreach (var (sliceExpr, site, load, start, width) in BitSliceDemands().ToList())
            {
                if (expressionPlans.ContainsKey(load)
                    || expressionPlans.ContainsKey(sliceExpr)
                    || ForwardSlice(sliceExpr.Type, sliceExpr.Evidence, load, start, width, site) is not { } value
                    || !SameCategory(value.Type, sliceExpr.Type))
                {
                    continue;
                }

                expressionPlans[sliceExpr] = value;
                _folded++;
                Report("子字切片", sliceExpr, value);
            }

            // 一次多寄存器读（<c>ldp w12, w9, [sp, #0x78]</c>）的几条 lane 里有的前递走了、剩下还在取的只有同一条：那条就是那一格的窄读
            // （<c>load.unknown(sp, 位移 + 起点)</c>，宽度取这条 lane 的）。留成「成对读取一条 lane」的话，按格认帧上临时量的各趟认不出它，
            // 那一格就恢复不成局部。别的 lane 确有读者（刚换走的那几处），所以第 0 条在这里不是「首个寄存器代表整颗值」。
            // 窄读就落在原来那次读的位置上（承载局部改装这条 lane），取用处换成那颗局部：读挪到取用处的话，中间那一格可能已经被改写
            // （g3 SVG.PathCurveTo：<c>ldr d10, [sp, #148]</c> 读出的 x 后面用了好几处，那一格中途清零，挪过去的读成了 `x += 0f`）。
            var narrowed = new List<(SemanticStatement Site, SemanticStatement.Assign Narrow, List<(SemanticExpression Extract, SemanticExpression Lane)> Uses)>();
            foreach (var group in LaneDemands().GroupBy(demand => demand.Load, ReferenceEqualityComparer.Instance).ToList())
            {
                var pair = (SemanticExpression.RuntimeIntrinsic)group.Key!;
                var demands = group.ToList();
                var remaining = demands.Where(demand => !expressionPlans.ContainsKey(demand.Extract)).ToList();
                if (expressionPlans.ContainsKey(pair)
                    || remaining.Count == 0
                    || remaining.Count == demands.Count
                    || remaining.Select(demand => (demand.Start, demand.Width)).Distinct().Count() != 1
                    || pair.Arguments.Length is < 1 or > 2
                    || FrameOffset(pair.Arguments) is null
                    || _sites.GetValueOrDefault(pair) is not SemanticStatement.Assign { Target: SemanticExpression.Local holder, Value: var held } holding
                    || !ReferenceEquals(held, pair)
                    || _assignmentCounts.GetValueOrDefault(holder.Id) != 1
                    || _method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All)
                        .Count(node => node is SemanticExpression.Local { Id: var id } && id == holder.Id) != demands.Count + 1)
                {
                    continue;
                }

                var displacement = 0L;
                if (pair.Arguments.Length == 2 && !SemanticConstants.TryInt64(pair.Arguments[1], out displacement))
                {
                    continue;
                }

                // 剩下那条 lane 的字节是几次更窄的写拼起来的（`str xzr, [sp, #8]` 清零、`strh w22, [sp, #0xa]` 写 token、`strb wzr, [sp, #8]`）：
                // 那一段不是一格临时量，是一颗按字段写、整颗读的值的后半（两寄存器返回的 UniTask<bool>）。收成窄读之后，整颗读没了，
                // 帧变量恢复按格把 token 那 2 字节提成局部，这次 8 字节的读读到的就只剩清零的那几格（token 丢了）。成对读原样留着，由按类型的整值恢复来认。
                var (laneStart, laneWidth) = (remaining[0].Start, remaining[0].Width);
                if (_loads.TryGetValue(pair, out var read)
                    && laneStart + laneWidth <= read.Length
                    && read[laneStart..(laneStart + laneWidth)] is var slice
                    && !slice.All(item => item.IsConflict)
                    && !(slice.All(item => !item.IsConflict)
                         && slice.Select((item, position) => item.Value!.Key == slice[0].Value!.Key && item.Index == slice[0].Index + position).All(same => same)))
                {
                    continue;
                }

                var first = remaining[0].Extract;
                var lane = holder with { Type = first.Type };
                var narrow = holding with
                {
                    Target = lane,
                    Value = new SemanticExpression.RuntimeIntrinsic(
                        "load.unknown",
                        [pair.Arguments[0], new SemanticExpression.Constant(displacement + laneStart, new TypeConstraint.Integer(64, Signedness.Signed, first.Evidence), first.Evidence)],
                        first.Type,
                        first.Evidence)
                    {
                        AccessWidth = laneWidth
                    }
                };
                narrowed.Add((holding, narrow, remaining.Select(demand => ((SemanticExpression)demand.Extract, (SemanticExpression)(holder with { Type = demand.Extract.Type }))).ToList()));
            }

            foreach (var (box, bytes) in _forwardOnly ? [] : _boxed)
            {
                // 被装的值比记下的字节宽（52 字节的 PathNode 分四段拷到栈上再装箱）：前 16 字节那一段不是整颗值。
                var klass = BoxedKlass(box);
                if (klass is { } wide && BoxedSize(wide) > bytes.Length)
                {
                    continue;
                }

                // 内联的属性 getter 把字段分两段读出来（`ldr d0, [x27, #0xd0]` + `ldr s1, [x27, #0xd8]`）再写进栈格装箱：
                // 字节来自同一纪元里同一对象上连续的一段，装的就是那个字段（`instance.Velocity` 的后备字段）。
                if ((Payload(BoxedBytes(klass, bytes), _sites.GetValueOrDefault(box), klass is { } boxed ? BoxedAccess(boxed, box.Evidence) : null)
                     ?? (klass is { } valueType && _siteEpochs.TryGetValue(box, out var epoch) ? HeapValue(BoxedBytes(valueType, bytes), valueType, epoch) : null)) is { } payload)
                {
                    var call = (SemanticExpression.RuntimeIntrinsic)box;
                    expressionPlans[box] = call with { Arguments = call.Arguments.SetItem(1, payload) };
                    _folded++;
                    Report("装箱载荷", call.Arguments[1], payload);
                }
            }

            // 假装箱对象上的调用就是值本身上的调用（C# 里的 `value.ToString()`）。头部两格随之没人读，交给死栈写删掉。
            foreach (var (fake, (klass, bytes)) in _mergedFakeBox ? [] : _fakeBoxes)
            {
                // 比 16 字节宽的值（sa PedModel.PlayAnim 的 32 字节 AnimId 调 ValueType.Equals）：值那段是同一纪元里同一段帧外内存的全部字节时，就是那颗值。
                if ((Payload(bytes, _sites.GetValueOrDefault(fake))
                     ?? (KlassType(klass.Value) is { } valueType && _siteEpochs.TryGetValue(fake, out var fakeEpoch) ? HeapValue(bytes, valueType, fakeEpoch) : null)) is { } payload
                    && AsBoxedType(payload, klass) is { } boxed)
                {
                    expressionPlans[fake] = fake switch
                    {
                        SemanticExpression.Call call => call with { Receiver = boxed },
                        SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with { Arguments = intrinsic.Arguments.SetItem(0, boxed) },
                        _ => fake
                    };
                    _folded++;
                    Report("假装箱", fake, boxed);
                }
            }

            // 超过 16 字节的按值实参：副本里的字节恰好是同一颗值的完整一份时，传的就是那颗值（AAPCS64 只是经副本的地址传它）。
            foreach (var (call, arguments) in _forwardOnly ? [] : _byValueArguments)
            {
                foreach (var (index, (bytes, type)) in arguments)
                {
                    var value = WholeSource(bytes) is { } whole
                                && (Transportable(whole.Value) || StillHolds(whole, _sites.GetValueOrDefault(call)))
                                && whole.Value.Type is TypeConstraint.ManagedValue { Type: var carried }
                                && TypeKey.SameDefinition(carried, type)
                        ? whole.Value
                        : HeapValue(bytes, type, _siteEpochs.GetValueOrDefault(call, -1));
                    if (value is null
                        || (expressionPlans.TryGetValue(call, out var planned) ? planned : call) is not SemanticExpression.Call basis)
                    {
                        continue;
                    }

                    expressionPlans[call] = basis with { Arguments = basis.Arguments.SetItem(index, value) };
                    _folded++;
                    Report("按值实参", ((SemanticExpression.Call)call).Arguments[index], value);
                }
            }

            // 栈传的结构体实参：出参区那几个字节正好是同一颗值的完整一份、或同一纪元里帧外同类型字段的全部字节，
            // 或一颗更大的结构体值里同类型的一个字段（Car.FlushSurfaceContacts：列表元素 sret 进来，Normal 那 12 字节拷进出参区）。
            foreach (var (call, arguments) in _stackArguments)
            {
                foreach (var (index, (bytes, type)) in arguments)
                {
                    var value = WholeSource(bytes) is { } whole
                                && (Transportable(whole.Value) || StillHolds(whole, _sites.GetValueOrDefault(call)))
                                && whole.Value.Type is TypeConstraint.ManagedValue { Type: var carried }
                                && TypeKey.SameDefinition(carried, type)
                        ? whole.Value
                        : HeapValue(bytes, type, _siteEpochs.GetValueOrDefault(call, -1))
                          ?? (!bytes[0].IsConflict && bytes[0].Index != 0
                              && Payload(bytes, _sites.GetValueOrDefault(call), new TypeConstraint.ManagedValue(type, call.Evidence)) is
                                  { Type: TypeConstraint.ManagedValue { Type: var sliced } } field
                              && TypeKey.SameDefinition(sliced, type)
                                ? field
                                : null);
                    if (value is null
                        || (expressionPlans.TryGetValue(call, out var planned) ? planned : call) is not SemanticExpression.Call basis)
                    {
                        continue;
                    }

                    expressionPlans[call] = basis with { Arguments = basis.Arguments.SetItem(index, value) };
                    _folded++;
                    Report("栈传实参", ((SemanticExpression.Call)call).Arguments[index], value);
                }
            }

            var statementPlans = _forwardOnly
                ? new Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>>(ReferenceEqualityComparer.Instance)
                : CoalescedCopies();
            foreach (var (site, narrow, uses) in narrowed)
            {
                if (statementPlans.ContainsKey(site))
                {
                    continue;
                }

                statementPlans[site] = [narrow];
                foreach (var (extract, lane) in uses)
                {
                    expressionPlans[extract] = lane;
                    _folded++;
                }
            }

            foreach (var (statement, shape) in _forwardOnly ? [] : _stores)
            {
                if (statementPlans.ContainsKey(statement))
                {
                    continue;
                }

                if (Split((SemanticStatement.StoreIntrinsic)statement, shape) is { } pieces)
                {
                    statementPlans[statement] = pieces;
                }
            }

            // sret 已经写进一个结构体局部（帧变量恢复把缓冲区命名了）：那就是给它赋值。
            // Invoker 协议的结果不论什么类型都经 ret 指针写回（完全共享体经 invoker 调 `float GetSpeedBasedDuration(…)`，ret 是一格 float），
            // 写进的是同类型的标量 / 引用局部时同样就是给它赋值；不收的话发射时结果直接丢了，那格成了 `float x = 0f`。
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {

                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { StructureReturn: SemanticExpression.Local holder } call
                    }
                    && (holder.Type is TypeConstraint.ManagedValue { Type: var holderType }
                        ? call.Type is TypeConstraint.Unknown
                            || call.Type is TypeConstraint.ManagedValue { Type: var returned } && TypeKey.SameDefinition(returned, holderType)
                        : call.Type is not TypeConstraint.Unknown && TypeConstraintShape.Same(call.Type, holder.Type))
                    && !statementPlans.ContainsKey(statement))
                {
                    statementPlans[statement] = [new SemanticStatement.Assign(holder, call with { StructureReturn = null, Type = holder.Type }, statement.Evidence)];
                    _folded++;
                }
            }

            // 缓冲区里再没有没换掉的读：调用上挂的缓冲区地址只是传值的途径，摘掉（留着栈地址算式会一直活着）。
            // 只在最后那遍只做前递的版本里摘：前面帧变量恢复、按地址绑 sret 槽的几趟还要靠它。
            foreach (var (statement, (frame, size)) in _forwardOnly ? _sretResults : [])
            {
                if (statement is SemanticStatement.Assign { Value: SemanticExpression.Call { StructureReturn: not null } call } assign
                    && !statementPlans.ContainsKey(statement)
                    && !(assign.Target is SemanticExpression.Local { Id: var resultId } && _handedOutHolders.Contains(resultId))
                    && !_loads.Keys.Any(load => !expressionPlans.ContainsKey(load)
                        && FrameOffset(((SemanticExpression.RuntimeIntrinsic)load).Arguments) is { } start
                        && start < frame + size
                        && frame < start + Width((SemanticExpression.RuntimeIntrinsic)load)))
                {
                    statementPlans[statement] = [assign with { Value = call with { StructureReturn = null } }];
                    _folded++;
                }
            }

            // 前递用到了调用结果的局部：那条调用落成对它的赋值。用处可以是换掉的读，也可以是按来源拆开的写
            // （`this.locString = op_Implicit("Level")` 经 sret 缓冲整颗拷到字段上：拆出来的写写的就是这个局部）。
            if (_returnHolders.Count > 0)
            {
                var used = expressionPlans.Values
                    .Concat(statementPlans.Values.SelectMany(pieces => pieces).SelectMany(SemanticExpressionWalk.All))
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var (statement, holder) in _returnHolders)
                {
                    if (!used.Contains(holder.Id) || statement is not SemanticStatement.Expression { Value: SemanticExpression.Call call })
                    {
                        continue;
                    }

                    // 缓冲区里的结果全被换成了这个局部：返回缓冲只是传值的途径，调用上不再挂它。还有经地址整块交出去的读时留着。
                    var stillRead = _handedOutHolders.Contains(holder.Id)
                        || _loads
                            .Where(pair => !expressionPlans.ContainsKey(pair.Key))
                            .Any(pair => pair.Value.Any(item => item.Value?.Value is SemanticExpression.Local { Id: var id } && id == holder.Id));
                    statementPlans[statement] = [new SemanticStatement.Assign(holder, stillRead ? call : call with { StructureReturn = null }, statement.Evidence)];
                }
            }

            // 用到了被调方留下的那颗值：在那次调用之后读一次整段，落成快照局部。
            if (_snapshots.Count > 0)
            {
                var referenced = expressionPlans.Values
                    .Concat(statementPlans.Values.SelectMany(pieces => pieces).SelectMany(SemanticExpressionWalk.All))
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var (statement, byFrame) in _snapshots)
                {
                    var taken = byFrame.Values.Where(snapshot => referenced.Contains(snapshot.Holder.Id)).ToList();
                    if (taken.Count == 0)
                    {
                        continue;
                    }

                    var pieces = statementPlans.TryGetValue(statement, out var planned) ? planned : [statement];
                    statementPlans[statement] = pieces.AddRange(taken.Select(snapshot =>
                        (SemanticStatement)new SemanticStatement.Assign(snapshot.Holder, SnapshotRead(snapshot), statement.Evidence)));
                }
            }

            // 用到了留底的局部：在读出那颗值的语句后面赋一次。
            if (_kept.Count > 0)
            {
                var referenced = expressionPlans.Values
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var (source, kept) in _kept)
                {
                    if (!referenced.Contains(kept.Id) || !_writers.TryGetValue(source, out var reader))
                    {
                        continue;
                    }

                    var pieces = statementPlans.TryGetValue(reader, out var planned) ? planned : [reader];
                    statementPlans[reader] = pieces.Add(new SemanticStatement.Assign(kept, source.Value, reader.Evidence));
                }
            }

            if (expressionPlans.Count == 0 && statementPlans.Count == 0)
            {
                return new FrameCopyPropagationResult(_method, 0);
            }

            var blocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in _method.Blocks)
            {
                if (!block.Statements.Any(statementPlans.ContainsKey))
                {
                    continue;
                }

                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                foreach (var statement in block.Statements)
                {
                    if (statementPlans.TryGetValue(statement, out var replacement))
                    {
                        statements.AddRange(replacement);
                    }
                    else
                    {
                        statements.Add(statement);
                    }
                }

                blocks[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }

            var rewritten = blocks.Count == 0 ? _method : SemanticReachability.KeepReachable(_method, blocks);
            if (expressionPlans.Count > 0)
            {
                rewritten = SemanticReachability.ReplaceByReference(rewritten, expressionPlans);
            }

            return new FrameCopyPropagationResult(rewritten, _folded);
        }

        /// <summary>
        /// 假装箱对象里的值按头部 klass 的类型理解：klass 是枚举 T 的类型令牌（metadata 里偏移 0 是 <c>value__</c>）、
        /// 值却还是整数时，那是 T 的值——常量写成 T 的枚举常量，别的写成 <c>(T)值</c>。不然 <c>ToString()</c> 会打印数字而不是枚举名。
        /// klass 不是令牌（共享泛型从 RGCTX 取）时值本身已经是 T。
        /// </summary>
        /// <summary>
        /// 假装箱头上那格 klass 的来历：顺着单赋值局部找；<c>metadata_init(槽)</c> 的结果就是槽里那颗常量（BoundHelperFolding 同一判据，
        /// 那一趟在这之后才跑）——约束调用前 clang 直接拿初始化 helper 返回的 x0 填 klass（actor-controller JSONNode.Deserialize 的
        /// <c>"Unknown tag: " + type</c>，type 是 JSONBinaryTag：认不出就按 Enum.ToString 的声明类型把局部定成了 System.Enum）。
        /// </summary>
        private SemanticExpression KlassToken(SemanticExpression klass)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                if (klass is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var defined))
                {
                    klass = defined;
                    continue;
                }

                if (klass is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.MetadataInit, Arguments: [var slot, ..] })
                {
                    klass = slot;
                    continue;
                }

                break;
            }

            return klass;
        }

        private SemanticExpression? AsBoxedType(SemanticExpression value, Source klass)
        {
            if (KlassToken(klass.Value) is not SemanticExpression.RuntimeIntrinsic token
                || !Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out var assembly, out var fullName)
                || value.Type is TypeConstraint.Enum or TypeConstraint.ManagedValue)
            {
                return value;
            }

            var dot = fullName.LastIndexOf('.');
            var boxed = new TypeKey(assembly, dot < 0 ? string.Empty : fullName[..dot], dot < 0 ? fullName : fullName[(dot + 1)..]);

            if (_lookup?.FindInstanceField(boxed, 0, _method.Method.DeclaringType) is not { Key.Name: "value__", Type: TypeConstraint.Integer underlying })
            {
                return value;
            }

            var type = new TypeConstraint.Enum(boxed, underlying, value.Evidence);
            return value is SemanticExpression.Constant constant
                ? constant with { Type = type }
                : new SemanticExpression.Unary("cast", value, type, value.Evidence);
        }

        /// <summary>
        /// 装箱读多少字节由被装的类型决定（klass 已是规范的类型令牌时）：只看数据指针处的前 sizeof(T) 个字节。
        /// 量不到就按原样（最多 16 字节）。
        /// </summary>
        private ByteSource[] BoxedBytes(TypeKey? klass, ByteSource[] bytes)
        {
            var size = klass is { } boxed ? BoxedSize(boxed) : 0;
            return size is > 0 and <= 16 ? bytes[..size] : bytes;
        }

        private int BoxedSize(TypeKey boxed) =>
            boxed is { Namespace: "System" } primitive && PrimitiveSize(primitive.Name) is { } known
                ? known
                : _lookup?.UnboxedInstanceSize(boxed, _method.Method.DeclaringType) ?? 0;

        /// <summary>
        /// 装箱的 klass 实参解成的类型：TypeInfo 槽读出的 metadata.type，或先装进寄存器再传的那一颗
        /// （clang 常先把 klass 读进 x0，中间再写栈，TeleportWindow 的 <c>Box(typeof(float), &amp;tmp)</c>）。
        /// </summary>
        private TypeKey? BoxedKlass(SemanticExpression box) =>
            box is SemanticExpression.RuntimeIntrinsic { Arguments: [var klass, ..] } ? KlassType(klass) : null;

        /// <summary>装箱记下的字节数：被装类型的体积（量得出、不超过 256 字节时），否则按 16。</summary>
        private int BoxBytes(TypeKey? klass) =>
            klass is { } boxed && BoxedSize(boxed) is > 16 and <= 256 and var size ? size : 16;

        /// <summary>klass 实参解成的类型：TypeInfo 槽读出的 metadata.type，或先装进寄存器再传的那一颗。</summary>
        private TypeKey? KlassType(SemanticExpression klass)
        {
            klass = KlassToken(klass);
            return klass is SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.ManagedReference { Type: { } boxed } } intrinsic
                   && intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                   && !intrinsic.IsSlotAddress
                ? boxed
                : null;
        }

        /// <summary>被装的类型当作访问类型：基元按种类与宽度，别的值类型就是它自己。用来在更宽的结构体值里按偏移逐层找到被装的那个字段。</summary>
        private static TypeConstraint BoxedAccess(TypeKey boxed, EvidenceSet evidence) =>
            boxed is { Namespace: "System" } primitive
                ? primitive.Name switch
                {
                    "Single" => new TypeConstraint.Float(32, evidence),
                    "Double" => new TypeConstraint.Float(64, evidence),
                    "Boolean" or "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                    "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                    "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                    "UInt16" or "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                    "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                    "Int64" or "IntPtr" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                    "UInt64" or "UIntPtr" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                    _ => new TypeConstraint.ManagedValue(boxed, evidence)
                }
                : new TypeConstraint.ManagedValue(boxed, evidence);

        private static int? PrimitiveSize(string name) => name switch
        {
            "Boolean" or "Byte" or "SByte" => 1,
            "Int16" or "UInt16" or "Char" => 2,
            "Int32" or "UInt32" or "Single" => 4,
            "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" => 8,
            _ => null
        };

        /// <summary>
        /// 装箱数据指针处：从第 0 个字节起恰好是一颗值的完整一份（常量也行），或一颗更宽结构体值偏移 0 处恰好那么宽的字段。
        /// 知道被装的类型（<paramref name="access"/>）时字段可以嵌套：装箱的 float 是 <c>spawn.position.x</c>。
        /// </summary>
        private SemanticExpression? Payload(ByteSource[] bytes, SemanticStatement? site, TypeConstraint? access = null)
        {
            if (bytes[0].IsConflict)
            {
                return null;
            }

            var source = bytes[0].Value!;
            if (bytes[0].Index != 0)
            {
                // 装箱的是结构体里的一个字段（sret 写进来的返回值）：数据指针落在字段起点上。
                return !source.Constant
                       && (Transportable(source.Value) || StillHolds(source, site))
                       && FieldAt(source.Value, bytes[0].Index, bytes, source, access) is { } field
                    ? field
                    : null;
            }

            if (source.Width > bytes.Length)
            {
                // 被装的类型只占前面几个字节（16 字节元组里装箱的 int）：那是结构体值偏移 0 处的字段。
                return !source.Constant
                       && (Transportable(source.Value) || StillHolds(source, site))
                       && FieldAt(source.Value, 0, bytes, source, access) is { } leading
                       && FieldWidth(leading.Type) == bytes.Length
                    ? leading
                    : null;
            }

            // 被装的类型量得出、来源比它窄（`str d0, [slot]; str s1, [slot, #8]` 写的 Vector3）：这颗值只是开头那一段。
            if (access is not null && source.Width < bytes.Length)
            {
                return null;
            }

            for (var index = 0; index < source.Width; index++)
            {
                if (bytes[index].IsConflict
                    || bytes[index].Index != index
                    || !(ReferenceEquals(bytes[index].Value, source) || bytes[index].Value!.Key == source.Key))
                {
                    return null;
                }
            }

            return source.Constant || Transportable(source.Value) || StillHolds(source, site) ? source.Value : null;
        }

        /// <summary>
        /// 结构体来源里从 <paramref name="from"/> 起的一个字段：后面的字节必须仍来自同一颗值且连续。
        /// 给了访问类型时按它逐层往值类型字段里找（宽度必须正好是被装的那么宽）。
        /// </summary>
        private SemanticExpression? FieldAt(SemanticExpression value, int from, ByteSource[] bytes, Source source, TypeConstraint? access = null)
        {
            if (_lookup is null || value.Type is not TypeConstraint.ManagedValue { Type: var owner })
            {
                return null;
            }

            var context = _method.Method.DeclaringType;
            SemanticExpression.Field field;
            int width;
            if (access is not null
                && new AccessPathResolver(_lookup, context).ResolveValueField(value, owner, from, access, value.Evidence) is SemanticExpression.Field nested
                && FieldWidth(nested.Type) == bytes.Length)
            {
                field = nested;
                width = bytes.Length;
            }
            else if (_lookup.FindInstanceField(owner, from, context) is { } direct
                     && Analyst.ProposalVerifier.WidthOf(direct.Type) is > 0 and var directWidth
                     && directWidth <= bytes.Length)
            {
                field = new SemanticExpression.Field(direct.Key, value, false, direct.Type, value.Evidence);
                width = directWidth;
            }
            else
            {
                return null;
            }

            for (var index = 0; index < width; index++)
            {
                if (bytes[index].IsConflict
                    || bytes[index].Index != from + index
                    || !(ReferenceEquals(bytes[index].Value, source) || bytes[index].Value!.Key == source.Key))
                {
                    return null;
                }
            }

            return field;
        }

        private int FieldWidth(TypeConstraint type) =>
            type is TypeConstraint.ManagedValue { Type: var key }
                ? _lookup?.UnboxedInstanceSize(key, _method.Method.DeclaringType) ?? 0
                : Analyst.ProposalVerifier.WidthOf(type);

        /// <summary>
        /// 多处赋值的局部：从这次使用沿每一条路往回走，先碰到的都是写进栈（或读出它）的那条语句，中间没有再给它赋值——
        /// 用的时候它就还是那颗值。两处可以不在同一个块、中间可以有汇合（try 区把装箱单独切成一块；List.Add 内联的快慢两路之前有判空与扩容的分叉）：
        /// 以前只肯沿唯一前驱走 8 步，中间隔一个汇合块就不前递，同一颗值的拷贝一路认得出、另一路留在帧上。
        /// </summary>
        private bool StillHolds(Source source, SemanticStatement? site)
        {
            if (site is null
                || source.Value is not SemanticExpression.Local local
                || _allPredecessors is null
                || IsAddressTakenLocal(local.Id)
                || !_writers.TryGetValue(source, out var writer)
                || !_positions.TryGetValue(writer, out var from)
                || !_positions.TryGetValue(site, out var to))
            {
                return false;
            }

            _blocksById ??= _method.Blocks.ToDictionary(block => block.Id);
            var visited = new HashSet<int>();
            var pending = new Stack<(int Block, int End, bool Whole)>();
            pending.Push((to.Block, to.Index, false));
            while (pending.Count > 0)
            {
                var (blockId, end, whole) = pending.Pop();
                if (whole && !visited.Add(blockId))
                {
                    continue;
                }

                var block = _blocksById[blockId];
                var reached = false;
                for (var index = end - 1; index >= 0 && !reached; index--)
                {
                    if (blockId == from.Block && index == from.Index)
                    {
                        reached = true;
                    }
                    else if (StatementMutatesLocal(block.Statements[index], local.Id))
                    {
                        return false;
                    }
                }

                if (reached)
                {
                    continue;
                }

                // 走到入口（或异常落地点）还没碰到那条语句：这条路上它不是那颗值。
                if (_allPredecessors.GetValueOrDefault(blockId) is not { Count: > 0 } predecessors)
                {
                    return false;
                }

                foreach (var predecessor in predecessors)
                {
                    pending.Push((predecessor, _blocksById[predecessor].Statements.Length, true));
                }
            }

            return true;
        }

        private static bool StatementMutatesLocal(SemanticStatement statement, int localId)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } && assigned.Id == localId)
            {
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } fieldAssign)
            {
                SemanticExpression current = fieldAssign.Target;
                while (current is SemanticExpression.Field { Receiver: { } recv })
                {
                    current = recv;
                }

                if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } root && root.Id == localId)
                {
                    return true;
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic store)
            {
                var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
                foreach (var addr in store.Arguments[^addressCount..])
                {
                    if (SemanticExpressionWalk.All(addr).OfType<SemanticExpression.Local>().Any(l => l.Id == localId && l.Type is TypeConstraint.ManagedValue))
                    {
                        return true;
                    }
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        if (call.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var recvType } } recvLocal
                            && recvLocal.Id == localId
                            && !IsCliPrimitive(recvType))
                        {
                            return true;
                        }

                        if (call.StructureReturn is SemanticExpression.Local sret && sret.Id == localId)
                        {
                            return true;
                        }

                        for (var i = 0; !call.ParameterTypes.IsDefault && i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && SemanticExpressionWalk.All(call.Arguments[i]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.NewObject newObj:
                        for (var i = 0; !newObj.ParameterTypes.IsDefault && i < newObj.Arguments.Length && i < newObj.ParameterTypes.Length; i++)
                        {
                            if (newObj.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && SemanticExpressionWalk.All(newObj.Arguments[i]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset", Arguments.Length: >= 1 } copy:
                        if (SemanticExpressionWalk.All(copy.Arguments[0]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
                        {
                            return true;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local intrinsicSret } when intrinsicSret.Id == localId:
                        return true;
                }
            }

            return false;
        }

        private Dictionary<int, SemanticBlock>? _blocksById;

        /// <summary>这些字节依次正好是同一颗（非常量）值从头到尾的全部字节时，给出那颗值。</summary>
        private static Source? WholeSource(ByteSource[] bytes)
        {
            if (bytes.Length == 0 || bytes.Any(item => item.IsConflict))
            {
                return null;
            }

            var first = bytes[0].Value!;
            return !first.Constant
                && first.Width == bytes.Length
                && bytes.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == position).All(ok => ok)
                    ? first
                    : null;
        }

        /// <summary>
        /// 快照：调用之后按交给被调方的那个地址读整段。地址写成「基址 + 常数位移」（<c>load.unknown(sp, 96)</c>），
        /// 后面按帧槽认值的几趟（栈上值类型构造、帧变量恢复）才对得上同一格。
        /// </summary>
        private SemanticExpression SnapshotRead(Snapshot snapshot)
        {
            var address = snapshot.Address;
            if (address is SemanticExpression.Local local
                && _assignmentCounts.GetValueOrDefault(local.Id) == 1
                && _definitions.TryGetValue(local.Id, out var defined))
            {
                address = defined;
            }

            ImmutableArray<SemanticExpression> parts = address switch
            {
                SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out _) => [left, right],
                SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right } when SemanticConstants.TryInt64(left, out _) => [right, left],
                _ => [snapshot.Address, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, snapshot.Holder.Evidence), snapshot.Holder.Evidence)]
            };
            return new SemanticExpression.RuntimeIntrinsic("load.unknown", parts, snapshot.Holder.Type, snapshot.Holder.Evidence)
            {
                AccessWidth = snapshot.Size
            };
        }

        private HashSet<int>? _upperLaneLocals;

        private bool IsPureScalarFloatSpill(SemanticExpression value)
        {
            var current = value;
            for (var depth = 0; depth < 8; depth++)
            {
                if (WideAccessEvidence.Read(current.Evidence) is not null)
                {
                    return false;
                }

                switch (current)
                {
                    case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                        current = defined;
                        continue;
                    case SemanticExpression.Field or SemanticExpression.ArrayElement:
                        // 字段/数组元素读可能实际来自 `ldr d` / `ldr q` 打包读入的相邻字段（如 m_DeadZoneWidth + m_DeadZoneHeight），
                        // 不能假定寄存器高 96 位为 0。
                        return false;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "insert.compound_part" or "arm64.lane_splat" or "arm64.dup" }:
                        return false;
                    case SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.Call:
                        return current.Type is TypeConstraint.Float { Width: 32 or 64 };
                    default:
                        return false;
                }
            }

            return false;
        }

        private bool HasNoUpperLaneConsumer(SemanticExpression.RuntimeIntrinsic load)
        {
            if (load.Type is TypeConstraint.ManagedValue)
            {
                return false;
            }

            if (_sites.TryGetValue(load, out var site)
                && site is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                if (target.Type is TypeConstraint.ManagedValue)
                {
                    return false;
                }

                _upperLaneLocals ??= CollectUpperLaneLocals();
                return !_upperLaneLocals.Contains(target.Id);
            }

            return load.Type is TypeConstraint.Float { Width: 32 or 64 };
        }

        private HashSet<int> CollectUpperLaneLocals()
        {
            var upper = new HashSet<int>();
            foreach (var stmt in _method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.StoreIntrinsic { AccessWidth: > 8 } store)
                {
                    foreach (var arg in store.Arguments)
                    {
                        if (arg is SemanticExpression.Local loc)
                        {
                            upper.Add(loc.Id);
                        }
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local src, var laneExpr] }
                        && (!SemanticConstants.TryInt64(laneExpr, out var lane) || lane != 0))
                    {
                        upper.Add(src.Id);
                    }
                    else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [SemanticExpression.Local dst, ..] })
                    {
                        upper.Add(dst.Id);
                    }
                }
            }

            return upper;
        }

        /// <summary>栈上一次读：全部字节是同一颗值的完整一份，或全是常量。</summary>
        private SemanticExpression? Forward(SemanticExpression.RuntimeIntrinsic load, ByteSource[] bytes)
        {
            if (bytes.Length == 0 || bytes.Any(item => item.IsConflict))
            {
                return null;
            }

            var first = bytes[0].Value!;
            if (_atOrigin.Contains(load))
            {
                return null;
            }

            if (bytes.Select((item, position) => ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key ? item.Index == position : false).All(ok => ok)
                && first.Width == bytes.Length
                && !first.Constant
                && (Transportable(first.Value) || StillHolds(first, _sites.GetValueOrDefault(load)))
                && SameCategory(first.Value.Type, load.Type)
                && NaturalWidth(first.Value) is var natural
                && (natural == 0
                    || natural == bytes.Length
                    || natural > bytes.Length && LoadedWidth(first.Value) == bytes.Length
                    // ARM64 标量浮点寄存器 s/d 写操作按 ISA 自动高位置零（ARM ARM C3.4.1）；clang 跨调用保存标量浮点时
                    // 常成对发射 `stp q, q` / `ldp q, q`（16 字节溢出/重载）。
                    // 仅当原值确实是纯标量浮点（不是可能连读相邻字段的 Field/ArrayElement/宽加载）且重载结果从未按更高 lane 被读取时，
                    // 整次重载才等价于原标量值；否则高位 lane（如 Vector2.y / Rect.y）会被误归零。
                    || bytes.Length == 16
                        && load.Name == "load.compound"
                        && first.Value.Type is TypeConstraint.Float { Width: 32 or 64 }
                        && IsPureScalarFloatSpill(first.Value)
                        && HasNoUpperLaneConsumer(load)))
            {
                _folded++;
                Report("读", load, first.Value);
                return first.Value;
            }

            // 同样是整颗读回，可那颗值是前面一次帧读读出来的、承载它的寄存器局部到这里已经另作他用（两段拷贝读回时 q0 / q1 换了位置，
            // 局部是出 SSA 时并起来的）：值只剩帧上这一份。在读出它的那条语句后面留一个只赋值一次的局部，读回的就是它。
            // 状态说这里每条路上都是那次读的字节，所以每条路上最后一次那条读都排在把它写到这里的那次写之前，留底的局部到这里还是它。
            if (bytes.Select((item, position) => ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key ? item.Index == position : false).All(ok => ok)
                && first.Width == bytes.Length
                && !first.Constant
                && first.Value is SemanticExpression.Local carrier
                && !Transportable(carrier)
                && _readSources.Values.Any(read => ReferenceEquals(read, first))
                && _writers.TryGetValue(first, out var reader)
                && reader is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var carried } } && carried == carrier.Id
                && SameCategory(carrier.Type, load.Type))
            {
                if (!_kept.TryGetValue(first, out var kept))
                {
                    kept = new SemanticExpression.Local(_nextLocal++, null, carrier.Type, carrier.Evidence);
                    _kept[first] = kept;
                    _assignmentCounts[kept.Id] = 1;
                }

                _folded++;
                Report("读", load, kept);
                return kept;
            }

            // 往下都不是「整颗读回某一颗值」了：读到的是某颗值的一段，或几颗值拼的。
            // 读立的来源说的是「帧上这几格当时的内容」，不是方法算出来的值。读出来只为原样写到别处的读是拷贝的一步：整颗读回原来那一段
            // （上面）是同一段换了个地方，照常前递，拷贝链随之缩短；换成那次读的一段却是把拷贝重新切了一遍——拷贝还是拷贝、一格帧读也没少，
            // 「从同一颗帧上的值整颗拷过来」倒给拆散了（Mirror SendRPCInternal：就地构造的 payload 连同前面几个字段 q + x 两段拷两次再按值传，
            // 换了之后第二段成了另一次读的 lane，帧变量恢复认不出整颗拷贝，RpcMessage 的初始化器散成逐字段写私有的 _array / _count）。
            if (bytes.Any(item => IsReadSource(item.Value!)) && CopiedOnly(load))
            {
                return null;
            }

            // 读到的是拷贝，原处还在：改到原处去读，读的宽度、形状都不变（成对读还是成对读）。字节来自几次分开的读、或只是某次读的一段时，
            // 换成那几次读的 lane 会把一颗值拆成互不相干的几截（Mirror SendToReadyObservers：ArraySegment 两个字分两次 ldr 读出、成对溅到别处，
            // 循环里成对读回来按值传；换成那两次读之后两寄存器实参认不成整颗值，重拼成 `new ArraySegment(arr, offset, offset >> 32)`）。
            if (_origins.TryGetValue(load, out var origin)
                && StableAddress(origin.Base)
                && bytes.All(item => IsReadSource(item.Value!)))
            {
                _folded++;
                var moved = load with
                {
                    Arguments =
                    [
                        origin.Base,
                        new SemanticExpression.Constant(origin.Displacement, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)
                    ]
                };
                Report("读", load, moved);
                return moved;
            }

            // 读的是一颗结构体值中间的一段（sret 写回的结构体、整颗拷进栈的结构体）：按布局恰好是一个字段（可嵌套）时就是那个字段。
            if (!first.Constant
                && first.Value.Type is TypeConstraint.ManagedValue
                && (bytes[0].Index != 0 || bytes.Length != first.Width)
                && bytes.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == bytes[0].Index + position).All(ok => ok)
                && (Transportable(first.Value) || StillHolds(first, _sites.GetValueOrDefault(load))))
            {
                if (FieldPiece(first.Value, bytes[0].Index, bytes.Length, load.Evidence) is { } piece
                    && SameCategory(piece.Type, load.Type))
                {
                    _folded++;
                    Report("读", load, piece);
                    return piece;
                }

                // 跨字段的宽读（例如 16 字节 q 寄存器从只读结构体局部中间拷贝一段，中途溅到栈再读回）：
                // 若承载结构体局部从未被改写，直接改回从该结构体局部的同一偏移读取，剥离多余的帧中转。
                if (load.Name == "load.compound"
                    && bytes.Length >= 8
                    && bytes.Length < first.Width
                    && !LayoutVariesWithShared(first.Value)
                    && first.Value is SemanticExpression.Local immutableLocal
                    && Transportable(immutableLocal)
                    && !IsMutatedValueLocal(immutableLocal.Id))
                {
                    var direct = load with
                    {
                        Arguments =
                        [
                            immutableLocal,
                            new SemanticExpression.Constant((long)bytes[0].Index, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)
                        ]
                    };
                    _folded++;
                    Report("读", load, direct);
                    return direct;
                }
            }

            // 读到的是一次宽读（ldp / ldr q）里的一条 lane：字节依次是那次读结果的 [k·n, (k+1)·n)，就是它的第 k 条 lane
            // （`ldp w9, w8, [x8, #132]` 读两个相邻静态字段，w9 存进栈再读回）。lane 宽取这次读的宽度。
            if (!first.Constant
                && bytes[0].Index % bytes.Length == 0
                && bytes.Length is 4 or 8
                && first.Width > bytes.Length
                && bytes.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == bytes[0].Index + position).All(ok => ok)
                && first.Value is SemanticExpression.Local { Id: var wideId }
                && _assignmentCounts.GetValueOrDefault(wideId) == 1
                && _definitions.TryGetValue(wideId, out var wideDefinition)
                && wideDefinition is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" }
                && Transportable(first.Value))
            {
                _folded++;
                var lane = new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [first.Value, new SemanticExpression.Constant((long)(bytes[0].Index / bytes.Length), new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence), load.Evidence)],
                    load.Type is TypeConstraint.Unknown ? new TypeConstraint.Integer(bytes.Length * 8, Signedness.Unknown, load.Evidence) : load.Type,
                    load.Evidence);
                Report("读", load, lane);
                return lane;
            }

            // 读回的正好是同一块里前面一次写写下去的那几个字节，那次写的值本身就是一颗这么宽、只赋值一次的值：读回的就是它。
            // 字节来源追到了按地址传进来的形参中间的一段（JSONNode.ValueEnumerator：`ldr q0, [x1]` 降层成首字段
            // `aArrayEnum._list`、宽度记在证据里，`str q0, [sp]` 再 `ldr q0, [sp]`），拼不成整颗值也不是一个字段，
            // 不认这一条的话这次读留在一块没人写的栈上。
            if (StoredValueReadBack(load, bytes) is { } stored)
            {
                _folded++;
                Report("读", load, stored);
                return stored;
            }

            // 按字节切片读一颗溢出到栈上的基元标量（如 `((byte*)&value)[k]` / `BitConverter` 序列化器对 float/double/int 做 ldrb/ldrh）：
            // 全部字节连续落在同一基元来源的 [start, start + len) 内，直接按小端位切片（浮点先 bit_cast 为同宽整数再右移截断）还原。
            if (!first.Constant
                && load.Name == "load.unknown"
                && load.Type is not TypeConstraint.Float
                && bytes.Length is 1 or 2 or 4
                && bytes.Length < first.Width
                && bytes[0].Index >= 0
                && bytes[0].Index + bytes.Length <= first.Width
                && bytes.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == bytes[0].Index + position).All(ok => ok)
                && (Transportable(first.Value) || StillHolds(first, _sites.GetValueOrDefault(load)))
                && first.Value.Type is TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: >= 16 })
            {
                var bitCarrier = first.Value.Type switch
                {
                    TypeConstraint.Float { Width: 32 } => (SemanticExpression)new SemanticExpression.Unary(
                        "bit_cast",
                        first.Value,
                        new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence),
                        load.Evidence),
                    TypeConstraint.Float { Width: 64 } => new SemanticExpression.Unary(
                        "bit_cast",
                        first.Value,
                        new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence),
                        load.Evidence),
                    _ => first.Value
                };
                var bitShift = bytes[0].Index * 8;
                var shifted = bitShift == 0
                    ? bitCarrier
                    : new SemanticExpression.Binary(
                        ">>u",
                        bitCarrier,
                        new SemanticExpression.Constant((long)bitShift, new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence), load.Evidence),
                        bitCarrier.Type,
                        load.Evidence);
                var sliceType = new TypeConstraint.Integer(bytes.Length * 8, Signedness.Unsigned, load.Evidence);
                var sliced = new SemanticExpression.Unary("truncate", shifted, sliceType, load.Evidence);
                _folded++;
                Report("基元字节切片", load, sliced);
                return sliced;
            }

            // 16 字节全零（q 寄存器清零再读回）：IR 里本来就有 128 位零常量的写法。
            if (bytes.Length > 8 && bytes.All(item => item.Value!.Constant && ((item.Value.Bits >> (item.Index * 8)) & 0xFF) == 0))
            {
                _folded++;
                return new SemanticExpression.Constant(0L, new TypeConstraint.Integer(bytes.Length * 8, Signedness.Unknown, load.Evidence), load.Evidence);
            }

            if (bytes.All(item => item.Value!.Constant) && bytes.Length <= 8)
            {
                ulong bits = 0;
                for (var position = 0; position < bytes.Length; position++)
                {
                    var source = bytes[position];
                    var octet = (source.Value!.Bits >> (source.Index * 8)) & 0xFF;
                    bits |= octet << (position * 8);
                }

                _folded++;
                var constant = ConstantOf(bits, bytes.Length, load.Type, load.Evidence);
                Report("读", load, constant);
                return constant;
            }

            // 同一块内从同一非帧基址连续分块读入（如 4×4B ldr w + str w 经栈中转再 16B ldr q 读回）再整块读出：
            // 只要最早一块读到本次栈读之间没有调用、没有非帧写且基址成分未被改写，整块读与从原基址直接宽读位级等价。
            if (load.Name is "load.compound" or "load.unknown"
                && bytes.Length is 4 or 8 or 16
                && CoalesceContiguousLoads(load, bytes) is { } coalesced)
            {
                _folded++;
                Report("读", load, coalesced);
                return coalesced;
            }

            // 多段写拼成的 2/4/8 字节整数读（如两次 4 字节写进 sp+24 / sp+28 再一次 8 字节 ldr x 读回，
            // 或逐字节写进栈再 4/8 字节读回）：每一段都是完整整数或常量时直接按位或与移位拼出原值，
            // 避免窄标量槽误吞宽读或留下孤立帧访存。
            // 但只要有一处把读出的值作为原始内存写的值实参或非标量结构体实参使用，就必须保留字节级拷贝语义，
            // 交给写拆分 / 结构体实参恢复按原字段写回，绝不能把结构体多字段压成按位或整数（否则高半字段会丢失）。
            if (load.Name == "load.unknown"
                && bytes.Length is 2 or 4 or 8
                && load.Type is TypeConstraint.Unknown or TypeConstraint.Integer
                && !FeedsRawStoreOrStruct(load)
                && ComposeIntegerPieces(load, bytes) is { } composed)
            {
                _folded++;
                Report("读", load, composed);
                return composed;
            }

            return null;
        }

        /// <summary>
        /// 同一块内把一段连续非帧内存分块读入栈槽再整宽读回（常见于编译器展开的 8/16 字节 memcpy 经栈中转）：
        /// 合并回对原基址的一次整宽读，随后栈上死写由 <see cref="DropDeadFrameStores"/> 自动消除。
        /// </summary>
        private SemanticExpression? CoalesceContiguousLoads(SemanticExpression.RuntimeIntrinsic load, ByteSource[] bytes)
        {
            var runs = Runs(bytes);
            if (runs.Count < 2
                || !_sites.TryGetValue(load, out var site)
                || !_positions.TryGetValue(site, out var sitePosition))
            {
                return null;
            }

            var block = _method.Blocks.FirstOrDefault(candidate => candidate.Id == sitePosition.Block);
            if (block is null)
            {
                return null;
            }

            AddressForm? baseAddress = null;
            SemanticExpression.RuntimeIntrinsic? firstChunkLoad = null;
            var firstLoadIndex = -1;
            var earliestIndex = sitePosition.Index;

            foreach (var run in runs)
            {
                if (run.Source.Constant
                    || IsReadSource(run.Source)
                    || run.SourceStart != 0
                    || run.Length != run.Source.Width
                    || run.Length is not (1 or 2 or 4 or 8))
                {
                    return null;
                }

                if (!TryFindSameBlockLoad(block, sitePosition.Index, run.Source.Value, out var chunkLoad, out var loadIndex))
                {
                    return null;
                }

                var chunkWidth = chunkLoad.AccessWidth > 0
                    ? chunkLoad.AccessWidth
                    : chunkLoad.Name == "load.compound" ? 16 : 0;
                if (chunkWidth != run.Length || chunkLoad.Arguments.Length is < 1 or > 2)
                {
                    return null;
                }

                var address = AddressForm.Zero;
                foreach (var argument in chunkLoad.Arguments)
                {
                    address = address.Plus(AddressForm.Of(argument, _definitions));
                }

                if (address.IsFrame || address.IsConstant)
                {
                    return null;
                }

                if (baseAddress is null)
                {
                    if (run.Start != 0)
                    {
                        return null;
                    }

                    baseAddress = address;
                    firstChunkLoad = chunkLoad;
                    firstLoadIndex = loadIndex;
                }
                else if (!address.TryDistance(baseAddress, out var distance) || distance != run.Start)
                {
                    return null;
                }

                if (loadIndex < earliestIndex)
                {
                    earliestIndex = loadIndex;
                }
            }

            if (firstChunkLoad is null || firstLoadIndex < 0)
            {
                return null;
            }

            var addressLocals = firstChunkLoad.Arguments
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();

            // 最早分块读到本次栈读之间不能有调用或非帧写，且首块地址里的局部在首块读后不能被改写。
            for (var index = earliestIndex; index < sitePosition.Index; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic store)
                {
                    var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
                    if (store.Arguments.Length <= addressCount || FrameOffset(store.Arguments[^addressCount..]) is null)
                    {
                        return null;
                    }
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (index > firstLoadIndex && addressLocals.Contains(target.Id))
                    {
                        return null;
                    }
                }
                else
                {
                    return null;
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Call
                        || node is SemanticExpression.RuntimeIntrinsic { Name: var name }
                            && name.StartsWith("call.", StringComparison.Ordinal))
                    {
                        return null;
                    }
                }
            }

            return load with
            {
                Arguments = firstChunkLoad.Arguments,
                AccessWidth = bytes.Length
            };
        }

        private bool TryFindSameBlockLoad(
            SemanticBlock block,
            int beforeIndex,
            SemanticExpression value,
            out SemanticExpression.RuntimeIntrinsic chunkLoad,
            out int loadIndex)
        {
            chunkLoad = null!;
            loadIndex = -1;
            if (value is SemanticExpression.Local local)
            {
                for (var index = beforeIndex - 1; index >= 0; index--)
                {
                    if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                        && target.Id == local.Id)
                    {
                        if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } found)
                        {
                            chunkLoad = found;
                            loadIndex = index;
                            return true;
                        }

                        return false;
                    }
                }

                return false;
            }

            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } direct)
            {
                for (var index = beforeIndex - 1; index >= 0; index--)
                {
                    if (SemanticExpressionWalk.All(block.Statements[index]).Any(node => ReferenceEquals(node, direct)))
                    {
                        chunkLoad = direct;
                        loadIndex = index;
                        return true;
                    }
                }
            }

            return false;
        }

        /// <summary>将覆盖 2/4/8 字节整数读的多段相邻完整整数 / 常量写拼成位精确的无符号移位按位或。</summary>
        private SemanticExpression? ComposeIntegerPieces(SemanticExpression.RuntimeIntrinsic load, ByteSource[] bytes)
        {
            var runs = Runs(bytes);
            if (runs.Count < 2)
            {
                return null;
            }

            var evidence = load.Evidence;
            var targetBits = bytes.Length * 8;
            var arithmeticType = new TypeConstraint.Integer(Math.Max(32, targetBits), Signedness.Unsigned, evidence);
            var shiftCountType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            var site = _sites.GetValueOrDefault(load);
            var terms = new List<SemanticExpression>(runs.Count);
            var hasNonConstant = false;

            foreach (var run in runs)
            {
                if (run.Source.Constant)
                {
                    if (run.Length > 8)
                    {
                        return null;
                    }

                    var mask = run.Length == 8 ? ulong.MaxValue : (1UL << (run.Length * 8)) - 1;
                    var bits = (run.Source.Bits >> (run.SourceStart * 8)) & mask;
                    if (bits == 0)
                    {
                        continue;
                    }

                    var shifted = bits << (run.Start * 8);
                    terms.Add(new SemanticExpression.Constant((long)shifted, arithmeticType, evidence));
                    continue;
                }

                if (IsReadSource(run.Source)
                    || run.SourceStart != 0
                    || run.Length != run.Source.Width
                    || run.Length is not (1 or 2 or 4)
                    || run.Source.Value.Type is not (TypeConstraint.Unknown or TypeConstraint.Integer or TypeConstraint.Enum)
                    || !(Transportable(run.Source.Value) || StillHolds(run.Source, site) || SameBlockOutsideUnclobbered(run.Source, site)))
                {
                    return null;
                }

                hasNonConstant = true;
                var pieceBits = run.Length * 8;
                var pieceUnsigned = new TypeConstraint.Integer(pieceBits, Signedness.Unsigned, evidence);
                SemanticExpression piece = run.Source.Value.Type is TypeConstraint.Integer { Width: var w, Signedness: Signedness.Unsigned } && w == pieceBits
                    ? run.Source.Value
                    : new SemanticExpression.Unary("int_convert", run.Source.Value, pieceUnsigned, evidence);

                var shift = run.Start * 8;
                if (shift == 0)
                {
                    if (arithmeticType.Width > pieceBits)
                    {
                        piece = new SemanticExpression.Unary("zero_extend", piece, arithmeticType, evidence);
                    }

                    terms.Add(piece);
                }
                else
                {
                    // 32 位操作数在 64 位表达式里左移 1..31 位时必须先 zero_extend 到 ulong，
                    // 否则 C# 会按 32 位移位丢掉高位；移 32..63 位由发射器自动补 (ulong) 强转。
                    var left = arithmeticType.Width == 64 && pieceBits == 32 && shift < 32
                        ? new SemanticExpression.Unary("zero_extend", piece, arithmeticType, evidence)
                        : piece;
                    terms.Add(new SemanticExpression.Binary(
                        "<<",
                        left,
                        new SemanticExpression.Constant((long)shift, shiftCountType, evidence),
                        arithmeticType,
                        evidence));
                }
            }

            if (!hasNonConstant || terms.Count == 0)
            {
                return null;
            }

            var combined = terms[0];
            for (var index = 1; index < terms.Count; index++)
            {
                combined = new SemanticExpression.Binary("|", combined, terms[index], arithmeticType, evidence);
            }

            if (bytes.Length == 2)
            {
                return new SemanticExpression.Unary("truncate", combined, new TypeConstraint.Integer(16, Signedness.Unsigned, evidence), evidence);
            }

            // 8 字节读在未显式定成无符号时与 TryByteArrayUnalignedLoad 同口径收成 long，
            // 避免两臂分别得到 long 与 ulong 导致汇合局部退化为 object 并引入装箱异常。
            if (bytes.Length == 8 && load.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned })
            {
                return new SemanticExpression.Unary("cast", combined, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
            }

            return combined;
        }

        /// <summary>
        /// 同一基本块里存进栈的非帧表达式（例如 <c>buffer[i] | ...</c> 或 <c>load.unknown(ptr, 4)</c>）：
        /// 写与读之间只有本帧写（不会与帧外堆/数组内存别名）、且式子用到的局部 / 形参未被改写时，在读处重算与原值相同。
        /// </summary>
        private bool SameBlockOutsideUnclobbered(Source source, SemanticStatement? site)
        {
            if (site is null
                || !_writers.TryGetValue(source, out var writer)
                || !_positions.TryGetValue(writer, out var from)
                || !_positions.TryGetValue(site, out var to)
                || from.Block != to.Block
                || from.Index >= to.Index)
            {
                return false;
            }

            var value = source.Value;
            var readLocals = new HashSet<int>();
            var readParams = new HashSet<int>();
            foreach (var node in SemanticExpressionWalk.All(value))
            {
                switch (node)
                {
                    case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None }:
                    case SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue }:
                    case SemanticExpression.NewArray:
                    case SemanticExpression.Await:
                    case SemanticExpression.Lambda:
                        return false;
                    case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }:
                        return false;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                        when FrameOffset(load.Arguments) is not null:
                        return false;
                    case SemanticExpression.Local local:
                        readLocals.Add(local.Id);
                        break;
                    case SemanticExpression.Parameter param:
                        readParams.Add(param.Index);
                        break;
                }
            }

            _blocksById ??= _method.Blocks.ToDictionary(block => block.Id);
            var block = _blocksById[from.Block];
            var regions = new StorageRegions(_definitions);
            for (var index = from.Index + 1; index < to.Index; index++)
            {
                var between = block.Statements[index];
                if (between is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } && readLocals.Contains(assigned.Id))
                {
                    return false;
                }

                if (between is SemanticStatement.Assign { Target: SemanticExpression.Parameter assignedParam } && readParams.Contains(assignedParam.Index))
                {
                    return false;
                }

                var written = regions.Written(between);
                if (StorageRegions.MayOverlap(written, StorageRegion.Outside))
                {
                    return false;
                }
            }

            return true;
        }

        private HashSet<Source>? _readSourceSet;

        /// <summary>这颗来源是一次读给没有来源的帧字节立的（<see cref="NoteRead"/>），不是方法算出来的值。</summary>
        private bool IsReadSource(Source source) =>
            (_readSourceSet ??= new HashSet<Source>(_readSources.Values, ReferenceEqualityComparer.Instance)).Contains(source);

        private Dictionary<int, List<(SemanticStatement Site, SemanticExpression? Parent)>>? _localUses;

        /// <summary>每颗局部的每一处出现：所在语句，和直接套着它的表达式（直接挂在语句上时为空）。赋值目标本身不算。</summary>
        private Dictionary<int, List<(SemanticStatement Site, SemanticExpression? Parent)>> LocalUses()
        {
            if (_localUses is not null)
            {
                return _localUses;
            }

            var uses = new Dictionary<int, List<(SemanticStatement, SemanticExpression?)>>();
            void Walk(SemanticStatement site, SemanticExpression expression, SemanticExpression? parent)
            {
                if (expression is SemanticExpression.Local local)
                {
                    if (!uses.TryGetValue(local.Id, out var list))
                    {
                        uses[local.Id] = list = [];
                    }

                    list.Add((site, parent));
                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    Walk(site, child, expression);
                }
            }

            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign && ReferenceEquals(root, assign.Target))
                    {
                        continue;
                    }

                    Walk(statement, root, null);
                }
            }

            return _localUses = uses;
        }

        /// <summary>
        /// 这次读读出来的字节至少有一处被原样作为原始内存写的值实参（store.unknown / store.compound）或结构体按值实参传出：
        /// 说明读出的是按字节打包的多字段结构体字，必须保留字节级来源给写拆分与结构体恢复，不能压成按位或整数。
        /// </summary>
        private bool FeedsRawStoreOrStruct(SemanticExpression.RuntimeIntrinsic load)
        {
            if (!_sites.TryGetValue(load, out var site))
            {
                return false;
            }

            return site switch
            {
                SemanticStatement.StoreIntrinsic store =>
                    _stores.TryGetValue(store, out var shape) && shape.Values.Any(value => ReferenceEquals(value, load)),
                SemanticStatement.Assign { Target: SemanticExpression.Local holder, Value: var value } when ReferenceEquals(value, load) =>
                    LocalFeedsRawStoreOrStruct(holder.Id, 0),
                _ => false
            };
        }

        private bool LocalFeedsRawStoreOrStruct(int local, int depth)
        {
            if (depth > 4 || !LocalUses().TryGetValue(local, out var uses) || uses.Count == 0)
            {
                return false;
            }

            foreach (var (site, parent) in uses)
            {
                switch (parent)
                {
                    case null when site is SemanticStatement.StoreIntrinsic store
                        && _stores.TryGetValue(store, out var shape)
                        && shape.Values.Any(value => value is SemanticExpression.Local { Id: var id } && id == local):
                        return true;
                    case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.Arguments[i] is SemanticExpression.Local { Id: var argId }
                                && argId == local
                                && call.ParameterTypes[i] is TypeConstraint.ManagedValue { Type: var paramType }
                                && !IsScalarPrimitive(paramType))
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [SemanticExpression.Local { Id: var whole }, ..] } extract
                        when whole == local:
                        if (site is SemanticStatement.StoreIntrinsic direct
                            && _stores.TryGetValue(direct, out var stored)
                            && stored.Values.Any(value => ReferenceEquals(value, extract)))
                        {
                            return true;
                        }

                        if (site is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: var held }
                            && ReferenceEquals(held, extract)
                            && LocalFeedsRawStoreOrStruct(lane.Id, depth + 1))
                        {
                            return true;
                        }

                        break;
                }
            }

            return false;
        }

        private static bool IsScalarPrimitive(TypeKey type) =>
            type is { Namespace: "System", Name: "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr" };

        /// <summary>
        /// 这次读读出来的值只是被原样写到别处：直接是一次写的值，或落在只赋值一次的局部里、那颗局部的每一处出现都是某次写的值
        /// （成对读再成对写时中间隔一层 lane 抽取）。有一处拿去算、比、传、返回，就是真正的使用。
        /// </summary>
        private bool CopiedOnly(SemanticExpression.RuntimeIntrinsic load)
        {
            if (!_sites.TryGetValue(load, out var site))
            {
                return false;
            }

            return site switch
            {
                SemanticStatement.StoreIntrinsic store => _stores.TryGetValue(store, out var shape) && shape.Values.Any(value => ReferenceEquals(value, load)),
                SemanticStatement.Assign { Target: SemanticExpression.Local holder, Value: var value } when ReferenceEquals(value, load) => HeldOnlyToBeStored(holder.Id, 0),
                _ => false
            };
        }

        /// <summary>取出来的这条 lane 只是被原样写到别处（直接是一次写的值，或落在只为写出去的局部里）。</summary>
        private bool LaneCopiedOnly(SemanticExpression.RuntimeIntrinsic extract, SemanticStatement site) =>
            site switch
            {
                SemanticStatement.StoreIntrinsic store => _stores.TryGetValue(store, out var shape) && shape.Values.Any(value => ReferenceEquals(value, extract)),
                SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: var held } when ReferenceEquals(held, extract) => HeldOnlyToBeStored(lane.Id, 0),
                _ => false
            };

        private bool HeldOnlyToBeStored(int local, int depth)
        {
            if (depth > 4
                || _assignmentCounts.GetValueOrDefault(local) != 1
                || !LocalUses().TryGetValue(local, out var uses)
                || uses.Count == 0)
            {
                return false;
            }

            foreach (var (site, parent) in uses)
            {
                switch (parent)
                {
                    case null when site is SemanticStatement.StoreIntrinsic store
                        && _stores.TryGetValue(store, out var shape)
                        && shape.Values.Any(value => value is SemanticExpression.Local { Id: var id } && id == local)
                        && !shape.Address.Any(part => SemanticExpressionWalk.All(part).Any(node => node is SemanticExpression.Local { Id: var id } && id == local)):
                        continue;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [SemanticExpression.Local { Id: var whole }, ..] } extract
                        when whole == local:
                        if (site is SemanticStatement.StoreIntrinsic direct
                            && _stores.TryGetValue(direct, out var stored)
                            && stored.Values.Any(value => ReferenceEquals(value, extract)))
                        {
                            continue;
                        }

                        if (site is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: var held }
                            && ReferenceEquals(held, extract)
                            && HeldOnlyToBeStored(lane.Id, depth + 1))
                        {
                            continue;
                        }

                        return false;
                    default:
                        return false;
                }
            }

            return true;
        }

        /// <summary>
        /// 方法里每一处对帧读结果的 lane 取用：取用的表达式、所在语句、那次帧读，以及这条 lane 在读出来的字节里的起点与宽度。
        /// 宽度按取出来的值（<c>load.compound_part</c> 看结果类型，<c>load.register_lane</c> 是 8 字节的寄存器字）；
        /// 结构体值上的 <c>load.compound_part</c> 按 4 字节的 lane 数（与 <see cref="Piece"/> 同一口径）。
        /// 被取用的是那次读本身，或只赋值一次、定义就是那次读的局部。
        /// </summary>
        private IEnumerable<(SemanticExpression.RuntimeIntrinsic Extract, SemanticStatement Site, SemanticExpression Load, int Start, int Width)> LaneDemands()
        {
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load, Arguments: [var whole, var index] } extract
                        || !SemanticConstants.TryInt64(index, out var lane)
                        || lane < 0)
                    {
                        continue;
                    }

                    var load = whole is SemanticExpression.Local { Id: var id }
                               && _assignmentCounts.GetValueOrDefault(id) == 1
                               && _definitions.TryGetValue(id, out var defined)
                        ? defined
                        : whole;
                    // lane 宽以指令为准（降层按 `ldp x0, x1` 每条 8 字节记在 AccessWidth 上）：lane 的类型这时多半还没定（Unknown 量出 0），
                    // 按类型量就把这条 lane 整个跳过——UniTask.Defer 的 `return new UniTask(promise, 0)` 第二个寄存器（token 那 8 字节，
                    // 由 `stp x20, xzr` 和 `strh wzr` 两次常量写拼成）因此留成了「丢了 sp」的帧读。
                    var width = extract.Name == RegisterLanes.Load
                        ? RegisterLanes.LaneBytes
                        : extract.AccessWidth > 0 ? extract.AccessWidth : Analyst.ProposalVerifier.WidthOf(extract.Type);
                    if (!_loads.ContainsKey(load) || width is not (1 or 2 or 4 or 8))
                    {
                        continue;
                    }

                    var unit = extract.Name != RegisterLanes.Load && whole.Type is TypeConstraint.ManagedValue ? 4 : width;
                    yield return (extract, statement, load, (int)lane * unit, width);
                }
            }
        }

        /// <summary>
        /// 方法里每一处对帧读结果按字段取用（<c>load.compound(sp).r</c> 或 <c>t = load.compound(sp); t.r</c>）：
        /// 按 metadata 布局换算成字节区间 [offset, offset + width)。
        /// </summary>
        private IEnumerable<(SemanticExpression.Field Field, SemanticStatement Site, SemanticExpression Load, int Start, int Width)> FieldDemands()
        {
            if (_lookup is null)
            {
                yield break;
            }

            var context = _method.Method.DeclaringType;
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
                    {
                        continue;
                    }

                    var load = receiver is SemanticExpression.Local { Id: var id }
                               && _assignmentCounts.GetValueOrDefault(id) == 1
                               && _definitions.TryGetValue(id, out var defined)
                        ? defined
                        : receiver;
                    if (!_loads.ContainsKey(load))
                    {
                        continue;
                    }

                    var owner = receiver.Type is TypeConstraint.ManagedValue { Type: var receiverOwner }
                        ? receiverOwner
                        : field.Key.DeclaringType;
                    if (!AbiTypeKeys.IsFullyBound(owner)
                        || _lookup.ValueTypeInstanceFields(owner, context) is not { Length: > 0 } ownerFields
                        || ownerFields.FirstOrDefault(item => item.Key.Name == field.Key.Name) is not { Offset: >= 0 } info)
                    {
                        continue;
                    }

                    var width = Analyst.ProposalVerifier.WidthOf(info.Type);
                    if (width <= 0 && info.Type is TypeConstraint.ManagedValue { Type: var nested })
                    {
                        width = _lookup.UnboxedInstanceSize(nested, context) ?? 0;
                    }

                    if (width is > 0 and <= 16)
                    {
                        yield return (field, statement, load, (int)info.Offset, width);
                    }
                }
            }
        }

        /// <summary>
        /// 方法里每一处对 8 字节打包帧读按整字节移位与截断取子字（<c>truncate/cast(load)</c>、<c>truncate/cast(load &gt;&gt; 8k)</c>）：
        /// 换算成字节区间 [k, k + width)，复用同一字节切片前递。
        /// </summary>
        private IEnumerable<(SemanticExpression SliceExpr, SemanticStatement Site, SemanticExpression Load, int Start, int Width)> BitSliceDemands()
        {
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is not SemanticExpression.Unary { Operator: "truncate" or "cast", Operand: var operand } narrowing
                        || narrowing.Type is not TypeConstraint.Integer)
                    {
                        continue;
                    }

                    var width = Analyst.ProposalVerifier.WidthOf(narrowing.Type);
                    if (width is not (1 or 2 or 4))
                    {
                        continue;
                    }

                    var shiftBytes = 0;
                    var inner = operand;
                    while (inner is SemanticExpression.Unary { Operator: "cast" or "truncate" or "zero_extend" or "sign_extend", Operand: var unwrapped }
                        && unwrapped is SemanticExpression.Binary { Operator: ">>" or ">>u" })
                    {
                        inner = unwrapped;
                    }

                    if (inner is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shifted, Right: var amount }
                        && SemanticConstants.TryInt64(amount, out var bits)
                        && bits is > 0 and < 64
                        && bits % 8 == 0)
                    {
                        shiftBytes = (int)(bits / 8);
                        inner = shifted;
                    }

                    while (inner is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var unwrapped })
                    {
                        inner = unwrapped;
                    }

                    var load = inner is SemanticExpression.Local { Id: var id }
                               && _assignmentCounts.GetValueOrDefault(id) == 1
                               && _definitions.TryGetValue(id, out var defined)
                        ? defined
                        : inner;
                    if (!_loads.TryGetValue(load, out var bytes)
                        || shiftBytes + width > bytes.Length)
                    {
                        continue;
                    }

                    yield return (narrowing, statement, load, shiftBytes, width);
                }
            }
        }

        /// <summary>
        /// 赋给结构体左值的多来源帧读（如两笔 float 写到 [sp+448, +452] 后 8 字节读出赋给 Vector2 字段）：
        /// 若目标值类型的每个叶子字段都恰好对应一段无冲突且可搬动的字节切片，按字段顺序重建该结构体值
        /// （或全来自同一颗同类型值的对应字段时直接还原成该值）。
        /// </summary>
        private SemanticExpression? ReconstructValueLoad(SemanticExpression.RuntimeIntrinsic load, ByteSource[] bytes)
        {
            if (_lookup is null
                || bytes.Length is not (> 0 and <= 16)
                || bytes.Any(item => item.IsConflict)
                || _atOrigin.Contains(load)
                || !_sites.TryGetValue(load, out var site)
                || site is not SemanticStatement.Assign
                {
                    Target: { Type: TypeConstraint.ManagedValue { Type: var owner } } target,
                    Value: var assignedValue
                }
                || !ReferenceEquals(assignedValue, load)
                || IsScalarPrimitive(owner)
                || (owner.Namespace == "System" && owner.Name == "Decimal")
                || !AbiTypeKeys.IsFullyBound(owner)
                || LayoutVariesWithShared(target))
            {
                return null;
            }

            var context = _method.Method.DeclaringType;
            if (_lookup.IsValueType(owner, context) != true
                || _lookup.UnboxedInstanceSize(owner, context) != bytes.Length
                || _lookup.ValueTypeInstanceFields(owner, context) is not { Length: >= 2 } rawFields)
            {
                return null;
            }

            var ordered = rawFields.OrderBy(field => field.Offset).ToArray();
            var pieces = ImmutableArray.CreateBuilder<SemanticExpression>(ordered.Length);
            var types = ImmutableArray.CreateBuilder<TypeConstraint>(ordered.Length);
            long expectedOffset = 0;
            foreach (var field in ordered)
            {
                var width = Analyst.ProposalVerifier.WidthOf(field.Type);
                if (width <= 0
                    || field.Offset != expectedOffset
                    || expectedOffset + width > bytes.Length)
                {
                    return null;
                }

                if (ForwardSlice(field.Type, load.Evidence, load, (int)field.Offset, width, site) is not { } piece
                    || !SameCategory(piece.Type, field.Type))
                {
                    return null;
                }

                pieces.Add(piece);
                types.Add(field.Type);
                expectedOffset += width;
            }

            if (expectedOffset != bytes.Length)
            {
                return null;
            }

            // 若每个字段片段都是同一颗同类型接收者的对应字段（如 delta2.x, delta2.y），直接还原整颗接收者。
            if (pieces[0] is SemanticExpression.Field { IsStatic: false, Receiver: { } common } firstField
                && common.Type is TypeConstraint.ManagedValue { Type: var commonType }
                && TypeKey.SameDefinition(commonType, owner)
                && pieces.Select((piece, idx) => piece is SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key.Name: var name }
                    && name == ordered[idx].Key.Name
                    && AccessPathFacts.SameValue(recv, common)).All(ok => ok))
            {
                return common;
            }

            return new SemanticExpression.NewObject(
                owner,
                pieces.ToImmutable(),
                target.Type,
                load.Evidence,
                types.ToImmutable());
        }

        /// <summary>按字节区间 [start, start + width) 从帧读前递出单一标量/字段值（不依赖 lane intrinsic 形状）。</summary>
        private SemanticExpression? ForwardSlice(
            TypeConstraint targetType,
            EvidenceSet evidence,
            SemanticExpression load,
            int start,
            int width,
            SemanticStatement site)
        {
            var bytes = _loads[load];
            if (start < 0 || start + width > bytes.Length)
            {
                return null;
            }

            var slice = bytes[start..(start + width)];
            if (slice.Any(item => item.IsConflict))
            {
                return null;
            }

            if (slice.All(item => item.Value!.Constant))
            {
                if (width > 8)
                {
                    return null;
                }

                ulong bits = 0;
                for (var position = 0; position < width; position++)
                {
                    bits |= ((slice[position].Value!.Bits >> (slice[position].Index * 8)) & 0xFF) << (position * 8);
                }

                return ConstantOf(bits, width, targetType, evidence);
            }

            var first = slice[0].Value!;
            if (first.Constant
                || slice.Any(item => IsReadSource(item.Value!))
                || _snapshots.Values.Any(byFrame => byFrame.Values.Any(snapshot => snapshot.Source.Key == first.Key))
                || !slice.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == slice[0].Index + position).All(ok => ok))
            {
                return null;
            }

            if (Transportable(first.Value) || StillHolds(first, site))
            {
                if (slice[0].Index == 0 && width == first.Width && SameCategory(first.Value.Type, targetType))
                {
                    return first.Value;
                }

                if (first.Value.Type is TypeConstraint.ManagedValue
                    && FieldPiece(first.Value, slice[0].Index, width, evidence) is { } piece
                    && SameCategory(piece.Type, targetType))
                {
                    return piece;
                }

                if (first.Value is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Load,
                        Arguments: [var whole, var laneArg]
                    }
                    && whole.Type is TypeConstraint.ManagedValue
                    && SemanticConstants.TryInt64(laneArg, out var laneIndex)
                    && laneIndex >= 0
                    && FieldPiece(whole, (int)laneIndex * RegisterLanes.LaneBytes + slice[0].Index, width, evidence) is { } lanePiece
                    && SameCategory(lanePiece.Type, targetType))
                {
                    return lanePiece;
                }
            }

            return null;
        }

        /// <summary>
        /// 帧读出来的字节里一条 lane 取用的那一段 [start, start + width)：全是常量就是常量；是同一颗值的同一段时按 <see cref="PieceOf"/>
        /// 写成那颗值或它的字段。来源本身搬不动（帧外读、运算式）时，退到同一块里先前写下这几个字节的那次写：
        /// 那次写的值能原样搬动，这一段就是它的同一段（<see cref="StoredPiece"/>）。
        /// </summary>
        private SemanticExpression? ForwardLane(SemanticExpression.RuntimeIntrinsic extract, SemanticExpression load, int start, int width, SemanticStatement site)
        {
            var bytes = _loads[load];
            if (start + width > bytes.Length)
            {
                return null;
            }

            var slice = bytes[start..(start + width)];
            if (slice.Any(item => item.IsConflict))
            {
                return null;
            }

            if (slice.All(item => item.Value!.Constant))
            {
                ulong bits = 0;
                for (var position = 0; position < width; position++)
                {
                    bits |= ((slice[position].Value!.Bits >> (slice[position].Index * 8)) & 0xFF) << (position * 8);
                }

                return ConstantOf(bits, width, extract.Type, extract.Evidence);
            }

            var first = slice[0].Value!;
            // 取出来只为原样写到别处的 lane 是拷贝的一步：来历不明的帧字节的拷贝不改写（同 <see cref="Forward"/>）。
            // 整次读回的字节出自几次不同的读（一颗值分几段读出来、搬到这里，这次一并读回）：按 lane 换成那几次读，这颗值就散成互不相干的几截，
            // 下游认不出它们合起来是一颗值（Mirror SendToReadyObservers 的 ArraySegment：两次 ldr、成对溅出、循环里成对读回按值传）。
            // 原处要是还在，整次读已经改到原处去了（见 Forward）；走到这里是原处保不住，这份拷贝就是这颗值所在，读它的形状留给帧变量恢复。
            if (slice.Any(item => IsReadSource(item.Value!))
                && (LaneCopiedOnly(extract, site)
                    || bytes.Any(item => !item.IsConflict && item.Value!.Key != first.Key)))
            {
                return null;
            }

            // 被调方经 ref / this 写回的那段（快照）由帧变量恢复按槽命名（`point.x`），不在这里换成快照局部。
            if (first.Constant
                || _snapshots.Values.Any(byFrame => byFrame.Values.Any(snapshot => snapshot.Source.Key == first.Key))
                || !slice.Select((item, position) => (ReferenceEquals(item.Value, first) || item.Value!.Key == first.Key) && item.Index == slice[0].Index + position).All(ok => ok))
            {
                return null;
            }

            if ((Transportable(first.Value) || StillHolds(first, site))
                && PieceOf(first.Value, first.Width, slice[0].Index, width, extract) is { } direct)
            {
                return direct;
            }

            if (_sites.TryGetValue(load, out var reader)
                && StoredPiece(reader, (SemanticExpression.RuntimeIntrinsic)load, start, width, extract) is { } stored)
            {
                return stored;
            }

            // 上面按语句往回找那次写，只走得通「同一块里在前、或唯一前驱链上」的；隔着汇合就找不到。状态已经说了：每条路上这几个字节
            // 都是同一颗能原样搬动的值的同一段（上面逐字节核过是连着的同一来源）——写成它对齐的第 k 条 lane，与 StoredPiece 同一写法。
            // g2 CinemachineCollider.GetPushBackDistance：startPlane 的法线 x 单独 `str s0, [sp, #4]`，分支汇合之后 `ldp s0, s1, [sp, #4]` 读回；
            // 第 1 路（y）认得出字段，第 0 路（首寄存器记的是整颗 startPlane）只能写成 lane，找不到写就留成一次窄读，槽也就提不起来。
            // 只在这一段是一颗更宽的东西的一部分时这么写：写下去的比取用的这段宽（`str q1` 存 16 字节、按 4 字节一条 lane 读回——写的宽度以指令为准，
            // 值定成 f32 只是推断），或值本身是比这段宽的复合值（整颗 Plane 只把头 4 字节 `str s0` 写下去）。
            // 取用的就是整次写下去的字节、值又不比它宽（`stp x8, x11` 溅出的 int 尺寸，8 字节整格读回）时读到的就是那颗寄存器值：
            // PieceOf 没认（定的型比格窄）就留给栈槽转发按格认回那颗局部——写成「i32 的第 0 条 lane」下游没有一趟认得
            // （bd UniTask.WhenAll：sizeof(T) 的溅出读成 lane，动态 alloca 的块长就此说不清，整个 FGS 体散掉）。
            // NaturalWidth：复合值 / 宽向量量不出体积时为负（总比一条 lane 宽），没定型为 0。
            var extent = NaturalWidth(first.Value);
            if ((first.Width > width || extent < 0 || extent > width)
                && Transportable(first.Value)
                && !LayoutVariesWithShared(first.Value))
            {
                var unit = extract.Name != RegisterLanes.Load && first.Value.Type is TypeConstraint.ManagedValue ? 4 : width;
                if (slice[0].Index % unit == 0)
                {
                    return extract with
                    {
                        Arguments =
                        [
                            first.Value,
                            new SemanticExpression.Constant((long)(slice[0].Index / unit), new TypeConstraint.Integer(32, Signedness.Signed, extract.Evidence), extract.Evidence)
                        ]
                    };
                }
            }

            return null;
        }

        /// <summary>
        /// 一颗值从 <paramref name="from"/> 起的 <paramref name="width"/> 个字节：从头起、值本身就这么宽（或比它宽的写落下去的低位，
        /// 小端下就是这颗值）时是值本身；结构体值里按布局恰好是一个字段时是那个字段。
        /// </summary>
        private SemanticExpression? PieceOf(SemanticExpression value, int sourceWidth, int from, int width, SemanticExpression.RuntimeIntrinsic extract)
        {
            if (LayoutVariesWithShared(value))
            {
                return null;
            }

            var natural = NaturalWidth(value);
            if (from == 0
                && (natural == width
                    || natural == 0 && sourceWidth == width
                    || natural > width && LoadedWidth(value) == width
                    // AArch64 写 32 位通用寄存器（wN）隐式零扩展到 64 位（xN）：按 8 字节溢出再整格读回 8 字节仍是同一颗值。
                    || natural is > 0 and <= 4
                        && sourceWidth == 8
                        && width == 8
                        && value.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && extract.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Unknown)
                && SameCategory(value.Type, extract.Type))
            {
                return value;
            }

            return value.Type is TypeConstraint.ManagedValue
                   && FieldPiece(value, from, width, extract.Evidence) is { } field
                   && SameCategory(field.Type, extract.Type)
                ? field
                : null;
        }

        /// <summary>
        /// 这次读之前、离它最近的一次盖到 [读起点 + start, + width) 的帧写（同一块里往前找，找不到再顺着唯一前驱往上找）：
        /// 这段整个落在它的某一个值里，写下去的字节与读到的逐字节相同，那个值能原样搬动（只赋值一次的局部）时，这一段就是
        /// 那个值的同一段——是值本身或字段就写成它，否则写成它对齐的第 k 条 lane。写所在的块支配读（同一块在前，或唯一前驱链上），
        /// 那个值的定义也就支配这次取用。
        /// </summary>
        private SemanticExpression? StoredPiece(SemanticStatement reader, SemanticExpression.RuntimeIntrinsic load, int start, int width, SemanticExpression.RuntimeIntrinsic extract)
        {
            if (!_positions.TryGetValue(reader, out var read) || FrameOffset(load.Arguments) is not { } frame)
            {
                return null;
            }

            var loaded = _loads[load];
            var from = frame + start;
            var blockId = read.Block;
            var end = read.Index;
            for (var hops = 0; hops < 8; hops++)
            {
                var block = _method.Blocks.First(candidate => candidate.Id == blockId);
                for (var index = end - 1; index >= 0; index--)
                {
                    var statement = block.Statements[index];
                    if (!_stores.TryGetValue(statement, out var shape)
                        || shape.Frame is not { } written
                        || written >= from + width
                        || from >= written + shape.Values.Length * shape.LaneWidth)
                    {
                        continue;
                    }

                    var relative = (int)(from - written);
                    var within = relative % shape.LaneWidth;
                    if (relative < 0
                        || within + width > shape.LaneWidth
                        || !_storeBytes.TryGetValue(statement, out var storeBytes)
                        || !Enumerable.Range(0, width).All(position => storeBytes[relative + position].SameAs(loaded[start + position])))
                    {
                        return null;
                    }

                    var value = shape.Values[relative / shape.LaneWidth];
                    if (!Transportable(value) || LayoutVariesWithShared(value))
                    {
                        return null;
                    }

                    if (PieceOf(value, shape.LaneWidth, within, width, extract) is { } piece)
                    {
                        return piece;
                    }

                    // 不要对窄于目标提取宽度的源值构造 load.compound_part（如对 4 字节值造 8 字节 lane 0）。
                    var storedWidth = NaturalWidth(value);
                    if (storedWidth > 0 && width > storedWidth)
                    {
                        return null;
                    }

                    var unit = extract.Name != RegisterLanes.Load && value.Type is TypeConstraint.ManagedValue ? 4 : width;
                    return within % unit == 0
                        ? extract with { Arguments = [value, new SemanticExpression.Constant((long)(within / unit), new TypeConstraint.Integer(32, Signedness.Signed, extract.Evidence), extract.Evidence)] }
                        : null;
                }

                if (_predecessors?.GetValueOrDefault(blockId) is not [var single] || single == blockId)
                {
                    return null;
                }

                blockId = single;
                end = _method.Blocks.First(candidate => candidate.Id == single).Statements.Length;
            }

            return null;
        }

        /// <summary>
        /// 一次写的字节来自几颗不同的值：按来源边界拆开。每段必须是一颗完整的值、一段常量、
        /// 或某颗值的一条对齐的 lane；有一段写不出来就整条不拆。
        /// </summary>
        private ImmutableArray<SemanticStatement>? Split(SemanticStatement.StoreIntrinsic store, StoreShape shape)
        {
            var total = shape.Values.Length * shape.LaneWidth;
            var bytes = new ByteSource[total];
            var traced = false;
            for (var lane = 0; lane < shape.Values.Length; lane++)
            {
                _throughFrame = false;
                var laneBytes = StoredBytes(shape.Values[lane], shape.LaneWidth);
                if (laneBytes is null)
                {
                    var source = _laneSources.TryGetValue((store, lane), out var known)
                        ? known
                        : MakeSource(shape.Values[lane], Math.Max(WholeWidth(shape.Values[lane]), shape.LaneWidth), null);
                    laneBytes = Enumerable.Range(0, shape.LaneWidth).Select(index => new ByteSource(source, index)).ToArray();
                }
                else if (_throughFrame)
                {
                    traced = true;
                }

                Array.Copy(laneBytes, 0, bytes, lane * shape.LaneWidth, shape.LaneWidth);
            }

            // 各 lane 依次正好是同一颗结构体值的全部字节（两寄存器传进来的结构体溅回栈：x1 是低 8 字节、x2 是高 8 字节）：
            // 那是一次整颗写，收成写那颗值本身，下游按结构体赋值认。
            if (WholeValueStore(store, shape, bytes) is { } whole)
            {
                _folded++;
                return [whole];
            }

            // 只有经栈拷贝来的写才拆：值本身就是寄存器里的值时，原来的写已经是最直接的写法。
            if (!traced || bytes.Any(item => item.IsConflict))
            {
                return null;
            }

            // 字节按最早的名字看：一次读读到的字节里本来就有来源的那几个，在那次读的值上只是多了个别名
            // （`ldp x8, x30, [sp, #0x18]` 把结构体末 8 字节和保存的 x30 一并读出：前 8 字节是两次 ReadInt 的结果，后 8 字节才没来源；
            // `str x8, [x19, #16]` 写出去的就是那两颗 int，照样按来源拆成两个字段的写——按别名看成「那次读的第 0 条 lane」就拆不开，
            // 8 字节整个落在 bankIndex 上，audioIndex 丢了）。
            if (_aliases.Count > 0)
            {
                bytes = [.. bytes.Select(Root)];
            }

            // 写出去的字节里有读立的来源：这是帧上内容的拷贝（一部分来历不明），原样留给下游按整颗拷贝认，不按来源拆。
            if (bytes.Any(item => IsReadSource(item.Value!)))
            {
                return null;
            }

            var runs = Runs(bytes);
            // 每条 lane 自身都恰好是一颗完整的值：不拆，保持原来那一条宽写（stp 写整个元素、q 寄存器写整段），
            // 只把经栈中转的 lane 原地换成那颗值。结构体值的整颗拷贝原样留给下游的值类型拷贝折叠。
            if (runs.Count == shape.Values.Length
                && runs.Select((run, index) => run.Start == index * shape.LaneWidth && run.Length == shape.LaneWidth).All(ok => ok)
                && runs.All(run => run.Whole is not null))
            {
                var lanes = shape.Values.ToBuilder();
                var replaced = false;
                for (var index = 0; index < lanes.Count; index++)
                {
                    var run = runs[index];
                    if (ReferenceEquals(run.Whole, lanes[index])
                        || run.Source.Value.Type is TypeConstraint.ManagedValue
                        || (run.Source.Constant && lanes[index] is SemanticExpression.Constant))
                    {
                        continue;
                    }

                    lanes[index] = run.Whole!;
                    replaced = true;
                }

                if (!replaced)
                {
                    return null;
                }

                _folded++;
                return [store with { Arguments = store.Arguments.SetItem(0, lanes[0]).RemoveRange(0, lanes.Count).InsertRange(0, lanes) }];
            }

            // 整次写是同一颗结构体值的连续一段：这是（部分）结构体拷贝，原写的形状留给下游的值类型拷贝折叠。
            if (runs.All(run => !run.Source.Constant && run.Source.Key == runs[0].Source.Key)
                && runs.Select((run, index) => index == 0 || run.SourceStart == runs[index - 1].SourceStart + runs[index - 1].Length).All(ok => ok))
            {
                return null;
            }

            // 按来源拆出来的每一段写在「基址 + 常量位移」上：地址里还有一项下标（不是常量）时没法这样写，原样留着。
            if (shape.Address.Length > 2 || shape.Address.Length == 2 && !SemanticConstants.TryInt64(shape.Address[1], out _))
            {
                return null;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var baseAddress = shape.Address[0];
            var displacement = shape.Address.Length > 1 && SemanticConstants.TryInt64(shape.Address[1], out var given) ? given : 0;
            foreach (var run in runs)
            {
                var value = run.Whole ?? Piece(run, store.Evidence);
                if (value is null)
                {
                    return null;
                }

                statements.Add(new SemanticStatement.StoreIntrinsic(
                    run.Length > 8 ? "store.compound" : "store.unknown",
                    [value, baseAddress, new SemanticExpression.Constant(displacement + run.Start, new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence), store.Evidence)],
                    store.Evidence)
                {
                    AccessWidth = run.Length
                });
            }

            _folded++;
            if (Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} 拆 {SemanticDump.Statement(store)} → {statements.Count} 段");
            }

            return statements.ToImmutable();
        }

        private SemanticStatement? WholeValueStore(SemanticStatement.StoreIntrinsic store, StoreShape shape, ByteSource[] bytes)
        {
            if (shape.Values.Length < 2
                || bytes.Length == 0
                || bytes[0].IsConflict
                || bytes[0].Value is not { Constant: false } source
                || source.Width != bytes.Length
                || source.Value.Type is not TypeConstraint.ManagedValue
                || !Transportable(source.Value))
            {
                return null;
            }

            for (var index = 0; index < bytes.Length; index++)
            {
                if (bytes[index].IsConflict
                    || bytes[index].Index != index
                    || !(ReferenceEquals(bytes[index].Value, source) || bytes[index].Value!.Key == source.Key))
                {
                    return null;
                }
            }

            return new SemanticStatement.StoreIntrinsic(
                bytes.Length > 8 ? "store.compound" : "store.unknown",
                [source.Value, .. shape.Address],
                store.Evidence)
            {
                AccessWidth = bytes.Length
            };
        }

        private sealed record Segment(int Start, int Length, Source Source, int SourceStart, SemanticExpression? Whole);

        /// <summary>
        /// 按「同一来源、来源字节连续」切段。常量也一样：不同的两次写各是一段，切口就和原来那两次写的边界一致
        /// （拼在一起会切出落在字段中间的写）。
        /// </summary>
        private List<Segment> Runs(ByteSource[] bytes)
        {
            var runs = new List<Segment>();
            var start = 0;
            while (start < bytes.Length)
            {
                var source = bytes[start].Value!;
                var end = start + 1;
                while (end < bytes.Length
                       && (ReferenceEquals(bytes[end].Value, source) || bytes[end].Value!.Key == source.Key)
                       && bytes[end].Index == bytes[start].Index + (end - start))
                {
                    end++;
                }

                SemanticExpression? whole = null;
                if (source.Constant)
                {
                    whole = bytes[start].Index == 0 && end - start == source.Width
                        ? source.Value
                        : ConstantPart(source, bytes[start].Index, end - start);
                }
                else if (bytes[start].Index == 0 && end - start == source.Width && Transportable(source.Value))
                {
                    whole = source.Value;
                }

                runs.Add(new Segment(start, end - start, source, bytes[start].Index, whole));
                start = end;
            }

            return runs;
        }

        /// <summary>一颗常量里 [from, from+length) 那几个字节。</summary>
        private static SemanticExpression? ConstantPart(Source source, int from, int length)
        {
            if (length > 8)
            {
                return source.Bits == 0
                    ? new SemanticExpression.Constant(0L, new TypeConstraint.Integer(length * 8, Signedness.Unknown, source.Value.Evidence), source.Value.Evidence)
                    : null;
            }

            var bits = (source.Bits >> (from * 8)) & (length >= 8 ? ulong.MaxValue : (1UL << (length * 8)) - 1);
            return new SemanticExpression.Constant(
                (long)bits,
                new TypeConstraint.Integer(length * 8, Signedness.Unknown, source.Value.Evidence),
                source.Value.Evidence);
        }

        /// <summary>
        /// 结构体值里 [from, from+length) 那几个字节：按布局恰好是一个字段（嵌套结构体逐层下钻）时写成字段访问。
        /// </summary>
        /// <summary>
        /// 值类型的布局随共享的 T 变（<c>UniTask&lt;T&gt;</c>）：字节布局编译期不定，完全共享体里也按指针传（寄存器里是地址），不能按布局切字段、也不能按 lane 取
        /// （bd UniTask.WhenAll&lt;T1…T7&gt; 栈上传来的 task3…task7 溢出到帧上又读回，以前写成 `task7.source`）。
        /// </summary>
        private static bool LayoutVariesWithShared(SemanticExpression value) =>
            value.Type is TypeConstraint.ManagedValue { Type: var key } && FullySharedGenericAbi.LayoutVariesWithShared(key);

        private HashSet<int>? _mutatedValueLocals;
        private HashSet<int>? _addressTakenLocals;
        private HashSet<int>? _mutatedParameters;

        private void EnsureMutationSets()
        {
            if (_mutatedValueLocals is not null)
            {
                return;
            }

            var mutated = new HashSet<int>();
            var addressTaken = new HashSet<int>();
            var mutatedParams = new HashSet<int>();

            void NoteMutatedRoot(SemanticExpression expr)
            {
                SemanticExpression current = expr;
                while (current is SemanticExpression.Field { Receiver: { } receiver })
                {
                    current = receiver;
                }

                if (current is SemanticExpression.Local loc)
                {
                    mutated.Add(loc.Id);
                }
                else if (current is SemanticExpression.Parameter p)
                {
                    mutatedParams.Add(p.Index);
                }
            }

            void ScanStatement(SemanticStatement statement, bool insideLambda)
            {
                if (insideLambda && statement is SemanticStatement.Assign { Target: SemanticExpression.Local lamLoc })
                {
                    mutated.Add(lamLoc.Id);
                    addressTaken.Add(lamLoc.Id);
                }
                else if (insideLambda && statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter lamParam })
                {
                    mutatedParams.Add(lamParam.Index);
                }

                if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } fieldAssign)
                {
                    NoteMutatedRoot(fieldAssign.Target);
                }
                else if (statement is SemanticStatement.StoreIntrinsic store)
                {
                    var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
                    foreach (var addr in store.Arguments[^addressCount..])
                    {
                        foreach (var local in SemanticExpressionWalk.All(addr).OfType<SemanticExpression.Local>())
                        {
                            mutated.Add(local.Id);
                        }

                        foreach (var p in SemanticExpressionWalk.All(addr).OfType<SemanticExpression.Parameter>())
                        {
                            mutatedParams.Add(p.Index);
                        }
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.AddressOf addressOf:
                            foreach (var local in SemanticExpressionWalk.All(addressOf.Target).OfType<SemanticExpression.Local>())
                            {
                                mutated.Add(local.Id);
                                addressTaken.Add(local.Id);
                            }

                            foreach (var p in SemanticExpressionWalk.All(addressOf.Target).OfType<SemanticExpression.Parameter>())
                            {
                                mutatedParams.Add(p.Index);
                            }

                            break;
                        case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: var operand }:
                            foreach (var local in SemanticExpressionWalk.All(operand).OfType<SemanticExpression.Local>())
                            {
                                mutated.Add(local.Id);
                                addressTaken.Add(local.Id);
                            }

                            foreach (var p in SemanticExpressionWalk.All(operand).OfType<SemanticExpression.Parameter>())
                            {
                                mutatedParams.Add(p.Index);
                            }

                            break;
                        case SemanticExpression.Call call:
                            if (call.Receiver is SemanticExpression.Local receiverLocal
                                && receiverLocal.Type is TypeConstraint.ManagedValue { Type: var recvType }
                                && !IsCliPrimitive(recvType))
                            {
                                mutated.Add(receiverLocal.Id);
                            }
                            else if (call.Receiver is SemanticExpression.Parameter receiverParam
                                && receiverParam.Type is TypeConstraint.ManagedValue { Type: var recvParamType }
                                && !IsCliPrimitive(recvParamType))
                            {
                                mutatedParams.Add(receiverParam.Index);
                            }

                            if (call.StructureReturn is { } sret)
                            {
                                foreach (var local in SemanticExpressionWalk.All(sret).OfType<SemanticExpression.Local>())
                                {
                                    mutated.Add(local.Id);
                                }

                                foreach (var p in SemanticExpressionWalk.All(sret).OfType<SemanticExpression.Parameter>())
                                {
                                    mutatedParams.Add(p.Index);
                                }
                            }

                            if (!call.ParameterTypes.IsDefaultOrEmpty)
                            {
                                for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                                {
                                    if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                                    {
                                        foreach (var local in SemanticExpressionWalk.All(call.Arguments[i]).OfType<SemanticExpression.Local>())
                                        {
                                            mutated.Add(local.Id);
                                        }

                                        foreach (var p in SemanticExpressionWalk.All(call.Arguments[i]).OfType<SemanticExpression.Parameter>())
                                        {
                                            mutatedParams.Add(p.Index);
                                        }
                                    }
                                }
                            }

                            break;
                        case SemanticExpression.NewObject newObj when !newObj.ParameterTypes.IsDefaultOrEmpty:
                            for (var i = 0; i < newObj.Arguments.Length && i < newObj.ParameterTypes.Length; i++)
                            {
                                if (newObj.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                                {
                                    foreach (var local in SemanticExpressionWalk.All(newObj.Arguments[i]).OfType<SemanticExpression.Local>())
                                    {
                                        mutated.Add(local.Id);
                                    }

                                    foreach (var p in SemanticExpressionWalk.All(newObj.Arguments[i]).OfType<SemanticExpression.Parameter>())
                                    {
                                        mutatedParams.Add(p.Index);
                                    }
                                }
                            }

                            break;
                        case SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" or "call.memset", Arguments.Length: >= 1 } copy:
                            foreach (var local in SemanticExpressionWalk.All(copy.Arguments[0]).OfType<SemanticExpression.Local>())
                            {
                                mutated.Add(local.Id);
                            }

                            foreach (var p in SemanticExpressionWalk.All(copy.Arguments[0]).OfType<SemanticExpression.Parameter>())
                            {
                                mutatedParams.Add(p.Index);
                            }

                            break;
                        case SemanticExpression.Lambda lambda:
                            foreach (var inner in lambda.BodyStatements)
                            {
                                ScanStatement(inner, insideLambda: true);
                            }

                            break;
                    }
                }
            }

            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                ScanStatement(statement, insideLambda: false);
            }

            _mutatedValueLocals = mutated;
            _addressTakenLocals = addressTaken;
            _mutatedParameters = mutatedParams;
        }

        /// <summary>单赋值局部在定义之后是否可能被原地改写或取地址（字段写、原始存储、byref/非只读实例调用、sret、取地址、lambda 改写）。</summary>
        private bool IsMutatedValueLocal(int localId)
        {
            EnsureMutationSets();
            return _mutatedValueLocals!.Contains(localId);
        }

        private bool IsAddressTakenLocal(int localId)
        {
            EnsureMutationSets();
            return _addressTakenLocals!.Contains(localId);
        }

        private bool IsMutatedParameter(int parameterIndex)
        {
            EnsureMutationSets();
            return _mutatedParameters!.Contains(parameterIndex);
        }

        private SemanticExpression? FieldPiece(SemanticExpression value, int from, int length, EvidenceSet evidence)
        {
            if (_lookup is null || value.Type is not TypeConstraint.ManagedValue { Type: var owner })
            {
                return null;
            }

            var context = _method.Method.DeclaringType;
            for (var depth = 0; depth < 6; depth++)
            {
                if (_lookup.FindInstanceField(owner, from, context) is { } exact
                    && Analyst.ProposalVerifier.WidthOf(exact.Type) is var width
                    && (width == length || exact.Type is TypeConstraint.ManagedValue { Type: var inner } && _lookup.UnboxedInstanceSize(inner, context) == length))
                {
                    return new SemanticExpression.Field(exact.Key, value, false, exact.Type, evidence);
                }

                if (_lookup.FindEnclosingValueField(owner, from, out var start, context) is not { Type: TypeConstraint.ManagedValue { Type: var nested } } enclosing)
                {
                    return null;
                }

                value = new SemanticExpression.Field(enclosing.Key, value, false, enclosing.Type, evidence);
                owner = nested;
                from -= (int)start;
            }

            return null;
        }

        /// <summary>某颗值的一段：结构体值按布局写成字段；否则段宽能整除、对齐时是它的第 k 条 lane。</summary>
        private SemanticExpression? Piece(Segment run, EvidenceSet evidence)
        {
            if (!run.Source.Constant && FieldPiece(run.Source.Value, run.SourceStart, run.Length, evidence) is { } field)
            {
                return field;
            }

            if (run.Source.Constant
                || !Transportable(run.Source.Value)
                || run.Length is not (1 or 2 or 4 or 8)
                || run.SourceStart % run.Length != 0)
            {
                return null;
            }

            // 结构体值上的多 lane 浮点切片（如 `LensSettings` 的 `[8..16)` = `NearClipPlane, FarClipPlane` 或 `Matrix4x4` 的 `m01, m11`）：
            // 直接用解析出的字段构建精确的 `insert.compound_part` 打包向量，彻底消除 `load.compound_part(val, start/4)` 步长(4B)与类型宽(8B)不一致导致的偏移翻倍错误。
            if (run.Source.Value.Type is TypeConstraint.ManagedValue)
            {
                if (run.SourceStart % 4 != 0 || run.Length < 4)
                {
                    return null;
                }

                if (FloatLanes(run.Source.Value, run.SourceStart, run.Length))
                {
                    var packedType = new TypeConstraint.Float(run.Length * 8, evidence);
                    SemanticExpression packed = new SemanticExpression.Constant(0.0, packedType, evidence);
                    var laneCount = run.Length / 4;
                    for (var laneIndex = 0; laneIndex < laneCount; laneIndex++)
                    {
                        var laneField = FieldPiece(run.Source.Value, run.SourceStart + laneIndex * 4, 4, evidence);
                        if (laneField is null)
                        {
                            return null;
                        }

                        packed = new SemanticExpression.RuntimeIntrinsic(
                            "insert.compound_part",
                            [
                                packed,
                                new SemanticExpression.Constant((long)laneIndex, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                                laneField
                            ],
                            packedType,
                            evidence) { AccessWidth = 4 };
                    }

                    return packed;
                }

                return new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [run.Source.Value, new SemanticExpression.Constant((long)(run.SourceStart / run.Length), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
                    new TypeConstraint.Integer(run.Length * 8, Signedness.Unknown, evidence),
                    evidence) { AccessWidth = run.Length };
            }

            var laneType = run.Source.Value.Type is TypeConstraint.Float && run.Length is 4 or 8
                ? (TypeConstraint)new TypeConstraint.Float(run.Length * 8, evidence)
                : new TypeConstraint.Integer(run.Length * 8, Signedness.Unknown, evidence);
            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [run.Source.Value, new SemanticExpression.Constant((long)(run.SourceStart / run.Length), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
                laneType,
                evidence);
        }

        /// <summary>结构体值 [from, from + length) 这几个字节每 4 字节都是一个 f32 字段（可嵌套）。</summary>
        private bool FloatLanes(SemanticExpression value, int from, int length)
        {
            for (var at = from; at < from + length; at += 4)
            {
                if (FieldPiece(value, at, 4, value.Evidence) is not { Type: TypeConstraint.Float { Width: 32 } })
                {
                    return false;
                }
            }

            return length is 8 or 16;
        }

        /// <summary>能原样搬到别处的值：常量、形参、只赋值一次的局部，或由它们组成的纯运算。</summary>
        /// <summary>
        /// 同一块里在这次读之前、写到栈上的一次单值写，写下去的字节和这次读到的逐字节相同、宽度相同：那次写的值（得是能原样搬动的）。
        /// </summary>
        private SemanticExpression? StoredValueReadBack(SemanticExpression.RuntimeIntrinsic load, ByteSource[] bytes)
        {
            if (!_sites.TryGetValue(load, out var site) || !_positions.TryGetValue(site, out var read))
            {
                return null;
            }

            foreach (var (store, written) in _storeBytes)
            {
                if (_stores.TryGetValue(store, out var shape)
                    && shape is { Frame: not null, Values: [var value] }
                    && written.Length == bytes.Length
                    && _positions.TryGetValue(store, out var position)
                    && position.Block == read.Block
                    && position.Index < read.Index
                    && written.Zip(bytes).All(pair => SameByte(pair.First, pair.Second))
                    && Transportable(value)
                    && SameCategory(value.Type, load.Type)
                    && ValueWidth(value) == bytes.Length)
                {
                    return value;
                }
            }

            return null;
        }

        /// <summary>
        /// 一颗值本身有几个字节：读出它的那次访存的宽度、按宽读收成首字段时记在证据里的宽度，再不然按类型。
        /// 写下去的比它窄（<c>ldr q8</c> 读进 16 字节、<c>str s8</c> 只写低 4 字节）时，写下去的不是这颗值。
        /// </summary>
        private int ValueWidth(SemanticExpression value)
        {
            if (WholeWidth(value) is > 0 and var whole)
            {
                return whole;
            }

            var defined = value is SemanticExpression.Local { Id: var id } && _definitions.TryGetValue(id, out var definition) ? definition : value;
            return defined is SemanticExpression.Field field && WideAccessEvidence.Read(field.Evidence) is { Width: var wide }
                ? wide
                : NaturalWidth(value);
        }

        private bool Transportable(SemanticExpression value) => value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Parameter parameter =>
                !_assignedParameters.Contains(parameter.Index)
                && !ByRefParameterAccessFolding.IsByRef(parameter)
                && !IsMutatedParameter(parameter.Index),
            SemanticExpression.Local local =>
                _assignmentCounts.GetValueOrDefault(local.Id) == 1
                && local.Type is not TypeConstraint.ManagedByRef
                && !IsMutatedValueLocal(local.Id),
            // 未被原地改写的只读值类型局部上的字段（如 `Quaternion rotation = Inverse(...);` 的 `rotation.z`）：纯值分量，跨调用不变。
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } holder }
                when Transportable(holder) && !(holder is SemanticExpression.Local vLocal && IsMutatedValueLocal(vLocal.Id)) => true,
            // 仅纯值类型构造可搬移，绝不搬移引用类型分配（会复制对象分配和构造副作用）或带集合初始化器的构造。
            SemanticExpression.NewObject created =>
                created.Type is TypeConstraint.ManagedValue
                && created.CollectionItems.IsDefaultOrEmpty
                && created.Arguments.All(Transportable),
            SemanticExpression.Binary binary => Transportable(binary.Left) && Transportable(binary.Right),
            SemanticExpression.Unary unary => Transportable(unary.Operand),
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" or "load.compound_part" or "insert.compound_part" or RegisterLanes.Load } intrinsic =>
                intrinsic.Arguments.All(Transportable),
            // 本方法自己的 MethodInfo（完全共享体的隐藏实参）与元数据句柄整个方法里都是同一颗值，和形参一样搬得走：
            // 寄存器不够时它被溢出到帧上、每次取 RGCTX 前读回（Mirror SyncList.OnDeserializeDelta）。
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsEmpty: true } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var metadata } handle when metadata.StartsWith("metadata.", StringComparison.Ordinal) =>
                handle.Arguments.All(Transportable),
            _ => false
        };

        /// <summary>调用结果写进缓冲区的字节数：结构体按未装箱大小，标量按宽度；量不到为 0。</summary>
        private int ReturnSize(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => _lookup?.UnboxedInstanceSize(value, _method.Method.DeclaringType) ?? 0,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: var bits } when bits % 8 == 0 => bits / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            _ => 0
        };

        /// <summary>
        /// 值本身占几个字节：结构体按未装箱大小，标量按类型宽度；量不到为 0。q 寄存器存进栈的常常是 12 字节的 Vector3 加 4 字节无关数据，
        /// 读回 16 字节时那不是「同一颗值」，不能整颗前递。
        /// </summary>
        /// <summary>
        /// 值是一次读的结果时那次读的宽度（经只赋值一次的局部追过去）；不是读为 0。
        /// 宽读的第一路（<c>ldp q1, q0, [x0, #0x80]</c> 的 q1）按「lane 0 寄存器 = 整颗值」定成了起点处那颗结构体的类型，
        /// 寄存器里实际只有这次读的那几个字节：经栈原样读回同样宽的那几个字节，读到的就是同一个寄存器值。
        /// 不认这一路的话，同一次拷贝的第二路照常前递、第一路留成帧读，两路分属两个来源，整颗拷贝就认不出来。
        /// </summary>
        private int LoadedWidth(SemanticExpression value)
        {
            for (var depth = 0;
                 depth < 8
                 && value is SemanticExpression.Local local
                 && _assignmentCounts.GetValueOrDefault(local.Id) == 1
                 && _definitions.TryGetValue(local.Id, out var defined);
                 depth++)
            {
                value = defined;
            }

            return value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load ? Width(load) : 0;
        }

        private int NaturalWidth(SemanticExpression value) => value.Type switch
        {
            TypeConstraint.ManagedValue { Type: var type } => _lookup?.UnboxedInstanceSize(type, _method.Method.DeclaringType) ?? -1,
            // 128 位向量寄存器值（lane 拼起来的 q）经栈中转后读回，留给按 lane 认结构体的既有趟：整颗前递会改掉它们认的形状。
            TypeConstraint.Float { Width: > 64 } or TypeConstraint.Integer { Width: > 64 } => -1,
            _ when value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" or "arm64.dup" } => -1,
            TypeConstraint.Unknown => 0,
            var other => Analyst.ProposalVerifier.WidthOf(other)
        };

        /// <summary>浮点与非浮点之间是位重解释，不是同一颗值；有一边类型未知时按值本身。</summary>
        private static bool SameCategory(TypeConstraint source, TypeConstraint target) =>
            source is TypeConstraint.Unknown
            || target is TypeConstraint.Unknown
            || (source is TypeConstraint.Float) == (target is TypeConstraint.Float);

        private static SemanticExpression ConstantOf(ulong bits, int width, TypeConstraint type, EvidenceSet evidence) =>
            type switch
            {
                TypeConstraint.Float { Width: 32 } when width == 4 => new SemanticExpression.Constant(BitConverter.UInt32BitsToSingle((uint)bits), type, evidence),
                TypeConstraint.Float { Width: 64 } when width == 8 => new SemanticExpression.Constant(BitConverter.UInt64BitsToDouble(bits), type, evidence),
                TypeConstraint.Integer or TypeConstraint.Enum => new SemanticExpression.Constant((long)bits, type, evidence),
                _ => new SemanticExpression.Constant((long)bits, new TypeConstraint.Integer(width * 8, Signedness.Unknown, evidence), evidence)
            };

        private void Report(string action, SemanticExpression from, SemanticExpression to)
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[framecopy] {_method.Method.Name} {action} {SemanticDump.Expression(from)} → {SemanticDump.Expression(to)}");
            }
        }
    }
}
