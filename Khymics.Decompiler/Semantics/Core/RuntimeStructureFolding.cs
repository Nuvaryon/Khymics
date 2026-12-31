using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RuntimeStructureFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 运行时结构来源推断：沿定义链对每颗值做抽象解释，判断它指向哪个运行时结构——
/// 镜像里的数值地址、<c>il2cpp_defaults</c>、metadata usage 槽、<c>Il2CppClass*</c>（Klass）、
/// <c>Il2CppType*</c>、<c>MethodInfo*</c>、本方法的隐藏 <c>MethodInfo*</c>、类的 <c>static_fields</c>、
/// 类与方法的 <c>rgctx_data</c>。每一步只用三类不变量：ELF 重定位、global-metadata（usage 槽、RGCTX 表）、
/// 画像量出的结构布局（<c>Il2CppClass</c> / <c>MethodInfo</c> / <c>Il2CppDefaults</c> 的 <c>offsetof</c>）。
/// 不认读法的形状：同一个 klass 不管是经 GOT→il2cpp_defaults、usage 槽、RGCTX 还是 MethodInfo 链取到的，结论都一样。
///
/// 证明出来的值换成降层本来就会产出的标准写法，下游各趟（装箱、建数组、类型检查、单例……）照常工作：
/// klass / 类型句柄 → <c>metadata.type:T</c>，MethodInfo → <c>metadata.method:M</c>，
/// <c>static_fields(T) + 位移</c> 上的读写 → 静态字段 <c>T.f</c>。
/// </summary>
public static partial class RuntimeStructureFolding
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_RUNTIME") == "1";

    /// <summary>抽象值。</summary>
    private abstract record Value
    {
        /// <summary>
        /// 镜像里一个已知的数值地址。<paramref name="Relocated"/> 为真表示它来自重定位槽里装的目标、
        /// <paramref name="Origin"/> 是那个目标；在它上面再加位移得到的地址不再是 usage 槽
        /// （usage 槽是一格 8 字节的全局变量，没有代码会越过它去索引）。
        /// </summary>
        public sealed record Address(ulong At, ulong Origin = 0, bool Relocated = false) : Value;

        /// <summary>
        /// 一个运行时对象的指针：klass、类型句柄、MethodInfo。<paramref name="Shared"/> 为真：泛型方法里
        /// <c>MethodInfo-&gt;klass</c> 那样的类——运行时是某个实例化，静态只知道定义，不能写成那个定义的类型令牌；
        /// 顺着它读 static_fields / rgctx_data 照样可以推。<paramref name="InScope"/> 为真：取自本方法所在类或本方法自己的
        /// RGCTX——项里的开放形参就是本方法上下文的形参，反编译出的就是那个泛型定义，源码里它们在作用域内，照写。
        /// </summary>
        public sealed record Object(RuntimeObject Item, bool Shared = false, bool InScope = false) : Value;

        /// <summary>本方法的隐藏 <c>MethodInfo*</c>（<c>runtime.methodinfo</c>）。</summary>
        public sealed record CurrentMethod : Value;

        /// <summary><c>klass-&gt;static_fields</c>。</summary>
        public sealed record StaticFields(TypeKey Owner) : Value;

        /// <summary><c>klass-&gt;rgctx_data</c>。</summary>
        public sealed record ClassRgctx(TypeKey Owner) : Value;

        /// <summary><c>method-&gt;rgctx_data</c>。</summary>
        public sealed record MethodRgctx(MethodKey Owner) : Value;

        /// <summary>结构指针加常数位移。</summary>
        public sealed record Interior(Value Base, long Offset) : Value;

        /// <summary>
        /// 一个托管对象，静态类型来自 metadata 的声明（形参、实例字段、已解析调用的返回）。运行时可能是它的子类。
        /// </summary>
        public sealed record Instance(TypeKey Type, bool Exact = false) : Value;

        /// <summary>
        /// 那个对象的 <c>klass</c>（<c>Il2CppObject</c> 开头那一格）。只知道下界 <paramref name="Lower"/>：
        /// 不能写成类型令牌；vtable 槽按 metadata 的槽号仍解析得出是哪一族虚方法。
        /// </summary>
        public sealed record InstanceKlass(TypeKey Lower, bool Exact = false) : Value;

        /// <summary>
        /// extern 方法（icall）的本机函数指针：<c>il2cpp_codegen_resolve_icall("…")</c> 的结果，或缓存它的那一格里读出来的值
        /// （见 <see cref="Analysis.CollectInternalCallSlots"/>）。按它间接调用就是调那个方法。
        /// </summary>
        public sealed record InternalCall(DispatchMethodInfo Method) : Value
        {
            public bool Equals(InternalCall? other) => other is not null && other.Method.Method == Method.Method;

            public override int GetHashCode() => Method.Method.GetHashCode();
        }
    }

    /// <summary>
    /// 一颗值是不是规范写法（<c>metadata.type:T</c> 值形）的 klass，且 T 正是 <c>Il2CppDefaults</c> 里某一格指向的类。
    /// 原先按「<c>load(defaults, 位移)</c>」认 defaults 类的各趟用它接受规范写法。
    /// 按命名空间 + 名字比：程序集名在 metadata 与画像之间写法不一（mscorlib.dll / System.Private.CoreLib）。
    /// </summary>
    public static bool IsDefaultsClassToken(SemanticExpression expression, IStaticFieldLookup lookup, out TypeKey type)
    {
        type = default;
        if (expression is not SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false } intrinsic
            || !intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Type is not TypeConstraint.ManagedReference { Type: { } candidate })
        {
            return false;
        }

        // Il2CppDefaults 在 2020–6000 都不到 1 KiB，位移只问画像。
        var pointerSize = (lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr
            ? abiPtr
            : (lookup as IStaticFieldLookup)?.PointerSize is > 0 and var staticPtr
                ? (int)staticPtr
                : 8;
        for (long offset = 0; offset < 1024; offset += pointerSize)
        {
            if (lookup.DefaultsClassAt(offset) is { } slot
                && slot.Name == candidate.Name
                && slot.Namespace == candidate.Namespace)
            {
                type = slot;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// icall 本机函数指针的规范写法：<c>runtime.icall:类型::方法(名字串的地址)</c>。缓存格的读换成它之后，判空 / 解析 / 写回都随之不在了，
    /// 后面再跑这一趟时（这次没绑上实参的、尾巴被并成一次 <c>br</c> 后来才拆回各臂的）仍认得出按它间接调用的是哪个方法。
    /// </summary>
    internal const string InternalCallPrefix = "runtime.icall:";

    /// <summary>IL2CPP_TRACE_ICALL=1：间接调用没换成 extern 方法调用时打出目标求值和绑实参的结果。</summary>
    private static readonly bool TraceInternalCalls = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ICALL") == "1";

    /// <summary>方法里还有没认回调用的 icall 本机函数指针。</summary>
    public static bool HasInternalCallPointers(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith(InternalCallPrefix, StringComparison.Ordinal));

    internal static bool AnalysisOpenParametersInScope(TypeKey type, MethodKey method) =>
        Analysis.AreOpenTypeParametersInMethodScope(type, method);

    public static RuntimeStructureFoldingResult Apply(
        SemanticMethod method,
        IRuntimeStructureFacts? facts,
        IStaticFieldLookup? statics,
        IVirtualDispatchResolver? dispatch = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (facts?.RuntimeLayout is null)
        {
            return new RuntimeStructureFoldingResult(method, 0);
        }

        var folded = 0;
        var solveResult = JointSolver.UnifiedJointSolver.SolveRewrite(
            method,
            current =>
            {
                var step = ApplyStep(current, facts, statics, dispatch);
                folded += step.Folded;
                return step.Method;
            },
            sharedWorklist: null,
            cancellationToken: DecompilerCancellation.Current,
            maxRounds: JointSolver.UnifiedJointSolver.DefaultMaxRounds);
        if (solveResult.Termination != JointSolver.JointSolveTermination.FixedPoint)
        {
            solveResult.Method.Diagnostics.Warn(
                solveResult.Termination == JointSolver.JointSolveTermination.ExpressionDepthLimit ? "PHASE_DEPTH_STOP" : solveResult.DiagnosticCode,
                $"{nameof(RuntimeStructureFolding)} 第 {solveResult.Rounds} 轮未收敛，原因 {solveResult.Termination}。");
        }

        return new RuntimeStructureFoldingResult(solveResult.Method, folded);
    }

    // 删除冷路径可能消除汇合点的冲突定义。由工作队列重算依赖这些定义的运行时来源。
    internal static RuntimeStructureFoldingResult ApplyStep(
        SemanticMethod method,
        IRuntimeStructureFacts facts,
        IStaticFieldLookup? statics,
        IVirtualDispatchResolver? dispatch)
    {
        var analysis = new Analysis(method, facts, statics, dispatch);
        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                analysis.At(block, index);
                if (analysis.IsOnceFlagStore(statement) || analysis.IsInternalCallSlotStore(statement))
                {
                    changed = true;
                    continue;
                }

                if (analysis.RewritePair(statement) is { } lanes)
                {
                    changed = true;
                    statements.AddRange(lanes);
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch guard &&
                    analysis.TryInstanceInitialization(guard, out var initialization, out var continuation))
                {
                    changed = true;
                    statements.Add(initialization);
                    statements.Add(new SemanticStatement.Branch(continuation, guard.Evidence));
                    continue;
                }

                var next = analysis.Rewrite(statement);
                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                }

                statements.Add(next);
            }

            if (changed)
            {
                blocks[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return analysis.Folded == 0 || blocks.Count == 0
            ? new RuntimeStructureFoldingResult(method, 0)
            : new RuntimeStructureFoldingResult(SemanticReachability.KeepReachable(method, blocks), analysis.Folded);
    }

    private sealed partial class Analysis
    {
        private readonly SemanticMethod _method;
        private readonly IRuntimeStructureFacts _facts;
        private readonly IStaticFieldLookup? _statics;
        private readonly IVirtualDispatchResolver? _dispatch;
        private readonly Profiles.Il2CppRuntimeLayout _layout;
        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, List<SemanticExpression>> _assignments = [];
        private readonly Dictionary<int, Value?> _locals = [];
        private readonly HashSet<int> _visiting = [];

        /// <summary>这一次求值里被当成「不带来新值」跳过的、还在求值中的局部（见 <see cref="EvaluateLocal"/>）：没清空之前结论不进缓存。</summary>
        private HashSet<int> _open = [];

        /// <summary>
        /// 环还没合上时算出来的结论，只在它依赖的那几颗局部（Open）都还在求值中的这段时间里有效：同一段里再问到直接用（不然抄来抄去的 φ 成菱形时
        /// 每问一次重算一遍，层数一多就是指数）；其中哪一颗一有定论就作废，最外面那颗定了整张表清空。
        /// </summary>
        private readonly Dictionary<int, (Value? Value, bool Pending, HashSet<int> Open)> _provisional = [];
        private readonly Dictionary<int, SemanticBlock> _blocks;
        private readonly Dictionary<int, int> _reads = [];
        private readonly HashSet<ulong> _onceFlags = [];

        public Analysis(SemanticMethod method, IRuntimeStructureFacts facts, IStaticFieldLookup? statics, IVirtualDispatchResolver? dispatch)
        {
            _method = method;
            _facts = facts;
            _statics = statics;
            _dispatch = dispatch;
            _layout = facts.RuntimeLayout!;
            _definitions = SemanticDefinitions.Collect(method);
            _blocks = method.Blocks.ToDictionary(block => block.Id);
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                var walked = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } own
                    ? SemanticExpressionWalk.All(own.Value)
                    : SemanticExpressionWalk.All(statement);
                foreach (var read in walked.OfType<SemanticExpression.Local>())
                {
                    _reads[read.Id] = _reads.GetValueOrDefault(read.Id) + 1;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    if (!_assignments.TryGetValue(local.Id, out var values))
                    {
                        values = [];
                        _assignments[local.Id] = values;
                    }

                    values.Add(value);
                }
            }

            CollectOnceFlags();
            CollectInternalCallSlots();
        }

        /// <summary>缓存 icall 函数指针的那几格（镜像里的常量地址）各是哪个方法的，连同那个方法的 icall 名字串的地址。</summary>
        private readonly Dictionary<ulong, (DispatchMethodInfo Method, ulong Name)> _internalCallSlots = [];

        /// <summary>
        /// il2cpp 给每个 extern 方法生成的包装体（内联进调用方的副本同样）：
        /// <c>static ftn f; if (!f) f = il2cpp_codegen_resolve_icall("类型::方法(形参)"); f(实参…)</c>。
        /// 镜像里常量地址上的一格指针、本方法往里写的都是「拿同一个方法的 icall 名字解析出来的结果」：这一格就是那个方法的本机函数指针的缓存。
        /// C# 的静态字段不在常量地址上（同 <see cref="CollectOnceFlags"/>），所以它只能是运行期簿记：源码层它恒已解析，
        /// 判空、解析、写回都不存在，按它间接调用就是调那个 extern 方法。
        /// 认的是数据流（解析的结果写进这一格）和名字串对回 metadata 的唯一一个方法（<see cref="InternalCallNames"/>），不认解析函数的地址。
        /// </summary>
        private void CollectInternalCallSlots()
        {
            var found = new Dictionary<ulong, (DispatchMethodInfo Method, ulong Name)>();
            var others = new HashSet<ulong>();
            Dictionary<int, List<int>>? predecessors = null;
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                        || store.Arguments.Length < 2
                        || Pointer(store.Arguments.Skip(1)) is not Value.Address { Relocated: false, At: var at })
                    {
                        continue;
                    }

                    // 写进去的那颗局部常常是好几条路汇在一起的（clang 把签名相同的几个 icall 的尾巴并成一次 `br`，目标是 φ）：
                    // 看这一句上到达它的那一次赋值——解析完紧接着写回，路上只有这一个定义。
                    var stored = store.Arguments[0] is SemanticExpression.Local { Id: var carried }
                        ? ReachingAssignment(block, index, carried, predecessors ??= SemanticFlow.Predecessors(_method)) ?? store.Arguments[0]
                        : store.Arguments[0];
                    var names = new HashSet<ulong>();
                    if ((store.AccessWidth == 0 || store.AccessWidth == _layout.PointerSize)
                        && _facts.UsageSlot(at) is null
                        && ResolvedInto(stored, at, names, [], 0)
                        && names.Count == 1
                        && _facts.InternalCallNamedAt(names.First()) is { } resolved
                        && (!found.TryGetValue(at, out var known) || known.Method.Method == resolved.Method))
                    {
                        found[at] = (resolved, names.First());
                    }
                    else
                    {
                        others.Add(at);
                    }
                }
            }

            foreach (var (at, slot) in found)
            {
                if (!others.Contains(at))
                {
                    _internalCallSlots[at] = slot;
                }
            }

            if (_internalCallSlots.Count > 0)
            {
                // 这几格的读现在有值了：之前按「不认识」记下的结论作废。
                _locals.Clear();
            }
        }

        /// <summary>
        /// <paramref name="block"/> 第 <paramref name="index"/> 句上到达 <paramref name="local"/> 的定义：先同块往回找最近的一次，
        /// 没有则沿 CFG 前驱回溯全部可达前驱，仅当所有可达前驱均存在到达定义且结构相等时返回。
        /// </summary>
        private SemanticExpression? ReachingAssignment(SemanticBlock block, int index, int local, Dictionary<int, List<int>> predecessors)
        {
            for (var at = index - 1; at >= 0; at--)
            {
                if (block.Statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value } && assigned == local)
                {
                    return value;
                }
            }

            if (!predecessors.TryGetValue(block.Id, out var initial) || initial.Count == 0)
            {
                return null;
            }

            SemanticExpression? agreed = null;
            var visited = new HashSet<int>();
            var stack = new Stack<int>(initial.Distinct());
            while (stack.Count > 0)
            {
                var currentId = stack.Pop();
                if (!visited.Add(currentId))
                {
                    continue;
                }

                if (!_blocks.TryGetValue(currentId, out var current))
                {
                    return null;
                }

                SemanticExpression? foundInBlock = null;
                for (var at = current.Statements.Length - 1; at >= 0; at--)
                {
                    if (current.Statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value } && assigned == local)
                    {
                        foundInBlock = value;
                        break;
                    }
                }

                if (foundInBlock is not null)
                {
                    if (agreed is null)
                    {
                        agreed = foundInBlock;
                    }
                    else if (!SemanticDefinitions.StructurallyEqual(agreed, foundInBlock))
                    {
                        return null;
                    }

                    continue;
                }

                if (!predecessors.TryGetValue(currentId, out var before) || before.Count == 0)
                {
                    return null;
                }

                foreach (var pred in before.Distinct())
                {
                    if (pred == block.Id)
                    {
                        return null;
                    }

                    stack.Push(pred);
                }
            }

            return agreed;
        }

        /// <summary>
        /// 写进 <paramref name="slot"/> 的这颗值，每一路来源要么是拿某个 icall 名字解析出来的结果（名字串的地址记进 <paramref name="names"/>），
        /// 要么就是这一格自己读出来的（判空那一路汇进同一个 φ：<c>f = slot; if (!f) f = resolve(…); slot = f</c>，不带来别的值）。有别的来源就不是。
        /// </summary>
        private bool ResolvedInto(SemanticExpression value, ulong slot, HashSet<ulong> names, HashSet<int> visited, int depth)
        {
            if (depth > 16)
            {
                return false;
            }

            switch (value)
            {
                case SemanticExpression.Local local:
                    if (!visited.Add(local.Id))
                    {
                        return true;
                    }

                    if (_definitions.TryGetValue(local.Id, out var defined))
                    {
                        return ResolvedInto(defined, slot, names, visited, depth + 1);
                    }

                    return _assignments.TryGetValue(local.Id, out var sources)
                        && sources.Count > 0
                        && sources.All(source => ResolvedInto(source, slot, names, visited, depth + 1));
                case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var named, ..] }
                    when Evaluate(named) is Value.Address { Relocated: false, At: var text } && _facts.InternalCallNamedAt(text) is not null:
                    names.Add(text);
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load when load.Arguments.Length >= 1:
                    return Pointer(load.Arguments) is Value.Address { Relocated: false, At: var read } && read == slot;
                default:
                    return false;
            }
        }

        /// <summary>icall 指针缓存的写回：源码里没有这句。</summary>
        public bool IsInternalCallSlotStore(SemanticStatement statement)
        {
            if (_internalCallSlots.Count == 0
                || statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                || store.Arguments.Length < 2
                || Pointer(store.Arguments.Skip(1)) is not Value.Address { Relocated: false, At: var at }
                || !_internalCallSlots.ContainsKey(at))
            {
                return false;
            }

            Folded++;
            return true;
        }

        private bool IsInternalCallSlot(SemanticExpression.RuntimeIntrinsic load) =>
            InternalCallSlot(load) is not null;

        private (DispatchMethodInfo Method, ulong Name)? InternalCallSlot(SemanticExpression.RuntimeIntrinsic load) =>
            _internalCallSlots.Count > 0
            && (load.AccessWidth == 0 || load.AccessWidth == _layout.PointerSize)
            && Pointer(load.Arguments) is Value.Address { Relocated: false, At: var at }
            && _internalCallSlots.TryGetValue(at, out var slot)
                ? slot
                : null;

        private SemanticBlock? _siteBlock;
        private int _siteIndex;

        /// <summary>接下来改写的是 <paramref name="block"/> 的第 <paramref name="index"/> 句（按到达定义求值时用）。</summary>
        public void At(SemanticBlock block, int index)
        {
            _siteBlock = block;
            _siteIndex = index;
        }

        /// <summary>
        /// 多处赋值的局部按这一处的到达定义求值：沿语句前驱的单链往上找最近那次赋值（汇合处停下，不猜）。clang 把几个内联 extern 设值器的尾巴
        /// 并成同一次 <c>blr x8</c>（IMGUI <c>Event.KeyboardEvent</c> 里 set_keyCode / set_modifiers 各从自己的前驱流进来），按前驱复制回各臂之后
        /// 指针还是那一个变量：按全部赋值看各处是不同的 icall，说不清；按这一处看只有一个。
        /// </summary>
        private Value? ReachingValue(SemanticExpression pointer) =>
            pointer is SemanticExpression.Local
            && _siteBlock is { } block
            && SemanticDefinitions.Reaching(pointer, _method, block, _siteIndex) is var reached
            && reached is not SemanticExpression.Local
                ? Evaluate(reached)
                : null;

        private static SemanticExpression InternalCallPointer(DispatchMethodInfo method, ulong name, EvidenceSet evidence) =>
            new SemanticExpression.RuntimeIntrinsic(
                InternalCallPrefix + method.Method.DeclaringType.FullName + "::" + method.Name,
                [new SemanticExpression.Constant(name, new TypeConstraint.Integer(64, Signedness.Unsigned, evidence), evidence)],
                new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
                evidence);

        /// <summary>
        /// 按 icall 的函数指针间接调用：就是调那个 extern 方法。实参按 AAPCS64 从寄存器标注上取（本机函数的签名是 this + 各形参，
        /// 没有托管方法末尾那颗隐藏的 MethodInfo*）；取不全就不动。
        /// </summary>
        private SemanticExpression? InternalCallInvocation(SemanticExpression.RuntimeIntrinsic call)
        {
            if (call.Name != "call.indirect"
                || call.Arguments.Length < 1
                || (Evaluate(call.Arguments[^1]) ?? ReachingValue(call.Arguments[^1])) is not Value.InternalCall { Method: var info }
                || VirtualDispatchFolding.BindNativeCall(
                    call,
                    info,
                    _facts as IAbiLayoutClassifier,
                    _facts as IInstanceFieldLookup,
                    emitStackPlaceholders: true,
                    isTailCall: call.IsTailCall) is not var (receiver, arguments))
            {
                if (TraceInternalCalls && call.Name == "call.indirect" && call.Arguments.Length >= 1)
                {
                    var target = Evaluate(call.Arguments[^1]) ?? ReachingValue(call.Arguments[^1]);
                    Console.Error.WriteLine(
                        $"[icall] {_method.Method} 没换：目标={target?.GetType().Name ?? "说不清"} 实参={call.Arguments.Length}"
                        + (target is Value.InternalCall { Method: var method } ? $" {method.Name} 绑实参失败（寄存器 {string.Join(",", call.ArgumentRegisters.IsDefault ? [] : call.ArgumentRegisters)}）" : "")
                        + $" :: {SemanticDump.Expression(call.Arguments[^1])}");
                    if (call.Arguments[^1] is SemanticExpression.Local pointer)
                    {
                        var defined = _definitions.TryGetValue(pointer.Id, out var single) ? [single] : _assignments.GetValueOrDefault(pointer.Id) ?? [];
                        foreach (var source in defined)
                        {
                            Console.Error.WriteLine($"[icall]   赋值 {SemanticDump.Expression(source)} → {Evaluate(source)?.ToString() ?? "说不清"}");
                        }
                    }
                }

                return null;
            }

            var mapped = MapAll(arguments);
            return new SemanticExpression.Call(
                info.Method,
                info.Name,
                receiver is null ? null : Map(receiver),
                mapped,
                CallDispatch.Direct,
                info.ReturnType ?? call.Type,
                call.Evidence,
                info.ParameterTypes,
                StructureReturn: IndirectResultAbi.Admit(info.ReturnType, call.StructureReturn, _facts as IAbiLayoutClassifier));
        }

        /// <summary>
        /// 镜像里常量地址上的一字节、本方法只往里写常数 1：codegen 的一次性旗标
        /// （<c>static bool s_Il2CppMethodInitialized; if (!s) { il2cpp_codegen_initialize_runtime_metadata(…); s = true; }</c>，
        /// 内联进来的被调方各带一个）。C# 的静态字段都在 <c>klass-&gt;static_fields</c> 的堆块里，不在常量地址上，
        /// 所以这样的字节只能是运行期簿记：源码层它恒为 1，置位那句不存在。
        /// 写进去的 1 常常不是立即数：循环里的守卫，clang 把 <c>mov w28, #1</c> 和页地址一起提到循环外，置位成了 <c>strb w28, [x25, #off]</c>
        /// （UniTask WhenAllPromise 构造函数里内联进循环的被调方）——值和地址一样按解出来的常量看。
        /// </summary>
        private void CollectOnceFlags()
        {
            var others = new HashSet<ulong>();
            foreach (var store in _method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
            {
                if (store.Name != "store.unknown"
                    || store.Arguments.Length < 2
                    || Pointer(store.Arguments.Skip(1)) is not Value.Address { Relocated: false, At: var at })
                {
                    continue;
                }

                if (store.AccessWidth == 1
                    && (SemanticConstants.TryInt64(store.Arguments[0], out var written)
                        ? written == 1
                        : Evaluate(store.Arguments[0]) is Value.Address { At: 1, Origin: 0, Relocated: false })
                    && _facts.UsageSlot(at) is null)
                {
                    _onceFlags.Add(at);
                }
                else
                {
                    others.Add(at);
                }
            }

            _onceFlags.ExceptWith(others);
        }

        /// <summary>一次性旗标的置位：源码里没有这句。</summary>
        public bool IsOnceFlagStore(SemanticStatement statement)
        {
            if (_onceFlags.Count == 0
                || statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: 1 } store
                || store.Arguments.Length < 2
                || Pointer(store.Arguments.Skip(1)) is not Value.Address { Relocated: false, At: var at }
                || !_onceFlags.Contains(at))
            {
                return false;
            }

            Folded++;
            return true;
        }

        public int Folded { get; private set; }

        /// <summary>这一轮按已完成那侧收掉的类初始化守卫（含两侧等价的前置测试）。</summary>
        public int ClassGuards { get; private set; }

        /// <summary><c>stp x0, x8, [static_fields(T), #k]</c>：两条 lane 各写一个静态字段（<c>T.a = v; T.b = 1.0;</c>）。</summary>
        public IReadOnlyList<SemanticStatement>? RewritePair(SemanticStatement statement)
        {
            if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.compound", AccessWidth: > 0 and var width, Arguments: [var low, var high, var address, .. var rest] } store
                || rest.Length > 1
                || width % 2 != 0
                || Pointer([address, .. rest]) is not { } target
                || StaticField(target, width / 2, store.Evidence) is not { } first
                || StaticField(Offset(target, width / 2), width / 2, store.Evidence) is not { } second)
            {
                return null;
            }

            Folded++;
            Report("写", first);
            Report("写", second);
            return
            [
                new SemanticStatement.Assign(first, Bits(Map(low), first.Type), store.Evidence),
                new SemanticStatement.Assign(second, Bits(Map(high), second.Type), store.Evidence)
            ];
        }

        // 通用寄存器里的浮点/布尔/引用字面量是它的位模式（`mov x8, #0x3ff0000000000000`）。
        private static SemanticExpression Bits(SemanticExpression value, TypeConstraint slot) =>
            SemanticConstants.TryInt64(value, out var bits)
                ? slot switch
                {
                    TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(bits), slot, value.Evidence),
                    TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), slot, value.Evidence),
                    TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(bits != 0, slot, value.Evidence),
                    TypeConstraint.ManagedReference when bits == 0 => new SemanticExpression.Constant(null, slot, value.Evidence),
                    _ => value
                }
                : value;

        public SemanticStatement Rewrite(SemanticStatement statement)
        {
            // 类初始化守卫：codegen 只在 `if (!klass->cctor_finished_or_no_cctor) il2cpp_codegen_runtime_class_init(klass)`
            // （2020：`klass->has_cctor && !klass->cctor_finished`）读这一格。C# 里静态构造的触发是隐式的，
            // 源码层这一格恒为「已完成」：按那一侧走，冷路径随之不可达。
            if (statement is SemanticStatement.ConditionalBranch guard
                && (KnownSide(guard) ?? EquivalentSide(guard)) is { } readySide)
            {
                Folded++;
                ClassGuards++;
                if (Trace)
                {
                    Console.Error.WriteLine($"[runtime] {_method.Method.DeclaringType.Name}::{_method.Method.Name} 类初始化守卫 → B{readySide}");
                }

                return new SemanticStatement.Branch(readySide, guard.Evidence);
            }

            // 静态字段上的写：store(v, static_fields(T) + k) 就是 T.f = v。
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                && store.Arguments.Length >= 2
                && Pointer(store.Arguments.Skip(1)) is { } target
                && StaticField(target, store.AccessWidth, store.Evidence) is { } field)
            {
                Folded++;
                Report("写", field);
                return new SemanticStatement.Assign(field, Bits(Map(store.Arguments[0]), field.Type), store.Evidence);
            }

            return statement switch
            {
                SemanticStatement.Assign assign => Changed(assign.Target, assign.Value) is var (target2, value2) && (!ReferenceEquals(target2, assign.Target) || !ReferenceEquals(value2, assign.Value))
                    ? assign with { Target = target2, Value = value2 }
                    : statement,
                SemanticStatement.Expression expression => Map(expression.Value) is var mapped && !ReferenceEquals(mapped, expression.Value)
                    ? expression with { Value = mapped }
                    : statement,
                SemanticStatement.Return { Value: { } returned } ret => Map(returned) is var mappedReturn && !ReferenceEquals(mappedReturn, returned)
                    ? ret with { Value = mappedReturn }
                    : statement,
                SemanticStatement.Throw thrown => Map(thrown.Value) is var mappedThrow && !ReferenceEquals(mappedThrow, thrown.Value)
                    ? thrown with { Value = mappedThrow }
                    : statement,
                SemanticStatement.ConditionalBranch branch => Map(branch.Condition) is var condition && !ReferenceEquals(condition, branch.Condition)
                    ? branch with { Condition = condition }
                    : statement,
                SemanticStatement.StoreIntrinsic intrinsicStore => MapAll(intrinsicStore.Arguments) is var arguments && arguments != intrinsicStore.Arguments
                    ? intrinsicStore with { Arguments = arguments }
                    : statement,
                _ => statement
            };
        }

        private (SemanticExpression Target, SemanticExpression Value) Changed(SemanticExpression target, SemanticExpression value) =>
            (target is SemanticExpression.Local ? target : Map(target), Map(value));

        /// <summary>自外向内：一个读一旦能整颗换掉，就不再进它的实参。</summary>
        private SemanticExpression Map(SemanticExpression expression)
        {
            // typeof(T) 在 C# 编译后是 ldtoken T + Type.GetTypeFromHandle(handle)；il2cpp 把句柄写成
            // Il2CppType*（Type 槽 / RGCTX TYPE 项）或 &klass->byval_arg。实参证明是 T 的句柄，整颗就是 typeof(T)。
            // 只把句柄实参写成类型令牌，GetTypeFromHandle 调用本身留着：IR 里 metadata.type:T 也是 klass 指针的写法，
            // 直接换成它会让下游把这个 System.Type 对象当成 klass（数组元素类型检查就认错了实参）。
            if (expression is SemanticExpression.Call { Method: { Name: "GetTypeFromHandle" } getType, Arguments: [var handle] } typeCall
                && getType.DeclaringType.Name == "Type"
                && getType.DeclaringType.Namespace == "System"
                && handle is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: 0 } and not SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true }
                && Handle(handle) is { } handled)
            {
                Folded++;
                var token = new SemanticExpression.RuntimeIntrinsic(
                    "metadata.type:" + handled,
                    [],
                    handle.Type,
                    handle.Evidence);
                Report("typeof", token);
                return typeCall with { Arguments = [token] };
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                && load.Arguments.Length >= 1
                && Canonical(load) is { } replacement)
            {
                Folded++;
                Report("读", replacement);
                return replacement;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false, Arguments.Length: >= 1 } metadataIntrinsic
                && (metadataIntrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
                    || metadataIntrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    || metadataIntrinsic.Name.StartsWith("metadata.field_offset:", StringComparison.Ordinal))
                && JointSolver.BoxingFacts.HasPureSlotOperands(metadataIntrinsic, allowRegisterPage: true)
                && metadataIntrinsic.Arguments.All(ConditionEvaluation.CanDiscard)
                && Evaluate(metadataIntrinsic) is Value.Object { Item: var metaItem, Shared: false } metaObj
                && (metaObj.InScope && !HasBareDefinition(metaItem) || !IsOpenTypeParameter(metaItem))
                && Usage(metaItem, metadataIntrinsic.Evidence) is { } canonicalMetadata)
            {
                Folded++;
                Report("读", canonicalMetadata);
                return canonicalMetadata;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } indirect
                && InternalCallInvocation(indirect) is { } invocation)
            {
                Folded++;
                Report("icall", invocation);
                return invocation;
            }

            return expression switch
            {
                SemanticExpression.Field { Receiver: { } receiver } field when Map(receiver) is var next && !ReferenceEquals(next, receiver) =>
                    field with { Receiver = next },
                SemanticExpression.Binary binary when Map(binary.Left) is var left && Map(binary.Right) is var right
                                                      && (!ReferenceEquals(left, binary.Left) || !ReferenceEquals(right, binary.Right)) =>
                    binary with { Left = left, Right = right },
                SemanticExpression.Unary unary when Map(unary.Operand) is var operand && !ReferenceEquals(operand, unary.Operand) =>
                    unary with { Operand = operand },
                SemanticExpression.Call call when (call.Receiver is null ? null : Map(call.Receiver)) is var receiver2
                                                  && MapAll(call.Arguments) is var callArguments
                                                  && (!ReferenceEquals(receiver2, call.Receiver) || callArguments != call.Arguments) =>
                    call with { Receiver = receiver2, Arguments = callArguments },
                SemanticExpression.RuntimeIntrinsic intrinsic when MapAll(intrinsic.Arguments) is var intrinsicArguments
                                                                   && intrinsicArguments != intrinsic.Arguments =>
                    intrinsic with { Arguments = intrinsicArguments },
                SemanticExpression.ArrayElement element when Map(element.Array) is var array && Map(element.Index) is var index
                                                             && (element.Second is { } trailing ? Map(trailing) : null) is var second
                                                             && (!ReferenceEquals(array, element.Array) || !ReferenceEquals(index, element.Index) || !ReferenceEquals(second, element.Second)) =>
                    element with { Array = array, Index = index, Second = second },
                SemanticExpression.NewObject created when MapAll(created.Arguments) is var createdArguments && createdArguments != created.Arguments =>
                    created with { Arguments = createdArguments },
                _ => expression
            };
        }

        private ImmutableArray<SemanticExpression> MapAll(ImmutableArray<SemanticExpression> items)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            var mapped = items.Select(Map).ToImmutableArray();
            return mapped.Zip(items).All(pair => ReferenceEquals(pair.First, pair.Second)) ? items : mapped;
        }

        /// <summary>一次读若能证明读出的是运行时对象或静态字段，给出标准写法。</summary>
        private SemanticExpression? Canonical(SemanticExpression.RuntimeIntrinsic load)
        {
            if (Pointer(load.Arguments) is not { } pointer)
            {
                return null;
            }

            if (IsOnceFlag(load))
            {
                return new SemanticExpression.Constant(1L, load.Type, load.Evidence);
            }

            if (InternalCallSlot(load) is var (native, named))
            {
                return InternalCallPointer(native, named, load.Evidence);
            }

            if (StaticField(pointer, load.AccessWidth, load.Evidence) is { } field)
            {
                return field;
            }

            if (_layout.StackSlotSize is { } stackSlotSize
                && load.AccessWidth is 0 or 4
                && Split(pointer) is (Value.Object { Item: { Kind: RuntimeObjectKind.Klass, Binding.Type: { } slotType } } slotHolder, var slotOff)
                && slotOff == stackSlotSize
                && !HasBareDefinition(slotHolder.Item)
                && (slotHolder.InScope
                    || !IsOpenTypeParameter(slotHolder.Item)
                    || AreOpenTypeParametersInMethodScope(slotType, _method.Method))
                && Usage(slotHolder.Item, load.Evidence) is { } sizeofTypeToken)
            {
                return new SemanticExpression.RuntimeIntrinsic(
                    "sizeof",
                    [sizeofTypeToken],
                    new TypeConstraint.Integer(32, Signedness.Unsigned, load.Evidence),
                    load.Evidence);
            }

            // 读出的是开放的类型参数 T（共享泛型代码里 RGCTX 给的那一格）：运行时随实例化而变，不写成类型令牌——
            // 除非取自本方法自己的上下文（InScope），那时 T 就是源码里的 T。InScope 放行的只是类型形参：没给实参的
            // 泛型定义（`ICollection`1`，膨胀没成）不是作用域里的什么，写成令牌就成了另一个类型（Dreamteck Shuffle<T> 的
            // ICollection<T>.Count 因此走偏，洗牌循环被拆坏）。
            return Load(pointer, load.AccessWidth) is Value.Object { Item: var item, Shared: false } loaded
                   && (loaded.InScope && !HasBareDefinition(item) || !IsOpenTypeParameter(item))
                ? Usage(item, load.Evidence)
                : null;
        }

        /// <summary>降层对 usage 槽的值形的写法（<c>SemanticLoweringSession.UsageExpression</c>），实参留空。</summary>
        private SemanticExpression? Usage(RuntimeObject item, EvidenceSet evidence)
        {
            var binding = item.Binding;
            var name = "metadata." + binding.Kind.ToString().ToLowerInvariant()
                + (string.IsNullOrWhiteSpace(binding.DisplayName) ? "" : ":" + binding.DisplayName);
            switch (item.Kind)
            {
                case RuntimeObjectKind.Klass or RuntimeObjectKind.TypeHandle when binding.Type is { } type:
                    return new SemanticExpression.RuntimeIntrinsic(name, [], new TypeConstraint.ManagedReference(type, evidence), evidence)
                    {
                        UsageType = type
                    };
                case RuntimeObjectKind.Method when binding.Method is { } method:
                    // MethodInfo*：实例在 UsageMethod 上（不把方法实参写进类型格，见 SharedGenericUseFolding.UsageInstantiationArgument）。
                    return new SemanticExpression.RuntimeIntrinsic(name, [], new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence), evidence)
                    {
                        UsageMethod = method
                    };
                case RuntimeObjectKind.Field when binding.Field is { } field:
                    // Unity 6000.6 (v108) Il2CppRGCTXDataType.FieldOffset：槽里直接存放字段字节偏移，消费方通过 UsageField 精确绑定字段。
                    return new SemanticExpression.RuntimeIntrinsic(
                        "metadata.field_offset:" + field,
                        [],
                        new TypeConstraint.Integer((int)_layout.PointerSize * 8, Signedness.Unsigned, evidence),
                        evidence)
                    {
                        UsageField = field
                    };
                default:
                    return null;
            }
        }

        /// <summary><c>static_fields(T) + k</c> 上恰好一个静态字段、宽度不冲突时，写成 <c>T.f</c>。</summary>
        private SemanticExpression.Field? StaticField(Value pointer, int width, EvidenceSet evidence)
        {
            var (basis, offset) = Split(pointer);
            if (basis is not Value.StaticFields { Owner: var owner }
                || _facts.StaticFieldAt(owner, offset, _method.Method.DeclaringType) is not { } binding)
            {
                return null;
            }

            var field = new SemanticExpression.Field(binding.Key, null, true, binding.Type, evidence);
            if (width <= 0)
            {
                return binding.Type is TypeConstraint.ManagedValue ? null : field;
            }

            // 宽度必须和字段对得上；结构体字段整颗读要等于结构体大小，读一部分就往里钻到宽度一致的子字段（Vector3.zero.x）。
            return Narrow(field, width, evidence);
        }

        private SemanticExpression.Field? Narrow(SemanticExpression.Field field, int width, EvidenceSet evidence)
        {
            var current = field;
            for (var depth = 0; depth < 6; depth++)
            {
                var storage = Storage(current.Type);
                if (storage == width)
                {
                    return current;
                }

                if (current.Type is not TypeConstraint.ManagedValue { Type: var inner }
                    || storage is not (> 0 and var whole)
                    || width > whole
                    || _statics is not IInstanceFieldLookup lookup
                    || lookup.FindInstanceField(inner, 0, _method.Method.DeclaringType) is not { } first)
                {
                    return null;
                }

                current = new SemanticExpression.Field(first.Key, current, false, first.Type, evidence);
            }

            return null;
        }

        private int Storage(TypeConstraint type) => type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, (integer.Width + 7) / 8),
            TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 } enumeration => Math.Max(1, (enumeration.Underlying.Width + 7) / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => (int)_layout.PointerSize,
            TypeConstraint.ManagedValue { Type: var value } when _statics is IInstanceFieldLookup lookup =>
                lookup.UnboxedInstanceSize(value, _method.Method.DeclaringType) ?? 0,
            _ => 0
        };

        /// <summary>
        /// 条件只用到已知值时，按 ISA 语义求出走哪一侧。已知值是 C# 层恒为 1 的运行期簿记：klass 的
        /// <c>cctor_finished(_or_no_cctor)</c>（运行时完成后写 1，没有 .cctor 的类一开始就是 1）、一次性旗标字节。
        /// 认 <c>cbz/cbnz</c>（==/!= 0）、<c>tbz/tbnz</c>、<c>cmp/tst</c> 之后的 <c>b.eq/b.ne</c>。
        /// </summary>
        private int? KnownSide(SemanticStatement.ConditionalBranch branch) =>
            EvaluateCondition(branch.Condition, 0) is { } taken
                ? taken ? branch.TrueBlock : branch.FalseBlock
                : null;

        private bool? EvaluateCondition(SemanticExpression condition, int depth)
        {
            if (depth > 6)
            {
                return null;
            }

            switch (condition)
            {
                case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                    return EvaluateCondition(defined, depth + 1);
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.tbnz" or "arm64.tbz", Arguments: [var tested, var bit] } test
                    when SemanticConstants.TryInt64(bit, out var index) && index is >= 0 and < 64 && Known(tested, depth + 1) is { } value:
                    var set = ((value >> (int)index) & 1) != 0;
                    return test.Name == "arm64.tbnz" ? set : !set;
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.condition.eq" or "arm64.condition.ne", Arguments: [var flags] } code
                    when Compared(flags, depth + 1) is ({ } left, { } right):
                    return code.Name.EndsWith(".eq", StringComparison.Ordinal) ? left == right : left != right;
                case SemanticExpression.Binary { Operator: "==" or "eq" or "!=" or "ne" } comparison
                    when Known(comparison.Left, depth + 1) is { } left && Known(comparison.Right, depth + 1) is { } right:
                    return comparison.Operator is "==" or "eq" ? left == right : left != right;
                case SemanticExpression.Unary { Operator: "!" } negated when EvaluateCondition(negated.Operand, depth + 1) is { } inner:
                    return !inner;
                default:
                    return null;
            }
        }

        /// <summary>NZCV 来自 <c>cmp a, b</c>（降层写成 <c>a compare b</c>）时，两边各自的已知值。</summary>
        private (long? Left, long? Right) Compared(SemanticExpression flags, int depth)
        {
            var current = flags;
            for (var hop = 0; hop < 4 && current is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var defined); hop++)
            {
                current = defined;
            }

            return current is SemanticExpression.Binary { Operator: "compare" } compare
                ? (Known(compare.Left, depth), Known(compare.Right, depth))
                : (null, null);
        }

        /// <summary>只由常量、整数运算、单定义局部和上面那两种簿记读组成的整数值。</summary>
        private long? Known(SemanticExpression expression, int depth)
        {
            if (depth > 8)
            {
                return null;
            }

            switch (expression)
            {
                case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                    return constant;
                case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                    return Known(defined, depth + 1);
                case SemanticExpression.Unary { Operator: "zero_extend" or "truncate" or "cast" or "sign_extend" } widened:
                    return Known(widened.Operand, depth + 1);
                case SemanticExpression.Binary { Operator: "&" or "|" or "^" or "+" or "-" } binary
                    when Known(binary.Left, depth + 1) is { } left && Known(binary.Right, depth + 1) is { } right:
                    return binary.Operator switch
                    {
                        "&" => left & right,
                        "|" => left | right,
                        "^" => left ^ right,
                        "+" => unchecked(left + right),
                        _ => unchecked(left - right)
                    };
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load when load.Arguments.Length >= 1:
                    // icall 指针的缓存：源码层恒已解析（不为 0），判空那一下不存在。
                    return IsCctorFinished(load) || IsOnceFlag(load) || IsInternalCallSlot(load) ? 1 : null;
                case SemanticExpression.RuntimeIntrinsic { Name: var marked } when marked.StartsWith(InternalCallPrefix, StringComparison.Ordinal):
                    // 早一轮已经把缓存格的读换成了规范写法（尾合并拆开之后这里再跑一遍）：同样恒已解析。
                    return 1;
                default:
                    return null;
            }
        }

        /// <summary>读 klass 上 <c>cctor_finished(_or_no_cctor)</c> 那 4 字节。</summary>
        private bool IsCctorFinished(SemanticExpression.RuntimeIntrinsic load) =>
            _layout.ClassCctorFinished is { } finished
            && load.AccessWidth is 0 or 4
            && Pointer(load.Arguments) is { } pointer
            && Split(pointer) is (Value.Object { Item.Kind: RuntimeObjectKind.Klass }, var offset)
            && offset == finished;

        private bool IsOnceFlag(SemanticExpression.RuntimeIntrinsic load) =>
            _onceFlags.Count > 0
            && load.AccessWidth is 0 or 1
            && Pointer(load.Arguments) is Value.Address { Relocated: false, At: var at }
            && _onceFlags.Contains(at);

        /// <summary>
        /// 两侧走到同一处、条件只读 klass 上的运行时簿记、另一侧只有没人读的这类读：分支不改变任何东西
        /// （2020 的 has_cctor 测试在 cctor 标志那条收掉之后就是这样）。
        /// </summary>
        private int? EquivalentSide(SemanticStatement.ConditionalBranch branch)
        {
            if (!ReadsClassOnly(branch.Condition, 0))
            {
                return null;
            }

            if (branch.TrueBlock == branch.FalseBlock)
            {
                return branch.TrueBlock;
            }

            return OnlyDeadClassReads(branch.TrueBlock, branch.FalseBlock) ? branch.FalseBlock
                : OnlyDeadClassReads(branch.FalseBlock, branch.TrueBlock) ? branch.TrueBlock
                : null;
        }

        private bool OnlyDeadClassReads(int arm, int join) =>
            _blocks.TryGetValue(arm, out var block)
            && block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.Statements is [.. var body, SemanticStatement.Branch { TargetBlock: var target }]
            && target == join
            && body.All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                && _reads.GetValueOrDefault(local.Id) == 0
                && ReadsClassOnly(value, 0));

        /// <summary>
        /// 只由常量、算术和「klass 上一格的读」组成——没有副作用，也不读用户数据。klass 可以是常量类型，也可以是对象头里那一格
        /// （<c>obj-&gt;klass</c>：内联的 <c>IsInstClass</c> 比的 <c>obj-&gt;klass-&gt;typeHierarchyDepth</c>；转换已收成 <c>x as T</c>
        /// 之后只剩这一比，两侧汇到同一处）。
        /// </summary>
        private bool ReadsClassOnly(SemanticExpression expression, int depth) =>
            depth < 6
            && expression switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.Binary binary => ReadsClassOnly(binary.Left, depth + 1) && ReadsClassOnly(binary.Right, depth + 1),
                SemanticExpression.Unary unary => ReadsClassOnly(unary.Operand, depth + 1),
                SemanticExpression.Local local => _definitions.TryGetValue(local.Id, out var defined) && ReadsClassOnly(defined, depth + 1),
                SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load =>
                    load.Arguments.Length >= 1
                    && Pointer(load.Arguments) is { } pointer
                    && Split(pointer) is (Value.Object { Item.Kind: RuntimeObjectKind.Klass } or Value.InstanceKlass, var offset)
                    && offset != _layout.StaticFields
                    && offset != _layout.ClassRgctxData,
                _ => false
            };

        /// <summary>一颗值若是某个类型的运行时句柄（Il2CppType*，或 klass 上的 byval_arg 地址），给出那个类型键的写法。</summary>
        private string? Handle(SemanticExpression expression)
        {
            if (Evaluate(expression) is not { } value)
            {
                return null;
            }

            var (basis, offset) = Split(value);
            if (basis is Value.Object { Item: var item } && IsOpenTypeParameter(item))
            {
                return null;
            }

            return basis switch
            {
                Value.Object { Item: { Kind: RuntimeObjectKind.TypeHandle, Binding.Type: { } type }, Shared: false } when offset == 0 => Typeof(type),
                Value.Object { Item: { Kind: RuntimeObjectKind.Klass, Binding.Type: { } type }, Shared: false } when offset == _layout.ByvalArg => Typeof(type),
                _ => null
            };
        }

        /// <summary>
        /// typeof 令牌名带上封闭泛型的实参（见 <see cref="TypeofName"/>）。只写 <c>type.ToString()</c> 时实参丢了，
        /// sa PathfindingManager 的 <c>typeof(SortedSet&lt;PathNodeId&gt;)</c> 发射成了 <c>SortedSet&lt;object&gt;</c>。
        /// （开放的定义上面已按开放类型挡掉，留给 usage 名上标好的那份。）
        /// </summary>
        private static string Typeof(TypeKey type) => type.IsConstructed ? TypeofName.Of(type) : type.ToString();

        /// <summary>访存实参（基址 + 位移……）合成的指针。</summary>
        private Value? Pointer(IEnumerable<SemanticExpression> parts)
        {
            Value? pointer = null;
            long offset = 0;
            foreach (var part in parts)
            {
                if (SemanticConstants.TryInt64(part, out var constant) && pointer is not null)
                {
                    offset += constant;
                    continue;
                }

                if (pointer is not null || Evaluate(part) is not { } evaluated)
                {
                    return null;
                }

                pointer = evaluated;
            }

            return pointer is null ? null : Offset(pointer, offset);
        }

        /// <summary>
        /// 一颗局部的值。单赋值按定义；φ（多处赋值）要每一处都推出同一个结论才算，有一处推不出就不算。
        /// 抄回正在求值的局部的那一路不带来新的值（<paramref name="pending"/>）：出 SSA 之后循环里的 φ 互相抄（<c>x25 = 页; x26 = x25; x25 = x26</c>，
        /// clang 提到循环外的页地址 / klass / RGCTX 指针每条回边抄一遍），环上流动的只有环外各路送进来的值，那几路一致就是它。
        /// 这样算出来的结论先只在这一次求值里用（环还没合上——<see cref="_open"/> 不空——的时候不进缓存）：最外面那颗定下来之后，
        /// 里面的再问一遍才作数（那时外面那颗已有定论，不再靠假设）。
        /// </summary>
        private Value? EvaluateLocal(SemanticExpression.Local local, out bool pending)
        {
            pending = false;
            if (_locals.TryGetValue(local.Id, out var cached))
            {
                return cached;
            }

            if (_provisional.TryGetValue(local.Id, out var assumed))
            {
                _open.UnionWith(assumed.Open);
                pending = assumed.Pending;
                return assumed.Value;
            }

            if (!_visiting.Add(local.Id))
            {
                _open.Add(local.Id);
                pending = true;
                return null;
            }

            Value? Source(SemanticExpression source, out bool copiesBack)
            {
                copiesBack = false;
                return source is SemanticExpression.Local copied ? EvaluateLocal(copied, out copiesBack) : Evaluate(source);
            }

            var outer = _open;
            _open = [];
            Value? value = null;
            var onlyCopiesBack = false;
            if (_definitions.TryGetValue(local.Id, out var defined))
            {
                value = Source(defined, out onlyCopiesBack);
            }
            else if (_assignments.TryGetValue(local.Id, out var sources) && sources.Count > 1)
            {
                var isManagedRefLocal = local.Type is TypeConstraint.ManagedReference;
                var any = false;
                var failed = false;
                var sawNullArm = false;
                foreach (var source in sources)
                {
                    if (isManagedRefLocal && IsNullManagedInitializer(source))
                    {
                        sawNullArm = true;
                        continue;
                    }

                    var each = Source(source, out var copiesBack);
                    if (copiesBack)
                    {
                        continue;
                    }

                    if (each is null || (any && !Equals(value, each)))
                    {
                        value = null;
                        failed = true;
                        break;
                    }

                    value = each;
                    any = true;
                }

                if (sawNullArm && value is not Value.Instance)
                {
                    value = null;
                    failed = true;
                }

                onlyCopiesBack = !failed && !any && !sawNullArm;
            }

            _visiting.Remove(local.Id);
            _open.Remove(local.Id);
            // 靠「这一颗不带来新值」算出来的那些结论到此作废：它现在有定论了（或者自己也还悬着，假设变了）。
            if (_provisional.Count > 0)
            {
                foreach (var stale in _provisional.Where(entry => entry.Value.Open.Contains(local.Id)).Select(entry => entry.Key).ToList())
                {
                    _provisional.Remove(stale);
                }
            }

            // 自己这一路全是抄回外面还没合上的环：对问它的那一颗来说同样不带来新值。
            pending = onlyCopiesBack && _open.Count > 0;
            if (_open.Count == 0)
            {
                _locals[local.Id] = value;
            }
            else
            {
                _provisional[local.Id] = (value, pending, [.. _open]);
            }

            if (_visiting.Count == 0)
            {
                _provisional.Clear();
            }

            outer.UnionWith(_open);
            _open = outer;
            return value;
        }

        private Value? Evaluate(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                    return new Value.Address(unchecked((ulong)constant));
                case SemanticExpression.Local local:
                    return EvaluateLocal(local, out _);
                case SemanticExpression.Binary { Operator: "+" or "add" } sum:
                    if (SemanticConstants.TryInt64(sum.Right, out var right) && Evaluate(sum.Left) is { } left)
                    {
                        return Offset(left, right);
                    }

                    if (SemanticConstants.TryInt64(sum.Left, out var leftConstant) && Evaluate(sum.Right) is { } rightValue)
                    {
                        return Offset(rightValue, leftConstant);
                    }

                    return null;
                case SemanticExpression.Binary { Operator: "-" or "sub" } difference
                    when SemanticConstants.TryInt64(difference.Right, out var subtracted) && Evaluate(difference.Left) is { } minuend:
                    return Offset(minuend, -subtracted);
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var basis, var added] }:
                    return SemanticConstants.TryInt64(added, out var addend) && Evaluate(basis) is { } baseValue
                        ? Offset(baseValue, addend)
                        : null;
                // 访存连带写回留下的地址（`ldr x8, [x20, #32]!` 之后的 x20 是 &method->klass，后面每次 `ldr x0, [x20]` 都是重读 klass）：基址加那段位移。
                case SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments: [var written, var step] }:
                    return SemanticConstants.TryInt64(step, out var stepped) && Evaluate(written) is { } writtenBase
                        ? Offset(writtenBase, stepped)
                        : null;
                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.Length: 0 }:
                    return new Value.CurrentMethod();
                // 被调方机器码证明它原样返回 x0（类初始化慢路径返回 klass、RGCTX 初始化返回 MethodInfo……）：结果就是第一实参。
                case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect", Arguments.Length: >= 1 } call
                    when ReturnsFirstArgument(call):
                    return Evaluate(call.Arguments[0]);
                // 第一实参是某个方法的 icall 名字串的直接调用：`il2cpp_codegen_resolve_icall("类型::方法(形参)")`，结果是那个方法的本机函数指针。
                // 只在它的结果写进缓存格时才有人用到这个结论（CollectInternalCallSlots），单看这一句不改写任何东西。
                case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var named, ..] }
                    when Evaluate(named) is Value.Address { Relocated: false, At: var text }
                         && _facts.InternalCallNamedAt(text) is { } resolved:
                    return new Value.InternalCall(resolved);
                // 规范写法（见 InternalCallPointer）：实参是名字串的地址。
                case SemanticExpression.RuntimeIntrinsic { Name: var pointerName, Arguments: [var pointerText] }
                    when pointerName.StartsWith(InternalCallPrefix, StringComparison.Ordinal)
                         && Evaluate(pointerText) is Value.Address { Relocated: false, At: var canonicalText }
                         && _facts.InternalCallNamedAt(canonicalText) is { } canonical:
                    return new Value.InternalCall(canonical);
                // 指针在整数与托管表示之间的转换不改值。
                case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "truncate" } conversion
                    when conversion.Type is not TypeConstraint.Float && conversion.Operand.Type is not TypeConstraint.Float
                         && conversion.Type is not TypeConstraint.Integer { Width: < 64 }:
                    return Evaluate(conversion.Operand);
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load when load.Arguments.Length >= 1:
                    return Pointer(load.Arguments) is { } pointer ? Load(pointer, load.AccessWidth) : null;
                case SemanticExpression.Dereference { Pointer: var derefPointer }:
                    return Evaluate(derefPointer) is { } derefValue ? Load(derefValue) : null;
                case SemanticExpression.ArrayElement { Array: var arrayBase, Index: var arrayIndex, Second: null }
                    when SemanticConstants.TryInt64(arrayIndex, out var elemIndex) && elemIndex == 0:
                    return Evaluate(arrayBase) is { } elemBaseValue ? Load(elemBaseValue) : null;
                case SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false } intrinsic
                    when intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal):
                    return TypeUsage(intrinsic);
                // 降层认出的 usage 槽读仍带着地址实参：按地址重读一遍，拿到带实例化的完整绑定。
                // 槽地址形（IsSlotAddress）读的是 GOT：值是重定位目标，即 usage 槽的地址；
                // 值形读的是 usage 槽里的对象：实参地址本身是 usage 槽，或是指向它的 GOT 槽（降层把两次读合成了一个值形）。
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                         && intrinsic.Arguments.Length >= 1
                         && Pointer(intrinsic.Arguments) is { } slot
                         && (intrinsic.IsSlotAddress ? Load(slot, intrinsic.AccessWidth) : UsageValue(slot, intrinsic)) is { } reread:
                    return reread;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
                         && !intrinsic.IsSlotAddress
                         && intrinsic.UsageMethod is { } usageMethod:
                    // 降层/RGCTX 已认出的零参 MethodInfo 句柄：继续供给下层 MethodInfo->klass 与 rgctx_data 解析。
                    return new Value.Object(new RuntimeObject(
                        RuntimeObjectKind.Method,
                        new MetadataUsageBinding(MetadataUsageKind.Method, usageMethod.ToString(), Method: usageMethod)));
                // 静态类型出自 metadata 声明的托管对象：形参（含 this）、实例 / 静态字段、已解析调用的返回值。
                // 推断出来的局部类型不算（降层把 klass 指针也标成 ref T）。
                case SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference { Type: { } createdType } }
                    when IsClass(createdType):
                    return new Value.Instance(createdType, Exact: true);
                case SemanticExpression.NewArray { Type: TypeConstraint.ManagedReference { Type: { } createdArrayType } }:
                    return new Value.Instance(createdArrayType, Exact: true);
                case SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference { Type: { } declared } }
                    when IsClass(declared):
                    return new Value.Instance(declared, Exact: IsInvariantArrayType(declared));
                case SemanticExpression.Field { Type: TypeConstraint.ManagedReference { Type: { } fieldType } }
                    when IsClass(fieldType):
                    return new Value.Instance(fieldType, Exact: IsInvariantArrayType(fieldType));
                case SemanticExpression.Call { Method: not null, Type: TypeConstraint.ManagedReference { Type: { } returned } }
                    when IsClass(returned):
                    return new Value.Instance(returned, Exact: IsInvariantArrayType(returned));
                default:
                    return null;
            }
        }

        private bool ReturnsFirstArgument(SemanticExpression.RuntimeIntrinsic call) =>
            call.Evidence.Items.Any(item =>
                item.SourceKind == EvidenceSourceKind.Instruction
                && item.AddressStart is { } site
                && _facts.CallReturnsFirstArgument(site));

        private RuntimeObject? UsageAt(Value pointer)
        {
            if (pointer is not Value.Address { At: var at } address || (address.Relocated && at != address.Origin))
            {
                return null;
            }

            return _facts.UsageSlot(at)
                ?? (_facts.TryRelocationTarget(at, out var target) ? _facts.UsageSlot(target) : null);
        }

        // A known slot supplies the full instantiation, but must agree with every type source.
        // A conflict must not fall through to the register type (often System.Type).
        private Value? TypeUsage(SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            var args = intrinsic.Arguments;
            if (args.IsDefaultOrEmpty)
                return JointSolver.BoxingFacts.TypeOf(intrinsic) is { } token ? Klass(token) : null;
            if (intrinsic.AccessWidth != 0 && intrinsic.AccessWidth != _layout.PointerSize
                || !args.All(ConditionEvaluation.CanDiscard)
                || JointSolver.BoxingFacts.TypeOf(intrinsic with { Arguments = [], AccessWidth = 0 }) is not { } named)
                return null;
            if (Pointer(args) is not { } pointer || UsageAt(pointer) is not { } slot)
                return Klass(named);
            if (slot.Kind is not (RuntimeObjectKind.Klass or RuntimeObjectKind.TypeHandle)
                || slot.Binding.Type is not { } resolved
                || JointSolver.BoxingFacts.Reconcile(resolved, named) is not { } agreed)
                return null;
            return new Value.Object(slot with { Binding = slot.Binding with { Type = agreed } });
        }

        /// <summary>值形 usage 读：地址是 usage 槽（或经 GOT 指向它），对象的类型要与结点名对得上。</summary>
        private Value? UsageValue(Value pointer, SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            if (UsageAt(pointer) is not { } usage)
            {
                return null;
            }

            // 结点名写着它是哪个类型 / 方法：解出来的对象对不上就说明地址的层级理解错了，不认。
            if (intrinsic.Type is TypeConstraint.ManagedReference { Type: { } named }
                && usage.Binding.Type is { } resolved
                && usage.Kind is RuntimeObjectKind.Klass or RuntimeObjectKind.TypeHandle
                && !TypeKey.SameDefinition(named, resolved))
            {
                return null;
            }

            return new Value.Object(usage);
        }

        private static Value Offset(Value value, long delta) => (value, delta) switch
        {
            (_, 0) => value,
            (Value.Address address, _) => address with { At = unchecked(address.At + (ulong)delta) },
            (Value.Interior interior, _) => interior.Offset + delta == 0 ? interior.Base : new Value.Interior(interior.Base, interior.Offset + delta),
            _ => new Value.Interior(value, delta)
        };

        private static (Value Basis, long Offset) Split(Value value) =>
            value is Value.Interior interior ? (interior.Base, interior.Offset) : (value, 0);

        /// <summary>只认完整的指针读取。宽度为零表示原始指令未标宽度。</summary>
        private Value? Load(Value pointer, int width = 0)
        {
            if (width != 0 && width != _layout.PointerSize) return null;
            if (pointer is Value.Address { At: var at } address)
            {
                if ((!address.Relocated || at == address.Origin) && _facts.UsageSlot(at) is { } usage)
                {
                    return new Value.Object(usage);
                }

                if (!address.Relocated && _internalCallSlots.TryGetValue(at, out var native))
                {
                    return new Value.InternalCall(native.Method);
                }

                if (_facts.DefaultsAddress is { } defaults
                    && _layout.DefaultsSize is { } size
                    && at >= defaults
                    && at < defaults + (ulong)size)
                {
                    var slot = (long)(at - defaults);
                    return (_layout.DefaultsInitClasses ?? _layout.DefaultsClasses)?.TryGetValue(slot, out var type) == true
                        ? new Value.Object(new RuntimeObject(
                            RuntimeObjectKind.Klass,
                            new MetadataUsageBinding(MetadataUsageKind.Type, type.ToString(), Type: type)))
                        : null;
                }

                return _facts.TryRelocationTarget(at, out var target) ? new Value.Address(target, target, true) : null;
            }

            var (basis, offset) = Split(pointer);
            switch (basis)
            {
                // Il2CppObject 的第一格是 klass。
                case Value.Instance { Type: var instanceType, Exact: var exactInstance } when offset == 0:
                    return new Value.InstanceKlass(instanceType, exactInstance);

                // 精确分配（new T[] / 值类型元素数组无协变子类型）的对象头 klass->element_class 恒等于元素类型的 Il2CppClass*。
                case Value.InstanceKlass { Lower: var exactArrayLower, Exact: true }
                    when offset == _layout.ClassElementClass:
                    return ElementKlass(exactArrayLower);

                // klass->vtable[k] 是 VirtualInvokeData { methodPtr; method; }（class-internals.h，2020–6000 同一布局）：
                // 第二格是槽 k 上那个虚方法的 MethodInfo*。槽号就是 metadata 方法表的 slot，沿静态类型的基类链定位。
                case Value.InstanceKlass { Lower: var lower }
                    when _layout.InterfaceDispatch is { Vtable: var vtable }
                         && offset > vtable
                         && (offset - vtable) % (2 * _layout.PointerSize) == _layout.PointerSize
                         && _dispatch?.ResolveVirtualMethod(lower, (int)((offset - vtable) / (2 * _layout.PointerSize))) is { Method: var virtualMethod }:
                    return new Value.Object(new RuntimeObject(
                        RuntimeObjectKind.Method,
                        new MetadataUsageBinding(MetadataUsageKind.Method, virtualMethod.ToString(), Method: virtualMethod)));

                case Value.Object { Item.Kind: RuntimeObjectKind.Klass, Item.Binding.Type: { } owner } holder:
                    if (offset == _layout.StaticFields)
                    {
                        // 本方法自己的类（`method->klass`）的静态字段：按定义视图写类——每个类型实参是定义自己的那个形参（T、T1…，按位置）。
                        // 体取自共享实例时键上的实参是占位（`StatePool<FGS, FGS>`），占位认不出是第几个形参，
                        // 照它写出来就是 `StatePool<T2, T2>.queue`，字段类型也跟着错（`StateTuple<T2, T2>`）。
                        return new Value.StaticFields(holder.Shared ? _facts.OwnClassView(owner) ?? owner : owner);
                    }

                    if (offset == _layout.ClassRgctxData)
                    {
                        return new Value.ClassRgctx(owner);
                    }

                    if (offset == _layout.ClassElementClass && !holder.Shared)
                    {
                        return ElementKlass(owner);
                    }

                    return null;

                case Value.CurrentMethod:
                    if (offset == _layout.MethodInfoKlass)
                    {
                        // 泛型类型上的方法体按实例化共享：klass 是调用时的那个实例化，不是定义本身。
                        return _method.Method.DeclaringType is var declaring && IsGenericType(declaring)
                            ? Klass(declaring) is Value.Object klass ? klass with { Shared = true } : null
                            : Klass(declaring);
                    }

                    return offset == _layout.MethodInfoRgctxData ? new Value.MethodRgctx(_method.Method) : null;

                case Value.Object { Item.Kind: RuntimeObjectKind.Method, Item.Binding.Method: { } method }:
                    if (offset == _layout.MethodInfoKlass)
                    {
                        return Klass(method.DeclaringType);
                    }

                    return offset == _layout.MethodInfoRgctxData ? new Value.MethodRgctx(method) : null;

                case Value.ClassRgctx { Owner: var owner } when offset >= 0 && offset % _layout.PointerSize == 0:
                    // 本类自己的类形参，或经当前方法上下文已闭合/半闭合实例化的内联外部泛型类型（如 DoKeyValue<T> 内联的 KeyValuePair<string, T>）
                    // 其剩余开放形参均已映射到当前方法作用域内。
                    return _facts.ClassRgctxEntry(owner, (int)(offset / _layout.PointerSize)) is { } classEntry
                        ? new Value.Object(
                            classEntry,
                            InScope: (HasTypeParameters(_method.Method.DeclaringType) && TypeKey.SameDefinition(owner, _method.Method.DeclaringType))
                                || (owner.IsConstructed && AreRuntimeObjectOpenParametersInScope(classEntry, _method.Method)))
                        : null;

                // 泛型方法自己 RGCTX 里的开放类型不照写：完全共享的泛型方法里它们提前定成令牌，接口调用会按共享约定
                // （int 下标也按地址传）先解析，帧变量换进去之后发射成 `list[ref left]`（Dreamteck Swap<T>）。
                // 仅当 owner 是不同于当前方法、且已用当前方法上下文实参实例化的内联外部泛型方法时，放行已在当前方法作用域内的类型项。
                case Value.MethodRgctx { Owner: var owner } when offset >= 0 && offset % _layout.PointerSize == 0:
                    return _facts.MethodRgctxEntry(owner, (int)(offset / _layout.PointerSize)) is { } methodEntry
                        ? new Value.Object(
                            methodEntry,
                            InScope: !owner.Equals(_method.Method)
                                && (owner.IsConstructed || owner.DeclaringType.IsConstructed)
                                && AreRuntimeObjectOpenParametersInScope(methodEntry, _method.Method))
                        : null;
            }

            return null;
        }

        /// <summary>
        /// 读出的类在运行时随实例化而变：泛型形参本身（没有程序集、没有命名空间的 <c>T</c>），
        /// 没给实参的泛型定义（<c>ICollection`1</c>），或实参里还有这样的开放类型。
        /// 共享泛型代码经 RGCTX 拿到的就是这些，静态写不成某个具体类型的令牌。
        /// </summary>
        private static bool IsOpenTypeParameter(RuntimeObject item) =>
            item.Kind is RuntimeObjectKind.Klass or RuntimeObjectKind.TypeHandle
            && item.Binding.Type is { } type
            && IsOpen(type, 0);

        private static bool IsOpen(TypeKey type, int depth) =>
            depth < 8
            && (string.IsNullOrEmpty(type.Assembly) && string.IsNullOrEmpty(type.Namespace) && type.Arguments.IsDefaultOrEmpty
                    && !type.Name.Contains('.', StringComparison.Ordinal)
                || type.Name.Contains('`', StringComparison.Ordinal) && type.Arguments.IsDefaultOrEmpty
                || !type.Arguments.IsDefaultOrEmpty && type.Arguments.Any(argument => IsOpen(argument, depth + 1)));

        /// <summary>项里有没给实参的泛型定义（自身或某个实参）。</summary>
        private static bool HasBareDefinition(RuntimeObject item) =>
            item.Binding.Type is { } type && IsBareDefinition(type, 0);

        private static bool IsBareDefinition(TypeKey type, int depth) =>
            depth < 8
            && (type.Name.Contains('`', StringComparison.Ordinal) && type.Arguments.IsDefaultOrEmpty
                || type.Arguments.Any(argument => IsBareDefinition(argument, depth + 1)));

        /// <summary>
        /// 校验开放类型（如内联 <c>KeyValuePair&lt;T, int&gt;::get_Key</c> 的 RGCTX 槽按上下文膨胀出的 <c>T</c> 或
        /// <c>KeyValuePair&lt;T, int&gt;</c>）中出现的全部类型形参均落在当前方法（类形参 + 方法形参）的作用域内。
        /// </summary>
        private static bool AreRuntimeObjectOpenParametersInScope(RuntimeObject item, MethodKey method) =>
            item.Binding.Type is { } t
                ? AreOpenTypeParametersInMethodScope(t, method)
                : item.Binding.Method is { } m
                    && AreOpenTypeParametersInMethodScope(m.DeclaringType, method)
                    && (m.Arguments.IsDefaultOrEmpty || m.Arguments.All(arg => AreOpenTypeParametersInMethodScope(arg, method)));

        internal static bool AreOpenTypeParametersInMethodScope(TypeKey type, MethodKey method)
        {
            var typeArity = GenericArityOfType(method.DeclaringType);
            var methodArity = GenericArityOfMethod(method);
            var available = typeArity + methodArity;
            return !IsOpen(type, 0) || (available > 0 && AllOpenParametersWithin(type, available, methodArity, 0));
        }

        private static bool AllOpenParametersWithin(TypeKey type, int available, int methodArity, int depth)
        {
            if (depth >= 8)
            {
                return false;
            }

            if (string.IsNullOrEmpty(type.Assembly)
                && string.IsNullOrEmpty(type.Namespace)
                && type.Arguments.IsDefaultOrEmpty
                && !type.Name.Contains('.', StringComparison.Ordinal))
            {
                if (FactDbSemanticAdapters.PositionalMethodTypeParameterName(type.Name) is { } mIdx)
                {
                    return mIdx >= 0 && mIdx < methodArity;
                }

                if (type.Name == "T")
                {
                    return available >= 1;
                }

                if (type.Name.Length >= 2 && type.Name[0] == 'T' && int.TryParse(type.Name[1..], out var idx))
                {
                    return idx >= 0 && idx < available;
                }

                return false;
            }

            if (type.Name.Contains('`', StringComparison.Ordinal) && type.Arguments.IsDefaultOrEmpty)
            {
                return false;
            }

            return type.Arguments.IsDefaultOrEmpty || type.Arguments.All(arg => AllOpenParametersWithin(arg, available, methodArity, depth + 1));
        }

        private static int GenericArityOfType(TypeKey type)
        {
            if (!type.Arguments.IsDefaultOrEmpty)
            {
                return type.Arguments.Length;
            }

            if (PrintedGenericTypeKeys.TryParse(type, out var printed) && !printed.Arguments.IsDefaultOrEmpty)
            {
                return printed.Arguments.Length;
            }

            var tick = type.Name.LastIndexOf('`');
            return tick >= 0 && int.TryParse(type.Name[(tick + 1)..], out var arity) ? arity : 0;
        }

        private static int GenericArityOfMethod(MethodKey method)
        {
            if (method.GenericArity > 0)
            {
                return method.GenericArity;
            }

            if (!method.Arguments.IsDefaultOrEmpty)
            {
                return method.Arguments.Length;
            }

            var printed = Emit.CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, string.Empty);
            return printed.IsDefaultOrEmpty ? 0 : printed.Length;
        }

        /// <summary>
        /// 类型自己或外层带类形参：构造键、打印形（实参写在名字里），或 metadata 的反引号 arity（嵌套类型的命名空间位写的是外层全名）。
        /// </summary>
        private static bool HasTypeParameters(TypeKey type) =>
            type.IsConstructed
            || type.Name.Contains('`', StringComparison.Ordinal) || type.Name.Contains('<', StringComparison.Ordinal)
            || type.Namespace?.Contains('`', StringComparison.Ordinal) == true || type.Namespace?.Contains('<', StringComparison.Ordinal) == true;

        /// <summary>类（不是接口、不是值类型）：vtable 槽按它的方法表定位。查不到事实就不认。</summary>
        private bool IsClass(TypeKey type) =>
            _statics is IInstanceFieldLookup lookup
            && lookup.IsInterface(type, _method.Method.DeclaringType) == false
            && lookup.IsValueType(type, _method.Method.DeclaringType) == false;

        private static bool IsGenericType(TypeKey type) =>
            type.Name.Contains('`', StringComparison.Ordinal)
            || type.Name.Contains('<', StringComparison.Ordinal) && type.Name.EndsWith('>')
            || !type.Arguments.IsDefaultOrEmpty;

        private static Value Klass(TypeKey type) =>
            new Value.Object(new RuntimeObject(
                RuntimeObjectKind.Klass,
                new MetadataUsageBinding(MetadataUsageKind.Type, type.ToString(), Type: type)));


        private static bool IsNullManagedInitializer(SemanticExpression expression) =>
            expression is SemanticExpression.Constant { Value: null }
            || (SemanticConstants.TryInt64(expression, out var zero) && zero == 0)
            || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 };

        private static bool IsInvariantArrayType(TypeKey key) =>
            ManagedArrayType.IsArray(key)
            && ManagedArrayType.TryElement(new TypeConstraint.ManagedReference(key, EvidenceSet.Empty), out var elem)
            && elem is TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float;

        private Value? ElementKlass(TypeKey owner)
        {
            // vm/GenericClass.cpp sets Nullable<T>.element_class to the class of T.
            if (JointSolver.BoxingFacts.IsNullable(owner)) return Klass(owner.Arguments[0]);
            if (!ManagedArrayType.IsArray(owner)
                || ManagedArrayType.TryElement(new TypeConstraint.ManagedReference(owner, EvidenceSet.Empty), out var element) is not true
                || element is null)
            {
                return null;
            }

            var coreLib = SemanticLayoutHelper.CoreLibAssembly(_method, _statics as IInstanceFieldLookup);
            var elementType = element switch
            {
                TypeConstraint.ManagedReference { Type: { } key } => key,
                TypeConstraint.ManagedValue { Type: var key } => key,
                TypeConstraint.Enum { Type: var key } => key,
                TypeConstraint.Integer { Width: 1 } => new TypeKey(coreLib, "System", "Boolean"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "SByte"),
                TypeConstraint.Integer { Width: 8 } => new TypeKey(coreLib, "System", "Byte"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int16"),
                TypeConstraint.Integer { Width: 16 } => new TypeKey(coreLib, "System", "UInt16"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt32"),
                TypeConstraint.Integer { Width: 32 } => new TypeKey(coreLib, "System", "Int32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt64"),
                TypeConstraint.Integer { Width: 64 } => new TypeKey(coreLib, "System", "Int64"),
                TypeConstraint.Float { Width: 32 } => new TypeKey(coreLib, "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey(coreLib, "System", "Double"),
                _ => (TypeKey?)null
            };
            return elementType is { } resolved ? Klass(resolved) : null;
        }

        private void Report(string action, SemanticExpression replacement)
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[runtime] {_method.Method.DeclaringType.Name}::{_method.Method.Name} {action} → {SemanticDump.Expression(replacement)}");
            }
        }
    }
}
