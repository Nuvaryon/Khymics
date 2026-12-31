using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    public static (SemanticMethod Method, int Landed) LandOutgoingStackArguments(SemanticMethod method) =>
        OutgoingStackArgumentLander.Apply(method);

    public static (SemanticMethod Method, int Landed) LandSpillReloads(SemanticMethod method) =>
        SpillReloadLander.Apply(method);

    public static (SemanticMethod Method, int Landed) LandFrameReadsAfterInlining(
        SemanticMethod method,
        IReadOnlyDictionary<int, SsaOperation>? inlinedAt = null) =>
        InlinedFrameReadLander.Apply(method, inlinedAt);

    public static (SemanticMethod Method, int Landed) LandEntryStackArguments(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        EntryStackArgumentLander.Apply(method, lookup);

    /// <summary>
    /// 语义层的读结点对回机器事实：这颗结点是哪条读指令执行时读的、读的是帧上哪几个字节。
    ///
    /// 「帧上的读」有两种：地址字面上是 <c>入口 sp + c</c> 的，和经一颗必然等于某个帧地址的指针的（帧模型 <see cref="FrameContents.AccessOf"/>：
    /// 指针是几路相同帧地址的汇合、从只存过那个地址的帧格里读回来的——finally 里经「枚举器那一格的地址」读枚举器就是这种）。
    ///
    /// 位置来自证据（结点带着原指令的地址，那条指令在机器 SSA 里正好一处读访存）；范围来自结点自己的地址线性形与访问宽度，
    /// 并且必须落在那条指令读过的字节之内——旧的各趟会借同一条指令的证据另造结点（把一次 16 字节的读拆成两次 8 字节的读、
    /// 只取其中一段），那样的结点读的是那条指令读过的一部分，位置仍然是它；地址落到那条指令没读过的地方的不认。
    /// 成对读的令牌（<c>t = load.compound(…)</c>）的第 k 路（<c>load.compound_part(t, k)</c>）是那条指令的第 k 个输出。
    /// </summary>
    internal sealed class OriginFrameNodes
    {
        private readonly OriginFacts _facts;
        private readonly FrameContents? _frame;

        /// <summary>只赋值一次、值是一次读的局部（成对读的令牌）→ 那次读。</summary>
        private readonly Dictionary<int, SemanticExpression.RuntimeIntrinsic> _tokens = [];

        public OriginFrameNodes(OriginFacts facts, SemanticMethod method, FrameContents? frame = null)
        {
            _facts = facts;
            _frame = frame;
            var assignments = new Dictionary<int, int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    continue;
                }

                assignments[local.Id] = assignments.GetValueOrDefault(local.Id) + 1;
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } token)
                {
                    _tokens[local.Id] = token;
                }
            }

            foreach (var id in _tokens.Keys.Where(id => assignments[id] != 1).ToList())
            {
                _tokens.Remove(id);
            }

            Assignments = assignments;
        }

        /// <summary>每颗局部被赋值的次数。</summary>
        public IReadOnlyDictionary<int, int> Assignments { get; }

        /// <summary>这颗局部是一次读的令牌（只赋值一次）：那次读的结点。</summary>
        public SemanticExpression.RuntimeIntrinsic? TokenOf(SemanticExpression.Local local) => _tokens.GetValueOrDefault(local.Id);

        /// <summary>
        /// 宿主方法自己的一次帧上的读：<c>load.unknown(地址[, 位移])</c>、整颗的 <c>load.compound</c>、或令牌的第 k 路。
        /// 给出读指令（位置）和读到的字节范围 <c>[入口 sp + Start, 入口 sp + End)</c>；不是帧上的读、对不回唯一一条读指令、范围说不清的为空。
        /// </summary>
        public (SsaOperation Position, long Start, long End)? Read(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, SemanticExpression.Constant lane] }
                    when SemanticConstants.TryInt64(lane, out var number):
                {
                    var token = whole switch
                    {
                        SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } inline => inline,
                        SemanticExpression.Local local => TokenOf(local),
                        _ => null
                    };
                    return token is not null
                        && Site(token) is { } site
                        && number >= 0
                        && number < site.Values.Length
                        && Address(token) is { } address
                        && address.Equals(site.Address)
                            ? Lane(site, (int)number)
                            : null;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                {
                    if (Site(load) is not { } site
                        || Address(load) is not { } address
                        || StartOf(site) is not { } low
                        || StartOf(address, site, low) is not { } start)
                    {
                        return null;
                    }

                    // 结点没记宽度时只认「就是那条指令的那一次读」（地址相同、读出一颗值）。
                    var width = load.AccessWidth > 0 ? load.AccessWidth : address.Equals(site.Address) && site.Values.Length == 1 ? site.Size : 0;
                    if (width <= 0 || start < low || start + width > low + site.Size)
                    {
                        return null;
                    }

                    // 成对读（一条指令读出几颗值）：结点得落在其中一路之内，横跨两路的是「那一对」，不是一颗值。
                    var lane = site.Size / site.Values.Length;
                    return site.Values.Length == 1 || (start - low) / lane == (start + width - 1 - low) / lane ? (site.Operation, start, start + width) : null;
                }

                default:
                    return null;
            }
        }

        /// <summary>令牌局部直接赋给一颗寄存器局部（<c>x8 = 令牌</c>），那颗局部正好是那次读的第 0 个输出：第 0 路。</summary>
        public (SsaOperation Position, long Start, long End)? FirstLane(SemanticExpression.Local target, SemanticExpression.Local source) =>
            TokenOf(source) is { } token
            && Site(token) is { Values.Length: > 1 } site
            && Address(token) is { } address
            && address.Equals(site.Address)
            && OriginScope.TryValue(target, out _, out var output)
            && site.Values[0] == output
                ? Lane(site, 0)
                : null;

        private (SsaOperation Position, long Start, long End) Lane(MemorySite site, int lane)
        {
            var width = site.Size / site.Values.Length;
            var start = StartOf(site)!.Value + (long)lane * width;
            return (site.Operation, start, start + width);
        }

        /// <summary>这处访存落在帧上的起点：地址字面上是帧地址，或（帧模型说）经必然等于某个帧地址的指针。</summary>
        private long? StartOf(MemorySite site) =>
            _facts.Classify(site.Address) is { Kind: AddressKind.Frame, Offset: var offset }
                ? offset
                : _frame is not null && _frame.IsThroughPointer(site.Operation) && _frame.AccessOf(site.Operation) is [var first, ..]
                    ? first.Start
                    : null;

        /// <summary>
        /// 结点自己的地址落在帧上哪里：字面上是帧地址的直接读出；否则它得是那条读指令的地址本身挪一个常数（经同一颗指针），
        /// 落点就是那条指令的落点挪同一个常数。
        /// </summary>
        private long? StartOf(LinearForm address, MemorySite site, long siteStart)
        {
            if (_facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var direct })
            {
                return direct;
            }

            return address.Width == site.Address.Width && address.Minus(site.Address) is { IsConstant: true, Constant: var delta }
                ? siteStart + delta
                : null;
        }

        /// <summary>读结点的证据对上的那处帧上的读：指令地址上正好一处读访存、落在帧上、每路等宽。</summary>
        private MemorySite? Site(SemanticExpression.RuntimeIntrinsic load)
        {
            MemorySite? found = null;
            foreach (var item in load.Evidence.Items)
            {
                if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in _facts.SitesAt(address))
                {
                    if (site.IsStore)
                    {
                        continue;
                    }

                    if (found is not null && !ReferenceEquals(found, site))
                    {
                        return null;
                    }

                    found = site;
                }
            }

            return found is { Size: > 0, Values.Length: > 0 }
                && found.Size % found.Values.Length == 0
                && StartOf(found) is not null
                    ? found
                    : null;
        }

        /// <summary>
        /// 一句帧上的写（<c>store.*</c>）落在哪几个字节上：证据里的指令地址上正好一处写访存、地址线性形是 <c>入口 sp + c</c>。对不回唯一一条写指令的为空。
        /// </summary>
        public static (long Start, long End)? StoredRange(OriginFacts facts, SemanticStatement statement)
        {
            if (statement is not SemanticStatement.StoreIntrinsic)
            {
                return null;
            }

            MemorySite? found = null;
            foreach (var item in statement.Evidence.Items)
            {
                if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(address))
                {
                    if (!site.IsStore)
                    {
                        continue;
                    }

                    if (found is not null && !ReferenceEquals(found, site))
                    {
                        return null;
                    }

                    found = site;
                }
            }

            return found is { Size: > 0 } && facts.Classify(found.Address) is { Kind: AddressKind.Frame, Offset: var offset }
                ? (offset, offset + found.Size)
                : null;
        }

        /// <summary>一句帧上的写（<c>store.*</c>）对上的那条存储指令：证据里的指令地址上正好一处写访存。对不回唯一一条的为空。</summary>
        public static SsaOperation? StoreOperation(OriginFacts facts, SemanticStatement statement)
        {
            if (statement is not SemanticStatement.StoreIntrinsic)
            {
                return null;
            }

            MemorySite? found = null;
            foreach (var item in statement.Evidence.Items)
            {
                if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(address))
                {
                    if (!site.IsStore)
                    {
                        continue;
                    }

                    if (found is not null && !ReferenceEquals(found, site))
                    {
                        return null;
                    }

                    found = site;
                }
            }

            return found?.Operation;
        }

        /// <summary>
        /// 语义方法里还按「经指针」的写法留着的读对上的读指令：读结点（<c>load.*</c>、字段读）自己的地址不是字面上的帧地址——
        /// 它读的是哪一格，语义层的帧分析（按 <c>sp + N</c> 认格子）看不出来。地址字面上已是帧地址的读不在此列。
        /// </summary>
        public static HashSet<SsaOperation> PointerFormReads(OriginFacts facts, SemanticMethod method)
        {
            var result = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
            foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                        if (AddressOf(load) is { } address && facts.Classify(address).Kind == AddressKind.Frame)
                        {
                            continue;
                        }

                        break;
                    case SemanticExpression.Field { IsStatic: false }:
                        break;
                    default:
                        continue;
                }

                foreach (var item in expression.Evidence.Items)
                {
                    if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } at)
                    {
                        continue;
                    }

                    foreach (var site in facts.SitesAt(at))
                    {
                        if (!site.IsStore && facts.Classify(site.Address).Kind != AddressKind.Frame)
                        {
                            result.Add(site.Operation);
                        }
                    }
                }
            }

            return result;
        }

        /// <summary>读结点的地址线性形：<c>(基址[, 常数位移])</c>；带下标的、基址问不出的为空。</summary>
        public LinearForm? Address(SemanticExpression.RuntimeIntrinsic load) => AddressOf(load);

        public static LinearForm? AddressOf(SemanticExpression.RuntimeIntrinsic load)
        {
            if (load.Arguments.Length is 0 or > 2 || OriginScope.FormOf(load.Arguments[0]) is not { } form)
            {
                return null;
            }

            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    return null;
                }

                form = form.Offset(displacement);
            }

            return form;
        }
    }

    /// <summary>
    /// 栈传实参的占位（<see cref="StackArgumentBinding.Placeholder"/>：<c>stack.argument(位移, 宽度)</c>）按来源引擎的事实填上，
    /// 限调用时 sp 已经被挪到运行期栈块之下的情形（docs/ORIGIN_ENGINE.md §10）。
    ///
    /// 旧的 <see cref="StackArgumentBinding"/> 的前提是「序言之后不再挪 sp，调用时的 sp 就是帧上最低那个开槽根」。完全共享泛型的方法先按
    /// <c>sizeof(T)</c> 开出一串栈块，实参多于八个时再在最低那块之下开一小段摆栈传实参（<c>sub sp, sp, #16</c>，或 <c>str x8, [块底, #-16]!</c>）——
    /// 那条前提不成立：出参区的写留成 <c>store.unknown</c>，占位留成残留；更糟的是最低那块的地址（它同时是挪之前的 sp）因此被当成「拿去做了运算」，
    /// 值模型整块放弃，后面的拷贝、构造全留下（UniTask 八元以上的 WhenAll / WhenAny 每个续体十来处）。
    ///
    /// 这里问的是机器事实（<see cref="FrameContents.OutgoingStoresBelowBlocks"/>）：调用时那颗 sp 是另一个栈地址减一个常数，
    /// 那一小段里、这次调用之前写下去的值就是它的栈传实参，按 AAPCS64 的位移对上占位。降层刚出来、语句与指令还一一对应时做：
    /// 占位换成写进去的那颗值，那几句写（连同只为这次调用摆的隐藏实参——签名之后的 <c>MethodInfo*</c>）一并去掉。
    /// 有一个占位对不上就整次调用不动。
    /// </summary>
    private static class OutgoingStackArgumentLander
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            var abi = TargetAbiDescriptor.For(method.Abi);
            var spec = abi.Abi.ToSpec();
            var pointerSize = abi.PointerSize;
            if (OriginScope.Current is not { } facts
                || OriginScope.CurrentTypes is not { } types
                || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(node => IsPending(node) || IsFullGprUnknownCall(node, spec)))
            {
                return (method, 0);
            }

            var frame = UnifiedMemoryFacts.OriginSemanticFrame.For(facts, types, method);
            var landed = 0;
            var blocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var block in method.Blocks)
            {
                var statements = block.Statements.ToBuilder();
                var removed = new HashSet<int>();
                var changed = false;
                for (var index = 0; index < statements.Count; index++)
                {
                    // 目标未定型的调用（如 8+ 实参的完全共享泛型 ValueTuple`7/.`8..ctor）没有 stack.argument 占位，
                    // 但出参区里紧挨着调用压下去的 [sp+0], [sp+ptr]...（含隐藏的 MethodInfo*）仍由来源引擎精确标出。
                    if (TryLandUnknownCall(statements, index, facts, frame, abi, spec, removed, method.Method.Name))
                    {
                        changed = true;
                        landed++;
                        continue;
                    }

                    if (SemanticExpressionWalk.All(statements[index]).FirstOrDefault(IsPending) is not SemanticExpression.Call call
                        || facts.CallsIn(call.Evidence) is not [var operation]
                        || frame.OutgoingStoresBelowBlocks(operation) is not { Count: > 0 } stores)
                    {
                        continue;
                    }

                    // 每条存储指令对回它在这一块里、这次调用之前的那一句。
                    var written = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
                    for (var earlier = index - 1; earlier >= 0; earlier--)
                    {
                        if (UnifiedMemoryFacts.OriginSemanticFrame.StoreOperation(facts, statements[earlier]) is { } store
                            && stores.Any(item => ReferenceEquals(item.Store, store)))
                        {
                            written.TryAdd(store, earlier);
                        }
                    }

                    var arguments = call.Arguments;
                    var used = new List<OutgoingStore>();
                    var declared = 0L;
                    var complete = true;
                    for (var position = 0; position < arguments.Length && complete; position++)
                    {
                        if (!StackArgumentBinding.IsPlaceholder(arguments[position], out var offset, out var size, out var tailCall))
                        {
                            continue;
                        }

                        declared = Math.Max(declared, offset + (long)size);
                        var hit = stores.FirstOrDefault(item => item.Offset == offset && item.Width == size);
                        if (tailCall
                            || hit.Store is null
                            || !written.TryGetValue(hit.Store, out var at)
                            || ValueOf(statements[at], hit.Lane) is not { } value)
                        {
                            complete = false;
                            break;
                        }

                        arguments = arguments.SetItem(position, value);
                        used.Add(hit);
                    }

                    if (!complete || used.Count == 0)
                    {
                        if (s_trace)
                        {
                            Console.Error.WriteLine($"[origin-outgoing?] {method.Method.Name} {call.DisplayName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 出参区 {string.Join(",", stores.Select(item => $"+{item.Offset}:{item.Width}"))} 对不上占位");
                        }

                        continue;
                    }

                    var replacement = call with { Arguments = arguments };
                    // 隐藏的 MethodInfo*（降层按签名算出了它在出参区的位移）说的是这次调用的实例。写下面要收走，写进那一格的值先挂在调用上：
                    // 这时它多半还只是 RGCTX 里读出来的一颗值，等运行时结构认出它是哪个方法 usage 时定（StackArgumentBinding.BindStackPassedInstances）。
                    if (call is { RuntimeMethodStackOffset: { } passedAt, HiddenMethodInfo: null }
                        && stores.FirstOrDefault(item => item.Offset == passedAt && item.Width == pointerSize) is { Store: { } methodStore } methodCell
                        && written.TryGetValue(methodStore, out var methodAt)
                        && ValueOf(statements[methodAt], methodCell.Lane) is { } runtimeMethod)
                    {
                        replacement = replacement with { HiddenMethodInfo = runtimeMethod };
                    }

                    if (replacement.RuntimeMethodStackOffset is null || replacement.HiddenMethodInfo is not null)
                        replacement = replacement with { StackArgumentsBound = true };

                    statements[index] = SemanticExpressionRewrite.Statement(statements[index], node => ReferenceEquals(node, call) ? replacement : node);
                    changed = true;
                    // 用掉的写，和签名之后只为这次调用摆的隐藏实参（MethodInfo* / il2cppRetVal）：整句的每一路都归这次调用的才删。
                    foreach (var (store, at) in written)
                    {
                        if (stores.Where(item => ReferenceEquals(item.Store, store)).All(item => used.Contains(item) || item.Offset >= declared))
                        {
                            removed.Add(at);
                        }
                    }

                    landed++;
                    if (s_trace)
                    {
                        Console.Error.WriteLine($"[origin-outgoing] {method.Method.Name} {call.DisplayName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 栈传实参 {used.Count} 个，去掉写 {written.Count(pair => removed.Contains(pair.Value))} 句");
                    }
                }

                if (!changed)
                {
                    blocks.Add(block);
                    continue;
                }

                blocks.Add(block with { Statements = [.. statements.Where((_, index) => !removed.Contains(index))] });
            }

            return landed == 0 ? (method, 0) : (SemanticReachability.WithBlocks(method, blocks), landed);
        }

        /// <summary>还带着栈传实参占位的调用。</summary>
        private static bool IsPending(SemanticExpression expression) =>
            expression is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call);

        /// <summary>占满整型实参寄存器的未定名调用：多余实参（含共享泛型的隐藏 MethodInfo*）按 ABI 走栈。</summary>
        private static bool IsFullGprUnknownCall(SemanticExpression expression, TargetAbiSpec spec) =>
            spec.IntArgumentRegisters.Count > 0
            && expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Operation: null,
                Arguments.Length: var length
            } intrinsic
            && length >= spec.IntArgumentRegisters.Count + (intrinsic.Name == "call.indirect" ? 1 : 0);

        private static bool TryLandUnknownCall(
            ImmutableArray<SemanticStatement>.Builder statements,
            int index,
            OriginFacts facts,
            FrameContents frame,
            TargetAbiDescriptor abi,
            TargetAbiSpec spec,
            HashSet<int> removed,
            string methodName)
        {
            var pointerSize = abi.PointerSize;
            var gprCount = spec.IntArgumentRegisters.Count;
            var statement = statements[index];
            var call = statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic value } => value,
                SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic value } => value,
                _ => null
            };
            if (call is null
                || !IsFullGprUnknownCall(call, spec)
                || facts.CallsIn(call.Evidence) is not [var operation]
                || frame.OutgoingStoresBelowBlocks(operation) is not { Count: > 0 } stores)
            {
                return false;
            }

            var written = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
            for (var earlier = index - 1; earlier >= 0; earlier--)
            {
                if (UnifiedMemoryFacts.OriginSemanticFrame.StoreOperation(facts, statements[earlier]) is { } store
                    && stores.Any(item => ReferenceEquals(item.Store, store)))
                {
                    written.TryAdd(store, earlier);
                }
            }

            var tail = ImmutableArray.CreateBuilder<SemanticExpression>();
            var used = new List<OutgoingStore>();
            for (var offset = 0L; ; offset += pointerSize)
            {
                var hit = stores.FirstOrDefault(item => item.Offset == offset && item.Width == pointerSize);
                if (hit.Store is null
                    || !written.TryGetValue(hit.Store, out var at)
                    || ValueOf(statements[at], hit.Lane) is not { } value)
                {
                    break;
                }

                tail.Add(value);
                used.Add(hit);
            }

            if (tail.Count == 0)
            {
                return false;
            }

            var gprSet = new HashSet<string>(spec.IntArgumentRegisters, StringComparer.OrdinalIgnoreCase);
            var insertAt = gprCount;
            if (!call.ArgumentRegisters.IsDefaultOrEmpty && call.ArgumentRegisters.Length == call.Arguments.Length)
            {
                var lastGpr = -1;
                for (var i = 0; i < call.ArgumentRegisters.Length; i++)
                {
                    var reg = call.ArgumentRegisters[i];
                    var canonical = abi.CanonicalArgumentRegister(reg) ?? reg;
                    if (gprSet.Contains(reg) || gprSet.Contains(canonical))
                    {
                        lastGpr = i;
                    }
                }

                if (lastGpr < gprCount - 1)
                {
                    return false;
                }

                insertAt = lastGpr + 1;
            }

            var nextArgs = call.Arguments.InsertRange(insertAt, tail);
            var nextRegs = call.ArgumentRegisters;
            if (!nextRegs.IsDefaultOrEmpty && nextRegs.Length == call.Arguments.Length)
            {
                var stackRegs = ImmutableArray.CreateBuilder<string>(tail.Count);
                for (var i = 0; i < tail.Count; i++)
                {
                    stackRegs.Add($"stack+{i * pointerSize}");
                }

                nextRegs = nextRegs.InsertRange(insertAt, stackRegs);
            }

            var replacement = call with { Arguments = nextArgs, ArgumentRegisters = nextRegs };
            statements[index] = statement switch
            {
                SemanticStatement.Assign assign => assign with { Value = replacement },
                SemanticStatement.Expression expression => expression with { Value = replacement },
                _ => statement
            };
            foreach (var (store, at) in written)
            {
                if (stores.Where(item => ReferenceEquals(item.Store, store)).All(used.Contains))
                {
                    removed.Add(at);
                }
            }

            if (s_trace)
            {
                Console.Error.WriteLine($"[origin-outgoing-unknown] {methodName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 挂上栈传实参 {tail.Count} 个，去掉写 {written.Count(pair => removed.Contains(pair.Value))} 句");
            }

            return true;
        }

        /// <summary>这句写的第 <paramref name="lane"/> 路写下去的值（降层记了值的个数的才认）。</summary>
        private static SemanticExpression? ValueOf(SemanticStatement statement, int lane) =>
            statement is SemanticStatement.StoreIntrinsic { KnownAddressStart: { } values, Arguments: var arguments }
            && lane >= 0
            && lane < values
            && lane < arguments.Length
                ? arguments[lane]
                : null;
    }

    /// <summary>
    /// 溢出到帧上再读回的值就是存进去的那颗（docs/ORIGIN_ENGINE.md §8.2 的「存储值是别的 SSA 值的读」）。
    ///
    /// 事实来自帧模型：这次读执行之前，那几个字节上唯一到达的定义是一条存储指令、范围正好、存的是一颗同样宽的 SSA 值。
    /// 唯一到达 ⇒ 那条存储支配这次读（否则入口内容也到得了）；值的定义支配存储 ⇒ 读的时候那颗 SSA 值还是存进去的那一次。
    /// 语义层由一颗局部承载它：存储那一句写下去的操作数正是那颗值的局部，而且这颗局部全方法只赋值一次——读就换成它。
    ///
    /// 为什么放在降层刚出来的地方：SSA 构造时能提升的栈格（<c>StackReloadForwarding</c>）早就没有读回了；剩下的是提升不了的帧
    /// ——有 alloca 的方法（完全共享泛型的方法全是）、带栈保护的、取过地址的。那里 klass / MethodInfo / RGCTX 指针、块指针、大小都是存一次、
    /// 用时读回，后面的每一趟（运行时结构、值模型、调用绑定）看到的都是一颗说不清的 <c>load.unknown(sp + N)</c>，要等某一趟槽转发跑过才认得——
    /// 于是有了「运行时结构那一趟必须在每次槽转发之后各跑一遍」。这里按事实一次换掉，谁先跑都一样。
    /// 只换读，不动写：没人读的写由原来的死写清理去掉。
    /// </summary>
    private static class SpillReloadLander
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (OriginScope.Current is not { } facts
                || OriginScope.CurrentTypes is not { } types
                || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(IsRead))
            {
                return (method, 0);
            }

            var frame = UnifiedMemoryFacts.OriginSemanticFrame.For(facts, types, method);
            if (!frame.IsUsable)
            {
                return (method, 0);
            }

            var nodes = new OriginFrameNodes(facts, method, frame);
            // 存储指令 → 写它的那一句（同一条指令对上两句的不认）。
            var written = new Dictionary<SsaOperation, SemanticStatement.StoreIntrinsic?>(ReferenceEqualityComparer.Instance);
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic store && UnifiedMemoryFacts.OriginSemanticFrame.StoreOperation(facts, store) is { } operation)
                {
                    written[operation] = written.ContainsKey(operation) ? null : store;
                }
            }

            var landed = 0;
            var result = SemanticExpressionMap.Map(method, expression =>
            {
                if (!IsRead(expression)
                    || nodes.Read(expression) is not var (position, start, end)
                    || frame.ReachingAt(position, start, end) is not [{ Kind: FrameDefinitionKind.Store, Operation: { } source, Value: { } stored } only]
                    || only.Start != start
                    || only.End != end
                    || !facts.Method.Values.TryGetValue(stored, out var described)
                    || described.Width != 8 * (end - start)
                    || !IsScalarWord(facts, types, stored)
                    || !written.TryGetValue(source, out var statement)
                    || statement is not { KnownAddressStart: { } values }
                    || facts.SiteOfOperation(source) is not { } site
                    || site.Values.IndexOf(stored) is not (>= 0 and var lane)
                    || lane >= values
                    || statement.Arguments[lane] is not SemanticExpression.Local carrier
                    || !OriginScope.TryValue(carrier, out _, out var carried)
                    || carried != stored
                    || nodes.Assignments.GetValueOrDefault(carrier.Id) != 1
                    // 读出来的那颗值也得同样宽（`ldr w8` 读一格 8 字节的写的低半不在此列）。
                    || facts.SiteOfOperation(position) is not { } read
                    || read.Values.Any(value => facts.Method.Values.TryGetValue(value, out var loaded) && loaded.Width != described.Width))
                {
                    return expression;
                }

                landed++;
                if (s_trace)
                {
                    Console.Error.WriteLine($"[origin-reload] {method.Method.Name} [SP0{start:+#;-#;+0}]:{end - start} ⇐ {carrier.PreferredName}#{carrier.Id}");
                }

                return carrier;
            });
            return landed == 0 ? (method, 0) : (result, landed);
        }

        private static bool IsRead(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" };

        /// <summary>
        /// 存进去的那颗值本身就是一个寄存器字那么大的标量：运行时结构的指针或它里面的一格（klass / MethodInfo / RGCTX 表项、大小、标志）、
        /// 栈上的地址（运行期栈块的指针）、指进对象里的地址、托管引用 / 指针 / 整数 / 浮点 / 枚举、常数。
        /// 值类型的一段字节不是（<c>ldr x9, [静态存储块]</c> 读出 Vector3 的前 8 字节，接着 <c>str x9, [sp, #0x30]</c>）：那一格是一颗结构体变量的一部分，
        /// 整颗的拷贝由帧变量那一层按内存认；按片转发之后那一层看到的只剩几颗说不清的寄存器字（Cinemachine CameraState.Default 的对象初始化器散成逐字段赋值，
        /// Lerp 留下裸读）。说不出是什么的（算出来的浮点、没解出的调用结果）也不转发，留给帧变量。
        /// </summary>
        private static bool IsScalarWord(OriginFacts facts, OriginTypes types, SsaValueId value)
        {
            var form = types.Through(facts.FormOf(value));
            if (form.IsConstant || facts.Classify(form).Kind is AddressKind.Frame or AddressKind.StackRegion)
            {
                return true;
            }

            if (!form.TrySingleRoot(out var root, out var offset))
            {
                return false;
            }

            var type = types.TypeOf(root);
            if (type.Runtime is not null)
            {
                return true;
            }

            if (type.Type is { } managed)
            {
                // 对象引用 + 位移是指进对象里的地址；别的标量得是整颗（位移 0）。
                return managed is TypeConstraint.ManagedReference
                    || offset == 0 && managed is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;
            }

            // 运行时结构里的一格（大小、标志——画像里没给名字的成员）：地址的根是运行时结构。静态存储块里放的是托管值，按字段的类型说（上面），说不出的不算。
            return offset == 0
                && root.Kind == OriginRootKind.Memory
                && facts.LoadOf(root.Value) is { } site
                && facts.Classify(types.Through(site.Address)) is { Kind: AddressKind.Rooted, Base: var holder }
                && types.TypeOf(holder).Runtime is { } owner
                && owner is not (RuntimeKind.StaticStorage or RuntimeKind.ValuePointer);
        }
    }

    /// <summary>
    /// 帧上的读落到它读到的值上（docs/ORIGIN_ENGINE.md §8，帧模型接管的第一步）。
    ///
    /// 事实来自帧模型（<see cref="FrameContents"/>）：这次读执行之前，那几个字节上唯一到达的定义是一条存储指令、范围正好——读到的就是存进去的那颗值。
    /// 这一步只落「那颗值的线性形正好是一颗入口值」的：this、整颗占一颗寄存器的形参、隐藏的 MethodInfo（降层对入口值的命名，见
    /// <see cref="OriginScope.BindEntry"/>）。入口值在整个方法里不变，落成它的结点在任何位置都成立；别的值（要靠语义局部承载）留给后面的步骤。
    ///
    /// 两种读：
    /// <list type="bullet">
    /// <item>宿主方法自己的读：结点的证据对上机器 SSA 里唯一一处帧上的读（地址线性形与那处访存一致），位置就是那条指令。</item>
    /// <item>并进来的原生被调函数体里的读（FinallyHelper / Fault 的 lambda 经捕获的指针读宿主的局部）：它们在那条调用指令执行期间读宿主的帧，
    /// 位置按调用指令算——前提是读发生在被调函数自己的任何写、任何调用之前（之后帧可能已被它改过）。地址由实参代进来的宿主帧地址和读回来的地址逐层算，
    /// 不看写法：<c>*(*捕获格)</c> 先在帧上读出被捕获局部的地址（存进去的那颗值是 <c>入口 sp + c</c>），再读那一格。</item>
    /// </list>
    ///
    /// 以前这类读由按写法认的几趟分头处理（FrameAddressSlotFolding、帧变量恢复、槽转发），认不出的写法留成 <c>load.unknown</c>；
    /// 被并进来的尾调用以前又被整句丢掉（结果没人读），这些读连同调用一起消失——调用留下来之后，完全共享迭代器的 fault lambda
    /// 里 <c>*捕获的 method</c> 一路没人认，状态机折不回去。
    /// </summary>
    private static class InlinedFrameReadLander
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        private static readonly IReadOnlyDictionary<int, SsaOperation> s_none = new Dictionary<int, SsaOperation>();

        public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IReadOnlyDictionary<int, SsaOperation>? inlinedAt = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (OriginScope.Current is not { } facts
                || OriginScope.CurrentTypes is not { } types
                || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(IsRead))
            {
                return (method, 0);
            }

            var frame = UnifiedMemoryFacts.OriginSemanticFrame.For(facts, types, method);
            return frame.IsUsable ? new Session(method, facts, frame, inlinedAt ?? s_none).Run() : (method, 0);
        }

        private static bool IsRead(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" };

        private static bool IsAccess(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" };

        private sealed class Session(SemanticMethod method, OriginFacts facts, FrameContents frame, IReadOnlyDictionary<int, SsaOperation> inlinedAt)
        {
            private readonly TargetAbiDescriptor _abi = TargetAbiDescriptor.For(method.Abi);
            private readonly Dictionary<int, int> _assignments = [];
            private readonly HashSet<int> _assignedParameters = [];

            private readonly OriginFrameNodes _nodes2 = new(facts, method, frame);

            /// <summary>经指针的写改成字面上的帧访问之后的那一句。</summary>
            private readonly Dictionary<(int Block, int Index), SemanticStatement.StoreIntrinsic> _stores = [];
            private (SemanticExpression.Local Base, long Offset)? _frameBase;
            private bool _frameBaseKnown;

            /// <summary>并进来的体里只赋值一次的局部 → 它的值的线性形（按调用点的帧内容算出来的）。</summary>
            private readonly Dictionary<int, LinearForm> _known = [];

            /// <summary>并进来的体里的成对读令牌 → 调用指令、读的帧位移（两路各 8 字节）。</summary>
            private readonly Dictionary<int, (SsaOperation Site, long Offset)> _pairs = [];

            private readonly Dictionary<(int Block, int Index), Dictionary<string, SemanticExpression>> _nodes = [];
            private readonly Dictionary<(int Block, int Index), SemanticExpression> _values = [];
            private int _landed;

            public (SemanticMethod Method, int Landed) Run()
            {
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    if (statement is not SemanticStatement.Assign assign)
                    {
                        continue;
                    }

                    switch (assign.Target)
                    {
                        case SemanticExpression.Local local:
                            _assignments[local.Id] = _assignments.GetValueOrDefault(local.Id) + 1;
                            break;
                        case SemanticExpression.Parameter parameter:
                            _assignedParameters.Add(parameter.Index);
                            break;
                    }
                }

                foreach (var block in method.Blocks)
                {
                    if (inlinedAt.ContainsKey(block.Id))
                    {
                        continue;
                    }

                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        Host(block.Id, index, block.Statements[index]);
                    }
                }

                Inlined();
                if (_landed == 0)
                {
                    return (method, 0);
                }

                var blocks = new List<SemanticBlock>(method.Blocks.Count);
                foreach (var block in method.Blocks)
                {
                    var statements = block.Statements;
                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        var statement = block.Statements[index];
                        if (_stores.TryGetValue((block.Id, index), out var direct))
                        {
                            statement = direct;
                        }

                        if (_nodes.TryGetValue((block.Id, index), out var nodes))
                        {
                            statement = SemanticExpressionMap.Map(statement, expression =>
                                expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                                && nodes.TryGetValue(SemanticDump.Expression(expression), out var replacement)
                                    ? replacement
                                    : expression);
                        }

                        if (_values.TryGetValue((block.Id, index), out var value) && statement is SemanticStatement.Assign assign)
                        {
                            statement = assign with { Value = value };
                        }

                        if (!ReferenceEquals(statement, block.Statements[index]))
                        {
                            statements = statements.SetItem(index, statement);
                        }
                    }

                    blocks.Add(ReferenceEquals(statements, block.Statements) ? block : block with { Statements = statements });
                }

                if (s_trace)
                {
                    Console.Error.WriteLine($"[origin-frame-read] {method.Method} landed={_landed}");
                }

                return (SemanticReachability.WithBlocks(method, blocks), _landed);
            }

            /// <summary>宿主自己的读：结点 → 读指令与读到的字节（<see cref="OriginFrameNodes"/>）→ 那几个字节上唯一到达的存储值。</summary>
            private void Host(int block, int index, SemanticStatement statement)
            {
                HashSet<SemanticExpression>? covered = null;
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (covered is not null && covered.Contains(expression))
                    {
                        continue;
                    }

                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound_part" }
                        && _nodes2.Read(expression) is var (position, start, end)
                        && frame.StoredValueAt(position, start, end) is { } value
                        && Name(value) is { } named)
                    {
                        Register(block, index, expression, named);
                        // 里面的结点随它一起换掉，不再单独认。
                        covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                        covered.UnionWith(SemanticExpressionWalk.All(expression));
                    }
                    else if (expression is SemanticExpression.RuntimeIntrinsic through && IsAccess(through) && Direct(through) is { } literal)
                    {
                        // 经指针的读，指针必然等于某个帧地址：写成字面上的帧访问（读的字节、位置都不变），后面按 sp+N 认格子的各趟才看得见它读的是哪一格。
                        Register(block, index, expression, literal);
                        covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                        covered.UnionWith(SemanticExpressionWalk.All(expression));
                    }
                }

                // 经指针的写同理：地址那几个实参换成字面上的帧地址。
                if (statement is SemanticStatement.StoreIntrinsic { KnownAddressStart: { } addressAt } store
                    && store.Arguments.Length - addressAt is 1 or 2
                    && OriginScope.FormOf(store.Arguments[addressAt]) is { } basePointer
                    && (store.Arguments.Length - addressAt == 1
                        ? basePointer
                        : SemanticConstants.TryInt64(store.Arguments[addressAt + 1], out var displacement)
                            ? basePointer.Offset(displacement)
                            : null) is { } pointer
                    && facts.Classify(pointer).Kind != AddressKind.Frame
                    && frame.ExactAddress(pointer) is { } storedAt
                    && FrameAddress(storedAt, store.Evidence) is { } address)
                {
                    _stores[(block, index)] = store with { Arguments = [.. store.Arguments.Take(addressAt), .. address] };
                    _landed++;
                }

                // `x8 = 令牌`：令牌局部直接赋给一颗寄存器局部，那颗局部正好是那次读的第 0 路输出时，它就是第 0 路。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source }
                    && _nodes2.FirstLane(target, source) is var (at, low, high)
                    && frame.StoredValueAt(at, low, high) is { } first
                    && Name(first) is { } whole0)
                {
                    _values[(block, index)] = whole0;
                    _landed++;
                }
            }

            /// <summary>
            /// 经指针的读（结点的地址不是字面上的帧地址、却必然等于某个帧地址——指针是几路相同帧地址的汇合、从只存过那个地址的帧格里读回来的）
            /// 写成字面上的帧访问 <c>load(基址[, 位移])</c>。只换地址：读的是同样的字节，求值的位置不动。
            /// </summary>
            private SemanticExpression? Direct(SemanticExpression.RuntimeIntrinsic load) =>
                _nodes2.Address(load) is { } address
                && facts.Classify(address).Kind != AddressKind.Frame
                && frame.ExactAddress(address) is { } target
                && FrameAddress(target, load.Evidence) is { } literal
                    ? load with { Arguments = literal }
                    : null;

            /// <summary>帧地址 <c>入口 sp + target</c> 的字面写法：<c>(基址[, 位移])</c>，基址取方法里字面上的帧访问最常用的那颗。</summary>
            private System.Collections.Immutable.ImmutableArray<SemanticExpression>? FrameAddress(long target, Evidence.EvidenceSet evidence)
            {
                if (FrameBase() is not var (local, offset))
                {
                    return null;
                }

                var displacement = target - offset;
                return displacement == 0
                    ? [local]
                    : [local, new SemanticExpression.Constant(displacement, new TypeConstraint.Integer(_abi.PointerBits, Signedness.Unknown, evidence), evidence)];
            }

            /// <summary>
            /// 入口块里只赋值一次、值正好是 <c>入口 sp + k</c> 的局部（序言之后的 sp、帧指针）里，被用得最多的那颗：
            /// 字面上的帧访问都拿它当基址，按 sp+N 认格子的各趟认的也是它。
            /// </summary>
            private (SemanticExpression.Local Base, long Offset)? FrameBase()
            {
                if (_frameBaseKnown)
                {
                    return _frameBase;
                }

                _frameBaseKnown = true;
                var candidates = new Dictionary<int, (SemanticExpression.Local Local, long Offset)>();
                foreach (var statement in method.Blocks.FirstOrDefault(block => block.Id == method.EntryBlockId)?.Statements ?? [])
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                        && _assignments.GetValueOrDefault(local.Id) == 1
                        && OriginScope.FormOf(local) is { } form
                        && facts.Classify(form) is { Kind: AddressKind.Frame, Offset: var offset })
                    {
                        candidates[local.Id] = (local, offset);
                    }
                }

                if (candidates.Count == 0)
                {
                    return null;
                }

                var uses = new Dictionary<int, int>();
                foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
                {
                    if (expression is SemanticExpression.Local used && candidates.ContainsKey(used.Id))
                    {
                        uses[used.Id] = uses.GetValueOrDefault(used.Id) + 1;
                    }
                }

                var best = candidates.Keys.OrderByDescending(id => uses.GetValueOrDefault(id)).ThenBy(id => id).First();
                return _frameBase = candidates[best];
            }

            /// <summary>
            /// 这颗 SSA 值在语义层叫什么：线性形正好是一颗入口值（经寄存器抄来抄去都一样），降层给它起过名（this / 形参 / MethodInfo），
            /// 宽度是整颗寄存器、或正好是那个形参自己的宽度（<c>int</c> 形参的低 32 位）。方法里给这个形参赋过值的不落（结点不再只指入口值）。
            /// </summary>
            private SemanticExpression? Name(SsaValueId value)
            {
                var form = facts.FormOf(value);
                if (!form.TrySingleRoot(out var root, out var offset)
                    || offset != 0
                    || root.Kind != OriginRootKind.Entry
                    || OriginScope.EntryExpression(root.Value) is not { } expression
                    || !facts.Method.Values.TryGetValue(root.Value, out var entry))
                {
                    return null;
                }

                if (form.Width != entry.Width && form.Width != Bits(expression.Type, _abi.PointerBits))
                {
                    return null;
                }

                return expression is SemanticExpression.Parameter parameter && _assignedParameters.Contains(parameter.Index) ? null : expression;
            }

            private static int Bits(TypeConstraint type, int pointerBits) =>
                type switch
                {
                    TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerBits,
                    TypeConstraint.Integer { Width: var bits } => bits,
                    TypeConstraint.Float { Width: var bits } => bits,
                    TypeConstraint.Enum { Underlying.Width: var bits } => bits,
                    _ => 0
                };

            private void Register(int block, int index, SemanticExpression node, SemanticExpression replacement)
            {
                if (!_nodes.TryGetValue((block, index), out var nodes))
                {
                    _nodes[(block, index)] = nodes = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
                }

                // 按写法记：改写是自底向上重建的，结点对象换了；同一句里写法相同的读是同一次读的同一路，值相同。
                if (nodes.TryAdd(SemanticDump.Expression(node), replacement))
                {
                    _landed++;
                }
            }

            /// <summary>
            /// 并进来的被调函数体：按块的先后（体无环）逐句走，记住每颗只赋值一次的局部的值的线性形；「干净」= 从体的入口到这一句之前，
            /// 被调函数自己没有写过内存、没有调用过别的函数——这时它读到的宿主帧就是那条调用指令执行之前的帧。
            /// </summary>
            private void Inlined()
            {
                if (inlinedAt.Count == 0)
                {
                    return;
                }

                var blocks = method.Blocks.Where(block => inlinedAt.ContainsKey(block.Id)).ToDictionary(block => block.Id);
                var predecessors = blocks.Keys.ToDictionary(id => id, _ => new List<int>());
                foreach (var block in blocks.Values)
                {
                    foreach (var successor in SemanticReachability.StatementSuccessors(block))
                    {
                        if (predecessors.TryGetValue(successor, out var list) && ReferenceEquals(inlinedAt[successor], inlinedAt[block.Id]))
                        {
                            list.Add(block.Id);
                        }
                    }
                }

                // 前驱都走过了才走这一块（体无环；真有环的剩下那些按「不干净」处理，只是落不了地）。
                var cleanAfter = new Dictionary<int, bool>();
                var pending = blocks.Keys.Order().ToList();
                while (pending.Count > 0)
                {
                    var ready = pending.FirstOrDefault(id => predecessors[id].All(cleanAfter.ContainsKey), -1);
                    var id = ready >= 0 ? ready : pending[0];
                    pending.Remove(id);
                    var clean = ready >= 0 && predecessors[id].All(predecessor => cleanAfter[predecessor]);
                    var block = blocks[id];
                    var site = inlinedAt[id];
                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        var statement = block.Statements[index];
                        var effects = Effects(statement);
                        // 这一句里的读都在它自己的那一处写 / 调用之前求值；一句里有两处以上说不清先后，不认。
                        Body(id, index, statement, clean && effects <= 1 ? site : null);
                        clean &= effects == 0;
                    }

                    cleanAfter[id] = clean;
                }
            }

            private static int Effects(SemanticStatement statement)
            {
                var count = statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Assign { Target: not SemanticExpression.Local } ? 1 : 0;
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] })
                    {
                        count++;
                    }
                }

                return count;
            }

            /// <param name="reads">这一句里的读按哪条调用指令的位置问帧模型；为空表示这一句不干净，只能用已经记下的值。</param>
            private void Body(int block, int index, SemanticStatement statement, SsaOperation? reads)
            {
                HashSet<SemanticExpression>? covered = null;
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (covered is not null && covered.Contains(expression))
                    {
                        continue;
                    }

                    // 单颗 8 字节的读；成对读的一路只认直接赋给 64 位通用寄存器局部的（见下），不在这里认。
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        && Read(load, reads) is { } value
                        && Name(value) is { } named)
                    {
                        Register(block, index, expression, named);
                        covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                        covered.UnionWith(SemanticExpressionWalk.All(expression));
                    }
                }

                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    || _assignments.GetValueOrDefault(target.Id) != 1)
                {
                    return;
                }

                // 成对读（指针双路）的令牌。
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: var pairWidth } pair
                    && pairWidth == _abi.PointerSize * 2
                    && reads is not null
                    && Address(pair, reads) is { } address
                    && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset })
                {
                    _pairs[target.Id] = (reads, offset);
                    return;
                }

                // 令牌的一路赋给通用寄存器局部：那颗局部就是那指针宽度的一格。
                var lane = target.PreferredName is { } preferred
                    && _abi.TryClassifyRegister(preferred, out var regInfo)
                    && regInfo.Domain == AbiRegisterDomain.Integer
                    ? assign.Value switch
                    {
                        SemanticExpression.Local token when _pairs.ContainsKey(token.Id) => Lane(token.Id, 0),
                        SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local token, SemanticExpression.Constant part] }
                            when _pairs.ContainsKey(token.Id) && SemanticConstants.TryInt64(part, out var number) && number is 0 or 1 => Lane(token.Id, (int)number),
                        _ => null
                    }
                    : null;
                if (lane is { } stored)
                {
                    Remember(target.Id, facts.FormOf(stored));
                    if (Name(stored) is { } named)
                    {
                        _values[(block, index)] = named;
                        _landed++;
                    }

                    return;
                }

                if (Value(assign.Value, reads) is { } form)
                {
                    Remember(target.Id, form);
                }
            }

            private void Remember(int local, LinearForm form)
            {
                if (form.Width == _abi.PointerBits)
                {
                    _known[local] = form;
                }
            }

            private SsaValueId? Lane(int token, int lane)
            {
                var (site, offset) = _pairs[token];
                var start = offset + lane * (long)_abi.PointerSize;
                return frame.StoredValueAt(site, start, start + _abi.PointerSize);
            }

            /// <summary>并进来的体里一次指针宽读读到的那颗存储值（地址是宿主帧上的一格、位置是调用指令）。</summary>
            private SsaValueId? Read(SemanticExpression.RuntimeIntrinsic load, SsaOperation? reads) =>
                reads is not null
                && load.AccessWidth == _abi.PointerSize
                && Address(load, reads) is { } address
                && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset }
                    ? frame.StoredValueAt(reads, offset, offset + _abi.PointerSize)
                    : null;

            /// <summary>读结点的地址线性形：<c>(基址[, 常数位移])</c>；带下标的问不出。</summary>
            private LinearForm? Address(SemanticExpression.RuntimeIntrinsic load, SsaOperation? reads)
            {
                if (load.Arguments.Length is 0 or > 2 || Value(load.Arguments[0], reads) is not { } form)
                {
                    return null;
                }

                if (load.Arguments.Length == 2)
                {
                    if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                    {
                        return null;
                    }

                    form = form.Offset(displacement);
                }

                return form;
            }

            /// <summary>
            /// 一颗表达式的值的线性形（64 位）：宿主的 SSA 局部、形参、常数、加减；并进来的体里记下的局部、令牌的第 0 路（当地址用就是低 8 字节）；
            /// <paramref name="reads"/> 不为空时还有按那条调用指令的位置读帧读回来的值。问不出为空。
            /// </summary>
            private LinearForm? Value(SemanticExpression expression, SsaOperation? reads)
            {
                switch (expression)
                {
                    case SemanticExpression.Local local when _known.TryGetValue(local.Id, out var known):
                        return known;
                    case SemanticExpression.Local local when _pairs.ContainsKey(local.Id):
                        return Lane(local.Id, 0) is { } first ? Wide(facts.FormOf(first), _abi.PointerBits) : null;
                    case SemanticExpression.Local or SemanticExpression.Parameter:
                        return OriginScope.FormOf(expression);
                    case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits):
                        return LinearForm.Const(bits, _abi.PointerBits);
                    case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                    {
                        var left = Value(binary.Left, reads);
                        var right = Value(binary.Right, reads);
                        return left is null || right is null ? null : binary.Operator == "+" ? left.Plus(right) : left.Minus(right);
                    }

                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load when reads is not null:
                        return Read(load, reads) is { } value ? Wide(facts.FormOf(value), _abi.PointerBits) : null;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: var pairWidth } pair
                        when pairWidth == _abi.PointerSize * 2 && reads is not null:
                        return Address(pair, reads) is { } address
                            && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset }
                            && frame.StoredValueAt(reads, offset, offset + _abi.PointerSize) is { } low
                                ? Wide(facts.FormOf(low), _abi.PointerBits)
                                : null;
                    default:
                        return null;
                }

                static LinearForm? Wide(LinearForm form, int pointerBits) => form.Width == pointerBits ? form : null;
            }
        }
    }

    /// <summary>
    /// 入口栈上的读落到栈传形参上（docs/ORIGIN_ENGINE.md ③，帧模型 M4 的入参区一段）。
    ///
    /// 事实（AAPCS64 §6.8.2）：寄存器用完之后的实参按声明次序摆在调用方的出参区，被调方入口时它们就在 <c>入口 sp</c> 往上。
    /// 所以地址的线性形是 <c>入口 sp + c</c>（c ≥ 0）的读，读的是位移 c 上那个栈传形参的字节：整颗读就是形参本身，
    /// 读其中一段就是它在那个位移上的字段（<c>Vector3 p3</c> 整颗在栈上时 <c>[入口 sp + 20]</c> 是 <c>p3.y</c>）。
    /// 间接传的大结构体家里放的是副本地址，读出来的那颗值由 <see cref="OriginTypes"/> 定成「指向这个形参的值指针」，访问路径照常解，不在这里改写。
    ///
    /// 地址怎么算出来的（直接 <c>[sp, #n]</c>、开帧之后的 <c>[新 sp, #帧大小 + n]</c>、先 <c>add x8, sp, #n</c> 再经 x8 读、经帧指针读）在线性形里都是同一个 c，
    /// 不认形状。旧的 IncomingStackArgumentFolding 按几种写法认，认不出的写法以前留成 <c>load.unknown(default(long) + 20)</c>
    /// （g2 Cinemachine SplineHelpers.BezierTangent3）。这一趟排在语义阶段末尾，只收旧层剩下的。
    /// </summary>
    private static class EntryStackArgumentLander
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
            {
                return (method, 0);
            }

            AccessPathResolver? resolver = null;
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
            var landed = 0;
            var result = SemanticExpressionMap.Map(method, expression =>
            {
                if (expression is SemanticExpression.Call call)
                {
                    return LandByRefCallOperands(call, facts, types, lookup, method, ref resolver, ref landed);
                }

                if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, ..] } load
                    || load.Arguments.Length > 2
                    || OriginScope.FormOf(address) is not { } form)
                {
                    return expression;
                }

                if (load.Arguments.Length == 2)
                {
                    if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                    {
                        return expression;
                    }

                    form = form.Offset(displacement);
                }

                var size = load.AccessWidth > 0 ? load.AccessWidth : Bytes(load.Type, pointerSize);
                if (size <= 0
                    || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: >= 0 and var offset }
                    || types.StackHomeCovering(offset, size) is not { Indirect: false } home)
                {
                    return expression;
                }

                var parameter = home.Parameter;
                var value = Whole(parameter, home.Inner, size, lookup, method, load.Evidence, pointerSize)
                    ?? Part(parameter, home.Inner, size, resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType, pointerSize), load.Evidence, pointerSize);
                if (value is null)
                {
                    return expression;
                }

                landed++;
                return value;
            });
            if (landed > 0 && s_trace)
            {
                Console.Error.WriteLine($"[origin-stack-argument] {method.Method} landed={landed}");
            }

            return (landed > 0 ? result : method, landed);
        }

        /// <summary>
        /// 栈传形参按 <c>ref</c> / <c>out</c> 或值类型实例接收者传给下游调用时（AAPCS64 §6.8.2）：
        /// 调用点传进去的是 <c>入口 sp + c</c>（非间接栈家本身的地址），落回对应的形参存储或其字段。
        /// </summary>
        private static SemanticExpression.Call LandByRefCallOperands(
            SemanticExpression.Call call,
            OriginFacts facts,
            OriginTypes types,
            IInstanceFieldLookup lookup,
            SemanticMethod method,
            ref AccessPathResolver? resolver,
            ref int landed)
        {
            var receiver = call.Receiver;
            var changed = false;
            if (receiver is not null
                && call.Method is { DeclaringType: var owner }
                && lookup.IsValueType(owner) == true
                && TryLandByRefAddress(
                    receiver,
                    new TypeConstraint.ManagedValue(owner, receiver.Evidence),
                    facts,
                    types,
                    lookup,
                    method,
                    ref resolver) is { } landedReceiver)
            {
                receiver = landedReceiver;
                landed++;
                changed = true;
            }

            var arguments = call.Arguments;
            if (!call.ParameterTypes.IsDefaultOrEmpty && !arguments.IsDefaultOrEmpty)
            {
                System.Collections.Immutable.ImmutableArray<SemanticExpression>.Builder? builder = null;
                var count = Math.Min(arguments.Length, call.ParameterTypes.Length);
                for (var index = 0; index < count; index++)
                {
                    if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
                        && TryLandByRefAddress(arguments[index], TargetTypeOf(byRef, lookup, method.Method.DeclaringType), facts, types, lookup, method, ref resolver) is { } landedArg)
                    {
                        builder ??= arguments.ToBuilder();
                        builder[index] = landedArg;
                        landed++;
                        changed = true;
                    }
                }

                if (builder is not null)
                {
                    arguments = builder.ToImmutable();
                }
            }

            return changed ? call with { Receiver = receiver, Arguments = arguments } : call;
        }

        private static SemanticExpression? TryLandByRefAddress(
            SemanticExpression address,
            TypeConstraint target,
            OriginFacts facts,
            OriginTypes types,
            IInstanceFieldLookup lookup,
            SemanticMethod method,
            ref AccessPathResolver? resolver)
        {
            if (address is SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
                || OriginScope.FormOf(address) is not { } form)
            {
                return null;
            }

            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
            var size = target is TypeConstraint.ManagedValue { Type: var valueType }
                ? lookup.UnboxedInstanceSize(valueType, method.Method.DeclaringType) ?? 0
                : Bytes(target, pointerSize);
            if (size <= 0
                || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: >= 0 and var offset }
                || types.StackHomeCovering(offset, size) is not { Indirect: false } home
                || home.Parameter.Type is TypeConstraint.ManagedByRef)
            {
                return null;
            }

            var parameter = home.Parameter;
            var value = Whole(parameter, home.Inner, size, lookup, method, address.Evidence, pointerSize)
                ?? Part(parameter, home.Inner, size, resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType, pointerSize), address.Evidence, pointerSize);
            return value is not null && ByRefTargetMatches(value.Type, target)
                ? value
                : null;
        }

        private static TypeConstraint TargetTypeOf(
            TypeConstraint.ManagedByRef byRef,
            IInstanceFieldLookup lookup,
            Model.TypeKey context)
        {
            if (byRef.Type is { } key)
            {
                return lookup.IsValueType(key, context) == true
                    ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                    : new TypeConstraint.ManagedReference(key, byRef.Evidence);
            }

            return byRef.ErasedReference
                ? new TypeConstraint.ManagedReference(null, byRef.Evidence)
                : new TypeConstraint.Unknown(byRef.Evidence);
        }

        private static bool ByRefTargetMatches(TypeConstraint actual, TypeConstraint target) =>
            (actual, target) switch
            {
                (_, TypeConstraint.Unknown) => true,
                (TypeConstraint.ManagedValue { Type: var left }, TypeConstraint.ManagedValue { Type: var right }) =>
                    Model.TypeKey.SameDefinition(left, right),
                (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
                (TypeConstraint.Integer { Width: var left }, TypeConstraint.Integer { Width: var right }) => left == right,
                (TypeConstraint.Float { Width: var left }, TypeConstraint.Float { Width: var right }) => left == right,
                (TypeConstraint.Enum { Underlying.Width: var left }, TypeConstraint.Enum { Underlying.Width: var right }) => left == right,
                (TypeConstraint.Enum { Underlying.Width: var left }, TypeConstraint.Integer { Width: var right }) => left == right,
                (TypeConstraint.Integer { Width: var left }, TypeConstraint.Enum { Underlying.Width: var right }) => left == right,
                _ => false
            };

        /// <summary>这段读正好是形参整颗：标量按它自己的宽度（栈格里多出来的字节没有定义），值类型按未装箱的大小。</summary>
        private static SemanticExpression? Whole(
            SemanticParameterModel parameter,
            long inner,
            int size,
            IInstanceFieldLookup lookup,
            SemanticMethod method,
            EvidenceSet evidence,
            int pointerSize = 8)
        {
            if (inner != 0)
            {
                return null;
            }

            var natural = parameter.Type is TypeConstraint.ManagedValue { Type: var owner }
                ? lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType)
                : Bytes(parameter.Type, pointerSize);
            return natural == size
                ? new SemanticExpression.Parameter(parameter.Index, parameter.Name, parameter.Type, evidence)
                : null;
        }

        /// <summary>值类型形参里的一段：那个位移上正好这么宽的字段（往里走到叶子）。对不上字段的不落。</summary>
        private static SemanticExpression? Part(SemanticParameterModel parameter, long inner, int size, AccessPathResolver resolver, EvidenceSet evidence, int pointerSize = 8)
        {
            if (parameter.Type is not TypeConstraint.ManagedValue { Type: var owner })
            {
                return null;
            }

            var storage = new SemanticExpression.Parameter(parameter.Index, parameter.Name, new TypeConstraint.ManagedByRef(owner, evidence), evidence);
            resolver.AccessBytes = size;
            try
            {
                return resolver.Resolve(new Khymics.Decompiler.Semantics.LinearAddress(storage, [], inner), new TypeConstraint.Unknown(evidence), evidence, out _) is { } field
                    && Bytes(field.Type, pointerSize) == size
                        ? field
                        : null;
            }
            finally
            {
                resolver.AccessBytes = 0;
            }
        }

        /// <summary>标量 / 引用的值宽（字节）；值类型、说不清的为 0。</summary>
        private static int Bytes(TypeConstraint type, int pointerSize = 8) =>
            type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
                TypeConstraint.Integer { Width: >= 8 and var bits } => bits / 8,
                TypeConstraint.Integer { Width: 1 } => 1,
                TypeConstraint.Float { Width: var bits } => bits / 8,
                TypeConstraint.Enum { Underlying.Width: >= 8 and var bits } => bits / 8,
                _ => 0
            };
    }
}
