using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 降层期的"lane 一致性"事实：某个值是不是**每条 lane 都等于同一个标量**，是就把那个标量记下来。
///
/// 为什么需要它：clang 把标量算术放进向量寄存器是常态（`dup v0.2s, #1` 出 splat，
/// 后面 `smax/umax/add/mul/scvtf` 都是 lane 级运算），两条 lane 恒等 ⇒ "取第 k 条 lane"
/// 就该折成那个标量。引擎原先只在 HFA 的 lane 路径上认**直接的** splat，中间过一条
/// lane 级运算就断，于是这些读落成 `load.compound_part`（game_2 第一大族、game_3 同族），
/// 语义还是错的（被当成"64 位标量的高半"读，元素类型还被标成 float）。
///
/// 为什么记在"值落地"的时刻：链一旦走到**降层自己造的局部**（帧槽、临时、合成值）就出了
/// SSA 域，事后顺着 id 追不到（实测断点全是 `-1/入口`）。所以事实跟着局部一起落地，
/// 后面读它时直接查表——不依赖 SSA 还认不认得这枚 id。
///
/// 判据只有"定义链 + mnemonic + 寄存器宽度/语义类型"，与脚本、类型名、指令形状、
/// Unity 版本（2020–6000 的 `dup` / lane 运算语义一致）无关。
/// </summary>
internal sealed partial class SemanticLoweringSession
{
    /// <summary>局部 id → "它每条 lane 都等于的那个标量"。</summary>
    private readonly Dictionary<int, SemanticExpression> _knownBroadcasts = [];

    /// <summary>
    /// 局部 id（SSA 值 id 与语句里的局部 id 都记）→ 比字段宽的那次读（<c>ldr d1, [x19, #0x30]</c> 读进两个相邻 float 字段，
    /// 降层按起点解成第一个字段、宽度记在证据里）。它的高 lane 是后面的字段，不是第一个字段的广播。
    /// </summary>
    private readonly Dictionary<int, SemanticExpression.Field> _wideFieldReads = [];

    /// <summary>诊断计数（`IL2CPP_TRACE_LANE=1` 时按方法打印）。</summary>
    private int _broadcastProved;
    private int _broadcastMissed;

    /// <summary>lane 读被折成标量的次数（诊断）。</summary>
    private int _laneFolded;

    /// <summary>"宿主未知 + 偏移 + 用法消歧"给宽访存值定型的次数（诊断）。</summary>
    private int _offsetTypedValues;

    /// <summary>内存事实记录/命中次数（诊断）。</summary>
    private int _memoryFactsStored;
    private int _memoryFactsUsed;

    /// <summary>
    /// 取 lane 的公共入口：先问"这个值是不是每条 lane 同值"，是就返回那个标量。
    /// 两处降层源头（lane 兜底、宽访存按 lane 铺开）共用同一判据。
    /// </summary>
    internal SemanticExpression? FoldLaneRead(SemanticExpression value)
    {
        var broadcast = TryBroadcastValue(value);
        // 广播的来源是几个 SSA 值共用的局部（φ 合并）时不能代：广播记下的是当时的值，读的时候这个局部可能已换值。
        // 循环外算好 dup 存进栈，循环里按槽读回；来源寄存器在循环里又当临时量，代成它读到的就是被改过的值（g3 PathGenerator）。
        if (broadcast is not null && !SemanticExpressionWalk.All(broadcast).OfType<SemanticExpression.Local>().Any(local => IsSharedVariable(local.Id)))
        {
            _laneFolded++;
            return broadcast;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_BROADCAST") == "1"
            && t_broadcastDumps++ < 14)
        {
            Console.Error.WriteLine($"[lane-miss] {DescribeBroadcastChain(value)}");
        }

        return null;
    }

    private static int t_broadcastDumps;

    /// <summary>
    /// 证不出来的那一侧：把值（局部）的定义链打出来，看断在哪一环
    /// （`dup` 缺 lane 号 / 转换的源是 128 位 / 最后落在一枚 load 上）。
    /// </summary>
    private string DescribeBroadcastChain(SemanticExpression value, int depth = 0)
    {
        if (depth > 5)
        {
            return "…";
        }

        if (value is not SemanticExpression.Local local)
        {
            return $"{value.GetType().Name}/{value.Type}";
        }

        var id = Representative(new SsaValueId(local.Id));
        var name = local.PreferredName ?? "-";
        var ssaValue = _source.Values.GetValueOrDefault(id);
        var operation = Definition(id);
        var text = $"{name}#{id.Id}:{ssaValue?.Width ?? -1}/{operation?.Opcode.ToString() ?? "入口"}"
            + $":{operation?.Attributes?.GetValueOrDefault("mnemonic") ?? "-"}"
            + $"({operation?.Attributes?.GetValueOrDefault("operand-text") ?? "-"})";
        if (operation is null || operation.Inputs.IsDefaultOrEmpty)
        {
            return text;
        }

        return text + " ← " + string.Join(
            " , ",
            operation.Inputs.Select(input => DescribeBroadcastChain(
                new SemanticExpression.Local(
                    id.Id,
                    null,
                    new TypeConstraint.Unknown(EvidenceSet.Empty),
                    EvidenceSet.Empty) with { Id = input.Id },
                depth + 1)));
    }

    /// <summary>把一个刚落地的值登记进广播表。值本身不是链上的量就当没这回事。</summary>
    internal void RecordBroadcast(SsaValueId id, SemanticExpression expression)
    {
        var variable = Representative(id).Id;
        if (IsSharedVariable(variable))
        {
            return;
        }

        if (TryBroadcastValue(expression) is { } broadcast)
        {
            _knownBroadcasts[variable] = broadcast;
            _broadcastProved++;
        }
    }

    /// <summary>φ 的目标变量（按合并后的变量号）。</summary>
    private HashSet<int>? _phiTargets;

    /// <summary>
    /// 出 SSA 后不止一处写的变量：φ 的目标（每条入边各写一次），或合并了几个 SSA 版本的变量（<see cref="WebSize"/>）。
    /// 按变量号记的 lane 一致事实只对其中一次写成立，读的时候分不出读到的是哪一次——ScreenSpaceOutline.ComputeComposeRect 的 min 累加器：
    /// 入口那条边写 splat(float.MaxValue)，回边写逐 lane 选出来的新 min，循环后的 `min - pad` 曾被折成 `float.MaxValue - pad`，min 的更新整个丢了。
    /// </summary>
    private bool IsSharedVariable(int id)
    {
        _phiTargets ??= [.. _phiCopies.Values.SelectMany(copies => copies).Select(copy => Representative(copy.Target).Id)];
        return _phiTargets.Contains(id) || WebSize(new SsaValueId(id)) > 1;
    }

    /// <summary>
    /// 按**局部 id** 登记事实（不经过 `Representative`）。
    ///
    /// 降层产出的赋值语句里，目标常常是它自己造的**局部**（帧槽 / 临时 / 合成值），
    /// 而这枚局部的 id 跟 SSA 值 id 不是一回事——事实只按 SSA id 记，后面读这个局部就查不到
    /// （实测断点全是 `-1/入口`）。所以赋值那一刻，**按语句里那个局部的 id** 也记一份。
    /// </summary>
    internal void RecordLocalBroadcast(int localId, SemanticExpression expression)
    {
        if (!IsSharedVariable(localId) && TryBroadcastValue(expression) is { } broadcast)
        {
            _knownBroadcasts[localId] = broadcast;
        }
    }

    /// <summary>
    /// 内存位置 → 存在那里的那个"lane 一致"的标量。
    ///
    /// 键是"**基址值**（SSA 值 id，或帧基寄存器名）+ 位移"：il2cpp 的 C++ 产物里
    /// "把 splat 的向量寄存器写进内存、过一会儿再读回来"极常见（帧槽、对象字段、地址局部都算），
    /// 读回来那枚值在 SSA 上跟写进去的已经没关系了。只按帧槽认会漏掉绝大多数；
    /// 按"同一个基址 + 同一个位移"认，覆盖所有 `str X,[B,#k]` / `ldr Y,[B,#k]` 对。
    ///
    /// **同键再次写入一律覆盖**（值证不出 lane 一致就删键）——内存事实必须能失效，
    /// 不然会拿旧事实去解释新写入的值。
    /// </summary>
    private readonly record struct SlotBroadcastEntry(SemanticExpression Value, int Size);

    /// <summary>内存位置 → 存在那里的那个"lane 一致"的标量及其覆盖字节宽度。</summary>
    private readonly Dictionary<(string Base, long Offset), SlotBroadcastEntry> _slotBroadcasts = [];

    /// <summary>各块出口时的内存事实：只有一个正常前驱的块从这里接着用（见 LowerBlock）。</summary>
    private readonly Dictionary<BlockId, Dictionary<(string Base, long Offset), SlotBroadcastEntry>> _exitBroadcasts = [];

    /// <summary>是否曾把栈指针（SP 派生地址）存进堆或传出过未知范围，一旦发生则跨调用不得保留被逃逸的栈槽广播。</summary>
    private bool _anyStackAddressEscaped;

    /// <summary>
    /// 各前驱出口时都有、而且是同一颗值的事实。有前驱还没降层（回边）、或经异常边过来，就什么也不接。
    /// </summary>
    private IEnumerable<KeyValuePair<(string Base, long Offset), SlotBroadcastEntry>> AgreedPredecessorBroadcasts(SsaBlock block)
    {
        var predecessors = block.Predecessors.Distinct().ToArray();
        var exits = new List<Dictionary<(string Base, long Offset), SlotBroadcastEntry>>(predecessors.Length);
        foreach (var id in predecessors)
        {
            if (!_exitBroadcasts.TryGetValue(id, out var exit)
                || !_source.Blocks.TryGetValue(id, out var predecessor)
                || predecessor.Edges.Any(edge => edge.Target == block.Id && edge.Kind == ControlFlowEdgeKind.Exception))
            {
                return [];
            }

            exits.Add(exit);
        }

        return exits.Count == 0
            ? []
            : exits[0].Where(pair => exits.Skip(1).All(other =>
                other.TryGetValue(pair.Key, out var entry)
                && entry.Size == pair.Value.Size
                && (ReferenceEquals(entry.Value, pair.Value.Value) || entry.Value.Equals(pair.Value.Value)))).ToList();
    }

    /// <summary>
    /// 调用之后：堆上的内存事实一律作废；若本次调用的实参带栈派生地址（ref/out/sret/栈结构指针）
    /// 或此前已有栈地址逃逸到堆，则对应/全部栈槽广播同样作废，绝不把被调方可能改写的栈格当成旧广播！
    /// </summary>
    private void ForgetHeapBroadcasts(SsaOperation? callOperation = null)
    {
        var callEscapesStack = _anyStackAddressEscaped;
        if (!callEscapesStack && callOperation is not null && Analysis.Origins.OriginScope.Current is { } origins)
        {
            foreach (var input in callOperation.Inputs)
            {
                if (IsEntryStackDerived(origins, input))
                {
                    callEscapesStack = true;
                    break;
                }
            }
        }

        if (callEscapesStack)
        {
            _slotBroadcasts.Clear();
            return;
        }

        foreach (var key in _slotBroadcasts.Keys.Where(key => !IsStackPointerBase(key.Base)).ToList())
        {
            _slotBroadcasts.Remove(key);
        }
    }

    private static bool IsEntryStackDerived(Analysis.Origins.OriginFacts origins, SsaValueId value)
    {
        var form = origins.FormOf(value);
        foreach (var (root, coefficient) in form.Terms)
        {
            if (coefficient != 0 && root.Kind == Analysis.Origins.OriginRootKind.EntryStack)
            {
                return true;
            }
        }

        return false;
    }

    private bool IsStackPointerBase(string key) =>
        key == "frame"
        || _abi.IsStackPointerRegister(key)
        || (key.StartsWith("sp:", StringComparison.Ordinal))
        || key.Length > 1
            && key[0] == 's'
            && int.TryParse(key.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture, out var id)
            && _source.Values.TryGetValue(new SsaValueId(id), out var value)
            && _abi.IsStackPointerRegister(value.Variable);

    private bool IsStackDerived(SsaValueId value)
    {
        var visited = new HashSet<int>();
        var current = value;
        for (var depth = 0; depth < 16 && visited.Add(current.Id); depth++)
        {
            if (_source.Values.TryGetValue(current, out var ssa) && _abi.IsStackPointerRegister(ssa.Variable))
            {
                return true;
            }

            if (Definition(current) is not { } def)
            {
                return false;
            }

            if (def.Opcode == MachineOpcode.Copy && def.Inputs.Length == 1)
            {
                current = def.Inputs[0];
                continue;
            }

            if (def.Opcode is MachineOpcode.Add or MachineOpcode.Subtract && ConstantAddendOf(def) is not null)
            {
                current = def.Inputs.FirstOrDefault(input => !(_source.Values.TryGetValue(input, out var v) && v.Constant is not null));
                continue;
            }

            return false;
        }

        return false;
    }

    /// <summary>
    /// 栈槽上的 lane 一致性：`str x8, [sp, #k]` 存进去的是"每条 lane 同值"的标量时，
    /// 之后 `ldr x9, [sp, #k]` 读出来的还是那个标量。
    /// 写入时必须按字节区间失效所有重叠区间（例如 `str q0, [sp, #0x20]` 后写 `str s1, [sp, #0x24]`），
    /// 并同步处理非栈基址别名与 `stp` 第二条 lane；若把栈地址写进堆，则标记栈逃逸。
    /// </summary>
    internal void NoteSlotBroadcast(
        SsaOperation operation,
        SemanticExpression? stored,
        SemanticExpression? secondStored = null)
    {
        var rawSize = AccessSize(operation);
        var isPair = secondStored is not null;
        var writeSize = rawSize > 0
            ? rawSize
            : isPair
                ? (IsQuadRegisterPair(operation) ? 32 : 16)
                : operation.Attributes?.GetValueOrDefault("compound") == "true"
                    ? 16
                    : _abi.PointerSize;

        // 若向非栈地址写入了栈派生指针，后续调用可能经由堆读回该指针并改写栈槽。
        var addressKey = AddressKey(operation);
        if (addressKey is null || !IsStackPointerBase(addressKey.Value.Base))
        {
            if (Analysis.Origins.OriginScope.Current is { } origins)
            {
                var addrIdx = AddressInputIndex(operation);
                for (var i = 0; i < operation.Inputs.Length; i++)
                {
                    if (i != addrIdx && IsEntryStackDerived(origins, operation.Inputs[i]))
                    {
                        _anyStackAddressEscaped = true;
                        break;
                    }
                }
            }
        }

        if (addressKey is not { } key)
        {
            // 未知地址的写若基址源自栈指针或已有栈地址逃逸，必须同时失效栈广播。
            var addrIdx = AddressInputIndex(operation);
            var mayHitStack = _anyStackAddressEscaped
                || (addrIdx >= 0 && addrIdx < operation.Inputs.Length
                    && (IsStackDerived(operation.Inputs[addrIdx])
                        || (Analysis.Origins.OriginScope.Current is { } ori && IsEntryStackDerived(ori, operation.Inputs[addrIdx]))));
            if (mayHitStack)
            {
                _slotBroadcasts.Clear();
            }
            else
            {
                ForgetHeapBroadcasts();
            }

            return;
        }

        var writeStart = key.Offset;
        var writeEnd = writeStart + writeSize;
        var isStackWrite = IsStackPointerBase(key.Base);
        foreach (var existing in _slotBroadcasts.ToList())
        {
            var sameBase = string.Equals(existing.Key.Base, key.Base, StringComparison.Ordinal);
            var existingStart = existing.Key.Offset;
            var existingEnd = existingStart + Math.Max(1, existing.Value.Size);
            var overlaps = sameBase && existingStart < writeEnd && writeStart < existingEnd;
            var mayAliasHeap = !isStackWrite && !IsStackPointerBase(existing.Key.Base);
            if (overlaps || mayAliasHeap)
            {
                _slotBroadcasts.Remove(existing.Key);
            }
        }

        var laneSize = isPair ? Math.Max(1, writeSize / 2) : writeSize;
        if (stored is not null && TryBroadcastValue(stored) is { } broadcast)
        {
            _slotBroadcasts[key] = new SlotBroadcastEntry(broadcast, laneSize);
            _memoryFactsStored++;
        }

        if (secondStored is not null && TryBroadcastValue(secondStored) is { } secondBroadcast)
        {
            _slotBroadcasts[(key.Base, key.Offset + laneSize)] = new SlotBroadcastEntry(secondBroadcast, laneSize);
            _memoryFactsStored++;
        }
    }

    /// <summary>
    /// 读栈槽时把当初存进去的 lane 一致性事实接回来：帧里转一圈（`str` + `ldr`）
    /// 不改变"每条 lane 同值"这个事实，但读宽不能超过当初写入的已证广播宽度。
    /// </summary>
    internal void NoteSlotReload(SsaOperation operation, SemanticExpression target)
    {
        if (AddressKey(operation) is not { } key
            || !_slotBroadcasts.TryGetValue(key, out var entry))
        {
            return;
        }

        var loadSize = AccessSize(operation);
        if (loadSize > 0 && entry.Size > 0 && loadSize > entry.Size)
        {
            return;
        }

        var broadcast = entry.Value;
        _memoryFactsUsed++;
        if (target is SemanticExpression.Local local && !IsSharedVariable(local.Id))
        {
            _knownBroadcasts[local.Id] = broadcast;
        }

        if (operation.Outputs.Length > 0 && Representative(operation.Outputs[0]).Id is var reloaded && !IsSharedVariable(reloaded))
        {
            _knownBroadcasts[reloaded] = broadcast;
        }

        _broadcastProved++;
    }

    /// <summary>
    /// 这次访存的"内存位置"键：**基址值 + 位移**。
    ///
    /// 优先读显式 <c>addressInput</c>（避免 `stp v0, v1, [sp, #off]` 把第二个值寄存器当成基址），
    /// 其次按除 <c>valueInput</c> 之外的地址输入，最后退回帧基寄存器名。
    /// </summary>
    private (string Base, long Offset)? AddressKey(SsaOperation operation)
    {
        long offset;
        if (operation.Attributes?.GetValueOrDefault("displacement") is { } text)
        {
            if (!long.TryParse(
                    text,
                    NumberStyles.Integer,
                    CultureInfo.InvariantCulture,
                    out offset))
            {
                return null;
            }
        }
        else if (TryAttributeInt(operation, "displacement", out var numeric))
        {
            offset = numeric;
        }
        else
        {
            return null;
        }

        var explicitAddress = AddressInputIndex(operation);
        if (explicitAddress >= 0 && explicitAddress < operation.Inputs.Length)
        {
            return CanonicalAddressKey(Representative(operation.Inputs[explicitAddress]), offset);
        }

        // 基址输入：`ValueInput` 给的是"存/取的那个值"，剩下的那个输入就是地址。
        if (operation.Inputs.Length >= 2)
        {
            for (var index = 0; index < operation.Inputs.Length; index++)
            {
                if (index == ValueInputIndex(operation))
                {
                    continue;
                }

                return CanonicalAddressKey(Representative(operation.Inputs[index]), offset);
            }
        }

        return operation.Attributes?.GetValueOrDefault("base-register") is { } register
            ? (_abi.IsStackPointerRegister(register) ? "frame" : register, offset)
            : null;
    }

    private (string Base, long Offset) CanonicalAddressKey(SsaValueId baseId, long offset)
    {
        if (Analysis.Origins.OriginScope.Current is { } origins
            && origins.FormOf(baseId).TrySingleRoot(out var root, out var rootOffset)
            && root.Kind == Analysis.Origins.OriginRootKind.EntryStack)
        {
            return ("frame", rootOffset + offset);
        }

        var current = baseId;
        var totalOffset = offset;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 8 && visited.Add(current.Id); depth++)
        {
            var def = Definition(current);
            if (def is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 })
            {
                current = Representative(def.Inputs[0]);
                continue;
            }

            if (def is { Opcode: MachineOpcode.Add or MachineOpcode.Subtract, Inputs.Length: 2 })
            {
                SsaValueId? next = null;
                long addend = 0;
                if (ConstantOf(def.Inputs[1]) is { } rightImm)
                {
                    next = Representative(def.Inputs[0]);
                    addend = def.Opcode == MachineOpcode.Add ? unchecked((long)rightImm) : -unchecked((long)rightImm);
                }
                else if (def.Opcode == MachineOpcode.Add && ConstantOf(def.Inputs[0]) is { } leftImm)
                {
                    next = Representative(def.Inputs[1]);
                    addend = unchecked((long)leftImm);
                }

                if (next is { } peeled)
                {
                    current = peeled;
                    totalOffset += addend;
                    continue;
                }
            }

            break;
        }

        if (_source.Values.TryGetValue(current, out var baseVal) && _abi.IsStackPointerRegister(baseVal.Variable))
        {
            return Definition(current) is null
                ? ("frame", totalOffset)
                : ($"sp:{current.Id}", totalOffset);
        }

        return ($"s{current.Id}", totalOffset);
    }

    private static int AddressInputIndex(SsaOperation operation) =>
        TryAttributeInt(operation, "addressInput", out var index) && index >= 0 ? index : -1;

    /// <summary>`ValueInput` 的下标形式（取不到返回 -1）。</summary>
    private static int ValueInputIndex(SsaOperation operation)
    {
        if (TryAttributeInt(operation, "valueInput", out var explicitIndex) && explicitIndex >= 0)
        {
            return explicitIndex;
        }

        // 没有显式标注时按惯例：store 的最后一个输入是值，其余是地址。
        return operation.Opcode == MachineOpcode.Store ? operation.Inputs.Length - 1 : -1;
    }

    /// <summary>
    /// "每条 lane 都是同一个标量"时给出那个标量，否则 <c>null</c>（不许猜）。
    ///
    /// 只沿**定义链**证：<c>dup</c>/<c>lane_splat(b)</c> ⇒ b（`dup vD.2s, Vn.s[k]` 取第 k 条
    /// lane，无下标按 ARM64 语义默认第 0 条）；lane 级运算的实参全都拿得到广播值 ⇒ 同一串
    /// 标量运算；常量（含 `movi` 造出来的常量向量）按构造一致；标量是它自己的广播值；
    /// 局部先查广播事实表，再顺着 SSA 定义走。
    /// </summary>
    internal SemanticExpression? TryBroadcastValue(SemanticExpression value, int depth = 0)
    {
        if (depth == 0)
        {
            _broadcastMissed++;
        }

        if (depth > 6)
        {
            return null;
        }

        switch (value)
        {
            // 8 / 16 位元素的 splat（`movi v0.8b, #1`）：这里取 lane 按 32 位一条算，那一条是元素重复几次拼成的数，不是元素本身。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", AccessWidth: 1 or 2 }:
                return null;

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var broadcast]
            }:
                return TryBroadcastValue(broadcast, depth + 1) ?? AsBroadcastScalar(broadcast);

            case SemanticExpression.RuntimeIntrinsic { Name: var chainName } chain
                when IsLaneWiseOperation(chainName) && !chain.Arguments.IsEmpty:
                var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(chain.Arguments.Length);
                foreach (var argument in chain.Arguments)
                {
                    var scalar = TryBroadcastValue(argument, depth + 1) ?? AsBroadcastScalar(argument);
                    if (scalar is null)
                    {
                        return null;
                    }

                    arguments.Add(scalar);
                }

                return chain with
                {
                    Arguments = arguments.ToImmutable(),
                    Type = BroadcastElementType(arguments.ToImmutable())
                };

            case SemanticExpression.Local local:
                var id = Representative(new SsaValueId(local.Id));
                if (_wideFieldReads.ContainsKey(local.Id) || _wideFieldReads.ContainsKey(id.Id))
                {
                    return null;
                }

                if (_knownBroadcasts.TryGetValue(local.Id, out var recorded)
                    || _knownBroadcasts.TryGetValue(id.Id, out recorded))
                {
                    return recorded;
                }

                if (_knownValues.TryGetValue(id, out var defined))
                {
                    return ReferenceEquals(defined, value)
                        ? null
                        : TryBroadcastValue(defined, depth + 1);
                }

                return TryBroadcastSsa(id, depth + 1);

            default:
                return null;
        }
    }

    /// <summary>
    /// 在 SSA 层证"lane 一致"：**语义层的类型是权威**（这一趟 lowering 已经把链落成了标量
    /// 表达式，例如 `arm64.smax` → `Max(...)`、`scvtf` → `float_convert(...)`），
    /// 寄存器宽度只反映寄存器堆——128 位里装着一颗标量是常态。
    /// 常量同理按构造一致（`movi v0.2s, #1`）。其余看定义：lane 级运算（按 mnemonic 认）的
    /// 实参全都拿得到广播值时，整条链就是同一串标量运算。
    /// </summary>
    private SemanticExpression? TryBroadcastSsa(SsaValueId id, int depth)
    {
        if (depth > 6)
        {
            return null;
        }

        id = Representative(id);
        if (!_source.Values.TryGetValue(id, out var ssaValue)
            || ssaValue.Width is not (var width and > 0 and <= 128)
            || _wideFieldReads.ContainsKey(id.Id))
        {
            return null;
        }

        var lowered = Value(id);

        // 寄存器版本比语义类型宽的浮点值（64 / 128 位寄存器里定成了 f32）可能装着几条不同的 lane：`fmul v1.2s, v1.2s, v2.s[0]` 的积，
        // 或这种积与 `ldr d1` 读进来的两个 float 在汇合处并成的一个变量（g2 Slingshot.UpdateDrag：`str d1` 拆成 .x、.y 两句时两句都写了整颗值）。
        // 这时类型说它是标量不算数，按下面的定义链证；常量与本来就是广播的指令（向量立即数、dup）照旧。
        if (lowered is SemanticExpression.Constant
            || !RegisterWiderThanScalar(id, lowered.Type)
                && lowered.Type is TypeConstraint.Integer { Width: <= 64 }
                    or TypeConstraint.Float { Width: <= 64 })
        {
            return lowered;
        }

        // 一枚 ≤32 位的寄存器就是标量本身；64 位且类型是整数也算。
        if (width <= 32
            || (width == 64 && ssaValue.Type is TypeConstraint.Integer))
        {
            return lowered;
        }

        if (Definition(id) is not { } definition
            || definition.Attributes?.GetValueOrDefault("mnemonic") is not { } mnemonic)
        {
            return null;
        }

        // `dup`：把某一条 lane 复制到所有 lane —— 它自己就是"播"。
        if (mnemonic == "dup")
        {
            if (definition.Inputs.Length == 0)
            {
                return null;
            }

            var source = TryBroadcastSsa(definition.Inputs[0], depth + 1);
            if (source is not null)
            {
                return source;
            }

            return TrySourceLane(definition, out var sourceLane)
                ? LaneMember(Value(definition.Inputs[0]), sourceLane, definition.Evidence)
                : null;
        }

        if (!IsLaneWiseMnemonic(mnemonic))
        {
            return null;
        }

        var inputs = lowered switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            SemanticExpression.Binary binary => [binary.Left, binary.Right],
            _ => ImmutableArray<SemanticExpression>.Empty
        };
        if (inputs.Length != definition.Inputs.Length)
        {
            return null;
        }

        var broadcasts = ImmutableArray.CreateBuilder<SemanticExpression>(inputs.Length);
        foreach (var input in definition.Inputs)
        {
            var broadcast = TryBroadcastSsa(input, depth + 1);
            if (broadcast is null)
            {
                return null;
            }

            broadcasts.Add(broadcast);
        }

        var scalarType = BroadcastElementType(broadcasts.ToImmutable());
        return lowered switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = broadcasts.ToImmutable(),
                Type = scalarType
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = broadcasts[0],
                Right = broadcasts[1],
                Type = scalarType
            },
            _ => null
        };
    }

    /// <summary>
    /// 这一版寄存器比它的标量语义类型宽（64 / 128 位里定成了 f32），而且定义它的不是广播指令：里面可能是几条不同的 lane，类型说它是标量不算数。
    /// 整数同理，但只算比 64 位宽的（SIMD 寄存器）：x 寄存器里装 i32 是常态（`ldr w8` 写的是整颗 x8），不是几条 lane。
    /// g2 PSOTracer.OnGUI：`fcvtzs v0.2s` 的两条 int lane 整颗 q 溢出、`ldr q0` 读回后 `fmov w8, s0` 只取第 0 条；读回的寄存器按这次使用
    /// 定成了 i32，被当成标量广播，取 lane 那一步没了，两路向量整颗当成一个数用（错码）。
    /// 比字段宽的那种读（<c>ldr d1, [x0, #48]</c> 按起点解成第一个字段）不在此列：那颗值按约定就是它的第 0 条 lane。
    /// </summary>
    private bool RegisterWiderThanScalar(SsaValueId id, TypeConstraint type)
    {
        id = Representative(id);
        var limit = type switch
        {
            TypeConstraint.Float { Width: var typed } => typed,
            TypeConstraint.Integer => 64,
            _ => -1
        };
        return limit > 0
            && _source.Values.TryGetValue(id, out var ssaValue)
            && ssaValue.Width > limit
            && !_wideFieldReads.ContainsKey(id.Id)
            && Definition(id)?.Attributes?.GetValueOrDefault("vector-splat") != "true";
    }

    /// <summary>lane 级运算（逐 lane 作用，lane 一致时等价于标量运算）。比较类不在内。</summary>
    private static bool IsLaneWiseOperation(string name) =>
        name is "float_convert" or "int_convert" or "uint_convert"
            or "arm64.smax" or "arm64.smin" or "arm64.umax" or "arm64.umin"
            or "arm64.max" or "arm64.min"
            or "arm64.fmax" or "arm64.fmin" or "arm64.fmaxnm" or "arm64.fminnm"
            or "arm64.add" or "arm64.sub" or "arm64.mul"
            or "arm64.and" or "arm64.orr" or "arm64.eor"
            or "arm64.abs" or "arm64.neg" or "arm64.sqrt" or "arm64.fabs";

    /// <summary>lane 级运算的 mnemonic（逐 lane 作用）。比较类不在内：结果是掩码。</summary>
    private static bool IsLaneWiseMnemonic(string mnemonic) =>
        mnemonic is "smax" or "smin" or "umax" or "umin" or "max" or "min"
            or "fmax" or "fmin" or "fmaxnm" or "fminnm"
            or "add" or "sub" or "mul" or "madd" or "mla" or "mls"
            or "fadd" or "fsub" or "fmul" or "fdiv"
            or "and" or "orr" or "eor" or "bic" or "orn" or "eon"
            or "shl" or "sshr" or "ushr"
            or "abs" or "neg" or "sqrt" or "fabs" or "fneg"
            or "scvtf" or "ucvtf" or "fcvtzs" or "fcvtzu" or "fcvt"
            or "mov" or "fmov";

    /// <summary>
    /// <c>dup vD.2s, vN.s[k]</c> 里的源 lane 号；不带下标时按 ARM64 手册是**第 0 条**
    /// （DUP (element)，寄存器源默认 element 0）。只认 32 位的 <c>.s</c>。
    /// </summary>
    private static bool TrySourceLane(SsaOperation operation, out int lane)
    {
        lane = -1;
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return false;
        }

        var marker = text.IndexOf(".s[", StringComparison.OrdinalIgnoreCase);
        if (marker < 0)
        {
            lane = text.Contains(".s", StringComparison.OrdinalIgnoreCase) ? 0 : -1;
            return lane == 0;
        }

        var end = text.IndexOf(']', marker);
        return end > marker + 3
            && int.TryParse(
                text.AsSpan(marker + 3, end - marker - 3),
                System.Globalization.NumberStyles.None,
                System.Globalization.CultureInfo.InvariantCulture,
                out lane)
            && lane is >= 0 and <= 3;
    }

    /// <summary>已经是标量就当它是自己的广播值；宽度超过 64 位的寄存器值不行。</summary>
    private static SemanticExpression? AsBroadcastScalar(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 }
            or TypeConstraint.Float { Width: 32 or 64 }
            ? expression
            : null;

    /// <summary>折出来的标量类型：操作数里更宽的整数 / 浮点，整数与浮点混合取浮点。</summary>
    private static TypeConstraint BroadcastElementType(
        ImmutableArray<SemanticExpression> broadcasts)
    {
        var evidence = broadcasts.Length > 0 ? broadcasts[0].Evidence : EvidenceSet.Empty;
        var width = 0;
        var isFloat = false;
        foreach (var broadcast in broadcasts)
        {
            switch (broadcast.Type)
            {
                case TypeConstraint.Float { Width: var floatWidth }:
                    isFloat = true;
                    width = Math.Max(width, floatWidth);
                    break;
                case TypeConstraint.Integer { Width: var integerWidth }:
                    width = Math.Max(width, integerWidth);
                    break;
                case TypeConstraint.Enum { Underlying: var underlying }:
                    width = Math.Max(width, underlying.Width);
                    break;
            }
        }

        if (width == 0)
        {
            return broadcasts.Length > 0
                ? broadcasts[0].Type
                : new TypeConstraint.Unknown(evidence);
        }

        return isFloat
            ? new TypeConstraint.Float(width, evidence)
            : new TypeConstraint.Integer(width, Signedness.Signed, evidence);
    }
}
