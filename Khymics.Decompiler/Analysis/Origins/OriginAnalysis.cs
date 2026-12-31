using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>访存点：一条读 / 写指令访问的地址（线性形）、字节数和读出 / 写入的各路值。</summary>
public sealed record MemorySite(
    SsaOperation Operation,
    BlockId Block,
    bool IsStore,
    LinearForm Address,
    int Size,
    ImmutableArray<SsaValueId> Values);

/// <summary>地址按线性形直接读出的类别。</summary>
public enum AddressKind
{
    /// <summary><c>入口 sp + 常数</c>：本方法帧上的一格。</summary>
    Frame,

    /// <summary><c>入口 sp + 常数 − 运行期的量</c>：alloca 块 / 挪过 sp 之后的出参区。</summary>
    StackRegion,

    /// <summary>纯常数：镜像里的数据（GOT、usage 槽、只读表、静态数据）。</summary>
    Image,

    /// <summary><c>根 + 常数</c>：根指向的对象 / 存储内部的固定位移。</summary>
    Rooted,

    /// <summary><c>根 + Σ 下标 × 步长 + 常数</c>：元素。</summary>
    Indexed,

    /// <summary>以上都不是（窄地址、没有系数为 1 的根、几个根都像基址）。</summary>
    Unknown
}

public readonly record struct AddressClass(AddressKind Kind, OriginRoot Base, long Offset, string? Reason = null);

/// <summary>
/// 值来源求解的第一层（docs/ORIGIN_ENGINE.md ①）：机器 SSA 上每颗值的线性形，和每个访存点的地址。
/// 只读 SSA；沿定义记忆化，φ / 选择 / 读 / 调用结果自己是根，所以没有迭代、没有深度上限、结论与任何 pass 的次序无关。
/// 每个 <see cref="MachineOpcode"/> 的转移在 <see cref="Transfer"/> 里列全：线性的照算，其余成根（定义运算可查），不猜。
/// </summary>
public sealed class OriginFacts
{
    private readonly Dictionary<SsaValueId, (SsaOperation Operation, int Index)> _definitions = [];
    private readonly Dictionary<SsaValueId, SsaOperation> _kills = [];
    private readonly Dictionary<SsaValueId, LinearForm> _forms = [];
    private readonly Dictionary<SsaOperation, BlockId> _blocks = new(ReferenceEqualityComparer.Instance);
    private readonly List<MemorySite> _sites = [];
    private readonly Dictionary<SsaValueId, MemorySite> _loadedBy = [];
    private readonly Dictionary<SsaValueId, LinearForm> _agreedPhis = [];

    private OriginFacts(SsaMethod method)
    {
        Method = method;
        Abi = TargetAbiDescriptor.For(method.Abi);
        AbiSpec = TargetAbiSpec.From(method.Abi);
        foreach (var block in method.Blocks.Values.OrderBy(block => block.Id.Id))
        {
            foreach (var operation in block.Operations)
            {
                _blocks[operation] = block.Id;
                for (var index = 0; index < operation.Outputs.Length; index++)
                {
                    _definitions[operation.Outputs[index]] = (operation, index);
                }

                foreach (var killed in operation.Kills)
                {
                    _kills.TryAdd(killed, operation);
                }

                // 写 sp 的死指令（墓碑上留着原运算与输入，见 SsaPassContext.Retire）：那颗 sp 值照原运算算线性形。
                // 它不在运算表里（不参与数据流），这里只给它补一条定义。
                if (Retired(operation) is { } retired && !_definitions.ContainsKey(retired.Outputs[0]))
                {
                    _definitions[retired.Outputs[0]] = (retired, 0);
                    _blocks[retired] = block.Id;
                    _stackWrites[operation] = retired.Outputs[0];
                }
            }
        }
    }

    private readonly Dictionary<SsaOperation, SsaValueId> _stackWrites = new(ReferenceEqualityComparer.Instance);

    /// <summary>这条墓碑原来是一条写 sp 的指令：它写进 sp 的那颗值（线性形可查）。不是为空。</summary>
    public SsaValueId? StackPointerWrittenBy(SsaOperation operation) =>
        _stackWrites.TryGetValue(operation, out var value) ? value : null;

    /// <summary>墓碑上记着的原指令（运算、输入、输出），还原成一条只用来算线性形的运算；没有记录或记录读不出为空。</summary>
    private SsaOperation? Retired(SsaOperation operation)
    {
        if (operation.Opcode != MachineOpcode.Nop
            || operation.Attributes is not { } attributes
            || !attributes.TryGetValue(SsaPassContext.RetiredOpcode, out var opcodeText)
            || !attributes.TryGetValue(SsaPassContext.RetiredInputs, out var inputsText)
            || !attributes.TryGetValue(SsaPassContext.RetiredOutput, out var outputText)
            || !Enum.TryParse<MachineOpcode>(opcodeText, out var opcode)
            || !int.TryParse(outputText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var output)
            || !Method.Values.ContainsKey(new SsaValueId(output)))
        {
            return null;
        }

        var inputs = ImmutableArray.CreateBuilder<SsaValueId>();
        foreach (var text in inputsText.Split(',', StringSplitOptions.RemoveEmptyEntries))
        {
            if (!int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var input) || !Method.Values.ContainsKey(new SsaValueId(input)))
            {
                return null;
            }

            inputs.Add(new SsaValueId(input));
        }

        return operation with { Opcode = opcode, Inputs = inputs.ToImmutable(), Outputs = [new SsaValueId(output)] };
    }

    public SsaMethod Method { get; }

    public TargetAbiDescriptor Abi { get; }

    public TargetAbiSpec AbiSpec { get; }

    private static int s_tokens;

    /// <summary>这份事实的记号（进程内唯一）：语义局部的 SSA 身份里带着它，嵌套分析的方法各有各的，不会互认。</summary>
    public int Token { get; } = Interlocked.Increment(ref s_tokens);

    public IReadOnlyList<MemorySite> Sites => _sites;

    public static OriginFacts Run(SsaMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var facts = new OriginFacts(method);
        facts.AgreePhis();
        foreach (var block in method.Blocks.Values.OrderBy(block => block.Id.Id))
        {
            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is MachineOpcode.Load or MachineOpcode.Store && facts.SiteOf(operation, block.Id) is { } site)
                {
                    facts._sites.Add(site);
                    if (!site.IsStore)
                    {
                        foreach (var value in site.Values)
                        {
                            facts._loadedBy[value] = site;
                        }
                    }
                }
            }
        }

        return facts;
    }

    /// <summary>
    /// 各路来源相同的汇合就是那个来源：<c>φ(sp − 96, sp − 96)</c> 仍是 <c>sp − 96</c>（恢复过的 sp、两条路各算一遍的同一个地址），
    /// 回边上原样带回自己的那一路不算。采用 Tarjan SCC + 乐观试探验证：不仅识别任意深度的非环 φ 链，
    /// 还能识别互相引用的不变式 φ 环（如双循环各自带回同基址），同时严格拒绝归纳变量 φ（如 <c>φ(sp, sp + 16)</c>）。
    /// </summary>
    private void AgreePhis()
    {
        var phis = _definitions
            .Where(pair => pair.Value.Operation.Opcode == MachineOpcode.Phi && pair.Value.Operation.PhiInputs.Length > 0)
            .Select(pair => (Value: pair.Key, pair.Value.Operation))
            .OrderBy(pair => pair.Value.Id)
            .ToList();
        if (phis.Count == 0)
        {
            return;
        }

        var phiOps = phis.ToDictionary(pair => pair.Value, pair => pair.Operation);
        bool anyAgreed;
        do
        {
            anyAgreed = false;
            var unresolved = phis.Where(pair => !_agreedPhis.ContainsKey(pair.Value)).Select(pair => pair.Value).ToList();
            if (unresolved.Count == 0)
            {
                break;
            }

            var unresolvedSet = unresolved.ToHashSet();
            var deps = new Dictionary<SsaValueId, List<SsaValueId>>(unresolved.Count);
            foreach (var p in unresolved)
            {
                var list = new List<SsaValueId>();
                foreach (var input in phiOps[p].PhiInputs)
                {
                    var form = FormOf(input.Value);
                    foreach (var root in form.Terms.Keys)
                    {
                        if (root.Kind == OriginRootKind.Phi && unresolvedSet.Contains(root.Value) && !list.Contains(root.Value))
                        {
                            list.Add(root.Value);
                        }
                    }
                }

                deps[p] = list;
            }

            var sccs = ComputePhiSccs(unresolved, deps);
            foreach (var scc in sccs)
            {
                var sccSet = scc.ToHashSet();
                LinearForm? candidate = null;
                var conflict = false;
                foreach (var p in scc)
                {
                    foreach (var input in phiOps[p].PhiInputs)
                    {
                        var form = FormOf(input.Value);
                        var referencesScc = false;
                        foreach (var root in form.Terms.Keys)
                        {
                            if (root.Kind == OriginRootKind.Phi && sccSet.Contains(root.Value))
                            {
                                referencesScc = true;
                                break;
                            }
                        }

                        if (referencesScc)
                        {
                            continue;
                        }

                        if (candidate is null)
                        {
                            candidate = form;
                        }
                        else if (!candidate.Equals(form))
                        {
                            conflict = true;
                            break;
                        }
                    }

                    if (conflict)
                    {
                        break;
                    }
                }

                if (conflict || candidate is null)
                {
                    continue;
                }

                var widthMatches = true;
                foreach (var p in scc)
                {
                    if (FormOf(p).Width != candidate.Width)
                    {
                        widthMatches = false;
                        break;
                    }
                }

                if (!widthMatches)
                {
                    continue;
                }

                // 乐观试探并整组验证：若 SCC 内某步对 φ 做了加法/偏移，则输入 FormOf 必然与 candidate 不等而拒绝。
                foreach (var p in scc)
                {
                    _agreedPhis[p] = candidate;
                }

                _forms.Clear();

                var verified = true;
                foreach (var p in scc)
                {
                    foreach (var input in phiOps[p].PhiInputs)
                    {
                        if (!FormOf(input.Value).Equals(candidate))
                        {
                            verified = false;
                            break;
                        }
                    }

                    if (!verified)
                    {
                        break;
                    }
                }

                if (verified)
                {
                    anyAgreed = true;
                }
                else
                {
                    foreach (var p in scc)
                    {
                        _agreedPhis.Remove(p);
                    }

                    _forms.Clear();
                }
            }
        }
        while (anyAgreed);
    }

    private static List<List<SsaValueId>> ComputePhiSccs(List<SsaValueId> nodes, Dictionary<SsaValueId, List<SsaValueId>> deps)
    {
        var result = new List<List<SsaValueId>>();
        var indexMap = new Dictionary<SsaValueId, int>(nodes.Count);
        var lowLink = new Dictionary<SsaValueId, int>(nodes.Count);
        var onStack = new HashSet<SsaValueId>(nodes.Count);
        var tarjanStack = new Stack<SsaValueId>();
        var callStack = new Stack<(SsaValueId Node, int EdgeIndex)>();
        var nextIndex = 0;

        foreach (var start in nodes)
        {
            if (indexMap.ContainsKey(start))
            {
                continue;
            }

            indexMap[start] = lowLink[start] = nextIndex++;
            tarjanStack.Push(start);
            onStack.Add(start);
            callStack.Push((start, 0));

            while (callStack.Count > 0)
            {
                var (v, edgeIdx) = callStack.Pop();
                var edges = deps[v];
                if (edgeIdx < edges.Count)
                {
                    callStack.Push((v, edgeIdx + 1));
                    var w = edges[edgeIdx];
                    if (!indexMap.TryGetValue(w, out var wIdx))
                    {
                        indexMap[w] = lowLink[w] = nextIndex++;
                        tarjanStack.Push(w);
                        onStack.Add(w);
                        callStack.Push((w, 0));
                    }
                    else if (onStack.Contains(w))
                    {
                        lowLink[v] = Math.Min(lowLink[v], wIdx);
                    }

                    continue;
                }

                if (lowLink[v] == indexMap[v])
                {
                    var scc = new List<SsaValueId>();
                    while (true)
                    {
                        var member = tarjanStack.Pop();
                        onStack.Remove(member);
                        scc.Add(member);
                        if (member == v)
                        {
                            break;
                        }
                    }

                    result.Add(scc);
                }

                if (callStack.Count > 0)
                {
                    var parent = callStack.Peek().Node;
                    lowLink[parent] = Math.Min(lowLink[parent], lowLink[v]);
                }
            }
        }

        return result;
    }

    /// <summary>定义这颗值的运算和它是第几个输出；入口值、被破坏的值没有。</summary>
    public (SsaOperation Operation, int Index)? DefinitionOf(SsaValueId value) =>
        _definitions.TryGetValue(value, out var definition) ? definition : null;

    /// <summary>
    /// 这颗值是哪次调用之后、哪颗寄存器里的值：调用的输出，或被调用「破坏」之后没重新定义就被读到的寄存器。
    /// AAPCS64 下后一种只可能是结果寄存器——调用之后 caller-saved 寄存器里除了返回值没有别的可读的东西（HFA 的第 k 个元素在 v<sub>k</sub>、
    /// 9–16 字节聚合的第二格在 x1）；提升时不知道返回类型，只把 x0 / v0 记成输出，其余记成破坏。是不是真承载返回值由返回类型定（<see cref="OriginTypes.ResultRole"/>）。
    /// </summary>
    public (SsaOperation Call, string Register)? CallOf(SsaValueId value)
    {
        if (!Method.Values.TryGetValue(value, out var described) || string.IsNullOrEmpty(described.Variable))
        {
            return null;
        }

        if (_definitions.TryGetValue(value, out var definition))
        {
            return definition.Operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? (definition.Operation, described.Variable) : null;
        }

        return _kills.TryGetValue(value, out var killer) && killer.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? (killer, described.Variable) : null;
    }

    private Dictionary<(string Variable, int Version), ImmutableArray<SsaValueId>>? _named;

    /// <summary>按「寄存器名 + 版本」找 SSA 值（存在命名碰撞时安全返回 null，避免误命中）。</summary>
    public SsaValueId? ValueNamed(string variable, int version) =>
        ValuesNamed(variable, version) is [var single] ? single : null;

    /// <summary>按「寄存器名 + 版本」找全部同名同版本的 SSA 值。</summary>
    public IReadOnlyList<SsaValueId> ValuesNamed(string variable, int version) =>
        (_named ??= Method.Values.Values
            .Where(value => !string.IsNullOrEmpty(value.Variable))
            .GroupBy(value => (value.Variable, value.Version))
            .ToDictionary(group => group.Key, group => group.Select(v => v.Id).ToImmutableArray()))
        .TryGetValue((variable, version), out var ids)
            ? ids
            : ImmutableArray<SsaValueId>.Empty;

    private ILookup<ulong, SsaOperation>? _callsByAddress;

    /// <summary>指令地址 <paramref name="instruction"/> 上的那次调用（一条 <c>bl</c> / <c>blr</c> 一个；同一地址对上几个时不认）。</summary>
    public SsaOperation? CallAt(ulong instruction)
    {
        var calls = (_callsByAddress ??= _blocks.Keys
            .Where(operation => operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall && CallAddress(operation) is not null)
            .ToLookup(operation => CallAddress(operation)!.Value))[instruction].Take(2).ToList();
        return calls.Count == 1 ? calls[0] : null;
    }

    /// <summary>调用指令的地址：运算证据里的第一个地址（降层给占位值记的也是它）。</summary>
    public static ulong? CallAddress(SsaOperation call) =>
        call.Evidence.Items.Select(item => item.AddressStart).FirstOrDefault(address => address.HasValue);

    /// <summary>证据里出现的调用指令（语义层的调用结点带着原指令的证据；折叠时并进来的别的指令不是调用的不算）。</summary>
    public IReadOnlyList<SsaOperation> CallsIn(Evidence.EvidenceSet evidence)
    {
        var found = new List<SsaOperation>();
        foreach (var address in evidence.Items.Select(item => item.AddressStart).Where(address => address.HasValue).Distinct())
        {
            if (CallAt(address!.Value) is { } call && !found.Contains(call))
            {
                found.Add(call);
            }
        }

        return found;
    }

    /// <summary>这条运算在哪个块里。</summary>
    public bool BlockOf(SsaOperation operation, out BlockId block) => _blocks.TryGetValue(operation, out block);

    private Dictionary<SsaOperation, MemorySite>? _sitesByOperation;

    /// <summary>这条读 / 写指令的访存点（地址算得出时）。</summary>
    public MemorySite? SiteOfOperation(SsaOperation operation) =>
        (_sitesByOperation ??= _sites.ToDictionary(site => site.Operation, site => site, (IEqualityComparer<SsaOperation>)ReferenceEqualityComparer.Instance))
        .GetValueOrDefault(operation);

    private ILookup<ulong, MemorySite>? _sitesByAddress;

    /// <summary>指令地址 <paramref name="instruction"/> 上的访存点（语义层的结点在证据里带着原指令的地址）。</summary>
    public IEnumerable<MemorySite> SitesAt(ulong instruction) =>
        (_sitesByAddress ??= _sites
            .SelectMany(site => site.Operation.Evidence.Items
                .Where(item => item.SourceKind == Evidence.EvidenceSourceKind.Instruction && item.AddressStart is not null)
                .Select(item => (Address: item.AddressStart!.Value, site)))
            .ToLookup(pair => pair.Address, pair => pair.site))[instruction];

    /// <summary>读出这颗值的访存点（值是 <see cref="OriginRootKind.Memory"/> 根时）。</summary>
    public MemorySite? LoadOf(SsaValueId value) => _loadedBy.GetValueOrDefault(value);

    /// <summary>
    /// 这颗值当 <paramref name="width"/> 位用时的线性形：同宽原样，更宽的取低位，更窄的是寄存器的隐式零扩展（写 w 寄存器清高半；与运算里用到输入时同一条规则）。
    /// </summary>
    public LinearForm FormAs(SsaValueId value, int width) => Fit(value, width, OriginRootKind.ZeroExtended) ?? FormOf(value);

    public LinearForm FormOf(SsaValueId value)
    {
        if (_forms.TryGetValue(value, out var known))
        {
            return known;
        }

        // 显式栈：定义链可以很长（FGS 方法的 alloca 链、循环外提的地址运算），不走语言栈；
        // 用 onPath 追踪活动路径，遇到非 Phi 环时按根截断而非无限压栈 OOM。
        var pending = new Stack<SsaValueId>();
        var onPath = new HashSet<SsaValueId>();
        pending.Push(value);
        LinearForm CycleRoot(SsaValueId id) =>
            LinearForm.Root(
                new OriginRoot(OriginRootKind.Computed, id),
                Method.Values.TryGetValue(id, out var described) && described.Width is > 0 and <= 64 ? described.Width : 64);

        while (pending.TryPeek(out var current))
        {
            if (_forms.ContainsKey(current))
            {
                pending.Pop();
                onPath.Remove(current);
                continue;
            }

            if (onPath.Contains(current))
            {
                // 当前节点的所有非环依赖已展开完（或依赖回到活动路径上形成环）：若仍有未定依赖说明成环，回退为根。
                var unresolved = Dependencies(current).Where(dep => !_forms.ContainsKey(dep)).ToList();
                _forms[current] = unresolved.Count == 0
                    ? Transfer(current)
                    : CycleRoot(current);
                pending.Pop();
                onPath.Remove(current);
                continue;
            }

            var missing = Dependencies(current).Where(dependency => !_forms.ContainsKey(dependency) && !onPath.Contains(dependency)).ToList();
            if (missing.Count == 0)
            {
                var hasCycleDep = Dependencies(current).Any(dep => !_forms.ContainsKey(dep));
                _forms[current] = hasCycleDep
                    ? CycleRoot(current)
                    : Transfer(current);
                pending.Pop();
                continue;
            }

            onPath.Add(current);
            foreach (var dependency in missing)
            {
                pending.Push(dependency);
            }
        }

        return _forms[value];
    }

    public AddressClass Classify(LinearForm address)
    {
        if (address.Width != Abi.PointerBits)
        {
            return new AddressClass(AddressKind.Unknown, default, address.Constant, $"地址不是 {Abi.PointerBits} 位");
        }

        if (address.IsConstant)
        {
            return new AddressClass(AddressKind.Image, default, address.Constant);
        }

        var stack = address.Terms.FirstOrDefault(term => term.Key.Kind == OriginRootKind.EntryStack);
        if (stack.Value == 1)
        {
            return new AddressClass(address.Terms.Count == 1 ? AddressKind.Frame : AddressKind.StackRegion, stack.Key, address.Constant);
        }

        if (address.TrySingleRoot(out var root, out var offset))
        {
            return new AddressClass(AddressKind.Rooted, root, offset);
        }

        var bases = address.Terms.Where(term => term.Value == 1).Select(term => term.Key).ToList();
        if (bases.Count > 1)
        {
            // AArch64 上 32 位符号 / 零扩展到 64 位的根（sxtw / uxtw）是 32 位整数下标，绝不会是 64 位基址指针。
            var pointerCandidates = bases
                .Where(candidate => candidate.Kind is not (OriginRootKind.SignExtended or OriginRootKind.ZeroExtended))
                .ToList();
            if (pointerCandidates.Count == 1)
            {
                return new AddressClass(AddressKind.Indexed, pointerCandidates[0], address.Constant);
            }
        }

        return bases.Count switch
        {
            1 => new AddressClass(AddressKind.Indexed, bases[0], address.Constant),
            0 => new AddressClass(AddressKind.Unknown, default, address.Constant, "没有系数为 1 的根"),
            _ => new AddressClass(AddressKind.Unknown, default, address.Constant, "几个根的系数都是 1，分不出基址")
        };
    }

    /// <summary>把线性形里的根展开成读得懂的来历（读出来的值写成 <c>[地址]</c>），最多往里 <paramref name="depth"/> 层。</summary>
    public string Describe(LinearForm form, int depth = 4)
    {
        var parts = new List<string>();
        foreach (var (root, coefficient) in form.Terms)
        {
            var text = DescribeRoot(root, depth);
            parts.Add(coefficient == 1 ? text : coefficient == -1 ? "-" + text : coefficient.ToString(CultureInfo.InvariantCulture) + "*" + text);
        }

        if (form.Constant != 0 || parts.Count == 0)
        {
            parts.Add(SafeNumerics.FormatSignedHex(form.Constant));
        }

        return string.Join(" + ", parts).Replace("+ -", "- ", StringComparison.Ordinal);
    }

    private string DescribeRoot(OriginRoot root, int depth)
    {
        var name = Method.Values.TryGetValue(root.Value, out var value) ? value.Variable : root.Value.ToString();
        switch (root.Kind)
        {
            case OriginRootKind.EntryStack:
                return "SP0";
            case OriginRootKind.Entry:
                return $"入口.{name}";
            case OriginRootKind.Memory:
                return LoadOf(root.Value) is { } site && depth > 0 ? $"[{Describe(site.Address, depth - 1)}]" : "[…]";
            case OriginRootKind.Call:
                return CallOf(root.Value) is var (call, _) ? $"调用@{call.SourceOperation.Id}.{name}" : $"调用.{name}";
            case OriginRootKind.Phi:
            case OriginRootKind.Select:
                return root.Kind == OriginRootKind.Phi ? $"φ({root.Value})" : $"选择({root.Value})";
            case OriginRootKind.SignExtended:
            case OriginRootKind.ZeroExtended:
                return (root.Kind == OriginRootKind.SignExtended ? "sext(" : "zext(") + (depth > 0 ? Describe(FormOf(root.Value), depth - 1) : "…") + ")";
            case OriginRootKind.Computed:
                return DefinitionOf(root.Value) is var (operation, _) ? $"{operation.Opcode}({root.Value})" : $"运算({root.Value})";
            default:
                return $"无值({name})";
        }
    }

    /// <summary>算这颗值的线性形之前要先有线性形的值（φ / 选择 / 读 / 调用是根，不往里走）。</summary>
    private IEnumerable<SsaValueId> Dependencies(SsaValueId value)
    {
        if (!Method.Values.TryGetValue(value, out var described) || described.Constant is not null || !_definitions.TryGetValue(value, out var definition))
        {
            return [];
        }

        var operation = definition.Operation;
        return operation.Opcode switch
        {
            MachineOpcode.Copy or MachineOpcode.Truncate or MachineOpcode.ZeroExtend or MachineOpcode.SignExtend when operation.Inputs.Length == 1 => operation.Inputs,
            MachineOpcode.Multiply or MachineOpcode.MultiplySubtract when operation.Inputs.Length is 2 or 3 => operation.Inputs,
            MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.ShiftLeft
                or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor
                or MachineOpcode.LogicalShiftRight or MachineOpcode.ArithmeticShiftRight
                when operation.Inputs.Length == 2 => operation.Inputs,
            MachineOpcode.Load or MachineOpcode.Store when IsWriteback(operation, described) && AddressInput(operation) is { } address => [operation.Inputs[address]],
            _ => []
        };
    }

    /// <summary>一颗值的线性形。按定义它的 <see cref="MachineOpcode"/> 逐类给出；依赖都已算好。</summary>
    private LinearForm Transfer(SsaValueId value)
    {
        if (!Method.Values.TryGetValue(value, out var described))
        {
            return LinearForm.Root(new OriginRoot(OriginRootKind.Undefined, value), Abi.PointerBits);
        }

        var width = described.Width is > 0 and <= 64 ? described.Width : Abi.PointerBits;
        if (described.Constant is { } constant)
        {
            return LinearForm.Const(unchecked((long)constant), width);
        }

        if (!_definitions.TryGetValue(value, out var definition))
        {
            // 没有定义：被调用破坏的寄存器没有值；其余是入口时寄存器里的值（sp/rsp 的那一颗是入口栈指针）。
            // 被调用破坏之后读到的寄存器是那次调用的结果寄存器（见 CallOf）；别的指令破坏的没有值。
            // 入口值只有种子版本（版本 0）那一颗；别的没有定义的版本（定义它的指令被删掉了、落地点上 unwinder 交来的）不是入口值，没有可说的来历。
            var kind = _kills.TryGetValue(value, out var killer)
                ? killer.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? OriginRootKind.Call : OriginRootKind.Undefined
                : described.Version != 0 ? OriginRootKind.Undefined
                : Abi.IsStackPointerRegister(described.Variable) ? OriginRootKind.EntryStack : OriginRootKind.Entry;
            return LinearForm.Root(new OriginRoot(kind, value), width);
        }

        var operation = definition.Operation;
        LinearForm Atom(OriginRootKind kind) => LinearForm.Root(new OriginRoot(kind, value), width);
        switch (operation.Opcode)
        {
            case MachineOpcode.Copy when operation.Inputs.Length == 1:
            case MachineOpcode.Truncate when operation.Inputs.Length == 1:
                // 截断在环里是精确的：低 w 位的线性形就是原线性形模 2^w。拷贝到更宽的寄存器不是线性的（见下面的扩展）。
                return Fit(operation.Inputs[0], width, OriginRootKind.Computed) ?? Atom(OriginRootKind.Computed);

            case MachineOpcode.ZeroExtend when operation.Inputs.Length == 1:
                return ExtendedByOperation(operation, width, signed: false, Atom);

            case MachineOpcode.SignExtend when operation.Inputs.Length == 1:
                return ExtendedByOperation(operation, width, signed: true, Atom);

            case MachineOpcode.MultiplySubtract when operation.Inputs.Length is 2 or 3 && !RegisterOperandModifier.Has(operation, Method.Abi):
            case MachineOpcode.Subtract when operation.Inputs.Length == 2
                && operation.Attributes?.GetValueOrDefault("mnemonic") is "mneg" or "smnegl" or "umnegl"
                && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
                var isLong32 = width == 64 && mnemonic is "smsubl" or "umsubl" or "smnegl" or "umnegl";
                var signed32 = mnemonic is "smsubl" or "smnegl";
                var left = isLong32 ? Extend32(operation.Inputs[0], signed32) : Fit(operation.Inputs[0], width, OriginRootKind.ZeroExtended);
                var right = isLong32 ? Extend32(operation.Inputs[1], signed32) : Fit(operation.Inputs[1], width, OriginRootKind.ZeroExtended);
                var product = left is { IsConstant: true } && right is not null
                    ? right.Times(left.Constant)
                    : right is { IsConstant: true } && left is not null
                        ? left.Times(right.Constant)
                        : null;
                if (product is null)
                {
                    return Atom(OriginRootKind.Computed);
                }

                if (operation.Inputs.Length == 2)
                {
                    return product.Times(-1);
                }

                var minuend = Fit(operation.Inputs[2], width, OriginRootKind.ZeroExtended);
                return minuend is null ? Atom(OriginRootKind.Computed) : minuend.Minus(product);
            }

            case MachineOpcode.Add or MachineOpcode.Subtract when operation.Inputs.Length == 2:
            {
                // 比运算窄的操作数是写 w 寄存器留下的：高位是 0（零扩展）。最后一个寄存器操作数可以带移位 / 扩展修饰。
                var left = Fit(operation.Inputs[0], width, OriginRootKind.ZeroExtended);
                var right = Modified(operation, operation.Inputs[1], width);
                if (left is null || right is null)
                {
                    return Atom(OriginRootKind.Computed);
                }

                return operation.Opcode == MachineOpcode.Add ? left.Plus(right) : left.Minus(right);
            }

            case MachineOpcode.Multiply when operation.Inputs.Length is 2 or 3 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
                var sourceWidth = AttributeInt(operation, "source-width");
                var signedAttr = string.Equals(operation.Attributes?.GetValueOrDefault("signedness"), "signed", StringComparison.OrdinalIgnoreCase);
                LinearForm? left;
                LinearForm? right;
                LinearForm? addend = null;
                if (operation.Inputs.Length == 2)
                {
                    if ((mnemonic is "smull" or "umull" || (sourceWidth == 32 && mnemonic is null or "mul" or "imul")) && width == 64)
                    {
                        var signed = mnemonic == "smull" || (mnemonic is not "umull" && signedAttr);
                        left = Extend32(operation.Inputs[0], signed);
                        right = Extend32(operation.Inputs[1], signed);
                    }
                    else if (mnemonic is null or "mul" or "imul")
                    {
                        left = Fit(operation.Inputs[0], width, OriginRootKind.ZeroExtended);
                        right = Fit(operation.Inputs[1], width, OriginRootKind.ZeroExtended);
                    }
                    else
                    {
                        return Atom(OriginRootKind.Computed);
                    }
                }
                else
                {
                    // ARM64 madd / smaddl / umaddl（或 Arm32 mla）：Inputs = [n, m, a]，结果为 a + ext(n) * ext(m)。
                    if (mnemonic is null or "madd" or "mla")
                    {
                        left = Fit(operation.Inputs[0], width, OriginRootKind.ZeroExtended);
                        right = Fit(operation.Inputs[1], width, OriginRootKind.ZeroExtended);
                        addend = Fit(operation.Inputs[2], width, OriginRootKind.ZeroExtended);
                    }
                    else if (mnemonic is "smaddl" or "umaddl" && width == 64)
                    {
                        var signed = mnemonic == "smaddl";
                        left = Extend32(operation.Inputs[0], signed);
                        right = Extend32(operation.Inputs[1], signed);
                        addend = Fit(operation.Inputs[2], 64, OriginRootKind.ZeroExtended);
                    }
                    else
                    {
                        return Atom(OriginRootKind.Computed);
                    }

                    if (addend is null)
                    {
                        return Atom(OriginRootKind.Computed);
                    }
                }

                var product = left is { IsConstant: true } && right is not null
                    ? right.Times(left.Constant)
                    : right is { IsConstant: true } && left is not null
                        ? left.Times(right.Constant)
                        : null;
                return product is null
                    ? Atom(OriginRootKind.Computed)
                    : addend is not null
                        ? addend.Plus(product)
                        : product;
            }

            case MachineOpcode.ShiftLeft when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var shifted = Fit(operation.Inputs[0], width, OriginRootKind.ZeroExtended);
                var amount = FormOf(operation.Inputs[1]);
                if (shifted is null || !amount.IsConstant)
                {
                    return Atom(OriginRootKind.Computed);
                }

                if (Abi.Architecture is TargetArchitecture.Arm64 or TargetArchitecture.X64 && width is 32 or 64)
                {
                    var shift = unchecked((int)(amount.Constant & (width - 1)));
                    return shift == 0 ? shifted : shifted.Times(1L << shift);
                }

                var rawShift = unchecked((int)(amount.Constant & 0xFF));
                return rawShift < width
                    ? (rawShift == 0 ? shifted : shifted.Times(1L << rawShift))
                    : LinearForm.Const(0, width);
            }

            case MachineOpcode.And when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var left = FormOf(operation.Inputs[0]);
                var right = FormOf(operation.Inputs[1]);
                var invert = operation.Attributes?.GetValueOrDefault("invert-rhs") == "true";
                if (left.IsConstant && right.IsConstant)
                {
                    return LinearForm.Const(left.Constant & (invert ? ~right.Constant : right.Constant), width);
                }

                if (width == Abi.PointerBits && (left.IsConstant ^ right.IsConstant))
                {
                    var constForm = right.IsConstant ? right : left;
                    var nonConstForm = right.IsConstant ? left : right;
                    if (!invert || right.IsConstant)
                    {
                        var effectiveMask = invert ? ~constForm.Constant : constForm.Constant;
                        var clearBits = width == 64 ? ~effectiveMask : (~effectiveMask) & ((1L << width) - 1);
                        if (clearBits > 0
                            && (clearBits & (clearBits + 1)) == 0
                            && clearBits < AbiSpec.StackAlignmentBytes
                            && nonConstForm.Width == width
                            && nonConstForm.TrySingleRoot(out var stackRoot, out var disp)
                            && stackRoot.Kind == OriginRootKind.EntryStack)
                        {
                            return nonConstForm.Offset((disp & ~clearBits) - disp);
                        }
                    }
                }

                return Atom(OriginRootKind.Computed);
            }

            case MachineOpcode.Xor when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var left = FormOf(operation.Inputs[0]);
                var right = FormOf(operation.Inputs[1]);
                var invert = operation.Attributes?.GetValueOrDefault("invert-rhs") == "true";
                return left.IsConstant && right.IsConstant
                    ? LinearForm.Const(left.Constant ^ (invert ? ~right.Constant : right.Constant), width)
                    : Atom(OriginRootKind.Computed);
            }

            case MachineOpcode.LogicalShiftRight when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var left = FormOf(operation.Inputs[0]);
                var amount = FormOf(operation.Inputs[1]);
                if (!left.IsConstant || !amount.IsConstant)
                {
                    return Atom(OriginRootKind.Computed);
                }

                int shift;
                if (Abi.Architecture is TargetArchitecture.Arm64 or TargetArchitecture.X64 && width is 32 or 64)
                {
                    shift = unchecked((int)(amount.Constant & (width - 1)));
                }
                else
                {
                    var rawShift = unchecked((int)(amount.Constant & 0xFF));
                    if (rawShift >= width)
                    {
                        return LinearForm.Const(0, width);
                    }

                    shift = rawShift;
                }

                return LinearForm.Const(width == 32 ? (long)((uint)left.Constant >> shift) : unchecked((long)((ulong)left.Constant >> shift)), width);
            }

            case MachineOpcode.ArithmeticShiftRight when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var left = FormOf(operation.Inputs[0]);
                var amount = FormOf(operation.Inputs[1]);
                if (!left.IsConstant || !amount.IsConstant)
                {
                    return Atom(OriginRootKind.Computed);
                }

                int shift;
                if (Abi.Architecture is TargetArchitecture.Arm64 or TargetArchitecture.X64 && width is 32 or 64)
                {
                    shift = unchecked((int)(amount.Constant & (width - 1)));
                }
                else
                {
                    var rawShift = unchecked((int)(amount.Constant & 0xFF));
                    if (rawShift >= width)
                    {
                        var sign = width == 32 ? ((int)left.Constant < 0 ? -1L : 0L) : (left.Constant < 0 ? -1L : 0L);
                        return LinearForm.Const(sign, width);
                    }

                    shift = rawShift;
                }

                return LinearForm.Const(width == 32 ? (long)((int)left.Constant >> shift) : left.Constant >> shift, width);
            }

            case MachineOpcode.Or when operation.Inputs.Length == 2 && !RegisterOperandModifier.Has(operation, Method.Abi):
            {
                var left = FormOf(operation.Inputs[0]);
                var right = FormOf(operation.Inputs[1]);
                var invert = operation.Attributes?.GetValueOrDefault("invert-rhs") == "true";
                if (left.IsConstant && right.IsConstant)
                {
                    return LinearForm.Const(left.Constant | (invert ? ~right.Constant : right.Constant), width);
                }

                // `orn`（invert-rhs == "true"）不是普通按位或，绝不能走对齐栈地址 `orr` 规则。
                if (invert || width != Abi.PointerBits)
                {
                    return Atom(OriginRootKind.Computed);
                }

                // 对齐的栈地址按位或一个小常数就是加：入口 sp 按 StackAlignmentBytes 对齐，
                // 与小常数没有重叠的位时「或」就是「加」。
                var aligned = right.IsConstant ? left : left.IsConstant ? right : null;
                var bits = right.IsConstant ? right.Constant : left.Constant;
                return aligned is not null
                    && aligned.Width == Abi.PointerBits
                    && bits > 0
                    && bits < AbiSpec.StackAlignmentBytes
                    && aligned.TrySingleRoot(out var stack, out var displacement)
                    && stack.Kind == OriginRootKind.EntryStack
                    && (displacement & bits) == 0
                        ? aligned.Offset(bits)
                        : Atom(OriginRootKind.Computed);
            }

            case MachineOpcode.Load or MachineOpcode.Store when IsWriteback(operation, described):
                // 变址写回：新基址 = 旧基址 + 写回量（前变址与后变址一样，差别只在这次访存用哪个地址）。
                return AddressInput(operation) is { } address
                    && Fit(operation.Inputs[address], width, OriginRootKind.ZeroExtended) is { } old
                    && AttributeInt(operation, "writeback-offset") is { } update
                        ? old.Offset(update)
                        : Atom(OriginRootKind.Computed);

            case MachineOpcode.Load:
                return Atom(OriginRootKind.Memory);

            case MachineOpcode.Call or MachineOpcode.TailCall:
                return Atom(OriginRootKind.Call);

            case MachineOpcode.Phi:
                return _agreedPhis.TryGetValue(value, out var agreed) ? agreed : Atom(OriginRootKind.Phi);

            case MachineOpcode.Select:
                return Atom(OriginRootKind.Select);

            default:
                // And / Or / Xor / 右移 / 除法 / 非常数乘 / 浮点 / Piece / Subpiece / BitCast / Address（没折成常数的）/ Opaque……
                return Atom(OriginRootKind.Computed);
        }
    }

    /// <summary>
    /// 把一颗值用到 <paramref name="width"/> 位的运算里：同宽原样；更宽的取低位（精确）；更窄的是隐式扩展——
    /// 常数直接扩，否则成 <paramref name="widening"/> 那种根（<see cref="OriginRootKind.Computed"/> 表示这里不该出现加宽，返回 null）。
    /// </summary>
    private LinearForm? Fit(SsaValueId value, int width, OriginRootKind widening)
    {
        var form = FormOf(value);
        if (form.Width == width)
        {
            return form;
        }

        if (form.Width > width)
        {
            return Narrow(form, width);
        }

        return widening switch
        {
            OriginRootKind.ZeroExtended => Extended(value, width, signed: false),
            OriginRootKind.SignExtended => Extended(value, width, signed: true),
            _ => null
        };
    }

    private static LinearForm Narrow(LinearForm form, int width)
    {
        var narrowed = LinearForm.Const(form.Constant, width);
        foreach (var (root, coefficient) in form.Terms)
        {
            narrowed = narrowed.Plus(LinearForm.Root(root, width).Times(coefficient));
        }

        return narrowed;
    }

    private LinearForm Extend32(SsaValueId operand, bool signed, int? targetWidth = null)
    {
        var destWidth = targetWidth ?? Abi.PointerBits;
        var source = FormOf(operand);
        if (destWidth == 32)
        {
            return source.Width == 32 ? source : Narrow(source, 32);
        }

        if (source.IsConstant)
        {
            var low = unchecked((int)source.Constant);
            return LinearForm.Const(signed ? low : unchecked((uint)low), destWidth);
        }

        return LinearForm.Root(new OriginRoot(signed ? OriginRootKind.SignExtended : OriginRootKind.ZeroExtended, operand), destWidth);
    }

    private LinearForm ExtendedByOperation(
        SsaOperation operation,
        int width,
        bool signed,
        Func<OriginRootKind, LinearForm> atom)
    {
        var source = operation.Inputs[0];
        var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
        int? sourceBits = AttributeInt(operation, "source-width") is { } attrBits and > 0
            ? (int)attrBits
            : mnemonic switch
            {
                "sxtb" or "uxtb" => 8,
                "sxth" or "uxth" => 16,
                "sxtw" or "uxtw" => 32,
                _ => null
            };
        if (sourceBits is { } bits)
        {
            var form = FormOf(source);
            if (form.IsConstant)
            {
                long value = bits switch
                {
                    8 => signed ? (sbyte)form.Constant : (byte)form.Constant,
                    16 => signed ? (short)form.Constant : (ushort)form.Constant,
                    32 => signed ? unchecked((int)form.Constant) : unchecked((uint)form.Constant),
                    _ => form.Constant
                };
                return LinearForm.Const(value, width);
            }

            if (bits == 32 && width == 64)
            {
                return Extend32(source, signed, 64);
            }

            if (bits == 32 && width == 32)
            {
                return Fit(source, 32, OriginRootKind.ZeroExtended) ?? atom(OriginRootKind.Computed);
            }

            // sxtb/sxth/uxtb/uxth 截断高位后再扩展：非常量输入不是线性的，绝不能当成恒等返回。
            return atom(OriginRootKind.Computed);
        }

        return Extended(source, width, signed);
    }

    private LinearForm Extended(SsaValueId source, int width, bool signed)
    {
        var form = FormOf(source);
        if (form.Width >= width)
        {
            return form.Width == width ? form : Narrow(form, width);
        }

        if (form.IsConstant)
        {
            // Constant 已按源宽度符号扩展存着；零扩展时把高位清掉。
            var bits = signed || form.Width >= 64 ? form.Constant : form.Constant & ((1L << form.Width) - 1);
            return LinearForm.Const(bits, width);
        }

        return LinearForm.Root(new OriginRoot(signed ? OriginRootKind.SignExtended : OriginRootKind.ZeroExtended, source), width);
    }

    /// <summary>加减的最后一个寄存器操作数：<c>lsl #k</c> 是乘 2^k，<c>sxtw / uxtw #k</c> 是低 32 位扩展后乘 2^k；别的修饰不是线性的。</summary>
    private LinearForm? Modified(SsaOperation operation, SsaValueId operand, int width)
    {
        if (!RegisterOperandModifier.Has(operation, Method.Abi))
        {
            return Fit(operand, width, OriginRootKind.ZeroExtended);
        }

        if (!RegisterOperandModifier.TryParse(operation, out var modifier, Method.Abi) || modifier.Amount is < 0 or >= 64)
        {
            return null;
        }

        switch (modifier.Kind)
        {
            case RegisterOperandModifier.Kind.ShiftLeft:
                return Fit(operand, width, OriginRootKind.ZeroExtended)?.Times(1L << modifier.Amount);
            case RegisterOperandModifier.Kind.SignExtend or RegisterOperandModifier.Kind.ZeroExtend when modifier.SourceBits == 32 && width == 64:
            {
                var source = FormOf(operand);
                var signed = modifier.Kind == RegisterOperandModifier.Kind.SignExtend;
                LinearForm extended;
                if (source.IsConstant)
                {
                    var low = unchecked((int)source.Constant);
                    extended = LinearForm.Const(signed ? low : unchecked((uint)low), 64);
                }
                else
                {
                    extended = LinearForm.Root(new OriginRoot(signed ? OriginRootKind.SignExtended : OriginRootKind.ZeroExtended, operand), 64);
                }

                return extended.Times(1L << modifier.Amount);
            }

            default:
                return null;
        }
    }

    private MemorySite? SiteOf(SsaOperation operation, BlockId block)
    {
        var pointerBits = Abi.PointerBits;
        if (AddressInput(operation) is not { } addressInput
            || Fit(operation.Inputs[addressInput], pointerBits, OriginRootKind.ZeroExtended) is not { } address)
        {
            return null;
        }

        if (AttributeInt(operation, "indexInput") is { } indexAt && indexAt >= 0 && indexAt < operation.Inputs.Length)
        {
            var indexInput = (int)indexAt;
            var shift = AttributeInt(operation, "index-shift") ?? 0;
            var indexExtend = operation.Attributes?.GetValueOrDefault("index-extend")?.ToLowerInvariant();
            var text = Abi.Architecture == TargetArchitecture.Arm64
                ? (operation.Attributes?.GetValueOrDefault("operand-text") ?? string.Empty)
                : string.Empty;
            var index = FormOf(operation.Inputs[indexInput]);
            // 下标操作数显式带 sxtw/uxtw 时，即使 SSA 值宽度为 64（如 `[x19, w20, sxtw #3]`），
            // 也必须从低 32 位按声明的扩展方式加宽到指针宽度。
            var hasSxtw = indexExtend == "sxtw" || text.Contains("sxtw", StringComparison.OrdinalIgnoreCase);
            var hasUxtw = indexExtend == "uxtw" || text.Contains("uxtw", StringComparison.OrdinalIgnoreCase);
            var wide = hasSxtw
                ? Extend32(operation.Inputs[indexInput], signed: true, pointerBits)
                : hasUxtw
                    ? Extend32(operation.Inputs[indexInput], signed: false, pointerBits)
                    : index.Width == pointerBits
                        ? index
                        : Fit(operation.Inputs[indexInput], pointerBits, OriginRootKind.ZeroExtended)
                          ?? Extended(operation.Inputs[indexInput], pointerBits, signed: false);
            if (shift is < 0 or >= 64)
            {
                return null;
            }

            address = address.Plus(wide.Times(1L << (int)shift));
        }

        // 后变址（`[x23], #12`）的访问地址是基址本身：位移属性是 0，写回量另记。
        address = address.Offset(AttributeInt(operation, "displacement") ?? 0);
        var isStore = operation.Opcode == MachineOpcode.Store;
        var values = isStore
            ? operation.Inputs.Take(addressInput).ToImmutableArray()
            : operation.Outputs.Where(output => !Method.Values.TryGetValue(output, out var described) || !IsWriteback(operation, described)).ToImmutableArray();
        return new MemorySite(operation, block, isStore, address, (int)(AttributeInt(operation, "size") ?? 0), values);
    }

    private static int? AddressInput(SsaOperation operation) =>
        AttributeInt(operation, "addressInput") is { } index && index >= 0 && index < operation.Inputs.Length ? (int)index : null;

    /// <summary>这个输出是不是变址写回的基址寄存器（不是读出来的数据）。</summary>
    private static bool IsWriteback(SsaOperation operation, SsaValue output) =>
        operation.Attributes is { } attributes
        && attributes.GetValueOrDefault("writeback") == "true"
        && attributes.GetValueOrDefault("base-register") is { } register
        && string.Equals(register, output.Variable, StringComparison.Ordinal);

    private static long? AttributeInt(SsaOperation operation, string name) =>
        operation.Attributes is { } attributes
        && attributes.TryGetValue(name, out var text)
        && long.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var value)
            ? value
            : null;
}
