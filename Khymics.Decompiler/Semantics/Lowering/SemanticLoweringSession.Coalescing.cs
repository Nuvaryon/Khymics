using System.Globalization;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// φ 拷贝的合并（出 SSA 时的 copy coalescing）。
///
/// SSA 把同一个寄存器切成若干版本，出 SSA 时每条 φ 边都要落一条拷贝
/// （<c>x20_v74 = x20</c>）。照实发出来，一个循环变量会以两三个名字轮流出现，每轮末尾多两
/// 行搬运；<c>for</c> 的步进也认不出来了——步进写的是 <c>x20</c>，循环读的是 <c>x20_v74</c>。
///
/// 合并的做法是让源值在自己的定义处就直接写进 φ 目标那个变量，边上的搬运随之消失。
/// 允许这么改写的条件是两者不干扰：
/// <list type="number">
/// <item>源值在整个方法里只被这条 φ 用过一次——拷贝之后它必然是死的，改名不影响别人；</item>
/// <item>源值的定义就在这条边的起点块里——否则没有"提前写"这个位置可言；</item>
/// <item>目标值在起点块的出口不活跃，且定义点之后的这一段里也没人再读它——
/// 提前覆盖目标不会被任何读看见。活跃性用的是标准的块级活跃分析，
/// 它已经把"φ 目标在前驱出口不算活跃、φ 实参算在对应边上"处理好了。</item>
/// </list>
/// 常量源不合并：那种拷贝本身就是 <c>i = 0</c>，已经是源码的样子。
/// </summary>
internal sealed partial class SemanticLoweringSession
{
    private readonly Dictionary<SsaValueId, SsaValueId> _coalesced = [];
    private Dictionary<SsaValueId, int>? _webSizes;
    private Dictionary<SsaOperation, (BlockId Block, int Index)>? _operationPositions;

    /// <summary>
    /// 出 SSA 合并之后，在 <paramref name="use"/> 处再读一遍 <paramref name="address"/> 的输入还是不是那些值。合并让一个 φ web 的几个版本
    /// 共用一个变量，web 里另一个版本的定义（循环步进）只要落在算地址那条与访存之间，访存处同名变量就已经是新值：
    /// <c>add x8, arr, k, lsl #2; k = k + 1; str wzr, [x8, #32]</c> 写的是旧 k 那一格，顺着地址定义写成 <c>arr[k] = 0</c> 却排在 <c>k++</c>
    /// 之后，就成了下一格（TournamentManager.PrepareSeason 的 days_synced）。同一块里逐条看中间那段；跨块时变量还有别的版本就不认。
    /// </summary>
    private bool AddressInputsReadableAt(SsaOperation address, SsaOperation use)
    {
        if (_coalesced.Count == 0)
        {
            return true;
        }

        foreach (var input in address.Inputs)
        {
            var variable = Representative(input);
            if (WebSize(variable) <= 1)
            {
                continue;
            }

            var positions = OperationPositions();
            if (!positions.TryGetValue(address, out var start)
                || !positions.TryGetValue(use, out var end)
                || start.Block != end.Block
                || start.Index >= end.Index)
            {
                return false;
            }

            var operations = _source.Blocks[start.Block].Operations;
            for (var index = start.Index + 1; index < end.Index; index++)
            {
                foreach (var output in operations[index].Outputs)
                {
                    if (output != input && Representative(output) == variable)
                    {
                        return false;
                    }
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 地址值 <paramref name="address"/> 按 <see cref="ReconstructScaledAddress"/> 沿定义链往回重建成表达式时，被展开的每条定义
    /// （拷贝、乘 / 乘加、加）读的输入在 <paramref name="use"/> 处都还是同一个值（<see cref="AddressInputsReadableAt"/>）。
    /// 不展开的定义（<c>sxtw x24, w22</c>、读、调用、φ）在访存处按变量读，它的输入在不在访存处已无所谓——
    /// 再往里查会把跨块的循环计数器也算成过时下标，整条 <c>_cards[i]</c> 退回成 <c>load.compound</c>。
    /// </summary>
    private bool AddressChainReadableAt(SsaValueId address, SsaOperation use, int depth = 0)
    {
        if (_coalesced.Count == 0 || depth > 8 || Definition(address) is not { } definition)
        {
            return true;
        }

        var expanded = definition.Opcode switch
        {
            MachineOpcode.Copy => definition.Inputs.Length == 1,
            MachineOpcode.Multiply or MachineOpcode.Add => definition.Inputs.Length >= 2,
            _ => false
        };
        return !expanded
            || AddressInputsReadableAt(definition, use)
            && definition.Inputs.All(input => AddressChainReadableAt(input, use, depth + 1));
    }

    /// <summary>合并进同一个变量的 SSA 版本有几个（含代表元自己）。</summary>
    private int WebSize(SsaValueId variable)
    {
        if (_webSizes is null)
        {
            _webSizes = [];
            foreach (var member in _coalesced.Keys)
            {
                var representative = Representative(member);
                _webSizes[representative] = _webSizes.GetValueOrDefault(representative, 1) + 1;
            }
        }

        return _webSizes.GetValueOrDefault(variable, 1);
    }

    private Dictionary<SsaOperation, (BlockId Block, int Index)> OperationPositions()
    {
        if (_operationPositions is null)
        {
            _operationPositions = new Dictionary<SsaOperation, (BlockId, int)>(ReferenceEqualityComparer.Instance);
            foreach (var block in _source.Blocks.Values)
            {
                for (var index = 0; index < block.Operations.Length; index++)
                {
                    _operationPositions.TryAdd(block.Operations[index], (block.Id, index));
                }
            }
        }

        return _operationPositions;
    }

    /// <summary>合并后代表这个值的那个值；带路径压缩的并查集，无深度 8 截断且无环。</summary>
    private SsaValueId Representative(SsaValueId id)
    {
        var root = id;
        var guard = 0;
        while (_coalesced.TryGetValue(root, out var next) && next != root && guard++ < 4096)
        {
            root = next;
        }

        var current = id;
        while (current != root && _coalesced.TryGetValue(current, out var next) && next != root)
        {
            _coalesced[current] = root;
            current = next;
        }

        return root;
    }

    private SsaLivenessResult? _ssaLiveness;

    private SsaLivenessResult Liveness() => _ssaLiveness ??= SsaLivenessAnalysis.Compute(_source);

    private void BuildCoalescing()
    {
        if (_phiCopies.Count == 0)
        {
            return;
        }

        var useBlocks = new Dictionary<SsaValueId, HashSet<BlockId>>();
        var definitions = new Dictionary<SsaValueId, (BlockId Block, int Index)>();
        var usedOutsideCalls = new HashSet<SsaValueId>();
        foreach (var block in _source.Blocks.Values)
        {
            for (var index = 0; index < block.Operations.Length; index++)
            {
                var operation = block.Operations[index];
                var isCall = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall;
                foreach (var input in operation.Inputs)
                {
                    Record(useBlocks, input, block.Id);
                    if (!isCall)
                    {
                        usedOutsideCalls.Add(input);
                    }
                }

                // φ 实参读的是这条边的起点块，不是 φ 所在的块。
                foreach (var input in operation.PhiInputs)
                {
                    Record(useBlocks, input.Value, input.Predecessor);
                }

                foreach (var output in operation.Outputs)
                {
                    definitions[output] = (block.Id, index);
                }
            }
        }

        // 每个 φ 目标可能在哪些块里被写：各前驱块（拷贝落在它们末尾），以及那些前驱送来的
        // 源值各自的定义块（那条拷贝若也被合并，写就发生在定义处）。两种都算，宁可保守。
        var writeSites = new Dictionary<SsaValueId, HashSet<BlockId>>();
        foreach (var ((edgeSource, _), copies) in _phiCopies)
        {
            foreach (var copy in copies)
            {
                Record(writeSites, copy.Target, edgeSource);
                if (definitions.TryGetValue(copy.Source, out var site))
                {
                    Record(writeSites, copy.Target, site.Block);
                }
            }
        }

        // 异常边一并参与合并。活跃性看得见异常后继（SsaBlock.Successors 来自含异常边的机器层
        // 图），而且异常边上根本无处安放拷贝——真机上从抛出点到落地点之间不执行任何指令。
        // 不合并的话，那组 φ 拷贝只能落进一个合成的边块，等于凭空造出一段不存在的代码。
        var liveness = Liveness();
        var liveIn = liveness.LiveIn;
        var liveOut = liveness.LiveOut;

        // 维护每个合并 Web 的完整成员集与定义/写点集（Chaitin/Briggs Web 合并语义）：
        // 传递合并 `s1 → phi1 → phi2` 时合并两个 Web 的定义点与活跃范围，彻底杜绝 s1 踩掉仍活跃的 phi2、
        // 共享源被后一条静默覆写以及 2 块交替 φ 形成环！
        var webMembers = new Dictionary<SsaValueId, List<SsaValueId>>();
        var webDefs = new Dictionary<SsaValueId, List<(BlockId Block, int Index)>>();
        var webWriteSites = new Dictionary<SsaValueId, HashSet<BlockId>>();

        List<SsaValueId> MembersOf(SsaValueId rep)
        {
            if (!webMembers.TryGetValue(rep, out var list))
            {
                list = [rep];
                webMembers[rep] = list;
            }

            return list;
        }

        List<(BlockId Block, int Index)> DefsOf(SsaValueId rep)
        {
            if (!webDefs.TryGetValue(rep, out var list))
            {
                list = definitions.TryGetValue(rep, out var site) ? [site] : [];
                webDefs[rep] = list;
            }

            return list;
        }

        HashSet<BlockId> WriteSitesOf(SsaValueId rep)
        {
            if (!webWriteSites.TryGetValue(rep, out var set))
            {
                set = writeSites.TryGetValue(rep, out var raw) ? [.. raw] : [];
                webWriteSites[rep] = set;
            }

            return set;
        }

        bool IsLiveAfterDef((BlockId Block, int Index) defSite, SsaValueId other)
        {
            if (!_source.Blocks.TryGetValue(defSite.Block, out var owner))
            {
                return false;
            }

            var defOp = owner.Operations[defSite.Index];
            var otherInLiveOut = liveOut.TryGetValue(defSite.Block, out var blockLiveOut) && blockLiveOut.Contains(other);
            var otherInLiveIn = liveIn.TryGetValue(defSite.Block, out var blockLiveIn) && blockLiveIn.Contains(other);

            if (defOp.Opcode == MachineOpcode.Phi)
            {
                // Phi 定义发生在块入口（与本块所有 Phi 同时生效）：
                // 仅在入口前已活跃（LiveIn）或本块另一条仍活跃的 Phi 输出才会与之干涉；
                // 本块后续指令才定义的新值（如循环步进 Next）在 Phi 处尚未诞生，绝不与之干涉。
                if (otherInLiveIn)
                {
                    return true;
                }

                return definitions.TryGetValue(other, out var otherPhiDef)
                    && otherPhiDef.Block == defSite.Block
                    && owner.Operations[otherPhiDef.Index].Opcode == MachineOpcode.Phi
                    && (otherInLiveOut || ReadsAfter(owner, otherPhiDef.Index, other));
            }

            var definedBefore = otherInLiveIn
                || (definitions.TryGetValue(other, out var otherDef)
                    ? otherDef.Block == defSite.Block && otherDef.Index < defSite.Index
                    : defSite.Block == _source.EntryBlock);
            return definedBefore && (otherInLiveOut || ReadsAfter(owner, defSite.Index, other));
        }

        bool WebsInterfere(SsaValueId webA, SsaValueId webB)
        {
            var membersA = MembersOf(webA);
            var membersB = MembersOf(webB);
            var defsA = DefsOf(webA);
            var defsB = DefsOf(webB);

            foreach (var defA in defsA)
            {
                foreach (var memberB in membersB)
                {
                    if (IsLiveAfterDef(defA, memberB))
                    {
                        return true;
                    }
                }
            }

            foreach (var defB in defsB)
            {
                foreach (var memberA in membersA)
                {
                    if (IsLiveAfterDef(defB, memberA))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        bool WebTypesCompatible(SsaValueId webA, SsaValueId webB)
        {
            var membersA = MembersOf(webA);
            var membersB = MembersOf(webB);
            foreach (var a in membersA)
            {
                var aClass = Classify(a);
                var aExact = ConcreteValueOrEnumKey(a);
                foreach (var b in membersB)
                {
                    var bClass = Classify(b);
                    if (aClass != bClass
                        && aClass != StorageClass.Unclassified
                        && bClass != StorageClass.Unclassified)
                    {
                        return false;
                    }

                    // 两个不同具体值类型结构体（如 Vector3 与 Color）或两个不同具体枚举类型绝不能合进同一个局部。
                    var bExact = ConcreteValueOrEnumKey(b);
                    if (aExact is { } leftExact
                        && bExact is { } rightExact
                        && (leftExact.IsEnum != rightExact.IsEnum
                            || !Model.TypeKey.SameDefinition(leftExact.Key, rightExact.Key)))
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        var mergedSources = new Dictionary<SsaValueId, List<(BlockId Definition, BlockId Edge)>>();
        // 只被调用 / 返回按 ABI 推测性地当 x8 读的 φ（TypeConstraintPropagationPass.SpeculativeResultRegisterWebs）不是源码里的变量，
        // 并进去没有好处：各输入类别不一致时（枚举字段读与引用数组的元素读——后者解不出类型、算未分类）不往里并。
        var speculative = TypeConstraintPropagationPass.SpeculativeResultRegisterWebs(_source);
        foreach (var ((sourceBlock, targetBlock), copies) in _phiCopies)
        {
            if (!_source.Blocks.TryGetValue(sourceBlock, out var block))
            {
                continue;
            }

            var placeholders = IsDeadEnd(targetBlock)
                ? PlaceholderCallInputs(targetBlock, usedOutsideCalls, useBlocks)
                : null;
            foreach (var copy in copies)
            {
                if (placeholders is not null && placeholders.Contains(copy.Target)
                    || speculative.Contains(copy.Target) && TargetClasses(copy.Target).Distinct().Skip(1).Any())
                {
                    continue;
                }

                var srcRep = Representative(copy.Source);
                var tgtRep = Representative(copy.Target);
                if (srcRep == tgtRep)
                {
                    continue;
                }

                if (!definitions.TryGetValue(copy.Source, out var definition)
                    || !_source.Blocks.TryGetValue(definition.Block, out var owner)
                    || !liveOut.TryGetValue(definition.Block, out var live)
                    || live.Contains(copy.Target)
                    || ReadsAfter(owner, definition.Index, copy.Target)
                    || !IsLocalValued(copy.Source)
                    || !SameStorageClass(copy.Source, copy.Target)
                    || !WebTypesCompatible(srcRep, tgtRep)
                    || !UsedOnlyIn(useBlocks, copy.Source, definition.Block, sourceBlock))
                {
                    continue;
                }

                // 传递 Web 干涉检查：合并后两个 Web 的所有定义与活跃范围均不得冲突。
                if (WebsInterfere(srcRep, tgtRep))
                {
                    continue;
                }

                // 传递合并（如 s1 → phi1 → phi2）必须双向验证整个 Web 的所有定义与先前合并源：
                // 1) tgtRep 的任意写点不能踩掉 srcRep 任何定义流向 sourceBlock / 其先前边的路径；
                // 2) srcRep 的任意写点不能踩掉 tgtRep 先前已合并来源流向其对应边的路径。
                var tgtWrites = WriteSitesOf(tgtRep);
                var srcWrites = WriteSitesOf(srcRep);
                var srcDefs = DefsOf(srcRep);
                if (definition.Block != sourceBlock
                    && Clobbered(tgtWrites, definition.Block, sourceBlock, targetBlock))
                {
                    continue;
                }

                var transitiveClobber = false;
                if (mergedSources.TryGetValue(srcRep, out var srcInherited))
                {
                    foreach (var inheritedPair in srcInherited)
                    {
                        if ((inheritedPair.Definition != inheritedPair.Edge
                                && Clobbered(tgtWrites, inheritedPair.Definition, inheritedPair.Edge, targetBlock))
                            || (inheritedPair.Definition != sourceBlock
                                && Clobbered(tgtWrites, inheritedPair.Definition, sourceBlock, targetBlock)))
                        {
                            transitiveClobber = true;
                            break;
                        }
                    }
                }

                if (!transitiveClobber)
                {
                    foreach (var srcDef in srcDefs)
                    {
                        if (srcDef.Block != sourceBlock
                            && Clobbered(tgtWrites, srcDef.Block, sourceBlock, targetBlock))
                        {
                            transitiveClobber = true;
                            break;
                        }
                    }
                }

                if (!transitiveClobber && mergedSources.TryGetValue(tgtRep, out var existingMerged))
                {
                    foreach (var existingPair in existingMerged)
                    {
                        if (existingPair.Definition != existingPair.Edge
                            && Clobbered(srcWrites, existingPair.Definition, existingPair.Edge, targetBlock))
                        {
                            transitiveClobber = true;
                            break;
                        }
                    }
                }

                if (transitiveClobber)
                {
                    continue;
                }

                // 同一个 φ 目标 Web 的另一路来源已经改名成它了：两路在同一块里定义时，后定义的把先定义的覆盖了。
                if (mergedSources.TryGetValue(tgtRep, out var others)
                    && others.Any(other =>
                        other.Definition == definition.Block
                        || srcDefs.Any(d => d.Block == other.Definition)
                        || other.Definition == sourceBlock && definition.Block != sourceBlock
                        || definition.Block == other.Edge && other.Definition != other.Edge))
                {
                    continue;
                }

                // 合并 srcRep → tgtRep（并查集 + 合并 Web 成员集 / 定义集 / 写点集 / 已合并来源）。
                _coalesced[srcRep] = tgtRep;
                MembersOf(tgtRep).AddRange(MembersOf(srcRep));
                DefsOf(tgtRep).AddRange(srcDefs);
                WriteSitesOf(tgtRep).UnionWith(srcWrites);
                if (others is null)
                {
                    mergedSources[tgtRep] = others = [];
                }

                others.Add((definition.Block, sourceBlock));
                if (mergedSources.TryGetValue(srcRep, out var inherited))
                {
                    others.AddRange(inherited);
                    mergedSources.Remove(srcRep);
                }
            }
        }
    }

    private Dictionary<BlockId, int>? _blockOrdinals;
    private int[][]? _successorOrdinals;
    private ulong[]?[]? _reachableBits;
    private int[]? _reachStack;
    private int _reachWords;

    /// <summary>
    /// 从定义块走到这条 φ 边的起点，中途是否可能有人改写 φ 目标。φ 所在的块也算一个写点：
    /// 从别的边进去时，那次写就发生在那里。定义块与本条边的起点不算——前者正是这次改写，
    /// 后者的写就是本条要省掉的拷贝。
    /// </summary>
    private bool Clobbered(
        IEnumerable<BlockId>? sites,
        BlockId definitionBlock,
        BlockId edgeSource,
        BlockId phiBlock) =>
        (sites ?? []).Append(phiBlock)
            .Where(site => site != definitionBlock && site != edgeSource)
            .Any(site => IsReachable(definitionBlock, site)
                && IsReachable(site, edgeSource));

    private bool IsReachable(BlockId from, BlockId to)
    {
        EnsureReachabilityGraph();
        if (!_blockOrdinals!.TryGetValue(from, out var fromOrdinal)
            || !_blockOrdinals.TryGetValue(to, out var toOrdinal))
        {
            return false;
        }

        var bits = ReachableBits(fromOrdinal);
        return (bits[toOrdinal >> 6] & (1UL << (toOrdinal & 63))) != 0;
    }

    private void EnsureReachabilityGraph()
    {
        if (_blockOrdinals is not null)
        {
            return;
        }

        var count = _source.Blocks.Count;
        var ordinals = new Dictionary<BlockId, int>(count);
        var blocks = new SsaBlock[count];
        var index = 0;
        foreach (var block in _source.Blocks.Values)
        {
            ordinals[block.Id] = index;
            blocks[index] = block;
            index++;
        }

        var successors = new int[count][];
        for (var i = 0; i < count; i++)
        {
            // 可达性图必须同时包含普通边与异常边：异常路径上经过写点同样会覆写 φ 目标。
            var targets = SuccessorTargets(blocks[i]).Concat(ExceptionTargets(blocks[i])).Distinct();
            var mapped = new List<int>();
            foreach (var target in targets)
            {
                if (ordinals.TryGetValue(target, out var ordinal))
                {
                    mapped.Add(ordinal);
                }
            }

            successors[i] = [.. mapped];
        }

        _blockOrdinals = ordinals;
        _successorOrdinals = successors;
        _reachWords = (count + 63) >> 6;
        _reachableBits = new ulong[count][];
        _reachStack = new int[count];
    }

    private ulong[] ReachableBits(int fromOrdinal)
    {
        if (_reachableBits![fromOrdinal] is { } cached)
        {
            return cached;
        }

        var bits = new ulong[_reachWords];
        var top = 0;

        void Visit(int target)
        {
            var word = target >> 6;
            var mask = 1UL << (target & 63);
            if ((bits[word] & mask) != 0)
            {
                return;
            }

            bits[word] |= mask;
            if (_reachableBits[target] is { } known)
            {
                for (var w = 0; w < _reachWords; w++)
                {
                    bits[w] |= known[w];
                }

                return;
            }

            _reachStack![top++] = target;
        }

        foreach (var successor in _successorOrdinals![fromOrdinal])
        {
            Visit(successor);
        }

        while (top > 0)
        {
            foreach (var successor in _successorOrdinals[_reachStack![--top]])
            {
                Visit(successor);
            }
        }

        _reachableBits[fromOrdinal] = bits;
        return bits;
    }

    private IEnumerable<BlockId> Successors(BlockId block) =>
        _source.Blocks.TryGetValue(block, out var found)
            ? SuccessorTargets(found)
            : [];

    /// <summary>没有任何后继的块：以不返回的调用（抛出助手）收尾。</summary>
    private bool IsDeadEnd(BlockId block) => !Successors(block).Any();

    /// <summary>
    /// 不返回的收尾块里那次调用读到的、却不是被调方真实实参的输入值。
    ///
    /// 调用按 ABI 一律读 x0-x7、v0-v7、x8 共 17 个寄存器。真实实参的位置：
    /// <list type="bullet">
    /// <item>解析到托管方法：接收者 + 各形参输入下标，再加紧随其后的那个整数寄存器
    /// （il2cpp 把 <c>MethodInfo*</c> 作为最后一个隐藏实参传入）；</item>
    /// <item>解析到运行时助手且记有实参个数：前 N 个整数寄存器；</item>
    /// <item>没解析出来的不返回调用：libil2cpp 2020–6000 的全部 NORETURN 助手
    /// （<c>il2cpp_codegen_raise_*</c>、<c>Exception::Raise</c>、<c>RaiseInvalidCastException</c>）
    /// 与 libc++abi 的 <c>__cxa_throw(obj, tinfo, dtor)</c> 最多三个指针 / 整数实参，
    /// 没有一个收浮点。</item>
    /// </list>
    /// 间接调用的目标寄存器算真实输入。只有在别处完全没被读过的值才算占位。
    /// </summary>
    private HashSet<SsaValueId> PlaceholderCallInputs(
        BlockId block,
        HashSet<SsaValueId> usedOutsideCalls,
        Dictionary<SsaValueId, HashSet<BlockId>> useBlocks)
    {
        var placeholders = new HashSet<SsaValueId>();
        if (!_source.Blocks.TryGetValue(block, out var found))
        {
            return placeholders;
        }

        var call = found.Operations
            .LastOrDefault(operation => operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall);
        if (call is null)
        {
            return placeholders;
        }

        var real = new HashSet<int>();
        if (_resolvers.Calls?.ResolveCall(_source, call) is { CanRewrite: true } managed)
        {
            if (managed.Value.ReceiverInputIndex is { } receiver)
            {
                real.Add(receiver);
            }

            foreach (var index in managed.Value.ArgumentInputIndices)
            {
                real.Add(index);
            }

            // 隐藏的 MethodInfo* 跟在最后一个整数实参后面。
            var lastInteger = real.Where(index => index < GeneralArgumentRegisters).DefaultIfEmpty(-1).Max();
            if (lastInteger + 1 < GeneralArgumentRegisters)
            {
                real.Add(lastInteger + 1);
            }
        }
        else if (TryResolveHelper(call, out var helper, out _) && helper.ArgumentCount is { } count)
        {
            for (var index = 0; index < Math.Min(count, GeneralArgumentRegisters); index++)
            {
                real.Add(index);
            }
        }
        else
        {
            for (var index = 0; index < UnresolvedNoreturnIntegerArguments; index++)
            {
                real.Add(index);
            }
        }

        if (call.Attributes?.TryGetValue("target-input-index", out var targetText) == true
            && int.TryParse(targetText, NumberStyles.Integer, CultureInfo.InvariantCulture, out var targetIndex))
        {
            real.Add(targetIndex);
        }

        for (var index = 0; index < call.Inputs.Length; index++)
        {
            var input = call.Inputs[index];
            if (real.Contains(index)
                || usedOutsideCalls.Contains(input)
                || useBlocks.TryGetValue(input, out var readers) && readers.Any(reader => reader != block))
            {
                continue;
            }

            // 同一个值若还占着某个真实位置（x0 与 x8 同值），仍算真实。
            var alsoReal = false;
            for (var other = 0; other < call.Inputs.Length; other++)
            {
                if (other != index && call.Inputs[other] == input && real.Contains(other))
                {
                    alsoReal = true;
                    break;
                }
            }

            if (!alsoReal)
            {
                placeholders.Add(input);
            }
        }

        return placeholders;
    }

    /// <summary>AAPCS64 整数实参寄存器 x0–x7 在调用输入里的个数（其后是 v0–v7，再是 x8）。</summary>
    private const int GeneralArgumentRegisters = 8;

    /// <summary>未解析的不返回助手最多读的整数实参数：<c>__cxa_throw(obj, tinfo, dtor)</c>。</summary>
    private const int UnresolvedNoreturnIntegerArguments = 3;

    private static void Record(
        Dictionary<SsaValueId, HashSet<BlockId>> useBlocks,
        SsaValueId value,
        BlockId block)
    {
        if (!useBlocks.TryGetValue(value, out var blocks))
        {
            blocks = [];
            useBlocks[value] = blocks;
        }

        blocks.Add(block);
    }

    /// <summary>
    /// 源值除了这条 φ 之外的读，是否都落在定义块或这条边的起点块里。改写定义点等于把值提前
    /// 写进目标那个变量，这两处的读照样读到它（块内定义必先于使用，块末的拷贝又在所有读之后）；
    /// 别处的读就不一定了——中间可能经过 φ 目标的另一次赋值，那时读到的是别的迭代的值。
    /// </summary>
    private static bool UsedOnlyIn(
        Dictionary<SsaValueId, HashSet<BlockId>> useBlocks,
        SsaValueId value,
        BlockId definitionBlock,
        BlockId edgeSource) =>
        !useBlocks.TryGetValue(value, out var blocks)
        || blocks.All(id => id == definitionBlock || id == edgeSource);

    /// <summary>
    /// 存储类别。同一个局部要装两个类别的值时，赋值两端都得插转换，而那些转换不是恒等的：
    /// bool 局部收一个整数写成 <c>!= 0</c>，读回去写成 <c>? 1 : 0</c>——<c>n + 1</c> 存进
    /// 字段就变成了 <c>1</c>。
    /// </summary>
    private enum StorageClass
    {
        /// <summary>类型未知或冲突：不知道会不会插转换，按可合并处理。</summary>
        Unclassified,
        Boolean,
        Integer,
        Real,
        Reference,
        Value
    }

    /// <summary>
    /// 两个值能否共用一个局部。判到类别为止：宽度不同的整数并成较宽的那个是无损的
    /// （AArch64 的 w 视图本就是同一个寄存器的低半），跨类别就不是了。
    ///
    /// φ 目标算的是它各路来源的类别：目标自己在 SSA 里只是个寄存器，类别得看汇进来的是什么。
    /// 各路类别不一致的 φ 一律不合并——那个局部无论声明成哪一类，另一类的赋值都要过一次
    /// 非恒等的转换。
    /// </summary>
    private bool SameStorageClass(SsaValueId source, SsaValueId target)
    {
        var left = Classify(source);
        foreach (var right in TargetClasses(target))
        {
            if (left != right
                && left != StorageClass.Unclassified
                && right != StorageClass.Unclassified)
            {
                return false;
            }
        }

        return true;
    }

    /// <remarks>
    /// 只看一层入值（入值本身是 φ 的那一路按 φ 自己分类）。11-20 试过按相等网的来源分类：game_2 CinemachineTrackedDolly.get_AngularDamping 的
    /// y 分量回退——寄存器 x8 / x9 上几颗不同的值（Vector3 静态存储地址、this + 84）被合成同一个局部，汇合处那次读拆回各臂要靠现在的合并，
    /// 地址还会被代成首字段的值（<c>Vector3.zero.x + 6E-45f</c>）。那条依赖合并的路要先修，再改这里（计划待办）。
    /// </remarks>
    private IEnumerable<StorageClass> TargetClasses(SsaValueId target)
    {
        if (Definition(target) is { Opcode: MachineOpcode.Phi } phi)
        {
            var sources = phi.PhiInputs.IsDefaultOrEmpty
                ? phi.Inputs.AsEnumerable()
                : phi.PhiInputs.Select(input => input.Value);
            if (sources.Any())
            {
                return sources.Select(Classify).Distinct().ToArray();
            }
        }

        return [Classify(target)];
    }

    /// <summary>
    /// 值的存储类别。SSA 只知道寄存器宽度，字段读与调用结果的真类型在元数据里
    /// ——<c>bool</c> 字段和一个计数器在 SSA 里都是"一个整数寄存器"，只有查过定义点才分得开。
    /// </summary>
    private (Model.TypeKey Key, bool IsEnum)? ConcreteValueOrEnumKey(SsaValueId id)
    {
        var type = Definition(id) is { } definition && SemanticTypeOf(definition) is { } semantic
            ? semantic
            : _source.Values.TryGetValue(id, out var value)
                ? value.Type
                : null;
        return type switch
        {
            TypeConstraint.Enum { Type: { } enumKey } => (enumKey, true),
            TypeConstraint.ManagedValue { Type: var valueKey }
                when valueKey.Namespace != "System"
                    || valueKey.Name is not ("Boolean" or "Single" or "Double" or "SByte" or "Byte"
                        or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
                        or "Char" or "IntPtr" or "UIntPtr") => (valueKey, false),
            _ => null
        };
    }

    private StorageClass Classify(SsaValueId id)
    {
        if (Definition(id) is { } definition
            && SemanticTypeOf(definition) is { } semantic)
        {
            return Classify(semantic);
        }

        return _source.Values.TryGetValue(id, out var value)
            ? Classify(value.Type)
            : StorageClass.Unclassified;
    }

    private readonly Dictionary<SsaOperation, TypeConstraint?> _semanticTypes = new(ReferenceEqualityComparer.Instance);

    /// <summary>
    /// 定义点的真类型。字段 / 调用解析都不便宜，而同一个定义会被每条 φ 边、每路输入反复问到，
    /// 按操作记住答案。
    /// </summary>
    private TypeConstraint? SemanticTypeOf(SsaOperation definition)
    {
        if (_semanticTypes.TryGetValue(definition, out var cached))
        {
            return cached;
        }

        TypeConstraint? resolved = definition.Opcode switch
        {
            MachineOpcode.Load => _resolvers.Fields?.ResolveField(_source, definition) is
                { CanRewrite: true, Value.FieldType: { } fieldType }
                ? fieldType
                : null,
            MachineOpcode.Call or MachineOpcode.TailCall =>
                _resolvers.Calls?.ResolveCall(_source, definition) is
                    { CanRewrite: true, Value.ReturnType: { } returnType }
                    ? returnType
                    : null,
            _ => null
        };
        _semanticTypes[definition] = resolved;
        return resolved;
    }

    private static StorageClass Classify(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => StorageClass.Boolean,
        TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.NativePointer =>
            StorageClass.Integer,
        TypeConstraint.Float => StorageClass.Real,
        TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef =>
            StorageClass.Reference,
        // 装箱过的基元类型按它装的东西算：`ManagedValue(System.Int32)` 与 `Integer(32)`
        // 在 C# 里是同一个 `int`，判成两类会白白拦掉本该合并的循环变量。
        TypeConstraint.ManagedValue { Type.Namespace: "System" } managed => managed.Type.Name
            switch
            {
                "Boolean" => StorageClass.Boolean,
                "Single" or "Double" => StorageClass.Real,
                "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
                    or "Int64" or "UInt64" or "Char" or "IntPtr" or "UIntPtr" =>
                    StorageClass.Integer,
                _ => StorageClass.Value
            },
        TypeConstraint.ManagedValue => StorageClass.Value,
        _ => StorageClass.Unclassified
    };

    /// <summary>
    /// 这个值会落成一个局部变量吗。常量与未绑定的 live-in 不会：前者的 φ 拷贝本身就是
    /// <c>i = 0</c> 这种初始化，后者根本没有定义点可以改写。
    /// </summary>
    private bool IsLocalValued(SsaValueId id) =>
        _definedValues.Contains(id)
        && _source.Values.TryGetValue(id, out var value)
        && value.Constant is null
        && _typeModel.ResolveConstant(_source, value) is not { CanRewrite: true };

    private static bool ReadsAfter(SsaBlock block, int definitionIndex, SsaValueId value)
    {
        for (var index = definitionIndex + 1; index < block.Operations.Length; index++)
        {
            var operation = block.Operations[index];
            if (operation.Inputs.Contains(value)
                || operation.PhiInputs.Any(phi => phi.Value == value))
            {
                return true;
            }
        }

        return false;
    }
}
