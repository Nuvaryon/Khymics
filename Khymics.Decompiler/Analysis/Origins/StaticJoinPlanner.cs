using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 找被编译器合并掉的尾巴（docs/ORIGIN_ENGINE.md §9）：汇合块上有一颗 φ，各前驱交来的是 C# 里**没有值形态**的东西。
///
/// <list type="number">
/// <item>
/// 几颗不同的静态常量——<c>Il2CppClass*</c>（拆箱 / 转换 / 装箱 / new / 静态字段 / sizeof 用的类）、<c>MethodInfo*</c>（调用的隐藏实参、
/// 委托的目标）、<c>FieldInfo*</c>，或装着它们的 usage 槽的地址。IL 里用到类 / 方法 / 字段的每条指令（<c>unbox T</c>、<c>castclass T</c>、
/// <c>call M</c>、<c>ldsfld F</c>……）把它写死在指令里，没有「运行期选一个类再拆箱」的写法。
/// </item>
/// <item>
/// 几条来历不同、指进运行时结构里的指针——<c>obj-&gt;klass</c> 往里算出的虚表项地址（接口 / 虚分派各自查出来的 <c>VirtualInvokeData*</c>）、
/// RGCTX 表、静态存储块……。它们同样只能是程序文本的一部分：一次调用在 IL 里是一条 <c>callvirt M</c>，查表是它的实现，
/// 两处各查各的再汇到一条 <c>br</c> 上，是两条调用的尾巴被并成了一份。
/// </item>
/// </list>
/// 所以这样的 φ 证明汇合块往下的代码在源码里是几份，是 clang 的尾合并把逐条相同的后缀并成了一份。把那一段按前驱抄回去
/// （<see cref="TailUnmerging"/>）就是合并的逆——只是复制，语义不变。<c>typeof(T)</c> 的句柄（<c>Il2CppType*</c>）、字符串字面量、
/// 指向值类型值的指针（ref）是数据，可以合法地汇合，不在此列。
///
/// <para>
/// 怎么分组：各路都是静态常量时按常量分（同一颗常量的几条前驱共用一份）。有说不出是哪一颗的（查出来的虚表项地址、慢路径 helper 的结果）时
/// 按汇合块的直接支配者往下的各条臂分——<c>if (c) { 查 A } else { 查 B } 汇合</c> 里同一条臂上的快路径与慢路径是同一次分派的两半，留在一份里。
/// 一份里要是还有几颗不同的东西，下一轮在那份拷贝上再拆。
/// </para>
/// <para>
/// 抄哪一段：汇合块支配的块里，这颗 φ（和由它算出来的值）还活着的那些。这些值死了之后各份拷贝一模一样，接回同一段代码即可
/// ——两臂 <c>a.Add(new D(M)); b.Add(new D(M));</c> 之后的公共代码在源码里本来就只写一次。活跃区间按下面几条算，说不清的一律退到
/// 「汇合块支配的全部块」：
/// <list type="bullet">
/// <item>由它算出来的值（拷贝、加减、经它读出来的运行时结构、拿它当实参的调用的结果——那颗结果的类型 / 内容随它而定）。</item>
/// <item>拿它当实参一起交出去的新对象（正在构造：<c>ctor(d, target, M)</c> 之后的 <c>d</c> 带着 M），存进新对象的同理。</item>
/// <item>存进帧格的：读得到那次写的指令之前都算活着（帧模型答不出谁读就退）。存到别处的运行时结构指针说不清谁再读，退。</item>
/// <item>
/// 控制依赖：拿它比过再分支的（<c>castclass</c> / <c>unbox</c> 的类检查、类初始化的 <c>cctor_finished</c>），两条去路重新汇合之前的块
/// 都随它而定——拆箱结果的类型由前面比的是哪个类定，这层关系不在数据流上。一条去路是抛异常时没有重新汇合的地方，往下全算。
/// </item>
/// </list>
/// </para>
/// 一轮只出互不相干的拆分（区域不相交、前驱不在别人的区域里），其余等下一轮；总量有预算（指令数、块数），超了的那一处不拆。
/// </summary>
public static class StaticJoinPlanner
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_UNMERGE") is "1" or "2";

    /// <summary><c>IL2CPP_TRACE_UNMERGE=2</c>：再列出每处汇合上认出了一部分来历的 φ（各路是什么），查「为什么这里没拆」。</summary>
    private static readonly bool TraceInputs = Environment.GetEnvironmentVariable("IL2CPP_TRACE_UNMERGE") == "2";

    /// <summary>对照用：<c>IL2CPP_UNMERGE_WHOLE=1</c> 时不按活跃区间收窄，总是抄汇合块支配的全部块。</summary>
    private static readonly bool WholeSubtree = Environment.GetEnvironmentVariable("IL2CPP_UNMERGE_WHOLE") == "1";

    /// <param name="instructionBudget">这一轮最多新增多少条指令（按 SSA 运算数估）。</param>
    /// <param name="blockBudget">这一轮最多新增多少个块。</param>
    public static TailUnmergePlan? Plan(OriginFacts facts, OriginTypes types, int instructionBudget, int blockBudget)
    {
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(types);
        var method = facts.Method;
        if (!method.Blocks.Values.Any(block => block.Predecessors.Length > 1 && block.Operations.Any(operation => operation.Opcode == MachineOpcode.Phi)))
        {
            return null;
        }

        var used = RealUses(facts, types);

        var graph = ControlFlowGraph.FromSsa(method);
        DominanceInfo? dominance = null;
        Liveness? liveness = null;
        var origins = new Dictionary<SsaValueId, Origin?>();
        var busy = new HashSet<BlockId>();
        var splits = ImmutableArray.CreateBuilder<TailSplit>();
        foreach (var join in graph.ReversePostOrder)
        {
            var block = method.Blocks[join];
            var predecessors = graph.PredecessorsOf(join).Distinct().ToArray();
            if (predecessors.Length < 2)
            {
                continue;
            }

            // 每颗「各路是不同的、没有值形态的东西」的 φ。各路都是静态常量的记下前驱 → 常量（按常量分组）；有说不出是哪一颗的按臂分组。
            var constants = new List<Dictionary<BlockId, StaticIdentity>>();
            var triggers = new List<SsaOperation>();
            var byArm = false;
            foreach (var phi in block.Operations)
            {
                if (phi.Opcode != MachineOpcode.Phi || phi.Outputs.Length != 1)
                {
                    continue;
                }

                if (!used.Contains(phi.Outputs[0]))
                {
                    if (TraceInputs && phi.PhiInputs.Select(input => Describe(facts, types, input.Value)).Where(origin => origin is not null).Distinct().Count() >= 2)
                    {
                        Console.Error.WriteLine($"[unmerge?] {method.Method.Name} 汇合 {join} φ {phi.Outputs[0]}：各路不同，但没有真用到它的地方（只在调用 / ret 的寄存器格里）");
                    }

                    continue;
                }

                var arms = new Dictionary<BlockId, StaticIdentity>();
                var seen = new List<Origin>();
                var allConstant = true;
                foreach (var input in phi.PhiInputs)
                {
                    if (input.Value == phi.Outputs[0])
                    {
                        continue;
                    }

                    if (!origins.TryGetValue(input.Value, out var origin))
                    {
                        origins[input.Value] = origin = Describe(facts, types, input.Value);
                    }

                    if (origin is not { } known)
                    {
                        allConstant = false;
                        continue;
                    }

                    if (known.Constant is { } identity)
                    {
                        arms[input.Predecessor] = identity;
                    }
                    else
                    {
                        allConstant = false;
                    }

                    if (!seen.Contains(known))
                    {
                        seen.Add(known);
                    }
                }

                if (TraceInputs && (seen.Count > 0 || phi.PhiInputs.Any(input => types.TypeOf(new OriginRoot(OriginRootKind.Phi, phi.Outputs[0])).Reason is not null && facts.FormOf(input.Value).Terms.Count > 1)))
                {
                    Console.Error.WriteLine(
                        $"[unmerge?] {method.Method.Name} 汇合 {join} φ {phi.Outputs[0]}："
                        + string.Join(" | ", phi.PhiInputs.Select(input => input.Value == phi.Outputs[0]
                            ? "自己"
                            : $"{input.Predecessor}:{(origins.GetValueOrDefault(input.Value) is { } origin ? origin.Constant is { } constant ? "常量 " + constant.Type + (constant.Cell != 0 ? $"@0x{constant.Cell:X}" : string.Empty) : "指针 " + origin.Pointer : "？ " + facts.Describe(types.Through(facts.FormOf(input.Value))) + "〔" + string.Join("，", types.Through(facts.FormOf(input.Value)).Terms.Keys.Select(root => types.TypeOf(root).ToString())) + "〕")}")));
                }

                if (seen.Count < 2)
                {
                    continue;
                }

                triggers.Add(phi);
                if (allConstant)
                {
                    constants.Add(arms);
                }
                else
                {
                    byArm = true;
                }
            }

            if (triggers.Count == 0)
            {
                continue;
            }

            dominance ??= DominanceAnalysis.Compute(graph);
            var subtree = Subtree(join, dominance);
            var subtreeSet = subtree.ToHashSet();
            // 汇合块支配的前驱（回边）每颗 φ 都得是它自己绕回来——回边上换了一颗的话，拆开之后那份拷贝里还是几颗的汇合，拆不干净。
            // 其余前驱分组：按各颗常量；有说不出是哪一颗的再按臂——
            // 但当汇合块接的是线性顺序链（如 200 处冷分支连到同一汇合块），idom 的所有已知静态来历都落在同一条臂上，
            // 按臂每轮只会剥下 1 个未知前驱导致 64+ 轮全图重提崩溃；此时直接按触发 φ 的来历元组一次性分组完成拆分。
            var nonBackPredecessors = new List<BlockId>();
            var valid = true;
            foreach (var predecessor in predecessors)
            {
                if (subtreeSet.Contains(predecessor))
                {
                    valid &= triggers.All(phi => phi.PhiInputs.Where(input => input.Predecessor == predecessor).All(input => input.Value == phi.Outputs[0]));
                    continue;
                }

                if (constants.Any(arms => !arms.ContainsKey(predecessor)))
                {
                    valid = false;
                    break;
                }

                nonBackPredecessors.Add(predecessor);
            }

            if (!valid || nonBackPredecessors.Count < 2)
            {
                continue;
            }

            Origin?[] TriggerOriginsOf(BlockId predecessor)
            {
                var tuple = new Origin?[triggers.Count];
                for (var t = 0; t < triggers.Count; t++)
                {
                    var phi = triggers[t];
                    foreach (var input in phi.PhiInputs)
                    {
                        if (input.Predecessor == predecessor && input.Value != phi.Outputs[0])
                        {
                            tuple[t] = origins.GetValueOrDefault(input.Value);
                            break;
                        }
                    }
                }

                return tuple;
            }

            var groupByOriginTuple = false;
            if (byArm)
            {
                var knownArms = new HashSet<BlockId>();
                foreach (var predecessor in nonBackPredecessors)
                {
                    if (TriggerOriginsOf(predecessor).Any(o => o is not null))
                    {
                        knownArms.Add(ArmOf(predecessor, join, dominance));
                    }
                }

                groupByOriginTuple = knownArms.Count < 2;
            }

            var groups = new List<(StaticIdentity[] Constants, BlockId Arm, Origin?[]? TriggerOrigins, List<BlockId> Members)>();
            foreach (var predecessor in nonBackPredecessors)
            {
                var key = constants.Select(arms => arms[predecessor]).ToArray();
                var arm = byArm && !groupByOriginTuple ? ArmOf(predecessor, join, dominance) : default;
                var trig = groupByOriginTuple ? TriggerOriginsOf(predecessor) : null;
                var group = groups.Find(item =>
                    item.Arm == arm
                    && item.Constants.AsSpan().SequenceEqual(key)
                    && (trig is null || (item.TriggerOrigins is not null && item.TriggerOrigins.AsSpan().SequenceEqual(trig))));
                if (group.Members is null)
                {
                    groups.Add(group = (key, arm, trig, []));
                }

                group.Members.Add(predecessor);
            }

            if (groups.Count < 2)
            {
                continue;
            }

            var narrowed = WholeSubtree
                ? null
                : (liveness ??= new Liveness(facts, types, graph)).Region(join, subtreeSet, triggers.Select(phi => phi.Outputs[0]), dominance);
            var region = narrowed is null ? subtree : [.. narrowed.OrderBy(id => id.Id)];
            var regionSet = region.ToHashSet();
            var size = region.Sum(id => method.Blocks[id].Operations.Count(operation => operation.Opcode != MachineOpcode.Phi));
            var instructions = (long)(groups.Count - 1) * size;
            var blocks = (long)(groups.Count - 1) * region.Length;
            var deferred = regionSet.Overlaps(busy) || groups.Any(group => group.Members.Any(busy.Contains));
            if (Trace)
            {
                Console.Error.WriteLine(
                    $"[unmerge] {method.Method.Name} 汇合 {join} φ={triggers.Count}{(byArm ? "（按臂）" : string.Empty)} 组={groups.Count} 区域={region.Length} 块 / {size} 条"
                    + (narrowed is null ? string.Empty : $"（支配 {subtree.Length} 块）")
                    + (deferred ? " → 下一轮（与本轮别的拆分相干）" : instructions > instructionBudget || blocks > blockBudget ? " → 超预算，不拆" : " → 拆"));
            }

            if (deferred || instructions > instructionBudget || blocks > blockBudget)
            {
                continue;
            }

            instructionBudget -= (int)instructions;
            blockBudget -= (int)blocks;
            busy.UnionWith(regionSet);
            // 前驱最多的那一组留用原来的块。
            groups.Sort((left, right) => right.Members.Count.CompareTo(left.Members.Count));
            splits.Add(new TailSplit(join, region, [.. groups.Select(group => group.Members.OrderBy(id => id.Id).ToImmutableArray())]));
        }

        return splits.Count == 0 ? null : new TailUnmergePlan(splits.ToImmutable());
    }

    /// <summary>
    /// 真被用到的值。提升时调用把每颗传参寄存器、<c>ret</c> 把每颗结果寄存器都列成输入，里面有上一次调用 / 上一段代码留下的残值——
    /// 一颗只「出现在下一次调用的 x8 那一格」的 klass 指针汇合不是证据（临时寄存器里随时放着 klass / 虚表项地址，按那样算到处都是「合并」）。
    /// 真用到：被当地址读写、被存下去、被比较 / 拿来分支、是间接调用的目标、是按被调方说得出的实参（<see cref="OriginTypes.IsRealArgument"/>）、
    /// 方法有返回值时 <c>ret</c> 上的结果；再沿运算和汇合往回传（算出真用到的值的那些值也算）。
    /// </summary>
    private static HashSet<SsaValueId> RealUses(OriginFacts facts, OriginTypes types)
    {
        var real = new HashSet<SsaValueId>();
        var pending = new Stack<SsaValueId>();
        void Mark(SsaValueId value)
        {
            if (real.Add(value))
            {
                pending.Push(value);
            }
        }

        foreach (var operation in facts.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            switch (operation.Opcode)
            {
                case MachineOpcode.Phi or MachineOpcode.Nop or MachineOpcode.Branch:
                    break;
                case MachineOpcode.Call or MachineOpcode.TailCall:
                    var target = CallSlots.TargetInput(operation);
                    for (var index = 0; index < operation.Inputs.Length; index++)
                    {
                        if (index == target || types.IsRealArgument(operation, index))
                        {
                            Mark(operation.Inputs[index]);
                        }
                    }

                    break;
                case MachineOpcode.Return:
                    if (types.ReturnsValue)
                    {
                        foreach (var input in operation.Inputs)
                        {
                            Mark(input);
                        }
                    }

                    break;
                case MachineOpcode.Load or MachineOpcode.Store or MachineOpcode.Compare or MachineOpcode.FloatCompare
                    or MachineOpcode.ConditionalBranch or MachineOpcode.IndirectBranch or MachineOpcode.Opaque:
                    foreach (var input in operation.Inputs)
                    {
                        Mark(input);
                    }

                    break;
            }
        }

        while (pending.TryPop(out var value))
        {
            if (facts.DefinitionOf(value) is not var (definition, _))
            {
                continue;
            }

            switch (definition.Opcode)
            {
                case MachineOpcode.Phi:
                    foreach (var input in definition.PhiInputs)
                    {
                        Mark(input.Value);
                    }

                    break;
                case MachineOpcode.Load or MachineOpcode.Store or MachineOpcode.Call or MachineOpcode.TailCall:
                    break;
                default:
                    foreach (var input in definition.Inputs)
                    {
                        Mark(input);
                    }

                    break;
            }
        }

        return real;
    }

    /// <summary>
    /// 前驱在汇合块的直接支配者往下的哪条臂上：直接支配者的那个孩子（支配树上）；前驱就是直接支配者本身（它有一条边直接进汇合块）时是它自己。
    /// </summary>
    private static BlockId ArmOf(BlockId predecessor, BlockId join, DominanceInfo dominance)
    {
        if (!dominance.ImmediateDominators.TryGetValue(join, out var top))
        {
            return predecessor;
        }

        var arm = predecessor;
        for (var guard = 0; guard < 1 << 20 && arm != top; guard++)
        {
            if (!dominance.ImmediateDominators.TryGetValue(arm, out var up) || up == arm)
            {
                break;
            }

            if (up == top)
            {
                return arm;
            }

            arm = up;
        }

        return arm;
    }

    /// <summary><paramref name="join"/> 支配的全部块（含它自己），按块号排。</summary>
    private static ImmutableArray<BlockId> Subtree(BlockId join, DominanceInfo dominance)
    {
        var result = new List<BlockId>();
        var pending = new Stack<BlockId>();
        pending.Push(join);
        while (pending.Count > 0)
        {
            var block = pending.Pop();
            result.Add(block);
            if (dominance.DominatorTree.TryGetValue(block, out var children))
            {
                foreach (var child in children)
                {
                    if (child != block)
                    {
                        pending.Push(child);
                    }
                }
            }
        }

        return [.. result.OrderBy(id => id.Id)];
    }

    /// <summary>
    /// 这颗值是不是一样没有值形态的东西，是哪一样。静态常量：从镜像里一格读出来的（usage 槽 / il2cpp_defaults）、经 RGCTX 等运行时结构
    /// 取出来的、槽的地址本身（GOT 给出、或直接算出的常数地址），认得出所指的按所指认。别的指进运行时结构的指针按来历描述认。都不是为空。
    /// </summary>
    private static Origin? Describe(OriginFacts facts, OriginTypes types, SsaValueId value)
    {
        if (Identify(facts, types, value) is { } identity)
        {
            return new Origin(identity, null);
        }

        return types.RuntimePointerKey(value) is { } key ? new Origin(null, key) : null;
    }

    private static StaticIdentity? Identify(OriginFacts facts, OriginTypes types, SsaValueId value)
    {
        var form = facts.FormOf(value);
        if (form.IsConstant)
        {
            // 直接算出来的镜像地址：是装着类 / 方法 / 字段的槽才算。
            var address = unchecked((ulong)form.Constant);
            return address != 0 && IsStatic(types.CellAt(address)) ? new StaticIdentity(default, address, true) : null;
        }

        // 单次接口/虚派发的快路径（klass + (offset + slot) * 16 + vtable）与慢路径（GetInterfaceInvokeDataFromVTableSlowPath）
        // 共同解析到同一个接口/虚方法槽（RuntimeKind.InvokeData(MethodKey)）：二者身份相同，绝不能被拆尾拆散；
        // 仅当 Clang 将不同方法的派发合并到同一汇合块时，才按各自不同的 MethodKey 身份拆分。
        if (types.InvokeDataMethodOf(value) is { } invokeMethod)
        {
            return new StaticIdentity(RootType.OfRuntime(RuntimeKind.InvokeData, method: invokeMethod), 0UL, false);
        }

        if (!form.TrySingleRoot(out var root, out var offset) || offset != 0)
        {
            return null;
        }

        var type = types.TypeOf(root);
        if (type.Runtime == RuntimeKind.ImagePointer)
        {
            return IsStatic(types.CellAt(type.Address)) ? new StaticIdentity(default, type.Address, true) : null;
        }

        if (!IsStatic(type))
        {
            return null;
        }

        var cell = root.Kind == OriginRootKind.Memory
            && facts.LoadOf(root.Value) is { } site
            && facts.Classify(site.Address) is { Kind: AddressKind.Image, Offset: var at }
                ? unchecked((ulong)at)
                : 0UL;
        // 字段句柄的定性不带所指：只有读它的那一格认得出是哪一颗。
        return cell == 0 && !HasSubject(type) ? null : new StaticIdentity(type, cell, false);
    }

    private static bool IsStatic(RootType type) =>
        type.Runtime is RuntimeKind.Klass or RuntimeKind.Method or RuntimeKind.Field or RuntimeKind.InvokeData;

    private static bool HasSubject(RootType type) =>
        type is { Runtime: RuntimeKind.Klass, Subject: not null }
            or { Runtime: RuntimeKind.Method or RuntimeKind.InvokeData, Method: not null };

    /// <summary>
    /// 一颗静态常量的身份。槽的地址（<see cref="IsSlotAddress"/>）按那一格认；常量本身认得出所指（哪个类 / 哪个方法）的按所指认
    /// ——同一个类从 usage 槽读出来、经 RGCTX 取出来、从 <c>method-&gt;klass</c> 走过来是同一颗；认不出所指的（字段句柄）按读它的那一格认。
    /// </summary>
    private readonly record struct StaticIdentity(RootType Type, ulong Cell, bool IsSlotAddress)
    {
        public bool Equals(StaticIdentity other) =>
            IsSlotAddress || other.IsSlotAddress ? IsSlotAddress == other.IsSlotAddress && Cell == other.Cell
            : HasSubject(Type) && HasSubject(other.Type) ? Type.SameAs(other.Type)
            : Cell != 0 && Cell == other.Cell;

        public override int GetHashCode()
        {
            if (IsSlotAddress)
            {
                return HashCode.Combine(true, Cell);
            }

            if (HasSubject(Type))
            {
                return HashCode.Combine(false, Type.Runtime, Type.Subject?.FullName, Type.Method?.Name);
            }

            return HashCode.Combine(false, Cell);
        }
    }

    /// <summary>一路交来的东西：一颗静态常量，或一条说得出来历的运行时结构指针。</summary>
    private readonly record struct Origin(StaticIdentity? Constant, string? Pointer);

    /// <summary>「这颗 φ 和由它算出来的东西还活着的块」（见类注释）。按方法建一次索引，各个汇合块共用。</summary>
    private sealed class Liveness
    {
        private readonly OriginFacts _facts;
        private readonly OriginTypes _types;
        private readonly ControlFlowGraph _graph;
        private readonly Dictionary<SsaValueId, List<(SsaOperation Operation, BlockId Block, BlockId? Edge)>> _uses = [];
        private readonly Dictionary<SsaValueId, BlockId> _definedIn = [];

        public Liveness(OriginFacts facts, OriginTypes types, ControlFlowGraph graph)
        {
            _facts = facts;
            _types = types;
            _graph = graph;
            foreach (var (id, block) in facts.Method.Blocks)
            {
                foreach (var operation in block.Operations)
                {
                    foreach (var output in operation.Outputs)
                    {
                        _definedIn.TryAdd(output, id);
                    }

                    foreach (var input in operation.Inputs)
                    {
                        Add(input, operation, id, null);
                    }

                    foreach (var input in operation.PhiInputs)
                    {
                        Add(input.Value, operation, id, input.Predecessor);
                    }
                }
            }

            void Add(SsaValueId value, SsaOperation operation, BlockId at, BlockId? edge)
            {
                if (!_uses.TryGetValue(value, out var list))
                {
                    _uses[value] = list = [];
                }

                list.Add((operation, at, edge));
            }
        }

        /// <summary>随它而定的两种东西：运行时结构本身（没有值形态，流不出这一段），和按它造出来 / 算出来的托管值（出了这一段只是一颗普通的值）。</summary>
        private const int Product = 1;

        private const int Structure = 2;

        /// <summary>一处汇合最多走多少步（值的使用 × 块）：大方法顶上的汇合活得很长，算不动就照抄支配的全部块。</summary>
        private const int MaximumEffort = 2_000_000;

        private int _effort;

        /// <summary>定义在这一段之外、在这一段里的某一块才带上它的对象 → 那一块。</summary>
        private readonly Dictionary<SsaValueId, BlockId> _since = [];

        /// <summary>汇合块 <paramref name="join"/> 上这几颗 φ 的活跃区域（在它支配的块里）；说不清为空（照抄支配的全部块）。</summary>
        public HashSet<BlockId>? Region(BlockId join, HashSet<BlockId> subtree, IEnumerable<SsaValueId> seeds, DominanceInfo dominance)
        {
            _effort = 0;
            _since.Clear();
            var region = new HashSet<BlockId> { join };
            var tainted = new Dictionary<SsaValueId, int>();
            var pending = new Queue<SsaValueId>();
            foreach (var seed in seeds)
            {
                tainted[seed] = Structure;
                pending.Enqueue(seed);
            }

            while (pending.TryDequeue(out var value))
            {
                // 这一段之前就分配好、在这一段里才带上它的对象（`x = new; if (c) m = M1 else m = M2; x..ctor(this, m)` 的 x）：从带上的那一块算起。
                HashSet<BlockId>? after = null;
                if (_since.TryGetValue(value, out var born))
                {
                    if ((after = Walk(born, block => _graph.SuccessorsOf(block), subtree, null)) is null)
                    {
                        return null;
                    }
                }
                else if (!_definedIn.TryGetValue(value, out born) || !subtree.Contains(born))
                {
                    return null;
                }

                region.Add(born);
                if (!_uses.TryGetValue(value, out var uses))
                {
                    continue;
                }

                var level = tainted[value];
                foreach (var (operation, at, edge) in uses)
                {
                    // φ 的使用发生在那条前驱的末尾。汇合块支配之外的 φ 是下游的另一处汇合，留给它自己那一轮。
                    var reached = edge ?? at;
                    if (!subtree.Contains(reached) || after is not null && !after.Contains(reached) || !IsUse(value, operation))
                    {
                        continue;
                    }

                    if (!Span(born, reached, subtree, region))
                    {
                        return null;
                    }

                    if (edge is not null && !subtree.Contains(at))
                    {
                        continue;
                    }

                    if (!Propagate(value, level, operation, at, subtree, region, tainted, pending, dominance))
                    {
                        return null;
                    }
                }
            }

            // 汇合块支配的前驱（回边）都得在区域里：它们的 φ 是自己绕回来的，φ 在那里活着——不在就是哪里算漏了，退。
            return _graph.PredecessorsOf(join).All(predecessor => !subtree.Contains(predecessor) || region.Contains(predecessor))
                && region.All(subtree.Contains)
                    ? region
                    : null;
        }

        /// <summary>这条运算真用到了这颗值：调用只算真交给被调方的实参与间接目标，<c>ret</c> 只在方法有返回值时算（别的寄存器格里是残值）。</summary>
        private bool IsUse(SsaValueId value, SsaOperation operation)
        {
            switch (operation.Opcode)
            {
                case MachineOpcode.Call or MachineOpcode.TailCall:
                    var target = CallSlots.TargetInput(operation);
                    for (var index = 0; index < operation.Inputs.Length; index++)
                    {
                        if (operation.Inputs[index] == value && (index == target || _types.IsRealArgument(operation, index)))
                        {
                            return true;
                        }
                    }

                    return false;
                case MachineOpcode.Return:
                    return _types.ReturnsValue;
                default:
                    return true;
            }
        }

        /// <summary>这次使用把什么也带成了随它而定的；答不出（运行时结构指针流进了说不清谁再读的内存、算不动）返回假。</summary>
        private bool Propagate(
            SsaValueId value,
            int level,
            SsaOperation operation,
            BlockId at,
            HashSet<BlockId> subtree,
            HashSet<BlockId> region,
            Dictionary<SsaValueId, int> tainted,
            Queue<SsaValueId> pending,
            DominanceInfo dominance)
        {
            switch (operation.Opcode)
            {
                case MachineOpcode.Store:
                {
                    if (_facts.SiteOfOperation(operation) is not { } site)
                    {
                        return level != Structure;
                    }

                    if (!site.Values.Contains(value))
                    {
                        // 只是地址的一部分（往运行时结构里写：类初始化标志之类），或写回的基址。
                        Taint(operation.Outputs, level);
                        return true;
                    }

                    var address = _facts.Classify(_types.Through(site.Address));
                    if (address.Kind == AddressKind.Frame)
                    {
                        // 存进帧格：读得到这次写的指令之前都算活着，读出来的还是它。
                        if (_types.Frame.ReadersOf(operation) is not { } readers)
                        {
                            if (level == Structure || site.Size <= 0)
                            {
                                return false;
                            }

                            var storeStart = address.Offset;
                            var storeEnd = storeStart + site.Size;
                            if (_types.Frame.IsUsable && _types.Frame.IndirectReadersOf(operation) is { } indirectReaders)
                            {
                                foreach (var reader in indirectReaders)
                                {
                                    if (!_facts.BlockOf(reader, out var rb))
                                    {
                                        return false;
                                    }

                                    if (!subtree.Contains(rb))
                                    {
                                        continue;
                                    }

                                    if (!Reach(at, rb, subtree, region))
                                    {
                                        return false;
                                    }

                                    if (reader.Opcode == MachineOpcode.Load)
                                    {
                                        Taint(reader.Outputs, level);
                                    }
                                }
                            }

                            foreach (var readSite in _facts.Sites)
                            {
                                if (readSite.IsStore
                                    || !_facts.BlockOf(readSite.Operation, out var readBlock)
                                    || !subtree.Contains(readBlock))
                                {
                                    continue;
                                }

                                var readAddr = _facts.Classify(_types.Through(readSite.Address));
                                var mayRead = false;
                                if (readAddr.Kind == AddressKind.Frame)
                                {
                                    mayRead = readSite.Size <= 0
                                        || (readAddr.Offset < storeEnd && storeStart < readAddr.Offset + readSite.Size);
                                }
                                else if (!_types.Frame.IsUsable
                                    && readAddr.Kind is not (AddressKind.Image or AddressKind.StackRegion)
                                    && !(readAddr.Kind == AddressKind.Rooted
                                        && _types.TypeOf(readAddr.Base).Runtime is not (null or RuntimeKind.ValuePointer)))
                                {
                                    mayRead = true;
                                }

                                if (!mayRead)
                                {
                                    continue;
                                }

                                if (!Reach(at, readBlock, subtree, region))
                                {
                                    return false;
                                }

                                Taint(readSite.Operation.Outputs, level);
                            }

                            return true;
                        }

                        foreach (var reader in readers)
                        {
                            if (!_facts.BlockOf(reader, out var read))
                            {
                                return false;
                            }

                            if (!subtree.Contains(read))
                            {
                                continue;
                            }

                            if (!Reach(at, read, subtree, region))
                            {
                                return false;
                            }

                            if (reader.Opcode == MachineOpcode.Load)
                            {
                                Taint(reader.Outputs, level);
                            }
                        }

                        return true;
                    }

                    // 存进新建的对象（正在构造）：那颗对象带着它。
                    if (address.Kind == AddressKind.Rooted && Fresh(address.Base) is { } built)
                    {
                        Carry(built);
                        return true;
                    }

                    // 存到别处：托管值出了这一段只是数据；运行时结构指针说不清谁再读。
                    return level != Structure;
                }

                case MachineOpcode.Call or MachineOpcode.TailCall:
                {
                    // 到这里的都是真交给被调方的（见 IsUse）。运行时 helper 按它的实参表看、不按「实现读不读这颗寄存器」：
                    // `UnBox(obj, klass)` 的实现可以不碰 klass，可这次拆箱拆成什么类型正是它定的（IL 的 `unbox T` 把类写在指令里）。
                    // 托管值当实参：按签名它确实是接收者 / 形参、调用又有返回值时，结果是拿它算出来的（`MemCmp(拆箱出来的指针, …)` 的结果、
                    // 接着的 `== 0`、return 是同一句）。签名答不出的只算一次使用——调用点上列着每颗传参寄存器，包括上一次调用留在里面的，
                    // 照单全收会把后面所有调用的结果都带进来。
                    if (level != Structure)
                    {
                        for (var index = 0; index < operation.Inputs.Length; index++)
                        {
                            if (operation.Inputs[index] == value && _types.ResultDependsOnArgument(operation, index))
                            {
                                Taint(operation.Outputs, Product);
                                break;
                            }
                        }

                        return true;
                    }

                    // 结果随实参而定：按这个类造出来 / 转换出来的对象、查出来的表项；被调方原样交回的那颗还是它自己。
                    var returned = _types.ReturnedArgument(operation) == value;
                    var returnRegister = _facts.Abi.IntReturnRegister;
                    foreach (var output in operation.Outputs)
                    {
                        Taint([output], returned && _facts.Method.Values.TryGetValue(output, out var described) && string.Equals(described.Variable, returnRegister, StringComparison.OrdinalIgnoreCase) ? level : Product);
                    }

                    // 一起交出去的新对象：正在构造，之后带着它。
                    foreach (var input in operation.Inputs)
                    {
                        if (input != value
                            && _facts.FormOf(input).TrySingleRoot(out var root, out var offset)
                            && offset == 0
                            && Fresh(root) is { } built)
                        {
                            Carry(built);
                        }
                    }

                    return true;
                }

                case MachineOpcode.ConditionalBranch or MachineOpcode.IndirectBranch:
                    // 控制依赖（只对运行时结构：拿类比过再分支，之后的代码按哪个类读由它定；托管值的判空 / 比较只是数据）：
                    // 两条去路重新汇合之前的块都随它而定；没有重新汇合的地方（一条去路是抛异常 / 返回）就往下全算。
                    if (level != Structure)
                    {
                        return true;
                    }

                    if (TraceInputs)
                    {
                        Console.Error.WriteLine($"[unmerge?] {_facts.Method.Method.Name} 控制依赖：{at} 末尾的分支（0x{OriginFacts.CallAddress(operation) ?? 0:X}）随 {value} 而定");
                    }

                    return Dependent(at, subtree, region, dominance);
                case MachineOpcode.Return or MachineOpcode.Branch or MachineOpcode.Nop:
                    return true;
                default:
                    // 算出来的值、经它读出来的东西、比较出来的标志、汇合（在汇合块支配之内）。
                    Taint(operation.Outputs, level);
                    return true;
            }

            // 新对象从这一块起带着它；分配在这一段之外的记下是从哪一块起。
            void Carry(SsaValueId built)
            {
                if (tainted.ContainsKey(built))
                {
                    return;
                }

                if (!_definedIn.TryGetValue(built, out var allocated) || !subtree.Contains(allocated))
                {
                    _since[built] = at;
                }

                Taint([built], Product);
            }

            void Taint(IEnumerable<SsaValueId> values, int kind)
            {
                foreach (var item in values)
                {
                    if (tainted.GetValueOrDefault(item) < kind)
                    {
                        tainted[item] = kind;
                        pending.Enqueue(item);
                    }
                }
            }
        }

        /// <summary>这颗根是一次分配（<c>il2cpp_codegen_object_new</c> / 数组分配）的结果时，给出那颗值。</summary>
        private SsaValueId? Fresh(OriginRoot root) =>
            root.Kind == OriginRootKind.Call
            && _facts.CallOf(root.Value) is var (call, _)
            && _types.IsAllocation(call)
                ? root.Value
                : null;

        /// <summary>值在 <paramref name="born"/> 定义、在 <paramref name="used"/> 用到：两者之间（倒着走到定义块为止）的块都活着。算不动返回假。</summary>
        private bool Span(BlockId born, BlockId used, HashSet<BlockId> subtree, HashSet<BlockId> region)
        {
            var pending = new Stack<BlockId>();
            pending.Push(used);
            var seen = new HashSet<BlockId>();
            while (pending.TryPop(out var block))
            {
                if (!subtree.Contains(block) || !seen.Add(block))
                {
                    continue;
                }

                if (++_effort > MaximumEffort)
                {
                    return false;
                }

                region.Add(block);
                if (block == born)
                {
                    continue;
                }

                foreach (var predecessor in _graph.PredecessorsOf(block))
                {
                    pending.Push(predecessor);
                }
            }

            return true;
        }

        /// <summary>从 <paramref name="from"/> 到 <paramref name="to"/> 的各条路上的块（内存里的那一格在这之间活着）：能从前者走到、又走得到后者的。</summary>
        private bool Reach(BlockId from, BlockId to, HashSet<BlockId> subtree, HashSet<BlockId> region)
        {
            if (Walk(from, block => _graph.SuccessorsOf(block), subtree, null) is not { } forward
                || Walk(to, block => _graph.PredecessorsOf(block), subtree, null) is not { } backward)
            {
                return false;
            }

            region.Add(from);
            region.Add(to);
            foreach (var block in forward)
            {
                if (backward.Contains(block))
                {
                    region.Add(block);
                }
            }

            return true;
        }

        private HashSet<BlockId>? Walk(BlockId start, Func<BlockId, ImmutableArray<BlockId>> next, HashSet<BlockId> subtree, BlockId? stop)
        {
            var seen = new HashSet<BlockId>();
            var pending = new Stack<BlockId>();
            pending.Push(start);
            while (pending.TryPop(out var block))
            {
                if (block == stop || !subtree.Contains(block) || !seen.Add(block))
                {
                    continue;
                }

                if (++_effort > MaximumEffort)
                {
                    return null;
                }

                foreach (var item in next(block))
                {
                    pending.Push(item);
                }
            }

            return seen;
        }

        /// <summary>
        /// 块 <paramref name="branch"/> 末尾的分支随它而定：从各条去路出发、到两路重新汇合的那块（直接后支配者）之前的块都算。
        /// 没有重新汇合的地方（后支配者是出口：有一条去路自己收尾）时，往下走得到的全算。
        /// </summary>
        private bool Dependent(BlockId branch, HashSet<BlockId> subtree, HashSet<BlockId> region, DominanceInfo dominance)
        {
            var stop = dominance.ImmediatePostDominators.TryGetValue(branch, out var merge) ? merge : null;
            foreach (var successor in _graph.SuccessorsOf(branch))
            {
                if (Walk(successor, block => _graph.SuccessorsOf(block), subtree, stop) is not { } reached)
                {
                    return false;
                }

                region.UnionWith(reached);
            }

            return true;
        }
    }
}
