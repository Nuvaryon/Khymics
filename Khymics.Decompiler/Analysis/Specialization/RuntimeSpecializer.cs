using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis.Specialization;

/// <summary>
/// 特化要问的、不在机器 SSA 里的事实：某个类第 i 个字段在这次实例化里的位移（<c>FieldInfo.offset</c>），
/// 某个地址上的小原生函数的直线体，方法自己的返回缓冲该怎么换。哪一项没有就不做对应的事。
/// </summary>
public sealed record SpecializationModel(
    Func<TypeKey, int, long?>? FieldOffset = null,
    Func<ulong, ImmutableArray<DecodedInstruction>>? NativeBody = null,
    ReturnBufferPlan? Returns = null,
    Func<MethodKey, bool, InvokedCallLayout?>? InvokedCall = null,
    Func<ulong, NativeFlow?>? NativeFlow = null);

/// <summary>
/// 方法经隐藏缓冲返回（入口时缓冲指针在 <c>x{Register}</c>），而返回类型在这次实例化里按标准约定是经寄存器返回的：
/// 值的各段装进哪些寄存器。<c>Entry</c> 是方法第一条指令的地址。
/// </summary>
public sealed record ReturnBufferPlan(ulong Entry, int Register, ImmutableArray<RegisterPiece> Pieces);

/// <summary>
/// 按运行时事实特化一个方法体（部分求值）：共享泛型体里「这个类型占几个字节」「是不是值类型」是从 <c>Il2CppClass</c> 里现读的，
/// 栈上的临时区按读到的大小开、值用 <c>memcpy</c> 搬、每次用之前按「是不是值类型」选指针。类型的形状一旦定下来
/// （类型形参按引用类型实例化——与 <c>&lt;object&gt;</c> 共享体同一份源码；具体类型按 metadata），这些读就都是常数，
/// 分支就都有定论。这里只做三件事，每一件都是从模型推出来的，不认任何代码形状：
/// <list type="number">
/// <item>读 <c>Il2CppClass</c> 成员的指令，读到的位已知（<see cref="RuntimeClassImage"/>）；整颗已知的换成常数。</item>
/// <item>已知位沿 SSA 向前传（位运算、移位、扩展、汇合），标志位按 ARM 的定义算；条件能定的分支 / 条件选择定下来。</item>
/// <item>长度是常数的 <c>memcpy / memmove / memset</c> 换成定长的读写。</item>
/// <item>实参是 <c>FieldInfo*</c>（<c>klass-&gt;fields[i]</c>）的小原生 helper：换成它自己的机器码（<see cref="ImageNativeBodyResolver"/>），
/// 体里读 <c>FieldInfo.offset</c> / <c>parent</c> 的指令再按第 1、2 条定下来——字段访问就成了普通的「对象 + 位移」。</item>
/// <item>方法自己经隐藏缓冲返回、而返回类型的形状已定：缓冲换成私有帧槽，<c>ret</c> 前按标准约定装进返回寄存器。</item>
/// <item>经 <c>invoker_method</c> 的调用、被调方法已知（方法的摆法由类型模型给）：换成 invoker 自己做的事——按被调方法的约定从实参列装寄存器、调、结果写进缓冲。</item>
/// </list>
/// 方案交给管线重新提升（<see cref="InstructionSubstitutions"/>），建出新的 SSA 再来问，直到没有新的。
/// 只用机器 SSA 与 metadata / 画像事实，不看语义层。
/// </summary>
public static class RuntimeSpecializer
{
    private const int MaximumPasses = 16;

    /// <param name="specialized">这份 SSA 已经是带着替换重新提升过的（前几轮有方案）。没有任何运行时类的读、也没特化过的方法不动。</param>
    private static readonly bool s_promoteEverywhere = Environment.GetEnvironmentVariable("IL2CPP_PROMOTE_ALL") == "1";

    private static readonly bool s_promoteDisabled = Environment.GetEnvironmentVariable("IL2CPP_NO_PROMOTE") == "1";

    public static IReadOnlyDictionary<ulong, InstructionSubstitution> Plan(
        OriginFacts facts,
        OriginTypes types,
        RuntimeClassImage image,
        Func<TypeKey, ClassShape?> shapeOf,
        Func<SsaOperation, ulong?> addressOf,
        bool specialized,
        Action<string>? trace = null,
        SpecializationModel? model = null,
        int cellRegister = FrameCellPromotion.FirstRegister,
        ICollection<ulong>? unsettled = null,
        IReadOnlySet<ulong>? keptInMemory = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        ArgumentNullException.ThrowIfNull(types);
        ArgumentNullException.ThrowIfNull(image);
        var method = facts.Method;
        var empty = ImmutableDictionary<ulong, InstructionSubstitution>.Empty;

        // ① 读运行时类成员的访存点：每颗读出来的值的已知位。
        var seeds = new Dictionary<SsaValueId, KnownBits>();
        var loads = new Dictionary<SsaOperation, InstructionSubstitution>(ReferenceEqualityComparer.Instance);
        var interesting = false;
        foreach (var site in facts.Sites)
        {
            if (site.IsStore
                || site.Values.IsDefaultOrEmpty
                || site.Size <= 0
                || site.Size % site.Values.Length != 0
                || facts.Classify(types.Through(site.Address)) is not { Kind: AddressKind.Rooted } address)
            {
                continue;
            }

            var owner = types.TypeOf(address.Base);
            if (owner is { Runtime: RuntimeKind.FieldTable, Subject: { } declaring })
            {
                // FieldInfo.offset：第 i 个字段在这次实例化里的位移。
                if (site.Values.Length == 1
                    && image.FieldInfo is { } field
                    && address.Offset >= 0
                    && address.Offset % field.Size == field.Offset.Offset
                    && site.Size == field.Offset.Size
                    && model?.FieldOffset?.Invoke(declaring, (int)(address.Offset / field.Size)) is { } fieldAt
                    && method.Values.TryGetValue(site.Values[0], out var offsetValue))
                {
                    var bits = site.Size * 8;
                    var raw = new KnownBits(unchecked((ulong)fieldAt) & WidthMask(bits), WidthMask(bits));
                    var extends = Attribute(site.Operation, "mnemonic") is { } load && load.Contains("rs", StringComparison.Ordinal);
                    seeds[site.Values[0]] = Extended(raw, bits, extends, WidthMask(offsetValue.Width));
                    loads[site.Operation] = new InstructionSubstitution.LoadedConstant([new LoadedValue(0, raw.Value)]);
                    trace?.Invoke($"读 {declaring.Name} 第 {address.Offset / field.Size} 个字段的 FieldInfo.offset = {fieldAt}");
                }

                continue;
            }

            if (owner is not { Runtime: RuntimeKind.Klass or RuntimeKind.ObjectKlass, Subject: { } subject })
            {
                continue;
            }

            // 读 klass->fields：后面可能有吃 FieldInfo* 的 helper。
            interesting |= owner.Runtime == RuntimeKind.Klass && image.ClassFields == address.Offset;
            if (shapeOf(subject) is not { } shape)
            {
                continue;
            }

            var element = site.Size / site.Values.Length;
            var signed = Attribute(site.Operation, "mnemonic") is { } mnemonic
                && (mnemonic == "ldpsw" || mnemonic.Contains("rs", StringComparison.Ordinal));
            var constants = ImmutableArray.CreateBuilder<LoadedValue>();
            for (var index = 0; index < site.Values.Length; index++)
            {
                if (image.Member(shape, owner.Runtime == RuntimeKind.Klass, address.Offset + ((long)index * element), element) is not { } raw
                    || !method.Values.TryGetValue(site.Values[index], out var loaded))
                {
                    continue;
                }

                seeds[site.Values[index]] = Extended(raw, element * 8, signed, WidthMask(loaded.Width));
                if (raw.Covers(WidthMask(element * 8)))
                {
                    constants.Add(new LoadedValue(index, raw.Value));
                }

                trace?.Invoke($"读 {subject.Name}{(owner.Runtime == RuntimeKind.Klass ? string.Empty : "（对象的类）")} +{address.Offset + ((long)index * element)}/{element} = 0x{raw.Value:X} 已知位 0x{raw.Mask:X}");
            }

            if (constants.Count > 0)
            {
                loads[site.Operation] = new InstructionSubstitution.LoadedConstant(constants.ToImmutable());
            }
        }

        // 运行时自己的结构指针（类对象、MethodInfo、RGCTX 表、静态存储块……）填好之后不为空（<see cref="OriginTypes.IsEstablishedPointer"/>）：
        // 对它判空是懒初始化的守卫，稳定运行时走「已填好」那一条。读这类指针的方法到处都是（每次静态字段访问都读一次静态存储块的地址），
        // 没有判定因此定下来的方法不为它进入特化。
        var established = new Dictionary<SsaValueId, KnownBits>();
        foreach (var site in facts.Sites)
        {
            if (!site.IsStore
                && !site.Values.IsDefaultOrEmpty
                && site.Values.Length == 1
                && site.Size == 8
                && !seeds.ContainsKey(site.Values[0])
                && types.IsEstablishedPointer(site.Values[0]))
            {
                established[site.Values[0]] = new KnownBits(0, 0, NonZero: true);
            }
        }

        if (established.Count > 0 && (seeds.Count > 0 || specialized || interesting || Decides(method, established)))
        {
            foreach (var (value, bits) in established)
            {
                seeds[value] = bits;
            }

            trace?.Invoke($"填好之后不为空的运行时指针：{established.Count} 次读");
        }

        var returns = model?.Returns;
        if (returns is not null
            && method.Blocks.Values.Any(block => block.Operations.Any(operation => operation.Opcode == MachineOpcode.TailCall)))
        {
            // 尾调用把缓冲原样转交给别的函数去写：那条路上没有「返回前」可以装寄存器，不换。
            returns = null;
        }

        var invoked = new Dictionary<SsaOperation, InstructionSubstitution>(ReferenceEqualityComparer.Instance);
        var routed = new Dictionary<SsaOperation, InstructionSubstitution>(ReferenceEqualityComparer.Instance);
        SsaDominance? dominance = null;
        if (model?.InvokedCall is { } layoutOf)
        {
            foreach (var call in method.Blocks.Values.SelectMany(block => block.Operations))
            {
                if (call.Opcode != MachineOpcode.Call || Attribute(call, "mnemonic") != "blr" || Attribute(call, "managed-call") is not null)
                {
                    continue;
                }

                if (types.InvokedMethod(call) is var (target, dispatched))
                {
                    if (layoutOf(target, dispatched) is { } layout)
                    {
                        // 被调方法是从汇合出来的虚表格里取的（内联的接口查找与查询 helper 各算一份）：查找那一段只留查询 helper 那一路。
                        // 那一段说不清（不是单入单出的纯查找）就连这次调用也不动。
                        if (types.InvokedThroughJoin(call) is { } joined)
                        {
                            if (LookupRoute(method, facts, types, dominance ??= new SsaDominance(method), joined, trace) is not { } route)
                            {
                                continue;
                            }

                            foreach (var (branch, holds) in route)
                            {
                                routed[branch] = new InstructionSubstitution.KnownCondition(holds);
                            }
                        }

                        invoked[call] = new InstructionSubstitution.InvokedCall(layout);
                    }
                }
                else if (types.CalledMethodPointer(call) is var (direct, register)
                    && layoutOf(direct, false) is { MethodRegister: { } expected } standard
                    && register == expected)
                {
                    // 直接调 methodPointer：调用方已经按某套约定摆好了实参。隐藏的 MethodInfo 实参落在标准约定说的那个寄存器上，
                    // 才是按标准约定调的（完全共享的约定在它前面多一个返回缓冲，位置对不上）。
                    invoked[call] = new InstructionSubstitution.CalledMethod(standard.Token, standard.PassedRegisters);
                }
            }
        }

        if (seeds.Count == 0 && !specialized && !interesting && returns is null && invoked.Count == 0)
        {
            // 没有按运行时事实可定的东西。帧格提升目前只跟着特化过的方法做；开关打开时所有方法都做（IL2CPP_PROMOTE_ALL=1）。
            return s_promoteEverywhere && !s_promoteDisabled
                ? FrameCellPromotion.Plan(facts, types.Frame, addressOf, cellRegister, trace, keptInMemory)
                    .ToImmutableDictionary(pair => pair.Key, pair => (InstructionSubstitution)pair.Value)
                : empty;
        }

        // 从帧格整格读回的值就是存进去的那颗值（帧模型按到达定义给的等式，<see cref="OriginTypes.Through"/>）：
        // 大方法里寄存器不够，读到的大小常在序言里存一次、用的时候读回。已知位跟着过去；
        // 读回的值已由帧模型证明是常数时（例如特化后的 sizeof(T) 溢出再读回，进而用于动态开栈对齐与 memcpy/memset 长度），
        // 直接把该通用寄存器读替换为常数装载，让后续基于它的栈指针算术也能在来源引擎里折成静态帧位移。
        var reloads = new Dictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>();
        foreach (var site in facts.Sites)
        {
            if (site.IsStore || site.Values.IsDefaultOrEmpty)
            {
                continue;
            }

            var mnemonic = Attribute(site.Operation, "mnemonic");
            var canSubstitute = !loads.ContainsKey(site.Operation)
                && mnemonic is "ldr" or "ldur" or "ldp" or "ldrb" or "ldurb" or "ldrh" or "ldurh" or "ldrsb" or "ldursb" or "ldrsh" or "ldursh" or "ldrsw" or "ldursw"
                && site.Values.Length == (mnemonic == "ldp" ? 2 : 1)
                && site.Values.All(v => method.Values.TryGetValue(v, out var d)
                    && d.Width is 32 or 64
                    && d.Variable.Length >= 2
                    && d.Variable[0] is 'x' or 'w'
                    && char.IsAsciiDigit(d.Variable[1]));
            ImmutableArray<LoadedValue>.Builder? constants = null;
            for (var index = 0; index < site.Values.Length; index++)
            {
                var value = site.Values[index];
                if (seeds.ContainsKey(value))
                {
                    continue;
                }

                var form = facts.FormOf(value);
                var stored = types.Through(form);
                if (stored.Equals(form))
                {
                    continue;
                }

                if (stored.IsConstant)
                {
                    var element = site.Size > 0 && site.Values.Length > 0 ? site.Size / site.Values.Length : 0;
                    var loadBits = element is 1 or 2 or 4 or 8
                        ? element * 8
                        : stored.Width is > 0 and <= 64
                            ? stored.Width
                            : 64;
                    var loadMask = WidthMask(loadBits);
                    var rawBits = unchecked((ulong)stored.Constant) & loadMask;
                    var signed = mnemonic is not null
                        && (mnemonic == "ldpsw" || mnemonic.Contains("rs", StringComparison.Ordinal));
                    var destBits = OperandWidth(site.Operation)
                        ?? (method.Values.TryGetValue(value, out var loadedValue) && loadedValue.Width is > 0 and <= 64
                            ? loadedValue.Width
                            : 64);
                    // ARM64: 写 32 位 W 寄存器（`ldr w1`、`ldrb w1`、`ldrsb w1`、`ldrsh w1`）会把对应 X 寄存器的高 32 位清零；
                    // `stored.Constant` 是按 64 位符号扩展存着的 long，必须按实际读宽与目的寄存器宽重塑，绝不能把高 32 位错置成全 1。
                    var seeded = Extended(new KnownBits(rawBits, loadMask), loadBits, signed, WidthMask(destBits));
                    if (destBits == 32)
                    {
                        seeded = new KnownBits(seeded.Value & 0xFFFF_FFFFUL, seeded.Mask | ~0xFFFF_FFFFUL);
                    }

                    seeds[value] = seeded;
                    if (canSubstitute)
                    {
                        constants ??= ImmutableArray.CreateBuilder<LoadedValue>();
                        constants.Add(new LoadedValue(index, seeded.Value));
                    }
                }
                else if (stored.TrySingleRoot(out var root, out var offset)
                    && offset == 0
                    && root.Value != value
                    && root.Kind is not (OriginRootKind.EntryStack or OriginRootKind.Undefined))
                {
                    reloads[value] = (root.Value, root.Kind);
                }
            }

            if (constants is { Count: > 0 })
            {
                loads[site.Operation] = new InstructionSubstitution.LoadedConstant(constants.ToImmutable());
            }
        }

        // ② 已知位向前传到不动点。
        if (KnownBitsAnalysis.Run(method, seeds, reloads) is not { } known)
        {
            return empty;
        }

        // ③ 逐条定案；同一个地址上的运算（被复制过的指令）必须得出同一个结论，否则这个地址不动。
        var proposals = new Dictionary<ulong, InstructionSubstitution?>();
        foreach (var block in known.Order)
        {
            foreach (var operation in method.Blocks[block].Operations)
            {
                if (operation.Opcode is not (MachineOpcode.Load or MachineOpcode.ConditionalBranch or MachineOpcode.Select or MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return)
                    || addressOf(operation) is not { } at)
                {
                    continue;
                }

                var proposal = operation.Opcode switch
                {
                    MachineOpcode.Load => loads.GetValueOrDefault(operation),
                    MachineOpcode.ConditionalBranch => Branch(method, known, operation) ?? routed.GetValueOrDefault(operation),
                    MachineOpcode.Select => Selection(known, operation),
                    MachineOpcode.Return => returns is null ? null : new InstructionSubstitution.ReturnFromBuffer(returns.Pieces),
                    MachineOpcode.TailCall => MemoryCall(facts, types, known, operation, returns: null),
                    _ => invoked.GetValueOrDefault(operation) ?? MemoryCall(facts, types, known, operation, returns: null) ?? Inlined(facts, types, image, model, operation) ?? InlinedFlow(facts, types, model, operation, trace)
                };
                // 并进来的体里（运算带着展开身份）这一轮定不下来的运行时元数据分支、认不出被调方法的间接调用、谁也不认识的直接调用
                // （不是运行时 helper、不是托管方法、也并不进来的原生函数）：报给管线，方案收敛时还在的，它所在的那次并入要收回——
                // 并入是为了把一个函数按已知类型形状特化成后面的层看得懂的东西；
                // 若类型形状分支（如 UnBox_Any 的 valuetype / nullabletype）已定，剩下的只是普通托管值判定（如 obj == null、IsInst != null）
                // 与已知 helper 调用，则这次部分求值已经成功，不必收回。
                if (proposal is null
                    && unsettled is not null
                    && Attribute(operation, "site") is not null
                    && ((operation.Opcode == MachineOpcode.ConditionalBranch && BranchTestsStaticMetadata(method, facts, types, operation))
                        || (operation.Opcode == MachineOpcode.Call
                            && Attribute(operation, "managed-call") is null
                            && (Attribute(operation, "mnemonic") == "blr" || !types.IsKnownCallee(operation)))))
                {
                    unsettled.Add(at);
                    trace?.Invoke($"未定 0x{at:X}（第 {(at >> 40) & 0xFF}/{(at >> 48) & 0xFF}/{(at >> 56) & 0xFF} 条）{Attribute(operation, "mnemonic")} {string.Join(", ", operation.Inputs.Select(input => facts.FormOf(input).ToString()))}");
                }

                if (!proposals.TryGetValue(at, out var earlier))
                {
                    proposals[at] = proposal;
                }
                else if (!Equals(earlier, proposal))
                {
                    proposals[at] = null;
                }
            }
        }

        // ④ 帧格提升：自成一体的一组帧读写换成伪寄存器（<see cref="FrameCellPromotion"/>）。一组必须一起换：有一条已经另有结论就整轮不提。
        if (!s_promoteDisabled)
        {
            var cells = FrameCellPromotion.Plan(facts, types.Frame, addressOf, cellRegister, trace, keptInMemory);
            if (cells.Keys.All(at => !proposals.TryGetValue(at, out var other) || other is null))
            {
                foreach (var (at, promoted) in cells)
                {
                    proposals[at] = promoted;
                }
            }
        }

        var plan = empty.ToBuilder();
        foreach (var (at, proposal) in proposals)
        {
            if (proposal is not null)
            {
                plan[at] = proposal;
                trace?.Invoke($"0x{at:X} → {proposal}");
            }
        }

        if (returns is not null && plan.Values.Any(item => item is InstructionSubstitution.ReturnFromBuffer))
        {
            plan[returns.Entry] = new InstructionSubstitution.PrivateReturnBuffer(returns.Register);
            trace?.Invoke($"0x{returns.Entry:X} → 返回缓冲 x{returns.Register} 换成私有帧槽");
        }
        else
        {
            foreach (var at in plan.Where(pair => pair.Value is InstructionSubstitution.ReturnFromBuffer).Select(pair => pair.Key).ToArray())
            {
                plan.Remove(at);
            }
        }

        return plan.ToImmutable();
    }

    /// <summary>
    /// 接口派发的内联查找：汇合 <paramref name="joined"/>（定性已经说明各路算出来的是虚表里的同一格）之前那一段，从它的直接支配块起、到汇合块止，
    /// 各路只做一件事——算这一格。其中一路是查询 helper（对任何输入都算得出这一格），所以整段可以只走那一路：把通向 helper 的路上的条件分支定下来。
    /// 成立的条件都是性质，不是写法：
    /// <list type="bullet">
    /// <item>这一段单入单出：块都被入口支配、没有旁路进来，出去只到汇合块；</item>
    /// <item>段里只有读运行时结构、算术、比较、分支，和一次查询 helper 的调用——没有写、没有别的调用；</item>
    /// <item>段里算出来的值只在段里用，或者经汇合块的 φ 出去；那些 φ 要么定性说各路是同一个东西，要么各路本来就是同一颗值，
    /// 要么在 helper 那一路上是调用毁掉的寄存器（那条路本来就可能走到，之后没人能用它）。</item>
    /// </list>
    /// 给出要定下来的分支和各自的去向；任何一条不成立为空。
    /// </summary>
    private static IReadOnlyList<(SsaOperation Branch, bool Holds)>? LookupRoute(
        SsaMethod method,
        OriginFacts facts,
        OriginTypes types,
        SsaDominance dominance,
        SsaValueId joined,
        Action<string>? trace)
    {
        const int MaximumRegion = 64;
        if (facts.DefinitionOf(joined) is not ({ Opcode: MachineOpcode.Phi } merge, _)
            || !facts.BlockOf(merge, out var exit)
            || dominance.ImmediateDominator(exit) is not { } entry
            || !method.Blocks.TryGetValue(entry, out var entryBlock)
            || !method.Blocks.TryGetValue(exit, out var exitBlock))
        {
            return null;
        }

        static IEnumerable<BlockId> Normal(SsaBlock block) =>
            block.Edges.Where(edge => edge.Kind != ControlFlowEdgeKind.Exception && edge.Target is not null).Select(edge => edge.Target!.Value).Distinct();

        // 段：从入口的后继出发、不过汇合块能到的块。
        var region = new HashSet<BlockId>();
        var pending = new Stack<BlockId>(Normal(entryBlock));
        while (pending.TryPop(out var current))
        {
            if (current == exit || !region.Add(current))
            {
                continue;
            }

            if (current == entry || region.Count > MaximumRegion || !method.Blocks.TryGetValue(current, out var body) || !Normal(body).Any())
            {
                return Refuse("不是单入单出（绕回入口、太大或有别的出口）");
            }

            foreach (var next in Normal(body))
            {
                pending.Push(next);
            }
        }

        SsaOperation? lookup = null;
        var lookupBlock = default(BlockId);
        var defined = new HashSet<SsaValueId>();
        foreach (var id in region)
        {
            var body = method.Blocks[id];
            if (!dominance.Dominates(entry, id) || body.Predecessors.Any(predecessor => predecessor != entry && !region.Contains(predecessor)))
            {
                return Refuse("有旁路进来");
            }

            foreach (var operation in body.Operations)
            {
                switch (operation.Opcode)
                {
                    case MachineOpcode.Nop or MachineOpcode.Copy or MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Multiply
                        or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor or MachineOpcode.ShiftLeft or MachineOpcode.LogicalShiftRight
                        or MachineOpcode.ArithmeticShiftRight or MachineOpcode.SignExtend or MachineOpcode.ZeroExtend or MachineOpcode.Truncate
                        or MachineOpcode.BitCast or MachineOpcode.Piece or MachineOpcode.Subpiece or MachineOpcode.Compare or MachineOpcode.Select
                        or MachineOpcode.Address or MachineOpcode.Branch or MachineOpcode.ConditionalBranch or MachineOpcode.Phi:
                        break;
                    case MachineOpcode.Load when facts.SiteOfOperation(operation) is { } site && types.ReadsRuntimeStructure(site):
                        break;
                    case MachineOpcode.Call when lookup is null && types.IsDispatchLookup(operation):
                        lookup = operation;
                        lookupBlock = id;
                        break;
                    default:
                        return Refuse($"段里有别的事（{operation.Opcode}/{Attribute(operation, "mnemonic")}）");
                }

                defined.UnionWith(operation.Outputs);
                defined.UnionWith(operation.Kills);
            }
        }

        if (lookup is null)
        {
            return Refuse("段里没有查询 helper");
        }

        foreach (var (id, body) in method.Blocks)
        {
            if (region.Contains(id))
            {
                continue;
            }

            foreach (var operation in body.Operations)
            {
                if (operation.Opcode == MachineOpcode.Phi
                        ? id != exit && operation.PhiInputs.Any(input => defined.Contains(input.Value))
                        : operation.Inputs.Any(defined.Contains))
                {
                    return Refuse("段里算的值在外面还有人用");
                }
            }
        }

        // 入口 → helper 所在的块 → 汇合块：路上的条件分支按这条路定。
        var forced = new List<(SsaOperation Branch, bool Holds)>();
        if (Path(entry, lookupBlock) is not { } inward || Path(lookupBlock, exit) is not { } outward)
        {
            return Refuse("找不到只经过查询 helper 的路");
        }

        foreach (var path in new[] { inward, outward })
        {
            for (var index = 0; index + 1 < path.Count; index++)
            {
                var body = method.Blocks[path[index]];
                var successors = Normal(body).ToArray();
                if (successors.Length == 1)
                {
                    continue;
                }

                var branch = body.Operations.LastOrDefault(operation => operation.Opcode is not (MachineOpcode.Nop or MachineOpcode.Phi));
                var taken = body.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.True).Select(edge => edge.Target).ToArray();
                var fallthrough = body.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.False).Select(edge => edge.Target).ToArray();
                if (branch is not { Opcode: MachineOpcode.ConditionalBranch }
                    || taken is not [{ } whenTrue]
                    || fallthrough is not [{ } whenFalse]
                    || whenTrue == whenFalse
                    || (path[index + 1] != whenTrue && path[index + 1] != whenFalse))
                {
                    return Refuse("路上有定不了去向的分叉");
                }

                forced.Add((branch, path[index + 1] == whenTrue));
            }
        }

        // 汇合块的 φ：helper 那一路交进来的值要能代表各路。
        var arriving = outward[^2];
        foreach (var operation in exitBlock.Operations)
        {
            if (operation.Opcode != MachineOpcode.Phi || operation.Outputs.Length != 1)
            {
                continue;
            }

            var arms = operation.PhiInputs.Where(input => region.Contains(input.Predecessor)).ToArray();
            if (arms.Length == 0 || arms.All(arm => arm.Value == arms[0].Value))
            {
                continue;
            }

            if (operation.Outputs[0] == joined
                || types.TypeOf(new OriginRoot(OriginRootKind.Phi, operation.Outputs[0])).Runtime == RuntimeKind.InvokeData)
            {
                continue;
            }

            var handed = arms.Where(arm => arm.Predecessor == arriving).Select(arm => arm.Value).ToArray();
            if (handed.Length != 1
                || !(lookup.Kills.Contains(handed[0])
                     || lookup.Outputs.Skip(1).Contains(handed[0])
                     || (facts.FormOf(handed[0]).TrySingleRoot(out var clobbered, out _) && clobbered.Kind == OriginRootKind.Undefined)))
            {
                return Refuse("汇合处还有别的值随路而变");
            }
        }

        return forced;

        IReadOnlyList<(SsaOperation Branch, bool Holds)>? Refuse(string reason)
        {
            trace?.Invoke($"接口查找（汇合 {joined}）不改道：{reason}");
            return null;
        }

        List<BlockId>? Path(BlockId from, BlockId to)
        {
            var previous = new Dictionary<BlockId, BlockId>();
            var queue = new Queue<BlockId>();
            queue.Enqueue(from);
            while (queue.TryDequeue(out var current))
            {
                if (current == to && current != from)
                {
                    var path = new List<BlockId> { to };
                    while (path[^1] != from)
                    {
                        path.Add(previous[path[^1]]);
                    }

                    path.Reverse();
                    return path;
                }

                foreach (var next in Normal(method.Blocks[current]))
                {
                    if (next != from && (next == to || region.Contains(next)) && previous.TryAdd(next, current))
                    {
                        queue.Enqueue(next);
                    }
                }
            }

            return null;
        }
    }

    /// <summary>
    /// 直接调用一个小原生函数，而某个实参是「位移已知的字段」的 <c>FieldInfo*</c>：换成那个函数自己的体。
    /// 已经并进来的体里的调用（运算带着展开身份）接着并：helper 套 helper，直到剩下的都是说不清的函数。
    /// </summary>
    private static InstructionSubstitution? Inlined(
        OriginFacts facts,
        OriginTypes types,
        RuntimeClassImage image,
        SpecializationModel? model,
        SsaOperation call)
    {
        if (model?.NativeBody is not { } bodyOf
            || Attribute(call, "mnemonic") != "bl"
            || Attribute(call, "managed-call") is not null
            || CallSlots.DirectTarget(call) is not { } target)
        {
            return null;
        }

        if (Attribute(call, "site") is null && !PassesKnownField(facts, types, image, model, call))
        {
            return null;
        }

        var body = bodyOf(target);
        return body.IsDefault ? null : new InstructionSubstitution.InlinedBody(target, body);
    }

    /// <summary>
    /// 直接调用一个原生函数，而某个实参是画像答得出内容的运行时结构（类、方法、字段表）：函数做什么由这个结构的内容决定，
    /// 把它带控制流的体并进来（<see cref="InstructionSubstitution.InlinedFlow"/>），体里读结构的指令、按读到的值分支的指令后几轮照常定。
    /// 这是试着并：收敛之后体里还有定不下来的分支，说明这个函数的行为不只由画像决定，管线会收回。
    /// </summary>
    private static InstructionSubstitution? InlinedFlow(OriginFacts facts, OriginTypes types, SpecializationModel? model, SsaOperation call, Action<string>? trace)
    {
        if (model?.NativeFlow is not { } flowOf
            || Attribute(call, "mnemonic") != "bl"
            || Attribute(call, "managed-call") is not null
            || CallSlots.DirectTarget(call) is not { } target
            || CallSlots.Registers(call) is not { } registers)
        {
            return null;
        }

        if (trace is not null && Attribute(call, "site") is not null)
        {
            trace($"岛内调用 0x{target:X}：" + string.Join("；", Enumerable.Range(0, Math.Min(registers.Length, call.Inputs.Length))
                .Where(index => registers[index] is ['x', >= '0' and <= '3'])
                .Select(index => $"{registers[index]}={types.Through(facts.FormOf(call.Inputs[index]))}"
                    + (facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } rooted ? $" → {types.TypeOf(rooted.Base)}+{rooted.Offset}" : " → 无根"))));
        }

        for (var index = 0; index < registers.Length && index < call.Inputs.Length; index++)
        {
            if (registers[index] is ['x', >= '0' and <= '7']
                && facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } address
                && types.TypeOf(address.Base) is { Runtime: RuntimeKind.Klass or RuntimeKind.Method or RuntimeKind.FieldTable })
            {
                return flowOf(target) is { } flow ? new InstructionSubstitution.InlinedFlow(target, flow) : null;
            }
        }

        return null;
    }

    private static bool PassesKnownField(
        OriginFacts facts,
        OriginTypes types,
        RuntimeClassImage image,
        SpecializationModel model,
        SsaOperation call)
    {
        if (image.FieldInfo is not { } field
            || model.FieldOffset is not { } offsetOf
            || CallSlots.Registers(call) is not { } registers)
        {
            return false;
        }

        for (var index = 0; index < registers.Length && index < call.Inputs.Length; index++)
        {
            if (registers[index] is not ['x', >= '0' and <= '7'])
            {
                continue;
            }

            if (facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } address
                && address.Offset >= 0
                && address.Offset % field.Size == 0
                && types.TypeOf(address.Base) is { Runtime: RuntimeKind.FieldTable, Subject: { } declaring }
                && offsetOf(declaring, (int)(address.Offset / field.Size)) is not null)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>只凭这些事实，有没有哪条分支 / 条件选择能定下来。先看有没有判定可能用到它们（直接被分支 / 比较 / 选择读，或者进了汇合），都没有就不必传。</summary>
    private static bool Decides(SsaMethod method, IReadOnlyDictionary<SsaValueId, KnownBits> seeds)
    {
        var reached = false;
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            reached = operation.Opcode == MachineOpcode.Phi
                ? operation.PhiInputs.Any(input => seeds.ContainsKey(input.Value))
                : (operation.Opcode is MachineOpcode.ConditionalBranch or MachineOpcode.Select
                   || operation.Outputs.Any(output => method.Values.TryGetValue(output, out var described) && described.Variable == "nzcv"))
                  && operation.Inputs.Any(seeds.ContainsKey);
            if (reached)
            {
                break;
            }
        }

        if (!reached || KnownBitsAnalysis.Run(method, seeds) is not { } known)
        {
            return false;
        }

        foreach (var block in known.Order)
        {
            foreach (var operation in method.Blocks[block].Operations)
            {
                if ((operation.Opcode == MachineOpcode.ConditionalBranch && Branch(method, known, operation) is not null)
                    || (operation.Opcode == MachineOpcode.Select && Selection(known, operation) is not null))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 并入体里的一条条件分支是否还在测未定型的静态运行时结构（<c>Il2CppClass</c> / <c>MethodInfo</c> / <c>FieldInfo</c> / RGCTX），
    /// 而不是托管运行期数据（对象判空、IsInst 结果、对象动态类与目标类的比较等）。
    /// </summary>
    private static bool BranchTestsStaticMetadata(SsaMethod method, OriginFacts facts, OriginTypes types, SsaOperation branch)
    {
        if (branch.Inputs.Length == 0)
        {
            return true;
        }

        var mnemonic = Attribute(branch, "mnemonic");
        if (mnemonic is "tbz" or "tbnz" or "cbz" or "cbnz")
        {
            return DerivedFromStaticMetadata(method, facts, types, branch.Inputs[0], 0);
        }

        if (facts.DefinitionOf(branch.Inputs[0]) is var (producer, _)
            && producer.Opcode is MachineOpcode.Compare or MachineOpcode.Subtract or MachineOpcode.And
            && producer.Inputs.Length >= 2)
        {
            var sawStatic = false;
            foreach (var input in producer.Inputs)
            {
                if (facts.FormOf(input).IsConstant)
                {
                    continue;
                }

                if (!DerivedFromStaticMetadata(method, facts, types, input, 0))
                {
                    return false;
                }

                sawStatic = true;
            }

            return sawStatic;
        }

        return true;
    }

    private static bool DerivedFromStaticMetadata(SsaMethod method, OriginFacts facts, OriginTypes types, SsaValueId value, int depth)
    {
        if (depth >= 5)
        {
            return false;
        }

        var form = types.Through(facts.FormOf(value));
        if (form.IsConstant)
        {
            return false;
        }

        if (form.TrySingleRoot(out var root, out _))
        {
            if (IsStaticMetadataRuntime(types.TypeOf(root).Runtime))
            {
                return true;
            }

            if (root.Kind == OriginRootKind.Memory && facts.LoadOf(root.Value) is { } site)
            {
                var address = types.Through(site.Address);
                if (facts.Classify(address) is { Kind: AddressKind.Rooted } rooted)
                {
                    return IsStaticMetadataRuntime(types.TypeOf(rooted.Base).Runtime)
                        || DerivedFromStaticMetadata(method, facts, types, rooted.Base.Value, depth + 1);
                }

                foreach (var (term, _) in address.Terms)
                {
                    if (term.Kind != OriginRootKind.EntryStack
                        && (IsStaticMetadataRuntime(types.TypeOf(term).Runtime)
                            || DerivedFromStaticMetadata(method, facts, types, term.Value, depth + 1)))
                    {
                        return true;
                    }
                }

                return false;
            }

            if (root.Kind is OriginRootKind.SignExtended or OriginRootKind.ZeroExtended)
            {
                return DerivedFromStaticMetadata(method, facts, types, root.Value, depth + 1);
            }
        }

        if (facts.DefinitionOf(value) is var (operation, _))
        {
            return operation.Opcode switch
            {
                MachineOpcode.Copy or MachineOpcode.Truncate or MachineOpcode.ZeroExtend or MachineOpcode.SignExtend or MachineOpcode.BitCast
                    when operation.Inputs.Length >= 1 => DerivedFromStaticMetadata(method, facts, types, operation.Inputs[0], depth + 1),
                MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor or MachineOpcode.ShiftLeft or MachineOpcode.LogicalShiftRight or MachineOpcode.ArithmeticShiftRight or MachineOpcode.Add or MachineOpcode.Subtract
                    => operation.Inputs.Any(input => DerivedFromStaticMetadata(method, facts, types, input, depth + 1)),
                MachineOpcode.Phi
                    => operation.PhiInputs.Any(input => input.Value != value && DerivedFromStaticMetadata(method, facts, types, input.Value, depth + 1)),
                _ => false
            };
        }

        return false;
    }

    private static bool IsStaticMetadataRuntime(RuntimeKind? kind) =>
        kind is RuntimeKind.Klass or RuntimeKind.Method or RuntimeKind.FieldTable or RuntimeKind.Field or RuntimeKind.ClassRgctx or RuntimeKind.MethodRgctx;

    private static InstructionSubstitution? Branch(SsaMethod method, KnownBitsAnalysis known, SsaOperation operation)
    {
        switch (Attribute(operation, "mnemonic"))
        {
            case "tbz" or "tbnz" when operation.Inputs.Length >= 2
                                     && method.Values.TryGetValue(operation.Inputs[1], out var bitValue)
                                     && bitValue.Constant is { } bit and < 64:
            {
                var tested = known.Of(operation.Inputs[0]);
                if (((tested.Mask >> (int)bit) & 1) == 0)
                {
                    return null;
                }

                var set = ((tested.Value >> (int)bit) & 1) != 0;
                return new InstructionSubstitution.KnownCondition(Attribute(operation, "mnemonic") == "tbnz" ? set : !set);
            }

            case "cbz" or "cbnz" when operation.Inputs.Length >= 1 && OperandWidth(operation) is { } width:
            {
                return KnownBitsAnalysis.IsZero(known.Of(operation.Inputs[0]), WidthMask(width)) is { } zero
                    ? new InstructionSubstitution.KnownCondition(Attribute(operation, "mnemonic") == "cbz" ? zero : !zero)
                    : null;
            }

            case { } mnemonic when (mnemonic == "b" || mnemonic.StartsWith("b.", StringComparison.Ordinal))
                                   && operation.Inputs.Length >= 1
                                   && Attribute(operation, "condition") is { } condition:
                return known.FlagsOf(operation.Inputs[0]).Evaluate(condition) is { } holds
                    ? new InstructionSubstitution.KnownCondition(holds)
                    : null;
            default:
                return null;
        }
    }

    private static InstructionSubstitution? Selection(KnownBitsAnalysis known, SsaOperation operation) =>
        Attribute(operation, "mnemonic") is "csel" or "csinc" or "csinv" or "csneg" or "cset" or "csetm" or "cinc" or "cinv" or "cneg"
        && operation.Inputs.Length >= 1
        && Attribute(operation, "condition") is { } condition
        && known.FlagsOf(operation.Inputs[0]).Evaluate(condition) is { } holds
            ? new InstructionSubstitution.KnownCondition(holds)
            : null;

    private static InstructionSubstitution? MemoryCall(
        OriginFacts facts,
        OriginTypes types,
        KnownBitsAnalysis known,
        SsaOperation call,
        ReturnBufferPlan? returns)
    {
        var mnemonic = Attribute(call, "mnemonic");
        if (mnemonic is not ("bl" or "b") || types.MemoryCall(call) is not { } memory)
        {
            return null;
        }

        var isTail = mnemonic == "b";
        var returnPieces = isTail && returns is not null ? returns.Pieces : default;

        // 字节数：线性形本身是常数，或者已知位分析定出了整颗值（读运行时类得到、经帧格溢出再读回的大小）。
        long size;
        if (memory.Size is { } constant)
        {
            size = constant;
        }
        else if (CallSlots.Registers(call) is { } slots
            && Array.IndexOf(slots, "x2") is >= 0 and var count
            && count < call.Inputs.Length
            && known.Of(call.Inputs[count]) is { Mask: ulong.MaxValue, Value: <= int.MaxValue and var bytes })
        {
            size = (long)bytes;
        }
        else
        {
            return null;
        }

        if (size == 0)
        {
            return new InstructionSubstitution.ResultIsArgument(0, 0);
        }

        if (size > int.MaxValue || !InstructionSubstitutions.CanExpandBlock((int)size, memory.Fills))
        {
            return null;
        }

        if (!memory.Fills)
        {
            return new InstructionSubstitution.BlockCopy((int)size, returnPieces);
        }

        return facts.FormOf(call.Inputs[memory.Source]) is { IsConstant: true, Constant: 0 }
            ? new InstructionSubstitution.BlockClear((int)size, returnPieces)
            : null;
    }

    /// <summary>访存宽度里的已知位按读指令的扩展方式铺到寄存器宽度。</summary>
    private static KnownBits Extended(KnownBits raw, int bits, bool signed, ulong registerMask)
    {
        var loadMask = WidthMask(bits);
        var value = raw.Value & loadMask;
        var mask = raw.Mask & loadMask;
        if (bits < 64)
        {
            if (!signed)
            {
                mask |= ~loadMask;
            }
            else if (((mask >> (bits - 1)) & 1) != 0)
            {
                mask |= ~loadMask;
                if (((value >> (bits - 1)) & 1) != 0)
                {
                    value |= ~loadMask;
                }
            }
        }

        mask &= registerMask;
        return new KnownBits(value & mask, mask);
    }

    internal static ulong WidthMask(int width) => width is <= 0 or >= 64 ? ulong.MaxValue : (1UL << width) - 1;

    internal static string? Attribute(SsaOperation operation, string name) =>
        operation.Attributes is { } attributes && attributes.TryGetValue(name, out var value) ? value : null;

    /// <summary>指令第一个操作数的寄存器宽度（w → 32，x / sp → 64）：比较、测试类指令按它算。</summary>
    internal static int? OperandWidth(SsaOperation operation)
    {
        var text = Attribute(operation, "operand-text")?.TrimStart();
        if (string.IsNullOrEmpty(text))
        {
            return null;
        }

        var end = text.IndexOf(',', StringComparison.Ordinal);
        var first = (end < 0 ? text : text[..end]).Trim().ToLowerInvariant();
        if (first is "sp" or "xzr")
        {
            return 64;
        }

        if (first is "wsp" or "wzr")
        {
            return 32;
        }

        if (first.Length < 2 || !first[1..].All(char.IsDigit))
        {
            return null;
        }

        return first[0] switch
        {
            'w' => 32,
            'x' => 64,
            _ => null
        };
    }
}

/// <summary>NZCV 四个标志各自已知与否。</summary>
internal readonly record struct KnownFlags(bool? N, bool? Z, bool? C, bool? V)
{
    public static readonly KnownFlags None = default;

    /// <summary>条件码在这组标志下成立与否（ARM ARM C1.2.4）；要用的标志不全已知时为空。</summary>
    public bool? Evaluate(string condition) => condition switch
    {
        "eq" => Z,
        "ne" => Not(Z),
        "cs" or "hs" => C,
        "cc" or "lo" => Not(C),
        "mi" => N,
        "pl" => Not(N),
        "vs" => V,
        "vc" => Not(V),
        "hi" => And(C, Not(Z)),
        "ls" => Or(Not(C), Z),
        "ge" => Same(N, V),
        "lt" => Not(Same(N, V)),
        "gt" => And(Not(Z), Same(N, V)),
        "le" => Or(Z, Not(Same(N, V))),
        "al" => true,
        _ => null
    };

    private static bool? Not(bool? value) => value is { } known ? !known : null;

    private static bool? Same(bool? left, bool? right) => left is { } a && right is { } b ? a == b : null;

    private static bool? And(bool? left, bool? right) =>
        left == false || right == false ? false : left == true && right == true ? true : null;

    private static bool? Or(bool? left, bool? right) =>
        left == true || right == true ? true : left == false && right == false ? false : null;
}

/// <summary>
/// 已知位的前向数据流：每颗 SSA 值哪些位已知、是多少；NZCV 按产生它的指令的定义算。常数是全已知，读运行时类成员的值按种子，
/// 位运算 / 移位 / 扩展按位传，汇合取各路一致的位，其余运算的结果一位都不知道。按逆后序反复扫到不动点（汇合先只看已算过的路，
/// 回边算出来后只会去掉已知位，所以必然收敛）；到上限还没收敛就不给结论。
/// </summary>
internal sealed class KnownBitsAnalysis
{
    private const int MaximumPasses = 16;

    private readonly SsaMethod _method;
    private readonly IReadOnlyDictionary<SsaValueId, KnownBits> _seeds;
    private readonly Dictionary<SsaValueId, KnownBits> _bits = [];
    private readonly Dictionary<SsaValueId, KnownFlags> _flags = [];
    private readonly HashSet<SsaValueId> _defined = [];
    private bool _changed;

    private readonly IReadOnlyDictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>? _reloads;

    private KnownBitsAnalysis(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, KnownBits> seeds,
        IReadOnlyDictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>? reloads,
        ImmutableArray<BlockId> order)
    {
        _method = method;
        _seeds = seeds;
        _reloads = reloads;
        Order = order;
    }

    /// <summary>可达块，逆后序。</summary>
    public ImmutableArray<BlockId> Order { get; }

    /// <param name="reloads">读出来的值等于另一颗值（或它低 32 位的符号 / 零扩展，按根的种类）：已知位照抄。</param>
    public static KnownBitsAnalysis? Run(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, KnownBits> seeds,
        IReadOnlyDictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>? reloads = null)
    {
        var analysis = new KnownBitsAnalysis(method, seeds, reloads, ReversePostOrder(method));
        foreach (var block in analysis.Order)
        {
            foreach (var operation in method.Blocks[block].Operations)
            {
                foreach (var output in operation.Outputs)
                {
                    analysis._defined.Add(output);
                }
            }
        }

        for (var pass = 0; pass < MaximumPasses; pass++)
        {
            analysis._changed = false;
            foreach (var block in analysis.Order)
            {
                foreach (var operation in method.Blocks[block].Operations)
                {
                    analysis.Visit(operation);
                }
            }

            if (!analysis._changed)
            {
                return analysis;
            }
        }

        return null;
    }

    public KnownBits Of(SsaValueId value)
    {
        if (!_method.Values.TryGetValue(value, out var described))
        {
            return default;
        }

        var mask = RuntimeSpecializer.WidthMask(described.Width);
        if (described.Constant is { } constant)
        {
            return new KnownBits(constant & mask, mask);
        }

        return _bits.TryGetValue(value, out var known) ? known : default;
    }

    public KnownFlags FlagsOf(SsaValueId value) => _flags.TryGetValue(value, out var flags) ? flags : KnownFlags.None;

    /// <summary>这颗值（取 <paramref name="widthMask"/> 宽）是不是 0：有一位已知为 1 就不是；全已知就看值；否则不知道。</summary>
    public static bool? IsZero(KnownBits value, ulong widthMask)
    {
        if ((value.Value & value.Mask & widthMask) != 0 || (value.NonZero && widthMask == ulong.MaxValue))
        {
            return false;
        }

        return (value.Mask & widthMask) == widthMask ? true : null;
    }

    private static ImmutableArray<BlockId> ReversePostOrder(SsaMethod method)
    {
        var order = new List<BlockId>();
        var seen = new HashSet<BlockId>();
        var stack = new Stack<(BlockId Block, int Next)>();
        if (method.Blocks.ContainsKey(method.EntryBlock) && seen.Add(method.EntryBlock))
        {
            stack.Push((method.EntryBlock, 0));
        }

        while (stack.Count > 0)
        {
            var (block, next) = stack.Pop();
            var successors = method.Blocks[block].Successors;
            if (next < successors.Length)
            {
                stack.Push((block, next + 1));
                var successor = successors[next];
                if (method.Blocks.ContainsKey(successor) && seen.Add(successor))
                {
                    stack.Push((successor, 0));
                }
            }
            else
            {
                order.Add(block);
            }
        }

        order.Reverse();
        return [.. order];
    }

    private void Visit(SsaOperation operation)
    {
        if (operation.Outputs.Length == 0)
        {
            return;
        }

        if (operation.Opcode == MachineOpcode.Phi)
        {
            if (Meet(operation) is { } met)
            {
                Set(operation.Outputs[0], met);
            }

            return;
        }

        var data = operation.Opcode == MachineOpcode.Load ? null : Data(operation);
        for (var index = 0; index < operation.Outputs.Length; index++)
        {
            var output = operation.Outputs[index];
            if (operation.Opcode == MachineOpcode.Load)
            {
                Set(output, _seeds.TryGetValue(output, out var seed) ? seed : Reloaded(output));
            }
            else
            {
                Set(output, index == 0 && data is { } known ? known : default);
            }
        }

        if (FlagsOutput(operation) is { } flagsValue)
        {
            var flags = Flags(operation);
            if (!_flags.TryGetValue(flagsValue, out var earlier) || earlier != flags)
            {
                _flags[flagsValue] = flags;
                _changed = true;
            }
        }
    }

    /// <summary>读回来的值的已知位：等于存进去的那颗值的（扩展根按扩展的定义：源宽度以上的位是 0 或源最高位的复制）。</summary>
    private KnownBits Reloaded(SsaValueId output)
    {
        if (_reloads is null || !_reloads.TryGetValue(output, out var reload))
        {
            return default;
        }

        var width = WidthOf(output);
        var source = Of(reload.Source);
        var narrow = WidthOf(reload.Source);
        if (narrow == ulong.MaxValue || reload.Kind is not (OriginRootKind.ZeroExtended or OriginRootKind.SignExtended))
        {
            return Resize(source, narrow, width);
        }

        var low = new KnownBits(source.Value & source.Mask & narrow, source.Mask & narrow);
        if (reload.Kind == OriginRootKind.ZeroExtended)
        {
            return Resize(new KnownBits(low.Value, low.Mask | ~narrow), ulong.MaxValue, width);
        }

        var sign = (narrow >> 1) + 1;
        if ((source.Mask & sign) == 0)
        {
            return Resize(low, ulong.MaxValue, width);
        }

        var high = (source.Value & sign) != 0 ? ~narrow : 0UL;
        return Resize(new KnownBits(low.Value | high, low.Mask | ~narrow), ulong.MaxValue, width);
    }

    private void Set(SsaValueId value, KnownBits bits)
    {
        bits = bits with { Value = bits.Value & bits.Mask };
        if (!_bits.TryGetValue(value, out var earlier) || earlier != bits)
        {
            _bits[value] = bits;
            _changed = true;
        }
    }

    /// <summary>汇合：各路都已知且相同的位。还没算到的路（回边）先不算；一路都没算到就先不表态。</summary>
    private KnownBits? Meet(SsaOperation phi)
    {
        var width = WidthOf(phi.Outputs[0]);
        KnownBits? met = null;
        foreach (var input in phi.PhiInputs)
        {
            if (!_bits.ContainsKey(input.Value)
                && _defined.Contains(input.Value)
                && !(_method.Values.TryGetValue(input.Value, out var pending) && pending.Constant is not null))
            {
                continue;
            }

            var bits = Resize(Of(input.Value), WidthOf(input.Value), width);
            if (met is not { } current)
            {
                met = bits;
                continue;
            }

            var mask = current.Mask & bits.Mask & ~(current.Value ^ bits.Value);
            met = new KnownBits(
                current.Value & mask,
                mask,
                width == ulong.MaxValue && IsZero(current, width) == false && IsZero(bits, width) == false);
        }

        return met;
    }

    private ulong WidthOf(SsaValueId value) =>
        RuntimeSpecializer.WidthMask(_method.Values.TryGetValue(value, out var described) ? described.Width : 64);

    /// <summary>值换个宽度看：变窄是截断；变宽时高位不知道（调用方按指令的扩展规则另算）。</summary>
    private static KnownBits Resize(KnownBits bits, ulong from, ulong to)
    {
        var mask = bits.Mask & from & to;
        return new KnownBits(bits.Value & mask, mask, bits.NonZero && from == ulong.MaxValue && to == ulong.MaxValue);
    }

    private bool Modified(SsaOperation operation) =>
        RegisterOperandModifier.Has(operation) || RuntimeSpecializer.Attribute(operation, "immediate-shift") == "true";

    /// <summary>第一个输出的已知位（按指令的定义；ARM ARM C6.2）。不在表里的指令不表态。</summary>
    private KnownBits? Data(SsaOperation operation)
    {
        var width = WidthOf(operation.Outputs[0]);
        var bitCount = width == ulong.MaxValue ? 64 : System.Numerics.BitOperations.PopCount(width);
        var mnemonic = RuntimeSpecializer.Attribute(operation, "mnemonic");
        if (operation.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast
            && operation.Inputs.Length == 1
            && RuntimeSpecializer.Attribute(operation, "vector-splat") is null
            && WidthOf(operation.Inputs[0]) == width)
        {
            return Of(operation.Inputs[0]);
        }

        switch (mnemonic)
        {
            case "and" or "ands" or "bic" or "bics" or "orr" or "orn" or "mvn" or "eor" or "eon"
                when operation.Opcode is MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor
                     && operation.Inputs.Length == 2
                     && !Modified(operation):
            {
                var left = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                var right = Resize(Of(operation.Inputs[1]), ulong.MaxValue, width);
                if (RuntimeSpecializer.Attribute(operation, "invert-rhs") == "true")
                {
                    right = new KnownBits(~right.Value & right.Mask, right.Mask);
                }

                return operation.Opcode switch
                {
                    MachineOpcode.And => And(left, right),
                    MachineOpcode.Or => Or(left, right),
                    _ => new KnownBits((left.Value ^ right.Value) & left.Mask & right.Mask, left.Mask & right.Mask)
                };
            }

            case "lsl" or "lsr" or "asr"
                when operation.Inputs.Length == 2
                     && !Modified(operation)
                     && Of(operation.Inputs[1]) is var amount
                     && amount.Mask == WidthOf(operation.Inputs[1]):
            {
                var shift = (int)(amount.Value % (ulong)bitCount);
                var source = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                switch (mnemonic)
                {
                    case "lsl":
                        return new KnownBits((source.Value << shift) & width, ((source.Mask << shift) | ((1UL << shift) - 1)) & width);
                    case "lsr":
                        return new KnownBits(source.Value >> shift, ((source.Mask >> shift) | ~(width >> shift)) & width);
                    default:
                    {
                        var value = source.Value >> shift;
                        var mask = (source.Mask >> shift) & (width >> shift);
                        if (((source.Mask >> (bitCount - 1)) & 1) != 0)
                        {
                            mask |= ~(width >> shift) & width;
                            if (((source.Value >> (bitCount - 1)) & 1) != 0)
                            {
                                value |= ~(width >> shift) & width;
                            }
                        }

                        return new KnownBits(value & mask, mask);
                    }
                }
            }

            case "uxtb" or "uxth" or "uxtw" or "sxtb" or "sxth" or "sxtw" when operation.Inputs.Length == 1:
            {
                var from = mnemonic[^1] switch { 'b' => 8, 'h' => 16, _ => 32 };
                var low = RuntimeSpecializer.WidthMask(from);
                var source = Of(operation.Inputs[0]);
                var value = source.Value & low;
                var mask = source.Mask & low;
                if (mnemonic[0] == 'u')
                {
                    mask |= ~low;
                }
                else if (((mask >> (from - 1)) & 1) != 0)
                {
                    mask |= ~low;
                    if (((value >> (from - 1)) & 1) != 0)
                    {
                        value |= ~low;
                    }
                }

                mask &= width;
                return new KnownBits(value & mask, mask);
            }

            default:
                return null;
        }
    }

    private static KnownBits And(KnownBits left, KnownBits right)
    {
        // 结果位为 0：任一边已知为 0；为 1：两边都已知为 1。
        var zeros = (left.Mask & ~left.Value) | (right.Mask & ~right.Value);
        var ones = left.Mask & left.Value & right.Mask & right.Value;
        return new KnownBits(ones, zeros | ones);
    }

    private static KnownBits Or(KnownBits left, KnownBits right)
    {
        var ones = (left.Mask & left.Value) | (right.Mask & right.Value);
        var zeros = left.Mask & ~left.Value & right.Mask & ~right.Value;
        return new KnownBits(ones, zeros | ones);
    }

    private SsaValueId? FlagsOutput(SsaOperation operation)
    {
        foreach (var output in operation.Outputs)
        {
            if (_method.Values.TryGetValue(output, out var described) && described.Variable == "nzcv")
            {
                return output;
            }
        }

        return null;
    }

    /// <summary>
    /// 这条指令写出的 NZCV（ARM ARM C6.2：<c>cmp/subs/negs</c> 是减，<c>cmn/adds</c> 是加，<c>tst/ands/bics</c> 是与；
    /// 与的 C、V 恒为 0；减 0 不借位不溢出，加 0 不进位不溢出）。算不出的标志为空。
    /// </summary>
    private KnownFlags Flags(SsaOperation operation)
    {
        var mnemonic = RuntimeSpecializer.Attribute(operation, "mnemonic");
        var kind = mnemonic switch
        {
            "cmp" or "subs" or "negs" => 's',
            "cmn" or "adds" => 'a',
            "tst" or "ands" or "bics" => 'n',
            _ => '\0'
        };
        if (kind == '\0'
            || operation.Inputs.Length != 2
            || Modified(operation)
            || RuntimeSpecializer.OperandWidth(operation) is not { } bitCount)
        {
            return KnownFlags.None;
        }

        var width = RuntimeSpecializer.WidthMask(bitCount);
        var left = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
        var right = Resize(Of(operation.Inputs[1]), ulong.MaxValue, width);
        if (RuntimeSpecializer.Attribute(operation, "invert-rhs") == "true")
        {
            right = new KnownBits(~right.Value & right.Mask, right.Mask);
        }

        var sign = bitCount - 1;
        if (kind == 'n')
        {
            // 自己与自己（<c>tst x, x</c>）就是它自己：「不是 0」这条事实照样成立。
            var result = operation.Inputs[0] == operation.Inputs[1] && RuntimeSpecializer.Attribute(operation, "invert-rhs") != "true"
                ? left
                : And(left, right);
            return new KnownFlags(Bit(result, sign), IsZero(result, width), false, false);
        }

        if (left.Mask == width && right.Mask == width)
        {
            var a = left.Value;
            var b = right.Value;
            var result = (kind == 's' ? unchecked(a - b) : unchecked(a + b)) & width;
            var negative = ((result >> sign) & 1) != 0;
            var aNegative = ((a >> sign) & 1) != 0;
            var bNegative = ((b >> sign) & 1) != 0;
            return kind == 's'
                ? new KnownFlags(negative, result == 0, a >= b, aNegative != bNegative && negative != aNegative)
                : new KnownFlags(negative, result == 0, result < a, aNegative == bNegative && negative != aNegative);
        }

        if (right.Mask == width && right.Value == 0)
        {
            return new KnownFlags(Bit(left, sign), IsZero(left, width), kind == 's', false);
        }

        return KnownFlags.None;
    }

    private static bool? Bit(KnownBits value, int bit) =>
        ((value.Mask >> bit) & 1) != 0 ? ((value.Value >> bit) & 1) != 0 : null;
}
