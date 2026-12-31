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
        var abi = facts.Abi;
        var abiSpec = facts.AbiSpec;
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
                if (IsOpenSharedPlaceholder(declaring))
                {
                    continue;
                }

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
                    var extends = string.Equals(Attribute(site.Operation, "signedness"), "signed", StringComparison.OrdinalIgnoreCase)
                        || (Attribute(site.Operation, "mnemonic") is { } load && load.Contains("rs", StringComparison.Ordinal));
                    seeds[site.Values[0]] = Extended(raw, bits, extends, WidthMask(offsetValue.Width));
                    loads[site.Operation] = new InstructionSubstitution.LoadedConstant([new LoadedValue(0, raw.Value)]);
                    trace?.Invoke($"读 {declaring.Name} 第 {address.Offset / field.Size} 个字段的 FieldInfo.offset = {fieldAt}");
                }

                continue;
            }

            if (owner is not { Runtime: RuntimeKind.Klass or RuntimeKind.ObjectKlass, Subject: { } subject }
                || IsOpenSharedPlaceholder(subject))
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
            var signed = string.Equals(Attribute(site.Operation, "signedness"), "signed", StringComparison.OrdinalIgnoreCase)
                || (Attribute(site.Operation, "mnemonic") is { } mnemonic
                    && (mnemonic == "ldpsw" || mnemonic.Contains("rs", StringComparison.Ordinal)));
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
                && site.Size == abi.PointerSize
                && !seeds.ContainsKey(site.Values[0])
                && types.IsEstablishedPointer(site.Values[0]))
            {
                established[site.Values[0]] = new KnownBits(0, 0, NonZero: true);
            }
        }

        if (established.Count > 0 && (seeds.Count > 0 || specialized || interesting || Decides(method, abi, established)))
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
                if (call.Opcode != MachineOpcode.Call || !IsIndirectCall(call) || Attribute(call, "managed-call") is not null)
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
                && abi.Architecture switch
                {
                    TargetArchitecture.Arm64 =>
                        mnemonic is "ldr" or "ldur" or "ldp" or "ldrb" or "ldurb" or "ldrh" or "ldurh" or "ldrsb" or "ldursb" or "ldrsh" or "ldursh" or "ldrsw" or "ldursw"
                        && site.Values.Length == (mnemonic == "ldp" ? 2 : 1)
                        && site.Values.All(v => method.Values.TryGetValue(v, out var d)
                            && d.Width is 32 or 64
                            && d.Variable.Length >= 2
                            && d.Variable[0] is 'x' or 'w'
                            && char.IsAsciiDigit(d.Variable[1])),
                    TargetArchitecture.X64 =>
                        mnemonic is "mov" or "movzx" or "movsx" or "movsxd"
                        && site.Values.Length == 1
                        && method.Values.TryGetValue(site.Values[0], out var xd)
                        && xd.Width is 32 or 64
                        && !xd.Variable.StartsWith("xmm", StringComparison.OrdinalIgnoreCase)
                        && !xd.Variable.StartsWith("ymm", StringComparison.OrdinalIgnoreCase)
                        && !xd.Variable.StartsWith("zmm", StringComparison.OrdinalIgnoreCase),
                    TargetArchitecture.Arm32 =>
                        mnemonic is "ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh"
                        && site.Values.Length == 1
                        && method.Values.TryGetValue(site.Values[0], out var ad)
                        && ad.Width == 32
                        && ad.Variable.Length >= 2
                        && ad.Variable[0] is 'r' or 'R'
                        && char.IsAsciiDigit(ad.Variable[1]),
                    _ => false
                };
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
                            : abi.PointerBits;
                    var loadMask = WidthMask(loadBits);
                    var rawBits = unchecked((ulong)stored.Constant) & loadMask;
                    var signed = string.Equals(Attribute(site.Operation, "signedness"), "signed", StringComparison.OrdinalIgnoreCase)
                        || (mnemonic is not null && (mnemonic == "ldpsw" || mnemonic.Contains("rs", StringComparison.Ordinal)));
                    var destBits = OperandWidth(site.Operation, abi)
                        ?? (method.Values.TryGetValue(value, out var loadedValue) && loadedValue.Width is > 0 and <= 64
                            ? loadedValue.Width
                            : abi.PointerBits);
                    // 若目标 ABI 写 32 位寄存器隐式零扩展到 64 位（ARM64/X64），必须把高 32 位已知置 0；否则保持 32 位掩码。
                    var seeded = Extended(new KnownBits(rawBits, loadMask), loadBits, signed, WidthMask(destBits));
                    if (destBits == 32 && abi.ImplicitZeroExtend32To64)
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
        Dictionary<SsaValueId, List<SsaOperation>>? opUsers = unsettled is not null ? BuildValueUsers(method) : null;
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
                    MachineOpcode.ConditionalBranch => Branch(method, abi, known, operation) ?? routed.GetValueOrDefault(operation),
                    MachineOpcode.Select => Selection(known, operation),
                    MachineOpcode.Return => returns is null ? null : new InstructionSubstitution.ReturnFromBuffer(returns.Pieces),
                    MachineOpcode.TailCall => MemoryCall(facts, types, abi, abiSpec, known, operation, returns: null),
                    _ => invoked.GetValueOrDefault(operation) ?? MemoryCall(facts, types, abi, abiSpec, known, operation, returns: null) ?? Inlined(facts, types, abi, image, model, operation) ?? InlinedFlow(facts, types, abi, image, model, operation, trace)
                };
                // 并进来的体里（运算带着展开身份）这一轮定不下来的运行时元数据分支 / Select / 未折开的静态元数据读 / 未解析调用：
                // 报给管线，方案收敛时还在的，它所在的那次并入要收回。
                if (proposal is null
                    && unsettled is not null
                    && Attribute(operation, "site") is not null
                    && ((operation.Opcode == MachineOpcode.ConditionalBranch && BranchTestsStaticMetadata(method, facts, types, operation))
                        || (operation.Opcode == MachineOpcode.Select && operation.Inputs.Length >= 1 && DerivedFromStaticMetadata(method, facts, types, operation.Inputs[0], 0))
                        || (operation.Opcode == MachineOpcode.Load && IsUnsettledStaticMetadataLoad(facts, types, operation, opUsers!))
                        || (operation.Opcode == MachineOpcode.Call
                            && Attribute(operation, "managed-call") is null
                            && (IsIndirectCall(operation) || !types.IsKnownCallee(operation)))))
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

        // ④ 帧格提升：自成一体的一组帧读写换成伪寄存器（<see cref="FrameCellPromotion"/>）。
        // 必须等到本轮结构性特化（常数装载、分支/选择定论、memcpy 展开、invoker 展开、体并入）全部收敛、且没有待收回的未定并入体后才执行：
        // 否则在展开 BlockCopy / InvokedCall / InlinedFlow 的同一轮里，尚未展开的读对帧模型不可见，会把活存储误判为「1 写 0 读」并抹除，
        // 下一轮展开出来的读就变成读取 Entry 垃圾，直接破坏方法并触发 SpecWithdrawn。
        var hasStructuralProposal = proposals.Values.Any(proposal => proposal is not null);
        var hasUnsettled = unsettled is { Count: > 0 };
        var allowFramePromotion = s_promoteEverywhere
            || seeds.Count > established.Count
            || interesting
            || returns is not null
            || invoked.Count > 0;
        if (!s_promoteDisabled && allowFramePromotion && !hasStructuralProposal && !hasUnsettled)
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

        static bool IsNoReturnSink(SsaBlock body)
        {
            if (Normal(body).Any()
                || body.Operations.Any(op => op.Opcode is MachineOpcode.Return or MachineOpcode.IndirectBranch))
            {
                return false;
            }

            var last = body.Operations.LastOrDefault(op => op.Opcode is not (MachineOpcode.Nop or MachineOpcode.Phi));
            return last is not null
                && (string.Equals(Attribute(last, "noreturn"), "true", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(Attribute(last, "family"), "trap", StringComparison.OrdinalIgnoreCase));
        }

        // 段：从入口的后继出发、不过汇合块能到的块；允许慢路径抛异常等 noreturn 终点作为外部 sink。
        var region = new HashSet<BlockId>();
        var sinks = new HashSet<BlockId>();
        var pending = new Stack<BlockId>(Normal(entryBlock));
        while (pending.TryPop(out var current))
        {
            if (current == exit || sinks.Contains(current) || !region.Add(current))
            {
                continue;
            }

            if (current == entry || region.Count > MaximumRegion || !method.Blocks.TryGetValue(current, out var body))
            {
                return Refuse("不是单入单出（绕回入口、太大或有别的出口）");
            }

            if (!Normal(body).Any())
            {
                if (IsNoReturnSink(body))
                {
                    region.Remove(current);
                    sinks.Add(current);
                    continue;
                }

                return Refuse("不是单入单出（绕回入口、太大或有别的出口）");
            }

            foreach (var next in Normal(body))
            {
                pending.Push(next);
            }
        }

        foreach (var sink in sinks)
        {
            var sinkBody = method.Blocks[sink];
            if (!dominance.Dominates(entry, sink)
                || sinkBody.Predecessors.Any(pred => pred != entry && !region.Contains(pred) && !sinks.Contains(pred)))
            {
                return Refuse("慢路径终结块有外部前驱");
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
                        or MachineOpcode.MultiplySubtract
                        or MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor or MachineOpcode.ShiftLeft or MachineOpcode.LogicalShiftRight
                        or MachineOpcode.ArithmeticShiftRight or MachineOpcode.RotateRight or MachineOpcode.SignExtend or MachineOpcode.ZeroExtend or MachineOpcode.Truncate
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
            if (region.Contains(id) || sinks.Contains(id))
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

        // 检查从 lookup 之后沿 outward 到 exit 的途中：被 lookup 破坏或覆盖的寄存器不得被真实运算读取，仅允许纯 Copy 转手。
        var clobberedAliases = new HashSet<SsaValueId>(lookup.Kills);
        foreach (var extraOut in lookup.Outputs.Skip(1))
        {
            clobberedAliases.Add(extraOut);
        }

        for (var pathIdx = 0; pathIdx < outward.Count - 1; pathIdx++)
        {
            var body = method.Blocks[outward[pathIdx]];
            var startOps = pathIdx == 0;
            var seenLookup = !startOps;
            foreach (var op in body.Operations)
            {
                if (!seenLookup)
                {
                    if (ReferenceEquals(op, lookup))
                    {
                        seenLookup = true;
                    }

                    continue;
                }

                if (op.Opcode == MachineOpcode.Phi)
                {
                    continue;
                }

                if (op.Inputs.Any(clobberedAliases.Contains))
                {
                    if (op.Opcode == MachineOpcode.Copy && op.Inputs.Length == 1)
                    {
                        clobberedAliases.UnionWith(op.Outputs);
                    }
                    else
                    {
                        return Refuse("查找返回路线上使用了被调破坏的寄存器");
                    }
                }
            }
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

        static SsaValueId UnwrapCopies(OriginFacts originFacts, SsaValueId value)
        {
            var seenCopies = new HashSet<SsaValueId>();
            while (seenCopies.Add(value)
                && originFacts.DefinitionOf(value) is ({ Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copyOp, _))
            {
                value = copyOp.Inputs[0];
            }

            return value;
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
            var rootVal = handed.Length == 1 ? UnwrapCopies(facts, handed[0]) : default;
            if (handed.Length != 1
                || !(lookup.Kills.Contains(rootVal)
                     || lookup.Outputs.Skip(1).Contains(rootVal)
                     || (facts.FormOf(rootVal).TrySingleRoot(out var clobbered, out _) && clobbered.Kind == OriginRootKind.Undefined)))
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

    private static bool IsIndirectCall(SsaOperation call) =>
        string.Equals(Attribute(call, "indirect"), "true", StringComparison.OrdinalIgnoreCase)
        || string.Equals(Attribute(call, "mnemonic"), "blr", StringComparison.OrdinalIgnoreCase);

    private static bool IsDirectCall(SsaOperation call) =>
        call.Opcode == MachineOpcode.Call && !IsIndirectCall(call);

    private static bool IsArgumentSlotRegister(TargetAbiDescriptor abi, string register) =>
        abi.CanonicalArgumentRegister(register) is not null && abi.IsGeneralPurposeRegister(register);

    private static Dictionary<SsaValueId, List<SsaOperation>> BuildValueUsers(SsaMethod method)
    {
        var users = new Dictionary<SsaValueId, List<SsaOperation>>();
        foreach (var block in method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                foreach (var input in operation.Inputs)
                {
                    if (!users.TryGetValue(input, out var list))
                    {
                        users[input] = list = [];
                    }

                    list.Add(operation);
                }

                foreach (var phiInput in operation.PhiInputs)
                {
                    if (!users.TryGetValue(phiInput.Value, out var list))
                    {
                        users[phiInput.Value] = list = [];
                    }

                    list.Add(operation);
                }
            }
        }

        return users;
    }

    private static bool IsUnsettledStaticMetadataLoad(
        OriginFacts facts,
        OriginTypes types,
        SsaOperation load,
        Dictionary<SsaValueId, List<SsaOperation>> users)
    {
        if (facts.SiteOfOperation(load) is not { } site
            || facts.Classify(types.Through(site.Address)) is not { Kind: AddressKind.Rooted } addr
            || !IsStaticMetadataRuntime(types.TypeOf(addr.Base).Runtime))
        {
            return false;
        }

        foreach (var output in load.Outputs)
        {
            if (!users.TryGetValue(output, out var list))
            {
                continue;
            }

            foreach (var user in list)
            {
                if (user.Opcode is MachineOpcode.Call or MachineOpcode.TailCall && types.IsKnownCallee(user))
                {
                    continue;
                }

                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 直接调用一个小原生函数，而某个实参是「位移已知的字段」的 <c>FieldInfo*</c>：换成那个函数自己的体。
    /// 已经并进来的体里的调用（运算带着展开身份）接着并：helper 套 helper，直到剩下的都是说不清的函数。
    /// </summary>
    private static bool IsOpenSharedPlaceholder(TypeKey type) =>
        Semantics.FullySharedGenericAbi.IsFullySharedGenericType(type)
        || Semantics.RuntimeStructureQueries.IsUnboundTypeParameter(type);

    private static InstructionSubstitution? Inlined(
        OriginFacts facts,
        OriginTypes types,
        TargetAbiDescriptor abi,
        RuntimeClassImage image,
        SpecializationModel? model,
        SsaOperation call)
    {
        if (model?.NativeBody is not { } bodyOf
            || !IsDirectCall(call)
            || Attribute(call, "managed-call") is not null
            || CallSlots.DirectTarget(call) is not { } target)
        {
            return null;
        }

        // 已由 HelperWrapperBinder 证明为非 FieldData 的语义运行时助手（如 Box / Unbox / BoxUnbox / IsInst / ObjectNew / Rgctx / Virtual），
        // 由语义层直接按一等公民还原，绝不拆成裸机器指令体；仅 FieldData（get_field_data）在字段偏移已知时允许特化为直接偏移寻址。
        if (Attribute(call, "site") is null
            && types.IsRuntimeHelper(call)
            && !PassesKnownField(facts, types, abi, image, model, call))
        {
            return null;
        }

        if (Attribute(call, "site") is null && !PassesKnownField(facts, types, abi, image, model, call))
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
    private static InstructionSubstitution? InlinedFlow(
        OriginFacts facts,
        OriginTypes types,
        TargetAbiDescriptor abi,
        RuntimeClassImage image,
        SpecializationModel? model,
        SsaOperation call,
        Action<string>? trace)
    {
        if (model?.NativeFlow is not { } flowOf
            || !IsDirectCall(call)
            || Attribute(call, "managed-call") is not null
            || CallSlots.DirectTarget(call) is not { } target
            || CallSlots.Registers(call) is not { } registers)
        {
            return null;
        }

        // 已由 HelperWrapperBinder 识别出的高级运行时协议助手（UnBox_Any / UnboxNullable / IsInst / Box / Rgctx / Virtual 等）
        // 具有完整语义表示；除吃已知具体字段 FieldInfo* 的 get_field_data 外，绝不展开为裸控制流 + 字节拷贝，
        // 杜绝将可空拆箱等协议撕碎成未定型 ldp/stp 引发 SpecWithdrawn。
        if (types.IsRuntimeHelper(call) && !PassesKnownField(facts, types, abi, image, model, call))
        {
            return null;
        }

        if (trace is not null && Attribute(call, "site") is not null)
        {
            trace($"岛内调用 0x{target:X}：" + string.Join("；", Enumerable.Range(0, Math.Min(registers.Length, call.Inputs.Length))
                .Where(index => IsArgumentSlotRegister(abi, registers[index]))
                .Take(4)
                .Select(index => $"{registers[index]}={types.Through(facts.FormOf(call.Inputs[index]))}"
                    + (facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } rooted ? $" → {types.TypeOf(rooted.Base)}+{rooted.Offset}" : " → 无根"))));
        }

        for (var index = 0; index < registers.Length && index < call.Inputs.Length; index++)
        {
            if (IsArgumentSlotRegister(abi, registers[index])
                && facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } address
                && types.TypeOf(address.Base) is { Runtime: RuntimeKind.Klass or RuntimeKind.Method or RuntimeKind.FieldTable } baseType
                && (baseType.Subject is not { } subj || !IsOpenSharedPlaceholder(subj)))
            {
                return flowOf(target) is { } flow ? new InstructionSubstitution.InlinedFlow(target, flow) : null;
            }
        }

        return null;
    }

    private static bool PassesKnownField(
        OriginFacts facts,
        OriginTypes types,
        TargetAbiDescriptor abi,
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
            if (!IsArgumentSlotRegister(abi, registers[index]))
            {
                continue;
            }

            if (facts.Classify(types.Through(facts.FormOf(call.Inputs[index]))) is { Kind: AddressKind.Rooted } address
                && address.Offset >= 0
                && address.Offset % field.Size == 0
                && types.TypeOf(address.Base) is { Runtime: RuntimeKind.FieldTable, Subject: { } declaring }
                && !IsOpenSharedPlaceholder(declaring)
                && offsetOf(declaring, (int)(address.Offset / field.Size)) is not null)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>只凭这些事实，有没有哪条分支 / 条件选择能定下来。先看有没有判定可能用到它们（直接被分支 / 比较 / 选择读，或者进了汇合），都没有就不必传。</summary>
    private static bool Decides(SsaMethod method, TargetAbiDescriptor abi, IReadOnlyDictionary<SsaValueId, KnownBits> seeds)
    {
        var reached = false;
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            reached = operation.Opcode == MachineOpcode.Phi
                ? operation.PhiInputs.Any(input => seeds.ContainsKey(input.Value))
                : (operation.Opcode is MachineOpcode.ConditionalBranch or MachineOpcode.Select
                   || operation.Outputs.Any(output => method.Values.TryGetValue(output, out var described) && abi.IsFlagsRegister(described.Variable)))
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
                if ((operation.Opcode == MachineOpcode.ConditionalBranch && Branch(method, abi, known, operation) is not null)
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

        var mnemonic = Attribute(branch, "mnemonic")?.ToLowerInvariant();
        if (Attribute(branch, "compare-zero") is not null || mnemonic is "tbz" or "tbnz" or "cbz" or "cbnz")
        {
            return DerivedFromStaticMetadata(method, facts, types, branch.Inputs[0], 0);
        }

        if (facts.DefinitionOf(branch.Inputs[0]) is var (producer, _)
            && producer.Opcode is MachineOpcode.Compare or MachineOpcode.Subtract or MachineOpcode.And or MachineOpcode.Add or MachineOpcode.Xor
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

    private static bool DerivedFromStaticMetadata(
        SsaMethod method,
        OriginFacts facts,
        OriginTypes types,
        SsaValueId value,
        int depth,
        HashSet<SsaValueId>? visited = null)
    {
        if (depth >= 12)
        {
            return false;
        }

        visited ??= [];
        if (!visited.Add(value))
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
                        || DerivedFromStaticMetadata(method, facts, types, rooted.Base.Value, depth + 1, visited);
                }

                foreach (var (term, _) in address.Terms)
                {
                    if (term.Kind != OriginRootKind.EntryStack
                        && (IsStaticMetadataRuntime(types.TypeOf(term).Runtime)
                            || DerivedFromStaticMetadata(method, facts, types, term.Value, depth + 1, visited)))
                    {
                        return true;
                    }
                }

                if (address.Terms.Count == 0
                    && site.Operation.Inputs.Any(input => DerivedFromStaticMetadata(method, facts, types, input, depth + 1, visited)))
                {
                    return true;
                }

                return false;
            }

            if (root.Kind is OriginRootKind.SignExtended or OriginRootKind.ZeroExtended)
            {
                return DerivedFromStaticMetadata(method, facts, types, root.Value, depth + 1, visited);
            }
        }

        if (facts.DefinitionOf(value) is var (operation, _))
        {
            return operation.Opcode switch
            {
                MachineOpcode.Copy or MachineOpcode.Truncate or MachineOpcode.ZeroExtend or MachineOpcode.SignExtend or MachineOpcode.BitCast
                    when operation.Inputs.Length >= 1 => DerivedFromStaticMetadata(method, facts, types, operation.Inputs[0], depth + 1, visited),
                MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor or MachineOpcode.ShiftLeft or MachineOpcode.LogicalShiftRight
                    or MachineOpcode.ArithmeticShiftRight or MachineOpcode.RotateRight or MachineOpcode.Add or MachineOpcode.Subtract
                    or MachineOpcode.Multiply or MachineOpcode.MultiplySubtract or MachineOpcode.Select or MachineOpcode.Compare
                    => operation.Inputs.Any(input => DerivedFromStaticMetadata(method, facts, types, input, depth + 1, visited)),
                MachineOpcode.Opaque when string.Equals(Attribute(operation, "memory.effects"), "none", StringComparison.OrdinalIgnoreCase)
                    => operation.Inputs.Any(input => DerivedFromStaticMetadata(method, facts, types, input, depth + 1, visited)),
                MachineOpcode.Phi
                    => operation.PhiInputs.Any(input => input.Value != value && DerivedFromStaticMetadata(method, facts, types, input.Value, depth + 1, visited)),
                _ => false
            };
        }

        return false;
    }

    private static bool IsStaticMetadataRuntime(RuntimeKind? kind) =>
        kind is RuntimeKind.Klass or RuntimeKind.Method or RuntimeKind.FieldTable or RuntimeKind.Field or RuntimeKind.ClassRgctx or RuntimeKind.MethodRgctx;

    private static InstructionSubstitution? Branch(SsaMethod method, TargetAbiDescriptor abi, KnownBitsAnalysis known, SsaOperation operation)
    {
        var mnemonic = Attribute(operation, "mnemonic")?.ToLowerInvariant();
        if (mnemonic is "tbz" or "tbnz"
            && operation.Inputs.Length >= 2
            && method.Values.TryGetValue(operation.Inputs[1], out var bitValue)
            && bitValue.Constant is { } bit and < 64)
        {
            var tested = known.Of(operation.Inputs[0]);
            if (((tested.Mask >> (int)bit) & 1) == 0)
            {
                return null;
            }

            var set = ((tested.Value >> (int)bit) & 1) != 0;
            return new InstructionSubstitution.KnownCondition(mnemonic == "tbnz" ? set : !set);
        }

        var compareZero = Attribute(operation, "compare-zero")?.ToLowerInvariant();
        if ((compareZero is "eq" or "ne" || mnemonic is "cbz" or "cbnz") && operation.Inputs.Length >= 1)
        {
            var width = OperandWidth(operation, abi)
                ?? (method.Values.TryGetValue(operation.Inputs[0], out var cbzVal) && cbzVal.Width is > 0 and <= 64 ? cbzVal.Width : abi.PointerBits);
            var isZero = KnownBitsAnalysis.IsZero(known.Of(operation.Inputs[0]), WidthMask(width));
            if (isZero is not { } zero)
            {
                return null;
            }

            var branchOnZero = compareZero is not null ? compareZero == "eq" : mnemonic == "cbz";
            return new InstructionSubstitution.KnownCondition(branchOnZero ? zero : !zero);
        }

        if (operation.Inputs.Length >= 1 && Attribute(operation, "condition") is { } condition)
        {
            return known.FlagsOf(operation.Inputs[0]).Evaluate(condition) is { } holds
                ? new InstructionSubstitution.KnownCondition(holds)
                : null;
        }

        return null;
    }

    private static InstructionSubstitution? Selection(KnownBitsAnalysis known, SsaOperation operation)
    {
        if (operation.Inputs.Length < 1 || Attribute(operation, "condition") is not { } condition)
        {
            return null;
        }

        return known.FlagsOf(operation.Inputs[0]).Evaluate(condition) is { } holds
            ? new InstructionSubstitution.KnownCondition(holds)
            : null;
    }

    private static InstructionSubstitution? MemoryCall(
        OriginFacts facts,
        OriginTypes types,
        TargetAbiDescriptor abi,
        TargetAbiSpec abiSpec,
        KnownBitsAnalysis known,
        SsaOperation call,
        ReturnBufferPlan? returns)
    {
        if (call.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
            || IsIndirectCall(call)
            || types.MemoryCall(call) is not { } memory)
        {
            return null;
        }

        var mnemonic = Attribute(call, "mnemonic");
        var isTail = call.Opcode == MachineOpcode.TailCall || mnemonic == "b";
        var returnPieces = isTail && returns is not null ? returns.Pieces : default;

        // 字节数：线性形本身是常数，或者已知位分析定出了整颗值（读运行时类得到、经帧格溢出再读回的大小）。
        long size;
        if (memory.Size is { } constant)
        {
            size = constant;
        }
        else if (abiSpec.IntArgumentRegisters.Count >= 3
            && CallSlots.Registers(call) is { } slots
            && abiSpec.IntArgumentRegisters[2] is var sizeReg
            && Array.FindIndex(slots, s => string.Equals(s, sizeReg, StringComparison.OrdinalIgnoreCase)
                || string.Equals(abi.CanonicalArgumentRegister(s), sizeReg, StringComparison.OrdinalIgnoreCase)) is >= 0 and var count
            && count < call.Inputs.Length
            && known.Of(call.Inputs[count]) is { Mask: var countMask, Value: <= int.MaxValue and var bytes }
            && countMask == WidthMask(facts.Method.Values.TryGetValue(call.Inputs[count], out var countVal) ? countVal.Width : abi.PointerBits))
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

    /// <summary>操作数的寄存器宽度：优先读取规范 IR 属性（<c>compare-width</c>/<c>width</c>），其次委托 <see cref="TargetAbiDescriptor"/>。</summary>
    internal static int? OperandWidth(SsaOperation operation, TargetAbiDescriptor? abi = null)
    {
        if ((Attribute(operation, "compare-width") ?? Attribute(operation, "width")) is { } widthText
            && int.TryParse(widthText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var attrWidth)
            && attrWidth is > 0 and <= 64)
        {
            return attrWidth;
        }

        return (abi ?? TargetAbiDescriptor.Aapcs64).TryGetOperandRegisterWidth(Attribute(operation, "operand-text"));
    }
}

/// <summary>NZCV / CPSR / RFLAGS 四个标志各自已知与否。</summary>
internal readonly record struct KnownFlags(bool? N, bool? Z, bool? C, bool? V)
{
    public static readonly KnownFlags None = default;

    /// <summary>条件码在这组标志下成立与否（涵盖 ARM64 / ARM32 / X64 条件码别名）。</summary>
    public bool? Evaluate(string condition) => condition.Trim().ToLowerInvariant() switch
    {
        "eq" or "e" or "z" or "equal" => Z,
        "ne" or "nz" or "notequal" => Not(Z),
        "cs" or "hs" or "ae" or "uge" => C,
        "cc" or "lo" or "b" or "ult" => Not(C),
        "mi" or "s" => N,
        "pl" or "ns" => Not(N),
        "vs" or "o" => V,
        "vc" or "no" => Not(V),
        "hi" or "a" or "ugt" => And(C, Not(Z)),
        "ls" or "be" or "ule" => Or(Not(C), Z),
        "ge" or "nl" or "sge" => Same(N, V),
        "lt" or "l" or "slt" => Not(Same(N, V)),
        "gt" or "g" or "sgt" => And(Not(Z), Same(N, V)),
        "le" or "ng" or "sle" => Or(Z, Not(Same(N, V))),
        "al" or "nv" => true,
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
/// 已知位的前向数据流（基于工作表收敛，取代固定 16 趟全方法扫描）：每颗 SSA 值哪些位已知、是多少；
/// 标志寄存器（NZCV/CPSR/RFLAGS）按产生它的指令定义算；支持位域提取/插入（ubfx/sbfx/ubfm/sbfm/bfi/bfxil/bfc）、
/// 通用扩展/截断（ZeroExtend/SignExtend/Truncate）、带进位链的加减（Add/Subtract）、RotateRight、Select 与部分掩码比较。
/// </summary>
internal sealed class KnownBitsAnalysis
{
    private readonly SsaMethod _method;
    private readonly TargetAbiDescriptor _abi;
    private readonly IReadOnlyDictionary<SsaValueId, KnownBits> _seeds;
    private readonly Dictionary<SsaValueId, KnownBits> _bits = [];
    private readonly Dictionary<SsaValueId, KnownFlags> _flags = [];
    private readonly HashSet<SsaValueId> _defined = [];
    private readonly Dictionary<SsaValueId, List<SsaOperation>> _users = [];
    private readonly Queue<SsaOperation> _worklist = new();
    private readonly HashSet<SsaOperation> _inQueue = new(ReferenceEqualityComparer.Instance);

    private readonly IReadOnlyDictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>? _reloads;

    private KnownBitsAnalysis(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, KnownBits> seeds,
        IReadOnlyDictionary<SsaValueId, (SsaValueId Source, OriginRootKind Kind)>? reloads,
        ImmutableArray<BlockId> order)
    {
        _method = method;
        _abi = TargetAbiDescriptor.For(method.Abi);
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
        var totalOps = 0;
        foreach (var block in analysis.Order)
        {
            foreach (var operation in method.Blocks[block].Operations)
            {
                totalOps++;
                foreach (var output in operation.Outputs)
                {
                    analysis._defined.Add(output);
                }

                foreach (var input in operation.Inputs)
                {
                    analysis.AddUser(input, operation);
                }

                foreach (var phiInput in operation.PhiInputs)
                {
                    analysis.AddUser(phiInput.Value, operation);
                }

                analysis.Enqueue(operation);
            }
        }

        var maxVisits = Math.Max(8192, totalOps * 128);
        var visits = 0;
        while (analysis._worklist.TryDequeue(out var operation))
        {
            analysis._inQueue.Remove(operation);
            if (++visits > maxVisits)
            {
                return null;
            }

            analysis.Visit(operation);
        }

        return analysis;
    }

    private void AddUser(SsaValueId value, SsaOperation user)
    {
        if (!_users.TryGetValue(value, out var list))
        {
            _users[value] = list = [];
        }

        list.Add(user);
    }

    private void Enqueue(SsaOperation operation)
    {
        if (_inQueue.Add(operation))
        {
            _worklist.Enqueue(operation);
        }
    }

    private void EnqueueUsers(SsaValueId value)
    {
        if (_users.TryGetValue(value, out var list))
        {
            foreach (var user in list)
            {
                Enqueue(user);
            }
        }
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

        if (_bits.TryGetValue(value, out var known))
        {
            return known;
        }

        return !_defined.Contains(value) && _seeds.TryGetValue(value, out var seed)
            ? new KnownBits(seed.Value & seed.Mask & mask, seed.Mask & mask, seed.NonZero && mask == ulong.MaxValue)
            : default;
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
                EnqueueUsers(flagsValue);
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
            EnqueueUsers(value);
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

    private bool HasUnresolvedModifier(SsaOperation operation)
    {
        if (RuntimeSpecializer.Attribute(operation, "immediate-shift") == "true")
        {
            return true;
        }

        return RegisterOperandModifier.Has(operation, _method.Abi)
            && !RegisterOperandModifier.TryParse(operation, out _, _method.Abi);
    }

    private KnownBits ApplyRightOperand(SsaOperation operation, SsaValueId operand, ulong width, int bitCount, out bool ok)
    {
        var right = Resize(Of(operand), ulong.MaxValue, width);
        if (RegisterOperandModifier.TryParse(operation, out var modifier, _method.Abi))
        {
            right = ApplyKnownModifier(right, modifier, bitCount, width);
        }
        else if (HasUnresolvedModifier(operation))
        {
            ok = false;
            return default;
        }

        if (RuntimeSpecializer.Attribute(operation, "invert-rhs") == "true")
        {
            right = new KnownBits(~right.Value & right.Mask & width, right.Mask & width);
        }

        ok = true;
        return right;
    }

    private static KnownBits ApplyKnownModifier(KnownBits source, RegisterOperandModifier.Modifier modifier, int bitCount, ulong width)
    {
        var amount = modifier.Amount;
        switch (modifier.Kind)
        {
            case RegisterOperandModifier.Kind.ShiftLeft:
                return amount == 0
                    ? source
                    : new KnownBits((source.Value << amount) & width, ((source.Mask << amount) | ((1UL << amount) - 1)) & width);
            case RegisterOperandModifier.Kind.ShiftRightLogical:
                return amount == 0
                    ? source
                    : new KnownBits(source.Value >> amount, ((source.Mask >> amount) | ~(width >> amount)) & width);
            case RegisterOperandModifier.Kind.ShiftRightArithmetic:
            {
                if (amount == 0) return source;
                var val = source.Value >> amount;
                var msk = (source.Mask >> amount) & (width >> amount);
                if (((source.Mask >> (bitCount - 1)) & 1) != 0)
                {
                    msk |= ~(width >> amount) & width;
                    if (((source.Value >> (bitCount - 1)) & 1) != 0)
                    {
                        val |= ~(width >> amount) & width;
                    }
                }

                return new KnownBits(val & msk, msk);
            }
            case RegisterOperandModifier.Kind.RotateRight:
            {
                var ror = amount % bitCount;
                if (ror == 0) return source;
                var val = ((source.Value >> ror) | (source.Value << (bitCount - ror))) & width;
                var msk = ((source.Mask >> ror) | (source.Mask << (bitCount - ror))) & width;
                return new KnownBits(val & msk, msk);
            }
            case RegisterOperandModifier.Kind.ZeroExtend:
                return ExtendKnown(source, modifier.SourceBits, signed: false, width);
            case RegisterOperandModifier.Kind.SignExtend:
                return ExtendKnown(source, modifier.SourceBits, signed: true, width);
            default:
                return source;
        }
    }

    private static KnownBits ExtendKnown(KnownBits source, int fromBits, bool signed, ulong destWidth)
    {
        var low = RuntimeSpecializer.WidthMask(fromBits);
        var value = source.Value & low;
        var mask = source.Mask & low;
        if (fromBits < 64)
        {
            if (!signed)
            {
                mask |= ~low;
            }
            else if (((mask >> (fromBits - 1)) & 1) != 0)
            {
                mask |= ~low;
                if (((value >> (fromBits - 1)) & 1) != 0)
                {
                    value |= ~low;
                }
            }
        }

        mask &= destWidth;
        return new KnownBits(value & mask, mask);
    }

    private static KnownBits ComputeAdd(KnownBits left, KnownBits right, ulong width)
    {
        var aMin = left.Value & left.Mask & width;
        var bMin = right.Value & right.Mask & width;
        var aMax = (aMin | (~left.Mask & width)) & width;
        var bMax = (bMin | (~right.Mask & width)) & width;
        var sumMin = unchecked(aMin + bMin);
        var sumMax = unchecked(aMax + bMax);
        var carryMin = sumMin ^ aMin ^ bMin;
        var carryMax = sumMax ^ aMax ^ bMax;
        var mask = left.Mask & right.Mask & ~(carryMin ^ carryMax) & width;
        return new KnownBits(sumMin & mask, mask);
    }

    private static KnownBits ComputeSub(KnownBits left, KnownBits right, ulong width)
    {
        var bInv = new KnownBits(~right.Value & right.Mask & width, right.Mask & width);
        var aMin = left.Value & left.Mask & width;
        var bMin = bInv.Value & bInv.Mask;
        var aMax = (aMin | (~left.Mask & width)) & width;
        var bMax = (bMin | (~bInv.Mask & width)) & width;
        var sumMin = unchecked(aMin + bMin + 1UL);
        var sumMax = unchecked(aMax + bMax + 1UL);
        var carryMin = sumMin ^ aMin ^ bMin;
        var carryMax = sumMax ^ aMax ^ bMax;
        var mask = left.Mask & right.Mask & ~(carryMin ^ carryMax) & width;
        return new KnownBits(sumMin & mask, mask);
    }

    private static KnownBits ApplySelectTransform(KnownBits arm, string? transform, ulong width) => transform?.ToLowerInvariant() switch
    {
        "inc" => ComputeAdd(arm, new KnownBits(1, width), width),
        "inv" => new KnownBits(~arm.Value & arm.Mask & width, arm.Mask & width),
        "neg" => ComputeSub(new KnownBits(0, width), arm, width),
        _ => arm
    };

    /// <summary>第一个输出的已知位（基于规范 Opcode 与跨 ISA 属性）。</summary>
    private KnownBits? Data(SsaOperation operation)
    {
        var width = WidthOf(operation.Outputs[0]);
        var bitCount = width == ulong.MaxValue ? 64 : System.Numerics.BitOperations.PopCount(width);
        var mnemonic = RuntimeSpecializer.Attribute(operation, "mnemonic")?.ToLowerInvariant();

        switch (operation.Opcode)
        {
            case MachineOpcode.Copy or MachineOpcode.BitCast
                when operation.Inputs.Length == 1
                     && RuntimeSpecializer.Attribute(operation, "vector-splat") is null
                     && WidthOf(operation.Inputs[0]) == width:
                return Of(operation.Inputs[0]);

            case MachineOpcode.Truncate when operation.Inputs.Length >= 1:
                return Resize(Of(operation.Inputs[0]), WidthOf(operation.Inputs[0]), width);

            case MachineOpcode.ZeroExtend or MachineOpcode.SignExtend when operation.Inputs.Length >= 1:
            {
                var signed = operation.Opcode == MachineOpcode.SignExtend;
                int fromBits;
                if (int.TryParse(RuntimeSpecializer.Attribute(operation, "source-width"), out var attrFrom) && attrFrom is > 0 and <= 64)
                {
                    fromBits = attrFrom;
                }
                else if (mnemonic is "uxtb" or "sxtb" or "uxth" or "sxth" or "uxtw" or "sxtw")
                {
                    fromBits = mnemonic[^1] switch { 'b' => 8, 'h' => 16, _ => 32 };
                }
                else
                {
                    var inputWidth = WidthOf(operation.Inputs[0]);
                    fromBits = inputWidth == ulong.MaxValue ? 64 : System.Numerics.BitOperations.PopCount(inputWidth);
                }

                return ExtendKnown(Of(operation.Inputs[0]), fromBits, signed, width);
            }

            case MachineOpcode.Add or MachineOpcode.Subtract when operation.Inputs.Length == 2:
            {
                var right = ApplyRightOperand(operation, operation.Inputs[1], width, bitCount, out var ok);
                if (!ok)
                {
                    return null;
                }

                var left = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                return operation.Opcode == MachineOpcode.Add
                    ? ComputeAdd(left, right, width)
                    : ComputeSub(left, right, width);
            }

            case MachineOpcode.And or MachineOpcode.Or or MachineOpcode.Xor when operation.Inputs.Length is 1 or 2:
            {
                if (operation.Inputs.Length == 1)
                {
                    if (RuntimeSpecializer.Attribute(operation, "invert-rhs") != "true")
                    {
                        return null;
                    }

                    var only = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                    return new KnownBits(~only.Value & only.Mask & width, only.Mask & width);
                }

                var right = ApplyRightOperand(operation, operation.Inputs[1], width, bitCount, out var ok);
                if (!ok)
                {
                    return null;
                }

                var left = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                return operation.Opcode switch
                {
                    MachineOpcode.And => And(left, right),
                    MachineOpcode.Or => Or(left, right),
                    _ => new KnownBits((left.Value ^ right.Value) & left.Mask & right.Mask & width, left.Mask & right.Mask & width)
                };
            }

            case MachineOpcode.ShiftLeft or MachineOpcode.LogicalShiftRight or MachineOpcode.ArithmeticShiftRight or MachineOpcode.RotateRight
                when operation.Inputs.Length == 2
                     && !HasUnresolvedModifier(operation)
                     && Of(operation.Inputs[1]) is var amount
                     && amount.Mask == WidthOf(operation.Inputs[1]):
            {
                var source = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
                if (operation.Opcode == MachineOpcode.RotateRight)
                {
                    var ror = (int)(amount.Value % (ulong)bitCount);
                    return ror == 0
                        ? source
                        : new KnownBits(
                            ((source.Value >> ror) | (source.Value << (bitCount - ror))) & width,
                            (((source.Mask >> ror) | (source.Mask << (bitCount - ror))) & width));
                }

                int shift;
                if (_abi.Architecture is TargetArchitecture.Arm64 or TargetArchitecture.X64 && bitCount is 32 or 64)
                {
                    shift = (int)(amount.Value % (ulong)bitCount);
                }
                else
                {
                    var rawShift = _abi.Architecture == TargetArchitecture.Arm32
                        ? (int)(amount.Value & 0xFFUL)
                        : (amount.Value >= (ulong)bitCount ? bitCount : (int)amount.Value);
                    if (rawShift >= bitCount)
                    {
                        if (operation.Opcode == MachineOpcode.ArithmeticShiftRight)
                        {
                            return Bit(source, bitCount - 1) is { } signBit
                                ? new KnownBits(signBit ? width : 0UL, width)
                                : new KnownBits(0, 0);
                        }

                        return new KnownBits(0, width);
                    }

                    shift = rawShift;
                }

                switch (operation.Opcode)
                {
                    case MachineOpcode.ShiftLeft:
                        return shift == 0
                            ? source
                            : new KnownBits((source.Value << shift) & width, ((source.Mask << shift) | ((1UL << shift) - 1)) & width);
                    case MachineOpcode.LogicalShiftRight:
                        return shift == 0
                            ? source
                            : new KnownBits(source.Value >> shift, ((source.Mask >> shift) | ~(width >> shift)) & width);
                    default: // ArithmeticShiftRight
                    {
                        if (shift == 0) return source;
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

            case MachineOpcode.Select when operation.Inputs.Length >= 3:
            {
                var condition = RuntimeSpecializer.Attribute(operation, "condition");
                bool? holds = condition is not null
                    ? FlagsOf(operation.Inputs[0]).Evaluate(condition)
                    : IsZero(Of(operation.Inputs[0]), WidthOf(operation.Inputs[0])) is { } zero ? !zero : null;

                var trueArm = ApplySelectTransform(
                    Resize(Of(operation.Inputs[1]), WidthOf(operation.Inputs[1]), width),
                    RuntimeSpecializer.Attribute(operation, "true-transform"),
                    width);
                var falseArm = ApplySelectTransform(
                    Resize(Of(operation.Inputs[2]), WidthOf(operation.Inputs[2]), width),
                    RuntimeSpecializer.Attribute(operation, "false-transform"),
                    width);

                if (holds is { } chosen)
                {
                    return chosen ? trueArm : falseArm;
                }

                var mask = trueArm.Mask & falseArm.Mask & ~(trueArm.Value ^ falseArm.Value) & width;
                return new KnownBits(
                    trueArm.Value & mask,
                    mask,
                    width == ulong.MaxValue && IsZero(trueArm, width) == false && IsZero(falseArm, width) == false);
            }

            case MachineOpcode.Opaque when RuntimeSpecializer.Attribute(operation, "family") is { } family
                                         && (family == "bitfield" || family.StartsWith("bitfield-", StringComparison.Ordinal))
                                         && mnemonic is not null:
                return BitfieldData(operation, mnemonic, width, bitCount);

            default:
                return null;
        }
    }

    private KnownBits? BitfieldData(SsaOperation operation, string mnemonic, ulong width, int bitCount)
    {
        var baseMnem = mnemonic.Split('.')[0];
        if (baseMnem is "ubfx" or "sbfx" or "ubfiz" or "sbfiz" or "ubfm" or "sbfm" && operation.Inputs.Length >= 3)
        {
            var lsbKnown = Of(operation.Inputs[1]);
            var widthKnown = Of(operation.Inputs[2]);
            if (lsbKnown.Mask != WidthOf(operation.Inputs[1]) || widthKnown.Mask != WidthOf(operation.Inputs[2]))
            {
                return null;
            }

            var arg1 = (int)lsbKnown.Value;
            var arg2 = (int)widthKnown.Value;
            var src = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);

            if (baseMnem is "ubfm" or "sbfm")
            {
                if (arg1 < 0 || arg1 >= bitCount || arg2 < 0 || arg2 >= bitCount)
                {
                    return null;
                }

                var isSigned = baseMnem == "sbfm";
                if (arg2 >= arg1)
                {
                    var fw = arg2 - arg1 + 1;
                    return ExtractBits(src, arg1, fw, isSigned, width);
                }

                var lsb = (bitCount - arg1) & (bitCount - 1);
                var insertWidth = arg2 + 1;
                if (lsb + insertWidth > bitCount)
                {
                    return null;
                }

                return InsertZeroExtendedBits(src, lsb, insertWidth, isSigned, width);
            }

            if (arg1 < 0 || arg2 <= 0 || arg1 + arg2 > bitCount)
            {
                return null;
            }

            return baseMnem switch
            {
                "ubfx" => ExtractBits(src, arg1, arg2, signed: false, width),
                "sbfx" => ExtractBits(src, arg1, arg2, signed: true, width),
                "ubfiz" => InsertZeroExtendedBits(src, arg1, arg2, signed: false, width),
                "sbfiz" => InsertZeroExtendedBits(src, arg1, arg2, signed: true, width),
                _ => null
            };
        }

        if (baseMnem == "bfc" && operation.Inputs.Length >= 3)
        {
            var lsbKnown = Of(operation.Inputs[1]);
            var fwKnown = Of(operation.Inputs[2]);
            if (lsbKnown.Mask != WidthOf(operation.Inputs[1]) || fwKnown.Mask != WidthOf(operation.Inputs[2]))
            {
                return null;
            }

            var lsb = (int)lsbKnown.Value;
            var fw = (int)fwKnown.Value;
            if (lsb < 0 || fw <= 0 || lsb + fw > bitCount)
            {
                return null;
            }

            var fieldMask = RuntimeSpecializer.WidthMask(fw) << lsb;
            var dst = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
            return new KnownBits(dst.Value & ~fieldMask & width, (dst.Mask | fieldMask) & width);
        }

        if (baseMnem is "bfi" or "bfxil" && operation.Inputs.Length >= 4)
        {
            var lsbKnown = Of(operation.Inputs[2]);
            var fwKnown = Of(operation.Inputs[3]);
            if (lsbKnown.Mask != WidthOf(operation.Inputs[2]) || fwKnown.Mask != WidthOf(operation.Inputs[3]))
            {
                return null;
            }

            var lsb = (int)lsbKnown.Value;
            var fw = (int)fwKnown.Value;
            if (lsb < 0 || fw <= 0 || lsb + fw > bitCount)
            {
                return null;
            }

            var dst = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
            var src = Resize(Of(operation.Inputs[1]), ulong.MaxValue, width);
            var lowMask = RuntimeSpecializer.WidthMask(fw);
            var placedMask = (lowMask << lsb) & width;
            if (baseMnem == "bfi")
            {
                var val = ((dst.Value & ~placedMask) | ((src.Value & lowMask) << lsb)) & width;
                var msk = ((dst.Mask & ~placedMask) | (((src.Mask & lowMask) << lsb) & placedMask)) & width;
                return new KnownBits(val & msk, msk);
            }
            else
            {
                var val = ((dst.Value & ~lowMask) | ((src.Value >> lsb) & lowMask)) & width;
                var msk = ((dst.Mask & ~lowMask) | ((src.Mask >> lsb) & lowMask)) & width;
                return new KnownBits(val & msk, msk);
            }
        }

        return null;

        static KnownBits ExtractBits(KnownBits src, int lsb, int fw, bool signed, ulong destWidth)
        {
            var fieldMask = RuntimeSpecializer.WidthMask(fw);
            var extracted = new KnownBits((src.Value >> lsb) & fieldMask, (src.Mask >> lsb) & fieldMask);
            return ExtendKnown(extracted, fw, signed, destWidth);
        }

        static KnownBits InsertZeroExtendedBits(KnownBits src, int lsb, int fw, bool signed, ulong destWidth)
        {
            if (!signed)
            {
                var fieldMask = RuntimeSpecializer.WidthMask(fw);
                var val = ((src.Value & fieldMask) << lsb) & destWidth;
                var msk = (((src.Mask & fieldMask) << lsb) | ~(fieldMask << lsb)) & destWidth;
                return new KnownBits(val & msk, msk);
            }

            var ext = ExtendKnown(src, fw, signed: true, destWidth);
            var lowZeroMask = lsb == 0 ? 0UL : (1UL << lsb) - 1;
            var sVal = (ext.Value << lsb) & destWidth;
            var sMsk = ((ext.Mask << lsb) | lowZeroMask) & destWidth;
            return new KnownBits(sVal & sMsk, sMsk);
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
            if (_method.Values.TryGetValue(output, out var described) && _abi.IsFlagsRegister(described.Variable))
            {
                return output;
            }
        }

        return null;
    }

    /// <summary>
    /// 这条指令写出的标志寄存器（支持 Compare 与写标志 ALU 指令、1 输入 negs、修饰 RHS、部分掩码比较与 teq）。
    /// </summary>
    private KnownFlags Flags(SsaOperation operation)
    {
        var compOp = RuntimeSpecializer.Attribute(operation, "comparison-operation")?.ToLowerInvariant();
        var compKind = RuntimeSpecializer.Attribute(operation, "compare-kind")?.ToLowerInvariant();
        var mnemonic = RuntimeSpecializer.Attribute(operation, "mnemonic")?.ToLowerInvariant();
        var kind = (compOp, compKind, mnemonic) switch
        {
            ("add", _, _) or (_, "cmn" or "adds", _) or (_, _, "cmn" or "adds") => 'a',
            ("and", _, _) or (_, "tst" or "test" or "ands" or "bics", _) or (_, _, "tst" or "test" or "ands" or "bics") => 'n',
            ("xor", _, _) or (_, "teq", _) or (_, _, "teq") => 'x',
            ("sub", _, _) or (_, "cmp" or "subs" or "negs" or "sub", _) or (_, _, "cmp" or "subs" or "negs") => 's',
            _ when operation.Opcode == MachineOpcode.Subtract => 's',
            _ when operation.Opcode == MachineOpcode.Add => 'a',
            _ when operation.Opcode == MachineOpcode.And => 'n',
            _ when operation.Opcode == MachineOpcode.Xor => 'x',
            _ => '\0'
        };

        if (kind == '\0' || operation.Inputs.Length is not (1 or 2))
        {
            return KnownFlags.None;
        }

        if (operation.Inputs.Length == 1 && kind != 's')
        {
            return KnownFlags.None;
        }

        var bitCount = RuntimeSpecializer.OperandWidth(operation, _abi)
            ?? (_method.Values.TryGetValue(operation.Inputs[0], out var in0) && in0.Width is > 0 and <= 64 ? in0.Width : 0);
        if (bitCount <= 0)
        {
            return KnownFlags.None;
        }

        var width = RuntimeSpecializer.WidthMask(bitCount);
        KnownBits left;
        KnownBits right;
        if (operation.Inputs.Length == 1)
        {
            left = new KnownBits(0, width);
            right = ApplyRightOperand(operation, operation.Inputs[0], width, bitCount, out var ok1);
            if (!ok1)
            {
                return KnownFlags.None;
            }
        }
        else
        {
            left = Resize(Of(operation.Inputs[0]), ulong.MaxValue, width);
            right = ApplyRightOperand(operation, operation.Inputs[1], width, bitCount, out var ok2);
            if (!ok2)
            {
                return KnownFlags.None;
            }
        }

        var sign = bitCount - 1;
        if (kind == 'n')
        {
            // 自己与自己（<c>tst x, x</c> / <c>test r, r</c>）就是它自己：「不是 0」这条事实照样成立。
            var result = operation.Inputs.Length == 2
                && operation.Inputs[0] == operation.Inputs[1]
                && RuntimeSpecializer.Attribute(operation, "invert-rhs") != "true"
                && !RegisterOperandModifier.Has(operation, _method.Abi)
                ? left
                : And(left, right);
            return new KnownFlags(Bit(result, sign), IsZero(result, width), false, false);
        }

        if (kind == 'x')
        {
            var xorBits = new KnownBits((left.Value ^ right.Value) & left.Mask & right.Mask & width, left.Mask & right.Mask & width);
            return new KnownFlags(Bit(xorBits, sign), IsZero(xorBits, width), null, false);
        }

        var resBits = kind == 's' ? ComputeSub(left, right, width) : ComputeAdd(left, right, width);
        var n = Bit(resBits, sign);
        bool? z;
        if (kind == 's' && (left.Mask & right.Mask & (left.Value ^ right.Value) & width) != 0)
        {
            z = false;
        }
        else
        {
            z = IsZero(resBits, width);
        }

        var aMin = left.Value & left.Mask & width;
        var aMax = (aMin | (~left.Mask & width)) & width;
        var bMin = right.Value & right.Mask & width;
        var bMax = (bMin | (~right.Mask & width)) & width;
        bool? c = kind == 's'
            ? (aMin >= bMax ? true : aMax < bMin ? false : null)
            : (aMin > width - bMin ? true : aMax <= width - bMax ? false : null);

        bool? v = null;
        if (right.Mask == width && right.Value == 0)
        {
            v = false;
        }
        else if (Bit(left, sign) is { } aSign && Bit(right, sign) is { } bSign)
        {
            if (kind == 's')
            {
                v = aSign == bSign ? false : Bit(resBits, sign) is { } rSign ? rSign != aSign : null;
            }
            else
            {
                v = aSign != bSign ? false : Bit(resBits, sign) is { } rSign ? rSign != aSign : null;
            }
        }

        return new KnownFlags(n, z, c, v);
    }

    private static bool? Bit(KnownBits value, int bit) =>
        ((value.Mask >> bit) & 1) != 0 ? ((value.Value >> bit) & 1) != 0 : null;
}
