using System.Collections.Immutable;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 对一条指令的等价替换：分析证明了这条指令在这次实例化里的结果（读出来的是常数、条件恒成立 / 恒不成立、
/// 调用的是定长的块拷贝），重新提升时把它换成说同一件事的普通指令。替换发生在建图之前，所以控制流图、栈槽分析、SSA、
/// 来源引擎和语义层看到的都是化简之后的代码——不需要任何一趟去认「运行期才知道大小的拷贝」「按是否值类型选指针」这些形状。
/// 替换只表达事实，不带语义层的猜测：算不出等价指令的（带回写的读、向量目的寄存器……）原样留着。
/// </summary>
public abstract record InstructionSubstitution
{
    /// <summary>读指令：第 <c>Operand</c> 个目的寄存器读到的是常数（访存宽度内的原始位，符号 / 零扩展按指令自己的规则）；其余目的寄存器照读。</summary>
    public sealed record LoadedConstant(ImmutableArray<LoadedValue> Values) : InstructionSubstitution
    {
        public bool Equals(LoadedConstant? other) => other is not null && Values.SequenceEqual(other.Values);

        public override int GetHashCode() => Values.Aggregate(17, (hash, value) => HashCode.Combine(hash, value));
    }

    /// <summary>条件分支 / 条件选择：指令上写的那个条件恒成立或恒不成立。</summary>
    public sealed record KnownCondition(bool Holds) : InstructionSubstitution;

    /// <summary><c>bl/b memcpy / memmove</c>：把 x1 指着的 <c>Size</c> 个字节拷到 x0 指着的地方，x0 不变；尾跳 <c>b</c> 时随后返回（若方法走私有返回缓冲则按 <paramref name="ReturnPieces"/> 装回返回寄存器）。</summary>
    public sealed record BlockCopy(int Size, ImmutableArray<RegisterPiece> ReturnPieces = default) : InstructionSubstitution
    {
        public bool Equals(BlockCopy? other) =>
            other is not null
            && Size == other.Size
            && (ReturnPieces.IsDefault ? other.ReturnPieces.IsDefault : !other.ReturnPieces.IsDefault && ReturnPieces.SequenceEqual(other.ReturnPieces));

        public override int GetHashCode() => HashCode.Combine(Size, ReturnPieces.IsDefault ? 0 : ReturnPieces.Length);
    }

    /// <summary><c>bl/b memset</c>（填充值为 0）：把 x0 指着的 <c>Size</c> 个字节清零，x0 不变；尾跳 <c>b</c> 时随后返回。</summary>
    public sealed record BlockClear(int Size, ImmutableArray<RegisterPiece> ReturnPieces = default) : InstructionSubstitution
    {
        public bool Equals(BlockClear? other) =>
            other is not null
            && Size == other.Size
            && (ReturnPieces.IsDefault ? other.ReturnPieces.IsDefault : !other.ReturnPieces.IsDefault && ReturnPieces.SequenceEqual(other.ReturnPieces));

        public override int GetHashCode() => HashCode.Combine(Size, ReturnPieces.IsDefault ? 0 : ReturnPieces.Length);
    }

    /// <summary>调用没有别的效果，结果 x0 就是 <c>x{Register} + Displacement</c>。</summary>
    public sealed record ResultIsArgument(int Register, long Displacement) : InstructionSubstitution;

    /// <summary>
    /// <c>bl</c> 到一个小原生函数：换成那个函数自己的直线体（<see cref="ImageNativeBodyResolver"/>）。体里被调方保存的寄存器改名成虚拟寄存器。
    /// </summary>
    public sealed record InlinedBody(ulong Target, ImmutableArray<DecodedInstruction> Body) : InstructionSubstitution
    {
        public bool Equals(InlinedBody? other) => other is not null && Target == other.Target;

        public override int GetHashCode() => Target.GetHashCode();
    }

    /// <summary>
    /// 方法的第一条指令：隐藏的返回缓冲指针（入口时在 <c>x{Register}</c>）改指入口 sp 下方远处的一格私有帧槽。
    /// 缓冲是调用方专门留给这次调用的存储，不与任何别的地址相通；换成帧槽之后「写进缓冲的值」由帧模型按到达定义回答。
    /// </summary>
    public sealed record PrivateReturnBuffer(int Register) : InstructionSubstitution;

    /// <summary>
    /// 直接调用换成被调函数自己带控制流的体（<see cref="NativeFlow"/>）：体整个平移到一段合成地址上接进方法的控制流图（调用换成跳进去，
    /// 体里的返回换成跳回调用点之后）。体里的指令照常有展开身份，读运行时结构的、按它分支的，后几轮接着定。
    /// </summary>
    public sealed record InlinedFlow(ulong Target, NativeFlow Flow) : InstructionSubstitution
    {
        public override string ToString() => $"InlinedFlow(0x{Target:X}, {Flow.Body.Length} 条)";

        public bool Equals(InlinedFlow? other) => other is not null && Target == other.Target;

        public override int GetHashCode() => Target.GetHashCode();
    }

    /// <summary>这个调用点的并入试过、收回了（并进来的体里有按运行时事实定不下来的分支或间接调用）：占住这个点，指令原样留着。</summary>
    public sealed record Declined(ulong Target) : InstructionSubstitution;

    /// <summary><c>ret</c>：返回值从私有帧槽（<see cref="PrivateReturnBuffer"/>）按标准调用约定装进返回寄存器。</summary>
    public sealed record ReturnFromBuffer(ImmutableArray<RegisterPiece> Pieces) : InstructionSubstitution
    {
        public bool Equals(ReturnFromBuffer? other) => other is not null && Pieces.SequenceEqual(other.Pieces);

        public override int GetHashCode() => Pieces.Aggregate(19, (hash, piece) => HashCode.Combine(hash, piece));
    }

    /// <summary>
    /// <c>blr invoker_method(methodPointer, method, obj, void** args, void* ret)</c>：invoker 做的事就是按被调方法自己的调用约定把实参从 args 那一列装进寄存器、
    /// 调 methodPointer、把结果写进 ret（libil2cpp 的 <c>RuntimeInvoker_*</c>）。换成这几步本身：之后它就是一次普通的托管调用，
    /// 实参列和结果缓冲是普通的帧上读写，由帧模型按到达定义回答。
    /// </summary>
    public sealed record InvokedCall(InvokedCallLayout Layout) : InstructionSubstitution;

    /// <summary>
    /// <c>blr method-&gt;methodPointer</c>：目标是一个已知方法的入口，实参已经按它的约定摆好。指令不变，只把方法的身份记在这条调用上。
    /// </summary>
    public sealed record CalledMethod(string Token, string PassedRegisters) : InstructionSubstitution;

    /// <summary>
    /// 帧格提升：这条读 / 写帧的指令的第 i 颗传输寄存器对着的那一格换成伪寄存器 <c>x{Registers[i]}</c>（负数：那一路照旧访存）。
    /// 写成「值搬进伪寄存器」，读成「从伪寄存器搬出来」。一组读写（同一颗伪寄存器）必须一起换：有一条换不了，这一组都不生效，
    /// 并报给管线从方案里收回（<see cref="InstructionSubstitutions.Apply(ImmutableArray{DecodedInstruction}, IReadOnlyDictionary{ulong, InstructionSubstitution}, out UnappliedPromotions?)"/>）。
    /// </summary>
    public sealed record PromotedAccess(ImmutableArray<int> Registers) : InstructionSubstitution
    {
        public bool Equals(PromotedAccess? other) => other is not null && Registers.SequenceEqual(other.Registers);

        public override int GetHashCode() => Registers.Aggregate(17, (hash, register) => unchecked((hash * 31) + register));
    }
}

/// <summary>
/// 方案里没生效的帧格提升（指令的身份）。<c>Failed</c>：换不成的那几条（指令形状不支持、所在的展开没放下）；
/// <c>Dropped</c>：因此留在内存里的全部提升（<c>Failed</c> 和跟它们同组的）。
/// </summary>
public sealed record UnappliedPromotions(ImmutableArray<ulong> Failed, ImmutableArray<ulong> Dropped);

/// <summary>
/// 经 invoker 调的那个方法按标准调用约定的摆法。<c>Token</c> 是方法的身份（类型模型发的，记在调用指令上，语义层凭它绑定），同一个 Token 的摆法相同。
/// </summary>
/// <param name="HasThis">实例方法：obj 进 x0。</param>
/// <param name="Arguments">每个用户实参的各段从 args 的哪一格、怎么装进哪个寄存器。</param>
/// <param name="MethodRegister">隐藏的 <c>MethodInfo*</c> 实参所在的通用寄存器。</param>
/// <param name="StructureReturn">结果按约定经 x8 指着的内存返回：ret 直接当 x8。</param>
/// <param name="Results">结果在返回寄存器里的各段，调用之后写进 ret。</param>
public sealed record InvokedCallLayout(
    string Token,
    bool HasThis,
    ImmutableArray<CellPiece> Arguments,
    int? MethodRegister,
    bool StructureReturn,
    ImmutableArray<ResultPiece> Results,
    int? SharedGenericReturnRegister = null)
{
    public bool Equals(InvokedCallLayout? other) => other is not null && Token == other.Token;

    /// <summary>
    /// 被调方按约定读的传参寄存器（逗号分隔）。别的传参寄存器里是调用点留下的旧值（invoker 协议的 args / ret 指针），不是实参：
    /// 记在调用指令上（<c>passed-registers</c>），帧模型不把那些旧值当成交给被调方的地址。
    /// </summary>
    public string PassedRegisters
    {
        get
        {
            var names = new SortedSet<string>(StringComparer.Ordinal);
            if (HasThis)
            {
                names.Add("x0");
            }

            foreach (var piece in Arguments)
            {
                names.Add(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"{(piece.Vector ? 'v' : 'x')}{piece.Register}"));
            }

            if (SharedGenericReturnRegister is { } sharedReturn)
            {
                names.Add(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"x{sharedReturn}"));
            }

            if (MethodRegister is { } method)
            {
                names.Add(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"x{method}"));
            }

            if (StructureReturn)
            {
                names.Add("x8");
            }

            return string.Join(',', names);
        }
    }

    public override int GetHashCode() => StringComparer.Ordinal.GetHashCode(Token);
}

/// <summary>
/// invoker 实参列第 <c>Cell</c> 格装进寄存器的一段：格里就是值（引用、指针、byref）时整格进 <c>x{Register}</c>；
/// 格里是指向值的指针（<c>Indirect</c>，按值传的值类型）时读被指的 <c>[Offset, Offset + Bytes)</c>，进通用或浮点寄存器。
/// </summary>
public readonly record struct CellPiece(int Cell, bool Indirect, int Offset, int Bytes, bool Vector, int Register);

/// <summary>返回寄存器（通用或浮点）里的一段结果：写到结果缓冲的 <c>[Offset, Offset + Bytes)</c>。</summary>
public readonly record struct ResultPiece(bool Vector, int Register, int Offset, int Bytes);

public readonly record struct LoadedValue(int Operand, ulong Value);

/// <summary>一颗值在寄存器里的一段：通用寄存器 <c>x{Register}</c> 装着值的 <c>[Offset, Offset + Bytes)</c>。</summary>
public readonly record struct RegisterPiece(int Register, int Offset, int Bytes);

public static class InstructionSubstitutions
{
    /// <summary>一条 4 字节指令的地址区间里放得下几条占 1 字节的合成指令（每条改控制流的指令要独占一个地址）。</summary>
    private const int MaximumExpansion = 4;

    /// <summary>私有帧槽离入口 sp 的距离：远在任何真实帧之下。</summary>
    public const long PrivateFrameDistance = 0x100000;

    private const int SiteAddressBits = 40;
    private const int SiteLevels = 3;

    /// <summary>
    /// 展开出来的第 <paramref name="ordinal"/> 条指令的身份：父指令的身份加一级路径（低 40 位是原指令地址，其上每 8 位一级）。
    /// 级数用完或者序号太大时为空：那条指令不能再被换。
    /// </summary>
    public static ulong? ChildSite(ulong site, int ordinal)
    {
        if (ordinal is < 0 or >= 255)
        {
            return null;
        }

        for (var level = 0; level < SiteLevels; level++)
        {
            var shift = SiteAddressBits + (level * 8);
            if (((site >> shift) & 0xFF) == 0)
            {
                return site | ((ulong)(ordinal + 1) << shift);
            }
        }

        return null;
    }

    /// <summary>身份在展开树上的深度（解码出来的指令为 0）。</summary>
    public static int SiteDepth(ulong site)
    {
        var depth = 0;
        for (var level = 0; level < SiteLevels; level++)
        {
            if (((site >> (SiteAddressBits + (level * 8))) & 0xFF) != 0)
            {
                depth++;
            }
        }

        return depth;
    }

    /// <summary><paramref name="site"/> 是不是 <paramref name="ancestor"/> 自己或者它展开出来的指令。</summary>
    public static bool IsWithin(ulong site, ulong ancestor)
    {
        var depth = SiteDepth(ancestor);
        var bits = SiteAddressBits + (depth * 8);
        return (bits >= 64 ? site : site & ((1UL << bits) - 1)) == ancestor;
    }

    /// <summary>展开树上的上一级（解码出来的指令没有上一级）。</summary>
    public static ulong? ParentSite(ulong site)
    {
        var depth = SiteDepth(site);
        return depth == 0 ? null : site & ((1UL << (SiteAddressBits + ((depth - 1) * 8))) - 1);
    }

    /// <summary>并入的带控制流的体放在这之上的合成地址（镜像里没有这么高的地址），每个体一段：前一半放体，最后一个槽是回程。</summary>
    private const ulong IslandBase = 1UL << 44;

    private const ulong IslandStride = ImageNativeBodyResolver.MaximumFlowSpan * 2;

    /// <summary>这个地址是并入的体用的合成地址（不在方法边界里，但属于这个方法）。</summary>
    public static bool IsIslandAddress(ulong address) => address >= IslandBase;

    /// <summary>这次替换里已经放下的岛（并入的体）：指令、已分出去的段数、还没填回程的（入口地址 → 回程指令在 <see cref="Placed"/> 里的下标）。</summary>
    private sealed class Islands
    {
        public List<DecodedInstruction> Placed { get; } = [];

        public Dictionary<ulong, int> Stubs { get; } = [];

        public int Count { get; set; }

        public (int Placed, int Count) Mark() => (Placed.Count, Count);

        public void Rollback((int Placed, int Count) mark)
        {
            Placed.RemoveRange(mark.Placed, Placed.Count - mark.Placed);
            Count = mark.Count;
            foreach (var entry in Stubs.Where(pair => pair.Value >= mark.Placed).Select(pair => pair.Key).ToArray())
            {
                Stubs.Remove(entry);
            }
        }
    }

    /// <summary>能当身份用的指令地址（高位要留给路径）。</summary>
    public static bool IsSiteAddress(ulong address) => address >> SiteAddressBits == 0;

    private static readonly bool s_traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SPECIALIZE") == "1";

    /// <summary>按方案替换；方案里对不上的地址、换不了的指令原样留着。展开出来的指令按它的身份接着查方案（后几轮的结论）。</summary>
    public static ImmutableArray<DecodedInstruction> Apply(
        ImmutableArray<DecodedInstruction> instructions,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan) =>
        Apply(instructions, plan, out _);

    /// <summary>
    /// 跨架构指令替换入口（Dimension 3）：
    /// ARM64 走完整展开路径；x64 与 ARM32 支持常量读折叠（<see cref="InstructionSubstitution.LoadedConstant"/>）、
    /// 常量条件分支折直（<see cref="InstructionSubstitution.KnownCondition"/>）与托管调用身份绑定
    /// （<see cref="InstructionSubstitution.CalledMethod"/>），并把尚未支持的帧格提升安全报回 <paramref name="unapplied"/>。
    /// </summary>
    public static ImmutableArray<DecodedInstruction> ApplyForArchitecture(
        Model.TargetArchitecture architecture,
        ImmutableArray<DecodedInstruction> instructions,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan,
        out UnappliedPromotions? unapplied)
    {
        if (architecture == Model.TargetArchitecture.Arm64)
        {
            return Apply(instructions, plan, out unapplied);
        }

        unapplied = null;
        if (plan.Count == 0 || architecture is not (Model.TargetArchitecture.X64 or Model.TargetArchitecture.Arm32))
        {
            return instructions;
        }

        var failed = new SortedSet<ulong>();
        var output = ImmutableArray.CreateBuilder<DecodedInstruction>(instructions.Length);
        foreach (var instruction in instructions)
        {
            var site = instruction.Site != 0 ? instruction.Site : instruction.Address;
            if (!plan.TryGetValue(site, out var substitution))
            {
                output.Add(instruction);
                continue;
            }

            if (substitution is InstructionSubstitution.PromotedAccess)
            {
                failed.Add(site);
                output.Add(instruction);
                continue;
            }

            output.Add(ApplyPortableSingle(architecture, instruction, substitution));
        }

        if (failed.Count > 0)
        {
            unapplied = new UnappliedPromotions([.. failed], [.. failed]);
        }

        return output.ToImmutable();
    }

    private static DecodedInstruction ApplyPortableSingle(
        Model.TargetArchitecture architecture,
        DecodedInstruction instruction,
        InstructionSubstitution substitution)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        var kept = instruction with { Prelude = [], Site = 0 };
        switch (substitution)
        {
            case InstructionSubstitution.CalledMethod called
                when (architecture == Model.TargetArchitecture.X64 && mnemonic == "call")
                    || (architecture == Model.TargetArchitecture.Arm32 && mnemonic is "bl" or "blx"):
                return kept with
                {
                    Facts = (kept.Facts ?? ImmutableDictionary<string, string>.Empty)
                        .SetItem("managed-call", called.Token)
                        .SetItem("passed-registers", called.PassedRegisters)
                };

            case InstructionSubstitution.LoadedConstant loaded
                when !loaded.Values.IsDefaultOrEmpty
                    && loaded.Values.Length == 1
                    && loaded.Values[0].Operand == 0
                    && instruction.Operands.Length == 2
                    && instruction.Operands[0].Kind == OperandKind.Register
                    && ((architecture == Model.TargetArchitecture.X64 && mnemonic is "mov" or "movzx" or "movsx" or "movsxd")
                        || (architecture == Model.TargetArchitecture.Arm32 && mnemonic is "ldr" or "ldrb" or "ldrh" or "ldrsb" or "ldrsh")):
            {
                var dest = instruction.Operands[0];
                var imm = Imm(unchecked((long)loaded.Values[0].Value));
                var text = $"{dest.Text ?? dest.Register?.Name}, {imm.Text}";
                return DecodedInstruction.Create(
                    instruction.Address,
                    instruction.Size,
                    "mov",
                    [dest, imm],
                    operandText: text) with { Id = instruction.Id };
            }

            case InstructionSubstitution.KnownCondition decided
                when instruction.Address != 0:
            {
                var classifier = architecture == Model.TargetArchitecture.X64
                    ? (IInstructionFlowClassifier)X64InstructionFlowClassifier.Instance
                    : Arm32InstructionFlowClassifier.Instance;
                if (classifier.Classify(instruction) == MachineFlowKind.Conditional
                    && classifier.GetTarget(instruction) is { } target)
                {
                    var facts = ImmutableDictionary<string, string>.Empty.Add(
                        DecidedBranches.Attribute,
                        (decided.Holds ? instruction.NextAddress : target).ToString(System.Globalization.CultureInfo.InvariantCulture));
                    if (!decided.Holds)
                    {
                        return DecodedInstruction.Create(
                            instruction.Address,
                            instruction.Size,
                            "nop",
                            [],
                            operandText: string.Empty) with { Id = instruction.Id, Facts = facts };
                    }

                    var jumpMnem = architecture == Model.TargetArchitecture.X64 ? "jmp" : "b";
                    var targetImm = Imm(unchecked((long)target));
                    return DecodedInstruction.Create(
                        instruction.Address,
                        instruction.Size,
                        jumpMnem,
                        [targetImm],
                        branchTarget: target,
                        operandText: targetImm.Text) with { Id = instruction.Id, Facts = facts };
                }

                return instruction;
            }

            default:
                return instruction;
        }
    }

    /// <summary>
    /// 按方案替换，并说出方案里没生效的帧格提升（<paramref name="unapplied"/>；全部生效时为空）。
    /// 帧格提升是成组的（一组读写共用一颗伪寄存器）：组里的写换成了搬进伪寄存器、读却还在读内存，程序就变了。
    /// 有一条换不成（指令形状不支持、所在的展开没放下），它那一组整个留在内存里，同一条指令上另一路所在的组跟着留下；
    /// 别的组、别的替换照常。
    /// </summary>
    public static ImmutableArray<DecodedInstruction> Apply(
        ImmutableArray<DecodedInstruction> instructions,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan,
        out UnappliedPromotions? unapplied)
    {
        unapplied = null;
        if (plan.Count == 0)
        {
            return instructions;
        }

        var failed = new SortedSet<ulong>();
        var dropped = new SortedSet<ulong>();
        while (true)
        {
            var applied = new List<ulong>();
            var result = ApplyAll(instructions, plan, applied);
            var done = applied.ToHashSet();
            var missing = new HashSet<ulong>();
            var registers = new HashSet<int>();
            foreach (var (site, substitution) in plan)
            {
                if (substitution is InstructionSubstitution.PromotedAccess access && !done.Contains(site))
                {
                    missing.Add(site);
                    registers.UnionWith(access.Registers.Where(register => register >= 0));
                }
            }

            if (missing.Count == 0)
            {
                if (failed.Count > 0)
                {
                    unapplied = new UnappliedPromotions([.. failed], [.. dropped]);
                    if (s_traced)
                    {
                        Console.Error.WriteLine(
                            $"[specialize] 帧格提升没生效：换不成的 {failed.Count} 处（{string.Join(' ', failed.Take(12).Select(site => $"0x{site:X}"))}），连同组留在内存里的共 {dropped.Count} 处");
                    }
                }

                return result;
            }

            failed.UnionWith(missing);
            bool grew;
            do
            {
                grew = false;
                foreach (var substitution in plan.Values)
                {
                    if (substitution is InstructionSubstitution.PromotedAccess access
                        && access.Registers.Any(register => register >= 0 && registers.Contains(register)))
                    {
                        foreach (var register in access.Registers)
                        {
                            grew |= register >= 0 && registers.Add(register);
                        }
                    }
                }
            }
            while (grew);

            var rest = new Dictionary<ulong, InstructionSubstitution>(plan.Count);
            foreach (var (site, substitution) in plan)
            {
                if (substitution is InstructionSubstitution.PromotedAccess access
                    && (missing.Contains(site) || access.Registers.Any(register => register >= 0 && registers.Contains(register))))
                {
                    dropped.Add(site);
                }
                else
                {
                    rest[site] = substitution;
                }
            }

            plan = rest;
        }
    }

    /// <summary>按方案替换一遍；<paramref name="promoted"/> 收下真换成了的帧格提升（指令的身份）。</summary>
    private static ImmutableArray<DecodedInstruction> ApplyAll(
        ImmutableArray<DecodedInstruction> instructions,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan,
        List<ulong> promoted)
    {
        var result = ImmutableArray.CreateBuilder<DecodedInstruction>(instructions.Length);
        var islands = new Islands();
        foreach (var instruction in instructions)
        {
            if (!IsSiteAddress(instruction.Address) || !plan.ContainsKey(instruction.Address))
            {
                result.Add(instruction);
                continue;
            }

            var expanded = new List<DecodedInstruction>();
            var count = promoted.Count;
            var mark = islands.Mark();
            if (Expand(instruction, instruction.Address, plan, expanded, islands, promoted)
                && Settle(instruction, expanded, islands) is { } placed
                && islands.Stubs.Count == 0)
            {
                result.AddRange(placed);
            }
            else
            {
                islands.Rollback(mark);
                promoted.RemoveRange(count, promoted.Count - count);
                result.Add(instruction);
            }
        }

        // 岛的地址在所有真指令之上：接在后面，整个列表仍按地址排。
        result.AddRange(islands.Placed.OrderBy(item => item.Address));
        return result.ToImmutable();
    }

    /// <summary>这种大小的块拷贝 / 清零展得开吗（方案制定方据此决定要不要提）。</summary>
    public static bool CanExpandBlock(int size, bool clear) => Chunks(size) is not null;

    /// <summary>
    /// 把 <paramref name="instruction"/>（身份 <paramref name="site"/>）按方案展开到底，依次加进 <paramref name="output"/>；这一条没有方案或换不了时加它自己。
    /// 返回这一条有没有被换。
    /// </summary>
    private static bool Expand(
        DecodedInstruction instruction,
        ulong site,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan,
        List<DecodedInstruction> output,
        Islands islands,
        List<ulong> promoted)
    {
        if (plan.TryGetValue(site, out var planned) && planned is InstructionSubstitution.InlinedFlow flow)
        {
            var before = promoted.Count;
            if (Spliced(instruction, site, flow.Flow, plan, islands, promoted) is { } jump)
            {
                output.Add(jump);
                return true;
            }

            promoted.RemoveRange(before, promoted.Count - before);
            output.Add(instruction with { Site = site == instruction.Address ? 0 : site });
            return false;
        }

        if (!plan.TryGetValue(site, out var substitution) || Replace(instruction, site, substitution) is not { } replacement)
        {
            output.Add(instruction with { Site = site == instruction.Address ? 0 : site });
            return false;
        }

        if (substitution is InstructionSubstitution.PromotedAccess)
        {
            promoted.Add(site);
        }

        for (var ordinal = 0; ordinal < replacement.Count; ordinal++)
        {
            if (ChildSite(site, ordinal) is { } child)
            {
                Expand(replacement[ordinal] with { Address = 0 }, child, plan, output, islands, promoted);
            }
            else
            {
                output.Add(replacement[ordinal]);
            }
        }

        return true;
    }

    /// <summary>
    /// 把 <paramref name="call"/>（身份 <paramref name="site"/>）调的函数的体放成一座岛：体整个平移到一段合成地址，体内跳转跟着平移，
    /// 返回都去段尾的回程指令（它跳回哪里，等调用点自己放下之后由 <see cref="Settle"/> 填）。体里每条指令占自己的地址槽，
    /// 按它的身份接着查方案。返回替代调用的那条「跳进岛」；放不了时为空（岛上已放的全部撤掉）。
    /// </summary>
    private static DecodedInstruction? Spliced(
        DecodedInstruction call,
        ulong site,
        NativeFlow flow,
        IReadOnlyDictionary<ulong, InstructionSubstitution> plan,
        Islands islands,
        List<ulong> promoted)
    {
        var depth = SiteDepth(site);
        if (call.NormalizedMnemonic != "bl" || call.Size < MaximumExpansion - 1 || depth >= SiteLevels || flow.Body.Length >= 255)
        {
            return null;
        }

        var mark = islands.Mark();
        var start = IslandBase + ((ulong)islands.Count * IslandStride);
        islands.Count++;
        var delta = unchecked(start - flow.Entry);
        var stub = start + IslandStride - 4;
        var inside = flow.Body.Select(item => item.Address).ToHashSet();
        for (var ordinal = 0; ordinal < flow.Body.Length; ordinal++)
        {
            var item = flow.Body[ordinal];
            var moved = Renamed(item, depth) with { Address = unchecked(item.Address + delta) };
            if (Arm64InstructionClassifier.Classify(item) is Arm64FlowInstructionKind.Conditional or Arm64FlowInstructionKind.DirectBranch
                && Arm64InstructionClassifier.GetTarget(item) is { } target)
            {
                if (target != NativeFlow.ReturnTarget && !inside.Contains(target))
                {
                    islands.Rollback(mark);
                    return null;
                }

                moved = Retargeted(moved, target == NativeFlow.ReturnTarget ? stub : unchecked(target + delta));
            }

            var local = new List<DecodedInstruction>();
            var inner = islands.Mark();
            var before = promoted.Count;
            var child = ChildSite(site, ordinal);
            if (child is { } identity)
            {
                Expand(moved, identity, plan, local, islands, promoted);
            }
            else
            {
                local.Add(moved);
            }

            if (Settle(moved, local, islands) is { } placed)
            {
                islands.Placed.AddRange(placed);
            }
            else
            {
                islands.Rollback(inner);
                promoted.RemoveRange(before, promoted.Count - before);
                islands.Placed.Add(moved with { Site = child ?? 0 });
            }
        }

        var entry = unchecked(flow.Entry + delta);
        islands.Stubs[entry] = islands.Placed.Count;
        islands.Placed.Add(ToInstruction(new Synthetic("b", [Imm(0)], 0)) with { Address = stub, Size = 4 });
        return ToInstruction(new Synthetic("b", [Imm(unchecked((long)entry))], entry));
    }

    /// <summary>放下一条指令的展开（<see cref="Place"/>），并给其中「跳进岛」的各条填上回程：回到它后面那一段，没有就回到原指令的下一条。</summary>
    private static List<DecodedInstruction>? Settle(DecodedInstruction original, List<DecodedInstruction> expanded, Islands islands)
    {
        if (Place(original, expanded) is not { } placed)
        {
            return null;
        }

        for (var index = 0; index < placed.Count; index++)
        {
            if (placed[index].NormalizedMnemonic == "b"
                && placed[index].BranchTarget is { } entry
                && islands.Stubs.Remove(entry, out var stub))
            {
                var back = index + 1 < placed.Count ? placed[index + 1].Address : original.NextAddress;
                islands.Placed[stub] = Retargeted(islands.Placed[stub], back);
            }
        }

        return placed;
    }

    /// <summary>跳转指令换个目标（最后一个立即数操作数就是目标）。</summary>
    private static DecodedInstruction Retargeted(DecodedInstruction instruction, ulong target)
    {
        var operands = instruction.Operands;
        for (var index = operands.Length - 1; index >= 0; index--)
        {
            if (operands[index].Kind == OperandKind.Immediate)
            {
                operands = operands.SetItem(index, Imm(unchecked((long)target)));
                break;
            }
        }

        return instruction with
        {
            BranchTarget = target,
            Operands = operands,
            RawWord = null,
            Bytes = [],
            OperandText = string.Join(", ", operands.Select(operand => operand.Text ?? operand.Kind.ToString()))
        };
    }

    /// <summary>
    /// 展开出来的指令落在原指令占的地址区间里。按「改控制流的指令（调用、跳转、返回）」切段：每段最后一条独占一个地址
    /// （第一段用原地址，其余依次 +1——不是 4 的倍数，不会和真指令撞；最后一段占满剩下的字节），段里前面的普通指令作它的前置指令。
    /// 段数超过地址区间放得下的，放不了。
    /// </summary>
    private static List<DecodedInstruction>? Place(DecodedInstruction original, List<DecodedInstruction> expanded)
    {
        var segments = new List<List<DecodedInstruction>>();
        var current = new List<DecodedInstruction>();
        foreach (var instruction in expanded)
        {
            current.Add(instruction);
            if (Arm64InstructionClassifier.Classify(instruction) != Arm64FlowInstructionKind.Normal)
            {
                segments.Add(current);
                current = [];
            }
        }

        if (current.Count > 0)
        {
            segments.Add(current);
        }

        if (segments.Count == 0)
        {
            segments.Add([ToInstruction(new Synthetic("nop", []))]);
        }

        if (segments.Count > Math.Min(original.Size, MaximumExpansion))
        {
            return null;
        }

        var placed = new List<DecodedInstruction>(segments.Count);
        for (var index = 0; index < segments.Count; index++)
        {
            var segment = segments[index];
            var address = original.Address + (ulong)index;
            var size = index == segments.Count - 1 ? original.Size - index : 1;
            placed.Add(segment[^1] with
            {
                Id = original.Id,
                Address = address,
                Size = size,
                Prelude = [.. segment.Take(segment.Count - 1).Select(before => before with { Id = original.Id, Address = address, Size = size, Prelude = [] })]
            });
        }

        return placed;
    }

    private sealed record Synthetic(string Mnemonic, ImmutableArray<Operand> Operands, ulong? BranchTarget = null)
    {
        public string Text => string.Join(", ", Operands.Select(operand => operand.Text ?? operand.Kind.ToString()));
    }

    private static DecodedInstruction ToInstruction(Synthetic item) =>
        DecodedInstruction.Create(
            0,
            MaximumExpansion,
            item.Mnemonic,
            item.Operands,
            branchTarget: item.BranchTarget,
            operandText: item.Text);

    private static IReadOnlyList<DecodedInstruction>? Replace(DecodedInstruction instruction, ulong site, InstructionSubstitution substitution)
    {
        // 展开要地址区间放：整条指令，或并入体里尾调用拆出来的那条调用（占三个字节）。
        if (instruction.Size < MaximumExpansion - 1)
        {
            return null;
        }

        var mnemonic = instruction.NormalizedMnemonic;
        var kept = instruction with { Prelude = [], Site = 0 };
        switch (substitution)
        {
            case InstructionSubstitution.InlinedBody inlined when mnemonic == "bl" && !inlined.Body.IsDefault:
            {
                var depth = SiteDepth(site);
                return depth >= SiteLevels ? null : [.. inlined.Body.Select(item => Renamed(item, depth))];
            }

            case InstructionSubstitution.InvokedCall invoked when mnemonic == "blr":
            {
                var depth = SiteDepth(site);
                if (depth >= SiteLevels)
                {
                    return null;
                }

                // invoker 的五个实参先挪进虚拟寄存器（装被调方法的实参会覆盖 x0–x7），调用之后还要用 ret。
                var scratch = FirstInvokerRegister + (depth * InvokerRegisters);
                var (pointer, method, cells, result, cell) = (X(scratch), X(scratch + 1), X(scratch + 2), X(scratch + 3), X(scratch + 4));
                var layout = invoked.Layout;
                var steps = new List<Synthetic> { Move(pointer, X(0)), Move(method, X(1)), Move(cells, X(3)), Move(result, X(4)) };
                if (layout.HasThis)
                {
                    steps.Add(Move(X(0), X(2)));
                }

                foreach (var piece in layout.Arguments)
                {
                    if (!piece.Indirect)
                    {
                        steps.Add(new Synthetic("ldr", [Reg(X(piece.Register)), Mem(cells, 8L * piece.Cell)]));
                        continue;
                    }

                    if (Access(piece.Vector, piece.Register, piece.Bytes, load: true) is not var (load, into))
                    {
                        return null;
                    }

                    steps.Add(new Synthetic("ldr", [Reg(cell), Mem(cells, 8L * piece.Cell)]));
                    steps.Add(new Synthetic(load, [Reg(into), Mem(cell, piece.Offset)]));
                }

                if (layout.SharedGenericReturnRegister is { } sharedReturn)
                {
                    steps.Add(Move(X(sharedReturn), result));
                }

                if (layout.MethodRegister is { } hidden)
                {
                    steps.Add(Move(X(hidden), method));
                }

                if (layout.StructureReturn)
                {
                    steps.Add(Move(X(8), result));
                }

                var stores = new List<Synthetic>();
                foreach (var piece in layout.Results)
                {
                    if (Access(piece.Vector, piece.Register, piece.Bytes, load: false) is not var (store, from))
                    {
                        return null;
                    }

                    stores.Add(new Synthetic(store, [Reg(from), Mem(result, piece.Offset)]));
                }

                return
                [
                    .. steps.Select(ToInstruction),
                    ToInstruction(new Synthetic("blr", [Reg(pointer)])) with
                    {
                        Facts = ImmutableDictionary<string, string>.Empty
                            .Add("managed-call", layout.Token)
                            .Add("passed-registers", layout.PassedRegisters)
                    },
                    .. stores.Select(ToInstruction)
                ];
            }

            case InstructionSubstitution.CalledMethod called when mnemonic == "blr":
                return
                [
                    kept with
                    {
                        Facts = (kept.Facts ?? ImmutableDictionary<string, string>.Empty)
                            .SetItem("managed-call", called.Token)
                            .SetItem("passed-registers", called.PassedRegisters)
                    }
                ];

            case InstructionSubstitution.PromotedAccess promoted:
                return Promoted(kept, mnemonic, promoted);

            case InstructionSubstitution.PrivateReturnBuffer buffer:
                return
                [
                    ToInstruction(new Synthetic("sub", [Reg(X(buffer.Register)), Reg(StackPointer), Imm(PrivateFrameDistance)])) with
                    {
                        Facts = ImmutableDictionary<string, string>.Empty.Add("return-buffer", "private")
                    },
                    kept
                ];
            case InstructionSubstitution.ReturnFromBuffer returned when mnemonic == "ret":
            {
                var result = new List<DecodedInstruction> { ToInstruction(new Synthetic("sub", [Reg(X(16)), Reg(StackPointer), Imm(PrivateFrameDistance)])) };
                foreach (var piece in returned.Pieces)
                {
                    var (load, register) = piece.Bytes switch
                    {
                        8 => ("ldr", X(piece.Register)),
                        4 => ("ldr", W(piece.Register)),
                        2 => ("ldrh", W(piece.Register)),
                        1 => ("ldrb", W(piece.Register)),
                        _ => (null, null)
                    };
                    if (load is null || register is null)
                    {
                        return null;
                    }

                    result.Add(ToInstruction(new Synthetic(load, [Reg(register), Mem(X(16), piece.Offset)])));
                }

                result.Add(kept);
                return result;
            }
        }

        if (substitution is InstructionSubstitution.KnownCondition decided
            && instruction.Address != 0
            && Arm64InstructionClassifier.Classify(instruction) == Arm64FlowInstructionKind.Conditional
            && Arm64InstructionClassifier.GetTarget(instruction) is { } other
            && Conditional(instruction, mnemonic, decided.Holds) is { Count: 1 } settled)
        {
            // 判定了的分支断掉另一条出路：记下断的是去哪的，建图之后把只经它才到得了的块拿掉（DecidedBranches）。
            return
            [
                ToInstruction(settled[0]) with
                {
                    Facts = ImmutableDictionary<string, string>.Empty.Add(
                        DecidedBranches.Attribute,
                        (decided.Holds ? instruction.NextAddress : other).ToString(System.Globalization.CultureInfo.InvariantCulture))
                }
            ];
        }

        IReadOnlyList<Synthetic>? simple = substitution switch
        {
            InstructionSubstitution.LoadedConstant loaded => Loaded(instruction, mnemonic, loaded),
            InstructionSubstitution.KnownCondition condition => Conditional(instruction, mnemonic, condition.Holds),
            InstructionSubstitution.BlockCopy copy when mnemonic is "bl" or "b" =>
                mnemonic == "b" ? AppendTailReturn(Copy(copy.Size), copy.ReturnPieces) : Copy(copy.Size),
            InstructionSubstitution.BlockClear clear when mnemonic is "bl" or "b" =>
                mnemonic == "b" ? AppendTailReturn(Clear(clear.Size), clear.ReturnPieces) : Clear(clear.Size),
            InstructionSubstitution.ResultIsArgument result when mnemonic is "bl" or "b" && result.Displacement != long.MinValue =>
                TailWrap(
                    result.Displacement == 0
                        ? result.Register == 0 ? [new Synthetic("nop", [])] : [Move(X(0), X(result.Register))]
                        : [new Synthetic(result.Displacement > 0 ? "add" : "sub", [Reg(X(0)), Reg(X(result.Register)), Imm(Math.Abs(result.Displacement))])],
                    mnemonic == "b"),
            _ => null
        };
        return simple is { Count: > 0 } ? [.. simple.Select(ToInstruction)] : null;
    }

    private static IReadOnlyList<Synthetic>? AppendTailReturn(
        IReadOnlyList<Synthetic>? body,
        ImmutableArray<RegisterPiece> returnPieces)
    {
        if (body is null)
        {
            return null;
        }

        var result = new List<Synthetic>(body.Count + (returnPieces.IsDefaultOrEmpty ? 1 : returnPieces.Length + 2));
        result.AddRange(body);
        if (!returnPieces.IsDefaultOrEmpty)
        {
            result.Add(new Synthetic("sub", [Reg(X(16)), Reg(StackPointer), Imm(PrivateFrameDistance)]));
            foreach (var piece in returnPieces)
            {
                var (load, register) = piece.Bytes switch
                {
                    8 => ("ldr", X(piece.Register)),
                    4 => ("ldr", W(piece.Register)),
                    2 => ("ldrh", W(piece.Register)),
                    1 => ("ldrb", W(piece.Register)),
                    _ => (null, null)
                };
                if (load is null || register is null)
                {
                    return null;
                }

                result.Add(new Synthetic(load, [Reg(register), Mem(X(16), piece.Offset)]));
            }
        }

        result.Add(new Synthetic("ret", []));
        return result;
    }

    private static IReadOnlyList<Synthetic> TailWrap(IReadOnlyList<Synthetic> body, bool isTail) =>
        isTail ? [.. body, new Synthetic("ret", [])] : body;

    /// <summary>
    /// 并进来的体里被调方保存的寄存器（x19–x28）改名成虚拟寄存器：调用方自己的 x19–x28 不动（体里本来就是先存后用再恢复），
    /// 虚拟寄存器不在任何调用的破坏表里，体里跨调用活着的值照样活着。每一层并入用自己的一组编号。
    /// </summary>
    private static DecodedInstruction Renamed(DecodedInstruction instruction, int depth)
    {
        var clean = instruction with { Prelude = [], Site = 0 };
        if (!ImageNativeBodyResolver.Registers(instruction).Any(ImageNativeBodyResolver.IsCalleeSaved))
        {
            return clean;
        }

        Register? Pseudo(Register? register)
        {
            if (register is null || !ImageNativeBodyResolver.IsCalleeSaved(register))
            {
                return register;
            }

            var index = FirstPseudoRegister + (depth * 10) + (register.Index - 19);
            return register with { Index = index, Name = (register.Width == 32 ? "w" : "x") + index };
        }

        ImmutableArray<Operand> operands =
        [
            .. instruction.Operands.Select(operand => operand switch
            {
                { Register: { } register } => operand with { Register = Pseudo(register), Text = Pseudo(register)!.Name },
                { Memory: { } memory } => MemoryText(operand with { Memory = memory with { Base = Pseudo(memory.Base), Index = Pseudo(memory.Index) } }),
                _ => operand
            })
        ];
        return clean with
        {
            Operands = operands,
            RawWord = null,
            OperandText = string.Join(", ", operands.Select(operand => operand.Text ?? operand.Kind.ToString())),
            Bytes = []
        };

        static Operand MemoryText(Operand operand)
        {
            var memory = operand.Memory!;
            var inner = memory.Base?.Name ?? string.Empty;
            if (memory.Index is { } index)
            {
                var extendName = memory.ExtendKind != Khymics.Decompiler.Ir.OperandShiftKind.None
                    ? memory.ExtendKind.ToString().ToLowerInvariant()
                    : null;
                var modifier = extendName is not null
                    ? memory.Shift != 0 ? $", {extendName} #{memory.Shift}" : $", {extendName}"
                    : memory.Shift != 0 ? $", lsl #{memory.Shift}" : string.Empty;
                inner += ", " + index.Name + modifier;
            }
            else if (memory.Displacement != 0 && !memory.PostIndexed)
            {
                inner += $", #{memory.Displacement}";
            }

            var text = memory.PostIndexed ? $"[{inner}], #{memory.Displacement}" : memory.WriteBack ? $"[{inner}]!" : $"[{inner}]";
            return operand with { Text = text };
        }
    }

    /// <summary>虚拟寄存器从 x32 起（真寄存器到 x30）：提升器按名字管寄存器，调用不破坏它们。</summary>
    public const int FirstPseudoRegister = 32;

    /// <summary>invoker 展开用的虚拟寄存器：排在并入体改名用的那几组（每层 10 个）之后，每层 <see cref="InvokerRegisters"/> 个。</summary>
    private const int FirstInvokerRegister = FirstPseudoRegister + (10 * (SiteLevels + 1));

    private const int InvokerRegisters = 5;

    /// <summary>按宽度读 / 写一个通用或浮点寄存器的指令与寄存器视图；没有单条指令能表达的宽度为空。</summary>
    private static (string Mnemonic, Register Register)? Access(bool vector, int index, int bytes, bool load) => (vector, bytes) switch
    {
        (false, 8) => (load ? "ldr" : "str", X(index)),
        (false, 4) => (load ? "ldr" : "str", W(index)),
        (false, 2) => (load ? "ldrh" : "strh", W(index)),
        (false, 1) => (load ? "ldrb" : "strb", W(index)),
        (true, 8) => (load ? "ldr" : "str", new Register($"d{index}", 64, RegisterClass.Vector, index)),
        (true, 4) => (load ? "ldr" : "str", new Register($"s{index}", 32, RegisterClass.Vector, index)),
        _ => null
    };

    private static Register StackPointer { get; } = new("sp", 64, RegisterClass.StackPointer, 31);

    /// <summary>
    /// 帧格提升：提升了的那几路换成与伪寄存器之间的搬运，没提升的那一路照旧访存（拆成单独一条），变址写回照做。
    /// 窄格（1 / 2 字节）在伪寄存器里按零扩展放：写的时候截断（<c>uxtb / uxth</c>），零扩展的读直接搬，符号扩展的读（<c>ldrsb / ldrsh / ldrsw</c>）扩展着搬。
    /// 浮点 / 向量寄存器的整颗视图（s / d / q）换成同宽的向量伪寄存器之间的搬运。提升了的那一路用不着地址（那一格是谁由帧模型定），所以变址寄存器寻址（<c>[基址, 变址, lsl #n]</c>）也换得了；
    /// 还要照旧访存的那一路、变址写回才要「基址 + 常数」。
    /// </summary>
    private static IReadOnlyList<DecodedInstruction>? Promoted(DecodedInstruction instruction, string mnemonic, InstructionSubstitution.PromotedAccess promoted)
    {
        if (PromotableAccess(mnemonic) is not var (load, narrow, signed))
        {
            return null;
        }

        var memoryAt = -1;
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            if (instruction.Operands[index].Kind == OperandKind.Memory)
            {
                memoryAt = index;
                break;
            }
        }

        if (memoryAt != (mnemonic is "ldp" or "stp" ? 2 : 1)
            || promoted.Registers.IsDefault
            || promoted.Registers.Length != memoryAt
            || instruction.Operands[memoryAt].Memory is not { Base: { } @base } memory
            || (memory.Index is not null && (memory.WriteBack || memory.PostIndexed || promoted.Registers.Any(register => register < 0))))
        {
            return null;
        }

        var registers = instruction.Operands.Take(memoryAt).Select(operand => operand.Register).ToArray();
        var vector = registers.Length > 0 && registers[0] is { Class: RegisterClass.Vector };
        foreach (var register in registers)
        {
            if (vector)
            {
                // 浮点 / 向量寄存器的整颗视图（s / d / q）：格宽就是视图宽，搬运不改位。
                if (narrow is not null
                    || register is not { Class: RegisterClass.Vector, ElementIndex: null, Width: 32 or 64 or 128 }
                    || register.Name.Length < 2
                    || register.Name[0] is not ('s' or 'd' or 'q'))
                {
                    return null;
                }

                continue;
            }

            if (register is null
                || !(register.Class == RegisterClass.GeneralPurpose || (!load && register.IsZero))
                || register.Width is not (32 or 64)
                || (narrow == 4 && register.Width != 64)
                || (narrow is 1 or 2 && !signed && register.Width != 32))
            {
                return null;
            }
        }

        var size = narrow ?? (registers[0]!.Width / 8);
        var start = memory.PostIndexed ? 0 : memory.Displacement;
        var result = new List<Synthetic>();
        // 没提升的那一路先做：基址寄存器可能正是另一路的目的寄存器。
        for (var lane = 0; lane < memoryAt; lane++)
        {
            if (promoted.Registers[lane] < 0)
            {
                result.Add(new Synthetic(narrow is null ? load ? "ldr" : "str" : mnemonic, [Reg(registers[lane]!), Mem(@base, start + (lane * size))]));
            }
        }

        for (var lane = 0; lane < memoryAt; lane++)
        {
            if (promoted.Registers[lane] is not (>= 0 and var number))
            {
                continue;
            }

            var register = registers[lane]!;
            if (vector)
            {
                var held = new Register($"{register.Name[0]}{number}", register.Width, RegisterClass.Vector, number);
                result.Add(new Synthetic("mov", load ? [Reg(register), Reg(held)] : [Reg(held), Reg(register)]));
                continue;
            }

            var cell = size == 8 ? X(number) : W(number);
            if (!load)
            {
                result.Add(narrow is 1 or 2 && !register.IsZero
                    ? new Synthetic(narrow == 1 ? "uxtb" : "uxth", [Reg(cell), Reg(register)])
                    : Move(cell, register));
            }
            else if (signed)
            {
                result.Add(new Synthetic(narrow switch { 1 => "sxtb", 2 => "sxth", _ => "sxtw" }, [Reg(register), Reg(cell)]));
            }
            else
            {
                result.Add(Move(register, cell));
            }
        }

        var writebackDelta = memory.Displacement;
        if (memory.PostIndexed && writebackDelta == 0)
        {
            var memIndex = -1;
            for (var i = 0; i < instruction.Operands.Length; i++)
            {
                if (instruction.Operands[i].Kind == OperandKind.Memory)
                {
                    memIndex = i;
                    break;
                }
            }

            if (memIndex >= 0 && memIndex + 1 < instruction.Operands.Length
                && instruction.Operands[memIndex + 1].Immediate is { } postImm)
            {
                writebackDelta = postImm;
            }
        }

        if ((memory.WriteBack || memory.PostIndexed) && writebackDelta != 0)
        {
            if (writebackDelta == long.MinValue)
            {
                return null;
            }

            result.Add(new Synthetic(writebackDelta > 0 ? "add" : "sub", [Reg(@base), Reg(@base), Imm(Math.Abs(writebackDelta))]));
        }

        return [.. result.Select(ToInstruction)];
    }

    /// <summary>
    /// 帧格提升认的访存指令：是不是读、格宽是不是由指令名定的（窄格 / <c>ldrsw</c>；否则按寄存器宽）、读出来是不是符号扩展。
    /// </summary>
    public static (bool Load, int? Narrow, bool Signed)? PromotableAccess(string? mnemonic) =>
        mnemonic switch
        {
            "ldr" or "ldur" or "ldp" => (true, null, false),
            "str" or "stur" or "stp" => (false, null, false),
            "ldrb" or "ldurb" => (true, 1, false),
            "ldrh" or "ldurh" => (true, 2, false),
            "ldrsb" or "ldursb" => (true, 1, true),
            "ldrsh" or "ldursh" => (true, 2, true),
            "ldrsw" or "ldursw" => (true, 4, true),
            "strb" or "sturb" => (false, 1, false),
            "strh" or "sturh" => (false, 2, false),
            _ => null
        };

    private static IReadOnlyList<Synthetic>? Loaded(DecodedInstruction instruction, string mnemonic, InstructionSubstitution.LoadedConstant loaded)
    {
        var memoryAt = -1;
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            if (instruction.Operands[index].Kind == OperandKind.Memory)
            {
                memoryAt = index;
                break;
            }
        }

        if (memoryAt is not (1 or 2)
            || instruction.Operands[memoryAt].Memory is not { WriteBack: false, PostIndexed: false } memory
            || loaded.Values.IsDefaultOrEmpty)
        {
            return null;
        }

        var destinations = instruction.Operands.Take(memoryAt).Select(operand => operand.Register).ToArray();
        if (destinations.Any(register => register is not { Class: RegisterClass.GeneralPurpose, Width: 32 or 64 }))
        {
            return null;
        }

        // 访存宽度与扩展方式由助记符定（ARM ARM C6.2：ldrb / ldrh 零扩展，ldrsb / ldrsh / ldrsw 符号扩展，ldr / ldur / ldp 按寄存器宽）。
        var (bits, signed) = mnemonic switch
        {
            "ldr" or "ldur" or "ldp" => (0, false),
            "ldrb" or "ldurb" => (8, false),
            "ldrh" or "ldurh" => (16, false),
            "ldrsb" or "ldursb" => (8, true),
            "ldrsh" or "ldursh" => (16, true),
            "ldrsw" or "ldursw" => (32, true),
            _ => (-1, false)
        };
        if (bits < 0 || (mnemonic == "ldp") != (memoryAt == 2))
        {
            return null;
        }

        var constants = new Dictionary<int, ulong>();
        foreach (var value in loaded.Values)
        {
            if (value.Operand < 0 || value.Operand >= memoryAt || !constants.TryAdd(value.Operand, value.Value))
            {
                return null;
            }
        }

        var result = new List<Synthetic>();
        // 成对读里没有换成常数的那一颗照读（先读：基址寄存器可能正是另一颗目的寄存器）。
        for (var index = 0; index < memoryAt; index++)
        {
            if (constants.ContainsKey(index))
            {
                continue;
            }

            var register = destinations[index]!;
            var displacement = memory.Displacement + (index * (register.Width / 8));
            if (memory.Index is not null || memory.Base is null)
            {
                return null;
            }

            result.Add(new Synthetic("ldr", [Reg(register), Mem(memory.Base, displacement)]));
        }

        foreach (var (index, raw) in constants.OrderBy(pair => pair.Key))
        {
            var register = destinations[index]!;
            var width = bits == 0 ? register.Width : bits;
            var value = width >= 64 ? raw : raw & ((1UL << width) - 1);
            if (signed && width < 64 && (value >> (width - 1)) != 0)
            {
                value |= ulong.MaxValue << width;
            }

            if (register.Width < 64)
            {
                value &= (1UL << register.Width) - 1;
            }

            result.Add(MoveConstant(register, value));
        }

        return result;
    }

    private static IReadOnlyList<Synthetic>? Conditional(DecodedInstruction instruction, string mnemonic, bool holds)
    {
        if (mnemonic is "cbz" or "cbnz" or "tbz" or "tbnz" || mnemonic.StartsWith("b.", StringComparison.Ordinal))
        {
            if (!holds)
            {
                return [new Synthetic("nop", [])];
            }

            return Arm64InstructionClassifier.GetTarget(instruction) is { } target
                ? [new Synthetic("b", [Imm(unchecked((long)target))], target)]
                : null;
        }

        var registers = instruction.Operands
            .Where(operand => operand.Kind == OperandKind.Register)
            .Select(operand => operand.Register!)
            .ToArray();
        if (registers.Length == 0 || registers.Any(register => register.Class is not (RegisterClass.GeneralPurpose or RegisterClass.Zero)))
        {
            return null;
        }

        var destination = registers[0];
        if (destination.IsZero)
        {
            return [new Synthetic("nop", [])];
        }

        var ones = destination.Width >= 64 ? ulong.MaxValue : (1UL << destination.Width) - 1;
        switch (mnemonic)
        {
            case "csel" or "csinc" or "csinv" or "csneg" when registers.Length == 3:
            {
                if (holds)
                {
                    return [Move(destination, registers[1])];
                }

                var source = registers[2];
                return mnemonic switch
                {
                    "csel" => [Move(destination, source)],
                    "csinc" => source.IsZero ? [MoveConstant(destination, 1)] : [new Synthetic("add", [Reg(destination), Reg(source), Imm(1)])],
                    "csinv" => source.IsZero ? [MoveConstant(destination, ones)] : [new Synthetic("mvn", [Reg(destination), Reg(source)])],
                    _ => source.IsZero ? [MoveConstant(destination, 0)] : [new Synthetic("neg", [Reg(destination), Reg(source)])]
                };
            }

            case "cset" when registers.Length == 1:
                return [MoveConstant(destination, holds ? 1UL : 0UL)];
            case "csetm" when registers.Length == 1:
                return [MoveConstant(destination, holds ? ones : 0UL)];
            case "cinc" or "cinv" or "cneg" when registers.Length == 2:
            {
                var source = registers[1];
                if (!holds)
                {
                    return [Move(destination, source)];
                }

                return mnemonic switch
                {
                    "cinc" => source.IsZero ? [MoveConstant(destination, 1)] : [new Synthetic("add", [Reg(destination), Reg(source), Imm(1)])],
                    "cinv" => source.IsZero ? [MoveConstant(destination, ones)] : [new Synthetic("mvn", [Reg(destination), Reg(source)])],
                    _ => source.IsZero ? [MoveConstant(destination, 0)] : [new Synthetic("neg", [Reg(destination), Reg(source)])]
                };
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// 定长拷贝展开成「先全部读进调用者保存暂存寄存器，再全部写出去」：
    /// 所有源字节在写入任何目标字节之前全部读完，因此即便目标与源区间重叠（如 <c>memmove</c> 且 <c>dst &gt; src</c>）也严格保持原语义。
    /// 使用的寄存器全部是 AAPCS64 调用者保存暂存寄存器（x16/x17/x15..x9/x7..x2），不会破坏 x0（返回值）或任何被调方保存寄存器。
    /// </summary>
    private static readonly int[] CopyScratchRegisters = [16, 17, 15, 14, 13, 12, 11, 10, 9, 7, 6, 5, 4, 3, 2];

    private static IReadOnlyList<Synthetic>? Copy(int size)
    {
        if (Chunks(size) is not { } chunks)
        {
            return null;
        }

        var loads = new List<Synthetic>(chunks.Count);
        var stores = new List<Synthetic>(chunks.Count);
        var nextReg = 0;
        foreach (var (offset, bytes) in chunks)
        {
            if (bytes == 16)
            {
                if (nextReg + 2 > CopyScratchRegisters.Length)
                {
                    return null;
                }

                var first = X(CopyScratchRegisters[nextReg++]);
                var second = X(CopyScratchRegisters[nextReg++]);
                loads.Add(new Synthetic("ldp", [Reg(first), Reg(second), Mem(X(1), offset)]));
                stores.Add(new Synthetic("stp", [Reg(first), Reg(second), Mem(X(0), offset)]));
                continue;
            }

            if (nextReg + 1 > CopyScratchRegisters.Length)
            {
                return null;
            }

            var regIndex = CopyScratchRegisters[nextReg++];
            var (load, store, register) = bytes switch
            {
                8 => ("ldr", "str", X(regIndex)),
                4 => ("ldr", "str", W(regIndex)),
                2 => ("ldrh", "strh", W(regIndex)),
                _ => ("ldrb", "strb", W(regIndex))
            };
            loads.Add(new Synthetic(load, [Reg(register), Mem(X(1), offset)]));
            stores.Add(new Synthetic(store, [Reg(register), Mem(X(0), offset)]));
        }

        loads.AddRange(stores);
        return loads;
    }

    private static IReadOnlyList<Synthetic>? Clear(int size)
    {
        if (Chunks(size) is not { } chunks)
        {
            return null;
        }

        var result = new List<Synthetic>();
        foreach (var (offset, bytes) in chunks)
        {
            result.Add(bytes switch
            {
                16 => new Synthetic("stp", [Reg(Zero(64)), Reg(Zero(64)), Mem(X(0), offset)]),
                8 => new Synthetic("str", [Reg(Zero(64)), Mem(X(0), offset)]),
                4 => new Synthetic("str", [Reg(Zero(32)), Mem(X(0), offset)]),
                2 => new Synthetic("strh", [Reg(Zero(32)), Mem(X(0), offset)]),
                _ => new Synthetic("strb", [Reg(Zero(32)), Mem(X(0), offset)])
            });
        }

        return result;
    }

    /// <summary>把 <paramref name="size"/> 个字节切成 16 / 8 / 4 / 2 / 1 的块（从低地址起，先大后小）。</summary>
    private static List<(long Offset, int Bytes)>? Chunks(int size)
    {
        if (size <= 0 || size > 64)
        {
            return null;
        }

        var chunks = new List<(long, int)>();
        long offset = 0;
        foreach (var bytes in new[] { 16, 8, 4, 2, 1 })
        {
            while (size >= bytes)
            {
                chunks.Add((offset, bytes));
                offset += bytes;
                size -= bytes;
            }
        }

        return chunks;
    }

    private static Register X(int index) => new($"x{index}", 64, RegisterClass.GeneralPurpose, index);

    private static Register W(int index) => new($"w{index}", 32, RegisterClass.GeneralPurpose, index);

    private static Register Zero(int width) => new(width == 64 ? "xzr" : "wzr", width, RegisterClass.Zero, 31);

    private static Operand Reg(Register register) => Operand.RegisterValue(register);

    private static Operand Imm(long value) => Operand.ImmediateValue(value, $"#0x{value:x}");

    private static Operand Mem(Register @base, long displacement) =>
        Operand.MemoryValue(
            new MemoryOperand(@base, Displacement: displacement),
            displacement == 0 ? $"[{@base.Name}]" : $"[{@base.Name}, #{displacement}]");

    private static Synthetic Move(Register destination, Register source) =>
        source.IsZero
            ? MoveConstant(destination, 0)
            : new Synthetic("mov", [Reg(destination), Reg(SameWidth(source, destination.Width))]);

    private static Synthetic MoveConstant(Register destination, ulong value) =>
        new("mov", [Reg(destination), Imm(unchecked((long)value))]);

    private static Register SameWidth(Register register, int width) =>
        register.Width == width || register.Class != RegisterClass.GeneralPurpose || register.Index < 0
            ? register
            : width == 64 ? X(register.Index) : W(register.Index);
}
